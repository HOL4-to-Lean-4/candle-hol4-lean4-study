# Gemini Neon reviewer in a Claude cloud session

One long-lived cloud thread ("Set up Gemini Neon in a cloud session") stays signed in to
the Antigravity CLI `agy` on the user's Google subscription and runs every Neon review
for the migration. Other threads hand requests to it. Only the official `agy` binary is
invoked; OAuth tokens stay in the keyring and are never read or copied out.

## Facts found (2026-11-26)

- agy 1.5.17. Model ids: `gemini-4-neon-{low,medium,high,xhigh}` (`agy models`).
  Default here: `gemini-4-neon-high`. Test reply: "I am Gemini 4 Neon".
- The cloud network blocks `antigravity.google`, so the official install script cannot
  run. `install_agy.sh` downloads the official Linux build from
  `storage.googleapis.com/antigravity-public` and checks the bucket's MD5.
- Sign-in uses Google OAuth with PKCE: agy prints a URL, the user signs in and pastes
  back a code. The code only matches the agy process that printed the URL.
- The cloud machine restarts when the session is idle (about 20 min). Files in `$HOME`
  and apt packages survive; running processes (agy prompt, D-Bus, keyring) do not.
  Keep a background job running while waiting for a code.
- agy stores the token in the Secret Service keyring (log: "authenticated via keyring").
  `start_keyring.sh` starts D-Bus at `/run/agy-dbus.sock` and an unlocked gnome-keyring
  (empty keyring password; D-Bus activation would otherwise start it locked). The
  keyring file `~/.local/share/keyrings/login.keyring` survives restarts, so the login
  does too.
- Print mode: `agy --model M --output-format json -p "..."` (`-p` must be last, or it
  swallows the next flag). Output has `response`, `conversation_id`, `usage`.
  Neon can read files in its working directory; tools needing approval are denied.
  Do not use `--mode plan`: it writes plan artifacts and asks for approval.

## Scripts

| script | use |
|---|---|
| `install_agy.sh` | install agy + keyring packages (idempotent) |
| `start_keyring.sh` | start D-Bus + unlocked keyring; prints the `export` line |
| `neon_check.sh` | exit 0 signed in with the Neon model, 4 signed in but plan lacks it, 2 needs sign-in, 1 other error |

Every script honours `NEON_ACCOUNT` (see Account slots).
| `neon_login.sh` | print sign-in URL; `--code CODE` completes it |
| `neon_batch.sh BATCHDIR` | run every folder in `BATCHDIR/INDEX.tsv` (4 in parallel), add ledger rows; runs a frozen copy of the scripts |
| `neon_review.sh DIR` | run `DIR/prompt.md` through Neon; writes `response.md`, `response.json` |

## Account slots: several Gemini subscriptions at once (2026-12-04)

The user holds three Gemini subscriptions (three Google accounts; the third, added
2026-12-08, is slot 3 and by the user's rule the last fallback, used only when slots 1 and
2 are both out of quota). Found 2026-12-08: slot 3 signs in, but its plan offers only
`gemini-4-hydrogen-*` (slots 1 and 2 list Neon, Carbon, Hydrogen, Orchestrator, Claude), so it
cannot serve `gemini-4-neon-high`. `neon_check.sh` exits 4 for such a slot and auto mode skips
it; slot 3 starts serving Neon by itself once the account's plan includes it. Both can be active in one
container at the same time, and each has its own quota.

- Why it works: agy keeps its settings in `$HOME/.gemini` and its OAuth token in the
  Secret Service keyring, whose file gnome-keyring keeps in `$HOME/.local/share/keyrings`.
  Giving each account its own `HOME`, D-Bus socket, keyring daemon and `XDG_RUNTIME_DIR`
  gives each account its own token. Verified 2026-12-04: a new slot creates its own
  `.gemini` folder and keyring, starts as "needs sign-in", and signs in separately.
- `NEON_ACCOUNT` selects the slot for every script (default `1`):

  | slot | HOME | D-Bus socket | tmux login session |
  |---|---|---|---|
  | 1 (original account) | real home | `/run/agy-dbus.sock` | `agy` |
  | N (2, 3, ...) | `~/.neon_accounts/N` | `/run/agy-dbus-N.sock` | `agy-N` |

  Slot 1 keeps the original paths, so existing logins keep working without change.
- Sign in a slot: `NEON_ACCOUNT=2 bash neon_login.sh`, then
  `NEON_ACCOUNT=2 bash neon_login.sh --code '<code>'`. In the browser choose the account
  that belongs to the slot ("Use another account" if Google picks the other one).
- Run a review on a slot: `NEON_ACCOUNT=2 bash neon_review.sh DIR`. `response.json`
  records `neon_account`, so the ledger can show which quota each review used.
- Automatic failover (user rule 2026-12-04: if one account hits its limit early, the
  other takes over): `neon_review.sh` defaults to `NEON_ACCOUNT=auto`. It tries the slots
  in `NEON_ACCOUNTS` (default `1 3 2`) in order, skips a slot that is not signed in, and when
  agy reports a quota error it writes the reset time to `~/.neon_accounts/quota_hit_N`,
  keeps the failed output as `response.quota_slotN.json`, and reruns the request on the
  next slot. A marked slot is tried last until its reset time (taken from agy's
  "Resets in 93h9m28s"; `NEON_QUOTA_COOLDOWN` seconds, default 5 h, if agy gives none).
  Exit 3 means every slot is out of quota.
- Tested 2026-12-04: (a) with slot 1 not signed in, auto mode fell through to slot 2 and
  Neon answered; (b) a real quota error on the original account (agy: `RESOURCE_EXHAUSTED
  (code 429): Individual quota reached ... Resets in 93h9m28s`) gave exit 3 and set the
  marker (reset 2026-12-08 06:54 UTC). The quota is per Google account, and its reset
  can be days away, so the second account matters for keeping Neon work moving.
- Spreading load on purpose: set `NEON_ACCOUNTS="2 1"` for some jobs so both quotas are
  used before either runs out. Both slots use the same model id, so results stay
  comparable; `response.json` records the slot.
- Each cloud thread is a separate container with its own `$HOME`. A login exists only in
  the container where it was made; another thread must sign in again to use that account.

## Hand-off protocol for other threads

1. Make a request folder `/mnt/project-files/neon_reviews/<YYYYMMDD-HHMM>-<slug>/`
   holding `prompt.md` (the full review instructions, self-contained) and the files to
   review. Never put HOL4 proofs in a prover-facing request.
2. Message the Neon thread with the folder path (and the requesting thread id).
3. The Neon thread runs `neon_review.sh <folder>`, copies `response.md` and
   `response.json` into the folder, appends a row to `neon_reviews/ledger.tsv`
   (time, folder, model, conversation id, tokens, status), and messages the requester.
4. Several requests may run in parallel; each folder is independent.

## Login drop and recovery

- Before every review `neon_review.sh` runs `neon_check.sh`. Exit 2 means the login is
  gone (keyring file lost, token revoked, or refresh failed).
- Then the Neon thread runs `neon_login.sh`, starts a background keep-alive job, posts
  the URL to the user, and on the code runs `neon_login.sh --code CODE`. Queued
  requests wait and are run after sign-in; requesters are told about the delay.
- A container rebuild (new session, not a restart) loses `$HOME`: rerun
  `install_agy.sh` and sign in again.

## Recovering a lost response

agy keeps every conversation in `$HOME/.gemini/antigravity-cli/brain/<conversation id>/
.system_generated/logs/transcript_full.jsonl` (use the slot's HOME). The last
`PLANNER_RESPONSE` step holds the final answer; summing `input_tokens`, `output_tokens`
and `cache_read_tokens` over those steps reproduces agy's usage (thinking tokens are not
stored). Checked 2026-12-04 on four normal runs: identical text and token counts. Four
responses of the M1 Sol blind batch were recovered this way after a mid-run script edit
truncated their output; their `response.json` carries `recovered_from_transcript`.
(`transcript.jsonl` without `_full` cuts long fields, so use the full one.)

## Claude models through agy (2026-12-10)

Every slot's plan also lists `claude-opus-5-5-{low,medium,high}` and
`claude-sonnet-5-5-{low,medium,high}`. The user asked to use these for Claude-model jobs
first. Run them with the same scripts: `NEON_MODEL=claude-opus-5-5-high bash neon_batch.sh DIR`.
- Tested on slots 1-3: print mode returns SUCCESS with `usage` (input, output, cache_read;
  `thinking_tokens` came back 0). The JSON has no model field; `response.json` records
  `model_requested`, and agy's transcript records the served model on each response step.
- agy wraps the model in its own agent system prompt (~6.4k input + ~8.7k cached tokens per
  call), so a call is not a bare API call.
- The Claude quota is separate from Gemini's: slot 1, out of Gemini quota, still served Opus.
  Quota markers are therefore per family (`quota_hit_N` Gemini, `quota_hit_claude_N` Claude).
- Measured 2026-12-10 (M4 stage-1 Opus audit, 16 units, claude-opus-5-5-high, 4 parallel):
  the Claude limit is a "5-hour third-party usage limit" per account. Slots 1 and 2 each
  ran out after about 5 and 2 units, failover moved the rest to slot 3, and all 16
  finished (1.12M input+output, 4.3M cache read).

## Slot order 1, 3, 2 (2026-12-22)

The user uses the slot-2 Google account personally (this is why it ran out on 22 Dec
without any of our jobs). Default order is therefore 1, 3, 2: our audits use slot 2 only
when slots 1 and 3 are both out of quota.
