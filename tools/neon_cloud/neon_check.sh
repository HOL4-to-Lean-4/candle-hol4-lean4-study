#!/bin/bash
# Exit 0 if agy is signed in and offers the Neon model (NEON_MODEL, default
# gemini-4-neon-high), 4 if signed in but the account's plan lacks that model,
# 2 if it needs a new sign-in, 1 on other errors.
eval "$(bash "$(dirname "$0")/start_keyring.sh")"
m=${NEON_MODEL:-gemini-4-neon-high}
out=$(agy models 2>&1)
if echo "$out" | grep -q "^$m\b"; then echo SIGNED_IN; exit 0; fi
if echo "$out" | grep -qi 'sign in'; then echo NEEDS_LOGIN; exit 2; fi
if echo "$out" | grep -q '^gemini-'; then echo "SIGNED_IN_NO_MODEL: plan lacks $m"; exit 4; fi
echo "ERROR: $out" | head -5; exit 1
