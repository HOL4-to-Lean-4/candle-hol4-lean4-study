#!/bin/bash
# Start a session D-Bus and make sure gnome-keyring's "login" collection (Secret
# Service) is running and UNLOCKED for one Neon account slot. Safe to run repeatedly.
# Prints the export line to eval:  eval "$(bash start_keyring.sh)"
#
# Account slots (NEON_ACCOUNT, default 1) let one container hold several Google logins:
#   1  -> HOME = real home, bus /run/agy-dbus.sock   (the original setup, unchanged)
#   N  -> HOME = <real home>/.neon_accounts/N, bus /run/agy-dbus-N.sock,
#         XDG_RUNTIME_DIR = /run/agy-runtime-N
# agy keeps its settings in $HOME/.gemini and its OAuth token in the Secret Service
# keyring; gnome-keyring keeps the keyring file in $HOME/.local/share/keyrings. A
# separate HOME + bus + keyring daemon per slot therefore gives each slot its own token.
ACCT=${NEON_ACCOUNT:-1}
REAL_HOME=$(getent passwd "$(id -un)" | cut -d: -f6)
if [ "$ACCT" = "1" ]; then
  H=$REAL_HOME; SOCK=/run/agy-dbus.sock; RT=${XDG_RUNTIME_DIR:-}
else
  case "$ACCT" in *[!A-Za-z0-9_-]*|'') echo "bad NEON_ACCOUNT" >&2; exit 1;; esac
  H=$REAL_HOME/.neon_accounts/$ACCT; SOCK=/run/agy-dbus-$ACCT.sock; RT=/run/agy-runtime-$ACCT
  mkdir -p "$H" "$RT"; chmod 700 "$H" "$RT"
fi
export HOME=$H DBUS_SESSION_BUS_ADDRESS=unix:path=$SOCK
[ -n "$RT" ] && export XDG_RUNTIME_DIR=$RT
if ! dbus-send --session --dest=org.freedesktop.DBus --print-reply / org.freedesktop.DBus.ListNames >/dev/null 2>&1; then
  rm -f $SOCK
  dbus-daemon --session --address=$DBUS_SESSION_BUS_ADDRESS --fork --nopidfile
fi
locked=$(dbus-send --session --dest=org.freedesktop.secrets --print-reply \
  /org/freedesktop/secrets/collection/login org.freedesktop.DBus.Properties.Get \
  string:org.freedesktop.Secret.Collection string:Locked 2>/dev/null | awk '/boolean/{print $3}')
if [ "$locked" != "false" ]; then
  # D-Bus activation may have started the daemon locked; replace it with an unlocked one.
  # The keyring password is empty: the container itself is the security boundary.
  echo "" | gnome-keyring-daemon --replace --unlock --components=secrets --daemonize >/dev/null 2>&1
  sleep 1
fi
echo "export HOME=$HOME DBUS_SESSION_BUS_ADDRESS=$DBUS_SESSION_BUS_ADDRESS PATH=$REAL_HOME/.local/bin:\$PATH${RT:+ XDG_RUNTIME_DIR=$RT} NEON_ACCOUNT=$ACCT"
