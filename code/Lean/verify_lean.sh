#!/bin/sh
set -eu
if [ "$#" -eq 0 ]; then
  set -- --require-complete
fi
exec python3 -E -B "$(dirname "$0")/tools/verify.py" "$@"
