#!/bin/sh
# Run a script from the current directory under `python -I -B`, with only the
# script's own directory added to sys.path. Usage: pyrun.sh script.py [args...]
PY=${PY:-python3}
script="$1"; shift
exec "$PY" -I -B -c 'import sys, runpy, os; s=sys.argv[1]; sys.path.insert(0, os.path.dirname(os.path.abspath(s))); sys.argv=sys.argv[1:]; runpy.run_path(s, run_name="__main__")' "$script" "$@"
