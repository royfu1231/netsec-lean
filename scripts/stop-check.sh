#!/usr/bin/env bash
# Claude Code Stop hook. When a netsec source changed since the last passing run, build with
# warnings as errors (a `sorry` is only a warning), run the reader tests, and compile the Batfish
# translation, whose checks against `Home.net` the build does not see. Exit 2 keeps Claude
# working and sends the log tail back to it.
cd "$(dirname "$0")/.." || exit 0
export PATH="$HOME/.elan/bin:$PATH"
input=$(cat)
stamp=.lake/stop-check.ok
log=.lake/stop-check.log

# Hash of the sources, taken before the run so an edit made during it is seen next time. A hash,
# not mtimes: a file copied back with `cp -p` keeps an old mtime but may differ in content.
sum=$(find NetSec NetSec.lean scripts examples lakefile.toml lake-manifest.json lean-toolchain \
  -type f -print0 | sort -z | xargs -0 sha256sum | sha256sum)
# Same sources as the last pass: let Claude stop at once.
[ "$sum" = "$(cat "$stamp" 2>/dev/null)" ] && exit 0

if { lake build --wfail && lake env lean --run scripts/TestIptables.lean &&
     lake env lean scripts/Batfish.lean; } > "$log" 2>&1; then
  printf '%s' "$sum" > "$stamp"
  exit 0
fi

# Claude already had one go at fixing it this turn: stop anyway and tell the user.
if printf '%s' "$input" | grep -q '"stop_hook_active": *true'; then
  echo '{"systemMessage": "netsec check still fails; see netsec/.lake/stop-check.log"}'
  exit 0
fi
{
  echo "netsec check failed (lake build --wfail, lake env lean --run scripts/TestIptables.lean,"
  echo "lake env lean scripts/Batfish.lean)."
  echo "Fix it before stopping. Last lines of $PWD/$log:"
  tail -40 "$log"
} >&2
exit 2
