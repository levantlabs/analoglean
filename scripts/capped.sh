#!/usr/bin/env bash
# Run a command inside a memory- and process-capped systemd scope, so a runaway build, test
# or search is killed inside its own cgroup instead of taking the machine down.
#
#   scripts/capped.sh <command> [args...]
#
# Limits (override with environment variables):
#   CAP_MEM    memory limit for the whole process tree   (default 12G; swap is not allowed)
#              units K, M, G, T (powers of 1024) or plain bytes
#   CAP_TASKS  maximum number of processes and threads   (default 400)
#   CAP_TIME   wall-clock limit, as for timeout(1)       (default 30m)
#
# Without a user systemd session (`systemd-run --user` fails: containers, most CI, some
# desktops) it falls back, with a note on stderr, to `ulimit -v` and `timeout CAP_TIME`. The
# virtual-memory limit is CAP_MEM plus CAP_MAPPED (default 8G, same units): Lean maps every
# imported .olean into its address space (about 6 GB for Mathlib; file-backed, not resident
# memory), and a Lean process importing Mathlib fails below about 11 GB of address space.
# That cap is weaker: virtual memory per process, not the resident memory of the whole tree,
# and CAP_TASKS is not enforced (`ulimit -u` counts every process of the user). Cap the
# container itself (e.g. `docker run --memory 12g`) when you rely on it.
#
# CAP_MAPPED=unlimited sets no `ulimit -v` at all in the fallback (only the time limit is left):
# for a program that starts many threads, each of which reserves address space, such as
# Mathlib's cache tool (`lake exe cache get` failed under the limit with "failed to create
# thread: Resource temporarily unavailable"). scripts/setup.sh uses it for its download steps.
#
# Exit status is the command's; 137 means it was killed (memory limit), 124 a timeout. Under the
# fallback a process over the limit usually fails an allocation (an error exit) instead of 137.
set -euo pipefail
if [ $# -eq 0 ]; then
  echo "usage: scripts/capped.sh <command> [args...]" >&2
  exit 2
fi
mem="${CAP_MEM:-12G}"
time_cap="${CAP_TIME:-30m}"
if systemd-run --user --scope --quiet --collect true >/dev/null 2>&1; then
  exec systemd-run --user --scope --quiet --collect \
    -p MemoryMax="$mem" -p MemorySwapMax=0 \
    -p TasksMax="${CAP_TASKS:-400}" \
    timeout -k 10 "$time_cap" "$@"
fi
# kib <value>: a CAP_MEM-style size in KiB (units K, M, G, T, powers of 1024; else bytes)
kib() {
  case "$1" in
    *[!0-9KkMmGgTt]* | [!0-9]* | *[KkMmGgTt]?*) return 1 ;;
    *[Kk]) echo $(( ${1%?} )) ;;
    *[Mm]) echo $(( ${1%?} * 1024 )) ;;
    *[Gg]) echo $(( ${1%?} * 1024 * 1024 )) ;;
    *[Tt]) echo $(( ${1%?} * 1024 * 1024 * 1024 )) ;;
    *) echo $(( $1 / 1024 )) ;;
  esac
}
mapped="${CAP_MAPPED:-8G}"
if [ "$mapped" = unlimited ]; then
  [ -n "${CAP_FALLBACK_NOTED:-}" ] || echo "capped.sh: no user systemd scope here (systemd-run --user failed);" \
    "CAP_MAPPED=unlimited: no memory limit for this command, only timeout $time_cap" >&2
  exec timeout -k 10 "$time_cap" "$@"
fi
mem_kib=$(kib "$mem") || {
  echo "capped.sh: CAP_MEM=$mem is not a whole number with an optional unit K, M, G or T" >&2; exit 2; }
map_kib=$(kib "$mapped") || {
  echo "capped.sh: CAP_MAPPED=$mapped is not a whole number with an optional unit K, M, G or T" >&2; exit 2; }
limit=$(( mem_kib + map_kib ))
# (CAP_FALLBACK_NOTED: a caller that runs several capped steps in a row shows the note once)
[ -n "${CAP_FALLBACK_NOTED:-}" ] || echo "capped.sh: no user systemd scope here (systemd-run --user failed); falling back to" \
  "ulimit -v $limit KiB per process (CAP_MEM $mem + CAP_MAPPED $mapped for mapped .olean files;" \
  "virtual memory, not the tree's resident memory) and timeout $time_cap; CAP_TASKS is not" \
  "enforced" >&2
ulimit -v "$limit"
exec timeout -k 10 "$time_cap" "$@"
