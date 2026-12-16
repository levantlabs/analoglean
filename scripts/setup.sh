#!/usr/bin/env bash
# `./analog setup`: from a fresh clone to a setup that `./analog doctor` approves.
#
#   ./analog setup [--check] [--install-elan] [--jobs N] [--verbose]
#
#   --check          report what is missing and what setup would do; change nothing
#   --install-elan   when elan (the Lean installer) is absent, install it with its official
#                    command (into ~/.elan; no sudo) and --no-modify-path: setup never edits a
#                    shell profile. Without the flag setup prints the command and stops: it
#                    installs no software you did not ask for.
#   --jobs N         the Lean build runs on at most N processors (taskset; lake has no option
#                    for its number of jobs, and LEAN_NUM_THREADS did not limit it when measured)
#   --verbose        show the whole output of the two Lean steps instead of a progress count
#                    (it is kept either way: .lake/analog-setup-mathlib.log, -build.log)
#
# Steps, each skipped with "ok, already done" when it is satisfied (so setup can be rerun after
# an interruption): elan; the Lean toolchain of lean-toolchain; .venv with requirements.txt;
# Mathlib's prebuilt cache; the build `./analog prove` needs; then `./analog doctor`.
# Network: elan (only with --install-elan), the Lean toolchain, Mathlib and its cache, pip.
# Nothing else is fetched and nothing outside this directory and ~/.elan is written.
# Each download and the build run under scripts/capped.sh, with caps chosen for these steps:
# no fixed number of processes and threads (CAP_TASKS=infinity unless the caller sets it: lake
# starts threads per core), and no address-space limit in capped.sh's fallback
# (CAP_MAPPED=unlimited unless the caller sets it: under `ulimit -v` of 20 GiB lake's parallel
# build could not create its threads on an 8-core machine, 2026-12-15; without the limit, or
# with 64 GiB, it passed). The memory cap of a systemd scope and the time cap stay; without a
# systemd scope only the time cap is left for these steps.
# After a complete `lake exe cache get` setup leaves the marker .lake/analog-setup-mathlib-cache
# (an interrupted download can leave Mathlib.olean behind without the rest).
#
# Started by `analog`, which passes the repository root (never this file's own location: the
# script directory may be a link), the caller's PATH and the elan command.
set -euo pipefail
ROOT="${ANALOG_ROOT:?scripts/setup.sh is started by ./analog setup}"
ELAN_INSTALL="${ANALOG_ELAN_INSTALL:?}"
CALLER_PATH="${ANALOG_CALLER_PATH:-$PATH}"
CALLER_DIR="${ANALOG_CALLER_DIR:-$PWD}"
PY="$ROOT/.venv/bin/python"
# elan's directory (ELAN_HOME is elan's own variable; its installer honours it) and its name in messages
ELAN_DIR="${ELAN_HOME:-$HOME/.elan}"
if [ "$ELAN_DIR" = "$HOME/.elan" ]; then ELAN_SHOW="~/.elan"; else ELAN_SHOW="$ELAN_DIR"; fi
ELAN_FS="$ELAN_DIR"; while [ ! -d "$ELAN_FS" ]; do ELAN_FS="$(dirname "$ELAN_FS")"; done
TARGETS="AnalogLean NetCheck netcheck"          # what `./analog prove` needs built
MATHLIB="$ROOT/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
MATHLIB_OK="$ROOT/.lake/analog-setup-mathlib-cache"
# where Mathlib's cache tool keeps the downloaded archives (its own rule: Cache/IO.lean)
ARCHIVES="${MATHLIB_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/mathlib}"
case "$ARCHIVES" in "$HOME"/*) ARCHIVES_SHOW="~/${ARCHIVES#"$HOME"/}" ;; *) ARCHIVES_SHOW="$ARCHIVES" ;; esac
have_archives() { ls "$ARCHIVES"/*.ltar >/dev/null 2>&1; }
TOOLCHAIN="$(head -1 "$ROOT/lean-toolchain")"   # leanprover/lean4:v4.36.0
STEPS=5
# sizes in MiB, measured from nothing on a 4-core / 8-thread laptop, 2026-12-15: Lean
# toolchain 3.1 GB; .lake 8.8 GB (Mathlib 7.4 GB unpacked, the build the rest); Mathlib's
# archives 0.5 GB in its cache directory; Python packages 0.3 GB. About 12.5 GB in all; the
# whole setup took about 10 minutes there (591 s: toolchain 51 s, Python packages 20 s,
# Mathlib 82 s, the Lean build 435 s).
MB_TOOLCHAIN=3200; MB_MATHLIB=7500; MB_ARCHIVES=500; MB_VENV=350; MB_BUILD=1300
export CAP_TIME="${CAP_TIME:-90m}"              # a slow line or a 2-core build: over the 30m default
export CAP_TASKS="${CAP_TASKS:-infinity}"
export CAP_MAPPED="${CAP_MAPPED:-unlimited}"

usage() { printf '%s\n' "usage: ./analog setup [--check] [--install-elan] [--jobs N] [--verbose]" >&2; exit 2; }
check=no; install_elan=no; jobs=""; verbose=no
while [ $# -gt 0 ]; do case "$1" in
  --check) check=yes; shift ;;
  --install-elan) install_elan=yes; shift ;;
  --verbose) verbose=yes; shift ;;
  --jobs) [ $# -ge 2 ] || usage; jobs="$2"; shift 2
          case "$jobs" in ''|*[!0-9]*|0*) usage ;; esac ;;
  -h|--help) sed -n '2,/^# Steps/p' "$ROOT/scripts/setup.sh" | sed '$d' | sed 's/^# \{0,1\}//'; exit 0 ;;
  *) usage ;;
esac; done

say() { printf '%s\n' "$*"; }
# run <command...>: in the repository, under the cap; the output is also kept, for limit_hint.
# Without a systemd scope cap_announce says so once (scripts/caplib.sh).
. "$ROOT/scripts/caplib.sh"
steplog="$(mktemp)"; trap 'rm -f "$steplog"' EXIT
announced=""
begin_step() {
  [ -n "$announced" ] || { cap_announce; announced=1; export CAP_FALLBACK_NOTED=1; }
  build_state=""                 # a step runs: what lake said before no longer holds
}
run() {
  local rc=0
  begin_step
  ( cd "$ROOT" && cap_guard "$ROOT/scripts/capped.sh" "$@" 2>&1 ) | tee "$steplog" || rc=$?
  return $rc
}
# quiet NAME COUNT <command...> (COUNT: yes to show the file count; no for the Mathlib step,
# whose few files are its cache tool's own): `run` for a Lean step whose output is hundreds of lines (one per file
# built, plus warnings). The whole output goes to .lake/analog-setup-NAME.log; shown are a
# count every 100 files and the lines about the download; all of it when the step fails or
# with --verbose.
quiet() {
  local name="$1" count="$2" rc=0 log; shift 2
  if [ "$verbose" = yes ]; then run "$@"; return; fi
  begin_step
  mkdir -p "$ROOT/.lake"; log="$ROOT/.lake/analog-setup-$name.log"
  say "    (the step's whole output: .lake/analog-setup-$name.log)"
  ( cd "$ROOT" && cap_guard "$ROOT/scripts/capped.sh" "$@" 2>&1 ) | tee "$log" | awk -v count="$count" '
    /^[^ ]+ \[[0-9]+\/[0-9]+\] / { n++; if (count == "yes" && n % 100 == 0) { print "    " n " files done"; fflush() }; next }
    /^(Attempting to download|Decompressed|error)/ { print "    " $0; fflush() }
    END { if (count == "yes" && n % 100) print "    " n " files done" }' || rc=$?
  cp "$log" "$steplog"
  [ $rc -eq 0 ] || { say "    the step failed; its whole output follows"; cat "$log"; }
  return $rc
}
# limit_hint: when the step that just failed could not start a thread or a process, the limits
# in force and what to raise (put into the stop message)
limit_hint() { local rc=$? h; h="$(cap_limit_hint "$steplog"; cap_stopped_hint "$rc")"; [ -z "$h" ] || printf ' %s Then' "$h"; }
stop() { say ""; say "setup: stopped: $*" >&2; exit 1; }
n=0; missing=0
head_() { n=$((n + 1)); t0=$SECONDS; printf '[%d/%d] %s: ' "$n" "$STEPS" "$1"; }
# took: after a step that did something, how long it took
elapsed() { local t=$(( SECONDS - $1 )); if [ "$t" -ge 60 ]; then printf '%d min %02d s' $((t / 60)) $((t % 60)); else printf '%d s' "$t"; fi; }
worked=no
took() { worked=yes; say "    done in $(elapsed "$t0")"; }
done_() { say "ok, already done${1:+ ($1)}"; }
# todo <what setup does, with size and time>: in --check a MISSING line; else the announcement
todo() { if [ "$check" = yes ]; then say "MISSING. setup would: $1"; missing=$((missing + 1)); else say "$1"; fi; }

have_elan() { command -v elan >/dev/null 2>&1; }
have_lake() { command -v lake >/dev/null 2>&1; }
# the pinned toolchain is installed. Asked of elan, never of lake: elan's lake downloads a
# missing toolchain when it is started. A lake that is not elan's is asked for its version.
have_toolchain() {
  if have_elan; then elan toolchain list 2>/dev/null | grep -qF "$TOOLCHAIN"
  elif have_lake; then ( cd "$ROOT" && lake --version 2>/dev/null ) | grep -qF "Lean version ${TOOLCHAIN##*:v}"
  else return 1; fi
}
# the venv runs and imports the packages doctor checks (gen/net/doctor.py, standard library only)
have_venv() {
  [ -x "$PY" ] && ( cd "$ROOT" && "$PY" -B -c 'import sys
from gen.net import doctor
sys.exit(any(lv == "MISSING" for lv, _ in doctor.python_lines()))' >/dev/null 2>&1 )
}
# Mathlib's files are there, and completely: setup's own cache step ended well, or lake finds
# the build current (a cache fetched by hand and already built on)
have_mathlib() { [ -f "$MATHLIB" ] && { [ -f "$MATHLIB_OK" ] || build_current; }; }
# lake's own rule, by content. Only with the toolchain and the packages in place: otherwise
# lake would download them.
# (asked of lake once per state: it walks every module, 10 s and more; the answer is kept
# until a step of this run changes something)
build_state=""
build_current() {
  if [ -z "$build_state" ]; then
    if have_toolchain && [ -f "$MATHLIB" ] && [ -x "$ROOT/.lake/build/bin/netcheck" ] &&
       ( cd "$ROOT" && lake build $TARGETS --no-build >/dev/null 2>&1 ); then build_state=yes
    else build_state=no; fi
  fi
  [ "$build_state" = yes ]
}
have_build() { build_current; }
# first_cpus N: the first N processors this process may run on, as a taskset list ("" when it
# may run on N or fewer anyway)
first_cpus() {
  taskset -cp $$ 2>/dev/null | sed 's/.*: *//' | tr ',' '\n' | awk -F- -v n="$1" '
    { hi = (NF > 1) ? $2 : $1; for (c = $1; c <= hi; c++) { tot++; if (tot <= n) list = list (list == "" ? "" : ",") c } }
    END { if (tot > n) print list }'
}
find_python() {
  local c
  for c in python3 python3.13 python3.12 python3.11; do
    if command -v "$c" >/dev/null 2>&1 &&
       "$c" -c 'import sys; sys.exit(sys.version_info < (3, 11))' >/dev/null 2>&1; then
      printf '%s\n' "$c"; return 0; fi
  done
  return 1
}
gb() { awk -v m="$1" 'BEGIN { printf "%.1f", m / 1024 }'; }
free_mb() { df -Pm "$1" 2>/dev/null | awk 'NR == 2 { print $4 }'; }
fs_of() { df -Pm "$1" 2>/dev/null | awk 'NR == 2 { print $1 }'; }

# ---- before any download: room and memory for the steps that are still to do
need_home=0; need_root=0; what_home=""; what_root=""
add() { [ -z "$1" ] && printf '%s' "$2" || printf '%s, %s' "$1" "$2"; }
if ! have_toolchain; then need_home=$MB_TOOLCHAIN; what_home="Lean toolchain 3.1 GB in $ELAN_SHOW"; fi
if [ ! -f "$MATHLIB" ]; then
  need_root=$((need_root + MB_MATHLIB)); what_root="Mathlib 7.4 GB in .lake"
  have_archives || { need_home=$((need_home + MB_ARCHIVES)); what_home="$(add "$what_home" "Mathlib archives 0.5 GB in $ARCHIVES_SHOW")"; }
fi
if ! have_build; then need_root=$((need_root + MB_BUILD)); what_root="$(add "$what_root" "the build 1.4 GB in .lake")"; fi
if ! have_venv; then need_root=$((need_root + MB_VENV)); what_root="$(add "$what_root" "Python packages 0.3 GB in .venv")"; fi
short=""
room() {  # <directory> <MiB needed> <what goes there>
  local free; free="$(free_mb "$1")"
  [ "$2" -gt 0 ] && [ -n "$free" ] || return 0
  if [ "$free" -lt "$2" ]; then
    short="yes"
    say "SHORT disk: $(gb "$free") GB free in $1, about $(gb "$2") GB needed there ($3)"
  else say "disk: $(gb "$free") GB free in $1, about $(gb "$2") GB needed there ($3)"; fi
}
if [ "$(fs_of "$ELAN_FS")" = "$(fs_of "$ROOT")" ]; then
  both="$what_home"; [ -z "$what_root" ] || both="$(add "$both" "$what_root")"
  room "$ROOT" $((need_home + need_root)) "$both"
else
  room "$ELAN_FS" "$need_home" "$what_home"
  room "$ROOT" "$need_root" "$what_root"
fi
if [ $((need_home + need_root)) -gt 0 ]; then
  say "time: about 10 minutes on a 4-core / 8-thread laptop (measured) when everything is still to do, most of it the Lean build; this machine has $(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1) processors"
fi
if [ -n "$short" ]; then
  [ "$check" = yes ] || stop "not enough free disk for the steps still to do (lines above); free some and rerun ./analog setup"
  missing=$((missing + 1))
fi
# memory: the build runs under capped.sh's limit; a machine with less than that limit is told
cap_mem="${CAP_MEM:-12G}"
if ! have_build && [ -r /proc/meminfo ]; then
  mem_mb="$(awk '/^MemTotal:/ { print int($2 / 1024) }' /proc/meminfo)"
  case "$cap_mem" in *[Gg]) cap_mb=$(( ${cap_mem%?} * 1024 )) ;; *) cap_mb=0 ;; esac
  [ -z "$mem_mb" ] || [ "$mem_mb" -ge "$cap_mb" ] ||
    say "note: this machine has $(gb "$mem_mb") GB of memory, less than the $cap_mem the Lean build is allowed (CAP_MEM, scripts/capped.sh): the build may be slow or run out of memory."
fi
# lake fetches Mathlib's sources with git and its prebuilt files with curl
if ! have_mathlib && [ "$check" = no ]; then
  for tool in git curl; do
    command -v "$tool" >/dev/null 2>&1 || stop "$tool not found: lake needs git and curl to fetch Mathlib. Install $tool and rerun ./analog setup"
  done
fi

# ---- 1. elan
head_ "Lean installer (elan)"
if have_elan || have_lake; then done_ "$(command -v elan || command -v lake)"
elif [ "$check" = yes ]; then
  todo "stop and ask for elan. Install it with:  $ELAN_INSTALL   (or let setup run that: ./analog setup --install-elan)"
elif [ "$install_elan" = yes ]; then
  command -v curl >/dev/null 2>&1 || stop "curl not found: install curl, or install elan yourself (https://github.com/leanprover/elan), then rerun ./analog setup"
  say "installing elan into $ELAN_SHOW with its official command (a few MB; no sudo; --no-modify-path: setup does not edit your shell profile)"
  say "    $ELAN_INSTALL --no-modify-path"
  run sh -c "$ELAN_INSTALL --no-modify-path" || stop "the elan installer failed (output above).$(limit_hint) rerun ./analog setup --install-elan"
  have_elan || stop "the elan installer ran but there is no elan in $ELAN_SHOW/bin; install elan yourself and rerun ./analog setup"
  took
else
  say "not found (looked on PATH and in $ELAN_SHOW/bin)"
  say ""
  say "elan is the Lean installer. setup installs no software unasked. Either let it:"
  say ""
  say "    ./analog setup --install-elan"
  say ""
  say "or install elan yourself (into $ELAN_SHOW, no sudo) and rerun ./analog setup:"
  say ""
  say "    $ELAN_INSTALL"
  say ""
  exit 1
fi

# ---- 2. the pinned Lean toolchain
head_ "Lean toolchain $TOOLCHAIN"
if have_toolchain; then done_
elif ! have_elan && have_lake; then
  [ "$check" = yes ] && { todo "stop: $(command -v lake) is not Lean ${TOOLCHAIN##*:v} and is not elan's; install elan"; } ||
    stop "$(command -v lake) is not Lean ${TOOLCHAIN##*:v} and there is no elan to install that version: install elan ($ELAN_INSTALL) and rerun ./analog setup"
else
  todo "download it with elan, about 3.1 GB into $ELAN_SHOW"
  if [ "$check" = no ]; then
    run elan toolchain install "$TOOLCHAIN" || stop "elan toolchain install $TOOLCHAIN failed (output above).$(limit_hint) rerun ./analog setup"
    have_toolchain || stop "elan does not list $TOOLCHAIN after installing it (elan toolchain list)"
    took
  fi
fi

# ---- 3. Python environment
head_ "Python environment .venv with requirements.txt"
if have_venv; then done_
else
  todo "create .venv and pip install -r requirements.txt (sympy, numpy, scipy, pytest; about 0.3 GB)"
  if [ "$check" = no ]; then
    if [ ! -x "$PY" ]; then
      base="$(find_python)" || stop "no Python 3.11 or newer found (python3; tested with 3.12): install it and rerun ./analog setup"
      existed=no; [ ! -e "$ROOT/.venv" ] || existed=yes
      if ! "$base" -m venv "$ROOT/.venv"; then
        [ "$existed" = yes ] || rm -rf "$ROOT/.venv"
        stop "$base -m venv .venv failed (output above). On Debian and Ubuntu the venv module is a package of its own (python3-venv); install it and rerun ./analog setup"
      fi
    fi
    run "$PY" -m pip install -q -r requirements.txt ||
      stop ".venv/bin/python -m pip install -r requirements.txt failed (output above).$(limit_hint) rerun ./analog setup (if .venv itself is broken, remove it first)"
    have_venv || stop "the packages are installed but .venv/bin/python -m gen.net.doctor still reports a problem; run ./analog doctor"
    took
  fi
fi

# ---- 4. Mathlib, prebuilt
head_ "Prebuilt Mathlib (.lake)"
if have_mathlib; then done_
else
  if [ -f "$MATHLIB" ]; then todo "lake exe cache get: complete the prebuilt Mathlib in .lake (an earlier download may have been interrupted; only what is missing is fetched)"
  elif have_archives; then todo "lake exe cache get: unpack prebuilt Mathlib, about 7.4 GB into .lake, from the archives already in $ARCHIVES_SHOW (about 1 min; a missing archive is downloaded)"
  else todo "lake exe cache get: download prebuilt Mathlib (archives of about 0.5 GB into $ARCHIVES_SHOW) and unpack it, about 7.4 GB into .lake, 1-2 min"; fi
  if [ "$check" = no ]; then
    quiet mathlib no lake exe cache get || stop "lake exe cache get failed (output above).$(limit_hint) rerun ./analog setup"
    [ -f "$MATHLIB" ] || stop "lake exe cache get ended without Mathlib's files in .lake; rerun ./analog setup"
    : > "$MATHLIB_OK"
    took
  fi
fi

# ---- 5. what `./analog prove` needs built
head_ "Lean build of the checker"
if have_build; then done_
else
  cpus=""
  if [ -n "$jobs" ]; then
    command -v taskset >/dev/null 2>&1 || stop "--jobs needs taskset (util-linux) to hold the build to $jobs processors; install it or run setup without --jobs"
    cpus="$(first_cpus "$jobs")"
  fi
  todo "lake build $TARGETS: the longest step, about 7 of the 10 minutes on the reference laptop${cpus:+ (on at most $jobs processors: $cpus)}"
  if [ "$check" = no ]; then
    if [ -n "$cpus" ]; then quiet build yes taskset -c "$cpus" lake build $TARGETS
    else quiet build yes lake build $TARGETS; fi || stop "lake build $TARGETS failed (output above).$(limit_hint) rerun ./analog setup"
    took
  fi
fi

# ---- the PATH line, for a caller who wants to run lake without ./analog
if have_lake && ! PATH="$CALLER_PATH" command -v lake >/dev/null 2>&1; then
  say ""
  say "note: lean and lake are in $(dirname "$(command -v lake)"), which is not on your PATH. ./analog finds them"
  if grep -qsF "${ELAN_DIR#"$HOME"/}" "$HOME/.profile" "$HOME/.bash_profile" "$HOME/.bashrc" "$HOME/.zshenv" "$HOME/.zprofile"; then
    say "there by itself. To run lake yourself, open a new login shell (your shell profile already names $ELAN_SHOW)."
  else
    say "there by itself. To run lake yourself, add this line to your shell profile (~/.profile):"
    if [ "$ELAN_DIR" = "$HOME/.elan" ]; then say "    export PATH=\"\$HOME/.elan/bin:\$PATH\""
    else say "    export PATH=\"$ELAN_DIR/bin:\$PATH\""; fi
  fi
fi

if [ "$check" = yes ]; then
  say ""
  if [ "$missing" -eq 0 ]; then say "setup --check: nothing to do (./analog doctor runs every check)"; exit 0; fi
  say "setup --check: $missing to do; nothing was changed. Run: ./analog setup"
  exit 1
fi

# ---- doctor, and the next command
say ""
say "Checking the result (./analog doctor):"
ANALOG_FROM_SETUP=1 "$ROOT/analog" doctor || stop "the steps above are done, but ./analog doctor is not satisfied: each MISSING line above names its fix"
next="./analog example"
[ "$CALLER_DIR" = "$ROOT" ] || next="$ROOT/analog example"
say ""
if [ "$worked" = yes ]; then say "setup: ready in $(elapsed 0). For a first proof (the shipped amplifier example), type:"
else say "setup: ready. For a first proof (the shipped amplifier example), type:"; fi
say ""
say "    $next"
