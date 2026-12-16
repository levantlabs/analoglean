# Shared by `analog` and scripts/setup.sh (sourced): what they tell scripts/capped.sh, and what
# they tell the user about it.
#
# Without a systemd user scope capped.sh can only limit address space per process (ulimit -v:
# CAP_MEM + CAP_MAPPED). Lean reserves about 1 GiB of address space for every thread (measured
# on Lean 4.36.0, 2026-12-15: 10 threads 10.0 GiB, 59 threads 62.1 GiB), and lake and lean start
# threads per processor, so capped.sh's own CAP_MAPPED default (8G) stops them with "failed to
# create thread: Resource temporarily unavailable" (seen in lake's parallel build on an
# 8-processor machine under 20 GiB). `./analog` therefore sets CAP_MAPPED by the number of
# processors, unless the caller set it. With a scope nothing here changes anything.

# cap_fallback: status 0 when capped.sh will use its fallback (no systemd user scope)
cap_fallback() { ! systemd-run --user --scope --quiet --collect true >/dev/null 2>&1; }

# cap_default_mapped: the CAP_MAPPED `./analog` uses in the fallback: 6G per processor, at
# least 64G. Measured on an 8-processor machine: the lake process of a healthy `lake build`
# has 24.5 GiB of address space with 22 threads and 0.3 GiB resident, about 3 GiB per
# processor; the default is twice that. (Address space is not memory: reserving it uses none.)
cap_default_mapped() {
  local n="${CAP_PROCESSORS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}"
  local g=$(( 6 * n )); [ "$g" -ge 64 ] || g=64
  printf '%sG\n' "$g"
}

# cap_announce: in the fallback, set the default, silence capped.sh's own long note and say
# once, in one line, what holds on this machine
cap_announce() {
  cap_fallback || return 0
  export CAP_MAPPED="${CAP_MAPPED:-$(cap_default_mapped)}" CAP_FALLBACK_NOTED=1
  local lim="address space ${CAP_MEM:-12G} + $CAP_MAPPED per process"
  [ "$CAP_MAPPED" != unlimited ] || lim="no address-space limit"
  printf '%s\n' "note: no systemd user scope on this machine: memory is not capped for this command (only a time limit; $lim; scripts/capped.sh)" >&2
}

# cap_limit_hint LOG: when the output in LOG shows that a thread or process could not be
# created, one line with the limits in force and what to raise; else nothing
cap_limit_hint() {
  grep -qiE 'failed to create thread|Resource temporarily unavailable|cannot fork|Cannot allocate memory' "$1" 2>/dev/null || return 0
  local u; u="ulimit -u $(ulimit -u) (processes of this user, other jobs included)"
  if cap_fallback; then
    printf '%s\n' "A limit stopped this step from starting a thread or process. In force: CAP_MEM=${CAP_MEM:-12G}, CAP_MAPPED=${CAP_MAPPED:-8G} (address space per process is their sum; Lean needs about 1 GiB of it per thread), $u. Raise CAP_MAPPED (CAP_MAPPED=unlimited removes the limit) and rerun."
  else
    printf '%s\n' "A limit stopped this step from starting a thread or process. In force: CAP_TASKS=${CAP_TASKS:-400} (processes and threads of the step), CAP_MEM=${CAP_MEM:-12G}, $u. Raise CAP_TASKS (CAP_TASKS=infinity removes the limit) and rerun."
  fi
}

# cap_guard COMMAND...: run COMMAND in a session of its own and, when it ends (however: a
# failure, a signal to this shell, success), end every process it left behind: first TERM,
# then KILL. Without a systemd scope nothing else reaps them (an aborted `lake build` left its
# lean workers running). Call it in a subshell (it sets traps); its status is the command's.
cap_guard() {
  local pid rc=0 i
  setsid "$@" &
  pid=$!
  trap 'kill -TERM -- "-$pid" 2>/dev/null' INT TERM HUP
  wait "$pid" || rc=$?
  trap - INT TERM HUP
  if kill -0 -- "-$pid" 2>/dev/null; then
    kill -TERM -- "-$pid" 2>/dev/null
    for i in 1 2 3 4 5 6 7 8 9 10; do kill -0 -- "-$pid" 2>/dev/null || break; sleep 0.2; done
    kill -KILL -- "-$pid" 2>/dev/null || true
  fi
  return $rc
}

# cap_longer LIMIT: twice a time limit in timeout's spelling (30m -> 60m, 90 -> 180); 4h when
# the spelling is not a whole number with an optional s, m, h or d
cap_longer() {
  local t="${1:-30m}" n u
  n="${t%[smhd]}"; u="${t#"$n"}"
  case "$n" in ''|*[!0-9]*) printf '4h\n' ;; *) printf '%s%s\n' "$(( n * 2 ))" "$u" ;; esac
}

# cap_stopped STATUS: status 0 when STATUS is what scripts/capped.sh gives for a step it
# stopped (timeout's 124: the time limit; 137: killed, by the memory limit or because the step
# ignored the time limit). Such a step was not judged.
cap_stopped() { [ "$1" -eq 124 ] || [ "$1" -eq 137 ]; }

# cap_stopped_hint STATUS: for such a status, one line saying that the step was stopped, not
# judged, and which limit to raise; else nothing
cap_stopped_hint() {
  local t="${CAP_TIME:-30m}"
  case "$1" in
    124) printf '%s\n' "The time limit stopped this step while it was still running (CAP_TIME=$t). That is not a verdict. Set a longer limit, for example CAP_TIME=$(cap_longer "$t")." ;;
    137) printf '%s\n' "This step was killed (status 137): by the memory limit (CAP_MEM=${CAP_MEM:-12G}), or after the time limit (CAP_TIME=$t) because it did not stop. That is not a verdict. Raise the limit that applies (CAP_MEM or CAP_TIME)." ;;
  esac
}
