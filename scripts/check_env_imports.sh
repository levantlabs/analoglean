#!/usr/bin/env bash
# Layout rule: files under AnalogLean/Env/ may import only Mathlib, AnalogLean.FoldedCascode,
# AnalogLean.FCSizes and other AnalogLean.Env.* modules (never Mosfet, BetaMultiplier, Models).
cd "$(dirname "$0")/.." || exit 2
if [ ! -d AnalogLean/Env ]; then
  echo "check_env_imports: directory AnalogLean/Env not found in $(pwd)" >&2
  exit 2
fi
status=0
while IFS= read -r hit; do
  line=${hit#*:*:}
  mod=$(echo "$line" | sed -E 's/^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+//; s/[[:space:]].*$//')
  case "$mod" in
    Mathlib|Mathlib.*|AnalogLean.FoldedCascode|AnalogLean.FCSizes|AnalogLean.Env.*) ;;
    *) echo "$hit"; status=1 ;;
  esac
done < <(grep -rnE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]' AnalogLean/Env --include='*.lean')
exit $status
