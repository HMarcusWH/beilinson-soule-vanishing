#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp generic.py family.py check_family.py replay.py classify.py inversion.py check_inversion.py Transfer.lean "$work/"
(
  cd "$work"
  python3 replay.py > results.json
  python3 classify.py
  python3 inversion.py
  python3 check_inversion.py > independent.txt
  python3 family.py > family.txt
  python3 generic.py > generic.txt
  python3 check_family.py > family_check.txt
  "${LEAN:-lean}" Transfer.lean > lean-log.txt
)
for f in generic.txt family_lifts.json family_check.txt family.txt results.json orbits.json inversion.json independent.txt lean-log.txt; do
  cmp "$work/$f" "$f"
done
echo 'PASS: regenerated all outputs and compared them byte for byte'
