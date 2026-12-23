#!/bin/sh
# test.sh: both solvers must give every term published in the OEIS before this project (22 Dec 2026)
cd "$(dirname "$0")"; ok=1
t() { p=$1; n=1; shift; for want in "$@"; do if [ $n -gt 2 ]; then
  rm -rf work/test; got=$(./run.sh src/bin/$p prove $n $n $want 23 work/test | tail -1); low=NONE
  rm -rf work/test; low=$(./run.sh src/bin/$p prove $n $n $((want-1)) 23 work/test | tail -1)
  case "$got|$low" in "MIN $n $n = $want "*"|NONE "*) echo "ok   $p $n $want";; *) echo "FAIL $p $n $want: $got | $low"; ok=0;; esac; fi; n=$((n+1)); done; }
t ijam 0 0 3 4 5 7 9 13 16 20 24 28
t vjam 0 1 2 3 4 6 8 11 14 18 21 25 30 35 40
rm -rf work/test; [ $ok = 1 ] && echo "ALL KNOWN TERMS REPRODUCED"
