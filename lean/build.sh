#!/bin/sh
# Builds the three files with plain Lean (no Mathlib); prints the axioms used by the theorem.
cd "$(dirname "$0")"; export LEAN_PATH=.
lean -o Cert.olean Cert.lean && lean -o Check.olean Check.lean && lean -o Main.olean Main.lean && { [ ! -f Counter.lean ] || { lean Counter.lean && lean Counter2.lean; }; }
