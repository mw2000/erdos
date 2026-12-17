#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

fail() {
  echo "verify: FAILED: $*" >&2
  exit 1
}

for path in Mathematics Research; do
  [ -e "$path" ] || fail "missing $path"
done

echo "verify: checking that Mathematics does not import Research"
# Lean allows one module per import line, optionally after `public` or `meta`.
research_import='^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?Research([.[:space:]]|$)'
if grep -rEn --include='*.lean' "$research_import" Mathematics; then
  fail "shared modules must not import Research"
fi

echo "verify: checking for placeholders"
# Conservative: the words are also rejected in comments.
if grep -rEnw --include='*.lean' 'sorry|admit' Mathematics Research; then
  fail "placeholders must not appear in Lean sources"
fi

echo "verify: building Mathematics and Research"
lake build --wfail Mathematics Research || fail "lake build"

echo "verify: checking Erdos336Real.problem336_and_least"
lake env lean --stdin <<'LEAN' || fail "public theorem check"
import Lean.Elab.Command
import Research.Erdos.P0336.Solution

-- Elaboration fails unless the theorem proves exactly this statement.
example : Erdos336.Problem336 ∧ Erdos336.ProblemLeast :=
  Erdos336Real.problem336_and_least

#check Erdos336Real.problem336_and_least
#print axioms Erdos336Real.problem336_and_least

-- `sorry` adds `sorryAx`, and `native_decide` adds an axiom per use.
open Lean in
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for name in ← collectAxioms ``Erdos336Real.problem336_and_least do
    unless standard.contains name do
      throwError "unexpected axiom {name}"
LEAN

echo "verify: ok"
