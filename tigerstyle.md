# TigerStyle for Lean

Write mathematics that a reader can check twice: first by reading the statement, then by following the proof. Lean checks that the proof inhabits the type. The reader checks that the type says what we meant.

This is an adaptation of [TigerBeetle’s TigerStyle](https://github.com/tigerbeetle/tigerbeetle/blob/main/docs/TIGER_STYLE.md) for Lean 4. In order of priority: protect the mathematical claim, keep checking costs predictable, and make the next change easy to review.

## Read the statement before the proof

Translate the declaration back into ordinary mathematics without looking at the proof. Compare that reading with the source. Pay particular attention to which witnesses can depend on which inputs.

```lean
def Pointwise (P : Nat → Nat → Prop) : Prop := ∀ n, ∃ k, P n k
def Uniform (P : Nat → Nat → Prop) : Prop := ∃ k, ∀ n, P n k

example : Pointwise (fun n k => n ≤ k) := fun n => ⟨n, Nat.le_refl n⟩

example : ¬ Uniform (fun n k => n ≤ k) := by
  rintro ⟨k, bound⟩
  exact Nat.not_succ_le_self k (bound (k + 1))
```

The same relation separates the two claims. Keep a small example like this when a plausible change to a definition would silently weaken the result.

- Check zero, the empty case, and equality at a strict boundary. On `Nat`, `2 - 3 = 0`. Choose the number system before rearranging an inequality.
- If a result promises a maximum, prove that some element attains it. A bound alone also holds for an empty set.
- Make unfinished steps explicit hypotheses of conditional theorems. Discharge them in the final theorem. Keep exploratory `sorry` and `admit` out of verified modules.

## Give each proof a visible argument

Use a direct term for a direct implication, `calc` for a chain of equalities or inequalities, and `have` to name a step the reader must remember. State the type of a pivotal intermediate claim so a later edit fails where the reasoning changed.

```lean
theorem middle_eq {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a) :
    b = a := by
  have hba : b ≤ a := Nat.le_trans hbc hca
  exact Nat.le_antisymm hba hab

#check middle_eq
#print axioms middle_eq
```

Use standard mathematical letters for nearby objects. Name a longer-lived hypothesis for its role, such as `injective` or `upperBound`. Follow the surrounding library’s naming conventions for public declarations.

Split a proof when a step has an independent mathematical meaning or needs a different set of hypotheses. Keep a one-use calculation local. A line limit is a poor reason to make readers jump between files.

Use docstrings to record conventions, the source of a result, or a surprising restriction. Inside proofs, explain why a witness works or why a case split is necessary. Let the tactics describe the mechanics.

## Bound the cost of change

- Search the existing library before proving a new lemma. Import the smallest practical modules that provide the declarations you use.
- Keep notation, instances, and simplification rules local until other users need them. Before adding a global `@[simp]` lemma, identify the normal form it should produce.
- Use automation for a recognizable goal. If a proof depends on unrelated simplification rules, try `simp only` with the relevant lemmas. If search is slow, isolate the expensive step and measure it before raising `maxHeartbeats`.
- Keep general results independent of applications. Move a lemma into a shared library when you can state its useful interface without importing the problem that motivated it.

## Make each commit independently checkable

Commit one working mathematical step at a time. Separate a change to the claim from a proof refactor so a reviewer can see whether the result got weaker. Keep mechanical file moves separate from both.

Build the affected targets and their callers with the pinned toolchain and dependencies. For a published result, import the public module in a fresh file and run `#check` and `#print axioms` on the final theorem, as above.

Read both outputs. `#check` exposes remaining hypotheses. `#print axioms` reports transitive axiom dependencies. Standard Lean mathematics commonly uses `propext`, `Classical.choice`, and `Quot.sound`. Investigate anything else, especially `sorryAx` or a dependency on native evaluation, before claiming verification.

Record the source revision and the command that reproduces the check. Credit earlier results separately from the formalization. A successful build establishes neither fidelity to the original question nor priority.
