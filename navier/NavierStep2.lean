/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Navier–Stokes, step 2 · The invented division has no floor; the grain stops it

Their blow-up object is a self-similar field: the scaling `u ↦ λ·u(λ x, λ² t)` divides the length
by a factor at each turn. This step reads that division on the integers, with no Mathlib. These are
arithmetic statements about division on `ℕ`; they carry the corpus reading, they do not formalise
fluid dynamics.

(a) `the_division_passes_any_depth`: for a factor `b ≥ 2`, the depth `bⁿ` exceeds any bound; the
    cell `1/bⁿ` passes under any floor. The division of their invention never ends.
(b) `a_finite_quantity_reaches_nothing`: any finite quantity `E`, divided by `bⁿ`, reaches `0` per
    cell in finite steps (below `1`, the grain, is `0`). Divided enough, the energy flattens.
(c) `nothing_is_created_nor_lost`: `k·(E / k) + E % k = E`. Dividing keeps the whole: the shares
    plus what stays equal the start. Nothing created, nothing lost.
-/

namespace Bastos.ARC.Navier2

/-- Depth grows past itself: `n < bⁿ` for `b ≥ 2`. -/
theorem lt_pow (b : Nat) (hb : 2 ≤ b) : ∀ n, n < b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hsucc : b ^ (k + 1) = b ^ k * b := Nat.pow_succ b k
    have hmul : 2 * b ^ k ≤ b ^ k * b := by
      rw [Nat.mul_comm (b ^ k) b]
      exact Nat.mul_le_mul hb (Nat.le_refl (b ^ k))
    omega

/-- (a) The division passes any depth: the cell under any floor. -/
theorem the_division_passes_any_depth (b : Nat) (hb : 2 ≤ b) (N : Nat) : ∃ n, N < b ^ n :=
  ⟨N + 1, by have h := lt_pow b hb (N + 1); omega⟩

/-- (b) A finite quantity divided enough reaches nothing per cell. -/
theorem a_finite_quantity_reaches_nothing (b : Nat) (hb : 2 ≤ b) (E : Nat) :
    ∃ n, E / b ^ n = 0 := by
  obtain ⟨n, hn⟩ := the_division_passes_any_depth b hb E
  exact ⟨n, Nat.div_eq_of_lt hn⟩

/-- (c) Dividing keeps the whole: nothing created, nothing lost. -/
theorem nothing_is_created_nor_lost (E k : Nat) : k * (E / k) + E % k = E :=
  Nat.div_add_mod E k

#print axioms the_division_passes_any_depth
#print axioms a_finite_quantity_reaches_nothing
#print axioms nothing_is_created_nor_lost

end Bastos.ARC.Navier2
