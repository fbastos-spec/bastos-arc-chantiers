/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 16: restitution of the delfines and preservation of the boundaries.
-/
import RiemannEtape15

namespace Bastos.ARC.Riemann16

/-- The first N turns, without erasing the first one. -/
def restitution {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 0
  | n + 1 => restitution x n + x ^ (n + 1)

/-- The compensation preserves exactly the two boundaries. -/
theorem boundary_compensation {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) * restitution x n = x - x ^ (n + 1) := by
  induction n with
  | zero => simp [restitution]
  | succ n ih =>
    rw [restitution, mul_add, ih, pow_succ x (n + 1)]
    ring

/-- Restitution concatenates without losing the turn witnesses. -/
theorem union_of_turns {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    restitution x (m + n) = restitution x m + x ^ m * restitution x n := by
  induction n with
  | zero => simp [restitution]
  | succ n ih =>
    rw [Nat.add_succ, restitution, restitution, ih]
    rw [show m + n + 1 = m + (n + 1) by omega, pow_add]
    ring

/-- The family is nonzero when the first turn is nonzero
    and the last factor does not return to one. -/
theorem restitution_ne_zero {K : Type*} [Field K] (x : K) (n : ℕ)
    (hx : x ≠ 0) (hn : x ^ n ≠ 1) : restitution x n ≠ 0 := by
  intro hz
  have h := boundary_compensation x n
  rw [hz, mul_zero, pow_succ] at h
  have he : x * (1 - x ^ n) = 0 := by
    linear_combination -h
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)).symm

/-- Finite junction with the family whose two weights are extinguished. -/
theorem restitution_and_extinction (p q r n : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (x : ℂ) :
    ArithmeticFunction.moebius ((p * q) ^ (r + 2)) = 0 ∧
    ArithmeticFunction.vonMangoldt ((p * q) ^ (r + 2)) = 0 ∧
    (1 - x) * restitution x n = x - x ^ (n + 1) := by
  have h := Riemann15.delfines_double_extinction p q r hp hq hne
  exact ⟨h.1, h.2.1, boundary_compensation x n⟩

-- French names kept as aliases (cited in earlier documents).
alias compensation_des_bords := boundary_compensation
alias reunion_des_tours := union_of_turns
alias restitution_non_nulle := restitution_ne_zero
alias restitution_et_extinction := restitution_and_extinction

end Bastos.ARC.Riemann16

#print axioms Bastos.ARC.Riemann16.boundary_compensation
#print axioms Bastos.ARC.Riemann16.union_of_turns
#print axioms Bastos.ARC.Riemann16.restitution_ne_zero
#print axioms Bastos.ARC.Riemann16.restitution_and_extinction
