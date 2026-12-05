/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 34: their reduction, placed on your grid.
Source: M. Rubinstein, plan of the shortened proof, v1.5 (27 November 2026), steps 1 to 3.
Their proof weighs prime powers by Λ(n)(1 − χ(n)), where χ is the character of an imaginary
quadratic field: an « inert » prime (χ = −1) weighs at its odd powers, nothing at its even
powers; a « split » prime (χ = 1) never weighs. They then ask for a one-sided bound on the sum
of these weights, and Landau (1905) carries that bound into the continuation.

Here the same weight is set for conductor 3, the conductor of your grid: the inert primes are 2
and the rail of 5, the split primes are the rail of 7.

(a) `five_rail_is_inert`: a prime beyond 3 with character −1 is on the rail of 5 (6k + 5).
(b) `weight_nonneg`: every place weighs zero or more; no weight below the axis.
(c) `five_rail_weighs_at_odd_powers`: an odd power of a prime of the rail of 5 weighs 2 log p.
(d) `five_rail_square_weighs_nothing`: an even power of a prime of the rail of 5 weighs nothing,
    and the square lands on the rail of 7.
(e) `seven_rail_weighs_nothing`: the powers of a prime of the rail of 7 never weigh.
(f) `RailBound`: the one-sided bound, written as a definition, with no theorem asserting it.
    This is the exact place where their theorems A, B and C are plugged in. In the corpus, the
    proof of this bound is in La preuve par projection d'échelle v1.3; it is not yet
    written in Lean.
-/
import Mathlib

open ArithmeticFunction Finset Real

namespace Bastos.ARC.Riemann34

/-- The character of conductor 3: 1 on the rail of 7, −1 on the rail of 5 and on 2, 0 on the axis. -/
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- The weight of their proof, at conductor 3. -/
noncomputable def weight (n : ℕ) : ℝ := vonMangoldt n * (1 - (chi3 n : ℝ))

/-- The powers of 2, read on the block of 3: 1 at even ranks, 2 at odd ranks. -/
theorem two_power (h : ℕ) : 2 ^ h % 3 = if h % 2 = 0 then 1 else 2 := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- (a) A prime beyond 3 with character −1 is on the rail of 5. -/
theorem five_rail_is_inert (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (hc : chi3 p = -1) :
    p % 6 = 5 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  unfold chi3 at hc
  split_ifs at hc <;> omega

/-- (b) No weight below the axis. -/
theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  apply mul_nonneg vonMangoldt_nonneg
  have : chi3 n ≤ 1 := by unfold chi3; split_ifs <;> norm_num
  have : (chi3 n : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

/-- (c) The rail of 5 weighs at its odd powers: 2 log p. -/
theorem five_rail_weighs_at_odd_powers (p h : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (hh : h % 2 = 1) :
    weight (p ^ h) = 2 * Real.log p := by
  have hh0 : h ≠ 0 := by omega
  have hc : chi3 (p ^ h) = -1 := by
    have : p ^ h % 3 = 2 := by
      rw [Nat.pow_mod, h2, two_power, if_neg (by omega)]
    unfold chi3; rw [if_neg (by omega), if_pos this]
  unfold weight
  rw [vonMangoldt_apply_pow hh0, vonMangoldt_apply_prime hp, hc]
  push_cast; ring

/-- (d) The even powers of the rail of 5 weigh nothing, and the square lands on the rail of 7. -/
theorem five_rail_square_weighs_nothing (p k : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (hk : k ≠ 0) :
    weight (p ^ (2 * k)) = 0 ∧ p ^ 2 % 3 = 1 := by
  have hc : p ^ (2 * k) % 3 = 1 := by
    rw [Nat.pow_mod, h2, two_power, if_pos (by omega)]
  refine ⟨?_, ?_⟩
  · unfold weight chi3
    rw [if_pos hc]; push_cast; ring
  · rw [Nat.pow_mod, h2]

/-- (e) The rail of 7 never weighs. -/
theorem seven_rail_weighs_nothing (p h : ℕ) (h1 : p % 3 = 1) : weight (p ^ h) = 0 := by
  have hc : p ^ h % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; norm_num
  unfold weight chi3
  rw [if_pos hc]; push_cast; ring

/-- The weighted sum of their proof, at conductor 3: S(y) = Σ_{n ≤ y} weight(n) (1/n − 1/y). -/
noncomputable def S (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, weight n * (1 / (n : ℝ) - 1 / y)

/-- (f) The one-sided bound, set as a definition: no theorem here asserts it. -/
def RailBound : Prop :=
  ∃ c : ℝ, ∀ ε > 0, ∃ y₀ : ℝ, ∀ y ≥ y₀, S y - Real.log y - c ≤ y ^ (-(1 : ℝ) / 2 + ε)

/-- The witnesses: 5 and 11 are on the rail of 5; 7 and 13 on the rail of 7; 25 and 121 fall back on the rail of 7. -/
theorem witnesses_34 :
    chi3 5 = -1 ∧ chi3 11 = -1 ∧ chi3 2 = -1 ∧ chi3 7 = 1 ∧ chi3 13 = 1 ∧ chi3 25 = 1 ∧
    chi3 121 = 1 ∧ chi3 9 = 0 := by
  decide

-- French names kept as aliases (cited in earlier documents).
alias poids := weight
alias deux_puissance := two_power
alias rail_du_cinq_est_inerte := five_rail_is_inert
alias poids_sans_signe := weight_nonneg
alias rail_du_cinq_pese_aux_impairs := five_rail_weighs_at_odd_powers
alias carre_du_cinq_ne_pese_pas := five_rail_square_weighs_nothing
alias rail_du_sept_ne_pese_pas := seven_rail_weighs_nothing
alias BorneDuRail := RailBound
alias temoins_34 := witnesses_34

end Bastos.ARC.Riemann34

#print axioms Bastos.ARC.Riemann34.two_power
#print axioms Bastos.ARC.Riemann34.five_rail_is_inert
#print axioms Bastos.ARC.Riemann34.weight_nonneg
#print axioms Bastos.ARC.Riemann34.five_rail_weighs_at_odd_powers
#print axioms Bastos.ARC.Riemann34.five_rail_square_weighs_nothing
#print axioms Bastos.ARC.Riemann34.seven_rail_weighs_nothing
#print axioms Bastos.ARC.Riemann34.witnesses_34
