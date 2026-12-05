/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 28: Euler's compensation, finite before being infinite.
We start from a finite integer, before any passage to infinity.

(a) `finite_compensation`: the Möbius sum over the divisors of n is 1 if n = 1, and 0 otherwise.
(b) `mobius_pascal`: for n ≠ 0, this sum is the alternating sum over the subsets of the distinct
    prime founders of n: each subset of j founders weighs (−1)^j.
(c) `alternating_pascal`: on a Pascal row k ≥ 1, the alternating sum of the coefficients is 0.
(d) `compensation_35`: 1 − 2 + 1 = 0 (Pascal row 2), and the Möbius sum over the divisors of 35 is 0.
(e) `compensation_385`: 1 − 3 + 3 − 1 = 0 (row 3), and the Möbius sum over the divisors of 385 is 0.
(f) `powers_not_distinguished`: for all ranks a, b ≥ 1, the compensation of 5^a × 7^b is that of 35:
    the exponents are not read. 5 and 25 compensate alike; 35 and 1 225 compensate alike.
(g) `pascal_row7_centre_35`: the row with eight positions (row 7) carries 35 at its two central places,
    around the empty centre, and its alternating sum is 0.
(h) `finite_junction`: the finite compensation is the exact coefficient of the Dirichlet product μ * ζ = 1.
(b') `divisor_of_subset`, `subset_of_divisor`: the term-by-term correspondence between subsets of
    the founders and squarefree divisors, with weight (−1)^j.
(f') `same_founders`: 5^a × 7^b and 35 have the same founders, hence the same profile of contributions.
(g') `native_pascal_centre`: their centre 7/2 (indexing from 0), our centre 9/2 (positions 1 to 8).
(i) `euler_closure`: where their series converges absolutely (Re s > 1), zeta times the Möbius series is 1.
What the compensation does not distinguish: the exponents (f). What it keeps: the number of
distinct founders, through the Pascal row (b). We do not presuppose that this loss invalidates the
passage to infinity: (h) and (i) state the exact junction, to be examined at the next step.
-/
import Mathlib

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

namespace Bastos.ARC.Riemann28

/-- (a) The finite compensation. -/
theorem finite_compensation (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- (c) Alternating Pascal: on every row k ≥ 1, the alternating sum is 0. -/
theorem alternating_pascal (k : ℕ) (hk : k ≠ 0) :
    ∑ j ∈ range (k + 1), ((-1) ^ j * k.choose j : ℤ) = 0 := by
  rw [Int.alternating_sum_range_choose, if_neg hk]

/-- (b) Möbius Pascal: the compensation is the alternating sum over the subsets
    of the distinct prime founders. -/
theorem mobius_pascal (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = ∑ s ∈ n.primeFactors.powerset, (-1 : ℤ) ^ s.card := by
  rw [finite_compensation]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [if_neg (by omega), sum_powerset_neg_one_pow_card_of_nonempty
      (Nat.nonempty_primeFactors.mpr h1)]
  · have : n = 1 := by omega
    subst this
    simp

/-- (d) The 35: 1 − 2 + 1 = 0. -/
theorem compensation_35 :
    (1 : ℤ) - 2 + 1 = 0 ∧ ∑ d ∈ (35 : ℕ).divisors, (μ d : ℤ) = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [finite_compensation]; norm_num

/-- (e) The 385: 1 − 3 + 3 − 1 = 0. -/
theorem compensation_385 :
    (1 : ℤ) - 3 + 3 - 1 = 0 ∧ ∑ d ∈ (385 : ℕ).divisors, (μ d : ℤ) = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [finite_compensation]; norm_num

/-- (f) The exponents are not read: 5^a × 7^b compensates like 35, for all a, b ≥ 1. -/
theorem powers_not_distinguished (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ d ∈ (5 ^ a * 7 ^ b).divisors, (μ d : ℤ) = ∑ d ∈ (35 : ℕ).divisors, (μ d : ℤ) := by
  rw [finite_compensation, finite_compensation]
  have h5 : 5 ≤ 5 ^ a := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h7 : 1 ≤ 7 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have : 5 ^ a * 7 ^ b ≠ 1 := by nlinarith
  rw [if_neg this, if_neg (by norm_num)]

/-- (f) 5 and 25 compensate alike; 35 and 1 225 compensate alike. -/
theorem squares_not_distinguished :
    ∑ d ∈ (5 : ℕ).divisors, (μ d : ℤ) = ∑ d ∈ (25 : ℕ).divisors, (μ d : ℤ) ∧
    ∑ d ∈ (35 : ℕ).divisors, (μ d : ℤ) = ∑ d ∈ (1225 : ℕ).divisors, (μ d : ℤ) := by
  simp only [finite_compensation]; norm_num

/-- (g) The row with eight positions carries 35 at its two central places, and its alternating sum is 0. -/
theorem pascal_row7_centre_35 :
    Nat.choose 7 3 = 35 ∧ Nat.choose 7 4 = 35 ∧ (3 + 4 : ℚ) / 2 = 7 / 2 ∧
    ∑ j ∈ range 8, ((-1) ^ j * (7 : ℕ).choose j : ℤ) = 0 := by
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  exact alternating_pascal 7 (by norm_num)

/-- (h) The finite junction: the compensation is the exact coefficient of the Dirichlet product μ * ζ = 1. -/
theorem finite_junction (n : ℕ) :
    (μ * ζ : ArithmeticFunction ℤ) n = ∑ d ∈ n.divisors, (μ d : ℤ) ∧
    (μ * ζ : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n := by
  exact ⟨coe_mul_zeta_apply, by rw [moebius_mul_coe_zeta]⟩

/-- (i) Euler's closure: where the series converges absolutely, zeta times Möbius is 1. -/
theorem euler_closure {s : ℂ} (hs : 1 < s.re) : riemannZeta s * L ↗μ s = 1 := by
  rw [← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs


/-- (b') Term-by-term correspondence, direction 1: each subset of founders gives a divisor
    of n, which has exactly these founders, and whose Möbius weight is (−1)^(number of founders). -/
theorem divisor_of_subset (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p) ∣ n ∧ (∏ p ∈ s, p).primeFactors = s ∧
    (μ (∏ p ∈ s, p) : ℤ) = (-1) ^ s.card := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
  refine ⟨(Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd n), Nat.primeFactors_prod hprime, ?_⟩
  rw [isMultiplicative_moebius.map_prod_of_prime s hprime,
    Finset.prod_congr rfl (fun p hp => moebius_apply_prime (hprime p hp))]
  simp

/-- (b') Term-by-term correspondence, direction 2: each squarefree divisor of n is the product
    of its founders, which are founders of n. -/
theorem subset_of_divisor (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hsq : Squarefree d) :
    d.primeFactors ⊆ n.primeFactors ∧ ∏ p ∈ d.primeFactors, p = d :=
  ⟨Nat.primeFactors_mono hd hn, Nat.prod_primeFactors_of_squarefree hsq⟩

/-- (f') Same profile: 5^a × 7^b has the same founders as 35, hence (by the correspondence)
    the same nonzero contributions, 1, 5, 7, 35. -/
theorem same_founders (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (5 ^ a * 7 ^ b).primeFactors = (35 : ℕ).primeFactors := by
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_prime_pow (by omega) (by norm_num),
    Nat.primeFactors_prime_pow (by omega) (by norm_num),
    show (35 : ℕ) = 5 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]

/-- (g') Native indexing: the row with eight positions read from 1 to 8 has its centre at 9/2,
    and the two 35s are at the native positions 4 and 5. -/
theorem native_pascal_centre :
    Nat.choose 7 (4 - 1) = 35 ∧ Nat.choose 7 (5 - 1) = 35 ∧
    (1 + 8 : ℚ) / 2 = 9 / 2 ∧ (4 + 5 : ℚ) / 2 = 9 / 2 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num⟩

-- French names kept as aliases (cited in earlier documents).
alias compensation_finie := finite_compensation
alias pascal_alterne := alternating_pascal
alias pascal_de_moebius := mobius_pascal
alias puissances_non_distinguees := powers_not_distinguished
alias carres_non_distingues := squares_not_distinguished
alias centre_pascal_35 := pascal_row7_centre_35
alias raccord_fini := finite_junction
alias cloture_euler := euler_closure
alias diviseur_du_sous_ensemble := divisor_of_subset
alias sous_ensemble_du_diviseur := subset_of_divisor
alias memes_fondateurs := same_founders
alias centre_natif_pascal := native_pascal_centre

end Bastos.ARC.Riemann28

#print axioms Bastos.ARC.Riemann28.finite_compensation
#print axioms Bastos.ARC.Riemann28.alternating_pascal
#print axioms Bastos.ARC.Riemann28.mobius_pascal
#print axioms Bastos.ARC.Riemann28.compensation_35
#print axioms Bastos.ARC.Riemann28.compensation_385
#print axioms Bastos.ARC.Riemann28.powers_not_distinguished
#print axioms Bastos.ARC.Riemann28.squares_not_distinguished
#print axioms Bastos.ARC.Riemann28.pascal_row7_centre_35
#print axioms Bastos.ARC.Riemann28.finite_junction
#print axioms Bastos.ARC.Riemann28.euler_closure
#print axioms Bastos.ARC.Riemann28.divisor_of_subset
#print axioms Bastos.ARC.Riemann28.subset_of_divisor
#print axioms Bastos.ARC.Riemann28.same_founders
#print axioms Bastos.ARC.Riemann28.native_pascal_centre
