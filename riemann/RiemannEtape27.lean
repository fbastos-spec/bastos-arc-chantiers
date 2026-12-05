/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 27: restoring the value, or restoring the relation.
Method of Yang-Mills steps 27 to 32: for each reading, what it keeps, and the fibre of what it
no longer distinguishes.

Three readings of the same integer:
- the pointwise reading of their tool, the von Mangoldt weight Λ(n) at place n;
- the global restitution of their tool, the sum of Λ over the divisors, which returns log n;
- the genealogy of the corpus, the founders and their rank, n = 5^r × 7^r for 35^r.

(a) `restitution_by_divisors`: for every n, the sum of Λ over the divisors of n is log n.
(b) `restitution_35`: Λ(35) = 0, and the sum over its divisors is log 5 + log 7.
(c) `restitution_of_powers`: for two distinct founders p and q and every rank r ≥ 1,
    Λ((pq)^r) = 0, and the sum over the divisors is r log p + r log q. The value comes back by a detour.
(d) `common_rank_preserved`: (pq)^r = p^r × q^r, and the genealogy carries r on p and r on q.
(e) `frontier_385`: 385 = 5 × 7 × 11; Λ(385) = 0; the sum over its divisors is
    log 5 + log 7 + log 11.
(f) `infinite_fibre`: the fibre of Λ above 0 is infinite (all powers of 35 are in it),
    like the Wilson fibres in Yang-Mills step 22.
(g) `ARC_reading_injective`: the genealogy never confuses two numbers.
(h) `union_of_readings`: for every rank r ≥ 1, 35^r and 55^r have the same pointwise reading
    (Λ = 0 on both sides), different global restitutions, and different genealogies
    (the 7 carries r in 35^r, 0 in 55^r). The pointwise reading erases the relation; the global
    restitution returns a value; only the genealogy keeps the relation and its rank.
(i) `witnesses`: 35 + 1 = 6², 385 = 35 × 11, 2 × 24 × 385 = 18 480, 4³ + 5³ = 189,
    (4 + 5)/2 = 9/2.
Nothing is assumed beyond what each statement says. Proofs may be corrected; statements never.
-/
import Mathlib

open ArithmeticFunction Finset

namespace Bastos.ARC.Riemann27

/-- (a) The global restitution of their tool: the sum of Λ over the divisors returns log n. -/
theorem restitution_by_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, vonMangoldt d = Real.log n :=
  vonMangoldt_sum

/-- A junction of two distinct founders, at every rank r ≥ 1, is not seen by Λ. -/
theorem invisible_junction (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hr : 1 ≤ r) :
    vonMangoldt ((p * q) ^ r) = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨s, ⟨_, _⟩, hu⟩
  have hpd : p ∣ (p * q) ^ r := (dvd_mul_right p q).trans (dvd_pow_self _ (by omega))
  have hqd : q ∣ (p * q) ^ r := (dvd_mul_left q p).trans (dvd_pow_self _ (by omega))
  exact hpq ((hu p ⟨hp, hpd⟩).trans (hu q ⟨hq, hqd⟩).symm)

/-- (c) The value comes back by a detour: Λ erases the place, the sum over the divisors returns r log p + r log q. -/
theorem restitution_of_powers (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : 1 ≤ r) :
    vonMangoldt ((p * q) ^ r) = 0 ∧
    ∑ d ∈ ((p * q) ^ r).divisors, vonMangoldt d = r * Real.log p + r * Real.log q := by
  refine ⟨invisible_junction p q r hp hq hpq hr, ?_⟩
  rw [restitution_by_divisors]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  push_cast
  rw [Real.log_pow, Real.log_mul hp0 hq0]
  ring

/-- (b) The 35: erased at its place, returned by its divisors 5 and 7. -/
theorem restitution_35 :
    vonMangoldt 35 = 0 ∧ ∑ d ∈ (35 : ℕ).divisors, vonMangoldt d = Real.log 5 + Real.log 7 := by
  have h := restitution_of_powers 5 7 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
  norm_num at h
  exact h

/-- (d) The common rank is preserved by the genealogy: 35^r = 5^r × 7^r, r on each founder. -/
theorem common_rank_preserved (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q) ^ r = p ^ r * q ^ r ∧
    ((p * q) ^ r).factorization p = r ∧ ((p * q) ^ r).factorization q = r := by
  have hpq0 : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  refine ⟨mul_pow p q r, ?_, ?_⟩
  · rw [Nat.factorization_pow, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      hp.factorization, hq.factorization]
    simp [Finsupp.single_apply, hpq]
  · rw [Nat.factorization_pow, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      hp.factorization, hq.factorization]
    simp [Finsupp.single_apply, hpq, Ne.symm hpq]

/-- (e) The frontier 385: three founders, erased at the place, returned by the divisors. -/
theorem frontier_385 :
    (385 : ℕ) = 5 * 7 * 11 ∧ vonMangoldt 385 = 0 ∧
    ∑ d ∈ (385 : ℕ).divisors, vonMangoldt d = Real.log 5 + Real.log 7 + Real.log 11 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
    rintro ⟨s, ⟨_, _⟩, hu⟩
    have h5 := hu 5 ⟨by norm_num, by norm_num⟩
    have h7 := hu 7 ⟨by norm_num, by norm_num⟩
    omega
  · rw [restitution_by_divisors]
    push_cast
    rw [show (385 : ℝ) = 5 * 7 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]

/-- (f) The fibre of Λ above 0 is infinite: all powers of 35 fall into it. -/
theorem infinite_fibre : {n : ℕ | vonMangoldt n = 0}.Infinite := by
  have hinj : Function.Injective (fun r : ℕ => 35 ^ (r + 1)) := by
    intro a b h
    have := Nat.pow_right_injective (le_of_lt (by norm_num : 2 < 35)) h
    simpa using this
  refine Set.infinite_of_injective_forall_mem hinj ?_
  intro r
  show vonMangoldt (35 ^ (r + 1)) = 0
  have := invisible_junction 5 7 (r + 1) (by norm_num) (by norm_num) (by norm_num) (by omega)
  simpa using this

/-- (g) The genealogy never confuses two numbers. -/
theorem ARC_reading_injective : Set.InjOn Nat.factorization {n : ℕ | n ≠ 0} :=
  Nat.factorization_inj

/-- (h) Three readings of 35^r and 55^r: same pointwise weight, different restored values,
    different genealogies. -/
theorem union_of_readings (r : ℕ) (hr : 1 ≤ r) :
    vonMangoldt (35 ^ r) = 0 ∧ vonMangoldt (55 ^ r) = 0 ∧
    ∑ d ∈ (35 ^ r).divisors, vonMangoldt d ≠ ∑ d ∈ (55 ^ r).divisors, vonMangoldt d ∧
    (35 ^ r).factorization 7 = r ∧ (55 ^ r).factorization 7 = 0 := by
  have h35 := invisible_junction 5 7 r (by norm_num) (by norm_num) (by norm_num) hr
  have h55 := invisible_junction 5 11 r (by norm_num) (by norm_num) (by norm_num) hr
  norm_num at h35 h55
  refine ⟨h35, h55, ?_, ?_, ?_⟩
  · rw [restitution_by_divisors, restitution_by_divisors]
    intro h
    have hlt : (35 : ℝ) ^ r < (55 : ℝ) ^ r := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    push_cast at h
    have := Real.log_lt_log (by positivity) hlt
    linarith
  · have := (common_rank_preserved 5 7 r (by norm_num) (by norm_num) (by norm_num)).2.2
    simpa only [show 5 * 7 = 35 by decide] using this
  · have h7 : ¬ (7 ∣ 55) := by norm_num
    rw [Nat.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h7]

/-- (i) The turn witnesses. -/
theorem witnesses :
    35 + 1 = 6 ^ 2 ∧ (385 : ℕ) = 35 * 11 ∧ 2 * 24 * 385 = 18480 ∧ 4 ^ 3 + 5 ^ 3 = 189 ∧
    ((4 + 5 : ℚ) / 2 = 9 / 2) := by
  norm_num

-- French names kept as aliases (cited in earlier documents).
alias restitution_par_les_diviseurs := restitution_by_divisors
alias jonction_invisible := invisible_junction
alias restitution_des_puissances := restitution_of_powers
alias rang_commun_conserve := common_rank_preserved
alias frontiere_385 := frontier_385
alias fibre_infinie := infinite_fibre
alias lecture_ARC_injective := ARC_reading_injective
alias reunion_des_lectures := union_of_readings
alias temoins := witnesses

end Bastos.ARC.Riemann27

#print axioms Bastos.ARC.Riemann27.restitution_by_divisors
#print axioms Bastos.ARC.Riemann27.invisible_junction
#print axioms Bastos.ARC.Riemann27.restitution_of_powers
#print axioms Bastos.ARC.Riemann27.restitution_35
#print axioms Bastos.ARC.Riemann27.common_rank_preserved
#print axioms Bastos.ARC.Riemann27.frontier_385
#print axioms Bastos.ARC.Riemann27.infinite_fibre
#print axioms Bastos.ARC.Riemann27.ARC_reading_injective
#print axioms Bastos.ARC.Riemann27.union_of_readings
#print axioms Bastos.ARC.Riemann27.witnesses
