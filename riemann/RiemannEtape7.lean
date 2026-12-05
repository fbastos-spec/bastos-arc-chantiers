/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 7: the zeros of their list, and what their formula does not see.
(a) `turns_compensate`: for every place N, the Möbius list times the turns in N gives exactly 1.
(b) `nothing_off_the_rails`: every prime other than 2 and 3 is on the rail of 7 or the rail of 5.
(c) `squares_at_same_place`: the square of every occupant of the rails, prime or delfine, lands at
    address 1 of the 24-step, without exception.
(d) `mobius_zeros_on_rails`: every 0 of the list on the rails carries a square of a rail prime,
    placed at the same spot.
(e) `their_formula_misses_junctions`: the von Mangoldt weight is 0 on every junction of two
    different primes (35, 55, 77…). Their formula misses the 35.
Source: ARC_compensation_2026-11-29_v3, sections 7 to 10; Volume 4, Th 3, Th 5, Th 14.
-/
import Mathlib

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Bastos.ARC.Riemann7

/-- (a) The turns compensate exactly. -/
theorem turns_compensate (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N, (μ n : ℤ) * ↑(N / n) = 1 := by
  rw [← sum_Ioc_mul_zeta_eq_sum, moebius_mul_coe_zeta]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [one_apply_ne hb]
  · intro h; exact absurd (Finset.mem_Ioc.mpr ⟨by norm_num, hN⟩) h

/-- (b) Nothing off the rails except 2 and 3. -/
theorem nothing_off_the_rails (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp2 : p % 2 ≠ 0 := fun h0 =>
    h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp3 : p % 3 ≠ 0 := fun h0 =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  omega

/-- (c) All squares of the rails at the same place: address 1 of the 24-step. -/
theorem squares_at_same_place (n : ℕ) (h : n % 6 = 1 ∨ n % 6 = 5) : n ^ 2 % 24 = 1 := by
  have key : ∀ r, r < 24 → (r % 6 = 1 ∨ r % 6 = 5) → r ^ 2 % 24 = 1 := by decide
  have h24 : n % 6 = (n % 24) % 6 := by omega
  rw [Nat.pow_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by rw [← h24]; exact h)

/-- (d) The 0s of the list on the rails are squares of rail primes, at the same place. -/
theorem mobius_zeros_on_rails (n : ℕ) (h : n % 6 = 1 ∨ n % 6 = 5) (h0 : μ n = 0) :
    ∃ p, p.Prime ∧ p * p ∣ n ∧ (p * p) % 24 = 1 := by
  have hns : ¬ Squarefree n := fun hs => (moebius_ne_zero_iff_squarefree.mpr hs) h0
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, hpp⟩ := hns
  refine ⟨p, hp, hpp, ?_⟩
  have hpn : p ∣ n := (Dvd.intro p rfl).trans hpp
  have h2 : p ≠ 2 := by rintro rfl; omega
  have h3 : p ≠ 3 := by rintro rfl; omega
  rw [← pow_two]; exact squares_at_same_place p (nothing_off_the_rails p hp h2 h3)

/-- (e) Their formula misses the junctions: von Mangoldt is 0 on 35, 55, 77… -/
theorem their_formula_misses_junctions (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    vonMangoldt (p * q) = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨r, ⟨_, _⟩, hu⟩
  have h1 := hu p ⟨hp, dvd_mul_right p q⟩
  have h2 := hu q ⟨hq, dvd_mul_left q p⟩
  exact hpq (h1.trans h2.symm)

/-- The 35: their formula does not see it. -/
theorem their_formula_misses_35 : vonMangoldt 35 = 0 :=
  their_formula_misses_junctions 5 7 (by norm_num) (by norm_num) (by norm_num)

-- French names kept as aliases (cited in earlier documents).
alias tours_compenses := turns_compensate
alias rien_hors_des_rails := nothing_off_the_rails
alias carres_au_meme_endroit := squares_at_same_place
alias zeros_de_mobius_sur_rails := mobius_zeros_on_rails
alias leur_formule_passe_a_cote := their_formula_misses_junctions
alias leur_formule_ne_voit_pas_35 := their_formula_misses_35

end Bastos.ARC.Riemann7

#print axioms Bastos.ARC.Riemann7.turns_compensate
#print axioms Bastos.ARC.Riemann7.nothing_off_the_rails
#print axioms Bastos.ARC.Riemann7.squares_at_same_place
#print axioms Bastos.ARC.Riemann7.mobius_zeros_on_rails
#print axioms Bastos.ARC.Riemann7.their_formula_misses_junctions
#print axioms Bastos.ARC.Riemann7.their_formula_misses_35
