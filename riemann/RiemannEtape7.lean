/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 7 : les zéros de leur liste, et ce que leur formule ne voit pas.
(a) `tours_compenses` : pour toute place N, la liste de Möbius fois les tours dans N donne exactement 1.
(b) `rien_hors_des_rails` : tout premier autre que 2 et 3 est sur le rail du 7 ou du 5.
(c) `carres_au_meme_endroit` : le carré de tout occupant des rails, premier ou delfine, se pose à
    l'adresse 1 du saut de 24, sans exception.
(d) `zeros_de_mobius_sur_rails` : chaque 0 de la liste sur les rails porte un carré de premier des rails,
    posé au même endroit.
(e) `leur_formule_passe_a_cote` : le poids de von Mangoldt vaut 0 sur toute jonction de deux premiers
    différents (35, 55, 77…). Leur formule passe à côté du 35.
Source : ARC_compensation_2026-11-29_v3, sections 7 à 10 ; Volume 4, Th 3, Th 5, Th 14.
-/
import Mathlib

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Bastos.ARC.Riemann7

/-- (a) Les tours se compensent exactement. -/
theorem tours_compenses (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N, (μ n : ℤ) * ↑(N / n) = 1 := by
  rw [← sum_Ioc_mul_zeta_eq_sum, moebius_mul_coe_zeta]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [one_apply_ne hb]
  · intro h; exact absurd (Finset.mem_Ioc.mpr ⟨by norm_num, hN⟩) h

/-- (b) Rien hors des rails à part 2 et 3. -/
theorem rien_hors_des_rails (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp2 : p % 2 ≠ 0 := fun h0 =>
    h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp3 : p % 3 ≠ 0 := fun h0 =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  omega

/-- (c) Tous les carrés des rails au même endroit : l'adresse 1 du saut de 24. -/
theorem carres_au_meme_endroit (n : ℕ) (h : n % 6 = 1 ∨ n % 6 = 5) : n ^ 2 % 24 = 1 := by
  have key : ∀ r, r < 24 → (r % 6 = 1 ∨ r % 6 = 5) → r ^ 2 % 24 = 1 := by decide
  have h24 : n % 6 = (n % 24) % 6 := by omega
  rw [Nat.pow_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) (by rw [← h24]; exact h)

/-- (d) Les 0 de la liste sur les rails sont des carrés de premiers des rails, au même endroit. -/
theorem zeros_de_mobius_sur_rails (n : ℕ) (h : n % 6 = 1 ∨ n % 6 = 5) (h0 : μ n = 0) :
    ∃ p, p.Prime ∧ p * p ∣ n ∧ (p * p) % 24 = 1 := by
  have hns : ¬ Squarefree n := fun hs => (moebius_ne_zero_iff_squarefree.mpr hs) h0
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push_neg at hns
  obtain ⟨p, hp, hpp⟩ := hns
  refine ⟨p, hp, hpp, ?_⟩
  have hpn : p ∣ n := (Dvd.intro p rfl).trans hpp
  have h2 : p ≠ 2 := by rintro rfl; omega
  have h3 : p ≠ 3 := by rintro rfl; omega
  rw [← pow_two]; exact carres_au_meme_endroit p (rien_hors_des_rails p hp h2 h3)

/-- (e) Leur formule passe à côté des jonctions : von Mangoldt vaut 0 sur 35, 55, 77… -/
theorem leur_formule_passe_a_cote (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    vonMangoldt (p * q) = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨r, ⟨_, _⟩, hu⟩
  have h1 := hu p ⟨hp, dvd_mul_right p q⟩
  have h2 := hu q ⟨hq, dvd_mul_left q p⟩
  exact hpq (h1.trans h2.symm)

/-- Le 35 : leur formule ne le voit pas. -/
theorem leur_formule_ne_voit_pas_35 : vonMangoldt 35 = 0 :=
  leur_formule_passe_a_cote 5 7 (by norm_num) (by norm_num) (by norm_num)

end Bastos.ARC.Riemann7

#print axioms Bastos.ARC.Riemann7.tours_compenses
#print axioms Bastos.ARC.Riemann7.rien_hors_des_rails
#print axioms Bastos.ARC.Riemann7.carres_au_meme_endroit
#print axioms Bastos.ARC.Riemann7.zeros_de_mobius_sur_rails
#print axioms Bastos.ARC.Riemann7.leur_formule_passe_a_cote
#print axioms Bastos.ARC.Riemann7.leur_formule_ne_voit_pas_35
