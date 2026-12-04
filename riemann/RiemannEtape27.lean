/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 27 : restituer la valeur, ou restituer la relation.
Méthode des étapes 27 à 32 de Yang-Mills : pour chaque lecture, ce qu'elle conserve, et la fibre
de ce qu'elle ne distingue plus.

Trois lectures du même entier :
- la lecture ponctuelle de leur outil, le poids de von Mangoldt Λ(n) à la place n ;
- la restitution globale de leur outil, la somme de Λ sur les diviseurs, qui rend log n ;
- la généalogie du corpus, les fondateurs et leur rang, n = 5^r × 7^r pour 35^r.

(a) `restitution_par_les_diviseurs` : pour tout n, la somme de Λ sur les diviseurs de n vaut log n.
(b) `restitution_35` : Λ(35) = 0, et la somme sur ses diviseurs vaut log 5 + log 7.
(c) `restitution_des_puissances` : pour deux fondateurs distincts p et q et tout rang r ≥ 1,
    Λ((pq)^r) = 0, et la somme sur les diviseurs vaut r log p + r log q. La valeur revient par détour.
(d) `rang_commun_conserve` : (pq)^r = p^r × q^r, et la généalogie porte r sur p et r sur q.
(e) `frontiere_385` : 385 = 5 × 7 × 11 ; Λ(385) = 0 ; la somme sur ses diviseurs vaut
    log 5 + log 7 + log 11.
(f) `fibre_infinie` : la fibre de Λ au-dessus de 0 est infinie (toutes les puissances du 35 y sont),
    comme les fibres de Wilson à l'étape 22 de Yang-Mills.
(g) `lecture_ARC_injective` : la généalogie ne confond jamais deux nombres.
(h) `reunion_des_lectures` : pour tout rang r ≥ 1, 35^r et 55^r ont la même lecture ponctuelle
    (Λ = 0 des deux côtés), des restitutions globales différentes, et des généalogies différentes
    (le 7 porte r dans 35^r, 0 dans 55^r). La lecture ponctuelle efface la relation ; la restitution
    globale rend une valeur ; seule la généalogie garde la relation et son rang.
(i) `temoins` : 35 + 1 = 6², 385 = 35 × 11, 2 × 24 × 385 = 18 480, 4³ + 5³ = 189,
    (4 + 5)/2 = 9/2.
Rien n'est mis en hypothèse au-delà de ce que chaque énoncé dit. On corrige les preuves, jamais les énoncés.
-/
import Mathlib

open ArithmeticFunction Finset

namespace Bastos.ARC.Riemann27

/-- (a) La restitution globale de leur outil : la somme de Λ sur les diviseurs rend log n. -/
theorem restitution_par_les_diviseurs (n : ℕ) :
    ∑ d ∈ n.divisors, vonMangoldt d = Real.log n :=
  vonMangoldt_sum

/-- Une jonction de deux fondateurs distincts, à tout rang r ≥ 1, n'est pas vue par Λ. -/
theorem jonction_invisible (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hr : 1 ≤ r) :
    vonMangoldt ((p * q) ^ r) = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨s, ⟨_, _⟩, hu⟩
  have hpd : p ∣ (p * q) ^ r := (dvd_mul_right p q).trans (dvd_pow_self _ (by omega))
  have hqd : q ∣ (p * q) ^ r := (dvd_mul_left q p).trans (dvd_pow_self _ (by omega))
  exact hpq ((hu p ⟨hp, hpd⟩).trans (hu q ⟨hq, hqd⟩).symm)

/-- (c) La valeur revient par détour : Λ efface la place, la somme sur les diviseurs rend r log p + r log q. -/
theorem restitution_des_puissances (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : 1 ≤ r) :
    vonMangoldt ((p * q) ^ r) = 0 ∧
    ∑ d ∈ ((p * q) ^ r).divisors, vonMangoldt d = r * Real.log p + r * Real.log q := by
  refine ⟨jonction_invisible p q r hp hq hpq hr, ?_⟩
  rw [restitution_par_les_diviseurs]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  push_cast
  rw [Real.log_pow, Real.log_mul hp0 hq0]
  ring

/-- (b) Le 35 : effacé à sa place, rendu par ses diviseurs 5 et 7. -/
theorem restitution_35 :
    vonMangoldt 35 = 0 ∧ ∑ d ∈ (35 : ℕ).divisors, vonMangoldt d = Real.log 5 + Real.log 7 := by
  have h := restitution_des_puissances 5 7 1 (by norm_num) (by norm_num) (by norm_num) le_rfl
  norm_num at h
  exact h

/-- (d) Le rang commun est conservé par la généalogie : 35^r = 5^r × 7^r, r sur chaque fondateur. -/
theorem rang_commun_conserve (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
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

/-- (e) La frontière 385 : trois fondateurs, effacés à la place, rendus par les diviseurs. -/
theorem frontiere_385 :
    (385 : ℕ) = 5 * 7 * 11 ∧ vonMangoldt 385 = 0 ∧
    ∑ d ∈ (385 : ℕ).divisors, vonMangoldt d = Real.log 5 + Real.log 7 + Real.log 11 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
    rintro ⟨s, ⟨_, _⟩, hu⟩
    have h5 := hu 5 ⟨by norm_num, by norm_num⟩
    have h7 := hu 7 ⟨by norm_num, by norm_num⟩
    omega
  · rw [restitution_par_les_diviseurs]
    push_cast
    rw [show (385 : ℝ) = 5 * 7 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]

/-- (f) La fibre de Λ au-dessus de 0 est infinie : toutes les puissances du 35 y tombent. -/
theorem fibre_infinie : {n : ℕ | vonMangoldt n = 0}.Infinite := by
  have hinj : Function.Injective (fun r : ℕ => 35 ^ (r + 1)) := by
    intro a b h
    have := Nat.pow_right_injective (le_of_lt (by norm_num : 2 < 35)) h
    simpa using this
  refine Set.infinite_of_injective_forall_mem hinj ?_
  intro r
  show vonMangoldt (35 ^ (r + 1)) = 0
  have := jonction_invisible 5 7 (r + 1) (by norm_num) (by norm_num) (by norm_num) (by omega)
  simpa using this

/-- (g) La généalogie ne confond jamais deux nombres. -/
theorem lecture_ARC_injective : Set.InjOn Nat.factorization {n : ℕ | n ≠ 0} :=
  Nat.factorization_inj

/-- (h) Trois lectures de 35^r et 55^r : même poids ponctuel, valeurs restituées différentes,
    généalogies différentes. -/
theorem reunion_des_lectures (r : ℕ) (hr : 1 ≤ r) :
    vonMangoldt (35 ^ r) = 0 ∧ vonMangoldt (55 ^ r) = 0 ∧
    ∑ d ∈ (35 ^ r).divisors, vonMangoldt d ≠ ∑ d ∈ (55 ^ r).divisors, vonMangoldt d ∧
    (35 ^ r).factorization 7 = r ∧ (55 ^ r).factorization 7 = 0 := by
  have h35 := jonction_invisible 5 7 r (by norm_num) (by norm_num) (by norm_num) hr
  have h55 := jonction_invisible 5 11 r (by norm_num) (by norm_num) (by norm_num) hr
  norm_num at h35 h55
  refine ⟨h35, h55, ?_, ?_, ?_⟩
  · rw [restitution_par_les_diviseurs, restitution_par_les_diviseurs]
    intro h
    have hlt : (35 : ℝ) ^ r < (55 : ℝ) ^ r := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    push_cast at h
    have := Real.log_lt_log (by positivity) hlt
    linarith
  · have := (rang_commun_conserve 5 7 r (by norm_num) (by norm_num) (by norm_num)).2.2
    simpa only [show 5 * 7 = 35 by decide] using this
  · have h7 : ¬ (7 ∣ 55) := by norm_num
    rw [Nat.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h7]

/-- (i) Les témoins de tour. -/
theorem temoins :
    35 + 1 = 6 ^ 2 ∧ (385 : ℕ) = 35 * 11 ∧ 2 * 24 * 385 = 18480 ∧ 4 ^ 3 + 5 ^ 3 = 189 ∧
    ((4 + 5 : ℚ) / 2 = 9 / 2) := by
  norm_num

end Bastos.ARC.Riemann27

#print axioms Bastos.ARC.Riemann27.restitution_par_les_diviseurs
#print axioms Bastos.ARC.Riemann27.jonction_invisible
#print axioms Bastos.ARC.Riemann27.restitution_des_puissances
#print axioms Bastos.ARC.Riemann27.restitution_35
#print axioms Bastos.ARC.Riemann27.rang_commun_conserve
#print axioms Bastos.ARC.Riemann27.frontiere_385
#print axioms Bastos.ARC.Riemann27.fibre_infinie
#print axioms Bastos.ARC.Riemann27.lecture_ARC_injective
#print axioms Bastos.ARC.Riemann27.reunion_des_lectures
#print axioms Bastos.ARC.Riemann27.temoins
