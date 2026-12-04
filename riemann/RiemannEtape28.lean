/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 28 : la compensation d'Euler, finie avant d'être infinie.
On part d'un entier fini, avant tout passage à l'infini.

(a) `compensation_finie` : la somme de Möbius sur les diviseurs de n vaut 1 si n = 1, et 0 sinon.
(b) `pascal_de_moebius` : pour n ≠ 0, cette somme est la somme alternée sur les sous-ensembles des
    fondateurs premiers distincts de n : chaque sous-ensemble de j fondateurs pèse (−1)^j.
(c) `pascal_alterne` : sur une ligne de Pascal de k ≥ 1, la somme alternée des coefficients est 0.
(d) `compensation_35` : 1 − 2 + 1 = 0 (ligne 2 de Pascal), et la somme de Möbius sur les diviseurs de 35 est 0.
(e) `compensation_385` : 1 − 3 + 3 − 1 = 0 (ligne 3), et la somme de Möbius sur les diviseurs de 385 est 0.
(f) `puissances_non_distinguees` : pour tous rangs a, b ≥ 1, la compensation de 5^a × 7^b est celle de 35 :
    les exposants ne sont pas lus. 5 et 25 compensent pareil ; 35 et 1 225 compensent pareil.
(g) `centre_pascal_35` : la ligne à huit positions (ligne 7) porte 35 aux deux places centrales,
    autour du centre vide, et sa somme alternée est 0.
(h) `raccord_fini` : la compensation finie est le coefficient exact du produit de Dirichlet μ * ζ = 1.
(b') `diviseur_du_sous_ensemble`, `sous_ensemble_du_diviseur` : la correspondance terme à terme entre
    sous-ensembles des fondateurs et diviseurs sans carré, avec le poids (−1)^j.
(f') `memes_fondateurs` : 5^a × 7^b et 35 ont les mêmes fondateurs, donc le même profil de contributions.
(g') `centre_natif_pascal` : leur centre 7/2 (indexation depuis 0), notre centre 9/2 (positions 1 à 8).
(i) `cloture_euler` : là où leur série converge absolument (Re s > 1), zêta fois la série de Möbius vaut 1.
Ce que la compensation ne distingue pas : les exposants (f). Ce qu'elle conserve : le nombre de
fondateurs distincts, par la ligne de Pascal (b). On ne présuppose pas que cette perte invalide le
passage à l'infini : (h) et (i) posent le raccord exact, à examiner à l'étape suivante.
-/
import Mathlib

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

namespace Bastos.ARC.Riemann28

/-- (a) La compensation finie. -/
theorem compensation_finie (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- (c) Pascal alterné : sur toute ligne k ≥ 1, la somme alternée est 0. -/
theorem pascal_alterne (k : ℕ) (hk : k ≠ 0) :
    ∑ j ∈ range (k + 1), ((-1) ^ j * k.choose j : ℤ) = 0 := by
  rw [Int.alternating_sum_range_choose, if_neg hk]

/-- (b) Pascal de Möbius : la compensation est la somme alternée sur les sous-ensembles
    des fondateurs premiers distincts. -/
theorem pascal_de_moebius (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = ∑ s ∈ n.primeFactors.powerset, (-1 : ℤ) ^ s.card := by
  rw [compensation_finie]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [if_neg (by omega), sum_powerset_neg_one_pow_card_of_nonempty
      (Nat.nonempty_primeFactors.mpr h1)]
  · have : n = 1 := by omega
    subst this
    simp

/-- (d) Le 35 : 1 − 2 + 1 = 0. -/
theorem compensation_35 :
    (1 : ℤ) - 2 + 1 = 0 ∧ ∑ d ∈ (35 : ℕ).divisors, (μ d : ℤ) = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [compensation_finie]; norm_num

/-- (e) Le 385 : 1 − 3 + 3 − 1 = 0. -/
theorem compensation_385 :
    (1 : ℤ) - 3 + 3 - 1 = 0 ∧ ∑ d ∈ (385 : ℕ).divisors, (μ d : ℤ) = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [compensation_finie]; norm_num

/-- (f) Les exposants ne sont pas lus : 5^a × 7^b compense comme 35, pour tous a, b ≥ 1. -/
theorem puissances_non_distinguees (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ d ∈ (5 ^ a * 7 ^ b).divisors, (μ d : ℤ) = ∑ d ∈ (35 : ℕ).divisors, (μ d : ℤ) := by
  rw [compensation_finie, compensation_finie]
  have h5 : 5 ≤ 5 ^ a := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h7 : 1 ≤ 7 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have : 5 ^ a * 7 ^ b ≠ 1 := by nlinarith
  rw [if_neg this, if_neg (by norm_num)]

/-- (f) 5 et 25 compensent pareil ; 35 et 1 225 compensent pareil. -/
theorem carres_non_distingues :
    ∑ d ∈ (5 : ℕ).divisors, (μ d : ℤ) = ∑ d ∈ (25 : ℕ).divisors, (μ d : ℤ) ∧
    ∑ d ∈ (35 : ℕ).divisors, (μ d : ℤ) = ∑ d ∈ (1225 : ℕ).divisors, (μ d : ℤ) := by
  simp only [compensation_finie]; norm_num

/-- (g) La ligne à huit positions porte 35 aux deux places centrales, et sa somme alternée est 0. -/
theorem centre_pascal_35 :
    Nat.choose 7 3 = 35 ∧ Nat.choose 7 4 = 35 ∧ (3 + 4 : ℚ) / 2 = 7 / 2 ∧
    ∑ j ∈ range 8, ((-1) ^ j * (7 : ℕ).choose j : ℤ) = 0 := by
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  exact pascal_alterne 7 (by norm_num)

/-- (h) Le raccord fini : la compensation est le coefficient exact du produit de Dirichlet μ * ζ = 1. -/
theorem raccord_fini (n : ℕ) :
    (μ * ζ : ArithmeticFunction ℤ) n = ∑ d ∈ n.divisors, (μ d : ℤ) ∧
    (μ * ζ : ArithmeticFunction ℤ) n = (1 : ArithmeticFunction ℤ) n := by
  exact ⟨coe_mul_zeta_apply, by rw [moebius_mul_coe_zeta]⟩

/-- (i) La clôture d'Euler : là où la série converge absolument, zêta fois Möbius vaut 1. -/
theorem cloture_euler {s : ℂ} (hs : 1 < s.re) : riemannZeta s * L ↗μ s = 1 := by
  rw [← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs


/-- (b') Correspondance terme à terme, sens 1 : chaque sous-ensemble de fondateurs donne un diviseur
    de n, qui a exactement ces fondateurs, et dont le poids de Möbius est (−1)^(nombre de fondateurs). -/
theorem diviseur_du_sous_ensemble (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p) ∣ n ∧ (∏ p ∈ s, p).primeFactors = s ∧
    (μ (∏ p ∈ s, p) : ℤ) = (-1) ^ s.card := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
  refine ⟨(Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd n), Nat.primeFactors_prod hprime, ?_⟩
  rw [isMultiplicative_moebius.map_prod_of_prime s hprime,
    Finset.prod_congr rfl (fun p hp => moebius_apply_prime (hprime p hp))]
  simp

/-- (b') Correspondance terme à terme, sens 2 : chaque diviseur sans carré de n est le produit
    de ses fondateurs, qui sont des fondateurs de n. -/
theorem sous_ensemble_du_diviseur (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hsq : Squarefree d) :
    d.primeFactors ⊆ n.primeFactors ∧ ∏ p ∈ d.primeFactors, p = d :=
  ⟨Nat.primeFactors_mono hd hn, Nat.prod_primeFactors_of_squarefree hsq⟩

/-- (f') Même profil : 5^a × 7^b a les mêmes fondateurs que 35, donc (par la correspondance)
    les mêmes contributions non nulles, 1, 5, 7, 35. -/
theorem memes_fondateurs (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (5 ^ a * 7 ^ b).primeFactors = (35 : ℕ).primeFactors := by
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_prime_pow (by omega) (by norm_num),
    Nat.primeFactors_prime_pow (by omega) (by norm_num),
    show (35 : ℕ) = 5 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]

/-- (g') Indexation native : la ligne à huit positions lue de 1 à 8 a son centre en 9/2,
    et les deux 35 sont aux positions natives 4 et 5. -/
theorem centre_natif_pascal :
    Nat.choose 7 (4 - 1) = 35 ∧ Nat.choose 7 (5 - 1) = 35 ∧
    (1 + 8 : ℚ) / 2 = 9 / 2 ∧ (4 + 5 : ℚ) / 2 = 9 / 2 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num⟩

end Bastos.ARC.Riemann28

#print axioms Bastos.ARC.Riemann28.compensation_finie
#print axioms Bastos.ARC.Riemann28.pascal_alterne
#print axioms Bastos.ARC.Riemann28.pascal_de_moebius
#print axioms Bastos.ARC.Riemann28.compensation_35
#print axioms Bastos.ARC.Riemann28.compensation_385
#print axioms Bastos.ARC.Riemann28.puissances_non_distinguees
#print axioms Bastos.ARC.Riemann28.carres_non_distingues
#print axioms Bastos.ARC.Riemann28.centre_pascal_35
#print axioms Bastos.ARC.Riemann28.raccord_fini
#print axioms Bastos.ARC.Riemann28.cloture_euler
#print axioms Bastos.ARC.Riemann28.diviseur_du_sous_ensemble
#print axioms Bastos.ARC.Riemann28.sous_ensemble_du_diviseur
#print axioms Bastos.ARC.Riemann28.memes_fondateurs
#print axioms Bastos.ARC.Riemann28.centre_natif_pascal
