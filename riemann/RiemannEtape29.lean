/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 29 : la frontière de l'instrument.
Trois constructions, à ne pas confondre :
- la compensation arithmétique finie, exacte à chaque entier, sans s, sans limite, sans complexes ;
- le produit des séries, dans son domaine de convergence absolue ;
- le prolongement, au-delà de ce domaine.
Méthode de Yang-Mills : même objet, deux lectures, et la transformation exacte entre les deux.

(a) `compensation_avant_la_limite` : le coefficient n du produit μ * ζ vaut 1 si n = 1, 0 sinon.
    Aucun s n'y entre : la compensation est indépendante de tout domaine analytique.
(b) `domaine_euler` : la série de Möbius et la série des uns convergent absolument exactement
    quand Re s > 1 ; là, zêta fois Möbius vaut 1, et le produit d'Euler sur les fondateurs vaut zêta.
(c) `frontiere_de_convergence` : en s = 1, ni la série de Möbius ni la série des uns ne convergent
    absolument ; Mathlib donne pourtant à leur zêta une valeur non nulle en 1.
    (La convergence conditionnelle sur la ligne Re s = 1 n'est pas formalisée ici.)
(d) `changement_de_lecture` : dans le domaine, leur zêta est la somme des 1/n^s ; en s = 0 la série
    des uns ne converge pas, et leur zêta vaut −1/2 ; leur zêta est dérivable partout sauf en 1.
    Le même nom porte deux objets : la somme des places, puis la fonction prolongée.
(e) `genealogie_et_prolongement` : en s = 0, chaque facteur d'Euler 1 − p^(−s) s'annule, pour
    chaque fondateur p : le produit d'Euler ne lit plus aucun fondateur. Ce que le prolongement garde
    partout, c'est le miroir s ↔ 1 − s (étape 1).
(f) `temoins_29` : 35, 55, 65, 385, 189, 24, le centre 9/2, la clôture 9.
-/
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

namespace Bastos.ARC.Riemann29

/-- (a) La compensation, avant la limite : aucun s. -/
theorem compensation_avant_la_limite (n : ℕ) :
    (μ * ζ : ArithmeticFunction ℤ) n = if n = 1 then 1 else 0 := by
  rw [moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- (b) Le domaine d'Euler : exactement Re s > 1. -/
theorem domaine_euler (s : ℂ) :
    (LSeriesSummable ↗μ s ↔ 1 < s.re) ∧ (LSeriesSummable 1 s ↔ 1 < s.re) ∧
    (1 < s.re → riemannZeta s * L ↗μ s = 1) ∧
    (1 < s.re → ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s) := by
  refine ⟨LSeriesSummable_moebius_iff, LSeriesSummable_one_iff, fun hs => ?_,
    fun hs => riemannZeta_eulerProduct_tprod hs⟩
  rw [← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs

/-- (c) La frontière : en s = 1, plus de convergence absolue, et pourtant une valeur. -/
theorem frontiere_de_convergence :
    ¬ LSeriesSummable ↗μ 1 ∧ ¬ LSeriesSummable 1 1 ∧ riemannZeta 1 ≠ 0 := by
  refine ⟨?_, ?_, riemannZeta_one_ne_zero⟩
  · rw [LSeriesSummable_moebius_iff]; simp
  · rw [LSeriesSummable_one_iff]; simp

/-- (d) Le changement de lecture : la somme des places, puis la fonction prolongée. -/
theorem changement_de_lecture :
    (∀ s : ℂ, 1 < s.re → riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s) ∧
    ¬ LSeriesSummable 1 0 ∧ riemannZeta 0 = -1 / 2 ∧
    (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) := by
  refine ⟨fun s hs => zeta_eq_tsum_one_div_nat_cpow hs, ?_, riemannZeta_zero,
    fun s hs => differentiableAt_riemannZeta hs⟩
  rw [LSeriesSummable_one_iff]; simp

/-- (e) En s = 0, chaque facteur d'Euler s'annule : le produit ne lit plus aucun fondateur. -/
theorem facteur_d_euler_en_zero (p : Nat.Primes) : (1 : ℂ) - (p : ℂ) ^ (-(0 : ℂ)) = 0 := by
  simp

/-- (e) Ce qui est perdu, et ce qui est gardé. -/
theorem genealogie_et_prolongement :
    (∀ p : Nat.Primes, (1 : ℂ) - (p : ℂ) ^ (-(0 : ℂ)) = 0) ∧ riemannZeta 0 = -1 / 2 ∧
    (∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s) :=
  ⟨facteur_d_euler_en_zero, riemannZeta_zero, completedRiemannZeta_one_sub⟩

/-- (f) Les témoins. -/
theorem temoins_29 :
    (35 : ℕ) = 5 * 7 ∧ (55 : ℕ) = 5 * 11 ∧ (65 : ℕ) = 5 * 13 ∧ (385 : ℕ) = 5 * 7 * 11 ∧
    4 ^ 3 + 5 ^ 3 = 189 ∧ 2 * 24 * 385 = 18480 ∧ (4 + 5 : ℚ) / 2 = 9 / 2 ∧ (9 : ZMod 9) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide⟩

end Bastos.ARC.Riemann29

#print axioms Bastos.ARC.Riemann29.compensation_avant_la_limite
#print axioms Bastos.ARC.Riemann29.domaine_euler
#print axioms Bastos.ARC.Riemann29.frontiere_de_convergence
#print axioms Bastos.ARC.Riemann29.changement_de_lecture
#print axioms Bastos.ARC.Riemann29.facteur_d_euler_en_zero
#print axioms Bastos.ARC.Riemann29.genealogie_et_prolongement
#print axioms Bastos.ARC.Riemann29.temoins_29
