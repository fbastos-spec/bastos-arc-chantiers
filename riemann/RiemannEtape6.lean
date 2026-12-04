/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 6 : leur zêta est un tour compensé.
(a) `tour3_a_zero` : le tour de 3 pèse −2, 1, 1 ; la clôture rend les deux adresses, le tour arrive à 0.
(b) `prolongement_par_le_zero` : le tour compensé existe partout, sans cassure.
(c) `zeta_est_le_tour_compense` : partout sauf en 1, le tour compensé vaut (1 − 3^(1−s)) fois leur zêta.
(d) `facteur_cloture` : le facteur de la clôture ne s'annule que sur Re s = 1.
(e) `zeros_de_zeta_sont_zeros_du_tour` : hors de Re s = 1, un zéro de leur zêta est exactement un zéro
    du tour compensé. Leurs zéros sont ceux d'un tour où la clôture a été retournée contre les adresses.
Source : ARC_compensation_2026-11-29_v3, section 17.
-/
import Mathlib

open Complex HurwitzZeta

namespace Bastos.ARC.Riemann6

theorem somme_du_tour (f : ZMod 3 → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- Le tour de 3 compensé : les adresses 1 et 2 pèsent 1, la clôture pèse −2. -/
noncomputable def tour3 : ZMod 3 → ℂ := fun j => if j = 0 then -2 else 1

/-- (a) Le tour se compense : il arrive à 0. -/
theorem tour3_a_zero : ∑ j, tour3 j = 0 := by
  rw [somme_du_tour]; simp [tour3, show (2 : ZMod 3) ≠ 0 by decide]; norm_num

/-- (b) Le tour compensé existe partout. -/
theorem prolongement_par_le_zero : Differentiable ℂ (ZMod.LFunction tour3) :=
  ZMod.differentiable_LFunction_of_sum_zero tour3_a_zero

/-- (c) Leur zêta, partout sauf en 1 : le tour compensé divisé par le facteur de la clôture. -/
theorem zeta_est_le_tour_compense (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction tour3 s = (1 - (3:ℂ) ^ (1 - s)) * riemannZeta s := by
  have hχ := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 3) hs
  have h3 : (Nat.primeFactors 3) = {3} := Nat.Prime.primeFactors Nat.prime_three
  rw [h3, Finset.prod_singleton] at hχ
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction,
    ZMod.LFunction] at hχ
  simp only [ZMod.LFunction]
  rw [somme_du_tour] at hχ ⊢
  have c0 : (1 : DirichletCharacter ℂ 3) 0 = 0 := MulChar.map_nonunit _ (by decide)
  have c1 : (1 : DirichletCharacter ℂ 3) 1 = 1 := MulChar.map_one _
  have c2 : (1 : DirichletCharacter ℂ 3) 2 = 1 := MulChar.one_apply (by decide)
  rw [c0, c1, c2] at hχ
  have t0 : tour3 0 = -2 := by simp [tour3]
  have t1 : tour3 1 = 1 := by simp [tour3]
  have t2 : tour3 2 = 1 := by simp [tour3]; decide
  rw [t0, t1, t2]
  have hz : hurwitzZeta (ZMod.toAddCircle (0 : ZMod 3)) s = riemannZeta s := by
    simp [hurwitzZeta_zero]
  rw [hz]
  have e : (3:ℂ) ^ (1 - s) = 3 * (3:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have n3 : ((3:ℕ):ℂ) = 3 := by norm_num
  rw [n3] at hχ ⊢
  rw [e]
  linear_combination hχ

/-- (d) Le facteur de la clôture ne s'annule que sur Re s = 1. -/
theorem facteur_cloture (s : ℂ) (h : (1:ℂ) - (3:ℂ) ^ (1 - s) = 0) : s.re = 1 := by
  have h1 : ‖(3:ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h3 : ((3:ℝ):ℂ) = (3:ℂ) := by norm_num
  rw [← h3, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (e) Leurs zéros sont les zéros du tour compensé. -/
theorem zeros_de_zeta_sont_zeros_du_tour (s : ℂ) (hs : s.re ≠ 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction tour3 s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hf : (1:ℂ) - (3:ℂ) ^ (1 - s) ≠ 0 := fun h => hs (facteur_cloture s h)
  rw [zeta_est_le_tour_compense s hs1]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hf

end Bastos.ARC.Riemann6

#print axioms Bastos.ARC.Riemann6.tour3_a_zero
#print axioms Bastos.ARC.Riemann6.prolongement_par_le_zero
#print axioms Bastos.ARC.Riemann6.zeta_est_le_tour_compense
#print axioms Bastos.ARC.Riemann6.facteur_cloture
#print axioms Bastos.ARC.Riemann6.zeros_de_zeta_sont_zeros_du_tour
