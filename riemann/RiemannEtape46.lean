/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic).

Riemann, étape 46 : le tour de 6 rendu, et leur zêta.
(a) `LFunction_un_est_zeta` : le tour de 6 sans compensation (1 aux six places) est leur zêta,
    partout sauf en 1.
(b) `tour6_se_decompose` : le tour compensé est le tour plein moins six fois la clôture.
(c) `tour6_est_zeta_compense` : partout sauf en 1, le tour de 6 compensé vaut (1 − 6^(1−s)) ζ(s).
(d) `facteur_cloture_six` : le facteur de la clôture ne s'annule que sur Re s = 1.
(e) `zeros_de_zeta_sont_zeros_du_tour_six` : hors de Re s = 1, un zéro de ζ est exactement
    un zéro du tour de 6 compensé.
(f) `somme_compensee_tend_vers_zeta` : dans la bande 0 < Re s, la somme compensée
    (étapes 41 à 45, sans prolongement) converge vers (1 − 6^(1−s)) ζ(s).
Modèle : étape 6 (tour de 3), étape 31 (unicité du prolongement).
-/
import RiemannEtape31
import RiemannEtape45

open Complex HurwitzZeta Finset Filter Topology

namespace Bastos.ARC.Riemann46

open Bastos.ARC.Riemann32

/-- Le tour de 6 plein : 1 aux six places. -/
noncomputable def plein6 : ZMod 6 → ℂ := fun _ => 1

theorem somme_du_tour_six (f : ZMod 6 → ℂ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

/-- (a) Le tour plein de 6 est leur zêta, partout sauf en 1. -/
theorem LFunction_un_est_zeta (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction plein6 s = riemannZeta s := by
  refine Bastos.ARC.Riemann31.unicite_du_prolongement (ZMod.LFunction plein6)
    (fun z hz => (ZMod.differentiableAt_LFunction plein6 z (Or.inl hz)).differentiableWithinAt)
    (fun z hz => ?_) s hs
  rw [ZMod.LFunction_eq_LSeries plein6 hz]
  first
    | rfl
    | (apply LSeries_congr; intro n _; simp [plein6])

/-- (b) Le tour compensé = le tour plein moins six fois la clôture. -/
theorem tour6_se_decompose (s : ℂ) :
    ZMod.LFunction tour6 s
      = ZMod.LFunction plein6 s - 6 * (6:ℂ) ^ (-s) * riemannZeta s := by
  simp only [ZMod.LFunction]
  rw [somme_du_tour_six, somme_du_tour_six]
  have t0 : tour6 0 = -5 := by simp [tour6]
  have t1 : tour6 1 = 1 := by simp [tour6]; first | decide | rfl
  have t2 : tour6 2 = 1 := by simp [tour6]; first | decide | rfl
  have t3 : tour6 3 = 1 := by simp [tour6]; first | decide | rfl
  have t4 : tour6 4 = 1 := by simp [tour6]; first | decide | rfl
  have t5 : tour6 5 = 1 := by simp [tour6]; first | decide | rfl
  have hz : hurwitzZeta (ZMod.toAddCircle (0 : ZMod 6)) s = riemannZeta s := by
    simp [hurwitzZeta_zero]
  rw [t0, t1, t2, t3, t4, t5, hz]
  simp only [plein6]
  have n6 : ((6:ℕ):ℂ) = 6 := by norm_num
  rw [n6]
  ring

/-- (c) Partout sauf en 1, le tour de 6 compensé vaut (1 − 6^(1−s)) fois leur zêta. -/
theorem tour6_est_zeta_compense (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction tour6 s = (1 - (6:ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [tour6_se_decompose, LFunction_un_est_zeta s hs]
  have e : (6:ℂ) ^ (1 - s) = 6 * (6:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [e]
  ring

/-- (d) Le facteur de la clôture ne s'annule que sur Re s = 1. -/
theorem facteur_cloture_six (s : ℂ) (h : (1:ℂ) - (6:ℂ) ^ (1 - s) = 0) : s.re = 1 := by
  have h1 : ‖(6:ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h6 : ((6:ℝ):ℂ) = (6:ℂ) := by norm_num
  rw [← h6, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (e) Hors de Re s = 1, leurs zéros sont les zéros du tour de 6 compensé. -/
theorem zeros_de_zeta_sont_zeros_du_tour_six (s : ℂ) (hs : s.re ≠ 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction tour6 s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hf : (1:ℂ) - (6:ℂ) ^ (1 - s) ≠ 0 := fun h => hs (facteur_cloture_six s h)
  rw [tour6_est_zeta_compense s hs1]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hf

/-- (f) Dans la bande 0 < Re s, hors de s = 1, la somme compensée converge vers
(1 − 6^(1−s)) ζ(s) : aucun prolongement, la somme elle-même. -/
theorem somme_compensee_tend_vers_zeta (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * Bastos.ARC.Riemann42.c k) atTop
      (𝓝 ((1 - (6:ℂ) ^ (1 - s)) * riemannZeta s)) := by
  rw [← tour6_est_zeta_compense s hs1]
  exact Bastos.ARC.Riemann45.compensated_series_tendsto_LFunction s hs

end Bastos.ARC.Riemann46

#print axioms Bastos.ARC.Riemann46.LFunction_un_est_zeta
#print axioms Bastos.ARC.Riemann46.tour6_se_decompose
#print axioms Bastos.ARC.Riemann46.tour6_est_zeta_compense
#print axioms Bastos.ARC.Riemann46.facteur_cloture_six
#print axioms Bastos.ARC.Riemann46.zeros_de_zeta_sont_zeros_du_tour_six
#print axioms Bastos.ARC.Riemann46.somme_compensee_tend_vers_zeta
