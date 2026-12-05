/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic).

Riemann, étape 49 : les rails seuls, refermés par 35.
Sur le tour de 210 = 6 × 35, on ne garde que les places des rails (1 et 5 du tour de 6) ; les
68 places de rail pèsent 1, et les deux places de rail touchées par 35 (35 et 175) rendent 34.
(a) `rails_au_niveau_210` : les rails lus sur le tour de 210 sont les rails du tour de 6.
(b) `dilatation_par_35` : les deux places 35 et 175 portent les rails dilatés par 35 :
    leur fonction est 35^(−s) fois celle des rails.
(c) `rails35_est_zeta` : la série des rails refermée par 35 vaut
    (1 − 35^(1−s))(1 − 2^(−s))(1 − 3^(−s)) ζ(s), partout sauf en 1.
(d) `facteur_35_ne_s_annule_pas` : 1 − 35^(1−s) ne s'annule que sur Re s = 1.
(e) `bande_rails_seuls` : dans 0 < Re s < 1, ζ s'annule si et seulement si la série des rails
    refermée par 35 s'annule. Les zéros de ζ sont ceux d'une somme portée par les seuls rails.
Proposition d'une note extérieure (« Le tour, les rails et 35 », 4 décembre 2026), compilée ici.
La convergence de la somme elle-même dans la bande n'est pas compilée à cette étape.
-/
import RiemannEtape31
import RiemannEtape47

open Complex HurwitzZeta Filter Set Topology

namespace Bastos.ARC.Riemann49

open Bastos.ARC.Riemann47

/-- Les rails lus sur le tour de 210 : places 1 et 5 du tour de 6. -/
noncomputable def rails210 : ZMod 210 → ℂ :=
  fun j => if j.val % 6 = 1 ∨ j.val % 6 = 5 then 1 else 0

/-- Les deux places de rail touchées par 35 dans le tour de 210. -/
noncomputable def touche35 : ZMod 210 → ℂ :=
  fun j => if j.val = 35 ∨ j.val = 175 then 1 else 0

/-- Les rails refermés par 35 : 1 sur les 68 autres places de rail, 1 − 35 = −34 sur 35 et 175. -/
noncomputable def rails35 : ZMod 210 → ℂ := fun j => rails210 j - 35 * touche35 j

/-- (a) Les rails au niveau 210 sont les rails du tour de 6. -/
theorem rails_au_niveau_210 (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction rails210 s = ZMod.LFunction rails6 s := by
  have hdf : DifferentiableOn ℂ (ZMod.LFunction rails210) {1}ᶜ :=
    fun z hz => (ZMod.differentiableAt_LFunction rails210 z (Or.inl hz)).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (ZMod.LFunction rails210) {1}ᶜ := hdf.analyticOnNhd isOpen_compl_singleton
  have hdg : DifferentiableOn ℂ (ZMod.LFunction rails6) {1}ᶜ :=
    fun z hz => (ZMod.differentiableAt_LFunction rails6 z (Or.inl hz)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (ZMod.LFunction rails6) {1}ᶜ := hdg.analyticOnNhd isOpen_compl_singleton
  have hdemi : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have heq : EqOn (ZMod.LFunction rails210) (ZMod.LFunction rails6) {1}ᶜ :=
    hf.eqOn_of_preconnected_of_eventuallyEq hg
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by simp : (2 : ℂ) ∈ _)
      (eventuallyEq_of_mem hdemi (fun z hz => by
        rw [ZMod.LFunction_eq_LSeries _ hz, ZMod.LFunction_eq_LSeries _ hz]
        refine LSeries_congr (fun {n} _ ↦ ?_) z
        have hm : n % 210 % 6 = n % 6 := by omega
        simp only [rails210, rails6, ZMod.val_natCast, hm]))
  exact heq hs

theorem val35 : (35 : ZMod 210).val = 35 := rfl
theorem val175 : (175 : ZMod 210).val = 175 := rfl
theorem val1 : (1 : ZMod 6).val = 1 := rfl
theorem val5 : (5 : ZMod 6).val = 5 := rfl

/-- (b) Les places 35 et 175 portent les rails dilatés par 35. -/
theorem dilatation_par_35 (s : ℂ) :
    ZMod.LFunction touche35 s = (35 : ℂ) ^ (-s) * ZMod.LFunction rails6 s := by
  simp only [ZMod.LFunction]
  have h210 : ∑ j : ZMod 210, touche35 j * hurwitzZeta (ZMod.toAddCircle j) s
      = touche35 35 * hurwitzZeta (ZMod.toAddCircle (35 : ZMod 210)) s
        + touche35 175 * hurwitzZeta (ZMod.toAddCircle (175 : ZMod 210)) s := by
    refine Finset.sum_eq_add (35 : ZMod 210) 175 (by decide) (fun c _ hc => ?_)
      (by simp) (by simp)
    have hn : ¬ (c.val = 35 ∨ c.val = 175) := by
      rintro (h | h)
      · exact hc.1 (ZMod.val_injective _ (by rw [h, val35]))
      · exact hc.2 (ZMod.val_injective _ (by rw [h, val175]))
    simp only [touche35, if_neg hn, zero_mul]
  have h6 : ∑ j : ZMod 6, rails6 j * hurwitzZeta (ZMod.toAddCircle j) s
      = rails6 1 * hurwitzZeta (ZMod.toAddCircle (1 : ZMod 6)) s
        + rails6 5 * hurwitzZeta (ZMod.toAddCircle (5 : ZMod 6)) s := by
    refine Finset.sum_eq_add (1 : ZMod 6) 5 (by decide) (fun c _ hc => ?_) (by simp) (by simp)
    have hn : ¬ (c.val = 1 ∨ c.val = 5) := by
      rintro (h | h)
      · exact hc.1 (ZMod.val_injective _ (by rw [h, val1]))
      · exact hc.2 (ZMod.val_injective _ (by rw [h, val5]))
    simp only [rails6, if_neg hn, zero_mul]
  rw [h210, h6]
  have t35 : touche35 35 = 1 := by simp only [touche35, val35]; norm_num
  have t175 : touche35 175 = 1 := by simp only [touche35, val175]; norm_num
  have r1 : rails6 1 = 1 := by simp only [rails6, val1]; norm_num
  have r5 : rails6 5 = 1 := by simp only [rails6, val5]; norm_num
  have a35 : ZMod.toAddCircle (35 : ZMod 210) = ZMod.toAddCircle (1 : ZMod 6) := by
    rw [ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, val35, val1]
    first | norm_num | (congr 1; norm_num)
  have a175 : ZMod.toAddCircle (175 : ZMod 210) = ZMod.toAddCircle (5 : ZMod 6) := by
    rw [ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, val175, val5]
    first | norm_num | (congr 1; norm_num)
  rw [t35, t175, r1, r5, a35, a175]
  have e : ((210 : ℕ) : ℂ) ^ (-s) = (35 : ℂ) ^ (-s) * ((6 : ℕ) : ℂ) ^ (-s) := by
    rw [show (210 : ℕ) = 35 * 6 from rfl, Nat.cast_mul, natCast_mul_natCast_cpow]
    norm_num
  rw [e]
  ring

/-- (c) La série des rails refermée par 35. -/
theorem rails35_est_zeta (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction rails35 s
      = (1 - (35 : ℂ) ^ (1 - s)) * ((1 - (2:ℂ) ^ (-s)) * (1 - (3:ℂ) ^ (-s)) * riemannZeta s) := by
  have lin : ZMod.LFunction rails35 s
      = ZMod.LFunction rails210 s - 35 * ZMod.LFunction touche35 s := by
    simp only [ZMod.LFunction, rails35]
    have : ∑ j : ZMod 210, (rails210 j - 35 * touche35 j) * hurwitzZeta (ZMod.toAddCircle j) s
        = ∑ j : ZMod 210, rails210 j * hurwitzZeta (ZMod.toAddCircle j) s
          - 35 * ∑ j : ZMod 210, touche35 j * hurwitzZeta (ZMod.toAddCircle j) s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]; ring
  rw [lin, dilatation_par_35, rails_au_niveau_210 s hs, rails_est_zeta_sans_fondateurs s hs]
  have e : (35 : ℂ) ^ (1 - s) = 35 * (35 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [e]; ring

/-- (d) Le facteur de 35 ne s'annule que sur Re s = 1. -/
theorem facteur_35_ne_s_annule_pas (s : ℂ) (h : (1:ℂ) - (35:ℂ) ^ (1 - s) = 0) : s.re = 1 := by
  have h1 : ‖(35:ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h35 : ((35:ℝ):ℂ) = (35:ℂ) := by norm_num
  rw [← h35, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 35 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (e) Dans la bande, les zéros de ζ sont ceux des rails refermés par 35. -/
theorem bande_rails_seuls (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction rails35 s = 0 := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs1
  have h35 : (1:ℂ) - (35:ℂ) ^ (1 - s) ≠ 0 := fun h => by
    have := facteur_35_ne_s_annule_pas s h; linarith
  rw [rails35_est_zeta s hne, zeros_de_zeta_sont_zeros_des_rails s hs0 hne,
    rails_est_zeta_sans_fondateurs s hne]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left h35

end Bastos.ARC.Riemann49

#print axioms Bastos.ARC.Riemann49.rails_au_niveau_210
#print axioms Bastos.ARC.Riemann49.dilatation_par_35
#print axioms Bastos.ARC.Riemann49.rails35_est_zeta
#print axioms Bastos.ARC.Riemann49.facteur_35_ne_s_annule_pas
#print axioms Bastos.ARC.Riemann49.bande_rails_seuls
