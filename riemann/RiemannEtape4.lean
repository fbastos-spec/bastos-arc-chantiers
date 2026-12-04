/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 4 : la clôture tuée.
(a) `garder_la_cloture` : des poids qui reviennent par tours, qui gardent les produits et qui gardent
    la clôture (la place q ne vaut pas 0) valent 1 partout : c'est zêta elle-même, et aucune autre.
(b) `lisse_et_carre` : leur zêta, fois le facteur du carré 9, donne exactement les adresses 1 à 8 ;
    leur somme lisse est la somme dont on a retiré le 9.
(c) `zeros_du_carre_tue` : tuer la clôture ajoute le facteur 1 − 9^(−s), dont tous les zéros sont
    sur une seule ligne, Re s = 0. Les zéros sont fabriqués par la clôture tuée.
Sources : ARC_compensation_2026-11-29_v3, sections 6, 13, 14 (compilées le 29 novembre 2026).
-/
import Mathlib

namespace Bastos.ARC.Riemann4

/-- (a) Garder la clôture : chaque place pèse 1. -/
theorem garder_la_cloture {K : Type*} [Field K] (a : ℕ → K) (q : ℕ)
    (htour : ∀ n, a (n + q) = a n) (hprod : ∀ m n, a (m * n) = a m * a n) (hclot : a q ≠ 0) :
    ∀ m, 1 ≤ m → a m = 1 := by
  have hq : ∀ m, 1 ≤ m → a (q * m) = a q := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp
      · have : q * (k + 1) = q * k + q := by ring
        rw [this, htour, ih hpos]
  intro m hm
  have h1 := hq m hm
  rw [hprod] at h1
  have : a q * a m = a q * 1 := by rw [h1, mul_one]
  exact mul_left_cancel₀ hclot this

/-- (b) Leur lisse : zêta fois le facteur du carré 9 donne les seules adresses 1 à 8. -/
theorem lisse_et_carre {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (1 - 1 / (9:ℂ) ^ s)
      = ∑' n : ℕ, Set.indicator {n | ¬ 9 ∣ n} (fun n : ℕ => 1 / (n:ℂ) ^ s) n := by
  set f : ℕ → ℂ := fun n => 1 / (n:ℂ) ^ s with hfdef
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_cpow hs
  have split : ∑' n, f n = ∑' n, Set.indicator {n | 9 ∣ n} f n
      + ∑' n, Set.indicator {n | ¬ 9 ∣ n} f n := by
    rw [← (hf.indicator _).tsum_add (hf.indicator _)]
    congr 1; funext n
    by_cases h : 9 ∣ n <;> simp [Set.indicator, h]
  have fold : ∑' n, Set.indicator {n | 9 ∣ n} f n = 1 / (9:ℂ) ^ s * ∑' m, f m := by
    have hinj : Function.Injective (fun m : ℕ => 9 * m) := fun a b h => by simpa using h
    rw [← hinj.tsum_eq (f := Set.indicator {n | 9 ∣ n} f)]
    · rw [← tsum_mul_left]; congr 1; funext m
      simp only [Set.indicator, Set.mem_setOf_eq, dvd_mul_right, if_true, hfdef]
      push_cast
      have h9 := Complex.natCast_mul_natCast_cpow 9 m s; push_cast at h9; rw [h9, one_div_mul_one_div]
    · intro n hn
      have : 9 ∣ n := by
        by_contra h; exact hn (by simp [Set.indicator, h])
      obtain ⟨m, rfl⟩ := this; exact ⟨m, rfl⟩
  have key : ∑' n, f n = 1 / (9:ℂ) ^ s * ∑' m, f m + ∑' n, Set.indicator {n | ¬ 9 ∣ n} f n := by
    conv_lhs => rw [split, fold]
  rw [hz]
  linear_combination key

/-- (c) Tuer la clôture : les zéros du facteur 1 − 9^(−s) sont tous sur Re s = 0. -/
theorem zeros_du_carre_tue (s : ℂ) (h : (1:ℂ) - (9:ℂ) ^ (-s) = 0) : s.re = 0 := by
  have h1 : ‖(9:ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h9 : ((9:ℝ):ℂ) = (9:ℂ) := by norm_num
  rw [← h9, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 9 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

end Bastos.ARC.Riemann4

#print axioms Bastos.ARC.Riemann4.garder_la_cloture
#print axioms Bastos.ARC.Riemann4.lisse_et_carre
#print axioms Bastos.ARC.Riemann4.zeros_du_carre_tue
