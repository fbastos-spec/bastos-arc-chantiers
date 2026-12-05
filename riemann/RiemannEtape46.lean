/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
# Step 46 · The compensated block of six and their zeta

(a) `LFunction_full_eq_zeta`: the uncompensated block (weight 1 on all six places) is ζ, for s ≠ 1.
(b) `tour6_decompose`: the compensated block is the full block minus six times the closure.
(c) `tour6_eq_compensated_zeta`: for s ≠ 1, the compensated block equals (1 − 6^(1−s)) ζ(s).
(d) `closure_factor_six_re_eq_one`: the closure factor vanishes only on Re s = 1.
(e) `zeta_zeros_iff_tour6_zeros`: off Re s = 1, the zeros of ζ are exactly those of the
    compensated block.
(f) `compensated_sum_tendsto_zeta`: for 0 < Re s, s ≠ 1, the partial sums of the compensated
    series (steps 41 to 45) converge to (1 − 6^(1−s)) ζ(s).
Model: step 6 (block of three), step 31 (uniqueness of the continuation).
-/
import RiemannEtape31
import RiemannEtape45

open Complex HurwitzZeta Finset Filter Topology

namespace Bastos.ARC.Riemann46

open Bastos.ARC.Riemann32

/-- The full block of six: weight 1 on every place. -/
noncomputable def full6 : ZMod 6 → ℂ := fun _ => 1

theorem sum_over_block_six (f : ZMod 6 → ℂ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

/-- (a) The full block of six is ζ, for s ≠ 1. -/
theorem LFunction_full_eq_zeta (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction full6 s = riemannZeta s := by
  refine Bastos.ARC.Riemann31.unicite_du_prolongement (ZMod.LFunction full6)
    (fun z hz => (ZMod.differentiableAt_LFunction full6 z (Or.inl hz)).differentiableWithinAt)
    (fun z hz => ?_) s hs
  rw [ZMod.LFunction_eq_LSeries full6 hz]
  first
    | rfl
    | (apply LSeries_congr; intro n _; simp [full6])

/-- (b) Compensated block = full block minus six times the closure. -/
theorem tour6_decompose (s : ℂ) :
    ZMod.LFunction tour6 s
      = ZMod.LFunction full6 s - 6 * (6:ℂ) ^ (-s) * riemannZeta s := by
  simp only [ZMod.LFunction]
  rw [sum_over_block_six, sum_over_block_six]
  have t0 : tour6 0 = -5 := by simp [tour6]
  have t1 : tour6 1 = 1 := by simp [tour6]; first | decide | rfl
  have t2 : tour6 2 = 1 := by simp [tour6]; first | decide | rfl
  have t3 : tour6 3 = 1 := by simp [tour6]; first | decide | rfl
  have t4 : tour6 4 = 1 := by simp [tour6]; first | decide | rfl
  have t5 : tour6 5 = 1 := by simp [tour6]; first | decide | rfl
  have hz : hurwitzZeta (ZMod.toAddCircle (0 : ZMod 6)) s = riemannZeta s := by
    simp [hurwitzZeta_zero]
  rw [t0, t1, t2, t3, t4, t5, hz]
  simp only [full6]
  have n6 : ((6:ℕ):ℂ) = 6 := by norm_num
  rw [n6]
  ring

/-- (c) For s ≠ 1, the compensated block equals (1 − 6^(1−s)) ζ(s). -/
theorem tour6_eq_compensated_zeta (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction tour6 s = (1 - (6:ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [tour6_decompose, LFunction_full_eq_zeta s hs]
  have e : (6:ℂ) ^ (1 - s) = 6 * (6:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [e]
  ring

/-- (d) The closure factor vanishes only on Re s = 1. -/
theorem closure_factor_six_re_eq_one (s : ℂ) (h : (1:ℂ) - (6:ℂ) ^ (1 - s) = 0) : s.re = 1 := by
  have h1 : ‖(6:ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h6 : ((6:ℝ):ℂ) = (6:ℂ) := by norm_num
  rw [← h6, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (e) Off Re s = 1, the zeros of ζ are the zeros of the compensated block. -/
theorem zeta_zeros_iff_tour6_zeros (s : ℂ) (hs : s.re ≠ 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction tour6 s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hf : (1:ℂ) - (6:ℂ) ^ (1 - s) ≠ 0 := fun h => hs (closure_factor_six_re_eq_one s h)
  rw [tour6_eq_compensated_zeta s hs1]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hf

/-- (f) For 0 < Re s, s ≠ 1, the compensated partial sums converge to (1 − 6^(1−s)) ζ(s):
no continuation is used for the convergence itself. -/
theorem compensated_sum_tendsto_zeta (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * Bastos.ARC.Riemann42.c k) atTop
      (𝓝 ((1 - (6:ℂ) ^ (1 - s)) * riemannZeta s)) := by
  rw [← tour6_eq_compensated_zeta s hs1]
  exact Bastos.ARC.Riemann45.compensated_series_tendsto_LFunction s hs

-- French names kept as aliases (cited in earlier documents).
alias somme_du_tour_six := sum_over_block_six
alias LFunction_un_est_zeta := LFunction_full_eq_zeta
alias tour6_se_decompose := tour6_decompose
alias tour6_est_zeta_compense := tour6_eq_compensated_zeta
alias facteur_cloture_six := closure_factor_six_re_eq_one
alias zeros_de_zeta_sont_zeros_du_tour_six := zeta_zeros_iff_tour6_zeros
alias somme_compensee_tend_vers_zeta := compensated_sum_tendsto_zeta

end Bastos.ARC.Riemann46

#print axioms Bastos.ARC.Riemann46.LFunction_full_eq_zeta
#print axioms Bastos.ARC.Riemann46.tour6_decompose
#print axioms Bastos.ARC.Riemann46.tour6_eq_compensated_zeta
#print axioms Bastos.ARC.Riemann46.closure_factor_six_re_eq_one
#print axioms Bastos.ARC.Riemann46.zeta_zeros_iff_tour6_zeros
#print axioms Bastos.ARC.Riemann46.compensated_sum_tendsto_zeta
