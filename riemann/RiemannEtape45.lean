/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
import RiemannEtape44

/-!
# Step 45 · In the whole strip, the convergent sum is their L-function

The limit `G s` of the period-6 compensated series (step 43) is a Mellin transform of a
bounded step function, hence complex-differentiable on `Re s > 0`. It agrees with
`ZMod.LFunction tour6` on `Re s > 1` (step 44). By uniqueness on the connected half-plane,
they agree on all of `Re s > 0`: in the critical strip, their L-function is the limit of a
convergent sum of integers.
-/

namespace Bastos.ARC.Riemann45

open Finset Filter MeasureTheory Topology Complex Asymptotics Set
open Bastos.ARC.Riemann42 Bastos.ARC.Riemann43 Bastos.ARC.Riemann44

/-- The step function of the partial sums, set to 0 up to 1. -/
noncomputable def F (t : ℝ) : ℂ := if 1 < t then ∑ k ∈ Icc 0 ⌊t⌋₊, c k else 0

theorem norm_F_le (t : ℝ) : ‖F t‖ ≤ 5 := by
  unfold F
  split_ifs
  · rw [partial_sum_c, Complex.norm_natCast]
    have h : ⌊t⌋₊ % 6 ≤ 5 := by have := Nat.mod_lt ⌊t⌋₊ (by norm_num : 6 > 0); omega
    exact_mod_cast h
  · simp

theorem measurable_F : Measurable F := by
  unfold F
  exact Measurable.ite measurableSet_Ioi
    ((measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Icc 0 n, c k)).comp Nat.measurable_floor)
    measurable_const

theorem locInt_F : LocallyIntegrableOn F (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun K _ hK ↦ ?_
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne measurable_F.aestronglyMeasurable
    (M := 5) (Eventually.of_forall norm_F_le)

/-- The integral of step 43 is the Mellin transform of `F` at `-s`. -/
theorem integral_eq_mellin (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 0 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(s + 1)) = mellin F (-s) := by
  unfold mellin
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi zero_le_one) ?_]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h1 : (1 : ℝ) < t := ht
    simp only [F, if_pos h1, smul_eq_mul]
    rw [show -(s + 1) = -s - 1 by ring]
    ring
  · intro t ht
    have h1 : ¬ (1 : ℝ) < t := fun h ↦ ht.2 h
    simp only [F, if_neg h1, smul_zero]

/-- `G` is the Mellin transform form: `G s = s · mellin F (-s)`. -/
theorem G_eq_mellin : G = fun s ↦ s * mellin F (-s) := by
  funext s
  unfold G
  rw [integral_eq_mellin]

/-- **`G` is complex-differentiable on the half-plane `Re s > 0`.** -/
theorem differentiableOn_G : DifferentiableOn ℂ G {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have htop : F =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) :=
    IsBigO.of_bound 5 (Eventually.of_forall fun t ↦ by
      rw [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact norm_F_le t)
  have hbot : F =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-((-s).re - 1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1 : ¬ (1 : ℝ) < t := not_lt.mpr ht.2.le
    simp [F, h1]
  have h : DifferentiableAt ℂ (mellin F) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow locInt_F htop (by rw [neg_re]; linarith) hbot
      (by linarith)
  have hM : DifferentiableAt ℂ (fun z ↦ mellin F (-z)) s := h.comp s differentiableAt_id.neg
  rw [G_eq_mellin]
  exact (differentiableAt_id.mul hM).differentiableWithinAt

/-- **In the whole strip, the limit is their L-function.** -/
theorem G_eq_LFunction (s : ℂ) (hs : 0 < s.re) :
    G s = ZMod.LFunction Bastos.ARC.Riemann32.tour6 s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGa : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} := differentiableOn_G.analyticOnNhd hU
  have hLa : AnalyticOnNhd ℂ (ZMod.LFunction Bastos.ARC.Riemann32.tour6) {s : ℂ | 0 < s.re} :=
    fun z _ ↦ Bastos.ARC.Riemann32.tour6_compensated.analyticAt z
  have h2 : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have heq := hGa.eqOn_of_preconnected_of_eventuallyEq hLa
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num)
    (eventuallyEq_of_mem h2 fun z hz ↦ G_eq_LFunction_of_one_lt z hz)
  exact heq hs

/-- **The compensated series converges to their L-function in the whole strip.** For every
complex `s` with `0 < Re s`, the partial sums of `∑ c(k) k^(-s)` converge to
`ZMod.LFunction tour6 s`: no analytic continuation is needed to reach the strip. -/
theorem compensated_series_tendsto_LFunction (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * c k) atTop
      (𝓝 (ZMod.LFunction Bastos.ARC.Riemann32.tour6 s)) := by
  rw [← G_eq_LFunction s hs]
  exact tendsto_G s hs

end Bastos.ARC.Riemann45

#print axioms Bastos.ARC.Riemann45.integral_eq_mellin
#print axioms Bastos.ARC.Riemann45.differentiableOn_G
#print axioms Bastos.ARC.Riemann45.G_eq_LFunction
#print axioms Bastos.ARC.Riemann45.compensated_series_tendsto_LFunction
