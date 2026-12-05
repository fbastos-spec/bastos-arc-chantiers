/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
import RiemannEtape43
import RiemannEtape32

/-!
# Step 44 · Where the plain sum exists, the limit is their L-function

For `Re s > 1`, the limit `G s` of the period-6 compensated series (step 43) is the
absolutely convergent Dirichlet series `∑ c(n) n^(-s)`, and that series is Mathlib's
`ZMod.LFunction tour6 s` (step 32), equal to `(1 - 6^(1-s)) ζ(s)`.
Step 45 carries the equality into the whole strip, by uniqueness.
-/

namespace Bastos.ARC.Riemann44

open Finset Filter Topology Complex
open Bastos.ARC.Riemann42 Bastos.ARC.Riemann43

/-- The period-6 weights are bounded by 5. -/
theorem norm_c_le (n : ℕ) (hn : n ≠ 0) : ‖c n‖ ≤ 5 := by
  simp only [c, if_neg hn]
  unfold w
  split_ifs <;> norm_num

/-- **For `Re s > 1`, the limit is the Dirichlet series.** -/
theorem G_eq_LSeries (s : ℂ) (hs : 1 < s.re) : G s = LSeries c s := by
  have hS : LSeriesSummable c s := LSeriesSummable_of_bounded_of_one_lt_re norm_c_le hs
  have h1 : Tendsto (fun n ↦ ∑ k ∈ range (n + 1), LSeries.term c s k) atTop (𝓝 (LSeries c s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS.hasSum.tendsto_sum_nat
  have h2 : (fun n : ℕ ↦ ∑ k ∈ range (n + 1), LSeries.term c s k) =
      fun n : ℕ ↦ ∑ k ∈ Icc (0 : ℕ) n, (((k : ℕ) : ℝ) : ℂ) ^ (-s) * c k := by
    funext n
    rw [Nat.range_succ_eq_Icc_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LSeries.term_def₀ (by simp [c]) s k, Complex.ofReal_natCast, mul_comm]
  rw [h2] at h1
  exact tendsto_nhds_unique (tendsto_G s (by linarith)) h1

/-- **The Dirichlet series of the weights is their L-function.** -/
theorem LSeries_c_eq_LFunction (s : ℂ) (hs : 1 < s.re) :
    LSeries c s = ZMod.LFunction Bastos.ARC.Riemann32.tour6 s := by
  rw [ZMod.LFunction_eq_LSeries _ hs]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  simp only [c, if_neg hn, Bastos.ARC.Riemann32.tour6, w]
  by_cases h : n % 6 = 0
  · have hz : (n : ZMod 6) = 0 := (ZMod.natCast_eq_zero_iff n 6).2 (Nat.dvd_of_mod_eq_zero h)
    simp [h, hz]
  · have hz : (n : ZMod 6) ≠ 0 :=
      fun h' ↦ h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n 6).1 h'))
    simp [h, hz]

/-- **For `Re s > 1`, the limit of the compensated series is their L-function.** -/
theorem G_eq_LFunction_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    G s = ZMod.LFunction Bastos.ARC.Riemann32.tour6 s := by
  rw [G_eq_LSeries s hs, LSeries_c_eq_LFunction s hs]

end Bastos.ARC.Riemann44

#print axioms Bastos.ARC.Riemann44.norm_c_le
#print axioms Bastos.ARC.Riemann44.G_eq_LSeries
#print axioms Bastos.ARC.Riemann44.LSeries_c_eq_LFunction
#print axioms Bastos.ARC.Riemann44.G_eq_LFunction_of_one_lt
