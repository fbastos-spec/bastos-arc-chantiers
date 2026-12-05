/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
import RiemannEtape42

/-!
# Step 43 · The limit of the compensated series, written as an integral

Step 42 proved that the partial sums of the period-6 compensated series converge for every
complex `s` with `0 < Re s`. Here the limit is written explicitly (Abel summation):

  `lim ∑_{k ≤ n} c(k) k^(-s) = s · ∫_{1}^{∞} (∑_{k ≤ t} c(k)) · t^(-(s+1)) dt`,

an integral of a bounded step function against `t^(-(s+1))`. This is the form from which the
identification with `(1 - 6^(1-s)) ζ(s)` in the strip follows (next step).
-/

namespace Bastos.ARC.Riemann43

open Finset Filter MeasureTheory Topology Complex Asymptotics
open Bastos.ARC.Riemann42

/-- **The explicit limit** (Abel summation), for any coefficients whose partial sums are
`O(n ^ r)` with `r < Re s`. -/
theorem tendsto_integral_of_partial_sums_bigO {f : ℕ → ℂ} (hf : f 0 = 0) {r : ℝ} (hr : 0 ≤ r)
    {s : ℂ} (hs : r < s.re) (hO : (fun n ↦ ∑ k ∈ Icc 0 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * f k) atTop
      (𝓝 (s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 0 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)))) := by
  have h₁ : (-s - 1).re + r < -1 := by
    rwa [sub_re, one_re, neg_re, neg_sub_left, neg_add_lt_iff_lt_add, add_neg_cancel_comm]
  have h₂ : s ≠ 0 := ne_zero_of_re_pos (hr.trans_lt hs)
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (neg_ne_zero.mpr h₂)
  have key : s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 0 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) =
      0 - ∫ t in Set.Ioi (1 : ℝ),
        deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k := by
    rw [zero_sub, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    try dsimp only
    rw [Complex.deriv_ofReal_cpow_const (zero_lt_one.trans ht).ne' (neg_ne_zero.mpr h₂)]
    ring_nf
  rw [key]
  refine tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x : ℝ ↦ (x : ℂ) ^ (-s))
    (l := 0) f hf h₃ ?_ ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr h₁)
  · exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
      integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one
        (by simpa using hr.trans_lt hs)).locallyIntegrableOn
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re - r))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by rwa [sub_pos])).comp tendsto_natCast_atTop_atTop
    refine (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _ ?_ hO ?_).trans_tendsto hlim
    · exact isBigO_norm_left.mp <| (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
    · linarith
  · refine .mul_atTop_rpow_of_isBigO_rpow (-(s + 1).re) r _ ?_ ?_ (by rw [← neg_re, neg_add'])
    · have key := isBigO_deriv_ofReal_cpow_const_atTop (-s)
      have e : (-s).re - 1 = -(s + 1).re := by
        first | (simp only [neg_re, add_re, one_re]; ring) | (simp; ring) | simp
      rw [e] at key
      exact key
    · exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
        isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)

/-- The limit of the period-6 compensated series. -/
noncomputable def G (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 0 ⌊t⌋₊, c k) * (t : ℂ) ^ (-(s + 1))

/-- **The compensated series converges to `G s` in the whole strip.** -/
theorem tendsto_G (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * c k) atTop (𝓝 (G s)) :=
  tendsto_integral_of_partial_sums_bigO (by simp [c]) le_rfl hs partial_sum_c_bigO

end Bastos.ARC.Riemann43

#print axioms Bastos.ARC.Riemann43.tendsto_integral_of_partial_sums_bigO
#print axioms Bastos.ARC.Riemann43.tendsto_G
