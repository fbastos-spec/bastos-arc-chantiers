/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
import Mathlib

/-!
# Step 42 · Convergence in the whole strip, for complex `s`, without continuation

If the partial sums of the coefficients `c` are `O(n ^ r)`, the Dirichlet series `∑ c k · k^(-s)`
converges (not absolutely: as a limit of partial sums) for every complex `s` with `r < Re s`.
This is Abel summation, already in Mathlib (`tendsto_sum_mul_atTop_nhds_one_sub_integral₀`); the
argument below follows Mathlib's own proof of `LSeries_eq_mul_integral`, without assuming
summability.

Applied to the period-6 compensated weights (partial sums `N % 6`, bounded by 5, so `r = 0`),
the series converges for every `s` with `0 < Re s`: the whole critical strip is reached by a
convergent sum of integers, with no analytic continuation.
-/

namespace Bastos.ARC.Riemann42

open Finset Filter MeasureTheory Topology Complex Asymptotics

/-- **Convergence from bounded growth of partial sums** (Abel summation). -/
theorem tendsto_of_partial_sums_bigO {f : ℕ → ℂ} (hf : f 0 = 0) {r : ℝ} (hr : 0 ≤ r) {s : ℂ}
    (hs : r < s.re) (hO : (fun n ↦ ∑ k ∈ Icc 0 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    ∃ L, Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * f k) atTop (𝓝 L) := by
  have h₁ : (-s - 1).re + r < -1 := by
    rwa [sub_re, one_re, neg_re, neg_sub_left, neg_add_lt_iff_lt_add, add_neg_cancel_comm]
  have h₂ : s ≠ 0 := ne_zero_of_re_pos (hr.trans_lt hs)
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (neg_ne_zero.mpr h₂)
  refine ⟨_, tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x : ℝ ↦ (x : ℂ) ^ (-s))
    (l := 0) f hf h₃ ?_ ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr h₁)⟩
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

/-- The period-6 compensated weight, as an integer. -/
def w (k : ℕ) : ℤ := if k % 6 = 0 then -5 else 1

/-- The same weight in `ℂ`, with the value 0 at `k = 0`. -/
def c (k : ℕ) : ℂ := if k = 0 then 0 else (w k : ℂ)

/-- The partial sums of the period-6 weights are `n % 6`. -/
theorem partial_sum_c (n : ℕ) : ∑ k ∈ Icc 0 n, c k = ((n % 6 : ℕ) : ℂ) := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih]
    have hz : ((n % 6 : ℕ) : ℤ) + w (n + 1) = (((n + 1) % 6 : ℕ) : ℤ) := by
      unfold w
      split_ifs <;> omega
    have hc : c (n + 1) = (w (n + 1) : ℂ) := by
      simp [c]
    have h2 := congrArg (fun z : ℤ ↦ (z : ℂ)) hz
    simp only [Int.cast_add, Int.cast_natCast] at h2
    rw [hc]
    exact h2

/-- The partial sums are bounded: `O(n ^ 0)`. -/
theorem partial_sum_c_bigO :
    (fun n ↦ ∑ k ∈ Icc 0 n, c k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
  refine IsBigO.of_bound 5 (Eventually.of_forall fun n ↦ ?_)
  rw [partial_sum_c, Real.rpow_zero, norm_one, mul_one, Complex.norm_natCast]
  have h : n % 6 ≤ 5 := by have := Nat.mod_lt n (by norm_num : 6 > 0); omega
  exact_mod_cast h

/-- **The compensated series converges in the whole strip.** For every complex `s` with
`0 < Re s`, the partial sums of `∑ c k · k^(-s)` converge. -/
theorem compensated_series_converges (s : ℂ) (hs : 0 < s.re) :
    ∃ L, Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * c k) atTop (𝓝 L) :=
  tendsto_of_partial_sums_bigO (by simp [c]) le_rfl hs partial_sum_c_bigO

end Bastos.ARC.Riemann42

#print axioms Bastos.ARC.Riemann42.tendsto_of_partial_sums_bigO
#print axioms Bastos.ARC.Riemann42.partial_sum_c
#print axioms Bastos.ARC.Riemann42.partial_sum_c_bigO
#print axioms Bastos.ARC.Riemann42.compensated_series_converges
