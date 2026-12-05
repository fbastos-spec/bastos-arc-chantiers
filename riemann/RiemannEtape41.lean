/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
import Mathlib

/-!
# Step 41 · The period-6 compensated series converges without continuation

Weights of period 6: `w n = 1` if 6 does not divide `n`, `w n = -5` if it does. Each block of
six consecutive integers sums to zero. Then:

* the partial sums of the weights are exactly `N % 6`, hence always between 0 and 5;
* the Dirichlet series `∑ w n · n^(-s)` is Cauchy for every real `s > 0` (Dirichlet's test),
  with no appeal to analytic continuation.
-/

namespace Bastos.ARC.Riemann41

open Filter Topology

/-- The period-6 compensated weight. -/
def w (n : ℕ) : ℤ := if n % 6 = 0 then -5 else 1

/-- **Partial sums of the weights.** The sum of `w 1, …, w N` equals `N % 6`. -/
theorem partial_sum_eq_mod (N : ℕ) :
    ∑ n ∈ Finset.range N, w (n + 1) = ((N % 6 : ℕ) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold w
    split_ifs with h <;> push_cast <;> omega

/-- **The partial sums never grow.** They always lie between 0 and 5. -/
theorem partial_sum_bounded (N : ℕ) :
    0 ≤ ∑ n ∈ Finset.range N, w (n + 1) ∧ ∑ n ∈ Finset.range N, w (n + 1) ≤ 5 := by
  rw [partial_sum_eq_mod]
  constructor <;> omega

/-- **Convergence for every real `s > 0`.** The partial sums of `∑ w(n) · n^(-s)` form a Cauchy
sequence (Dirichlet's test): bounded partial sums of the weights, against `n^(-s)` decreasing
to 0. -/
theorem compensated_series_cauchy (s : ℝ) (hs : 0 < s) :
    CauchySeq (fun N => ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-s) • (w (n + 1) : ℝ)) := by
  have hanti : Antitone (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
      have := (Nat.cast_le (α := ℝ)).2 hab
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hab' (by linarith)
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_rpow_neg_atTop hs).comp h2
  have hb : ∀ N, ‖∑ n ∈ Finset.range N, (w (n + 1) : ℝ)‖ ≤ 5 := by
    intro N
    obtain ⟨h1, h2⟩ := partial_sum_bounded N
    have hcast : (∑ n ∈ Finset.range N, (w (n + 1) : ℝ)) =
        ((∑ n ∈ Finset.range N, w (n + 1) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast h1)]
    exact_mod_cast h2
  exact hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded htend hb

end Bastos.ARC.Riemann41

#print axioms Bastos.ARC.Riemann41.partial_sum_eq_mod
#print axioms Bastos.ARC.Riemann41.partial_sum_bounded
#print axioms Bastos.ARC.Riemann41.compensated_series_cauchy
