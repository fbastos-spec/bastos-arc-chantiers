/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 35: Landau (1905), written out in full.
Source: M. Rubinstein, plan of the shortened proof, v1.5, step 1, lemma 1.1.

Statement (Dirichlet series form): if a series Σ a(n) n^(−s) has weights a(n) ≥ 0, converges
absolutely for Re s > σ, and continues to a function differentiable on a disc around the real
point σ, then it already converges further left, at σ − r/8.
In other words: a series with unsigned weights does not continue beyond its edge on the real axis.

The proof uses only the real axis. We stand at the real point c = σ + r/4 and write the
Taylor expansion to the left, down to c − t with t = 3r/8. The k-th derivative of the series
at c is (−1)^k Σ a(n) (log n)^k n^(−c); the k-th term of the expansion is therefore
Σ a(n) n^(−c) (t log n)^k / k!, without sign. Summing over k gives back, place by place,
a(n) n^(−c) n^t (`stepping_back_is_scaling`): moving the exponent back by t multiplies each place
n by n^t. Nothing being negative, nothing compensates, and the sum of all places exists at c − t.
-/
import Mathlib

open Complex LSeries Filter Set
open scoped ComplexOrder Nat

namespace Bastos.ARC.Riemann35

/-- Moving the exponent back by t multiplies place n by n^t: Σ_k (t log n)^k / k! = n^t. -/
theorem stepping_back_is_scaling (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    HasSum (fun k : ℕ => (t * Real.log n) ^ k / k !) ((n : ℝ) ^ t) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log n) t, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (t * Real.log n)

/-- The real weight behind an unsigned complex weight. -/
theorem real_weight {a : ℕ → ℂ} (ha : 0 ≤ a) (n : ℕ) : a n = ((a n).re : ℂ) := by
  have h := (Complex.nonneg_iff.mp (ha n))
  exact Complex.ext (by simp) (by simp [h.2.symm])

/-- The term of the k-times differentiated series, at a real point, is real and unsigned. -/
theorem derived_term (a : ℕ → ℂ) (ha : 0 ≤ a) (k : ℕ) (c : ℝ) (n : ℕ) :
    term (LSeries.logMul^[k] a) (c : ℂ) n
      = (((if n = 0 then 0 else Real.log n ^ k * (a n).re * (n : ℝ) ^ (-c)) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hiter : (LSeries.logMul^[k] a) n = (Real.log n : ℂ) ^ k * a n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]
      push_cast; ring
  rw [term_of_ne_zero hn, hiter, if_neg hn, real_weight ha n]
  rw [Real.rpow_neg hpos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le]
  push_cast
  field_simp
  try simp

/-- **Landau (1905).** A series with unsigned weights, continued by a function differentiable around
    the real point σ of its edge, already converges at σ − r/8. -/
theorem landau {a : ℕ → ℂ} (ha : 0 ≤ a) {σ r : ℝ} (hr : 0 < r)
    (habs : abscissaOfAbsConv a ≤ σ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (σ : ℂ) r))
    (hEq : ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re → F s = LSeries a s) :
    LSeriesSummable a ((σ - r / 8 : ℝ) : ℂ) := by
  set c : ℝ := σ + r / 4 with hc
  set t : ℝ := 3 * r / 8 with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  -- the disc around c lies in the disc around σ
  have hsub : Metric.ball (c : ℂ) (r / 2) ⊆ Metric.ball (σ : ℂ) r := by
    apply Metric.ball_subset_ball'
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hc,
      show σ + r / 4 - σ = r / 4 by ring, abs_of_pos (by positivity)]
    linarith
  have hFc : DifferentiableOn ℂ F (Metric.ball (c : ℂ) (r / 2)) := hF.mono hsub
  -- around c, F is the series
  set U : Set ℂ := Metric.ball (c : ℂ) (r / 2) ∩ {s | σ < s.re} with hU
  have hUo : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hcU : (c : ℂ) ∈ U := ⟨Metric.mem_ball_self (by positivity), by simp [hc]; linarith⟩
  have hEqU : EqOn F (LSeries a) U := fun s hs => hEq s (hsub hs.1) hs.2
  have habs_c : abscissaOfAbsConv a < ((c : ℂ)).re := by
    simp only [Complex.ofReal_re]
    exact lt_of_le_of_lt habs (by exact_mod_cast (show σ < c by rw [hc]; linarith))
  have hder : ∀ k, iteratedDeriv k F c = (-1) ^ k * LSeries (LSeries.logMul^[k] a) c := by
    intro k
    rw [hEqU.iteratedDeriv_of_isOpen hUo k hcU, LSeries_iteratedDeriv k habs_c]
  -- the Taylor expansion at z = c − t
  set z : ℂ := ((c - t : ℝ) : ℂ) with hz
  have hzball : z ∈ Metric.ball (c : ℂ) (r / 2) := by
    rw [Metric.mem_ball, hz, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show c - t - c = -t by ring, abs_neg, abs_of_nonneg ht0, ht]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hFc hzball
  -- each term of the expansion is Σ_n a(n) n^(−c) (t log n)^k / k!
  set g : ℕ → ℕ → ℝ := fun k n =>
    if n = 0 then 0 else (a n).re * (n : ℝ) ^ (-c) * ((t * Real.log n) ^ k / k !) with hg
  have hg0 : ∀ k n, 0 ≤ g k n := by
    intro k n
    simp only [hg]
    split_ifs with hn
    · exact le_rfl
    · have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hre : 0 ≤ (a n).re := (Complex.nonneg_iff.mp (ha n)).1
      positivity
  have hsum_n : ∀ k, HasSum (fun n => g k n)
      ((t ^ k / k !) * (LSeries (LSeries.logMul^[k] a) c).re) := by
    intro k
    have hs : LSeriesSummable (LSeries.logMul^[k] a) c := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      first
        | (rw [LSeries.abscissaOfAbsConv_logPowMul]; exact habs_c)
        | (rw [LSeries.absicssaOfAbsConv_logPowMul]; exact habs_c)
    have h1 := (hs.hasSum.mapL Complex.reCLM).mul_left (t ^ k / k !)
    have hfun : (fun n => g k n)
        = fun n => t ^ k / k ! * (Complex.reCLM ∘ term (LSeries.logMul^[k] a) c) n := by
      funext n
      simp only [Function.comp_apply, Complex.reCLM_apply]
      rw [derived_term a ha k c n, Complex.ofReal_re]
      simp only [hg]
      split_ifs
      · simp
      · rw [mul_pow]; ring
    rw [hfun]
    exact h1
  have hsum_k : HasSum (fun k => (t ^ k / k !) * (LSeries (LSeries.logMul^[k] a) c).re) (F z).re := by
    have h1 := hT.mapL Complex.reCLM
    have hfun : (fun k => (t ^ k / k !) * (LSeries (LSeries.logMul^[k] a) c).re)
        = Complex.reCLM ∘ (fun k : ℕ => (k ! : ℂ)⁻¹ • (z - c) ^ k • iteratedDeriv k F c) := by
      funext k
      simp only [Function.comp_apply, Complex.reCLM_apply, hder, smul_eq_mul, hz]
      rw [show ((c - t : ℝ) : ℂ) - c = ((-t : ℝ) : ℂ) by push_cast; ring]
      rw [show ((k ! : ℂ))⁻¹ * (((-t : ℝ) : ℂ) ^ k * ((-1) ^ k * LSeries (LSeries.logMul^[k] a) c))
          = (((t ^ k / k ! : ℝ)) : ℂ) * LSeries (LSeries.logMul^[k] a) c by
        push_cast
        have hm : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [neg_pow]
        field_simp
        linear_combination (↑t ^ k * LSeries (LSeries.logMul^[k] a) ↑c) * hm]
      rw [Complex.re_ofReal_mul]
    rw [hfun, show (F z).re = Complex.reCLM (F z) from rfl]
    exact h1
  -- unsigned weights allow the two sums to be exchanged
  have hprod : Summable (fun p : ℕ × ℕ => g p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => hg0 p.1 p.2)]
    refine ⟨fun k => (hsum_n k).summable, ?_⟩
    convert hsum_k.summable using 1
    funext k
    exact (hsum_n k).tsum_eq
  have hswap : Summable (fun n => ∑' k, g k n) := by
    have := hprod.prod_symm
    exact ((summable_prod_of_nonneg (fun p => hg0 p.2 p.1)).mp this).2
  -- place by place, the sum over k is a(n) n^(t − c)
  have hplace : ∀ n, ∑' k, g k n
      = if n = 0 then 0 else (a n).re * (n : ℝ) ^ (-(c - t)) := by
    intro n
    simp only [hg]
    split_ifs with hn
    · simp
    · have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [tsum_mul_left, (stepping_back_is_scaling t n hn).tsum_eq, mul_assoc,
        ← Real.rpow_add hpos]
      ring_nf
  -- conclusion: the series converges at c − t = σ − r/8
  have hct : c - t = σ - r / 8 := by rw [hc, ht]; ring
  rw [← hct]
  apply Summable.of_norm
  convert hswap using 1
  funext n
  rw [hplace n, LSeries.norm_term_eq]
  split_ifs with hn
  · rfl
  · have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [real_weight ha n, Complex.norm_real, Real.norm_of_nonneg (Complex.nonneg_iff.mp (ha n)).1,
      Complex.ofReal_re, Real.rpow_neg hpos.le, div_eq_mul_inv]
    try simp

-- French names kept as aliases (cited in earlier documents).
alias recul_est_une_echelle := stepping_back_is_scaling
alias poids_reel := real_weight
alias terme_derive := derived_term

end Bastos.ARC.Riemann35

#print axioms Bastos.ARC.Riemann35.stepping_back_is_scaling
#print axioms Bastos.ARC.Riemann35.derived_term
#print axioms Bastos.ARC.Riemann35.landau
