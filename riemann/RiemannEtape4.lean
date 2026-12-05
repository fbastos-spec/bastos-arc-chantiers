/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 4: the killed closure.
(a) `keep_the_closure`: weights that return by turns, that keep products and that keep the
    closure (place q is not 0) equal 1 everywhere: this is zeta itself, and nothing else.
(b) `smooth_and_square`: their zeta, times the factor of the square 9, gives exactly the addresses 1 to 8;
    their smooth sum is the sum from which the 9 has been removed.
(c) `zeros_of_killed_square`: killing the closure adds the factor 1 − 9^(−s), all of whose zeros lie
    on a single line, Re s = 0. The zeros are manufactured by the killed closure.
Sources: ARC_compensation_2026-11-29_v3, sections 6, 13, 14 (compiled on 29 November 2026).
-/
import Mathlib

namespace Bastos.ARC.Riemann4

/-- (a) Keeping the closure: every place weighs 1. -/
theorem keep_the_closure {K : Type*} [Field K] (a : ℕ → K) (q : ℕ)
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

/-- (b) Their smooth sum: zeta times the factor of the square 9 gives only the addresses 1 to 8. -/
theorem smooth_and_square {s : ℂ} (hs : 1 < s.re) :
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

/-- (c) Killing the closure: the zeros of the factor 1 − 9^(−s) all lie on Re s = 0. -/
theorem zeros_of_killed_square (s : ℂ) (h : (1:ℂ) - (9:ℂ) ^ (-s) = 0) : s.re = 0 := by
  have h1 : ‖(9:ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h9 : ((9:ℝ):ℂ) = (9:ℂ) := by norm_num
  rw [← h9, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 9 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

-- French names kept as aliases (cited in earlier documents).
alias garder_la_cloture := keep_the_closure
alias lisse_et_carre := smooth_and_square
alias zeros_du_carre_tue := zeros_of_killed_square

end Bastos.ARC.Riemann4

#print axioms Bastos.ARC.Riemann4.keep_the_closure
#print axioms Bastos.ARC.Riemann4.smooth_and_square
#print axioms Bastos.ARC.Riemann4.zeros_of_killed_square
