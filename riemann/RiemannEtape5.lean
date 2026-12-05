/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 5: the matryoshka.
(a) `closure_splits`: the sum up to 9N is 9^(−s) times the sum up to N, plus the addresses
    1 to 8 only. The closure returns the sum one level down.
(b) `complete_fold`: turn after turn, the sum folds onto itself; what is not folded is made of the
    addresses 1 to 8. Their zeta is this fold with the 9 thrown away.
Source: ARC_compensation_2026-11-29_v3, section 12; Poincaré est la matriochka.
-/
import Mathlib

open Finset

namespace Bastos.ARC.Riemann5

/-- The Riemann sum up to M. -/
noncomputable def S (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ Icc 1 M, (n:ℂ) ^ (-s)
/-- The same sum without the closure: only the addresses 1 to 8 of each turn. -/
noncomputable def A (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ (Icc 1 M).filter (fun n => ¬ 9 ∣ n), (n:ℂ) ^ (-s)

/-- (a) The closure splits the sum. -/
theorem closure_splits (N : ℕ) (s : ℂ) : S s (9 * N) = (9:ℂ) ^ (-s) * S s N + A s (9 * N) := by
  unfold S A
  rw [← sum_filter_add_sum_filter_not (Icc 1 (9 * N)) (fun n => 9 ∣ n)]
  congr 1
  rw [mul_sum]
  symm
  apply sum_nbij' (fun m => 9 * m) (fun n => n / 9)
  · intro m hm; simp only [mem_Icc, mem_filter] at hm ⊢; omega
  · intro n hn; simp only [mem_Icc, mem_filter] at hn ⊢; omega
  · intro m _; simp
  · intro n hn; simp only [mem_filter] at hn; exact Nat.mul_div_cancel' hn.2
  · intro m _; push_cast
    have := Complex.natCast_mul_natCast_cpow 9 m (-s); push_cast at this; rw [this]

/-- (b) The complete fold, like a matryoshka. -/
theorem complete_fold (s : ℂ) (K : ℕ) :
    S s (9 ^ K) = ((9:ℂ) ^ (-s)) ^ K + ∑ k ∈ range K, ((9:ℂ) ^ (-s)) ^ k * A s (9 ^ (K - k)) := by
  induction K with
  | zero => simp [S]
  | succ K ih =>
    rw [pow_succ', closure_splits, ih, sum_range_succ']
    simp only [Nat.succ_sub_succ, pow_zero, one_mul, Nat.sub_zero, pow_succ, mul_add, mul_sum]
    ring_nf

-- French names kept as aliases (cited in earlier documents).
alias cloture_scindee := closure_splits
alias repli_complet := complete_fold

end Bastos.ARC.Riemann5

#print axioms Bastos.ARC.Riemann5.closure_splits
#print axioms Bastos.ARC.Riemann5.complete_fold
