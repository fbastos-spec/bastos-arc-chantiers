/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 6: their zeta is a compensated block.
(a) `tour3_sums_to_zero`: the block of 3 weighs −2, 1, 1; the closure returns the two addresses, the block sums to 0.
(b) `compensated_block_everywhere`: the compensated block exists everywhere, without a break.
(c) `zeta_is_compensated_block`: everywhere except at 1, the compensated block equals (1 − 3^(1−s)) times their zeta.
(d) `closure_factor`: the closure factor vanishes only on Re s = 1.
(e) `zeta_zeros_iff_block_zeros`: off Re s = 1, a zero of their zeta is exactly a zero of the
    compensated block. Their zeros are those of a block whose closure was turned against the addresses.
Source: ARC_compensation_2026-11-29_v3, section 17.
-/
import Mathlib

open Complex HurwitzZeta

namespace Bastos.ARC.Riemann6

theorem sum_over_block (f : ZMod 3 → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- The compensated block of 3: addresses 1 and 2 weigh 1, the closure weighs −2. -/
noncomputable def tour3 : ZMod 3 → ℂ := fun j => if j = 0 then -2 else 1

/-- (a) The block compensates: it sums to 0. -/
theorem tour3_sums_to_zero : ∑ j, tour3 j = 0 := by
  rw [sum_over_block]; simp [tour3, show (2 : ZMod 3) ≠ 0 by decide]; norm_num

/-- (b) The compensated block exists everywhere. -/
theorem compensated_block_everywhere : Differentiable ℂ (ZMod.LFunction tour3) :=
  ZMod.differentiable_LFunction_of_sum_zero tour3_sums_to_zero

/-- (c) Their zeta, everywhere except at 1: the compensated block divided by the closure factor. -/
theorem zeta_is_compensated_block (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction tour3 s = (1 - (3:ℂ) ^ (1 - s)) * riemannZeta s := by
  have hχ := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 3) hs
  have h3 : (Nat.primeFactors 3) = {3} := Nat.Prime.primeFactors Nat.prime_three
  rw [h3, Finset.prod_singleton] at hχ
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction,
    ZMod.LFunction] at hχ
  simp only [ZMod.LFunction]
  rw [sum_over_block] at hχ ⊢
  have c0 : (1 : DirichletCharacter ℂ 3) 0 = 0 := MulChar.map_nonunit _ (by decide)
  have c1 : (1 : DirichletCharacter ℂ 3) 1 = 1 := MulChar.map_one _
  have c2 : (1 : DirichletCharacter ℂ 3) 2 = 1 := MulChar.one_apply (by decide)
  rw [c0, c1, c2] at hχ
  have t0 : tour3 0 = -2 := by simp [tour3]
  have t1 : tour3 1 = 1 := by simp [tour3]
  have t2 : tour3 2 = 1 := by simp [tour3]; decide
  rw [t0, t1, t2]
  have hz : hurwitzZeta (ZMod.toAddCircle (0 : ZMod 3)) s = riemannZeta s := by
    simp [hurwitzZeta_zero]
  rw [hz]
  have e : (3:ℂ) ^ (1 - s) = 3 * (3:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have n3 : ((3:ℕ):ℂ) = 3 := by norm_num
  rw [n3] at hχ ⊢
  rw [e]
  linear_combination hχ

/-- (d) The closure factor vanishes only on Re s = 1. -/
theorem closure_factor (s : ℂ) (h : (1:ℂ) - (3:ℂ) ^ (1 - s) = 0) : s.re = 1 := by
  have h1 : ‖(3:ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h3 : ((3:ℝ):ℂ) = (3:ℂ) := by norm_num
  rw [← h3, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (e) Their zeros are the zeros of the compensated block. -/
theorem zeta_zeros_iff_block_zeros (s : ℂ) (hs : s.re ≠ 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction tour3 s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hf : (1:ℂ) - (3:ℂ) ^ (1 - s) ≠ 0 := fun h => hs (closure_factor s h)
  rw [zeta_is_compensated_block s hs1]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.mp h).resolve_left hf

-- French names kept as aliases (cited in earlier documents).
alias somme_du_tour := sum_over_block
alias tour3_a_zero := tour3_sums_to_zero
alias prolongement_par_le_zero := compensated_block_everywhere
alias zeta_est_le_tour_compense := zeta_is_compensated_block
alias facteur_cloture := closure_factor
alias zeros_de_zeta_sont_zeros_du_tour := zeta_zeros_iff_block_zeros

end Bastos.ARC.Riemann6

#print axioms Bastos.ARC.Riemann6.tour3_sums_to_zero
#print axioms Bastos.ARC.Riemann6.compensated_block_everywhere
#print axioms Bastos.ARC.Riemann6.zeta_is_compensated_block
#print axioms Bastos.ARC.Riemann6.closure_factor
#print axioms Bastos.ARC.Riemann6.zeta_zeros_iff_block_zeros
