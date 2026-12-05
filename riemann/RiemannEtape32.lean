/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 32: the 1 is the erased 6.
The author (3 December 2026): « The 1 is the erased 6. It is exactly the same thing as Yang-Mills. »

The parallel, step by step:
- Yang-Mills 25: writing 9 as 0 gives the mirror of the sites a fixed point, the seat.
  Here: on the block of 6, the 6 is written 0 and the whole rail of 7 is written 1.
- Yang-Mills 30: the gap is a strip read from the seat.
  Here: their continuation and its uniqueness are set on the whole plane except 1; the 1 is the excluded seat.
- Yang-Mills 31: the whole vacuum measure sits at the seat (μ_Ω = δ₀).
  Here: the whole divergence of the sum of the places is concentrated at 1, with residue 1.
- Yang-Mills 32: the erased phase. Here: step 1, `phase_drops_the_turn`.

(a) `seven_rail_written_one`: on the block of 6, every place 6k + 1 is written 1, every place 6k + 5 is written −1:
    the 1 of their notation is 6k + 1 with its 6k erased.
(b) `six_erased_into_one`: at s = 1, the 6 raised to the exponent 1 − s is 1; the factor 1 − 6^(1−s)
    vanishes only on Re s = 1.
(c) `tour6_compensated`: the block of 6 given back its closure (−5 at the closure, 1 at the five addresses) sums to 0,
    and its function is differentiable everywhere, 1 included: when the 6 keeps its closure, there is no pole.
(d) `seat_of_continuation`: their zeta is analytic on the whole plane minus 1, and all its
    divergence concentrates there: (s − 1) ζ(s) tends to 1 as s tends to 1.
(e) `mirror_of_seat`: the mirror s ↦ 1 − s sends the seat 1 to 0, where their zeta is −1/2.
-/
import Mathlib

open Complex Filter Set
open scoped Topology

namespace Bastos.ARC.Riemann32

/-- (a) On the block of 6, the rail of 7 is written 1 and the rail of 5 is written −1. -/
theorem seven_rail_written_one (k : ℕ) :
    ((6 * k + 1 : ℕ) : ZMod 6) = 1 ∧ ((6 * k + 5 : ℕ) : ZMod 6) = -1 ∧ ((6 * k : ℕ) : ZMod 6) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> rw [show (6 : ZMod 6) = 0 by decide] <;> simp <;> decide

/-- (b) At s = 1, the 6 is erased into 1; the factor 1 − 6^(1−s) vanishes only on Re s = 1. -/
theorem six_erased_into_one :
    (6 : ℂ) ^ ((1 : ℂ) - 1) = 1 ∧
    ∀ s : ℂ, (1 : ℂ) - (6 : ℂ) ^ (1 - s) = 0 → s.re = 1 := by
  refine ⟨by simp, ?_⟩
  intro s h
  have h1 : ‖(6 : ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h6 : ((6 : ℝ) : ℂ) = (6 : ℂ) := by norm_num
  rw [← h6, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- The block of 6 given back its closure: −5 at the closure, 1 at the five addresses. -/
noncomputable def tour6 : ZMod 6 → ℂ := fun j => if j = 0 then -5 else 1

/-- (c) The block of 6 sums to 0. -/
theorem tour6_sums_to_zero : ∑ j, tour6 j = 0 := by
  show ∑ j : Fin 6, tour6 j = 0
  rw [Fin.sum_univ_six]
  change (-5 : ℂ) + 1 + 1 + 1 + 1 + 1 = 0
  norm_num

/-- (c) When the 6 keeps its closure, there is no pole: differentiable everywhere, 1 included. -/
theorem tour6_compensated : Differentiable ℂ (ZMod.LFunction tour6) :=
  ZMod.differentiable_LFunction_of_sum_zero tour6_sums_to_zero

/-- (d) The seat: analytic off 1, and the whole divergence concentrated at 1, residue 1. -/
theorem seat_of_continuation :
    AnalyticOnNhd ℂ riemannZeta {1}ᶜ ∧
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  ⟨analyticOn_riemannZeta, riemannZeta_residue_one⟩

/-- (e) The mirror sends the seat 1 to 0, where their zeta is −1/2. -/
theorem mirror_of_seat : (1 : ℂ) - 1 = 0 ∧ riemannZeta (1 - 1) = -1 / 2 := by
  refine ⟨by ring, ?_⟩
  rw [sub_self]; exact riemannZeta_zero

-- French names kept as aliases (cited in earlier documents).
alias rail_du_sept_ecrit_un := seven_rail_written_one
alias six_efface_en_un := six_erased_into_one
alias tour6_a_zero := tour6_sums_to_zero
alias tour6_compense := tour6_compensated
alias siege_du_prolongement := seat_of_continuation
alias miroir_du_siege := mirror_of_seat

end Bastos.ARC.Riemann32

#print axioms Bastos.ARC.Riemann32.seven_rail_written_one
#print axioms Bastos.ARC.Riemann32.six_erased_into_one
#print axioms Bastos.ARC.Riemann32.tour6_sums_to_zero
#print axioms Bastos.ARC.Riemann32.tour6_compensated
#print axioms Bastos.ARC.Riemann32.seat_of_continuation
#print axioms Bastos.ARC.Riemann32.mirror_of_seat
