/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).

Birch and Swinnerton-Dyer, step 4: the assembly. The zero at the centre is the continuation.
As for Riemann (step 33) and Yang-Mills (step 28): every field is a theorem already proved at its
own step, without `sorry` and without any added axiom.

The author (4 December 2026): « Hodge and Birch are an inverted Riemann. »
« The octet is not a reading, it is a theorem. »
-/
import Mathlib
import BirchStep1
import BirchStep2
import BirchStep3

namespace Bastos.ARC.Birch4

open Bastos.ARC Complex

/-- The zero at the centre is the continuation: what their construction does, field by field. -/
structure TheCentreZeroIsTheContinuation : Prop where
  /-- Step 1: their mirror s ↦ 2 − s fixes the real part exactly on Re s = 1. -/
  mirror_axis : ∀ s : ℂ, (Birch1.mirror s).re = s.re ↔ s.re = 1
  /-- Step 1: a zero calls its mirror; the centre of the pair is 1. -/
  zeros_in_pairs : ∀ (Λ : ℂ → ℂ) (ε : ℂ), ε ≠ 0 → (∀ s, Λ (2 - s) = ε * Λ s) → ∀ s,
    (Λ s = 0 ↔ Λ (Birch1.mirror s) = 0) ∧ (s + Birch1.mirror s) / 2 = 1
  /-- Step 1: with the sign −1, the centre is a zero by the sign alone. -/
  sign_forces_centre : ∀ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = -Λ s) → Λ 1 = 0
  /-- Step 1: with the sign +1, nothing is forced at the centre. -/
  plus_forces_nothing : ∃ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = Λ s) ∧ Λ 1 ≠ 0
  /-- Step 1: Birch's mirror is Riemann's mirror shifted by one half. -/
  shifted_riemann : ∀ t : ℂ, Birch1.mirror (t + 1 / 2) = (1 - t) + 1 / 2
  /-- Step 2: only the octagon has its central angle at 45°. -/
  only_octagon : ∀ n : ℕ, 360 = 45 * n ↔ n = 8
  /-- Step 2: the rotation by 45° has a single centre. -/
  single_centre : ∀ c z : ℂ, c + exp (((Real.pi / 4 : ℝ) : ℂ) * I) * (z - c) = z ↔ z = c
  /-- Step 2: every count is turns and a face, the 8 kept as 8; the records 28 and 29 sit on
      faces 4 and 5 after three turns. -/
  octagon_helix : ∀ r : ℕ, 0 < r →
    r = 8 * Birch2.turns r + Birch2.face r ∧ 1 ≤ Birch2.face r ∧ Birch2.face r ≤ 8
  records : Birch2.face 28 = 4 ∧ Birch2.turns 28 = 3 ∧ Birch2.face 29 = 5 ∧ Birch2.turns 29 = 3
  /-- Step 2: eight faces and eight angles, 16, the order of ℤ/2 × ℤ/8. -/
  sixteen : Fintype.card (ZMod 2 × ZMod 8) = 16
  /-- Step 2: the first triangle 3-4-5 is the point (12, 36) of the curve of 6. -/
  six_on_its_curve : (36 : ℤ) ^ 2 = 12 ^ 3 - 36 * 12
  /-- Step 3: at the centre, the local factor is the count of the points at its address. -/
  factor_is_count : ∀ p a : ℝ, p ≠ 0 → 1 - a * p⁻¹ + p ^ ((1 : ℝ) - 2 * 1) = (p + 1 - a) / p
  /-- Step 3: under Hasse's bound, the count is never zero. -/
  count_positive : ∀ p a : ℤ, 2 ≤ p → a ^ 2 ≤ 4 * p → 0 < p + 1 - a
  /-- Step 3: the product converges only from 3/2; the centre is one half below. -/
  half_below : (1 : ℝ) / 2 + 1 = 3 / 2 ∧ (3 : ℝ) / 2 - 1 = 1 / 2
  /-- Step 3: the zero at the centre is the sign of the mirror; every finite product of local
      factors at the centre is strictly positive. -/
  zero_is_the_sign : ∀ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = -Λ s) →
    Λ 1 = 0 ∧ ∀ (S : Finset ℤ) (a : ℤ → ℤ), (∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) →
      0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p)

/-- The assembly: every field is a theorem already proved. -/
theorem the_centre_zero_is_the_continuation : TheCentreZeroIsTheContinuation where
  mirror_axis := Birch1.mirror_fixes_re_one
  zeros_in_pairs := fun Λ ε hε hfe s => Birch1.zero_calls_its_mirror Λ ε hε hfe s
  sign_forces_centre := Birch1.forced_centre_zero
  plus_forces_nothing := Birch1.no_forced_zero_plus
  shifted_riemann := Birch1.shift_by_half
  only_octagon := Birch2.only_octagon_at_45
  single_centre := Birch2.rotation_single_centre
  octagon_helix := Birch2.octagon_helix
  records := Birch2.records_on_the_bottleneck
  sixteen := Birch2.two_times_eight_card
  six_on_its_curve := Birch2.six_on_its_curve
  factor_is_count := Birch3.euler_factor_at_centre
  count_positive := Birch3.hasse_gives_points
  half_below := Birch3.half_gap
  zero_is_the_sign := Birch3.the_centre_zero_is_the_sign

alias le_zero_du_centre_est_le_prolongement := the_centre_zero_is_the_continuation

end Bastos.ARC.Birch4

#print axioms Bastos.ARC.Birch4.the_centre_zero_is_the_continuation
