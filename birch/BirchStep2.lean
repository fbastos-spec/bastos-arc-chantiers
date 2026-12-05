/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 2 · The spiral of the octagon and its single centre

The author (4 December 2026): « It is the eight faces of the octagon, the eight 45 degrees; there
is no other centre that can produce them, logic by the inverse. » And: « the form is also a
spiral that winds. » The octagon does not close the count at 8: at every turn its eight faces
come back, one every 45°, one level higher.

What Lean proves here is the structure; that the rank of an elliptic curve is read on it is the
author's reading (L), to be confronted with curves.

(a) `octagon_helix`: every positive integer r is written uniquely r = 8 × turns + face, with the
    face from 1 to 8 (the 8 kept as 8, never 0).
(b) `face_angle`: the face f sits at 45 × f degrees; eight faces close the turn, 8 × 45 = 360.
(c) `records_on_the_bottleneck`: 28 = 3 × 8 + 4 and 29 = 3 × 8 + 5: three turns, faces 4 and 5,
    the pair of the bottleneck (arithmetic only).
(d) `rotation_single_centre`: a rotation by 45° about a point c fixes c and nothing else: no other
    centre produces the eight faces.
-/

namespace Bastos.ARC.Birch2

/-- The face on the octagon, with 8 kept as 8. -/
def face (r : ℕ) : ℕ := if r % 8 = 0 then 8 else r % 8

/-- The number of completed turns before the face. -/
def turns (r : ℕ) : ℕ := (r - face r) / 8

/-- (a) Existence: every positive r is 8 × turns + face, face from 1 to 8. -/
theorem octagon_helix (r : ℕ) (hr : 0 < r) :
    r = 8 * turns r + face r ∧ 1 ≤ face r ∧ face r ≤ 8 := by
  unfold turns face
  split_ifs with h <;> refine ⟨by omega, by omega, by omega⟩

/-- (a) Uniqueness: two writings with faces from 1 to 8 are the same writing. -/
theorem octagon_helix_unique (k f k' f' : ℕ) (hf : 1 ≤ f ∧ f ≤ 8) (hf' : 1 ≤ f' ∧ f' ≤ 8)
    (h : 8 * k + f = 8 * k' + f') : k = k' ∧ f = f' := by
  omega

/-- (b) The face f sits at 45 × f degrees; eight faces close the turn. -/
theorem face_angle : (∀ f, 1 ≤ f → f ≤ 8 → 45 * f ≤ 360) ∧ 8 * 45 = 360 ∧ 360 / 8 = 45 := by
  refine ⟨fun f _ h => by omega, by norm_num, by norm_num⟩

/-- (c) The two known records land on faces 4 and 5 after three turns. -/
theorem records_on_the_bottleneck :
    face 28 = 4 ∧ turns 28 = 3 ∧ face 29 = 5 ∧ turns 29 = 3 := by decide

open Complex in
/-- The rotation by 45° (π/4) is not the identity. -/
theorem eighth_turn_ne_one : exp (((Real.pi / 4 : ℝ) : ℂ) * I) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [exp_ofReal_mul_I_re, one_re, Real.cos_pi_div_four] at hre
  have h2 : Real.sqrt 2 = 2 := by linarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h2] at this; norm_num at this

open Complex in
/-- (d) A rotation by 45° about c fixes c and nothing else. -/
theorem rotation_single_centre (c z : ℂ) :
    c + exp (((Real.pi / 4 : ℝ) : ℂ) * I) * (z - c) = z ↔ z = c := by
  set ω := exp (((Real.pi / 4 : ℝ) : ℂ) * I)
  have hω : ω - 1 ≠ 0 := sub_ne_zero.mpr eighth_turn_ne_one
  constructor
  · intro h
    have : (ω - 1) * (z - c) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hω
    · exact sub_eq_zero.mp h1
  · rintro rfl; simp

end Bastos.ARC.Birch2

#print axioms Bastos.ARC.Birch2.octagon_helix
#print axioms Bastos.ARC.Birch2.octagon_helix_unique
#print axioms Bastos.ARC.Birch2.records_on_the_bottleneck
#print axioms Bastos.ARC.Birch2.rotation_single_centre
