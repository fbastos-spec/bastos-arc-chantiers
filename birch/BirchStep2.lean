/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 2 · The spiral of the octagon and its single centre

The author (4 December 2026): « It is the eight faces of the octagon, the eight 45 degrees; there
is no other centre that can produce them, logic by the inverse. » And: « the form is also a
spiral that winds. » The octagon does not close the count at 8: at every turn its eight faces
come back, one every 45°, one level higher.

Read under the axioms of the corpus: stripped of the tool (the modulo), Birch keeps only the octagon
at its centre, and the centre is the octet (Volume 2, chapter 10, octet theorem, `Octet.lean`;
chemistry: Abegg 1904, Lewis 1916). Read under the axioms of Lean: the statements below.

(a) `octagon_helix`: every positive integer r is written uniquely r = 8 × turns + face, with the
    face from 1 to 8 (the 8 kept as 8, never 0).
(b) `face_angle`: the face f sits at 45 × f degrees; eight faces close the turn, 8 × 45 = 360.
(c) `records_on_the_bottleneck`: 28 = 3 × 8 + 4 and 29 = 3 × 8 + 5: three turns, faces 4 and 5,
    the pair of the bottleneck (arithmetic only).
(d) `rotation_single_centre`: a rotation by 45° about a point c fixes c and nothing else: no other
    centre produces the eight faces.
(e) `only_octagon_at_45`: only the octagon has its central angle at 45°.
(f) `sixteen_three_ways`, `two_times_eight_card`: eight faces and eight angles make 16
    = 2 × 8 = 8 × 8 / 4 = 4²; the group ℤ/2 × ℤ/8 has 16 elements (Mazur 1977: the largest
    torsion over ℚ, cited, not proved here). Read under the axioms of the corpus: Birch is the octagon.
(g) `first_triangle`, `first_triangle_measures`: in 1 to 9, 3-4-5 is the only trio of neighbours
    that closes a right angle; its perimeter 12 has root 3 (the author: « 3 is the root, the code;
    12 is the first triangle »), its area is 6.
(h) `six_on_its_curve`: the triangle 3-4-5, of area 6 (the first with consecutive integer sides; 5 is already congruent), is the point (12, 36) of y² = x³ − 36x.
-/

namespace Bastos.ARC.Birch2

/-- The face on the octagon, with 8 kept as 8: the address on the circle of 8, found by
    subtraction alone (`Adresse.lean`; no modulo since 6 December 2026). -/
def face (r : ℕ) : ℕ := Bastos.ARC.Adresse.address 8 r

/-- The number of completed turns before the face. -/
def turns (r : ℕ) : ℕ := Bastos.ARC.Adresse.turns 8 r

/-- (a) Existence: every positive r is 8 × turns + face, face from 1 to 8. -/
theorem octagon_helix (r : ℕ) (hr : 0 < r) :
    r = 8 * turns r + face r ∧ 1 ≤ face r ∧ face r ≤ 8 :=
  ⟨Bastos.ARC.Adresse.helix 8 r, Bastos.ARC.Adresse.address_bounds 8 r (by omega) hr⟩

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

/-! ## The octagon alone, its sixteen, and the first triangle -/

/-- (e) Only the octagon has its central angle at 45°: 360 = 45 × n exactly when n = 8. -/
theorem only_octagon_at_45 (n : ℕ) : 360 = 45 * n ↔ n = 8 := by omega

/-- (f) Eight faces and eight angles: 8 + 8 = 16, written three ways: 2 × 8, 8 × 8 / 4, 4². -/
theorem sixteen_three_ways : 8 + 8 = 16 ∧ 2 * 8 = 16 ∧ 8 * 8 / 4 = 16 ∧ 4 ^ 2 = 16 := by norm_num

/-- (f) The group ℤ/2 × ℤ/8 has exactly 16 elements. By Mazur's theorem (1977, cited as a fact,
    not proved here), it is the largest torsion of an elliptic curve over ℚ. -/
theorem two_times_eight_card : Fintype.card (ZMod 2 × ZMod 8) = 16 := by
  simp [Fintype.card_prod, ZMod.card]

/-- (g) In 1 2 3 4 5 6 7 8 9, among the seven trios of neighbours, only 3-4-5 closes a right angle. -/
theorem first_triangle (a : ℕ) (h1 : 1 ≤ a) (h7 : a ≤ 7) :
    a ^ 2 + (a + 1) ^ 2 = (a + 2) ^ 2 ↔ a = 3 := by
  interval_cases a <;> decide

/-- The digital root, with 9 kept as 9: the address on the circle of 9 (`Adresse.lean`). -/
def droot (n : ℕ) : ℕ := Bastos.ARC.Adresse.address 9 n

/-- (g) The first triangle: its perimeter is 12, of root 3; its area is 6; the perimeter is
    twice the area. -/
theorem first_triangle_measures :
    3 + 4 + 5 = 12 ∧ droot 12 = 3 ∧ 3 * 4 / 2 = 6 ∧ 12 = 2 * 6 := by decide

/-- (h) The first triangle with consecutive integer sides, 3-4-5, of area 6, is the point (12, 36) of the curve
    y² = x³ − 36 x (the curve of n = 6). -/
theorem six_on_its_curve : (36 : ℤ) ^ 2 = 12 ^ 3 - 36 * 12 := by norm_num

end Bastos.ARC.Birch2

#print axioms Bastos.ARC.Birch2.octagon_helix
#print axioms Bastos.ARC.Birch2.octagon_helix_unique
#print axioms Bastos.ARC.Birch2.records_on_the_bottleneck
#print axioms Bastos.ARC.Birch2.rotation_single_centre
#print axioms Bastos.ARC.Birch2.only_octagon_at_45
#print axioms Bastos.ARC.Birch2.two_times_eight_card
#print axioms Bastos.ARC.Birch2.first_triangle
#print axioms Bastos.ARC.Birch2.first_triangle_measures
#print axioms Bastos.ARC.Birch2.six_on_its_curve
