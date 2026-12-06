/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 21 · Where the turning point comes from, and where it is confused

On the curve y² = x³ − 36x of the triangle 3-4-5 (steps 5 and 20). The triangle itself is the
point G = (12, 36). The point P = (294, 5040) of step 5 is twice G, plus the closing point (6, 0).
Everything is written with whole numbers, the denominators cleared, and without the modulo.

(a) `triangle_on_the_curve`: G = (12, 36) is a point of the curve.
(b) `double_of_the_triangle`: the tangent at G has slope 11/2, and 2G = (25/4, 35/8 below the
    axis); 2G is on the curve.
(c) `not_a_whole_point`: 4 does not measure 25: the abscissa of 2G is not a whole number.
    By the theorem of Lutz and Nagell (1935, 1937; cited, not proved here) a point that closes
    has whole coordinates, and so has each of its multiples: G turns.
(d) `the_turning_point_is_two_triangles_and_a_closing_point`: the chord from 2G to (6, 0) has
    slope 35/2 downwards and meets the curve again at the mirror of (294, 5040):
    P = 2G + (6, 0).
(e) `criterion_of_the_height`: the square of the height 5040 is larger than 4 × 36³, so it does
    not measure it. By the same theorem, a point that closes and has a height has the square of
    its height measuring 4 × 36³: P turns.
(f) `confused_at_five_and_at_seven`: read at 5, the height of P has the address of the closure
    (5 measures 5040): P receives the label of a point with no height, a closing point. Read at
    7, the same: 7 measures 294 and 5040, and P receives the label of the closing point (0, 0).
(g) `distinguished_at_eleven`: read at 11, the height of P has the address 2: its label is not
    the label of a closing point.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch21

open Bastos.ARC.Adresse

/-- (a) The triangle 3-4-5 is the point G = (12, 36) of y² = x³ − 36x. -/
theorem triangle_on_the_curve : 36 ^ 2 + 36 * 12 = 12 ^ 3 := by decide

/-- (b) The tangent at G has slope 11/2; 2G = (25/4, −35/8); and 2G is on the curve
    (denominators cleared by 2, by 4 and by 64). -/
theorem double_of_the_triangle :
    11 * (2 * 36) = 2 * (3 * 12 ^ 2 - 36) ∧ 25 + 2 * 12 * 2 ^ 2 = 11 ^ 2 ∧
    11 * (12 * 4 - 25) + 35 = 36 * 8 ∧ 35 ^ 2 + 36 * 25 * 16 = 25 ^ 3 := by decide

/-- (c) The abscissa 25/4 of 2G is not a whole number: 25 is six turns of 4 and the address 1. -/
theorem not_a_whole_point : address 4 25 = 1 ∧ turns 4 25 = 6 :=
  ⟨address_of 4 6 1 (by omega), turns_of 4 6 1 (by omega)⟩

/-- (d) P = 2G + (6, 0): the two abscissas are 1/4 apart, so the chord has slope 35/2
    (downwards); its square gives the abscissa 294, and the height is 5040. -/
theorem the_turning_point_is_two_triangles_and_a_closing_point :
    25 = 6 * 4 + 1 ∧ 35 ^ 2 = 25 + 6 * 4 + 294 * 4 ∧
    35 * (294 * 4 - 25) + 35 = 5040 * 8 := by decide

/-- (e) The square of the height of P is larger than 4 × 36³: it does not measure it. -/
theorem criterion_of_the_height : 0 < 4 * 36 ^ 3 ∧ 4 * 36 ^ 3 < 5040 ^ 2 := by decide

/-- (f) Read at 5 and at 7, P receives the label of a closing point. -/
theorem confused_at_five_and_at_seven :
    address 5 5040 = 5 ∧ address 7 294 = 7 ∧ address 7 5040 = 7 :=
  ⟨address_of 5 1007 5 (by omega), address_of 7 41 7 (by omega), address_of 7 719 7 (by omega)⟩

/-- (g) Read at 11, the height of P has the address 2: not the label of a closing point. -/
theorem distinguished_at_eleven : address 11 294 = 8 ∧ address 11 5040 = 2 :=
  ⟨address_of 11 26 8 (by omega), address_of 11 458 2 (by omega)⟩

end Bastos.ARC.Birch21

#print axioms Bastos.ARC.Birch21.triangle_on_the_curve
#print axioms Bastos.ARC.Birch21.double_of_the_triangle
#print axioms Bastos.ARC.Birch21.not_a_whole_point
#print axioms Bastos.ARC.Birch21.the_turning_point_is_two_triangles_and_a_closing_point
#print axioms Bastos.ARC.Birch21.criterion_of_the_height
#print axioms Bastos.ARC.Birch21.confused_at_five_and_at_seven
#print axioms Bastos.ARC.Birch21.distinguished_at_eleven
