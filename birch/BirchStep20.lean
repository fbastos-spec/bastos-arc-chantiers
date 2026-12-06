/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 20 · Two steps on the curve of the triangle 3-4-5

Step 11 gives the mechanism: after n steps the label is back, the point is not. Here it is seen
on one number, coordinates in hand, on the curve y² = x³ − 36x of step 5.

The point P = (294, 5040) turns. Read at 5 it receives the label of the point that closes in two
steps (step 5). Take those two steps on the curve itself, over the rationals. The tangent at P
has slope 3601/140, and the double of P is the point

    2P = ( 1201² / 140² , 1726556399 / 140³ ).

Everything is written with whole numbers, the denominators cleared, and without the modulo.

(a) `tangent`: the slope at P is 3601/140.
(b) `abscissa_of_the_double`: the abscissa of 2P is (1201/140)².
(c) `height_of_the_double`: the height of 2P is 1726556399/140³.
(d) `double_is_on_the_curve`: 2P is a point of y² = x³ − 36x.
(e) `five_measures_the_denominator`: 5 measures 140 (its address on the circle of 5 is the
    closure, 5) and does not measure 1201 (its address is 1). Read at 5, the point 2P has no
    finite label: it is sent to the point that closes the curve.
(f) `the_point_is_still_there`: 2P is not that closing point: its denominator 140 is a number,
    and its abscissa is not the abscissa of P.
Nothing is assumed beyond what each statement says. The group law of the curve (that this point
is P + P) is the classical tangent construction, cited, not rebuilt here.
-/

namespace Bastos.ARC.Birch20

open Bastos.ARC.Adresse

/-- (a) The slope of the tangent at P = (294, 5040): 3601/140. -/
theorem tangent : 3601 * (2 * 5040) = 140 * (3 * 294 ^ 2 - 36) := by decide

/-- (b) The abscissa of 2P: slope² − 2 × 294 = (1201/140)². -/
theorem abscissa_of_the_double : 1201 ^ 2 + 2 * 294 * 140 ^ 2 = 3601 ^ 2 := by decide

/-- (c) The height of 2P: slope × (294 − abscissa) − 5040 = 1726556399/140³. -/
theorem height_of_the_double :
    1726556399 + 5040 * 140 ^ 3 + 3601 * 1201 ^ 2 = 3601 * 294 * 140 ^ 2 := by decide

/-- (d) 2P is on the curve y² = x³ − 36x (denominators cleared by 140⁶). -/
theorem double_is_on_the_curve :
    1726556399 ^ 2 + 36 * 1201 ^ 2 * 140 ^ 4 = (1201 ^ 2) ^ 3 := by decide

/-- (e) 5 measures the denominator and not the numerator. -/
theorem five_measures_the_denominator : address 5 140 = 5 ∧ address 5 1201 = 1 :=
  ⟨address_of 5 27 5 (by omega), address_of 5 240 1 (by omega)⟩

/-- (f) The point is still there: a true denominator, and an abscissa that is not that of P. -/
theorem the_point_is_still_there : 0 < 140 ∧ 1201 ^ 2 ≠ 294 * 140 ^ 2 := by decide

end Bastos.ARC.Birch20

#print axioms Bastos.ARC.Birch20.tangent
#print axioms Bastos.ARC.Birch20.abscissa_of_the_double
#print axioms Bastos.ARC.Birch20.height_of_the_double
#print axioms Bastos.ARC.Birch20.double_is_on_the_curve
#print axioms Bastos.ARC.Birch20.five_measures_the_denominator
#print axioms Bastos.ARC.Birch20.the_point_is_still_there
