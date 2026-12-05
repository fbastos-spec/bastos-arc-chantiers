/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep8
import BirchStep14

/-!
# Birch and Swinnerton-Dyer, step 15 · The link: the square between the circles

The author (5 December 2026): « They cannot be linked: they are one single form. » « It is the
square between the circles, the four pairs of inversions and 360 √2 that make the link. »

One form, read twice. The small circle (radius r) is inside the square; the large circle
(radius R) is around it. The square is between the two.

(a) `square_between_the_circles`: R = √2 × r gives R² = 2 r². The square of the large circle is
    the double of the square of the small one.
(b) `turn_of_the_large_circle`: one turn of the large circle is √2 turns of the small one; in
    degrees of the small circle, 360 √2; and its square is the double: (360 √2)² = 2 × 360².
(c) `four_pairs_of_inversions`: the pairs 1-8, 2-7, 3-6, 4-5 each sum to 9, and their gaps
    7, 5, 3, 1 sum to 16 = 4²: the square.
(d) `one_form_read_twice`: let H be the reading on the curve (the small circle) and B the
    reading by the product (the square of it: B = H²). If H takes √2 per circle from the scale
    X to the scale X², then B takes 2 per circle. The same form, read by the double and by the
    square.
(e) `one_form_on_the_curve`: the same, with the product and the turning points of step 14, on
    the curve itself.
Nothing is assumed beyond what each statement says.

What is not here: that the product of a curve is the square of its reading on the curve
(B = H²), and that this reading takes √2 per circle. (e) takes both as given.
-/

namespace Bastos.ARC.Birch15

open Filter Topology

/-- (a) The square between the circles: R = √2 r, R² = 2 r². -/
theorem square_between_the_circles (r : ℝ) : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- (b) One turn of the large circle is √2 turns of the small one: 360 √2, whose square
    is the double. -/
theorem turn_of_the_large_circle (r : ℝ) :
    2 * Real.pi * (Real.sqrt 2 * r) = Real.sqrt 2 * (2 * Real.pi * r) ∧
      (360 * Real.sqrt 2) ^ 2 = 2 * 360 ^ 2 := by
  constructor
  · ring
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring

/-- (c) The four pairs of inversions: each sums to 9; the gaps 7, 5, 3, 1 sum to 4². -/
theorem four_pairs_of_inversions :
    (1 + 8 = 9 ∧ 2 + 7 = 9 ∧ 3 + 6 = 9 ∧ 4 + 5 = 9) ∧
      (8 - 1) + (7 - 2) + (6 - 3) + (5 - 4) = 4 ^ 2 := by decide

/-- (d) One form read twice: √2 per circle on the curve is 2 per circle on its square. -/
theorem one_form_read_twice (H B : ℝ → ℝ) (r : ℕ) (hsq : ∀ X : ℝ, B X = H X ^ 2)
    (hH : Tendsto (fun X : ℝ => H (X ^ 2) / H X) atTop (𝓝 (Real.sqrt 2 ^ r))) :
    Tendsto (fun X : ℝ => B (X ^ 2) / B X) atTop (𝓝 (2 ^ r)) := by
  have h2 := hH.pow 2
  rw [Bastos.ARC.Birch8.product_gain_is_square_of_curve_gain r] at h2
  refine h2.congr (fun X => ?_)
  simp only [hsq, div_pow]

/-- (e) The same on the curve: product and turning points of step 14. -/
theorem one_form_on_the_curve (W : WeierstrassCurve ℤ) (H : ℝ → ℝ)
    (hsq : ∀ X : ℝ, Bastos.ARC.Birch14.product W X = H X ^ 2)
    (hH : Tendsto (fun X : ℝ => H (X ^ 2) / H X) atTop
      (𝓝 (Real.sqrt 2 ^ Bastos.ARC.Birch14.turningPoints W))) :
    Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W (X ^ 2) / Bastos.ARC.Birch14.product W X)
      atTop (𝓝 (2 ^ Bastos.ARC.Birch14.turningPoints W)) :=
  one_form_read_twice H (Bastos.ARC.Birch14.product W) (Bastos.ARC.Birch14.turningPoints W) hsq hH

end Bastos.ARC.Birch15

#print axioms Bastos.ARC.Birch15.one_form_read_twice
#print axioms Bastos.ARC.Birch15.one_form_on_the_curve
