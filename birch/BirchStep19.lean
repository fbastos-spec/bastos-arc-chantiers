/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).

Birch and Swinnerton-Dyer, step 19: the assembly. The curve is the gap.

The author (6 December 2026): « The elliptic curve is the gap of Yang-Mills, in Birch. »
The same form as Yang-Mills (step 28, `le_gap_n_a_jamais_existe`) and Riemann (step 33): every
field is a theorem already proved at its own step, without `sorry` and without any added axiom.

The name of the assembly is the author's thesis. What Lean certifies is each field, one by one,
and nothing more: no field states that the rank equals an order of vanishing, and no field
states the contrary. The fields are in three groups.

What exists, the closure kept: the two coordinates of a number, the empty centre, the spiral
that does not close, the count of the points that is never zero, the point that enters with its
inverse, and the rank as a number of circles that do not close.

The gestures of the reading: the closure moved out of the address and written 0, the centre
occupied, the label that comes back when the point does not, the closed point and the turning
point given one address, the zero put at the centre by the sign alone.

The pair: on the counts the two sides sum to twice the empty centre and one side gives the
other; in the writing y² + y of the curve, the mirror of the heights has no fixed address.

Dated correction, 6 December 2026 (after an outside reading). The field `on_their_own_curve` was
stated for any field F; over a field without end Lean gives the count 0, and everything divides
0: the statement said nothing there. It now asks for a finite count, and says that the count is
not 0. Two fields are added so that the curve of step 5 is in the assembly with its two points:
`closing_point_on_the_curve` and `turning_point_on_the_curve`; and two for steps 20 and 21.
-/
import Mathlib
import Adresse
import LeurModulo
import BirchStep1
import BirchStep3
import BirchStep5
import BirchStep7
import BirchStep7Curve
import BirchStep9
import BirchStep10
import BirchStep11
import BirchStep13
import BirchStep17
import BirchStep18
import BirchStep20
import BirchStep21

namespace Bastos.ARC.Birch19

open Bastos.ARC

/-- The curve is the gap: what exists, what the reading does, and the pair, field by field. -/
structure TheCurveIsTheGap : Prop where
  /-- Adresse: every number is 9 × turns + address, the address from 1 to 9, never 0. -/
  two_coordinates : ∀ n : ℕ, 0 < n →
    n = 9 * Adresse.tours n + Adresse.addr n ∧ 1 ≤ Adresse.addr n ∧ Adresse.addr n ≤ 9
  /-- Step 10: with the 9 kept, the mirror x ↦ 9 − x has no fixed number: the centre is empty. -/
  centre_empty : ∀ x : ℤ, 9 - x ≠ x
  /-- Step 13: the 1 of the next turn is never the 1 below: the spiral does not close. -/
  spiral_does_not_close : ∀ t : ℕ, 9 * (t + 1) + 1 ≠ 9 * t + 1
  /-- Step 3: under Hasse's bound, the count of the points is never zero. -/
  count_never_zero : ∀ p a : ℤ, 2 ≤ p → a ^ 2 ≤ 4 * p → 0 < p + 1 - a
  /-- Step 3: every finite product of the factors at the centre is strictly positive. -/
  no_finite_product_vanishes : ∀ (S : Finset ℤ) (a : ℤ → ℤ),
    (∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) → 0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p)
  /-- Step 7: the line of the inverse is the line of the point read backwards. -/
  point_with_its_inverse : ∀ (A : Type) [AddCommGroup A] (P : A) (n k : ℕ),
    k ≤ n → n • P = 0 → k • (-P) = (n - k) • P
  /-- Step 7, on Mathlib's own Weierstrass curve, when the count is finite (as over the field
      with p elements): the count is not 0, and the turn of a point divides it. -/
  on_their_own_curve : ∀ (F : Type) [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [Finite W.Point] (P : W.Point), 0 < Nat.card W.Point ∧ addOrderOf P ∣ Nat.card W.Point
  /-- Step 9: independent points are circles that do not close. -/
  rank_is_open_circles : ∀ (A : Type) [AddCommGroup A] (r : ℕ) (v : Fin r → A),
    LinearIndependent ℤ v → ∀ i : Fin r, Birch9.Turns (v i)
  /-- LeurModulo: at the closure, their reading writes 0 and counts one turn more. -/
  closure_moved : ∀ b n : ℕ, 0 < b → 0 < n → Adresse.address b n = b →
    n % b = 0 ∧ n / b = Adresse.turns b n + 1
  /-- Step 10: on their labels the mirror has exactly one fixed label, 0: the centre is occupied. -/
  centre_occupied : ∀ x : ZMod 9, -x = x ↔ x = 0
  /-- Step 10: same address, k − m turns apart: aligned is not closed. -/
  aligned_not_closed : ∀ k m : ℤ, k * (9 - m) - (9 - k) * m = 9 * (k - m)
  /-- Step 11: after n steps the label is back; the point is not. -/
  label_returns_point_does_not : ∀ (A G : Type) [AddCommGroup A] [AddCommGroup G] [Finite G]
    (f : A →+ G) (P : A), addOrderOf P = 0 →
    0 < addOrderOf (f P) ∧ f (addOrderOf (f P) • P) = 0 ∧ addOrderOf (f P) • P ≠ 0
  /-- Step 11: same label, t turns apart: the reading forgets the turns. -/
  reading_forgets_the_turns : ∀ (A G : Type) [AddCommGroup A] [AddCommGroup G] [Finite G]
    (f : A →+ G) (P : A), addOrderOf P = 0 → ∀ k t : ℕ, 0 < t →
    f ((k + addOrderOf (f P) * t) • P) = f (k • P) ∧ (k + addOrderOf (f P) * t) • P ≠ k • P
  /-- Step 5: read at 5, the closed point and the turning point have the same address. -/
  closed_and_turning_confused :
    ((294 : ZMod 5), (5040 : ZMod 5)) = ((-6 : ZMod 5), (0 : ZMod 5))
  /-- Step 5: (−6, 0) is a point of y² = x³ − 36x; its height is 0: it closes in two steps. -/
  closing_point_on_the_curve : (0 : ℤ) ^ 2 = (-6) ^ 3 - 36 * (-6)
  /-- Step 5: (294, 5040) is a point of the same curve, and it has a height. -/
  turning_point_on_the_curve : (5040 : ℤ) ^ 2 = 294 ^ 3 - 36 * 294 ∧ (5040 : ℤ) ≠ 0
  /-- Step 20: two steps from (294, 5040) reach a point of abscissa (1201/140)², on the curve. -/
  two_steps_on_the_curve : 1726556399 ^ 2 + 36 * 1201 ^ 2 * 140 ^ 4 = (1201 ^ 2) ^ 3
  /-- Step 21: the square of the height 5040 is larger than 4 × 36³ (criterion of Lutz and
      Nagell, cited): the point turns. -/
  height_criterion : 0 < 4 * 36 ^ 3 ∧ 4 * 36 ^ 3 < 5040 ^ 2
  /-- Step 1: with the sign −1, the centre is a zero by the sign alone. -/
  zero_by_the_sign : ∀ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = -Λ s) → Λ 1 = 0
  /-- Step 1: with the sign +1, nothing is forced at the centre. -/
  plus_forces_nothing : ∃ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = Λ s) ∧ Λ 1 ≠ 0
  /-- Step 5: scaled by 9/2, their mirror is x ↦ 9 − x and their centre is 4.5. -/
  their_mirror_is_nine_minus : ∀ s : ℝ,
    (9 / 2) * (2 - s) = 9 - (9 / 2) * s ∧ (9 / 2 : ℝ) * 1 = 9 / 2
  /-- Step 17: the pair of counts sums to twice the empty centre. -/
  pair_sums_to_centre : ∀ p a : ℤ, (p + 1 - a) + (p + 1 + a) = 2 * (p + 1)
  /-- Step 18: on the counts, one side gives the other. -/
  one_side_gives_the_other : ∀ p a N N' : ℤ, N = p + 1 - a → N' = p + 1 + a →
    N' = 2 * (p + 1) - N
  /-- Step 7, on the curve, in the writing y² + y = x³ + …: the mirror of the heights,
      y ↦ −1 − y, has no fixed address. The same formula as the link mirror of Yang-Mills
      (steps 26 and 30). In the writing y² = x³ + …, the mirror is y ↦ −y and fixes the height 0. -/
  link_mirror_no_fixed_address : ∀ y : ℤ, -1 - y ≠ y

/-- The assembly: every field is a theorem already proved. -/
theorem the_curve_is_the_gap : TheCurveIsTheGap where
  two_coordinates := Adresse.nine
  centre_empty := Birch10.centre_empty_nine_kept
  spiral_does_not_close := Birch13.never_the_one_below
  count_never_zero := Birch3.hasse_gives_points
  no_finite_product_vanishes := Birch3.every_finite_product_positive
  point_with_its_inverse := by
    intro A _ P n k hk hn
    exact Birch7.inverse_reads_backwards P n k hk hn
  on_their_own_curve := by
    intro F _ _ W _ P
    haveI : Nonempty W.Point := ⟨0⟩
    exact ⟨Nat.card_pos, Birch7Curve.turn_divides_the_count_on_the_curve P⟩
  rank_is_open_circles := by
    intro A _ r v hv i
    exact Birch9.independent_circles_turn v hv i
  closure_moved := LeurModulo.the_closure_is_moved
  centre_occupied := Birch10.centre_occupied_under_modulo
  aligned_not_closed := Birch10.aligned_not_closed
  label_returns_point_does_not := by
    intro A G _ _ _ f P hP
    exact Birch11.label_returns_point_does_not f P hP
  reading_forgets_the_turns := by
    intro A G _ _ _ f P hP k t ht
    exact Birch11.same_label_turns_apart f P hP k t ht
  closed_and_turning_confused := Birch5.modulo_five_confuses
  closing_point_on_the_curve := Birch5.closed_point
  turning_point_on_the_curve := Birch5.turning_point
  two_steps_on_the_curve := Birch20.double_is_on_the_curve
  height_criterion := Birch21.criterion_of_the_height
  zero_by_the_sign := Birch1.forced_centre_zero
  plus_forces_nothing := Birch1.no_forced_zero_plus
  their_mirror_is_nine_minus := Birch5.mirror_is_nine_minus
  pair_sums_to_centre := Birch17.chiral_pair_sums_to_centre
  one_side_gives_the_other := Birch18.one_side_gives_the_other
  link_mirror_no_fixed_address := Birch7Curve.centre_between_addresses

alias la_courbe_est_le_gap := the_curve_is_the_gap

end Bastos.ARC.Birch19

#print axioms Bastos.ARC.Birch19.the_curve_is_the_gap
