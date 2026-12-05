/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep7

/-!
# Birch and Swinnerton-Dyer, step 7 (on the curve) · The law of the circle on their own object

The author (5 December 2026): « The curve does not stop at the crest nor at the false base. It goes
down below their 0, by its inverses; otherwise it could not stand. » « The empty centre decides
how far their compensation goes down. »

The statements of step 7 are read here on Mathlib's own Weierstrass curve and its group of points.

(a) `descent_by_inverses`: on a curve y² + y = x³ + …, the inverse of the height y is −1 − y.
(b) `centre_between_addresses`: no whole height is its own inverse under y ↦ −1 − y: the centre of
    every pair is −1/2, between two addresses, on none. It is the link mirror of Yang-Mills
    (steps 26 and 30).
(c) `inverse_reads_backwards_on_the_curve`: for a point of the curve whose turn closes after n
    steps, the k-th step of its inverse is its own (n − k)-th step.
(d) `turn_divides_the_count_on_the_curve`: the length of the turn of a point divides the count of
    the points of the curve. Over the field with p elements this is n_p ∣ N_p.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch7Curve

/-- (a) On a curve y² + y = x³ + …, the curve goes down by its inverses: y ↦ −1 − y. -/
theorem descent_by_inverses {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 1) (x y : R) : W.negY x y = -1 - y := by
  first
    | (rw [WeierstrassCurve.Affine.negY, h1, h3]; ring)
    | (simp only [WeierstrassCurve.Affine.negY, h1, h3]; ring)
    | (unfold WeierstrassCurve.Affine.negY; rw [h1, h3]; ring)

/-- (b) The centre of the descent is between two addresses: no whole height is its own inverse. -/
theorem centre_between_addresses (y : ℤ) : -1 - y ≠ y := by omega

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}

/-- (c) On the curve: the line of the inverse is the line of the point read backwards. -/
theorem inverse_reads_backwards_on_the_curve (P : W.Point) (n k : ℕ) (hk : k ≤ n)
    (hn : n • P = 0) : k • (-P) = (n - k) • P :=
  Bastos.ARC.Birch7.inverse_reads_backwards P n k hk hn

/-- (d) On the curve: the length of the turn of a point divides the count of the points. -/
theorem turn_divides_the_count_on_the_curve (P : W.Point) :
    addOrderOf P ∣ Nat.card W.Point :=
  addOrderOf_dvd_natCard P

end Bastos.ARC.Birch7Curve

#print axioms Bastos.ARC.Birch7Curve.descent_by_inverses
#print axioms Bastos.ARC.Birch7Curve.centre_between_addresses
#print axioms Bastos.ARC.Birch7Curve.inverse_reads_backwards_on_the_curve
#print axioms Bastos.ARC.Birch7Curve.turn_divides_the_count_on_the_curve
