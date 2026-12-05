/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 9 · The rank belongs to the circle, not to the curve

The author (5 December 2026): « It is attached to a circle shifted by the modulo. Nothing
attaches to a curve: the curve is the defect. »

A point that turns is a circle that does not close. The modulo closes it. The rank is the
number of circles that do not close and do not depend on one another. No curve is needed to
say it: only the law of addition (step 7).

(a) `turns_iff_never_closes`: a point turns when no number of steps brings it back.
(b) `modulo_closes_the_circle`: read in a finite group by a reading that keeps the law of
    addition, the same point closes after a whole number of steps, and that number divides the
    count of the group (step 7, `turn_divides_the_count`).
(c) `inverse_turns_with_the_point`: a point and its inverse have the same turn. They are one
    circle read in two directions.
(d) `independent_circles_turn`: r points that do not depend on one another are r circles that
    do not close.
Nothing is assumed beyond what each statement says.

What is not here: the law « one per turn » of step 8 for the product of the counts.
-/

namespace Bastos.ARC.Birch9

variable {A : Type*} [AddCommGroup A]

/-- A point turns: its circle does not close. -/
def Turns (P : A) : Prop := addOrderOf P = 0

/-- (a) A point turns when no number of steps brings it back. -/
theorem turns_iff_never_closes (P : A) : Turns P ↔ ∀ n : ℕ, 0 < n → n • P ≠ 0 :=
  addOrderOf_eq_zero_iff'

/-- (b) The modulo closes the circle, and the closed turn divides the count. -/
theorem modulo_closes_the_circle {G : Type*} [AddCommGroup G] [Finite G] (f : A →+ G) (P : A) :
    0 < addOrderOf (f P) ∧ addOrderOf (f P) ∣ Nat.card G :=
  ⟨(isOfFinAddOrder_of_finite (f P)).addOrderOf_pos, addOrderOf_dvd_natCard (f P)⟩

/-- (c) A point and its inverse have the same turn. -/
theorem inverse_turns_with_the_point (P : A) : addOrderOf (-P) = addOrderOf P :=
  addOrderOf_neg P

/-- (d) Independent points are circles that do not close. -/
theorem independent_circles_turn {r : ℕ} (v : Fin r → A) (hv : LinearIndependent ℤ v)
    (i : Fin r) : Turns (v i) := by
  rw [turns_iff_never_closes]
  intro n hn h
  have h0 : Finsupp.linearCombination ℤ v (Finsupp.single i (n : ℤ)) = 0 := by
    rw [Finsupp.linearCombination_single, natCast_zsmul, h]
  have h1 : Finsupp.single i (n : ℤ) = 0 := linearIndependent_iff.mp hv _ h0
  have h2 : (n : ℤ) = 0 := Finsupp.single_eq_zero.mp h1
  omega

end Bastos.ARC.Birch9
