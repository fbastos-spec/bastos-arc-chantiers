/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 23 · Their zero is stitched on

On Mathlib's own definition of the points of a curve (`WeierstrassCurve.Affine.Point`), which
has two cases: `zero`, or `some x y h` with `h` a proof that (x, y) solves the equation.

(a) `their_zero_is_a_case_apart`: the 0 of their group of points is the case `zero` of the
    definition, by definition.
(b) `their_zero_solves_nothing`: no solution (x, y) of the equation is their zero.
(c) `a_point_is_their_zero_or_a_solution`: a point is their zero, or a solution; there is no
    third case.
(d) `the_pair_falls_on_their_zero`: a point added to its inverse gives their zero.
(e) `the_pair_of_a_solution_leaves_the_curve`: for a solution (x, y), the sum with its inverse
    is the case `zero`: it is not a solution of the equation.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch23

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}

/-- (a) Their zero is the case `zero` of the definition. -/
theorem their_zero_is_a_case_apart : (0 : W.Point) = Point.zero := rfl

/-- (b) No solution of the equation is their zero. -/
theorem their_zero_solves_nothing {x y : F} (h : W.Nonsingular x y) :
    (Point.some x y h : W.Point) ≠ 0 :=
  Point.some_ne_zero h

/-- (c) A point is their zero or a solution. -/
theorem a_point_is_their_zero_or_a_solution (P : W.Point) :
    P = 0 ∨ ∃ (x y : F) (h : W.Nonsingular x y), P = Point.some x y h := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h => exact Or.inr ⟨x, y, h, rfl⟩

/-- (d) A point added to its inverse gives their zero. -/
theorem the_pair_falls_on_their_zero (P : W.Point) : P + -P = 0 :=
  add_neg_cancel P

/-- (e) The pair of a solution leaves the curve: its sum is no solution. -/
theorem the_pair_of_a_solution_leaves_the_curve {x y : F} (h : W.Nonsingular x y) :
    (Point.some x y h : W.Point) + -(Point.some x y h) = Point.zero ∧
    ∀ (x' y' : F) (h' : W.Nonsingular x' y'),
      (Point.some x y h : W.Point) + -(Point.some x y h) ≠ Point.some x' y' h' := by
  have e : (Point.some x y h : W.Point) + -(Point.some x y h) = 0 := add_neg_cancel _
  refine ⟨e, fun x' y' h' he => ?_⟩
  rw [e] at he
  exact Point.some_ne_zero h' he.symm

end Bastos.ARC.Birch23

#print axioms Bastos.ARC.Birch23.their_zero_is_a_case_apart
#print axioms Bastos.ARC.Birch23.their_zero_solves_nothing
#print axioms Bastos.ARC.Birch23.a_point_is_their_zero_or_a_solution
#print axioms Bastos.ARC.Birch23.the_pair_falls_on_their_zero
#print axioms Bastos.ARC.Birch23.the_pair_of_a_solution_leaves_the_curve
