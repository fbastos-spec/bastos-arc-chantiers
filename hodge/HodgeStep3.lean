/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
Hodge, step 3 (20 December 2026): the link between the diamond and the torsion.
The diamond of dimension n is a square of positions (p, q), p and q from 0 to n.
Their two mirrors: conjugation (p, q) -> (q, p) and Serre (p, q) -> (n - p, n - q).
The gesture they do not write: the quarter turn (p, q) -> (q, n - p).
Lean alone, no Mathlib. The Hodge numbers of a curve (1, g, g, 1) are cited, not proved here.
-/
namespace Bastos.ARC.Hodge3

def conj (x : Nat × Nat) : Nat × Nat := (x.2, x.1)
def serre (n : Nat) (x : Nat × Nat) : Nat × Nat := (n - x.1, n - x.2)
def quarter (n : Nat) (x : Nat × Nat) : Nat × Nat := (x.2, n - x.1)
def quarterBack (n : Nat) (x : Nat × Nat) : Nat × Nat := (n - x.2, x.1)

/-- (a) Serre is the square of the quarter turn, in one direction as in the other:
    one square, two roots. -/
theorem serre_is_the_square_of_the_quarter_turn (n : Nat) (x : Nat × Nat) :
    quarter n (quarter n x) = serre n x ∧ quarterBack n (quarterBack n x) = serre n x := by
  constructor <;> rfl

/-- (b) Serre comes back in two gestures, the quarter turn in four. -/
theorem two_against_four (n p q : Nat) (hp : p ≤ n) (hq : q ≤ n) :
    serre n (serre n (p, q)) = (p, q) ∧
    quarter n (quarter n (quarter n (quarter n (p, q)))) = (p, q) := by
  simp only [serre, quarter]
  constructor <;> (apply Prod.ext <;> simp <;> omega)

/-- (c) The quarter turn comes back in two gestures only at the centre;
    in odd dimension the centre is empty, so it comes back nowhere. -/
theorem the_quarter_turn_returns_in_two_only_at_the_centre (n p q : Nat) (hp : p ≤ n) (hq : q ≤ n) :
    quarter n (quarter n (p, q)) = (p, q) ↔ (2 * p = n ∧ 2 * q = n) := by
  simp only [quarter, Prod.mk.injEq]
  omega

/-- (d) Their two mirrors commute, and their composite is the other diagonal:
    between them they make only four gestures. -/
theorem the_two_mirrors_commute (n : Nat) (x : Nat × Nat) :
    conj (serre n x) = serre n (conj x) ∧ conj (serre n x) = (n - x.2, n - x.1) := by
  constructor <;> rfl

/-- Diamond of a curve of genus g (cited): 1 at (0,0) and (1,1), g at (1,0) and (0,1). -/
def curveDiamond (g : Nat) (x : Nat × Nat) : Nat := if x.1 = x.2 then 1 else g

/-- (e) The diamond of a curve keeps the quarter turn if and only if g = 1: the doughnut. -/
theorem only_the_torus_keeps_the_quarter_turn (g : Nat) :
    (curveDiamond g (quarter 1 (0, 0)) = curveDiamond g (0, 0) ∧
     curveDiamond g (quarter 1 (0, 1)) = curveDiamond g (0, 1) ∧
     curveDiamond g (quarter 1 (1, 1)) = curveDiamond g (1, 1) ∧
     curveDiamond g (quarter 1 (1, 0)) = curveDiamond g (1, 0)) ↔ g = 1 := by
  simp [curveDiamond, quarter]
  omega

end Bastos.ARC.Hodge3

#print axioms Bastos.ARC.Hodge3.serre_is_the_square_of_the_quarter_turn
#print axioms Bastos.ARC.Hodge3.two_against_four
#print axioms Bastos.ARC.Hodge3.the_quarter_turn_returns_in_two_only_at_the_centre
#print axioms Bastos.ARC.Hodge3.the_two_mirrors_commute
#print axioms Bastos.ARC.Hodge3.only_the_torus_keeps_the_quarter_turn
