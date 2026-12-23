/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
Hodge, étape 3 (20 décembre 2026) : le raccord entre le losange et la torsion.
Le losange de dimension n est un carré de positions (p, q), p et q de 0 à n.
Leurs deux miroirs : la conjugaison (p, q) -> (q, p) et Serre (p, q) -> (n - p, n - q).
Le geste qu'ils n'écrivent pas : le quart de tour (p, q) -> (q, n - p).
Lean seul, sans Mathlib. Les nombres de Hodge d'une courbe (1, g, g, 1) sont cités, pas prouvés ici.
-/
namespace Bastos.ARC.Hodge3

def conj (x : Nat × Nat) : Nat × Nat := (x.2, x.1)
def serre (n : Nat) (x : Nat × Nat) : Nat × Nat := (n - x.1, n - x.2)
def quarter (n : Nat) (x : Nat × Nat) : Nat × Nat := (x.2, n - x.1)
def quarterBack (n : Nat) (x : Nat × Nat) : Nat × Nat := (n - x.2, x.1)

/-- (a) Serre est le carré du quart de tour, dans un sens comme dans l'autre :
    un seul carré, deux racines. -/
theorem serre_is_the_square_of_the_quarter_turn (n : Nat) (x : Nat × Nat) :
    quarter n (quarter n x) = serre n x ∧ quarterBack n (quarterBack n x) = serre n x := by
  constructor <;> rfl

/-- (b) Serre revient en deux gestes, le quart de tour en quatre. -/
theorem two_against_four (n p q : Nat) (hp : p ≤ n) (hq : q ≤ n) :
    serre n (serre n (p, q)) = (p, q) ∧
    quarter n (quarter n (quarter n (quarter n (p, q)))) = (p, q) := by
  simp only [serre, quarter]
  constructor <;> (apply Prod.ext <;> simp <;> omega)

/-- (c) Le quart de tour ne revient en deux gestes qu'au centre ;
    en dimension impaire le centre est vide, il ne revient donc nulle part. -/
theorem the_quarter_turn_returns_in_two_only_at_the_centre (n p q : Nat) (hp : p ≤ n) (hq : q ≤ n) :
    quarter n (quarter n (p, q)) = (p, q) ↔ (2 * p = n ∧ 2 * q = n) := by
  simp only [quarter, Prod.mk.injEq]
  omega

/-- (d) Leurs deux miroirs commutent, et leur composé est l'autre diagonale :
    à eux deux ils ne font que quatre gestes. -/
theorem the_two_mirrors_commute (n : Nat) (x : Nat × Nat) :
    conj (serre n x) = serre n (conj x) ∧ conj (serre n x) = (n - x.2, n - x.1) := by
  constructor <;> rfl

/-- Losange d'une courbe de genre g (cité) : 1 en (0,0) et (1,1), g en (1,0) et (0,1). -/
def curveDiamond (g : Nat) (x : Nat × Nat) : Nat := if x.1 = x.2 then 1 else g

/-- (e) Le losange d'une courbe garde le quart de tour si et seulement si g = 1 : le beigne. -/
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
