/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 6 · The count of the relations gives the address back

The instance of step 3: four players w x y z, three constraints "exactly one in three"
on (w,x,y), (x,y,z), (w,y,z). Presences: w 2, x 2, y 3, z 2.
(a) Adding the three constraints gives 2(w+x+z) + 3y = 3, and that single count
    has one solution: y alone. No walk of the sixteen places is needed.
(b) The complete system (four lines, each one leaving one player out) has no solution.
    Take any line away: one solution is left, and it is the player that line left out.
Read from an outside reader's note of 20 December 2026, recounted and recompiled here.
No `sorry`, no Mathlib, no axiom.
-/
namespace Bastos.ARC.Pnp6

def n (b : Bool) : Nat := if b then 1 else 0
def one3 (a b c : Bool) : Bool := n a + n b + n c == 1

/-- (a) The three constraints, added, are one count: 2(w+x+z) + 3y = 3. -/
theorem the_three_constraints_add_to_one_count : ∀ w x y z : Bool,
    (one3 w x y && one3 x y z && one3 w y z) = true →
    2 * (n w + n x + n z) + 3 * n y = 3 := by decide

/-- (a) That count alone names the address: y, and nobody else. -/
theorem the_count_of_the_relations_gives_the_address : ∀ w x y z : Bool,
    2 * (n w + n x + n z) + 3 * n y = 3 →
    (w, x, y, z) = (false, false, true, false) := by decide

/-- (b) The complete system, four lines, has no solution. -/
theorem the_complete_system_has_no_solution : ∀ w x y z : Bool,
    (one3 w x y && one3 x y z && one3 w y z && one3 w x z) = false := by decide

/-- (b) Take the line without z away: the only solution is z. Same for each player. -/
theorem taking_a_line_away_gives_its_absent_player : ∀ w x y z : Bool,
    ((one3 x y z && one3 w y z && one3 w x z) = true → (w, x, y, z) = (false, false, false, true)) ∧
    ((one3 w x y && one3 w y z && one3 w x z) = true → (w, x, y, z) = (true, false, false, false)) ∧
    ((one3 w x y && one3 x y z && one3 w x z) = true → (w, x, y, z) = (false, true, false, false)) ∧
    ((one3 w x y && one3 x y z && one3 w y z) = true → (w, x, y, z) = (false, false, true, false)) := by
  decide

end Bastos.ARC.Pnp6

#print axioms Bastos.ARC.Pnp6.the_three_constraints_add_to_one_count
#print axioms Bastos.ARC.Pnp6.the_count_of_the_relations_gives_the_address
#print axioms Bastos.ARC.Pnp6.the_complete_system_has_no_solution
#print axioms Bastos.ARC.Pnp6.taking_a_line_away_gives_its_absent_player
