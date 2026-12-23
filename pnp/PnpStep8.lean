/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 8 · A rule alone, repeated along a line

One constraint "exactly one in three" laid on three places and slid along a line of players.
(a) Places 1, 2, 3 (three different addresses on the turn of 3): at 9 players, exactly three
    solutions, the three addresses of the first constraint, repeated.
(b) Places 1, 2, 4 (places 1 and 4 share an address on the turn of 3: a pair hidden in the trio):
    at 8 players two solutions are left, at 9 one, at 10 none. The rule breaks, and early.
Small cases only, by evaluation. The general statements (the criterion by the turn of 3, and
"a sliding rule that holds past its number of states holds for ever") are counted by script and
cited, not compiled here. No `sorry`, no Mathlib.
-/
namespace Bastos.ARC.Pnp8

def n (b : Bool) : Nat := if b then 1 else 0

def walk : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (walk k).map (fun l => false :: l) ++ (walk k).map (fun l => true :: l)

/-- Places 1, 2, 3 slid along the line. -/
def rule123 : List Bool → Bool
  | a :: b :: c :: r => (n a + n b + n c == 1) && rule123 (b :: c :: r)
  | _ => true

/-- Places 1, 2, 4 slid along the line. -/
def rule124 : List Bool → Bool
  | a :: b :: c :: d :: r => (n a + n b + n d == 1) && rule124 (b :: c :: d :: r)
  | _ => true

/-- (a) The rule 1-2-3 at 9 players: exactly three solutions. -/
theorem the_rule_123_keeps_three_addresses : ((walk 9).filter rule123).length = 3 := by decide +kernel

/-- (b) The rule 1-2-4 at 8 players: two solutions are left; at 9 players: one. -/
theorem the_rule_124_thins_out :
    ((walk 8).filter rule124).length = 2 ∧ ((walk 9).filter rule124).length = 1 := by decide +kernel

/-- (b) The rule 1-2-4 at 10 players: none. It has broken. -/
theorem the_rule_124_breaks_at_ten : ((walk 10).filter rule124).length = 0 := by decide +kernel

end Bastos.ARC.Pnp8

#print axioms Bastos.ARC.Pnp8.the_rule_123_keeps_three_addresses
#print axioms Bastos.ARC.Pnp8.the_rule_124_thins_out
#print axioms Bastos.ARC.Pnp8.the_rule_124_breaks_at_ten
