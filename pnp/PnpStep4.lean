/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 4 · Their three measuring gestures, isolated

1. Hartmanis and Stearns, 1965: the cost of a problem at size n is ONE number,
   the worst case over all instances of that size. The instances are thrown.
2. Cook, 1971: the question is asked as yes / no. The solutions are thrown,
   one bit is kept.
3. Cobham 1964, Edmonds 1965: "good" means polynomial. The label speaks of
   no finite size: below 997 the "good" cost n^100 is above the "bad" 2^n.
No `sorry`, no Mathlib, every statement by evaluation.
-/
namespace Bastos.ARC.Pnp4

/-- The worst case of a table of costs: one number. -/
def worst (l : List Nat) : Nat := l.foldl max 0

/-- Two different tables of costs, one same worst case. -/
theorem the_worst_case_keeps_one_number :
    worst [1, 1, 1, 9] = worst [9, 9, 9, 9] ∧ [1, 1, 1, 9] ≠ [9, 9, 9, 9] := by decide

/-- The yes / no reading of a list of solutions: one bit. -/
def yes (l : List Nat) : Bool := !l.isEmpty

/-- Two different sets of solutions, one same yes. -/
theorem the_yes_keeps_one_bit :
    yes [3] = yes [3, 5, 7] ∧ [3] ≠ [3, 5, 7] := by decide

set_option exponentiation.threshold 2000 in
/-- At size 996 the "good" cost is still above the "bad" one. -/
theorem at_996_the_polynomial_is_above : 2 ^ 996 < 996 ^ 100 := by decide +kernel

set_option exponentiation.threshold 2000 in
/-- At size 997 the order turns. -/
theorem at_997_the_order_turns : 997 ^ 100 < 2 ^ 997 := by decide +kernel

/-- The label does not order the two costs at a small size either. -/
theorem at_two_already : 2 ^ 2 < 2 ^ 100 := by decide

end Bastos.ARC.Pnp4

#print axioms Bastos.ARC.Pnp4.the_worst_case_keeps_one_number
#print axioms Bastos.ARC.Pnp4.the_yes_keeps_one_bit
#print axioms Bastos.ARC.Pnp4.at_996_the_polynomial_is_above
#print axioms Bastos.ARC.Pnp4.at_997_the_order_turns
#print axioms Bastos.ARC.Pnp4.at_two_already
