/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 7 · Neither half ever gives the address, on any instance

A constraint "exactly one in three" is two things together (step 2):
the DIGIT (the count of the three is odd) and the CARRY (never two at once).
(a) The digit alone always keeps the pole 111: all players chosen pass every digit.
(b) The carry alone always keeps the pole 000: no player chosen passes every carry.
(c) The fractions alone always keep the centre: one third each passes every count,
    written here without fractions as 1 + 1 + 1 = 3 × 1.
(d) None of the three is a solution of the whole constraint.
So on ANY instance, each half read alone leaves at least one answer that is not an address.
The statements are for an arbitrary list of constraints over an arbitrary assignment.
No `sorry`, no Mathlib.
-/
namespace Bastos.ARC.Pnp7

def n (b : Bool) : Nat := if b then 1 else 0
def digit (a b c : Bool) : Bool := xor (xor a b) c
def carry (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def one3 (a b c : Bool) : Bool := n a + n b + n c == 1

/-- The whole constraint is the digit and the absence of carry, together. -/
theorem the_constraint_is_both_halves : ∀ a b c : Bool,
    one3 a b c = (digit a b c && !carry a b c) := by decide

/-- An instance: a list of triples of players, read through an assignment `v`. -/
def allDigits (v : Nat → Bool) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all (fun t => digit (v t.1) (v t.2.1) (v t.2.2))
def noCarry (v : Nat → Bool) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all (fun t => !carry (v t.1) (v t.2.1) (v t.2.2))

/-- (a) On any instance, the pole 111 passes every digit. -/
theorem the_digit_alone_keeps_the_pole_111 (l : List (Nat × Nat × Nat)) :
    allDigits (fun _ => true) l = true := by
  induction l with
  | nil => rfl
  | cons t l ih => exact ih

/-- (b) On any instance, the pole 000 passes every carry. -/
theorem the_carry_alone_keeps_the_pole_000 (l : List (Nat × Nat × Nat)) :
    noCarry (fun _ => false) l = true := by
  induction l with
  | nil => rfl
  | cons t l ih => exact ih

/-- (c) One third each passes every count: three thirds make one. -/
theorem the_centre_passes_every_count : 1 + 1 + 1 = 3 * 1 := rfl

/-- The counts of an instance, read with a value `v` for each player and a closure `d`. -/
def allCounts (v : Nat → Nat) (d : Nat) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all (fun t => v t.1 + v t.2.1 + v t.2.2 == d)

/-- (c bis) On any instance, one part each on a closure of three passes every count. -/
theorem the_centre_passes_every_count_on_any_instance (l : List (Nat × Nat × Nat)) :
    allCounts (fun _ => 1) 3 l = true := by
  induction l with
  | nil => rfl
  | cons t l ih => exact ih

/-- (c ter) And no position is that centre: three times a chosen-or-not is never one. -/
theorem no_position_is_the_centre : ∀ b : Bool, 3 * n b ≠ 1 := by decide

/-- (d) Neither pole is a solution of the constraint itself. -/
theorem neither_pole_is_an_address : one3 true true true = false ∧ one3 false false false = false := by
  decide

end Bastos.ARC.Pnp7

#print axioms Bastos.ARC.Pnp7.the_constraint_is_both_halves
#print axioms Bastos.ARC.Pnp7.the_digit_alone_keeps_the_pole_111
#print axioms Bastos.ARC.Pnp7.the_carry_alone_keeps_the_pole_000
#print axioms Bastos.ARC.Pnp7.the_centre_passes_every_count
#print axioms Bastos.ARC.Pnp7.the_centre_passes_every_count_on_any_instance
#print axioms Bastos.ARC.Pnp7.no_position_is_the_centre
#print axioms Bastos.ARC.Pnp7.neither_pole_is_an_address
