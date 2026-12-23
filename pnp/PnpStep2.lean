/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
P vs NP, step 2 (20 December 2026): three does not fit into two.
The count of three bits has two digits, the carry and the digit: 3 = 2 × 1 + 1.
A gate gives back only one. And the count says how many, not always who.
Volume 5, [8.9], [8.11], [8.15], [8.16]. Lean alone, no Mathlib.
-/
namespace Bastos.ARC.Pnp2

def n (b : Bool) : Nat := if b then 1 else 0
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def mino (a b c : Bool) : Bool := xor (xor a b) c

/-- (a) The count of three: the majority is the carry, the minority is the digit. -/
theorem count_of_three : ∀ a b c : Bool, n a + n b + n c = 2 * n (maj a b c) + n (mino a b c) := by
  decide

/-- (b) The count of two: AND is the carry, exclusive OR is the digit. -/
theorem count_of_two : ∀ a b : Bool, n a + n b = 2 * n (a && b) + n (xor a b) := by decide

/-- (c) Three is a carry and a digit: 3 = 2 × 1 + 1. No single bit carries it. -/
theorem three_is_a_carry_and_a_digit : 3 = 2 * 1 + 1 ∧ ∀ b : Bool, n b ≠ 3 ∧ n b ≠ 2 := by
  refine ⟨rfl, ?_⟩; decide

/-- (d) The carry alone does not give back the count, nor does the digit alone:
    110 and 111 have the same carry; 100 and 111 have the same digit. -/
theorem neither_half_gives_the_count :
    (maj true true false = maj true true true ∧ n true + n true + n false ≠ n true + n true + n true) ∧
    (mino true false false = mino true true true ∧ n true + n false + n false ≠ n true + n true + n true) := by
  decide

/-- (e) The count says how many, not who: 100, 010, 001 have the same count, carry and digit. -/
theorem the_count_does_not_give_the_address :
    n true + n false + n false = 1 ∧ n false + n true + n false = 1 ∧ n false + n false + n true = 1 ∧
    maj true false false = maj false true false ∧ maj false true false = maj false false true ∧
    mino true false false = mino false true false ∧ mino false true false = mino false false true ∧
    (true, false, false) ≠ (false, true, false) := by decide

end Bastos.ARC.Pnp2
#print axioms Bastos.ARC.Pnp2.count_of_three
#print axioms Bastos.ARC.Pnp2.count_of_two
#print axioms Bastos.ARC.Pnp2.three_is_a_carry_and_a_digit
#print axioms Bastos.ARC.Pnp2.neither_half_gives_the_count
#print axioms Bastos.ARC.Pnp2.the_count_does_not_give_the_address
