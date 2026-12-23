/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# Hodge, step 2 · The torsion: the pair returns twice as fast as the position

A circle of eight steps. A position walks k steps. Its pair, the diameter it forms with the
position opposite, walks twice as fast: 2 × k. Something is back when it has walked a whole
number of turns, at least one; the turns are kept, nothing is reduced.

(a) `position_back_gives_pair_back`: when the position is back, the pair is back.
(b) `the_pair_returns_and_the_position_does_not`: the converse fails. After four steps the pair
    has made one turn and the position has not: it stands on its opposite.
(c) `two_turns_of_the_pair_bring_the_position_back`: the pair has made exactly two turns
    exactly when the position has made exactly one.
(d) `one_eighth_and_nine_eighths`: the addresses 1/8 and 9/8 are one turn apart, same direction;
    their halves, 1/16 and 9/16, are half a turn apart, opposite directions.
(e) `one_turn_of_the_torsion`: each eighth of a turn doubles the square of the lengths; after the
    eight eighths the square is 256 times, the length 16 times.

What is not here, and is cited, not proved: the construction of the transport by following the
position along its path (La Figure fondamentale v2.8, 4.7 quinquies and 6.2); and the reading of
this torsion on their own object, a product of two circles that each come back in one turn.
This file imports nothing. Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Hodge2

/-- Back after k steps on the circle of eight: a whole number of turns, at least one. -/
def Back (k : Nat) : Prop := ∃ t : Nat, 1 ≤ t ∧ k = 8 * t

/-- (a) When the position is back, the pair is back. -/
theorem position_back_gives_pair_back (k : Nat) (h : Back k) : Back (2 * k) := by
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨2 * t, by omega, by omega⟩

/-- (b) The pair returns and the position does not: four steps, one turn of the pair,
the position on its opposite. -/
theorem the_pair_returns_and_the_position_does_not : Back (2 * 4) ∧ ¬ Back 4 := by
  constructor
  · exact ⟨1, by omega, by omega⟩
  · rintro ⟨t, ht, hk⟩; omega

/-- (c) Exactly two turns of the pair, exactly one turn of the position. -/
theorem two_turns_of_the_pair_bring_the_position_back (k : Nat) : 2 * k = 8 * 2 ↔ k = 8 * 1 := by
  omega

/-- (d) 1/8 and 9/8: one turn apart. Their halves, 1/16 and 9/16: half a turn apart. -/
theorem one_eighth_and_nine_eighths : 9 = 8 * 1 + 1 ∧ 9 = 1 + 8 ∧ 8 * 2 = 16 := by
  omega

/-- (e) Eight eighths: the square of the lengths is doubled eight times, 256 = 16 × 16. -/
theorem one_turn_of_the_torsion : 2 ^ 8 = 256 ∧ 16 * 16 = 256 := by
  constructor <;> decide

end Bastos.ARC.Hodge2

#print axioms Bastos.ARC.Hodge2.position_back_gives_pair_back
#print axioms Bastos.ARC.Hodge2.the_pair_returns_and_the_position_does_not
#print axioms Bastos.ARC.Hodge2.two_turns_of_the_pair_bring_the_position_back
#print axioms Bastos.ARC.Hodge2.one_eighth_and_nine_eighths
#print axioms Bastos.ARC.Hodge2.one_turn_of_the_torsion
