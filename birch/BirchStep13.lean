/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 13 · The 1-9-1 is a spiral with a half opening

The author (5 December 2026): « The 1-9-1 is a spiral that keeps a half opening between the 9
and the 10. » « A spiral is a curve. »

Numbers are written n = 9 × turns + address, the address from 1 to 9, the 9 kept as 9
(`Base19`). No modulo is used in this file.

(a) `one_nine_one`: the address 9 of a turn, plus one, is the address 1 of the next turn:
    1, …, 9, then 1 again, one turn higher. This is the + 1: it does not add, it comes back.
(b) `never_the_one_below`: that 1 is never the 1 of the turn below. The spiral does not close.
(c) `same_proportion_every_turn`: from the address a of a turn to the address a of the next,
    there are always 9 steps. The same proportion at every turn.
(d) `half_opening`: between the 9 of a turn and the 1 of the next there is no number: the
    middle falls on a half. The opening is one half, at every turn.
(e) `half_of_the_closure`: the empty centre 4.5 is one half of 9, and the opening 9.5 is the
    empty centre one turn of 5 higher: 9.5 = 4.5 + 5.
(f) `code_163_on_the_spiral`: 163 is the address 1 after 18 turns, 18 = 9 + 9: the code 1-9-1
    (`Code163.two_turns`).
Nothing is assumed beyond what each statement says.

What is not here: the law « one per turn » of step 8 for the product of the counts of a curve.
-/

namespace Bastos.ARC.Birch13

/-- (a) 1-9-1: after the 9, the 1 of the next turn. -/
theorem one_nine_one (t : ℕ) : (9 * t + 9) + 1 = 9 * (t + 1) + 1 := by ring

/-- (b) The 1 of the next turn is never the 1 below. -/
theorem never_the_one_below (t : ℕ) : 9 * (t + 1) + 1 ≠ 9 * t + 1 := by omega

/-- (c) The same proportion at every turn: 9 steps from an address to itself one turn up. -/
theorem same_proportion_every_turn (t a : ℕ) : (9 * (t + 1) + a) - (9 * t + a) = 9 := by omega

/-- (d) The half opening: no number sits in the middle between the 9 and the next 1. -/
theorem half_opening (t n : ℤ) : 2 * n ≠ (9 * t + 9) + (9 * (t + 1) + 1) := by omega

/-- (e) The empty centre is one half of the closure; the opening is the centre, 5 higher. -/
theorem half_of_the_closure :
    ((9 : ℚ) / 2) / 9 = 1 / 2 ∧ ((9 : ℚ) + 10) / 2 = 9 / 2 + 5 := by
  constructor <;> norm_num

/-- (f) 163 on the spiral: address 1 after 18 turns, 18 = 9 + 9. -/
theorem code_163_on_the_spiral : (163 : ℕ) = 9 * 18 + 1 ∧ (18 : ℕ) = 9 + 9 := by decide

end Bastos.ARC.Birch13
