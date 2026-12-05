/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# The code 1-9-1: 163 in Pascal's row of the closure, and 189 in volume

The author (5 December 2026): « 1-9-1 is two turns, involution and evolution. 189 is 18(9).
1-9-1 is the code 163, in Pascal. »

(a) `row_nine`: Pascal's row 9 is 1, 9, 36, 84, 126, 126, 84, 36, 9, 1; it opens on 1-9 and closes
    on 9-1; its two middle cases are equal, the centre falls between them at 4.5.
(b) `code_163`: the half-row up to the empty centre, read one case in two: 1 + 36 + 126 = 163 and
    9 + 84 = 93; together 256 = 2⁸, apart 70 = C(8, 4), the summit of row 8.
(c) `code_163_is_half_turn_plus_delfine`: 163 = 2⁷ + 35 and 93 = 2⁷ − 35, with 35 = C(7, 3) = 5 × 7,
    the centre of row 7 and the first delfine.
(d) `two_turns`: 163 = 2 × 9² + 1 = 9 × 18 + 1, its digits read 1 | 6 + 3 = 9 | root 1: the code
    1-9-1; and 189 = 18 × 9 + 27 = 9 × 21, with 18 = 9 + 9 the two turns.
(e) `volume_189`: 189 = 4³ + 5³ = 27 × 7 = 6³ − 3³ = T(5)² − T(3)²; for every pair a, 9 − a,
    a³ + (9 − a)³ = 27 (a² − 9a + 27), and the bottleneck of the cubes is the centre pair 4-5.
-/

namespace Bastos.ARC.Code163

/-- (a) Pascal's row of the closure. -/
theorem row_nine :
    (List.range 10).map (Nat.choose 9) = [1, 9, 36, 84, 126, 126, 84, 36, 9, 1] := by decide

/-- (b) The half-row up to the empty centre, read one case in two. -/
theorem code_163 :
    Nat.choose 9 0 + Nat.choose 9 2 + Nat.choose 9 4 = 163 ∧
    Nat.choose 9 1 + Nat.choose 9 3 = 93 ∧
    163 + 93 = 2 ^ 8 ∧ 163 - 93 = Nat.choose 8 4 := by decide

/-- (c) 163 is the half-turn 2⁷ plus the first delfine 35, the centre of row 7. -/
theorem code_163_is_half_turn_plus_delfine :
    163 = 2 ^ 7 + Nat.choose 7 3 ∧ 93 = 2 ^ 7 - Nat.choose 7 3 ∧ Nat.choose 7 3 = 5 * 7 := by
  decide

/-- (d) Two turns: 163 = 2 × 9² + 1 = 9 × 18 + 1, digits 1 | 6 + 3 | root 1. -/
theorem two_turns :
    163 = 2 * 9 ^ 2 + 1 ∧ 163 = 9 * 18 + 1 ∧ 6 + 3 = 9 ∧ 1 + 6 + 3 = 9 + 1 ∧
    189 = 9 * 21 ∧ 18 = 9 + 9 := by decide

/-- (e) 189 in volume: the centre pair in cubes, the axis in cubes, Nicomachus' step. -/
theorem volume_189 :
    4 ^ 3 + 5 ^ 3 = 189 ∧ 27 * 7 = 189 ∧ 6 ^ 3 - 3 ^ 3 = 189 ∧
    (5 * 6 / 2) ^ 2 - (3 * 4 / 2) ^ 2 = 189 := by decide

/-- (e) The hourglass of the cubes: a³ + (9 − a)³ = 27 (a² − 9a + 27). -/
theorem hourglass (a : ℤ) : a ^ 3 + (9 - a) ^ 3 = 27 * (a ^ 2 - 9 * a + 27) := by ring

/-- (e) The bottleneck: on the pairs 1-8, 2-7, 3-6, 4-5, the factor falls 19, 13, 9, 7. -/
theorem bottleneck :
    ((1 : ℤ) ^ 2 - 9 * 1 + 27, (2 : ℤ) ^ 2 - 9 * 2 + 27, (3 : ℤ) ^ 2 - 9 * 3 + 27,
      (4 : ℤ) ^ 2 - 9 * 4 + 27) = (19, 13, 9, 7) := by norm_num

end Bastos.ARC.Code163

#print axioms Bastos.ARC.Code163.row_nine
#print axioms Bastos.ARC.Code163.code_163
#print axioms Bastos.ARC.Code163.code_163_is_half_turn_plus_delfine
#print axioms Bastos.ARC.Code163.two_turns
#print axioms Bastos.ARC.Code163.volume_189
#print axioms Bastos.ARC.Code163.hourglass
#print axioms Bastos.ARC.Code163.bottleneck
