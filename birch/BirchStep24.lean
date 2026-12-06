/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import LaMarche

/-!
# Step 24 · Their second chart moves the zero; it does not remove it

The received answer to step 23 is that the added point is a true solution in projective
coordinates: in the chart `Y = 1`, with `u = X / Y` and `w = Z / Y`, the curve
`y² = x³ − 36x` reads `w = u³ − 36 u w²`, and the added point is `(u, w) = (0, 0)`.
That chart divides by `Y`. This step counts what it loses: the solutions whose ordinate is the
closure of the circle, which they write `y = 0`. The file imports no Mathlib.

(a) `three_points_have_ordinate_zero`: on the rational curve, `x = 0` and `x = 6` solve
    `x³ = 36 x` (and `x = −6` with them, by the sign): three points with `y = 0`.
(b) `closing_solutions_on_the_circles`: on each of the circles 5, 7, 11 and 13 there are exactly
    three solutions whose ordinate is the closure.
(c) `no_chart_holds_every_point`: they count 8, 8, 12 and 20 points; the first chart holds
    7, 7, 11 and 19 of them, the second chart 5, 5, 9 and 17. Neither holds all.
(d) `in_the_second_chart_their_zero_is_written_zero_zero`: `(0, 0)` solves `w = u³ − 36 u w²`.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch24

open Bastos.ARC.Adresse Bastos.ARC.LaMarche

/-- Solutions on the circle of `p` whose ordinate is the closure `p`, which they write `y = 0`:
the abscissas `x` from 1 to `p` with `p² + 36 x` and `x³` at the same address. -/
def closingSolutions (p : Nat) : Nat :=
  ((List.range p).filter fun i => address p (p * p + 36 * (i + 1)) = address p ((i + 1) ^ 3)).length

/-- (a) Three rational points have ordinate zero: `x = 0`, `x = 6`, and `x = −6` by the sign. -/
theorem three_points_have_ordinate_zero : 0 ^ 3 = 36 * 0 ∧ 6 ^ 3 = 36 * 6 := by decide

/-- (b) Exactly three solutions close on each circle. -/
theorem closing_solutions_on_the_circles :
    closingSolutions 5 = 3 ∧ closingSolutions 7 = 3 ∧
    closingSolutions 11 = 3 ∧ closingSolutions 13 = 3 := by decide

/-- (c) Their count, what the first chart holds, what the second chart holds. -/
theorem no_chart_holds_every_point :
    (solutions 5 + 1 = 8 ∧ solutions 5 = 7 ∧ solutions 5 - closingSolutions 5 + 1 = 5) ∧
    (solutions 7 + 1 = 8 ∧ solutions 7 = 7 ∧ solutions 7 - closingSolutions 7 + 1 = 5) ∧
    (solutions 11 + 1 = 12 ∧ solutions 11 = 11 ∧ solutions 11 - closingSolutions 11 + 1 = 9) ∧
    (solutions 13 + 1 = 20 ∧ solutions 13 = 19 ∧ solutions 13 - closingSolutions 13 + 1 = 17) := by
  decide

/-- (d) In the second chart the added point is written `(0, 0)`. -/
theorem in_the_second_chart_their_zero_is_written_zero_zero :
    (0 : Nat) + 36 * 0 * 0 ^ 2 = 0 ^ 3 := by decide

#print axioms closing_solutions_on_the_circles
#print axioms no_chart_holds_every_point

end Bastos.ARC.Birch24
