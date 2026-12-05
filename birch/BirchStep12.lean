/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 12 · The spiral closes by projection of scale

The author (5 December 2026): « The spiral closes by projection of scale, at the heart of the
circle. It is a circle that turns with the same proportions, always: one half per rank. »

Nothing closes flat (steps 10 and 11). What closes is the proportion from one scale to the
next. One scale up is X read as X². Write B for a quantity read at the scale X, and r for the
number of circles that do not close (step 9).

The rule of projection: from one scale to the next, B takes the same proportion, 2 per circle:
B (X²) = 2ʳ × B (X), at every scale.

(a) `half_per_rank`: read downwards, it is one half per rank: (1/2)ʳ × B (X²) = B (X).
(b) `projection_keeps_the_form`: under the rule, B divided by the r-th power of the logarithm
    of the scale is the same at X and at X². The form is fixed from scale to scale: this is the
    closure.
(c) `one_rank_per_proportion`: one proportion, one rank. Two numbers of circles that give the
    same proportion on a quantity that is not zero are the same number.
Nothing is assumed beyond what each statement says.

What is not here: that the product of the counts of a curve follows the rule of projection at
every scale. It is counted on three curves (11.a1, 37.a1, 389.a1), not proved.
-/

namespace Bastos.ARC.Birch12

/-- (a) One half per rank, read from the scale above. -/
theorem half_per_rank (B : ℝ → ℝ) (r : ℕ) (h : ∀ X : ℝ, 1 < X → B (X ^ 2) = 2 ^ r * B X)
    (X : ℝ) (hX : 1 < X) : (1 / 2 : ℝ) ^ r * B (X ^ 2) = B X := by
  rw [h X hX, ← mul_assoc, ← mul_pow]
  norm_num

/-- (b) The projection keeps the form from one scale to the next. -/
theorem projection_keeps_the_form (B : ℝ → ℝ) (r : ℕ)
    (h : ∀ X : ℝ, 1 < X → B (X ^ 2) = 2 ^ r * B X) (X : ℝ) (hX : 1 < X) :
    B (X ^ 2) / Real.log (X ^ 2) ^ r = B X / Real.log X ^ r := by
  have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hlog : Real.log (X ^ 2) = 2 * Real.log X := by
    rw [Real.log_pow]; norm_num
  rw [h X hX, hlog, mul_pow, mul_div_mul_left _ _ h2]

/-- (c) One proportion, one rank. -/
theorem one_rank_per_proportion (b : ℝ) (hb : b ≠ 0) (r r' : ℕ)
    (h : (2 : ℝ) ^ r * b = 2 ^ r' * b) : r = r' := by
  have h' : (2 : ℝ) ^ r = 2 ^ r' := mul_right_cancel₀ hb h
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h')

end Bastos.ARC.Birch12
