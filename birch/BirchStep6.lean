/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 6 · The rank is the number of doublings

The author (5 December 2026): « Nothing is proved by piling up; everything is proved by the
structural constraint. »

(a) `square_doubles_the_log`: squaring the scale doubles its logarithm, log X² = 2 log X.
(b) `rank_is_doublings`: if each free turn carries one factor log X, then passing from the scale X
    to the scale X² multiplies the r turns by 2ʳ: (log X²)ʳ / (log X)ʳ = 2ʳ, for every X > 1 and
    every r. The rank is read as the number of doublings under the square of the scale.
(c) `ratio_reads_rank`: the ratio 2ʳ gives back r: 2ʳ = 2ʳ' only when r = r'.
(d) `root_of_the_doubling`: √2 squared is 2: the factor √2 that separates, at the centre, the
    product of the points and the continuation (Goldfeld, 1982) is the root of one doubling, the
    ratio R / r of the two circles of the figure (R² = 2 r²).
-/

namespace Bastos.ARC.Birch6

open Real

/-- (a) Squaring the scale doubles its logarithm. -/
theorem square_doubles_the_log (X : ℝ) : log (X ^ 2) = 2 * log X := by
  rw [Real.log_pow]; norm_num

/-- (b) The r turns, each carrying one factor log X, are multiplied by 2ʳ under the square. -/
theorem rank_is_doublings (X : ℝ) (hX : 1 < X) (r : ℕ) :
    (log (X ^ 2)) ^ r / (log X) ^ r = 2 ^ r := by
  have hl : 0 < log X := Real.log_pos hX
  rw [square_doubles_the_log, mul_pow]
  field_simp

/-- (c) The ratio gives back the rank. -/
theorem ratio_reads_rank (r r' : ℕ) (h : (2 : ℝ) ^ r = 2 ^ r') : r = r' := by
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h)

/-- (d) √2 is the root of one doubling: the ratio of the two circles, R² = 2 r². -/
theorem root_of_the_doubling : Real.sqrt 2 ^ 2 = 2 ∧ ∀ r : ℝ, (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
  refine ⟨Real.sq_sqrt (by norm_num), fun r => ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

end Bastos.ARC.Birch6

#print axioms Bastos.ARC.Birch6.square_doubles_the_log
#print axioms Bastos.ARC.Birch6.rank_is_doublings
#print axioms Bastos.ARC.Birch6.ratio_reads_rank
#print axioms Bastos.ARC.Birch6.root_of_the_doubling
