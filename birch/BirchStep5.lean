/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 5 · The mirror is 9 − x, it erases half the coefficients,
# and reading modulo p confuses a closed point with a turning one

(a) `mirror_is_nine_minus`: scaled by 9/2, their mirror s ↦ 2 − s is the cadastre's x ↦ 9 − x;
    their centre s = 1 lands on 4.5, the empty centre; the four pairs 1-8, 2-7, 3-6, 4-5 are
    exchanged by it.
(b) `minus_erases_even`, `plus_erases_odd`: write Λ(1 + t) = Σ cₙ tⁿ at the centre. The mirror
    Λ(1 − t) = ε Λ(1 + t) reads coefficient by coefficient (−1)ⁿ cₙ = ε cₙ. With ε = −1 every
    even coefficient is erased; with ε = +1 every odd coefficient is erased. The mirror fixes the
    parity of the order at the centre, and erases one half of the coefficients, whatever the curve.
(c) `turning_point`, `closed_point`, `modulo_five_confuses`: on the curve y² = x³ − 36x of the first
    triangle 3-4-5, the point (−6, 0) closes (y = 0, order 2) and the point (294, 5040) turns
    (y ≠ 0, infinite order: the torsion of this curve is the three points with y = 0, F).
    Read modulo 5, both have the same address (4, 0). Each local factor of their L-function counts
    the points of the curve read modulo p: that reading confuses the closed point with the turning
    one, as their spectrum confuses the states in Yang-Mills (step 27, `infinite_fibre_wilson`).
-/

namespace Bastos.ARC.Birch5

/-- (a) Scaled by 9/2, their mirror is x ↦ 9 − x, and their centre is 4.5. -/
theorem mirror_is_nine_minus (s : ℝ) :
    (9 / 2) * (2 - s) = 9 - (9 / 2) * s ∧ (9 / 2 : ℝ) * 1 = 9 / 2 := by
  constructor <;> ring

/-- (a) The four pairs of the cadastre are exchanged by x ↦ 9 − x, around the empty centre. -/
theorem four_pairs : (9 - 1 = 8 ∧ 9 - 2 = 7 ∧ 9 - 3 = 6 ∧ 9 - 4 = 5) ∧ ¬ ∃ x : ℕ, x + x = 9 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, hx⟩; omega

/-- (b) With the sign −1, the mirror erases every even coefficient at the centre. -/
theorem minus_erases_even (c : ℕ → ℂ) (hc : ∀ n, (-1 : ℂ) ^ n * c n = -c n) (k : ℕ) :
    c (2 * k) = 0 := by
  have h := hc (2 * k)
  have e : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [e, one_mul] at h
  linear_combination h / 2

/-- (b) With the sign +1, the mirror erases every odd coefficient at the centre. -/
theorem plus_erases_odd (c : ℕ → ℂ) (hc : ∀ n, (-1 : ℂ) ^ n * c n = c n) (k : ℕ) :
    c (2 * k + 1) = 0 := by
  have h := hc (2 * k + 1)
  have e : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [e] at h
  linear_combination -h / 2

/-- (c) (294, 5040) is a point of y² = x³ − 36 x, with y ≠ 0: it turns. -/
theorem turning_point : (5040 : ℤ) ^ 2 = 294 ^ 3 - 36 * 294 ∧ (5040 : ℤ) ≠ 0 := by norm_num

/-- (c) (−6, 0) is a point of y² = x³ − 36 x, with y = 0: it closes. -/
theorem closed_point : (0 : ℤ) ^ 2 = (-6) ^ 3 - 36 * (-6) := by norm_num

/-- (c) Read modulo 5, the closed point and the turning point have the same address. -/
theorem modulo_five_confuses :
    ((294 : ZMod 5), (5040 : ZMod 5)) = ((-6 : ZMod 5), (0 : ZMod 5)) := by decide

end Bastos.ARC.Birch5

#print axioms Bastos.ARC.Birch5.mirror_is_nine_minus
#print axioms Bastos.ARC.Birch5.four_pairs
#print axioms Bastos.ARC.Birch5.minus_erases_even
#print axioms Bastos.ARC.Birch5.plus_erases_odd
#print axioms Bastos.ARC.Birch5.turning_point
#print axioms Bastos.ARC.Birch5.modulo_five_confuses
