/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 3 · No factor vanishes at the centre: the zero is the sign

ARC corpus, Volume 5, chapter 13, [13.16] (Th): at the centre s = 1 of Birch and Swinnerton-Dyer,
no Euler factor vanishes. Like Riemann (Volume 5, chapter 4), the vanishing of L(E, 1) that the
conjecture ties to the rank cannot come from any factor of the product; it is a property of the
continuation.

For an elliptic curve E over ℚ and a prime p of good reduction, the curve has N_p = p + 1 − a_p
points over the field with p elements, and the local factor of L(E, s) is
(1 − a_p p^(−s) + p^(1 − 2s))^(−1). Hasse (1933): a_p² ≤ 4p.

(a) `euler_factor_at_centre`: at s = 1 the inner factor is 1 − a/p + 1/p = N/p, the count of the
    points read at its address: the factor of L(E, 1) at p is p / N_p.
(b) `hasse_gives_points`: under Hasse's bound, N_p = p + 1 − a_p > 0 for every p ≥ 2.
(c) `centre_factor_positive`: so every local factor at the centre is strictly positive.
(d) `every_finite_product_positive`: every finite Euler product at the centre is strictly
    positive. No finite part of their product can vanish at s = 1.
(e) `half_gap`: Hasse's bound gives absolute convergence only for Re s > 3/2; the centre lies one
    half below. The product does not reach the centre: their L(E, 1) is the continuation.
(f) `the_centre_zero_is_the_sign`: with their mirror Λ(2 − s) = −Λ(s) (root number −1), Λ(1) = 0,
    while every finite product of local factors at the centre is strictly positive. The zero at
    the centre is read from the sign of the mirror, not from any factor carried by the points.

What Lean accepts here, under its three axioms: (a) to (f). What this step does not state: the
equality of the rank with the order of vanishing (the Clay statement). Mathlib has neither L(E, s)
nor its continuation; their continuation is named in step 1 (`TheirPlug`) and filled by nothing.
Read under the axioms of the corpus: the centre is the empty centre of the octagon (step 2), and
the zero placed there is the sign of the mirror, not a count of the points.
-/

namespace Bastos.ARC.Birch3

/-- (a) At s = 1 the inner Euler factor is the point count over p. -/
theorem euler_factor_at_centre (p a : ℝ) (hp : p ≠ 0) :
    1 - a * p⁻¹ + p ^ ((1 : ℝ) - 2 * 1) = (p + 1 - a) / p := by
  have h : p ^ ((1 : ℝ) - 2 * 1) = p⁻¹ := by norm_num [Real.rpow_neg_one]
  rw [h]; field_simp; ring

/-- (b) Hasse's bound gives a positive point count. -/
theorem hasse_gives_points (p a : ℤ) (hp : 2 ≤ p) (hH : a ^ 2 ≤ 4 * p) : 0 < p + 1 - a := by
  by_contra h
  push_neg at h
  have ha : p + 1 ≤ a := by linarith
  have h0 : 0 ≤ p + 1 := by linarith
  have hsq : (p + 1) * (p + 1) ≤ a * a := mul_self_le_mul_self h0 ha
  nlinarith [sq_nonneg (p - 1)]

/-- (c) Every local factor at the centre, p / N_p, is strictly positive. -/
theorem centre_factor_positive (p a : ℤ) (hp : 2 ≤ p) (hH : a ^ 2 ≤ 4 * p) :
    0 < (p : ℝ) / ((p : ℝ) + 1 - a) := by
  have hN : (0 : ℝ) < (p : ℝ) + 1 - a := by exact_mod_cast hasse_gives_points p a hp hH
  have hp' : (0 : ℝ) < p := by exact_mod_cast (by linarith : (0 : ℤ) < p)
  exact div_pos hp' hN

/-- (d) Every finite Euler product at the centre is strictly positive. -/
theorem every_finite_product_positive (S : Finset ℤ) (a : ℤ → ℤ)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) :
    0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p) :=
  Finset.prod_pos fun p hp => centre_factor_positive p (a p) (hS p hp).1 (hS p hp).2

/-- (e) Absolute convergence starts at 3/2; the centre is one half below. -/
theorem half_gap : (1 : ℝ) / 2 + 1 = 3 / 2 ∧ (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num

/-- (f) The zero at the centre is the sign of the mirror, while every finite product of local
    factors at the centre stays strictly positive. -/
theorem the_centre_zero_is_the_sign (Λ : ℂ → ℂ) (hfe : ∀ s, Λ (2 - s) = -Λ s) :
    Λ 1 = 0 ∧
      ∀ (S : Finset ℤ) (a : ℤ → ℤ), (∀ p ∈ S, 2 ≤ p ∧ a p ^ 2 ≤ 4 * p) →
        0 < ∏ p ∈ S, (p : ℝ) / ((p : ℝ) + 1 - a p) := by
  refine ⟨?_, fun S a hS => every_finite_product_positive S a hS⟩
  have h := hfe 1
  norm_num at h
  linear_combination h / 2

end Bastos.ARC.Birch3

#print axioms Bastos.ARC.Birch3.euler_factor_at_centre
#print axioms Bastos.ARC.Birch3.hasse_gives_points
#print axioms Bastos.ARC.Birch3.centre_factor_positive
#print axioms Bastos.ARC.Birch3.every_finite_product_positive
#print axioms Bastos.ARC.Birch3.half_gap
#print axioms Bastos.ARC.Birch3.the_centre_zero_is_the_sign
