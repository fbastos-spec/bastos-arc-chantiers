/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 8 · The hub: the half and the + 1

The author (5 December 2026): « It never adds, it returns, one turn higher. » « The empty centre
decides how far their compensation goes down. » « Twice the rise in the descent. »

Counted on 11.a1, 37.a1 and 389.a1 for every prime up to 160 000 (annex C of the memoir): the
count of the points read at p starts from the empty count p + 1; a curve with no turning point
starts below it, near −1/2; and each turning point adds one, at every prime.

(a) `departure_at_half`: the descent y ↦ −1 − y has its centre at −1/2, between two addresses.
(b) `OnePerTurn`: the law « one per turn », written as a definition and filled by nothing here:
    the product B of the counts grows like (log X)ʳ. It is the form in which Birch and
    Swinnerton-Dyer first wrote their conjecture; it is counted, not proved.
(c) `scale_identity`: at every scale X > 1, the passage from X to X² cancels everything except
    the doubling 2ʳ: every constant carried by the curve is above and below, and goes away.
(d) `one_per_turn_doubles`: under the law « one per turn », the product of the counts between the
    scale X and the scale X² tends to 2ʳ. This is a limit, not an identity: it holds for every
    function B that obeys the law, whatever its constant.
(e) `product_gain_is_square_of_curve_gain`: 2ʳ is the square of (√2)ʳ: what the product gains is
    the square of what the curve gains (Néron, 1965, for the curve).
What is not here: a proof of the law « one per turn » for every curve.
-/

namespace Bastos.ARC.Birch8

open Filter Topology

/-- (a) The centre of the descent is at −1/2. -/
theorem departure_at_half (E : ℝ) : -1 - E = E ↔ E = -1 / 2 := by
  constructor <;> intro h <;> linarith

/-- (b) The law « one per turn »: the product of the counts grows like (log X)ʳ.
    Named, counted on three curves, and filled by nothing here. -/
def OnePerTurn (B : ℝ → ℝ) (r : ℕ) : Prop :=
  ∃ C : ℝ, C ≠ 0 ∧ Tendsto (fun X : ℝ => B X / Real.log X ^ r) atTop (𝓝 C)

/-- (c) From the scale X to the scale X², everything cancels except the doubling. -/
theorem scale_identity (B : ℝ → ℝ) (r : ℕ) (X : ℝ) (hX : 1 < X) :
    (B (X ^ 2) / Real.log (X ^ 2) ^ r) / (B X / Real.log X ^ r) * 2 ^ r = B (X ^ 2) / B X := by
  have hL : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hLr : Real.log X ^ r ≠ 0 := pow_ne_zero r hL
  have h2 : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hlog : Real.log (X ^ 2) = 2 * Real.log X := by
    rw [Real.log_pow]; norm_num
  rw [hlog, mul_pow]
  by_cases hB : B X = 0
  · simp [hB]
  · field_simp
    try ring

/-- (d) Under the law « one per turn », the product between X and X² tends to 2ʳ. -/
theorem one_per_turn_doubles (B : ℝ → ℝ) (r : ℕ) (h : OnePerTurn B r) :
    Tendsto (fun X : ℝ => B (X ^ 2) / B X) atTop (𝓝 (2 ^ r)) := by
  obtain ⟨C, hC0, hC⟩ := h
  have hsq : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun X : ℝ => B (X ^ 2) / Real.log (X ^ 2) ^ r) atTop (𝓝 C) :=
    hC.comp hsq
  have h2 : Tendsto
      (fun X : ℝ => (B (X ^ 2) / Real.log (X ^ 2) ^ r) / (B X / Real.log X ^ r) * 2 ^ r)
      atTop (𝓝 (C / C * 2 ^ r)) := (h1.div hC hC0).mul_const _
  have hlim : C / C * (2 : ℝ) ^ r = 2 ^ r := by rw [div_self hC0, one_mul]
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact scale_identity B r X hX

/-- (e) What the product gains is the square of what the curve gains. -/
theorem product_gain_is_square_of_curve_gain (r : ℕ) : (Real.sqrt 2 ^ r) ^ 2 = 2 ^ r := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

end Bastos.ARC.Birch8

#print axioms Bastos.ARC.Birch8.departure_at_half
#print axioms Bastos.ARC.Birch8.scale_identity
#print axioms Bastos.ARC.Birch8.one_per_turn_doubles
#print axioms Bastos.ARC.Birch8.product_gain_is_square_of_curve_gain
