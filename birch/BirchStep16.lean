/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep8
import BirchStep14

/-!
# Birch and Swinnerton-Dyer, step 16 · The reading on the curve, as an object

The trial of 5 December 2026 (branch `birch-essai`) applied the link of step 15 to the curve.
Lean asked for three things: the reading H, « the product is the square of H », and « H takes
√2 per turning point ». This step fills the first, and writes the second in the author's form:
« the same proportions, always », not a rigid equality.

(a) `reading`: H, the number of rational points of the curve whose abscissa is written with
    whole numbers up to X (numerator and denominator), the point at infinity counted. It is
    taken on the curve itself (the small circle).
(b) `reading_ne_zero`: the reading is never zero: the point at infinity is always there.
(c) `one_form_same_proportion`: if B keeps a fixed proportion to the square of H (B / H² tends
    to C, C not zero), and H takes √2 per circle from the scale X to the scale X², then B takes
    2 per circle.
(d) `one_form_on_the_curve`: the same with the product of step 14, the reading (a) and the
    turning points of the curve.
Nothing is assumed beyond what each statement says.

What is not here: the two hypotheses of (d). The second is Néron's theorem (1965). The first,
« the product keeps a fixed proportion to the square of the reading », is the author's
« one single form »; it is counted on three curves, and Lean has not accepted it.
-/

namespace Bastos.ARC.Birch16

open Filter Topology

/-- (a) The reading on the curve: rational points with abscissa written up to X, plus the
    point at infinity. -/
noncomputable def reading (W : WeierstrassCurve ℤ) (X : ℝ) : ℝ :=
  (Set.ncard {P : WeierstrassCurve.Affine.Point (W.map (Int.castRingHom ℚ)) |
    ∃ (x y : ℚ) (h : WeierstrassCurve.Affine.Nonsingular (W.map (Int.castRingHom ℚ)) x y),
      P = WeierstrassCurve.Affine.Point.some x y h ∧
        ((|x.num| : ℤ) : ℝ) ≤ X ∧ ((x.den : ℕ) : ℝ) ≤ X} : ℝ) + 1

/-- (b) The reading is never zero. -/
theorem reading_ne_zero (W : WeierstrassCurve ℤ) (X : ℝ) : reading W X ≠ 0 := by
  unfold reading
  positivity

/-- (c) One form, the same proportions: √2 per circle on H is 2 per circle on B. -/
theorem one_form_same_proportion (H B : ℝ → ℝ) (r : ℕ) (C : ℝ) (hC : C ≠ 0)
    (hpos : ∀ X : ℝ, H X ≠ 0)
    (hprop : Tendsto (fun X : ℝ => B X / H X ^ 2) atTop (𝓝 C))
    (hH : Tendsto (fun X : ℝ => H (X ^ 2) / H X) atTop (𝓝 (Real.sqrt 2 ^ r))) :
    Tendsto (fun X : ℝ => B (X ^ 2) / B X) atTop (𝓝 (2 ^ r)) := by
  have hsq : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h1 : Tendsto (fun X : ℝ => B (X ^ 2) / H (X ^ 2) ^ 2) atTop (𝓝 C) := hprop.comp hsq
  have h3 : Tendsto
      (fun X : ℝ => (B (X ^ 2) / H (X ^ 2) ^ 2) / (B X / H X ^ 2) * (H (X ^ 2) / H X) ^ 2)
      atTop (𝓝 (C / C * (Real.sqrt 2 ^ r) ^ 2)) := (h1.div hprop hC).mul (hH.pow 2)
  have hlim : C / C * (Real.sqrt 2 ^ r) ^ 2 = 2 ^ r := by
    rw [div_self hC, one_mul, Bastos.ARC.Birch8.product_gain_is_square_of_curve_gain r]
  rw [hlim] at h3
  refine h3.congr (fun X => ?_)
  have hX := hpos X
  have hX2 := hpos (X ^ 2)
  by_cases hB : B X = 0
  · simp [hB]
  · field_simp

/-- (d) The same on the curve: product, reading and turning points all taken on W. -/
theorem one_form_on_the_curve (W : WeierstrassCurve ℤ) (C : ℝ) (hC : C ≠ 0)
    (hprop : Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W X / reading W X ^ 2)
      atTop (𝓝 C))
    (hH : Tendsto (fun X : ℝ => reading W (X ^ 2) / reading W X) atTop
      (𝓝 (Real.sqrt 2 ^ Bastos.ARC.Birch14.turningPoints W))) :
    Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W (X ^ 2) / Bastos.ARC.Birch14.product W X)
      atTop (𝓝 (2 ^ Bastos.ARC.Birch14.turningPoints W)) :=
  one_form_same_proportion (reading W) (Bastos.ARC.Birch14.product W)
    (Bastos.ARC.Birch14.turningPoints W) C hC (reading_ne_zero W) hprop hH

end Bastos.ARC.Birch16

#print axioms Bastos.ARC.Birch16.reading_ne_zero
#print axioms Bastos.ARC.Birch16.one_form_same_proportion
#print axioms Bastos.ARC.Birch16.one_form_on_the_curve
