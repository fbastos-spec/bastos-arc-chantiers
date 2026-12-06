/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# The measures of the Founding Figure

ARC corpus, *La Figure fondamentale* v2.8, sections 2.7 and 2.7 bis; Volume 2, chapter 5;
*The Geometric Origin of Physical Units* v1.6 (March 2026). Companion of the Lean file of the
Figure itself (two circles, the square, √2, the fold ½, Tsirelson 2√2).

Each regular polygon from the triangle to the nonagon reads a measure in the relation of its two
circles: the inscribed circle (radius r) and the circumscribed circle (radius R), with
r / R = cos(π / n).

(a) `triangle_ratio`: for the triangle, r / R = 1/2, the fold k_arc.
(b) `triangle_unique`: the triangle is the only polygon with r / R = 1/2 (every n ≥ 4 is above).
(c) `square_ratio`, `square_ratio_sq`: for the square, r / R = √2/2, and (r / R)² = 1/2.
(d) `pentagon_ratio`: for the pentagon, r / R = (1 + √5)/4 = Φ/2.
(e) `hexagon_ratio`, `hexagon_side`: for the hexagon, r / R = √3/2, and the side equals R.
(f) `hexagon_unique`: the hexagon is the only polygon whose side equals R.
(g) `ratios_increase`: the ratios increase strictly with n and stay below 1: the two circles
    never meet at finite n.
(h) `full_turns`: six triangles and four squares close the turn: 6 × 60 = 4 × 90 = 360.
(i) `angle_sum_on_axis`: with the triangle's own angle as unit (the turn is 6), the angle sum of
    an n-gon is 3 (n − 2): it lands on the axis 3-6-9, never on a rail. In degrees, 180 (n − 2)
    has root 9.
(j) `closed_forms_on_axis`: central and vertex angles of the triangle, square, pentagon, hexagon
    and octagon are multiples of 3; the heptagon's central angle is not a whole number of degrees;
    the nonagon's angles 40 and 140 have roots 4 and 5, the pair of the centre.
The assignment of units (second, degree, radian, metre) to these polygons is the author's
reading (L); the relations themselves are proved here.
-/

namespace Bastos.ARC.FigureMeasures

open Real

/-- The ratio of the inscribed to the circumscribed radius of the regular n-gon. -/
noncomputable def ratio (n : ℕ) : ℝ := cos (π / n)

/-- (a) The triangle: r / R = 1/2. -/
theorem triangle_ratio : ratio 3 = 1 / 2 := by
  simp [ratio, cos_pi_div_three]

/-- (b) Every polygon with n ≥ 4 has r / R strictly above 1/2. -/
theorem above_half (n : ℕ) (hn : 4 ≤ n) : 1 / 2 < ratio n := by
  have hn' : (3 : ℝ) < n := by exact_mod_cast (show 3 < n by omega)
  have hpos : (0 : ℝ) < n := by linarith
  have h1 : π / (n : ℝ) < π / 3 := by gcongr
  have h0 : 0 ≤ π / (n : ℝ) := div_nonneg pi_pos.le hpos.le
  have h2 : π / 3 ≤ π := by linarith [pi_pos]
  have := cos_lt_cos_of_nonneg_of_le_pi h0 h2 h1
  rw [cos_pi_div_three] at this
  simpa [ratio] using this

/-- (b) The triangle is the only polygon with r / R = 1/2. -/
theorem triangle_unique (n : ℕ) (hn : 3 ≤ n) : ratio n = 1 / 2 ↔ n = 3 := by
  constructor
  · intro h
    by_contra hne
    have := above_half n (by omega)
    linarith
  · rintro rfl; exact triangle_ratio

/-- (c) The square: r / R = √2/2. -/
theorem square_ratio : ratio 4 = √2 / 2 := by
  simp [ratio, cos_pi_div_four]

/-- (c) The square: (r / R)² = 1/2, the disc equals the annulus. -/
theorem square_ratio_sq : ratio 4 ^ 2 = 1 / 2 := by
  rw [square_ratio, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- (d) The pentagon: r / R = (1 + √5)/4, half the golden ratio. -/
theorem pentagon_ratio : ratio 5 = (1 + √5) / 4 := by
  simp [ratio, cos_pi_div_five]

/-- (e) The hexagon: r / R = √3/2. -/
theorem hexagon_ratio : ratio 6 = √3 / 2 := by
  simp [ratio, cos_pi_div_six]

/-- The side of the regular n-gon inscribed in a circle of radius 1. -/
noncomputable def side (n : ℕ) : ℝ := 2 * sin (π / n)

/-- (e) The hexagon: its side equals the radius. -/
theorem hexagon_side : side 6 = 1 := by
  simp [side, sin_pi_div_six]

/-- (f) The hexagon is the only polygon whose side equals the radius. -/
theorem hexagon_unique (n : ℕ) (hn : 3 ≤ n) : side n = 1 ↔ n = 6 := by
  constructor
  · intro h
    have hs : sin (π / n) = 1 / 2 := by simp [side] at h; linarith
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- n < 6: π/6 < π/n ≤ π/3 ≤ π/2, so sin(π/n) > 1/2
      have hn' : (n : ℝ) < 6 := by exact_mod_cast hlt
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : π / 6 < π / (n : ℝ) := by gcongr
      have h2 : π / (n : ℝ) ≤ π / 2 := by
        have : π / (n : ℝ) ≤ π / 3 := by gcongr
        linarith [pi_pos]
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h2 h1
      rw [sin_pi_div_six] at this; linarith
    · -- n > 6: π/n < π/6, so sin(π/n) < 1/2
      have hn' : (6 : ℝ) < n := by exact_mod_cast hgt
      have h1 : π / (n : ℝ) < π / 6 := by gcongr
      have h0 : -(π / 2) ≤ π / (n : ℝ) := by
        have : 0 ≤ π / (n : ℝ) := div_nonneg pi_pos.le hpos.le
        linarith [pi_pos]
      have := sin_lt_sin_of_lt_of_le_pi_div_two h0 (by linarith [pi_pos]) h1
      rw [sin_pi_div_six] at this; linarith
  · rintro rfl; exact hexagon_side

/-- (g) The ratios increase strictly with n and stay below 1. -/
theorem ratios_increase (n : ℕ) (hn : 2 ≤ n) : ratio n < ratio (n + 1) ∧ ratio (n + 1) < 1 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpos' : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 : π / ((n : ℝ) + 1) < π / (n : ℝ) := by gcongr
  have h0 : 0 ≤ π / ((n : ℝ) + 1) := div_nonneg pi_pos.le hpos'.le
  have h2 : π / (n : ℝ) ≤ π := by
    rw [div_le_iff₀ hpos]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [pi_pos]
  refine ⟨?_, ?_⟩
  · have := cos_lt_cos_of_nonneg_of_le_pi h0 h2 h1
    simpa [ratio, Nat.cast_add, Nat.cast_one] using this
  · have hp : 0 < π / ((n : ℝ) + 1) := div_pos pi_pos hpos'
    have hle : π / ((n : ℝ) + 1) ≤ π := by
      rw [div_le_iff₀ hpos']; nlinarith [pi_pos]
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hp
    simpa [ratio, Nat.cast_add, Nat.cast_one] using this

/-- (h) Six triangles and four squares close the turn. -/
theorem full_turns : 6 * 60 = 360 ∧ 4 * 90 = 360 ∧ 3 * 120 = 360 := by norm_num

/-- (i) The angle sum lands on the axis: in the triangle's unit it is 3 (n − 2); in degrees,
    180 (n − 2) is a multiple of 9. -/
theorem angle_sum_on_axis (n : ℕ) : 3 ∣ 3 * (n - 2) ∧ 9 ∣ 180 * (n - 2) :=
  ⟨dvd_mul_right 3 _, Dvd.dvd.mul_right (by norm_num) _⟩

/-- The digital root, with 9 kept as 9: the address on the circle of 9 (`Adresse.lean`). -/
def droot (n : ℕ) : ℕ := Bastos.ARC.Adresse.address 9 n

/-- (j) The closed forms turn on the axis; the 7 does not close in degrees; the nonagon's angles
    land on the pair of the centre, 4 and 5. -/
theorem closed_forms_on_axis :
    (3 ∣ 120 ∧ 3 ∣ 60) ∧ (3 ∣ 90) ∧ (3 ∣ 72 ∧ 3 ∣ 108) ∧ (3 ∣ 45 ∧ 3 ∣ 135) ∧
    ¬ (7 ∣ 360) ∧ (360 / 9 = 40 ∧ 180 - 40 = 140 ∧ droot 40 = 4 ∧ droot 140 = 5) := by
  decide

/-- The measures, gathered. -/
structure TheMeasures : Prop where
  triangle : ratio 3 = 1 / 2
  triangle_only : ∀ n : ℕ, 3 ≤ n → (ratio n = 1 / 2 ↔ n = 3)
  square : ratio 4 ^ 2 = 1 / 2
  pentagon : ratio 5 = (1 + √5) / 4
  hexagon : ratio 6 = √3 / 2
  hexagon_only : ∀ n : ℕ, 3 ≤ n → (side n = 1 ↔ n = 6)
  increasing : ∀ n : ℕ, 2 ≤ n → ratio n < ratio (n + 1) ∧ ratio (n + 1) < 1
  turns : 6 * 60 = 360 ∧ 4 * 90 = 360 ∧ 3 * 120 = 360

theorem the_measures : TheMeasures where
  triangle := triangle_ratio
  triangle_only := triangle_unique
  square := square_ratio_sq
  pentagon := pentagon_ratio
  hexagon := hexagon_ratio
  hexagon_only := hexagon_unique
  increasing := ratios_increase
  turns := full_turns

end Bastos.ARC.FigureMeasures

#print axioms Bastos.ARC.FigureMeasures.triangle_unique
#print axioms Bastos.ARC.FigureMeasures.square_ratio_sq
#print axioms Bastos.ARC.FigureMeasures.pentagon_ratio
#print axioms Bastos.ARC.FigureMeasures.hexagon_unique
#print axioms Bastos.ARC.FigureMeasures.ratios_increase
#print axioms Bastos.ARC.FigureMeasures.closed_forms_on_axis
#print axioms Bastos.ARC.FigureMeasures.the_measures
