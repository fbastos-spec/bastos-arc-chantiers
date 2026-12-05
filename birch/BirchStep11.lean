/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 11 · The count under the scrambling

The author (5 December 2026): « My arithmetic table, shifted by the non-closure. We remove the
9. The centre is shifted. It is a scrambling. » « The modulo does not close the circle. It
creates the shift of rank, and that shift is the curve. »

Step 10 says it for the table of 9. Here it is said for a point that turns (a circle that
never closes) read by any reading that keeps the law of addition and gives finitely many
labels, such as the reading of a curve modulo p. Write n for the number of steps after which
the label of the point comes back.

(a) `label_returns_point_does_not`: after n steps the label is back at the start; the point
    is not. Aligned, not closed.
(b) `same_label_turns_apart`: the steps k and k + n × t have the same label, and they are
    different points, for every t > 0. The reading forgets t, the turns.
(c) `labels_divide_the_count`: n divides the count of the labels (step 7).
(d) `inverse_same_alignment`: the inverse aligns after the same n steps.
Nothing is assumed beyond what each statement says.

What is not here: the law « one per turn » of step 8 for the product of the counts.
-/

namespace Bastos.ARC.Birch11

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

/-- (a) After n steps the label is back; the point is not. -/
theorem label_returns_point_does_not [Finite G] (f : A →+ G) (P : A) (hP : addOrderOf P = 0) :
    0 < addOrderOf (f P) ∧ f (addOrderOf (f P) • P) = 0 ∧ addOrderOf (f P) • P ≠ 0 := by
  have hpos : 0 < addOrderOf (f P) := (isOfFinAddOrder_of_finite (f P)).addOrderOf_pos
  refine ⟨hpos, ?_, ?_⟩
  · rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero (f P)
  · exact (addOrderOf_eq_zero_iff'.mp hP) _ hpos

/-- (b) Same label, t turns apart: the reading forgets the turns. -/
theorem same_label_turns_apart [Finite G] (f : A →+ G) (P : A) (hP : addOrderOf P = 0)
    (k t : ℕ) (ht : 0 < t) :
    f ((k + addOrderOf (f P) * t) • P) = f (k • P) ∧
      (k + addOrderOf (f P) * t) • P ≠ k • P := by
  have hpos : 0 < addOrderOf (f P) := (isOfFinAddOrder_of_finite (f P)).addOrderOf_pos
  constructor
  · have h0 : (addOrderOf (f P) * t) • f P = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _)
    rw [map_nsmul, map_nsmul, add_nsmul, h0, add_zero]
  · intro h
    rw [add_nsmul] at h
    have h1 : (addOrderOf (f P) * t) • P = 0 :=
      add_left_cancel (h.trans (add_zero _).symm)
    exact (addOrderOf_eq_zero_iff'.mp hP) _ (Nat.mul_pos hpos ht) h1

/-- (c) The number of steps of the alignment divides the count of the labels. -/
theorem labels_divide_the_count (f : A →+ G) (P : A) : addOrderOf (f P) ∣ Nat.card G :=
  addOrderOf_dvd_natCard (f P)

/-- (d) The inverse aligns after the same number of steps. -/
theorem inverse_same_alignment (f : A →+ G) (P : A) :
    addOrderOf (f (-P)) = addOrderOf (f P) := by
  rw [map_neg]
  exact addOrderOf_neg (f P)

end Bastos.ARC.Birch11
