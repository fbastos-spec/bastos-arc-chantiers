/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 7 · The law of the circle, for a circle of n steps

The author (5 December 2026): « They are entangled. No inverse, no tension. » « It is the law of
the circle of 9: 8 7 6 5 4 3 2 1 and 1 2 3 4 5 6 7 8; 2 4 6 8 1 3 5 7 and 7 5 3 1 8 6 4 2. The 9
does not exist without its 4.5, its central axis, its empty centre. »

On the circle of 9 the line of 9 − m is the line of m read backwards (Riemann, step 8,
`inverted_tables`). Here the same law is written for a circle of n steps, in any group: a point P
whose turn closes after n steps, n • P = 0.

(a) `inverse_reads_backwards`: the k-th step of the inverse is the (n − k)-th step of the point:
    k • (−P) = (n − k) • P. The line of the inverse is the line of the point read backwards.
(b) `nine_is_the_first_case`: on the circle of 9, k × (9 − m) and (9 − k) × m are the same place.
(c) `odd_circle_centre_empty`: on a circle with an odd number of steps, no step is its own
    inverse, except the closure: the centre is empty, like 4.5.
(d) `even_circle_centre_occupied`: on a circle with an even number of steps, the half-turn is its
    own inverse: the centre is occupied, by a point that closes in two steps.
(e) `enters_as_a_block`: a reading that keeps the law of addition (a group homomorphism, such as
    the reading of a curve modulo p) sends the k-th step of the point to the k-th step of its
    image, and the inverse to the inverse. The point never enters a count alone.
(f) `turn_divides_the_count`: in a finite group, the length of the turn of a point divides the
    count of the group. This is the receipt of the modulo: n_p divides N_p.
(g) `closed_turn_divides`: if the turn closes after n steps, its length divides n.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch7

variable {A : Type*} [AddCommGroup A]

/-- The steps of the inverse are the inverses of the steps. -/
theorem step_of_inverse (P : A) (k : ℕ) : k • (-P) = -(k • P) := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul, ih, neg_add]

/-- (a) The line of the inverse is the line of the point read backwards. -/
theorem inverse_reads_backwards (P : A) (n k : ℕ) (hk : k ≤ n) (hn : n • P = 0) :
    k • (-P) = (n - k) • P := by
  have h : (n - k) • P + k • P = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel hk, hn]
  rw [step_of_inverse]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- (b) The circle of 9 is the first case: k × (9 − m) and (9 − k) × m are the same place. -/
theorem nine_is_the_first_case : ∀ k m : ZMod 9, k * (9 - m) = (9 - k) * m := by decide

/-- An even number of steps of a point that is its own inverse closes. -/
theorem even_steps_close (Q : A) (h2 : Q + Q = 0) (j : ℕ) : (2 * j) • Q = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, add_nsmul, ih, two_nsmul, h2, add_zero]

/-- (c) On a circle with an odd number of steps, a step that is its own inverse is the closure:
    the centre is empty. -/
theorem odd_circle_centre_empty (Q : A) (j : ℕ) (h2 : Q + Q = 0) (hn : (2 * j + 1) • Q = 0) :
    Q = 0 := by
  rw [add_nsmul, even_steps_close Q h2 j, one_nsmul, zero_add] at hn
  exact hn

/-- (d) On a circle with an even number of steps, the half-turn is its own inverse:
    the centre is occupied. -/
theorem even_circle_centre_occupied (P : A) (m : ℕ) (hn : (2 * m) • P = 0) :
    m • P + m • P = 0 := by
  rw [← add_nsmul, ← two_mul]
  exact hn

/-- (e) A reading that keeps the law of addition takes the point with all its steps and its
    inverse: the point never enters a count alone. -/
theorem enters_as_a_block {B : Type*} [AddCommGroup B] (f : A →+ B) (P : A) (k : ℕ) :
    f (k • P) = k • f P ∧ f (-P) = -f P :=
  ⟨by simp, by simp⟩

/-- (f) The receipt of the modulo: in a finite count, the length of the turn divides the count. -/
theorem turn_divides_the_count (G : Type*) [AddGroup G] (x : G) :
    addOrderOf x ∣ Nat.card G :=
  addOrderOf_dvd_natCard x

/-- (g) If the turn closes after n steps, its length divides n. -/
theorem closed_turn_divides (P : A) (n : ℕ) (hn : n • P = 0) : addOrderOf P ∣ n :=
  addOrderOf_dvd_of_nsmul_eq_zero hn

end Bastos.ARC.Birch7

#print axioms Bastos.ARC.Birch7.step_of_inverse
#print axioms Bastos.ARC.Birch7.inverse_reads_backwards
#print axioms Bastos.ARC.Birch7.nine_is_the_first_case
#print axioms Bastos.ARC.Birch7.even_steps_close
#print axioms Bastos.ARC.Birch7.odd_circle_centre_empty
#print axioms Bastos.ARC.Birch7.even_circle_centre_occupied
#print axioms Bastos.ARC.Birch7.enters_as_a_block
#print axioms Bastos.ARC.Birch7.turn_divides_the_count
#print axioms Bastos.ARC.Birch7.closed_turn_divides
