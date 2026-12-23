/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
P vs NP, step 1 (20 December 2026): a root has two faces.
A circle of 16 steps. Squaring is doubling the address (the pair walks two steps when
the position walks one: The Fundamental Figure, 4.7 quinquies). The turns are kept:
a number is (turns, address), 16 × turns + address.
Lean alone, no Mathlib, no tactic of proof by contradiction. No statement on the cost of a computation is made here.
-/
namespace Bastos.ARC.Pnp1

/-- (a) Climbing is a single gesture, and it confuses nothing as long as the turns are kept. -/
theorem doubling_keeps_everything (a b : Nat) (h : 2 * a = 2 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (by decide) h

/-- (b) A position and its opposite (eight steps further) have the same square, up to one turn:
    a root has two faces, and it is the turn that tells them apart. -/
theorem a_root_has_two_faces (k : Nat) : 2 * (k + 8) = 2 * k + 16 * 1 := by
  rw [Nat.mul_add]

/-- (c) 1/16 and 9/16 are opposite; their squares, 1/8 and 9/8, are the same direction one turn apart. -/
theorem one_eighth_and_nine_eighths_again : 9 = 1 + 8 ∧ 2 * 9 = 2 * 1 + 16 ∧ 2 * 1 = 2 := by decide

/-- (d) After n climbs, 2^n positions have the same address: they differ only by the turns.
    For every step c and every j, the position k + j × c climbs onto that of k, plus j times (2^n × c). -/
theorem after_n_squarings (n k j c : Nat) :
    2 ^ n * (k + j * c) = 2 ^ n * k + j * (2 ^ n * c) := by
  rw [Nat.mul_add, Nat.mul_left_comm]

/-- (e) The bits put out by the fold are the writing of the count of turns (Volume 5, [8.4]).
    Addresses run from 1 to 16; 16 is the closure and stays 16, never 0.
    If 2^n × x = 16 × w + r with r from 1 to 16, doubling gives 16 × (2w) + 2r as long as 2r
    does not exceed the closure, and 16 × (2w + 1) + (2r − 16) as soon as it does.
    In both cases the new address is again from 1 to 16.
    (Correction of 20 December 2026: the first writing recorded a turn at equality already
    and a zero address. First rule of the corpus: never 0.) -/
theorem the_bits_are_the_turns (w r : Nat) (h1 : 1 ≤ r) (h16 : r ≤ 16) :
    (2 * r ≤ 16 ∧ 1 ≤ 2 * r ∧ 2 * (16 * w + r) = 16 * (2 * w) + 2 * r) ∨
    (16 < 2 * r ∧ 1 ≤ 2 * r - 16 ∧ 2 * r - 16 ≤ 16 ∧
      2 * (16 * w + r) = 16 * (2 * w + 1) + (2 * r - 16)) := by
  cases Nat.lt_or_ge 16 (2 * r) with
  | inr h =>
    exact Or.inl ⟨h, Nat.le_trans h1 (Nat.le_mul_of_pos_left r (by decide)),
      by rw [Nat.mul_add, Nat.mul_left_comm]⟩
  | inl h =>
    refine Or.inr ⟨h, Nat.sub_pos_of_lt h, ?_, ?_⟩
    · exact Nat.sub_le_of_le_add (Nat.mul_le_mul_left 2 h16)
    · rw [Nat.mul_add 2, Nat.mul_left_comm, Nat.mul_add 16, Nat.mul_one, Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt h)]

/-- (e bis) At the closure itself: the double of 8 is 16, and 16 stays 16. No turn is written. -/
theorem the_closure_stays_the_closure (w : Nat) : 2 * (16 * w + 8) = 16 * (2 * w) + 16 := by
  rw [Nat.mul_add, Nat.mul_left_comm]

/-- (f) With the count of turns in hand, the way down is a single gesture and has one answer. -/
theorem with_the_turns_the_way_back_is_unique (n x y : Nat) (h : 2 ^ n * x = 2 ^ n * y) : x = y :=
  Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h

end Bastos.ARC.Pnp1
#print axioms Bastos.ARC.Pnp1.doubling_keeps_everything
#print axioms Bastos.ARC.Pnp1.a_root_has_two_faces
#print axioms Bastos.ARC.Pnp1.one_eighth_and_nine_eighths_again
#print axioms Bastos.ARC.Pnp1.after_n_squarings
#print axioms Bastos.ARC.Pnp1.the_bits_are_the_turns
#print axioms Bastos.ARC.Pnp1.the_closure_stays_the_closure
#print axioms Bastos.ARC.Pnp1.with_the_turns_the_way_back_is_unique
