/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import LeurModulo

/-!
# The walk · three computations, with the 9 and without it

Their writing (`n % 9`, the 9 written 0) is walked step by step next to the address (the 9 kept).
With `LeurModulo.lean`, this is the only file where their modulo appears, as the object that is
criticised.

(a) `the_walk`: stepping by one from 1, the address reads 1, 2, …, 8, 9, 1; their writing reads
    1, 2, …, 8, 0, 1.
(b) `after_eight`: on every turn, the step after the address 8 has the address 9; they write 0.
(c) `zero_is_not_a_step`: no number reached by stepping from 1 has the address 0. Their 0 is
    not one of the steps: without it, their marks are 1 to 8, and the step after 8 is none of
    them.
(d) `the_pairs`: 1 + 8, 2 + 7, 3 + 6, 4 + 5 have the address 9, the closure; they write 0.
(e) `the_axis`: 3 × 3, 3 × 6, 6 × 6 have the address 9; they write 0, although neither factor
    is 0 in their writing.
(f) `the_closure_absorbs`: for every a from 1 on, 9 × a has the address 9; they write 0.
(g) `zero_and_nine_are_two_numbers`: 0 is not 9, and they are written the same.
(h) `solutions_on_the_circles`: on the curve y² = x³ − 36x read on the circles of 5, 7, 11 and
    13 (x and y from 1 to p, the equation written y² + 36x and x³ with the same address), the
    number of solutions is 7, 7, 11 and 19. The count N they attach to each circle is 8, 8, 12
    and 20: one more each time. That one is their point at infinity, their zero
    (cited; its place in Mathlib's definition is step 23).
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.LaMarche

open Bastos.ARC.Adresse

/-- (a) The walk from 1 to 10, read both ways. -/
theorem the_walk :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (address 9) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 1] ∧
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (· % 9) = [1, 2, 3, 4, 5, 6, 7, 8, 0, 1] := by
  decide

/-- (b) On every turn, after the address 8 comes the address 9; they write 0. -/
theorem after_eight (k : Nat) :
    address 9 (9 * k + 8) = 8 ∧ address 9 (9 * k + 8 + 1) = 9 ∧ (9 * k + 8 + 1) % 9 = 0 := by
  refine ⟨address_of 9 k 8 (by decide), ?_, by omega⟩
  have e : 9 * k + 8 + 1 = 9 * k + 9 := by omega
  rw [e]; exact address_of 9 k 9 (by decide)

/-- (c) Their 0 is not one of the steps. -/
theorem zero_is_not_a_step :
    (∀ n : Nat, 0 < n → address 9 n ≠ 0) ∧ (8 + 1) % 9 = 0 ∧ ¬ (1 ≤ (8 + 1) % 9) :=
  ⟨fun n hn => never_zero 9 n (by decide) hn, by decide, by decide⟩

/-- (d) Each pair closes on 9; they write 0. -/
theorem the_pairs :
    (address 9 (1 + 8) = 9 ∧ address 9 (2 + 7) = 9 ∧ address 9 (3 + 6) = 9 ∧
      address 9 (4 + 5) = 9) ∧
    ((1 + 8) % 9 = 0 ∧ (2 + 7) % 9 = 0 ∧ (3 + 6) % 9 = 0 ∧ (4 + 5) % 9 = 0) := by
  decide

/-- (e) The axis closes on itself; they write 0, from two factors that are not 0. -/
theorem the_axis :
    (address 9 (3 * 3) = 9 ∧ address 9 (3 * 6) = 9 ∧ address 9 (6 * 6) = 9) ∧
    ((3 * 3) % 9 = 0 ∧ (3 * 6) % 9 = 0 ∧ (6 * 6) % 9 = 0) ∧ (3 % 9 ≠ 0 ∧ 6 % 9 ≠ 0) := by
  decide

/-- (f) The closure absorbs and stays the closure; they write 0. -/
theorem the_closure_absorbs (a : Nat) (ha : 0 < a) :
    address 9 (9 * a) = 9 ∧ (9 * a) % 9 = 0 := by
  refine ⟨?_, Nat.mul_mod_right 9 a⟩
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have e : 9 * (k + 1) = 9 * k + 9 := by omega
  rw [e]; exact address_of 9 k 9 (by decide)

/-- (g) 0 and 9 are two numbers, written the same. -/
theorem zero_and_nine_are_two_numbers : (0 : Nat) ≠ 9 ∧ 0 % 9 = 9 % 9 := by decide

/-- The solutions of y² + 36x = x³ read on the circle of p, x and y from 1 to p. -/
def solutions (p : Nat) : Nat :=
  ((List.range p).map (· + 1)).foldl
    (fun acc x => acc + (((List.range p).map (· + 1)).filter
      (fun y => address p (y * y + 36 * x) = address p (x ^ 3))).length) 0

/-- (h) Solutions on the circles of 5, 7, 11 and 13. -/
theorem solutions_on_the_circles :
    solutions 5 = 7 ∧ solutions 7 = 7 ∧ solutions 11 = 11 ∧ solutions 13 = 19 := by
  decide

end Bastos.ARC.LaMarche

#print axioms Bastos.ARC.LaMarche.the_walk
#print axioms Bastos.ARC.LaMarche.after_eight
#print axioms Bastos.ARC.LaMarche.zero_is_not_a_step
#print axioms Bastos.ARC.LaMarche.the_pairs
#print axioms Bastos.ARC.LaMarche.the_axis
#print axioms Bastos.ARC.LaMarche.the_closure_absorbs
#print axioms Bastos.ARC.LaMarche.zero_and_nine_are_two_numbers
#print axioms Bastos.ARC.LaMarche.solutions_on_the_circles
