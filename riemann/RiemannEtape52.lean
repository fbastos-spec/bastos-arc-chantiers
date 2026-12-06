/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import LeurModulo

/-!
# Step 52 · The axis is the address 6, not their 0

Steps 40 to 47 were written in their writing: the axis of the turn of six was recognised by
`n % 6 = 0`, the 6 written 0. This step sets the four families on the address, the 6 kept as 6,
with no modulo in the definitions, and proves that the earlier statements speak of the same
places. Their writing appears only in the statements marked "they write", as the object that is
compared. The file imports no Mathlib.

(a) `the_walk_of_six`: stepping by one from 1, the address reads 1, 2, 3, 4, 5, 6, 1; they write
    1, 2, 3, 4, 5, 0, 1. The only step that differs is the sixth.
(b) `the_axis_is_kept`: on every turn, the step after the address 5 has the address 6; they
    write 0.
(c) `zero_is_not_a_place`: no number counted from 1 has the address 0 on the turn of six.
(d) `the_axis_is_what_they_write_zero`: for every n from 1 on, n is on the axis (address 6)
    exactly when they write `n % 6 = 0`. The axis of step 40 (`r = 0`) and the weight of steps
    41 and 42 (`n % 6 = 0`) are therefore statements about the address 6.
(e) `four_families`: every number from 1 on is in exactly one of the four families.
(f) `one_turn_two_two_one_one`: on every turn, the six steps fall rails, two, three, two,
    rails, axis: 2, 2, 1, 1.
(g) `the_pairs_close_on_the_axis`: 1 + 5, 2 + 4 and 3 + 3 have the address 6; they write 0.
(h) `the_turns_differ_on_the_axis`: 12 is one turn and the address 6; they write two turns and 0.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Riemann52

open Bastos.ARC.Adresse Bastos.ARC.LeurModulo

/-- The rails: addresses 1 and 5 of the turn of six. -/
def onRails (n : Nat) : Prop := address 6 n = 1 ∨ address 6 n = 5
/-- The family of 2: addresses 2 and 4. -/
def inFamilyOfTwo (n : Nat) : Prop := address 6 n = 2 ∨ address 6 n = 4
/-- The family of 3: address 3. -/
def inFamilyOfThree (n : Nat) : Prop := address 6 n = 3
/-- The axis: address 6, the closure of the turn, kept as 6. -/
def onAxis (n : Nat) : Prop := address 6 n = 6

/-- (a) The walk from 1 to 7, read both ways. -/
theorem the_walk_of_six :
    [1, 2, 3, 4, 5, 6, 7].map (address 6) = [1, 2, 3, 4, 5, 6, 1] ∧
    [1, 2, 3, 4, 5, 6, 7].map (· % 6) = [1, 2, 3, 4, 5, 0, 1] := by
  decide

/-- (b) On every turn, after the address 5 comes the address 6; they write 0. -/
theorem the_axis_is_kept (k : Nat) :
    address 6 (6 * k + 5) = 5 ∧ address 6 (6 * k + 5 + 1) = 6 ∧ (6 * k + 5 + 1) % 6 = 0 := by
  refine ⟨address_of 6 k 5 (by decide), ?_, by omega⟩
  have e : 6 * k + 5 + 1 = 6 * k + 6 := by omega
  rw [e]; exact address_of 6 k 6 (by decide)

/-- (c) No number counted from 1 has the address 0. -/
theorem zero_is_not_a_place (n : Nat) (hn : 0 < n) : address 6 n ≠ 0 :=
  never_zero 6 n (by decide) hn

/-- (d) The axis is exactly what they write 0. -/
theorem the_axis_is_what_they_write_zero (n : Nat) (hn : 0 < n) : onAxis n ↔ n % 6 = 0 := by
  unfold onAxis
  constructor
  · intro h
    exact (the_closure_is_moved 6 n (by decide) hn h).1
  · intro h
    by_cases hc : address 6 n = 6
    · exact hc
    · have hs := (same_away_from_the_closure 6 n (by decide) hn hc).1
      have hb := address_bounds 6 n (by decide) hn
      omega

/-- (e) Every number from 1 on is in exactly one family. -/
theorem four_families (n : Nat) (hn : 0 < n) :
    (onRails n ∨ inFamilyOfTwo n ∨ inFamilyOfThree n ∨ onAxis n) ∧
    ¬ (onRails n ∧ inFamilyOfTwo n) ∧ ¬ (onRails n ∧ inFamilyOfThree n) ∧
    ¬ (onRails n ∧ onAxis n) ∧ ¬ (inFamilyOfTwo n ∧ inFamilyOfThree n) ∧
    ¬ (inFamilyOfTwo n ∧ onAxis n) ∧ ¬ (inFamilyOfThree n ∧ onAxis n) := by
  have hb := address_bounds 6 n (by decide) hn
  unfold onRails inFamilyOfTwo inFamilyOfThree onAxis
  omega

/-- (f) One turn: rails, two, three, two, rails, axis. -/
theorem one_turn_two_two_one_one (k : Nat) :
    onRails (6 * k + 1) ∧ inFamilyOfTwo (6 * k + 2) ∧ inFamilyOfThree (6 * k + 3) ∧
    inFamilyOfTwo (6 * k + 4) ∧ onRails (6 * k + 5) ∧ onAxis (6 * k + 6) := by
  unfold onRails inFamilyOfTwo inFamilyOfThree onAxis
  rw [address_of 6 k 1 (by decide), address_of 6 k 2 (by decide), address_of 6 k 3 (by decide),
    address_of 6 k 4 (by decide), address_of 6 k 5 (by decide), address_of 6 k 6 (by decide)]
  decide

/-- (g) The pairs close on the axis; they write 0. -/
theorem the_pairs_close_on_the_axis :
    (address 6 (1 + 5) = 6 ∧ address 6 (2 + 4) = 6 ∧ address 6 (3 + 3) = 6) ∧
    ((1 + 5) % 6 = 0 ∧ (2 + 4) % 6 = 0 ∧ (3 + 3) % 6 = 0) := by
  decide

/-- (h) On the axis the count of turns differs: 12 is one turn and the address 6. -/
theorem the_turns_differ_on_the_axis :
    (turns 6 12 = 1 ∧ address 6 12 = 6) ∧ (12 / 6 = 2 ∧ 12 % 6 = 0) := by
  decide

#print axioms the_axis_is_what_they_write_zero
#print axioms four_families
#print axioms one_turn_two_two_one_one

end Bastos.ARC.Riemann52
