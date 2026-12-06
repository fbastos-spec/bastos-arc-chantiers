/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import LeurModulo

/-!
# Navier–Stokes, step 1 · Their periodic box is the residue written in space

The prize statement poses the fluid in the whole space or in a periodic box (the torus): in
both there is no wall. This step reads the periodic box on one axis, counted in whole steps.
A position is `n = L × turns + address`, the address from 1 to `L`, the end of the box kept as
`L`. Their box declares a position and the same position one box further to be one point.
Their writing appears only in the statements marked "they write". The file imports no Mathlib.

(a) `one_box_further`: one box further, the address is the same and the count of turns is one
    more. The two positions are two positions.
(b) `their_box_declares_them_one`: they write the same label for both.
(c) `a_field_on_their_box_cannot_tell`: any quantity read on their label takes the same value
    at both positions, whatever the quantity.
(d) `the_displacement_is_lost`: a particle carried one box further has moved by `L`; on their
    labels it has moved by nothing.
(e) `the_end_of_the_box_is_written_zero`: the last place of the box has the address `L`; they
    write 0, and glue it to the first place of the next box.
(f) `one_term_does_not_give_the_relation`: the difference between two speeds is not fixed by
    one of them: for the same first speed, two second speeds give two differences.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Navier1

open Bastos.ARC.Adresse Bastos.ARC.LeurModulo

/-- (a) One box further: same address, one turn more. -/
theorem one_box_further (L n : Nat) (hL : 0 < L) (hn : 0 < n) :
    address L (n + L) = address L n ∧ turns L (n + L) = turns L n + 1 := by
  have hb := address_bounds L n hL hn
  have hx := helix L n
  have e : n + L = L * (turns L n + 1) + address L n := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  constructor
  · rw [e]; exact address_of L (turns L n + 1) (address L n) hb
  · rw [e]; exact turns_of L (turns L n + 1) (address L n) hb

/-- (b) They write one label for the two positions. -/
theorem their_box_declares_them_one (L n : Nat) : (n + L) % L = n % L := by
  simp

/-- (c) Whatever is read on their label takes the same value at both positions. -/
theorem a_field_on_their_box_cannot_tell {α : Type} (f : Nat → α) (L n : Nat) :
    f ((n + L) % L) = f (n % L) := by
  rw [their_box_declares_them_one]

/-- (d) Carried one box further: moved by `L`; on their labels, by nothing. -/
theorem the_displacement_is_lost (L n : Nat) :
    (n + L) - n = L ∧ (n + L) % L - n % L = 0 := by
  constructor
  · omega
  · rw [their_box_declares_them_one]; omega

/-- (e) The end of the box has the address `L`; they write 0 and glue it to the next place. -/
theorem the_end_of_the_box_is_written_zero (L : Nat) (hL : 0 < L) :
    address L L = L ∧ L % L = 0 ∧ address L (L + 1) = address L 1 := by
  refine ⟨?_, Nat.mod_self L, (one_box_further L 1 hL (by decide)).1 ▸ ?_⟩
  · have := address_of L 0 L ⟨hL, Nat.le_refl L⟩
    simpa using this
  · rw [Nat.add_comm]

/-- (f) One speed does not give the difference of two. -/
theorem one_term_does_not_give_the_relation (u : Nat) (hu : 0 < u) :
    ∃ s s' : Nat, u - s ≠ u - s' :=
  ⟨0, 1, by omega⟩

#print axioms one_box_further
#print axioms a_field_on_their_box_cannot_tell
#print axioms the_end_of_the_box_is_written_zero

end Bastos.ARC.Navier1
