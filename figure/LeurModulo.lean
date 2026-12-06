/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Their modulo, named and measured against the address

The corpus does not use the modulo (`Adresse.lean` is written without it). This file is, with
`LaMarche.lean`, the only place where it appears, under their name, as the object that is
criticised. It states exactly
what their two operations, `n % b` and `n / b`, do to the two coordinates of a number.

Write n = b × turns + address, the address from 1 to b, the closure b kept as b.

(a) `their_remainder`: their `n % b` is the address, except when the address is the closure:
    there they write 0.
(b) `their_quotient`: their `n / b` is the number of turns, except when the address is the
    closure: there they count one turn more.
(c) `the_closure_is_moved`: so, at the closure, the b is taken out of the address and counted
    as a turn, and 0 is written in its place. Everywhere else the two writings agree.
(d) `nine_written_zero`: for 9, 18 and 81 they write 0; the address is 9.
(e) `zero_hides_the_closure`: from their `n % 9` alone, the 9 and the 18 cannot be told apart,
    and neither can be told apart from « nothing »: all three are written 0. The address and
    the turns tell them apart.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.LeurModulo

open Bastos.ARC.Adresse

/-- (a) Their remainder is the address, with the closure written 0. -/
theorem their_remainder (b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    n % b = if address b n = b then 0 else address b n := by
  have hx := helix b n
  have hbd := address_bounds b n hb hn
  by_cases h : address b n = b
  · rw [if_pos h]
    rw [h] at hx
    have e : n = b * (turns b n + 1) := by rw [Nat.mul_succ]; exact hx
    rw [e]
    exact Nat.mul_mod_right b _
  · rw [if_neg h]
    have hlt : address b n < b := by omega
    have e : n % b = (b * turns b n + address b n) % b := by rw [← hx]
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- (b) Their quotient is the turns, with one turn more at the closure. -/
theorem their_quotient (b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    n / b = if address b n = b then turns b n + 1 else turns b n := by
  have hx := helix b n
  have hbd := address_bounds b n hb hn
  by_cases h : address b n = b
  · rw [if_pos h]
    rw [h] at hx
    have e : n = b * (turns b n + 1) := by rw [Nat.mul_succ]; exact hx
    have e2 : n / b = (b * (turns b n + 1)) / b := by rw [← e]
    rw [e2]
    exact Nat.mul_div_cancel_left _ hb
  · rw [if_neg h]
    have hlt : address b n < b := by omega
    have e : n / b = (b * turns b n + address b n) / b := by rw [← hx]
    rw [e, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt]
    rfl

/-- (c) At the closure, the b leaves the address, is counted as a turn, and 0 is written. -/
theorem the_closure_is_moved (b n : Nat) (hb : 0 < b) (hn : 0 < n) (h : address b n = b) :
    n % b = 0 ∧ n / b = turns b n + 1 := by
  refine ⟨?_, ?_⟩
  · rw [their_remainder b n hb hn, if_pos h]
  · rw [their_quotient b n hb hn, if_pos h]

/-- (c) Away from the closure, the two writings agree. -/
theorem same_away_from_the_closure (b n : Nat) (hb : 0 < b) (hn : 0 < n) (h : address b n ≠ b) :
    n % b = address b n ∧ n / b = turns b n := by
  refine ⟨?_, ?_⟩
  · rw [their_remainder b n hb hn, if_neg h]
  · rw [their_quotient b n hb hn, if_neg h]

/-- (d) For 9, 18 and 81 they write 0; the address is 9. -/
theorem nine_written_zero :
    (9 % 9 = 0 ∧ 18 % 9 = 0 ∧ 81 % 9 = 0) ∧ (addr 9 = 9 ∧ addr 18 = 9 ∧ addr 81 = 9) :=
  ⟨by decide, closure_kept.1, closure_kept.2.1, closure_kept.2.2.1⟩

/-- (e) Their 0 hides the closure: 0, 9 and 18 have the same remainder; the 9 and the 18 have
    the address 9 and different turns. -/
theorem zero_hides_the_closure :
    (0 % 9 = 9 % 9 ∧ 9 % 9 = 18 % 9) ∧ (addr 9 = 9 ∧ addr 18 = 9 ∧ tours 9 ≠ tours 18) := by
  refine ⟨by decide, closure_kept.1, closure_kept.2.1, ?_⟩
  have h9 : tours 9 = 0 := turns_of 9 0 9 (by omega)
  have h18 : tours 18 = 1 := turns_of 9 1 9 (by omega)
  omega

end Bastos.ARC.LeurModulo

#print axioms Bastos.ARC.LeurModulo.their_remainder
#print axioms Bastos.ARC.LeurModulo.their_quotient
#print axioms Bastos.ARC.LeurModulo.the_closure_is_moved
#print axioms Bastos.ARC.LeurModulo.same_away_from_the_closure
#print axioms Bastos.ARC.LeurModulo.nine_written_zero
#print axioms Bastos.ARC.LeurModulo.zero_hides_the_closure
