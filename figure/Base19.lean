/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import Adresse

/-!
# The base 1-9, once and for all

The author (5 December 2026): « Base 10 does not exist. It is 1-9-1. »

Every whole number is written in one way, and only one, with the nine digits 1 to 9 and no 0:
n = d₀ + 9 d₁ + 9² d₂ + …, each dᵢ from 1 to 9. The 9 is kept as 9; it closes the turn and is
never written as 0. Ten is not a base: 10 = 1 + 9 × 1, one closed turn and the 1 that returns,
1-9-1. (ARC corpus, Volume 4, V4.9.4; dossier *Modulo* v2.1, 2.3.)

(a) `value_digits`: the writing gives the number back.
(b) `digits_valid`, `no_zero`: every digit is between 1 and 9; no 0 is ever written.
(c) `writing_unique`: two writings with digits 1 to 9 of the same number are the same writing.
(d) `base_one_nine`: every number has exactly one writing in 1 to 9.
(e) `ten_is_one_nine_one`: 10 is written 1, 1: one turn of 9 between two 1s. 9 is written 9,
    18 is written 9, 1, 81 is written 9, 8, and 2026 is written 1, 9, 6, 2 (lowest place first).
-/

namespace Bastos.ARC.Base19

/-- The address in the turn, from 1 to 9, the 9 kept as 9: found by subtraction alone
    (`Adresse.lean`; no modulo since 6 December 2026). -/
def addr (n : ℕ) : ℕ := Bastos.ARC.Adresse.address 9 n

/-- n = 9 × turns + address, the address from 1 to 9. -/
theorem addr_spec (n : ℕ) (hn : 0 < n) :
    n = 9 * Bastos.ARC.Adresse.turns 9 n + addr n ∧ 1 ≤ addr n ∧ addr n ≤ 9 :=
  ⟨Bastos.ARC.Adresse.helix 9 n, Bastos.ARC.Adresse.address_bounds 9 n (by omega) hn⟩

/-- The value of a writing, lowest place first. -/
def value : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 9 * value ds

/-- A writing in 1 to 9. -/
def Valid (ds : List ℕ) : Prop := ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 9

/-- The writing of n in 1 to 9: the address, then the turns written in turn. -/
def digits : ℕ → List ℕ
  | 0 => []
  | k + 1 => addr (k + 1) :: digits ((k + 1 - addr (k + 1)) / 9)
decreasing_by
  have h := addr_spec (k + 1) (by omega); omega

theorem addr_bounds (n : ℕ) (hn : 0 < n) : 1 ≤ addr n ∧ addr n ≤ 9 := (addr_spec n hn).2

/-- (a) The writing gives the number back. -/
theorem value_digits (n : ℕ) : value (digits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, value]
    | succ k =>
      have hs := addr_spec (k + 1) (by omega)
      have hlt : (k + 1 - addr (k + 1)) / 9 < k + 1 := by omega
      rw [digits, value, ih _ hlt]
      omega

/-- (b) Every digit is between 1 and 9. -/
theorem digits_valid (n : ℕ) : Valid (digits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, Valid]
    | succ k =>
      have hs := addr_spec (k + 1) (by omega)
      have hlt : (k + 1 - addr (k + 1)) / 9 < k + 1 := by omega
      rw [digits]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact addr_bounds _ (by omega)
      · exact ih _ hlt d hd

/-- (b) No 0 is ever written. -/
theorem no_zero (n : ℕ) : 0 ∉ digits n := fun h => by
  have := (digits_valid n) 0 h; omega

/-- (c) Two writings in 1 to 9 of the same number are the same writing. -/
theorem writing_unique : ∀ (ds es : List ℕ), Valid ds → Valid es → value ds = value es → ds = es
  | [], [], _, _, _ => rfl
  | [], e :: es, _, he, h => by
      have := he e (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, [], hd, _, h => by
      have := hd d (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, e :: es, hd, he, h => by
      have h1 := hd d (List.mem_cons_self ..)
      have h2 := he e (List.mem_cons_self ..)
      simp only [value] at h
      have hde : d = e := by omega
      have hv : value ds = value es := by omega
      rw [hde, writing_unique ds es (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) hv]

/-- (d) Every number has exactly one writing in 1 to 9. -/
theorem base_one_nine (n : ℕ) : ∃! ds : List ℕ, Valid ds ∧ value ds = n :=
  ⟨digits n, ⟨digits_valid n, value_digits n⟩, fun es ⟨hv, he⟩ =>
    writing_unique es (digits n) hv (digits_valid n) (by rw [he, value_digits])⟩

/-- The writing of n is the only valid writing of value n. -/
theorem digits_eq (n : ℕ) (ds : List ℕ) (hv : Valid ds) (h : value ds = n) : digits n = ds :=
  writing_unique _ _ (digits_valid n) hv (by rw [value_digits, h])

/-- (e) Ten is 1-9-1; the closure 9 stays 9. -/
theorem ten_is_one_nine_one :
    digits 10 = [1, 1] ∧ digits 9 = [9] ∧ digits 18 = [9, 1] ∧ digits 81 = [9, 8] ∧
    digits 2026 = [1, 9, 6, 2] := by
  refine ⟨digits_eq _ _ ?_ ?_, digits_eq _ _ ?_ ?_, digits_eq _ _ ?_ ?_, digits_eq _ _ ?_ ?_,
    digits_eq _ _ ?_ ?_⟩ <;>
  first
  | (intro d hd; simp at hd; omega)
  | simp [value]

end Bastos.ARC.Base19

#print axioms Bastos.ARC.Base19.value_digits
#print axioms Bastos.ARC.Base19.writing_unique
#print axioms Bastos.ARC.Base19.base_one_nine
#print axioms Bastos.ARC.Base19.no_zero
#print axioms Bastos.ARC.Base19.ten_is_one_nine_one
