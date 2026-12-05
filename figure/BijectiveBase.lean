/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Bijective base-b numeration: every number written with the digits 1 to b, without 0

For every base b ≥ 1, every natural number has exactly one writing n = d₀ + b d₁ + b² d₂ + …
with every digit dᵢ between 1 and b. No digit 0 is used; the last digit b closes the turn and is
kept as b. This is the classical bijective (or zeroless) numeration (Foster, 1947; Smullyan, 1961);
Mathlib's `Nat.digits` uses the digits 0 to b − 1 instead. The case b = 9 is the base 1-9 of the
ARC corpus (`Bastos.ARC.Base19`), where 10 = 1 + 9 × 1 is written 1, 1.

The construction follows Euclid, *Elements* VII.1–2: when b measures n, the last digit is b;
no zero is written. (Added 5 December 2026.)

* `BijectiveBase.value_digits`: the writing gives the number back.
* `BijectiveBase.digits_valid`: every digit lies between 1 and b.
* `BijectiveBase.writing_unique`: two writings with digits 1 to b of the same number coincide.
* `BijectiveBase.exists_unique_writing`: existence and uniqueness.
-/

namespace Bastos.ARC.BijectiveBase

variable {b : ℕ}

/-- The last digit, from 1 to b: when b measures n, the digit is b, never 0. -/
def lastDigit (b n : ℕ) : ℕ := if n % b = 0 then b else n % b

/-- The value of a writing in base b, lowest place first. -/
def value (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + b * value b ds

/-- A writing with digits 1 to b. -/
def Valid (b : ℕ) (ds : List ℕ) : Prop := ∀ d ∈ ds, 1 ≤ d ∧ d ≤ b

theorem lastDigit_bounds (hb : 1 ≤ b) (n : ℕ) : 1 ≤ lastDigit b n ∧ lastDigit b n ≤ b := by
  unfold lastDigit
  split_ifs with h
  · exact ⟨hb, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h, (Nat.mod_lt n (by omega)).le⟩

theorem step_lt (hb : 1 ≤ b) (k : ℕ) : (k + 1 - lastDigit b (k + 1)) / b < k + 1 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (by have := (lastDigit_bounds hb (k + 1)).1; omega)

theorem step_eq (hb : 1 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    lastDigit b n + b * ((n - lastDigit b n) / b) = n := by
  have hdm := Nat.div_add_mod n b
  unfold lastDigit
  split_ifs with h
  · rw [h, add_zero] at hdm
    have hq : 1 ≤ n / b := by
      rcases Nat.eq_zero_or_pos (n / b) with h0 | h0
      · rw [h0, mul_zero] at hdm; omega
      · exact h0
    have : n - b = b * (n / b - 1) := by
      rw [Nat.mul_sub, mul_one]; omega
    rw [this, Nat.mul_div_cancel_left _ (by omega), Nat.mul_sub, mul_one]
    have : b ≤ b * (n / b) := Nat.le_mul_of_pos_right _ hq
    omega
  · have : n - n % b = b * (n / b) := by omega
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
    omega

/-- The writing of n with digits 1 to b. -/
def digits (b : ℕ) (hb : 1 ≤ b) : ℕ → List ℕ
  | 0 => []
  | k + 1 => lastDigit b (k + 1) :: digits b hb ((k + 1 - lastDigit b (k + 1)) / b)
decreasing_by exact step_lt hb k

/-- The writing gives the number back. -/
theorem value_digits (hb : 1 ≤ b) (n : ℕ) : value b (digits b hb n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, value]
    | succ k =>
      rw [digits, value, ih _ (step_lt hb k)]
      exact step_eq hb (k + 1) (by omega)

/-- Every digit lies between 1 and b. -/
theorem digits_valid (hb : 1 ≤ b) (n : ℕ) : Valid b (digits b hb n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [digits, Valid]
    | succ k =>
      rw [digits]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact lastDigit_bounds hb _
      · exact ih _ (step_lt hb k) d hd

/-- Two writings with digits 1 to b of the same number coincide. -/
theorem writing_unique (hb : 1 ≤ b) :
    ∀ (ds es : List ℕ), Valid b ds → Valid b es → value b ds = value b es → ds = es
  | [], [], _, _, _ => rfl
  | [], e :: es, _, he, h => by
      have := he e (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, [], hd, _, h => by
      have := hd d (List.mem_cons_self ..); simp [value] at h; omega
  | d :: ds, e :: es, hd, he, h => by
      have h1 := hd d (List.mem_cons_self ..)
      have h2 := he e (List.mem_cons_self ..)
      simp only [value] at h
      have key : value b ds = value b es := by
        rcases lt_trichotomy (value b ds) (value b es) with hlt | heq | hgt
        · have : b * value b ds + b ≤ b * value b es := by
            have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt); rw [Nat.mul_succ] at this; exact this
          omega
        · exact heq
        · have : b * value b es + b ≤ b * value b ds := by
            have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hgt); rw [Nat.mul_succ] at this; exact this
          omega
      have hde : d = e := by rw [key] at h; omega
      rw [hde, writing_unique hb ds es (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) key]

/-- Existence and uniqueness of the writing with digits 1 to b. -/
theorem exists_unique_writing (hb : 1 ≤ b) (n : ℕ) : ∃! ds : List ℕ, Valid b ds ∧ value b ds = n :=
  ⟨digits b hb n, ⟨digits_valid hb n, value_digits hb n⟩, fun es ⟨hv, he⟩ =>
    writing_unique hb es (digits b hb n) hv (digits_valid hb n) (by rw [he, value_digits])⟩

end Bastos.ARC.BijectiveBase

#print axioms Bastos.ARC.BijectiveBase.value_digits
#print axioms Bastos.ARC.BijectiveBase.writing_unique
#print axioms Bastos.ARC.BijectiveBase.exists_unique_writing
