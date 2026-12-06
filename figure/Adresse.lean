/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# The address and the turns, without the modulo

The author (6 December 2026): « No modulo. We never need the modulo, never, for anything, except
to hide; and I have nothing to hide, everything to share. »

This file is the root of the corpus in Lean. It imports nothing: no Mathlib, no modulo, no
division, no 0 written in place of a closure. The address is found by the gesture of Euclid
(*Elements*, VII.1 and VII.2): take the closure away as long as more than the closure remains.
What is left is the address, from 1 to the closure, the closure kept as itself. The number of
times the closure was taken away is the number of turns.

For the closure 9: n = 9 × turns + address, the address from 1 to 9, the 9 kept as 9.

(a) `address`, `turns`: the two coordinates, for any closure b, by subtraction alone.
(b) `helix`: every number is b × turns + address.
(c) `address_bounds`: for a number n ≥ 1 and a closure b ≥ 1, the address is from 1 to b.
    It is never 0.
(d) `helix_unique`: two writings b × k + a with a from 1 to b of the same number are the same
    writing: same turns, same address.
(e) `address_of`, `turns_of`: the address of b × k + a is a, and its turns are k.
(f) `closure_kept`: the address of the closure is the closure: the address of 9 is 9, of 18 is 9,
    of 81 is 9; and ten is one turn and the address 1 (1-9-1).
(g) `computed`: the two coordinates are computed by the gesture itself, step by step: 28 on the
    circle of 8 is three turns and the address 4; 140 on the circle of 9 has the address 5.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Adresse

/-- The gesture, counted: at most `f` subtractions of the closure b. -/
def go (b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | f + 1, n => if b < n then go b f (n - b) else n

/-- The number of subtractions made. -/
def goT (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if b < n then goT b f (n - b) + 1 else 0

/-- (a) The address: take the closure b away as long as more than b remains. -/
def address (b n : Nat) : Nat := go b n n

/-- (a) The turns: the number of times the closure was taken away. -/
def turns (b n : Nat) : Nat := goT b n n

theorem go_spec (b : Nat) (hb : 0 < b) : ∀ (f n : Nat), n ≤ f →
    n = b * goT b f n + go b f n ∧ (0 < n → 1 ≤ go b f n ∧ go b f n ≤ b)
  | 0, n, h => by
      have h0 : n = 0 := by omega
      subst h0
      exact ⟨by simp [go, goT], fun h' => by omega⟩
  | f + 1, n, h => by
      by_cases hlt : b < n
      · have ih := go_spec b hb f (n - b) (by omega)
        have e1 : go b (f + 1) n = go b f (n - b) := by simp [go, hlt]
        have e2 : goT b (f + 1) n = goT b f (n - b) + 1 := by simp [goT, hlt]
        rw [e1, e2, Nat.mul_succ]
        exact ⟨by omega, fun _ => ih.2 (by omega)⟩
      · have e1 : go b (f + 1) n = n := by simp [go, hlt]
        have e2 : goT b (f + 1) n = 0 := by simp [goT, hlt]
        rw [e1, e2]
        exact ⟨by simp, fun h' => by omega⟩

theorem go_zero : ∀ (f n : Nat), go 0 f n = n
  | 0, n => by simp [go]
  | f + 1, n => by
      by_cases hlt : 0 < n
      · have ih := go_zero f (n - 0)
        simp [go, hlt]
        simpa using ih
      · simp [go, hlt]

/-- (b) Every number is b × turns + address. -/
theorem helix (b n : Nat) : n = b * turns b n + address b n := by
  by_cases hb : 0 < b
  · exact (go_spec b hb n n (Nat.le_refl n)).1
  · have h0 : b = 0 := by omega
    subst h0
    unfold address
    rw [go_zero, Nat.zero_mul, Nat.zero_add]

/-- (c) The address of a number n ≥ 1 is from 1 to the closure. It is never 0. -/
theorem address_bounds (b n : Nat) (hb : 0 < b) (hn : 0 < n) :
    1 ≤ address b n ∧ address b n ≤ b :=
  (go_spec b hb n n (Nat.le_refl n)).2 hn

/-- (d) Same number, same turns, same address. -/
theorem helix_unique (b k a k' a' : Nat) (ha : 1 ≤ a ∧ a ≤ b) (ha' : 1 ≤ a' ∧ a' ≤ b)
    (h : b * k + a = b * k' + a') : k = k' ∧ a = a' := by
  have key : ∀ (k k' a a' : Nat), 1 ≤ a → a ≤ b → 1 ≤ a' → a' ≤ b →
      b * k + a = b * k' + a' → ¬ k < k' := by
    intro k k' a a' h1 h2 h3 h4 e hlt
    have hm : b * (k + 1) ≤ b * k' := Nat.mul_le_mul_left b hlt
    rw [Nat.mul_succ] at hm
    omega
  have h1 : ¬ k < k' := key k k' a a' ha.1 ha.2 ha'.1 ha'.2 h
  have h2 : ¬ k' < k := key k' k a' a ha'.1 ha'.2 ha.1 ha.2 h.symm
  have hk : k = k' := by omega
  subst hk
  exact ⟨rfl, by omega⟩

/-- (e) The address of b × k + a is a. -/
theorem address_of (b k a : Nat) (ha : 1 ≤ a ∧ a ≤ b) : address b (b * k + a) = a :=
  ((helix_unique b _ _ k a (address_bounds b _ (by omega) (by omega)) ha
    (helix b (b * k + a)).symm).2)

/-- (e) The turns of b × k + a are k. -/
theorem turns_of (b k a : Nat) (ha : 1 ≤ a ∧ a ≤ b) : turns b (b * k + a) = k :=
  ((helix_unique b _ _ k a (address_bounds b _ (by omega) (by omega)) ha
    (helix b (b * k + a)).symm).1)

/-- The address on the circle of 9. -/
def addr (n : Nat) : Nat := address 9 n

/-- The turns on the circle of 9. -/
def tours (n : Nat) : Nat := turns 9 n

/-- n = 9 × turns + address, the address from 1 to 9. -/
theorem nine (n : Nat) (hn : 0 < n) : n = 9 * tours n + addr n ∧ 1 ≤ addr n ∧ addr n ≤ 9 :=
  ⟨helix 9 n, address_bounds 9 n (by omega) hn⟩

/-- (f) The closure is kept: the address of 9, of 18 and of 81 is 9, never 0; and ten is one
    turn and the address 1. -/
theorem closure_kept :
    addr 9 = 9 ∧ addr 18 = 9 ∧ addr 81 = 9 ∧ addr 10 = 1 ∧ tours 10 = 1 ∧ tours 9 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact address_of 9 0 9 (by omega)
  · exact address_of 9 1 9 (by omega)
  · exact address_of 9 8 9 (by omega)
  · exact address_of 9 1 1 (by omega)
  · exact turns_of 9 1 1 (by omega)
  · exact turns_of 9 0 9 (by omega)

/-- (g) The gesture computes: no table, no division, only the subtraction repeated. -/
theorem computed :
    address 8 28 = 4 ∧ turns 8 28 = 3 ∧ address 8 29 = 5 ∧ turns 8 29 = 3 ∧
    address 9 140 = 5 := by decide

/-- (g) 2026 is 225 turns of 9 and the address 1. -/
theorem year_2026 : address 9 2026 = 1 ∧ turns 9 2026 = 225 :=
  ⟨address_of 9 225 1 (by omega), turns_of 9 225 1 (by omega)⟩

/-- The address is never 0. -/
theorem never_zero (b n : Nat) (hb : 0 < b) (hn : 0 < n) : address b n ≠ 0 := by
  have := address_bounds b n hb hn
  omega

end Bastos.ARC.Adresse

#print axioms Bastos.ARC.Adresse.helix
#print axioms Bastos.ARC.Adresse.address_bounds
#print axioms Bastos.ARC.Adresse.helix_unique
#print axioms Bastos.ARC.Adresse.address_of
#print axioms Bastos.ARC.Adresse.turns_of
#print axioms Bastos.ARC.Adresse.nine
#print axioms Bastos.ARC.Adresse.closure_kept
#print axioms Bastos.ARC.Adresse.computed
#print axioms Bastos.ARC.Adresse.year_2026
#print axioms Bastos.ARC.Adresse.never_zero
