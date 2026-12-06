/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Birch and Swinnerton-Dyer, step 22 · To determine is not to give back

How their reduction works, written with the turns kept and without the modulo.

(a) `one_reading_throws_the_turns`: on any circle b, every number b × k + a has the address a,
    whatever the turn k. One reading keeps the address and throws k.
(b) `two_readings_with_their_turns`: their Chinese theorem written with its turns
    (*Modulo* v2.1, 3.2 ter): the numbers with address 3 on the circle of 7 and address 5 on
    the circle of 11 are 38 + 77 × K, and both turns are named: 5 + 11 × K and 3 + 7 × K.
(c) `two_readings_still_throw_a_turn`: for every K, the two addresses of 38 + 77 × K are the
    same pair (3, 5). Two readings together throw the turn K of the circle of 77.
(c') `one_and_thirty_six`: on the circles of 5 and of 7, 1 and 36 = 35 + 1 receive the same pair
    of addresses (1, 1).
(d) `the_lock_is_the_thrown_turn`: 65¹⁷ = 3233 × T + 2790, where the thrown turn T has 28
    digits (*Le gap n'a jamais existé*, 6.1).
(e) `with_the_turn_the_return_is_one`: a number whose 17th power is 3233 × T + 2790 is 65 and
    no other. With the turn, the message is determined and given back.
(f) `without_the_turn_the_address_is_shared`: the address 2790 on the circle of 3233 is the
    address of 3233 × k + 2790 for every k. The address alone names no single number.
(g) `selmer_on_each_circle`: the cubic 3x³ + 4y³ + 5z³ of Selmer (1951) closes on the circles
    of 2, 3, 5, 7, 11 and 13: each time the sum is a whole number of turns, with x and y
    off the closure of the circle. That it closes on every circle and has no whole solution is Selmer's
    theorem (cited, not proved here).
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch22

open Bastos.ARC.Adresse

/-- (a) One reading keeps the address and throws the turn. -/
theorem one_reading_throws_the_turns (b k a : Nat) (ha : 1 ≤ a ∧ a ≤ b) :
    address b (b * k + a) = a ∧ address b (b * 0 + a) = a :=
  ⟨address_of b k a ha, address_of b 0 a ha⟩

/-- (b) Their Chinese theorem with its turns: both turns are named. -/
theorem two_readings_with_their_turns (K : Nat) :
    38 + 77 * K = 7 * (5 + 11 * K) + 3 ∧ 38 + 77 * K = 11 * (3 + 7 * K) + 5 := by
  constructor <;> omega

/-- (c) Two readings together still throw a turn: the pair of addresses is (3, 5) for every K. -/
theorem two_readings_still_throw_a_turn (K : Nat) :
    address 7 (38 + 77 * K) = 3 ∧ address 11 (38 + 77 * K) = 5 := by
  have h := two_readings_with_their_turns K
  constructor
  · rw [h.1]; exact address_of 7 (5 + 11 * K) 3 (by decide)
  · rw [h.2]; exact address_of 11 (3 + 7 * K) 5 (by decide)

/-- (c') On the circles of 5 and of 7, the numbers 1 and 36 receive the same pair of addresses:
the turn of 35 is thrown. -/
theorem one_and_thirty_six :
    address 5 1 = 1 ∧ address 7 1 = 1 ∧ address 5 36 = 1 ∧ address 7 36 = 1 ∧ 36 = 35 * 1 + 1 := by
  decide

/-- The turn thrown by the lock: 28 digits. -/
def T : Nat := 2041368261935227977399887995

/-- (d) The lock is the thrown turn. -/
theorem the_lock_is_the_thrown_turn :
    65 ^ 17 = 3233 * T + 2790 ∧ 1 ≤ 2790 ∧ 2790 ≤ 3233 ∧ 10 ^ 27 ≤ T ∧ T < 10 ^ 28 := by
  decide

/-- (e) With the turn, the return is one number. -/
theorem with_the_turn_the_return_is_one (m : Nat) (h : m ^ 17 = 3233 * T + 2790) : m = 65 := by
  have h65 : (65 : Nat) ^ 17 = 3233 * T + 2790 := the_lock_is_the_thrown_turn.1
  have hm : m ^ 17 = 65 ^ 17 := by rw [h, h65]
  rcases Nat.lt_trichotomy m 65 with hlt | heq | hgt
  · exact absurd hm (Nat.ne_of_lt (Nat.pow_lt_pow_left hlt (by decide)))
  · exact heq
  · exact absurd hm.symm (Nat.ne_of_lt (Nat.pow_lt_pow_left hgt (by decide)))

/-- (f) Without the turn, the address is shared by a number on every turn. -/
theorem without_the_turn_the_address_is_shared (k : Nat) :
    address 3233 (3233 * k + 2790) = 2790 :=
  address_of 3233 k 2790 (by decide)

/-- (g) Selmer's cubic closes on the first circles. -/
theorem selmer_on_each_circle :
    3 * 1 ^ 3 + 4 * 1 ^ 3 + 5 * 1 ^ 3 = 2 * 6 ∧
    3 * 1 ^ 3 + 4 * 1 ^ 3 + 5 * 1 ^ 3 = 3 * 4 ∧
    3 * 1 ^ 3 + 4 * 2 ^ 3 + 5 * 1 ^ 3 = 5 * 8 ∧
    3 * 1 ^ 3 + 4 * 1 ^ 3 + 5 * 7 ^ 3 = 7 * 246 ∧
    3 * 1 ^ 3 + 4 * 1 ^ 3 + 5 * 9 ^ 3 = 11 * 332 ∧
    3 * 1 ^ 3 + 4 * 4 ^ 3 + 5 * 2 ^ 3 = 13 * 23 := by
  decide

end Bastos.ARC.Birch22

#print axioms Bastos.ARC.Birch22.two_readings_still_throw_a_turn
#print axioms Bastos.ARC.Birch22.one_and_thirty_six
#print axioms Bastos.ARC.Birch22.the_lock_is_the_thrown_turn
#print axioms Bastos.ARC.Birch22.with_the_turn_the_return_is_one
#print axioms Bastos.ARC.Birch22.without_the_turn_the_address_is_shared
#print axioms Bastos.ARC.Birch22.selmer_on_each_circle
