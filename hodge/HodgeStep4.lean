/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
Hodge, step 4 (20 December 2026): the bridge.
A number is a pair (turns, address): n = 9 × turns + address.
A Hodge type is a pair (p, q). We read p = turns, q = address, on the square 1 to 8.
Lean alone, no Mathlib. The identification p = turns, q = address is the reading; the counts are compiled.
-/
namespace Bastos.ARC.Hodge4

def num (k a : Nat) : Nat := 9 * k + a

/-- (a) Conjugation exchanges turns and address: it moves the number by 8 times their gap. -/
theorem conjugation_moves_by_the_octet (k a : Nat) (h : a ≤ k) :
    num k a = num a k + 8 * (k - a) := by unfold num; omega

/-- (b) A number and its conjugate together make 10 times the degree. -/
theorem a_number_and_its_conjugate (k a : Nat) : num k a + num a k = 10 * (k + a) := by
  unfold num; omega

/-- (c) Fixed under conjugation if and only if turns = address; the number is then 10 × address. -/
theorem the_axis_is_tours_equal_address (k a : Nat) :
    (num k a = num a k ↔ k = a) ∧ num a a = 10 * a := by unfold num; omega

/-- (d) On a line of degree d (turns + address = d), the numbers go by steps of 8. -/
theorem a_degree_line_walks_by_eight (d k : Nat) (h : k ≤ d) : num k (d - k) = 8 * k + d := by
  unfold num; omega

/-- (e) Serre, the complement to 9 on each coordinate, sends n to 90 − n;
    its centre would be 45, and no cell is there: the centre is empty. -/
theorem serre_is_the_complement (k a : Nat) (hk : k ≤ 9) (ha : a ≤ 9) :
    num (9 - k) (9 - a) + num k a = 90 ∧ ¬ (2 * k = 9) := by unfold num; omega

end Bastos.ARC.Hodge4
#print axioms Bastos.ARC.Hodge4.conjugation_moves_by_the_octet
#print axioms Bastos.ARC.Hodge4.a_number_and_its_conjugate
#print axioms Bastos.ARC.Hodge4.the_axis_is_tours_equal_address
#print axioms Bastos.ARC.Hodge4.a_degree_line_walks_by_eight
#print axioms Bastos.ARC.Hodge4.serre_is_the_complement
