/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
P vs NP, step 3 (20 December 2026): the finite is always settled, and the exponent belongs to no one.
An instance is finite. The walk that settles it has 2^n cells, and it is written here in full.
With the address in hand, checking is a reading. Volume 5, [8.16] to [8.18].
Lean alone, no Mathlib. No statement on an endless file is made here.
-/
namespace Bastos.ARC.Pnp3

def n (b : Bool) : Nat := if b then 1 else 0

/-- All assignments of k bits, written one by one. -/
def walk : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (walk k).map (fun l => false :: l) ++ (walk k).map (fun l => true :: l)

/-- (a) The walk has exactly 2^k cells: a finite number, written, for each k. -/
theorem the_walk_has_two_to_the_k_places (k : Nat) : (walk k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((walk k).map _ ++ (walk k).map _).length = 2 ^ (k + 1)
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

/-- Their constraint "exactly one in three". -/
def oneInThree (a b c : Bool) : Bool := n a + n b + n c == 1

/-- (b) With the address in hand, checking is a reading: of the eight triples,
    three pass, and they are the three addresses 100, 010, 001. -/
theorem checking_is_one_reading :
    ((walk 3).filter (fun l => match l with | [a, b, c] => oneInThree a b c | _ => false)) =
      [[false, false, true], [false, true, false], [true, false, false]] := by decide

/-- An instance: four players w x y z, three constraints (w,x,y), (x,y,z), (w,y,z). -/
def instanceOK (l : List Bool) : Bool :=
  match l with
  | [w, x, y, z] => oneInThree w x y && oneInThree x y z && oneInThree w y z
  | _ => false

/-- (c) The instance is settled by walking its sixteen cells: a single assignment closes it,
    and it is named. The finite is settled. -/
theorem the_finite_is_settled :
    (walk 4).length = 16 ∧ (walk 4).filter instanceOK = [[false, false, true, false]] := by decide

/-- (d) Every bounded family has a single ceiling: for k ≤ N, the walk fits in 2^N cells.
    The exponent grows only if the file does not end. -/
theorem a_bounded_family_has_one_ceiling (N k : Nat) (h : k ≤ N) : (walk k).length ≤ 2 ^ N := by
  rw [the_walk_has_two_to_the_k_places]
  exact Nat.pow_le_pow_right (by decide) h

end Bastos.ARC.Pnp3
#print axioms Bastos.ARC.Pnp3.the_walk_has_two_to_the_k_places
#print axioms Bastos.ARC.Pnp3.checking_is_one_reading
#print axioms Bastos.ARC.Pnp3.the_finite_is_settled
#print axioms Bastos.ARC.Pnp3.a_bounded_family_has_one_ceiling
