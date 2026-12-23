/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 5 · The bridge between step 2 and step 3, and the way back with no axiom

(a) Their constraint "exactly one in three" (step 3) leaves both halves of the count
    of three (step 2): the majority of its three solutions is 000, their minority is 111,
    and neither is a solution.
(b) The way back of the doubling, proved on the constructors alone: no axiom at all.
Both statements were proposed by an outside reader on 20 December 2026 and recompiled here.
No `sorry`, no Mathlib.
-/
namespace Bastos.ARC.Pnp5

def n (b : Bool) : Nat := if b then 1 else 0
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def mino (a b c : Bool) : Bool := xor (xor a b) c
def oneInThree (a b c : Bool) : Bool := n a + n b + n c == 1

/-- The three solutions 100, 010, 001 pass; their majority, position by position,
is 000 and does not pass; their minority is 111 and does not pass. -/
theorem one_in_three_leaves_both_halves :
    oneInThree true false false = true ∧
    oneInThree false true false = true ∧
    oneInThree false false true = true ∧
    oneInThree (maj true false false) (maj false true false) (maj false false true) = false ∧
    oneInThree (mino true false false) (mino false true false) (mino false false true) = false := by
  decide

/-- Doubling keeps everything: proved on the constructors, with no axiom. -/
theorem doubling_keeps_everything : ∀ (a b : Nat), 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h =>
      congrArg Nat.succ (doubling_keeps_everything a b (Nat.succ.inj (Nat.succ.inj h)))

/-- n climbs, written one by one. -/
def climb : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => 2 * climb k x

/-- After n climbs, the way back has one answer. No axiom. -/
theorem the_way_back_has_one_answer : ∀ (k x y : Nat), climb k x = climb k y → x = y
  | 0, _, _, h => h
  | k + 1, x, y, h =>
      the_way_back_has_one_answer k x y (doubling_keeps_everything (climb k x) (climb k y) h)

end Bastos.ARC.Pnp5

#print axioms Bastos.ARC.Pnp5.one_in_three_leaves_both_halves
#print axioms Bastos.ARC.Pnp5.doubling_keeps_everything
#print axioms Bastos.ARC.Pnp5.the_way_back_has_one_answer
