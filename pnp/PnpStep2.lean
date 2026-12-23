/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
P contre NP, étape 2 (20 décembre 2026) : trois ne rentre pas dans deux.
Le compte de trois bits a deux chiffres, la retenue et le chiffre : 3 = 2 × 1 + 1.
Une porte n'en rend qu'un. Et le compte dit combien, pas toujours qui.
Volume 5, [8.9], [8.11], [8.15], [8.16]. Lean seul, sans Mathlib.
-/
namespace Bastos.ARC.Pnp2

def n (b : Bool) : Nat := if b then 1 else 0
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def mino (a b c : Bool) : Bool := xor (xor a b) c

/-- (a) Le compte de trois : la majorité est la retenue, la minorité est le chiffre. -/
theorem count_of_three : ∀ a b c : Bool, n a + n b + n c = 2 * n (maj a b c) + n (mino a b c) := by
  decide

/-- (b) Le compte de deux : le ET est la retenue, le OU exclusif est le chiffre. -/
theorem count_of_two : ∀ a b : Bool, n a + n b = 2 * n (a && b) + n (xor a b) := by decide

/-- (c) Trois est une retenue et un chiffre : 3 = 2 × 1 + 1. Aucun bit seul ne le porte. -/
theorem three_is_a_carry_and_a_digit : 3 = 2 * 1 + 1 ∧ ∀ b : Bool, n b ≠ 3 ∧ n b ≠ 2 := by
  refine ⟨rfl, ?_⟩; decide

/-- (d) La retenue seule ne rend pas le compte, le chiffre seul non plus :
    110 et 111 ont la même retenue ; 100 et 111 ont le même chiffre. -/
theorem neither_half_gives_the_count :
    (maj true true false = maj true true true ∧ n true + n true + n false ≠ n true + n true + n true) ∧
    (mino true false false = mino true true true ∧ n true + n false + n false ≠ n true + n true + n true) := by
  decide

/-- (e) Le compte dit combien, non qui : 100, 010, 001 ont même compte, même retenue, même chiffre. -/
theorem the_count_does_not_give_the_address :
    n true + n false + n false = 1 ∧ n false + n true + n false = 1 ∧ n false + n false + n true = 1 ∧
    maj true false false = maj false true false ∧ maj false true false = maj false false true ∧
    mino true false false = mino false true false ∧ mino false true false = mino false false true ∧
    (true, false, false) ≠ (false, true, false) := by decide

end Bastos.ARC.Pnp2
#print axioms Bastos.ARC.Pnp2.count_of_three
#print axioms Bastos.ARC.Pnp2.count_of_two
#print axioms Bastos.ARC.Pnp2.three_is_a_carry_and_a_digit
#print axioms Bastos.ARC.Pnp2.neither_half_gives_the_count
#print axioms Bastos.ARC.Pnp2.the_count_does_not_give_the_address
