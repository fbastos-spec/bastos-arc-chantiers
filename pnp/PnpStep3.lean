/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
P contre NP, étape 3 (20 décembre 2026) : le fini se règle toujours, et l'exposant n'est à personne.
Une instance est finie. La marche qui la règle a 2^n cases, et elle est écrite ici en entier.
Avec l'adresse en main, vérifier est une lecture. Volume 5, [8.16] à [8.18].
Lean seul, sans Mathlib. Aucun énoncé sur une file sans fin n'est fait ici.
-/
namespace Bastos.ARC.Pnp3

def n (b : Bool) : Nat := if b then 1 else 0

/-- Toutes les attributions de k bits, écrites une à une. -/
def walk : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (walk k).map (fun l => false :: l) ++ (walk k).map (fun l => true :: l)

/-- (a) La marche a exactement 2^k cases : un nombre fini, écrit, pour chaque k. -/
theorem the_walk_has_two_to_the_k_places (k : Nat) : (walk k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((walk k).map _ ++ (walk k).map _).length = 2 ^ (k + 1)
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

/-- Leur contrainte « exactement un sur trois ». -/
def oneInThree (a b c : Bool) : Bool := n a + n b + n c == 1

/-- (b) Avec l'adresse en main, vérifier est une lecture : sur les huit triplets,
    trois passent, et ce sont les trois adresses 100, 010, 001. -/
theorem checking_is_one_reading :
    ((walk 3).filter (fun l => match l with | [a, b, c] => oneInThree a b c | _ => false)) =
      [[false, false, true], [false, true, false], [true, false, false]] := by decide

/-- Une instance : quatre joueurs w x y z, trois contraintes (w,x,y), (x,y,z), (w,y,z). -/
def instanceOK (l : List Bool) : Bool :=
  match l with
  | [w, x, y, z] => oneInThree w x y && oneInThree x y z && oneInThree w y z
  | _ => false

/-- (c) L'instance se règle en marchant ses seize cases : une seule attribution la ferme,
    et elle est nommée. Le fini se règle. -/
theorem the_finite_is_settled :
    (walk 4).length = 16 ∧ (walk 4).filter instanceOK = [[false, false, true, false]] := by decide

/-- (d) Toute famille bornée a un seul plafond : pour k ≤ N, la marche tient dans 2^N cases.
    L'exposant ne grandit que si la file ne finit pas. -/
theorem a_bounded_family_has_one_ceiling (N k : Nat) (h : k ≤ N) : (walk k).length ≤ 2 ^ N := by
  rw [the_walk_has_two_to_the_k_places]
  exact Nat.pow_le_pow_right (by decide) h

end Bastos.ARC.Pnp3
#print axioms Bastos.ARC.Pnp3.the_walk_has_two_to_the_k_places
#print axioms Bastos.ARC.Pnp3.checking_is_one_reading
#print axioms Bastos.ARC.Pnp3.the_finite_is_settled
#print axioms Bastos.ARC.Pnp3.a_bounded_family_has_one_ceiling
