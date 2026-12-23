/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
Hodge, étape 4 (20 décembre 2026) : le pont.
Un nombre est une paire (tours, adresse) : n = 9 × tours + adresse.
Un type de Hodge est une paire (p, q). On lit p = tours, q = adresse, sur le carré 1 à 8.
Lean seul, sans Mathlib. L'identification p = tours, q = adresse est la lecture ; les comptes sont compilés.
-/
namespace Bastos.ARC.Hodge4

def num (k a : Nat) : Nat := 9 * k + a

/-- (a) La conjugaison échange tours et adresse : elle déplace le nombre de 8 fois leur écart. -/
theorem conjugation_moves_by_the_octet (k a : Nat) (h : a ≤ k) :
    num k a = num a k + 8 * (k - a) := by unfold num; omega

/-- (b) Un nombre et son conjugué font ensemble 10 fois le degré. -/
theorem a_number_and_its_conjugate (k a : Nat) : num k a + num a k = 10 * (k + a) := by
  unfold num; omega

/-- (c) Fixe sous la conjugaison si et seulement si tours = adresse ; le nombre est alors 10 × adresse. -/
theorem the_axis_is_tours_equal_address (k a : Nat) :
    (num k a = num a k ↔ k = a) ∧ num a a = 10 * a := by unfold num; omega

/-- (d) Sur une ligne de degré d (tours + adresse = d), les nombres vont par pas de 8. -/
theorem a_degree_line_walks_by_eight (d k : Nat) (h : k ≤ d) : num k (d - k) = 8 * k + d := by
  unfold num; omega

/-- (e) Serre, le complément à 9 sur chaque coordonnée, envoie n sur 90 − n ;
    son centre serait 45, et aucune case n'y est : le centre est vide. -/
theorem serre_is_the_complement (k a : Nat) (hk : k ≤ 9) (ha : a ≤ 9) :
    num (9 - k) (9 - a) + num k a = 90 ∧ ¬ (2 * k = 9) := by unfold num; omega

end Bastos.ARC.Hodge4
#print axioms Bastos.ARC.Hodge4.conjugation_moves_by_the_octet
#print axioms Bastos.ARC.Hodge4.a_number_and_its_conjugate
#print axioms Bastos.ARC.Hodge4.the_axis_is_tours_equal_address
#print axioms Bastos.ARC.Hodge4.a_degree_line_walks_by_eight
#print axioms Bastos.ARC.Hodge4.serre_is_the_complement
