/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic).

Riemann, étape 48 : la ligne (énoncé de l'auteur, 29 novembre 2026 ; compilé une première fois
hors dépôt le 30 novembre, versé ici). Sur la suite des rails 5, 7, 11, 13, 17, 19, 23, 25, …,
deux voisins somment toujours à 6 × (rang + 2) : 12, 18, 24, …, 72. La somme avance de 6 à
chaque pas, sans jamais osciller. Les entiers avancent d'un pas : c'est ce que n'ont pas les
systèmes de Beurling (Diamond, Montgomery, Vorhauer, 2006).
-/
import Mathlib

namespace Bastos.ARC.Riemann48

/-- La suite des rails, dans son ordre : 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, … -/
def g (i : ℕ) : ℕ := if i % 2 = 0 then 3 * i + 5 else 3 * i + 4

example : (List.range 12).map g = [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37] := by decide

/-- Toute place de la suite est sur un rail. -/
theorem g_sur_rails (i : ℕ) : g i % 6 = 5 ∨ g i % 6 = 1 := by
  unfold g; split_ifs <;> omega

/-- La ligne : deux voisins somment à 6 × (rang + 2). -/
theorem la_ligne (i : ℕ) : g i + g (i + 1) = 6 * (i + 2) := by
  unfold g; split_ifs <;> omega

/-- La somme avance de 6 à chaque pas. -/
theorem pas_de_six (i : ℕ) : g (i + 1) + g (i + 2) = (g i + g (i + 1)) + 6 := by
  rw [la_ligne, la_ligne]; ring

end Bastos.ARC.Riemann48

#print axioms Bastos.ARC.Riemann48.g_sur_rails
#print axioms Bastos.ARC.Riemann48.la_ligne
#print axioms Bastos.ARC.Riemann48.pas_de_six
