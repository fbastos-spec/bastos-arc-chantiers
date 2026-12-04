/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com

Riemann, étape 3 : le centre décalé, l'axe perdu, le 6 perdu.
Même méthode que Yang-Mills : on ne propose pas de borne, on montre à Lean ce que leur outil efface.

L'auteur (3 décembre 2026) : « Ils ont décalé le centre, ils ont mis un 0 à la place du neuf,
ils ont perdu l'axe et le centre vide. Ils ne savent plus où est le 6. »

(a) `miroir_sans_point_fixe` : dans le cadastre 1 à 8, le miroir x ↦ 9 − x n'a aucun point fixe ;
    le centre 4,5 est vide (Volume 5, [4.1] ; Le Zéro non construisible, §1).
(b) `leur_miroir_a_un_point_fixe` : le 9 écrit 0, le miroir devient a ↦ −a, et son seul point fixe
    est le 0 : le centre vide est remplacé par une adresse (même geste que Yang-Mills, étape 25).
(c) `axe_centre_six` : l'axe 3-6-9 a son centre en 6.
(d) `axe_ecrit_zero_trois_six` : le 9 écrit 0, l'axe devient 0-3-6 ; son centre passe de 6 à 3.
(e) `rails_autour_du_six` : les deux rails sont tenus par le 6 : 6k + 5 et 6k + 7 ont leur centre en 6k + 6.
(f) `six_ecrit_zero` : sur le tour de 6, le 6 s'écrit 0 ; les rails 5 et 7 deviennent −1 et +1 autour du 0,
    et le miroir a ↦ −a fixe deux adresses, 0 et 3 : l'axe est pris pour un point fixe.
Rien n'est mis en hypothèse. On corrige les preuves, jamais les énoncés.
-/
import Mathlib

namespace Bastos.ARC.Riemann3

/-- (a) Le cadastre : le miroir x ↦ 9 − x n'a aucun point fixe de 1 à 8. Le centre 4,5 est vide. -/
theorem miroir_sans_point_fixe : ∀ x : ℕ, 1 ≤ x → x ≤ 8 → 9 - x ≠ x := by
  intro x _ _; omega

/-- (a) Aucun entier n'est au centre : x + x = 9 n'a pas de solution. -/
theorem centre_vide : ¬ ∃ x : ℕ, x + x = 9 := by
  rintro ⟨x, h⟩; omega

/-- (b) Le 9 écrit 0 : le miroir devient a ↦ −a, et il fixe exactement le 0. -/
theorem leur_miroir_a_un_point_fixe : ∀ a : ZMod 9, -a = a ↔ a = 0 := by decide

/-- (b) Le 9 est écrit 0. -/
theorem neuf_ecrit_zero : (9 : ZMod 9) = 0 := by decide

/-- (c) L'axe 3-6-9 a son centre en 6. -/
theorem axe_centre_six : (3 + 9) / 2 = 6 ∧ 3 + 6 + 9 = 3 * 6 := by norm_num

/-- (d) Le 9 écrit 0 : l'axe {3, 6, 9} devient {0, 3, 6}. -/
theorem axe_ecrit_zero_trois_six :
    (({3, 6, 9} : Finset (ZMod 9)) = {0, 3, 6}) ∧ (0 + 6) / 2 = 3 := by
  refine ⟨by decide, by norm_num⟩

/-- (e) Les deux rails sont tenus par le 6 : leur centre est 6k + 6. -/
theorem rails_autour_du_six (k : ℕ) : (6 * k + 5) + (6 * k + 7) = 2 * (6 * k + 6) := by ring

/-- (f) Sur le tour de 6, le 6 s'écrit 0, et les rails deviennent −1 et +1 autour du 0. -/
theorem six_ecrit_zero : (6 : ZMod 6) = 0 ∧ (5 : ZMod 6) = -1 ∧ (7 : ZMod 6) = 1 := by decide

/-- (f) Le miroir a ↦ −a du tour de 6 fixe deux adresses, 0 et 3 : l'axe est pris pour un point fixe. -/
theorem miroir_du_tour_de_six : ∀ a : ZMod 6, -a = a ↔ a = 0 ∨ a = 3 := by decide

end Bastos.ARC.Riemann3

#print axioms Bastos.ARC.Riemann3.miroir_sans_point_fixe
#print axioms Bastos.ARC.Riemann3.centre_vide
#print axioms Bastos.ARC.Riemann3.leur_miroir_a_un_point_fixe
#print axioms Bastos.ARC.Riemann3.neuf_ecrit_zero
#print axioms Bastos.ARC.Riemann3.axe_centre_six
#print axioms Bastos.ARC.Riemann3.axe_ecrit_zero_trois_six
#print axioms Bastos.ARC.Riemann3.rails_autour_du_six
#print axioms Bastos.ARC.Riemann3.six_ecrit_zero
#print axioms Bastos.ARC.Riemann3.miroir_du_tour_de_six
