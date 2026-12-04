/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
-/
/-
  Riemann, étape 2 : leur preuve passe par l'axe 3-6-9 et par le centre, sans les nommer.
  Filipe Bastos, corpus ARC, 3 décembre 2026, CC BY 4.0.

  Thèse de l'auteur : sans l'axe 3-6-9 et le 4,5, Riemann ne se résout pas ; s'ils l'ont
  résolu, ils ont pris l'axe et le centre sans le dire, et les ont lus par le carré.

  Sources de leur preuve, relues dans le dossier compagnon et à la source (dépôt
  `leanprover-community/riemann-hypothesis`, paramètres du tour de 18 480, hôte 9239,
  fenêtres [Y, Y^(3/2)] ; dossier « Triplement du cube », lignes 1147, 1195, 1448, 1515).

  Ce que Lean démontre ici :
  (a) `tour_18480`, `hote_9239` : leur tour 18 480 = 24 × 770 = 16 × 3 × 5 × 7 × 11 ; leur
      hôte 9239 + 1 = 24 × 385 = 24 × 35 × 11. Le 24 et le 35 du corpus sont leurs paramètres.
  (b) `trois_dans_le_tour` : le 3 de l'axe est dans leur tour (3 divise 18 480), mais pas le
      9 : ils prennent le 3 et jettent la clôture.
  (c) `neuf_est_trois_au_carre`, `racine_des_fenetres` : sur les fenêtres de neuf, 9^r est le
      carré de 3^r. Leur M est 3^r, l'axe 3 monté au carré pour donner la fenêtre.
  (d) `pas_d_echelle_par_le_carre` : leur pas d'échelle s'écrit log((3M)²) = log 9 + log M²
      (leur `budget_iff_pas`) : la clôture 9 n'entre que comme le carré de l'axe 3.
  (e) `demi_par_la_racine` : leur 1/2 est l'exposant de la racine, √x = x^(1/2), alors que
      le centre du miroir est 4,5/9 = 1/2 (étape 1, `axe_est_le_centre`). Même nombre, deux
      gestes : eux par le carré qui jette la paire, l'auteur par le centre vide.

  Rien n'est mis en hypothèse. Sol corrige les preuves, jamais les énoncés.
-/
import Mathlib

namespace Bastos.ARC.Riemann2

theorem tour_18480 :
    18480 = 24 * 770 ∧ 18480 = 16 * 3 * 5 * 7 * 11 ∧ 770 = 2 * 35 * 11 := by decide

theorem hote_9239 :
    9239 + 1 = 24 * 385 ∧ 385 = 35 * 11 ∧ 35 = 5 * 7 ∧ 9239 + 1 = 18480 / 2 := by decide

theorem trois_dans_le_tour : 18480 % 3 = 0 ∧ 18480 % 9 ≠ 0 := by decide

theorem neuf_est_trois_au_carre : (9 : ℕ) = 3 ^ 2 := by norm_num

theorem racine_des_fenetres (r : ℕ) : (3 ^ r) ^ 2 = 9 ^ r := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem pas_d_echelle_par_le_carre (M : ℝ) (hM : 0 < M) :
    Real.log ((3 * M) ^ 2) = Real.log 9 + Real.log (M ^ 2) := by
  rw [show (3 * M) ^ 2 = 9 * M ^ 2 by ring,
    Real.log_mul (by norm_num) (pow_ne_zero _ hM.ne')]

theorem demi_par_la_racine (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x = x ^ ((1 : ℝ) / 2) ∧ (9 / 2 : ℝ) / 9 = 1 / 2 := by
  exact ⟨Real.sqrt_eq_rpow x, by norm_num⟩

end Bastos.ARC.Riemann2

#print axioms Bastos.ARC.Riemann2.tour_18480
#print axioms Bastos.ARC.Riemann2.hote_9239
#print axioms Bastos.ARC.Riemann2.trois_dans_le_tour
#print axioms Bastos.ARC.Riemann2.racine_des_fenetres
#print axioms Bastos.ARC.Riemann2.pas_d_echelle_par_le_carre
#print axioms Bastos.ARC.Riemann2.demi_par_la_racine
