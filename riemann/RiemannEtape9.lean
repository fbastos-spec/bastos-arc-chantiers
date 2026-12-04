/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 9 : des zéros sous zéro.
(a) `zeros_sous_zero` : leur zêta s'annule en −2, −4, −6, … : des zéros posés dans le négatif.
(b) `somme_des_uns` : à s = 0, la somme 1 + 1 + 1 + … de leur outil vaut −1/2 : une somme de places
    pleines rendue sous zéro.
Source : Des zéros sous zéro v1.3 ; L'auteur, 23 novembre 2026 : « des 0 dans le négatif ».
-/
import Mathlib

namespace Bastos.ARC.Riemann9

/-- (a) Leurs zéros « triviaux » sont sous zéro. -/
theorem zeros_sous_zero (n : ℕ) :
    riemannZeta (-2 * ((n:ℂ) + 1)) = 0 ∧ (-2 * ((n:ℂ) + 1)).re < 0 := by
  refine ⟨riemannZeta_neg_two_mul_nat_add_one n, ?_⟩
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg n
  simp
  linarith

/-- (b) La somme des uns, lue par leur outil, vaut −1/2. -/
theorem somme_des_uns : riemannZeta 0 = -1 / 2 := riemannZeta_zero

end Bastos.ARC.Riemann9

#print axioms Bastos.ARC.Riemann9.zeros_sous_zero
#print axioms Bastos.ARC.Riemann9.somme_des_uns
