/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 10 : le zéro d'une paire est son centre vide.
(a) `zero_de_la_paire` : l'écart entre x et son inverse 9 − x ne s'annule qu'en 4,5, qui n'est pas une adresse.
(b) `paire_dans_la_bande` : la même paire à l'échelle de la bande : s et 1 − s ne se ferment qu'au demi.
(c) `paire_des_zeros` : si s est un zéro, son inverse 1 − s en est un aussi (Riemann, 1859).
Source : Le Zéro non construisible, §1 ; Volume 5, [4.1] et [4.2] ; ARC_compensation, sections 16 et 18.
-/
import Mathlib

namespace Bastos.ARC.Riemann10

/-- (a) Le zéro d'une paire est au centre 4,5. -/
theorem zero_de_la_paire (x : ℝ) : x - (9 - x) = 0 ↔ x = 9 / 2 := by
  constructor <;> intro h <;> linarith

/-- (a) Le centre n'est pas une adresse. -/
theorem centre_hors_adresse : ¬ ∃ n : ℕ, (n : ℝ) = 9 / 2 := by
  rintro ⟨n, h⟩
  have h2 : (2 * n : ℝ) = 9 := by linarith
  have h3 : 2 * n = 9 := by exact_mod_cast h2
  omega

/-- (b) Dans la bande, s et 1 − s ne se ferment qu'au demi. -/
theorem paire_dans_la_bande (s : ℂ) : s.re - (1 - s).re = 0 ↔ s.re = 1 / 2 := by
  simp only [Complex.sub_re, Complex.one_re]
  constructor <;> intro h <;> linarith

/-- (b) Le demi est le centre 4,5 ramené sur 9. -/
theorem demi_est_le_centre : (9 / 2 : ℝ) / 9 = 1 / 2 := by norm_num

/-- (c) Les zéros vont par paires autour du centre. -/
theorem paire_des_zeros (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) (h : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  rw [riemannZeta_one_sub hs hs', h, mul_zero]

end Bastos.ARC.Riemann10

#print axioms Bastos.ARC.Riemann10.zero_de_la_paire
#print axioms Bastos.ARC.Riemann10.centre_hors_adresse
#print axioms Bastos.ARC.Riemann10.paire_dans_la_bande
#print axioms Bastos.ARC.Riemann10.demi_est_le_centre
#print axioms Bastos.ARC.Riemann10.paire_des_zeros
