/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 32 : le 1 est le 6 effacé.
L'auteur (3 décembre 2026) : « Le 1, c'est le 6 effacé. C'est la même chose, exactement, que Yang-Mills. »

Le parallèle, étape pour étape :
- Yang-Mills 25 : le 9 écrit 0 donne au miroir des sites un point fixe, le siège.
  Ici : sur le tour de 6, le 6 s'écrit 0 et tout le rail du 7 s'écrit 1.
- Yang-Mills 30 : le gap est une bande lue depuis le siège.
  Ici : leur prolongement et son unicité sont posés sur tout le plan sauf le 1 ; le 1 est le siège exclu.
- Yang-Mills 31 : toute la mesure du vide est au siège (μ_Ω = δ₀).
  Ici : toute la divergence de la somme des places est concentrée au 1, avec un résidu égal à 1.
- Yang-Mills 32 : la phase effacée. Ici : étape 1, `phase_jette_le_tour`.

(a) `rail_du_sept_ecrit_un` : sur le tour de 6, toute place 6k + 1 s'écrit 1, toute place 6k + 5 s'écrit −1 :
    le 1 de leur écriture est 6k + 1 dont le 6k est effacé.
(b) `six_efface_en_un` : en s = 1, le 6 porté à l'exposant 1 − s vaut 1 ; le facteur 1 − 6^(1−s)
    ne s'annule que sur Re s = 1.
(c) `tour6_compense` : le tour de 6 rendu à sa clôture (−5 à la clôture, 1 aux cinq adresses) arrive à 0,
    et sa fonction est dérivable partout, 1 compris : quand le 6 garde sa clôture, il n'y a pas de pôle.
(d) `siege_du_prolongement` : leur zêta est analytique sur tout le plan privé du 1, et toute sa
    divergence s'y concentre : (s − 1) ζ(s) tend vers 1 quand s tend vers 1.
(e) `miroir_du_siege` : le miroir s ↦ 1 − s envoie le siège 1 sur 0, où leur zêta vaut −1/2.
-/
import Mathlib

open Complex Filter Set
open scoped Topology

namespace Bastos.ARC.Riemann32

/-- (a) Sur le tour de 6, le rail du 7 s'écrit 1 et le rail du 5 s'écrit −1. -/
theorem rail_du_sept_ecrit_un (k : ℕ) :
    ((6 * k + 1 : ℕ) : ZMod 6) = 1 ∧ ((6 * k + 5 : ℕ) : ZMod 6) = -1 ∧ ((6 * k : ℕ) : ZMod 6) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> rw [show (6 : ZMod 6) = 0 by decide] <;> simp <;> decide

/-- (b) En s = 1, le 6 est effacé en 1 ; le facteur 1 − 6^(1−s) ne s'annule que sur Re s = 1. -/
theorem six_efface_en_un :
    (6 : ℂ) ^ ((1 : ℂ) - 1) = 1 ∧
    ∀ s : ℂ, (1 : ℂ) - (6 : ℂ) ^ (1 - s) = 0 → s.re = 1 := by
  refine ⟨by simp, ?_⟩
  intro s h
  have h1 : ‖(6 : ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have h6 : ((6 : ℝ) : ℂ) = (6 : ℂ) := by norm_num
  rw [← h6, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
    Real.rpow_def_of_pos (by norm_num), Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log 6 := Real.log_pos (by norm_num)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- Le tour de 6 rendu à sa clôture : −5 à la clôture, 1 aux cinq adresses. -/
noncomputable def tour6 : ZMod 6 → ℂ := fun j => if j = 0 then -5 else 1

/-- (c) Le tour de 6 arrive à 0. -/
theorem tour6_a_zero : ∑ j, tour6 j = 0 := by
  show ∑ j : Fin 6, tour6 j = 0
  rw [Fin.sum_univ_six]
  simp [tour6, show (1 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 0 by decide,
    show (3 : ZMod 6) ≠ 0 by decide, show (4 : ZMod 6) ≠ 0 by decide,
    show (5 : ZMod 6) ≠ 0 by decide]
  norm_num

/-- (c) Quand le 6 garde sa clôture, il n'y a pas de pôle : dérivable partout, 1 compris. -/
theorem tour6_compense : Differentiable ℂ (ZMod.LFunction tour6) :=
  ZMod.differentiable_LFunction_of_sum_zero tour6_a_zero

/-- (d) Le siège : analytique hors du 1, et toute la divergence concentrée au 1, résidu 1. -/
theorem siege_du_prolongement :
    AnalyticOnNhd ℂ riemannZeta {1}ᶜ ∧
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  ⟨analyticOn_riemannZeta, riemannZeta_residue_one⟩

/-- (e) Le miroir envoie le siège 1 sur 0, où leur zêta vaut −1/2. -/
theorem miroir_du_siege : (1 : ℂ) - 1 = 0 ∧ riemannZeta (1 - 1) = -1 / 2 := by
  refine ⟨by ring, ?_⟩
  rw [sub_self]; exact riemannZeta_zero

end Bastos.ARC.Riemann32

#print axioms Bastos.ARC.Riemann32.rail_du_sept_ecrit_un
#print axioms Bastos.ARC.Riemann32.six_efface_en_un
#print axioms Bastos.ARC.Riemann32.tour6_a_zero
#print axioms Bastos.ARC.Riemann32.tour6_compense
#print axioms Bastos.ARC.Riemann32.siege_du_prolongement
#print axioms Bastos.ARC.Riemann32.miroir_du_siege
