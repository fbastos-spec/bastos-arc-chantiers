/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 25: shared fractal, algebraic core.
Corpus: Filipe Bastos. CC BY 4.0.
Compiled (CI, 4 December 2026). No analytic junction is assumed.
-/
import Mathlib
namespace Bastos.ARC.Riemann25

def volume (L x : ℝ) : ℝ := x^3 + (L-x)^3
noncomputable def spread (L x : ℝ) : ℝ := volume L x - L^3/4

theorem differential (L x : ℝ) :
    spread L x = 3*L*(x-L/2)^2 := by
  unfold spread volume
  ring

theorem volume_projection (m L x : ℝ) :
    volume (m*L) (m*x) = m^3*volume L x := by
  unfold volume
  ring

theorem spread_projection (m L x : ℝ) :
    spread (m*L) (m*x) = m^3*spread L x := by
  simp only [differential]
  ring

theorem unique_centre (L x : ℝ) (hL : 0 < L) :
    spread L x = 0 ↔ x = L/2 := by
  rw [differential]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · linarith
    · have hz : x-L/2 = 0 := by
        by_contra hn
        have hp := sq_pos_of_ne_zero hn
        linarith
      linarith
  · intro h
    rw [h]
    ring

theorem exclusion_off_centre (L x : ℝ) (hL : 0 < L)
    (hx : x ≠ L/2) : 0 < spread L x := by
  rw [differential]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

theorem pivot_189 : volume 9 4 = 189 ∧ spread 9 4 = 27/4 := by
  norm_num [volume, spread]

theorem beat_35_385 (m : ℤ) :
    24*(35*m)-1+1 = m*(24*35-1+1) := by ring

theorem foundation_385 : (24 : ℕ)*35*11 = 9240 ∧ 2*24*385 = 18480 := by decide

theorem normalised_centre (L x : ℝ) (hL : L ≠ 0) :
    spread L x / L^3 = 3*(x/L-1/2)^2 := by
  rw [differential]
  field_simp [hL] <;> ring

#print axioms differential
#print axioms volume_projection
#print axioms spread_projection
#print axioms unique_centre
#print axioms exclusion_off_centre
#print axioms pivot_189
#print axioms beat_35_385
#print axioms foundation_385
#print axioms normalised_centre
-- French names kept as aliases (cited in earlier documents).
alias ecart := spread
alias differentiel := differential
alias projection_volume := volume_projection
alias projection_ecart := spread_projection
alias centre_unique := unique_centre
alias exclusion_hors_centre := exclusion_off_centre
alias battement_35_385 := beat_35_385
alias fondation_385 := foundation_385
alias centre_normalise := normalised_centre

end Bastos.ARC.Riemann25
