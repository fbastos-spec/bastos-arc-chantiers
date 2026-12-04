/- Bastos.ARC — Étape 25 : fractal commun, noyau algébrique.
   Corpus : Filipe Bastos. CC BY 4.0.
   Compilée (CI, 4 décembre 2026) ; aucun raccord analytique supposé. -/
import Mathlib
namespace Bastos.ARC.Riemann25

def volume (L x : ℝ) : ℝ := x^3 + (L-x)^3
noncomputable def ecart (L x : ℝ) : ℝ := volume L x - L^3/4

theorem differentiel (L x : ℝ) :
    ecart L x = 3*L*(x-L/2)^2 := by
  unfold ecart volume
  ring

theorem projection_volume (m L x : ℝ) :
    volume (m*L) (m*x) = m^3*volume L x := by
  unfold volume
  ring

theorem projection_ecart (m L x : ℝ) :
    ecart (m*L) (m*x) = m^3*ecart L x := by
  simp only [differentiel]
  ring

theorem centre_unique (L x : ℝ) (hL : 0 < L) :
    ecart L x = 0 ↔ x = L/2 := by
  rw [differentiel]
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

theorem exclusion_hors_centre (L x : ℝ) (hL : 0 < L)
    (hx : x ≠ L/2) : 0 < ecart L x := by
  rw [differentiel]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

theorem pivot_189 : volume 9 4 = 189 ∧ ecart 9 4 = 27/4 := by
  norm_num [volume, ecart]

theorem battement_35_385 (m : ℤ) :
    24*(35*m)-1+1 = m*(24*35-1+1) := by ring

theorem fondation_385 : (24 : ℕ)*35*11 = 9240 ∧ 2*24*385 = 18480 := by decide

theorem centre_normalise (L x : ℝ) (hL : L ≠ 0) :
    ecart L x / L^3 = 3*(x/L-1/2)^2 := by
  rw [differentiel]
  field_simp [hL] <;> ring

#print axioms differentiel
#print axioms projection_volume
#print axioms projection_ecart
#print axioms centre_unique
#print axioms exclusion_hors_centre
#print axioms pivot_189
#print axioms battement_35_385
#print axioms fondation_385
#print axioms centre_normalise
end Bastos.ARC.Riemann25
