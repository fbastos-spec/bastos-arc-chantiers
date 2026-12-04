/- Bastos.ARC — Étape 24 : pivot 189 et restitution des tours.
   Corpus : Filipe Bastos. CC BY 4.0. Compilée (CI, 4 décembre 2026). -/
import Mathlib

namespace Bastos.ARC.Riemann24

theorem pivot_189 : (4 : ℕ)^3 + 5^3 = 189 ∧ 189 = 7*27 := by decide

theorem differentiel_cubique (a : ℝ) :
    a^3 + (9-a)^3 - 189 = 27*(a-4)*(a-5) := by ring

theorem restitution_centre (a : ℝ) :
    a^3 + (9-a)^3 = 729/4 + 27*(a-9/2)^2 := by ring

theorem centre_unique (a : ℝ) :
    a^3 + (9-a)^3 = 729/4 ↔ a = 9/2 := by
  rw [restitution_centre]
  constructor
  · intro h
    by_contra hn
    have hp : 0 < (a-9/2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith
  · intro h
    rw [h]
    ring

theorem bord_discret (a : ℤ) : 189 ≤ a^3 + (9-a)^3 := by
  have h : a ≤ 4 ∨ 5 ≤ a := by omega
  have hp : 0 ≤ (a-4)*(a-5) := by
    rcases h with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have he : a^3+(9-a)^3 = 189+27*((a-4)*(a-5)) := by ring
  rw [he]
  linarith

theorem ecart_discret_continu : (189 : ℚ) - 729/4 = 27/4 := by norm_num

theorem projection_carree_du_tour (q k : ℤ) :
    (q*k+1)^2 = q*(q*k^2+2*k)+1 := by ring

theorem projection_cubique_du_tour (q k : ℤ) :
    (q*k+1)^3 = q*(q^2*k^3+3*q*k^2+3*k)+1 := by ring

theorem pascal_des_tours (q k : ℤ) :
    (q*k+1)^7 = q*(q^6*k^7+7*q^5*k^6+21*q^4*k^5+35*q^3*k^4+
      35*q^2*k^3+21*q*k^2+7*k)+1 := by ring

#print axioms pivot_189
#print axioms differentiel_cubique
#print axioms restitution_centre
#print axioms centre_unique
#print axioms bord_discret
#print axioms ecart_discret_continu
#print axioms projection_carree_du_tour
#print axioms projection_cubique_du_tour
#print axioms pascal_des_tours
end Bastos.ARC.Riemann24
