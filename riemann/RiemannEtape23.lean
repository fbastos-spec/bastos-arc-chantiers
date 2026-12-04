/- Bastos.ARC — Étape 23 : centre, miroir et information perdue.
   Corpus : Filipe Bastos. Compilée (CI, 4 décembre 2026). CC BY 4.0. -/
import Mathlib

namespace Bastos.ARC.Riemann23

/-- Le rapport des deux positions est unitaire exactement au centre. -/
theorem centre_par_equilibre_des_rapports (n k : ℚ) (hk : k + 1 ≠ 0) :
    (2*n+1-k)/(k+1) = 1 ↔ k = n := by
  rw [div_eq_iff hk]
  constructor <;> intro h <;> linarith

/-- La lecture du miroir conserve la somme, mais pas l'écart. -/
theorem miroir_somme (c t : ℚ) : (c-t)+(c+t) = 2*c := by ring

theorem miroir_non_injectif (c : ℚ) :
    ∃ x y : ℚ, x ≠ y ∧ x+(2*c-x) = y+(2*c-y) := by
  refine ⟨c, c+1, ?_, ?_⟩
  · intro h
    linarith
  · ring

/-- La seconde lecture restitue l'écart signé. -/
theorem restitution_du_centre (c t : ℚ) :
    ((c+t)-(c-t))/2 = t := by ring

/-- Le carré de l'écart distingue une paire du point fixe. -/
theorem centre_par_second_moment (c t : ℚ) :
    (c-t)^2+(c+t)^2 = 2*c^2 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht
    have hp : 0 < t^2 := sq_pos_of_ne_zero ht
    nlinarith
  · intro h
    rw [h]
    ring

/-- Même adresse, généalogies différentes : témoin explicite. -/
theorem adresse_non_injective :
    (1 : ℕ) ≠ 18481 ∧ 18481 = 18480*1+1 ∧
    1 % 18480 = 18481 % 18480 := by decide

#print axioms centre_par_equilibre_des_rapports
#print axioms miroir_somme
#print axioms miroir_non_injectif
#print axioms restitution_du_centre
#print axioms centre_par_second_moment
#print axioms adresse_non_injective
end Bastos.ARC.Riemann23
