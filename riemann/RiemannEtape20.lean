/- Bastos.ARC — Étape 20 : soustraction trinitaire des échelles.
   Auteur du corpus : Filipe Bastos.
   Sources : The Trinitarian Subtraction (mai 2026),
   Le cube est triangulaire (novembre 2026), étape 19.
   Formalisation proposée ; compilée (CI, 4 décembre 2026). -/
import RiemannEtape19

namespace Bastos.ARC.Riemann20
open Bastos.ARC.Riemann19

def F (k : ℚ) : ℚ := tetra (6*k-1)
def delta (a k : ℚ) : ℚ := F (a*k) - a^3 * F k

theorem soustraction_trinitaire (a k : ℚ) :
    delta a k = a*k*(a-1)*(a+1) := by
  unfold delta F
  rw [projection_tetraedrique, projection_tetraedrique]
  ring

theorem trois_positions_consecutives (a k : ℚ) :
    delta (a+1) k = k*a*(a+1)*(a+2) := by
  rw [soustraction_trinitaire]
  ring

theorem fondation_du_differentiel (a k : ℚ) :
    delta (a+1) k = 6*k*tetra a := by
  rw [trois_positions_consecutives]
  unfold tetra
  ring

theorem triplement_du_tetraedre (k : ℚ) :
    delta 3 k = 24*k := by
  rw [soustraction_trinitaire]
  ring

theorem rang_restitue (k : ℚ) : delta 3 k / 24 = k := by
  rw [triplement_du_tetraedre]
  ring

theorem composition_des_echelles (a b k : ℚ) :
    delta (a*b) k = delta a (b*k) + a^3 * delta b k := by
  simp only [soustraction_trinitaire]
  ring

theorem differentiel_positif (a k : ℚ) (ha : 1 < a) (hk : 0 < k) :
    0 < delta a k := by
  rw [soustraction_trinitaire]
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a-1 := by linarith
  have ha2 : 0 < a+1 := by linarith
  positivity

theorem retour_24 (k : ℚ) : delta 9 k = 30 * delta 3 k := by
  rw [soustraction_trinitaire, triplement_du_tetraedre]
  ring

#print axioms soustraction_trinitaire
#print axioms trois_positions_consecutives
#print axioms fondation_du_differentiel
#print axioms triplement_du_tetraedre
#print axioms rang_restitue
#print axioms composition_des_echelles
#print axioms differentiel_positif
#print axioms retour_24
end Bastos.ARC.Riemann20
