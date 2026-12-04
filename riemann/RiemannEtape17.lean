/- Bastos.ARC — Étape 17 : réunion des tours indépendants.
   Auteur du corpus : Filipe Bastos. Formalisation proposée ; compilée (CI, 4 décembre 2026). -/
import RiemannEtape16

namespace Bastos.ARC.Riemann17
open Riemann16

/-- Le rectangle conserve les tours indépendants des deux fondateurs. -/
def rectangle {R : Type*} [CommRing R] (x y : R) (m n : ℕ) : R :=
  (1 + restitution x m) * (1 + restitution y n)

/-- La double compensation laisse les quatre coins du rectangle. -/
theorem quatre_coins {R : Type*} [CommRing R] (x y : R) (m n : ℕ) :
    (1 - x) * (1 - y) * rectangle x y m n =
      (1 - x ^ (m + 1)) * (1 - y ^ (n + 1)) := by
  have hx : (1 - x) * (1 + restitution x m) = 1 - x ^ (m + 1) := by
    rw [mul_add, mul_one, compensation_des_bords]
    ring
  have hy : (1 - y) * (1 + restitution y n) = 1 - y ^ (n + 1) := by
    rw [mul_add, mul_one, compensation_des_bords]
    ring
  unfold rectangle
  calc
    _ = ((1 - x) * (1 + restitution x m)) * ((1 - y) * (1 + restitution y n)) := by ring
    _ = _ := by rw [hx, hy]

/-- La réunion sépare le siège, les deux rails et leur interaction. -/
theorem separation_des_familles {R : Type*} [CommRing R] (x y : R) (m n : ℕ) :
    rectangle x y m n = 1 + restitution x m + restitution y n +
      restitution x m * restitution y n := by
  unfold rectangle
  ring

/-- Exclusion locale : le rectangle ne s'annule pas si ses bords ne se ferment pas. -/
theorem exclusion_rectangle {K : Type*} [Field K] (x y : K) (m n : ℕ)
    (hx : x ^ (m + 1) ≠ 1) (hy : y ^ (n + 1) ≠ 1) : rectangle x y m n ≠ 0 := by
  intro hz
  have h := quatre_coins x y m n
  rw [hz, mul_zero] at h
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx)) (sub_ne_zero.mpr (Ne.symm hy))) h.symm

/-- La diagonale des tours est la puissance de la delfine. -/
theorem diagonale {R : Type*} [CommRing R] (x y : R) (r : ℕ) :
    (x * y) ^ r = x ^ r * y ^ r := mul_pow x y r

end Bastos.ARC.Riemann17

#print axioms Bastos.ARC.Riemann17.quatre_coins
#print axioms Bastos.ARC.Riemann17.separation_des_familles
#print axioms Bastos.ARC.Riemann17.exclusion_rectangle
#print axioms Bastos.ARC.Riemann17.diagonale
