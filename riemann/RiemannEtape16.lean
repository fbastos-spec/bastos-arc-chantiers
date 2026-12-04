/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC — Étape 16 : restitution des delfines et conservation des bords.
Formalisation assistée par OpenAI. Non compilée.
-/
import RiemannEtape15

namespace Bastos.ARC.Riemann16

/-- Les N premiers tours, sans effacer le premier. -/
def restitution {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 0
  | n + 1 => restitution x n + x ^ (n + 1)

/-- La compensation conserve exactement les deux bords. -/
theorem compensation_des_bords {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 - x) * restitution x n = x - x ^ (n + 1) := by
  induction n with
  | zero => simp [restitution]
  | succ n ih =>
    rw [restitution, mul_add, ih, pow_succ x (n + 1)]
    ring

/-- La restitution se concatène sans perdre les témoins de tour. -/
theorem reunion_des_tours {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    restitution x (m + n) = restitution x m + x ^ m * restitution x n := by
  induction n with
  | zero => simp [restitution]
  | succ n ih =>
    rw [Nat.add_succ, restitution, restitution, ih]
    rw [show m + n + 1 = m + (n + 1) by omega, pow_add]
    ring

/-- La famille est non nulle lorsque le premier tour est non nul
    et que le dernier facteur ne revient pas à un. -/
theorem restitution_non_nulle {K : Type*} [Field K] (x : K) (n : ℕ)
    (hx : x ≠ 0) (hn : x ^ n ≠ 1) : restitution x n ≠ 0 := by
  intro hz
  have h := compensation_des_bords x n
  rw [hz, mul_zero, pow_succ] at h
  have he : x * (1 - x ^ n) = 0 := by
    linear_combination -h
  exact hn (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)).symm

/-- Raccord fini à la famille dont les deux poids s'éteignent. -/
theorem restitution_et_extinction (p q r n : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (x : ℂ) :
    ArithmeticFunction.moebius ((p * q) ^ (r + 2)) = 0 ∧
    ArithmeticFunction.vonMangoldt ((p * q) ^ (r + 2)) = 0 ∧
    (1 - x) * restitution x n = x - x ^ (n + 1) := by
  have h := Riemann15.double_extinction_delfines p q r hp hq hne
  exact ⟨h.1, h.2.1, compensation_des_bords x n⟩

end Bastos.ARC.Riemann16

#print axioms Bastos.ARC.Riemann16.compensation_des_bords
#print axioms Bastos.ARC.Riemann16.reunion_des_tours
#print axioms Bastos.ARC.Riemann16.restitution_non_nulle
#print axioms Bastos.ARC.Riemann16.restitution_et_extinction
