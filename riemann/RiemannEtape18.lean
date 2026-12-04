/- Bastos.ARC — Étape 18 : réunion multidimensionnelle.
   Auteur du corpus : Filipe Bastos. Formalisation proposée ; compilée (CI, 4 décembre 2026). -/
import RiemannEtape17

namespace Bastos.ARC.Riemann18
open Riemann16

/-- Chaque dimension conserve son propre rang de tour. -/
def volume {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | a :: l => (1 + restitution a.1 a.2) * volume l

def compensation {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | a :: l => (1 - a.1) * compensation l

def bord {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | a :: l => (1 - a.1 ^ (a.2 + 1)) * bord l

/-- Compensation exacte dans un nombre arbitraire de dimensions. -/
theorem reunion_multidimensionnelle {R : Type*} [CommRing R]
    (l : List (R × ℕ)) : compensation l * volume l = bord l := by
  induction l with
  | nil => simp [compensation, volume, bord]
  | cons a l ih =>
    have ha : (1 - a.1) * (1 + restitution a.1 a.2) =
        1 - a.1 ^ (a.2 + 1) := by
      rw [mul_add, mul_one, compensation_des_bords]
      ring
    simp only [compensation, volume, bord]
    calc
      _ = ((1 - a.1) * (1 + restitution a.1 a.2)) *
          (compensation l * volume l) := by ring
      _ = _ := by rw [ha, ih]

/-- Le bord est non nul si chaque dimension possède un bord non nul. -/
theorem bord_non_nul {K : Type*} [Field K] (l : List (K × ℕ))
    (h : ∀ a ∈ l, a.1 ^ (a.2 + 1) ≠ 1) : bord l ≠ 0 := by
  induction l with
  | nil => simp [bord]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, b.1 ^ (b.2 + 1) ≠ 1 := by
      intro b hb
      exact h b (by simp [hb])
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) (ih hl)

/-- Exclusion pour toute réunion finie, sans hypothèse sur la limite. -/
theorem exclusion_volume {K : Type*} [Field K] (l : List (K × ℕ))
    (h : ∀ a ∈ l, a.1 ^ (a.2 + 1) ≠ 1) : volume l ≠ 0 := by
  intro hz
  have he := reunion_multidimensionnelle l
  rw [hz, mul_zero] at he
  exact bord_non_nul l h he.symm

/-- Les huit coins du cube, écrits sans effacer leurs signes. -/
theorem huit_coins {R : Type*} [CommRing R] (a b c : R) :
    (1-a)*(1-b)*(1-c) = 1-a-b-c+a*b+a*c+b*c-a*b*c := by ring

end Bastos.ARC.Riemann18

#print axioms Bastos.ARC.Riemann18.reunion_multidimensionnelle
#print axioms Bastos.ARC.Riemann18.bord_non_nul
#print axioms Bastos.ARC.Riemann18.exclusion_volume
#print axioms Bastos.ARC.Riemann18.huit_coins
