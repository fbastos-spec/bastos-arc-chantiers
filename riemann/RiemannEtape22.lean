/- Bastos.ARC — Étape 22 : Tous les chemins mènent à 35.
   Corpus : Filipe Bastos. CC BY 4.0. Compilée (CI, 4 décembre 2026). -/
import Mathlib

namespace Bastos.ARC.Riemann22

theorem pascal_centre_general (n : ℕ) :
    (2*n+1).choose n = (2*n+1).choose (n+1) := by
  have h : n ≤ 2*n+1 := by omega
  have he : 2*n+1-n = n+1 := by omega
  simpa only [he] using (Nat.choose_symm h).symm

theorem pascal_centre_35 : Nat.choose 7 3 = 35 ∧ Nat.choose 7 4 = 35 := by decide

theorem miroir_quatre_cinq : (4 : ℚ) + 5 = 9 ∧ (4+5 : ℚ)/2 = 9/2 := by norm_num

theorem tetraedre_pascal : Nat.choose 7 3 = 5*6*7/6 := by decide

theorem delfine_fondatrice : (35 : ℕ) = 5*7 ∧ 35+1 = 6^2 := by decide

theorem battement_des_deux_rails (k : ℤ) :
    (6*k-1)*(6*k+1) = 36*k^2-1 := by ring

theorem tour_18480_porte_24_35 : (18480 : ℕ) = 2*24*35*11 ∧
    9239+1 = 24*35*11 := by decide

/-- Les deux adresses gardent leur témoin de tour. -/
theorem adresses (j k : ℤ) :
    18480*j+9239 = 24*35*11*(2*j+1)-1 ∧
    18480*k+1 = 24*35*11*(2*k)+1 := by constructor <;> ring

/-- Le battement est divisible par 24 pour tout carré d'un rail premier à 6. -/
theorem battement_24 (k : ℤ) :
    (∃ t : ℤ, (6*k+1)^2 = 24*t+1) ∧
    (∃ t : ℤ, (6*k-1)^2 = 24*t+1) := by
  let m := k / 2
  have h : k = 2*m ∨ k = 2*m+1 := by dsimp [m]; omega
  rcases h with h | h
  · constructor
    · exact ⟨6*m^2+m, by rw [h]; ring⟩
    · exact ⟨6*m^2-m, by rw [h]; ring⟩
  · constructor
    · exact ⟨6*m^2+7*m+2, by rw [h]; ring⟩
    · exact ⟨6*m^2+5*m+1, by rw [h]; ring⟩

#print axioms pascal_centre_general
#print axioms pascal_centre_35
#print axioms miroir_quatre_cinq
#print axioms tetraedre_pascal
#print axioms delfine_fondatrice
#print axioms battement_des_deux_rails
#print axioms tour_18480_porte_24_35
#print axioms adresses
#print axioms battement_24
end Bastos.ARC.Riemann22
