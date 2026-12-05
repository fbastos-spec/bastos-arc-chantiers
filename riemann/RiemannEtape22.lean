/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 22: all paths lead to 35.
Corpus: Filipe Bastos. CC BY 4.0. Compiled (CI, 4 December 2026).
-/
import Mathlib

namespace Bastos.ARC.Riemann22

theorem pascal_centre_general (n : ℕ) :
    (2*n+1).choose n = (2*n+1).choose (n+1) := by
  have h : n ≤ 2*n+1 := by omega
  have he : 2*n+1-n = n+1 := by omega
  simpa only [he] using (Nat.choose_symm h).symm

theorem pascal_centre_35 : Nat.choose 7 3 = 35 ∧ Nat.choose 7 4 = 35 := by decide

theorem mirror_four_five : (4 : ℚ) + 5 = 9 ∧ (4+5 : ℚ)/2 = 9/2 := by norm_num

theorem pascal_tetrahedron : Nat.choose 7 3 = 5*6*7/6 := by decide

theorem founding_delfine : (35 : ℕ) = 5*7 ∧ 35+1 = 6^2 := by decide

theorem beat_of_two_rails (k : ℤ) :
    (6*k-1)*(6*k+1) = 36*k^2-1 := by ring

theorem block_18480_carries_24_35 : (18480 : ℕ) = 2*24*35*11 ∧
    9239+1 = 24*35*11 := by decide

/-- The two addresses keep their turn witness. -/
theorem addresses (j k : ℤ) :
    18480*j+9239 = 24*35*11*(2*j+1)-1 ∧
    18480*k+1 = 24*35*11*(2*k)+1 := by constructor <;> ring

/-- The beat is divisible by 24 for every square of a rail prime to 6. -/
theorem beat_24 (k : ℤ) :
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
#print axioms mirror_four_five
#print axioms pascal_tetrahedron
#print axioms founding_delfine
#print axioms beat_of_two_rails
#print axioms block_18480_carries_24_35
#print axioms addresses
#print axioms beat_24
-- French names kept as aliases (cited in earlier documents).
alias miroir_quatre_cinq := mirror_four_five
alias tetraedre_pascal := pascal_tetrahedron
alias delfine_fondatrice := founding_delfine
alias battement_des_deux_rails := beat_of_two_rails
alias tour_18480_porte_24_35 := block_18480_carries_24_35
alias adresses := addresses
alias battement_24 := beat_24

end Bastos.ARC.Riemann22
