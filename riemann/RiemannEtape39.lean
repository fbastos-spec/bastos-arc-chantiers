import Mathlib

/-!
# Étape 39 — Les règles du pavé, et ce que Robin garde des entiers

Les règles du pavé 234 / 567 / 891 sont la table du produit des deux rails : gauche × gauche et
droite × droite tombent à droite, gauche × droite tombe à gauche. Le module réduit de leur preuve,
1 680, a pour premier auxiliaire 839 = 840 − 1, et 840 = 24 × 35. Et la somme des diviseurs σ, la
seule fonction des entiers dans le critère de Robin, garde les delfines : σ(35) = 48 = 2 × 24,
alors que von Mangoldt y vaut 0.
-/

namespace Bastos.ARC.Riemann39

open ArithmeticFunction

/-- **Les règles du pavé.** -/
theorem regles_du_pave (a b : ℕ) :
    (a % 6 = 5 → b % 6 = 5 → a * b % 6 = 1) ∧
    (a % 6 = 1 → b % 6 = 1 → a * b % 6 = 1) ∧
    (a % 6 = 5 → b % 6 = 1 → a * b % 6 = 5) := by
  refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩ <;>
    (rw [Nat.mul_mod, ha, hb]; try norm_num)

/-- **Leur module réduit et son premier auxiliaire.** 1 680 = 2 × 24 × 35 ; son premier
auxiliaire 839 = 1 680 / 2 − 1 est premier, et 840 = 24 × 35. -/
theorem module_reduit :
    (1680 : ℕ) = 2 * 24 * 35 ∧ 1680 / 2 - 1 = 839 ∧ Nat.Prime 839 ∧ (840 : ℕ) = 24 * 35 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **σ garde les delfines, Λ les efface.** -/
theorem sigma_garde_le_35 : sigma 1 35 = 48 ∧ (48 : ℕ) = 2 * 24 ∧ vonMangoldt 35 = 0 := by
  refine ⟨by first | rfl | decide | (simp [sigma_apply]; rfl), by norm_num, ?_⟩
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, ⟨_, _⟩, hu⟩
  have h5 := hu 5 ⟨by norm_num, by norm_num⟩
  have h7 := hu 7 ⟨by norm_num, by norm_num⟩
  omega

/-- La somme des diviseurs du 24. -/
theorem sigma_du_24 : sigma 1 24 = 60 := by
  first | rfl | decide | (simp [sigma_apply]; rfl)

end Bastos.ARC.Riemann39

#print axioms Bastos.ARC.Riemann39.regles_du_pave
#print axioms Bastos.ARC.Riemann39.module_reduit
#print axioms Bastos.ARC.Riemann39.sigma_garde_le_35
#print axioms Bastos.ARC.Riemann39.sigma_du_24
