import Mathlib

/-!
# Étape 38 — Le 3 a toujours besoin de sa demie

Le 3 ne rentre dans le 2 que par le 1 et sa demie : 3 = 2 × (1 + ½). Et cela vaut pour toutes
ses puissances : aucune puissance du 3 ne se partage exactement en deux, chacune s'écrit
2q + 1, et sa moitié porte toujours la demie. Aucune puissance du 2 n'entre dans une puissance du 3.
-/

namespace Bastos.ARC.Riemann38

/-- Le 3 dans le 2 : le 1 et sa demie ; ce qui les sépare est le 1 ; le centre du cadastre est
trois fois « le 1 et sa demie ». -/
theorem trois_dans_deux :
    (3 : ℚ) = 2 * (1 + 1 / 2) ∧ (3 : ℕ) - 2 = 1 ∧ (9 : ℚ) / 2 = 3 * (1 + 1 / 2) := by
  norm_num

/-- **Toute puissance du 3 s'écrit 2q + 1.** -/
theorem puissance_du_trois_impaire (m : ℕ) : ∃ q : ℕ, 3 ^ m = 2 * q + 1 := by
  obtain ⟨q, hq⟩ := Odd.pow (n := m) (show Odd (3 : ℕ) from ⟨1, by norm_num⟩)
  exact ⟨q, hq⟩

/-- **Le 3 a toujours besoin de sa demie.** La moitié de toute puissance du 3 est un entier plus
un demi. -/
theorem trois_a_besoin_de_sa_demie (m : ℕ) : ∃ q : ℕ, ((3 : ℚ) ^ m) / 2 = q + 1 / 2 := by
  obtain ⟨q, hq⟩ := puissance_du_trois_impaire m
  refine ⟨q, ?_⟩
  have h : ((3 : ℚ) ^ m) = 2 * q + 1 := by exact_mod_cast hq
  rw [h]
  ring

/-- **Aucune puissance du 2 n'entre dans une puissance du 3.** -/
theorem deux_n_entre_jamais (m k : ℕ) (hk : k ≠ 0) : ¬ (2 ^ k ∣ 3 ^ m) := by
  intro h
  have h2 : 2 ∣ 3 ^ m := (dvd_pow_self 2 hk).trans h
  obtain ⟨q, hq⟩ := puissance_du_trois_impaire m
  omega

end Bastos.ARC.Riemann38

#print axioms Bastos.ARC.Riemann38.trois_dans_deux
#print axioms Bastos.ARC.Riemann38.puissance_du_trois_impaire
#print axioms Bastos.ARC.Riemann38.trois_a_besoin_de_sa_demie
#print axioms Bastos.ARC.Riemann38.deux_n_entre_jamais
