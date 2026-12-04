/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Étape 13 : conservation des deux fondateurs et extinction du poids de von Mangoldt.
Formalisation proposée par OpenAI ; compilée (CI, 4 décembre 2026).
-/
import Mathlib

namespace Bastos.ARC.Riemann13
open ArithmeticFunction

/-- Chaque fondateur demeure présent à toute échelle positive. -/
theorem fondateurs_conserves (p q r : ℕ) :
    p ∣ (p * q) ^ (r + 1) ∧ q ∣ (p * q) ^ (r + 1) := by
  rw [pow_succ]
  constructor
  · exact (dvd_mul_right p q).trans (dvd_mul_left (p * q) ((p * q) ^ r))
  · exact (dvd_mul_left q p).trans (dvd_mul_left (p * q) ((p * q) ^ r))

/-- La famille entière est absente du support de von Mangoldt. -/
theorem puissances_delfines (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : vonMangoldt ((p * q) ^ (r + 1)) = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨a, ⟨_, _⟩, hu⟩
  obtain ⟨hdp, hdq⟩ := fondateurs_conserves p q r
  exact hpq ((hu p ⟨hp, hdp⟩).trans (hu q ⟨hq, hdq⟩).symm)

/-- La famille du 35, sans borne sur le nombre de tours. -/
theorem famille_35 (r : ℕ) : vonMangoldt (35 ^ (r + 1)) = 0 := by
  exact puissances_delfines 5 7 r (by norm_num) (by norm_num) (by norm_num)

/-- Une projection paire porte explicitement son témoin de carré. -/
theorem projection_paire (d r : ℕ) : (d ^ r) ^ 2 = d ^ (2 * r) := by
  rw [← pow_mul, Nat.mul_comm r 2]

end Bastos.ARC.Riemann13

#print axioms Bastos.ARC.Riemann13.fondateurs_conserves
#print axioms Bastos.ARC.Riemann13.puissances_delfines
#print axioms Bastos.ARC.Riemann13.famille_35
#print axioms Bastos.ARC.Riemann13.projection_paire
