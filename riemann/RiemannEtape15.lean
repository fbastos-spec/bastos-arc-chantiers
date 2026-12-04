/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC — Étape 15 : double extinction et conservation des fondateurs.
Formalisation proposée par OpenAI ; compilée (CI, 4 décembre 2026).
-/
import RiemannEtape14

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Bastos.ARC.Riemann15

/-- À partir du deuxième tour, un carré du fondateur divise la projection. -/
theorem temoin_carre (p q r : ℕ) : p * p ∣ (p * q) ^ (r + 2) := by
  rw [pow_add, pow_two]
  refine ⟨(p * q) ^ r * q * q, ?_⟩
  ring

/-- La lecture de Möbius s'éteint à partir du deuxième tour. -/
theorem extinction_moebius (p q r : ℕ) (hp : p.Prime) :
    μ ((p * q) ^ (r + 2)) = 0 := by
  by_contra h
  have hs := moebius_ne_zero_iff_squarefree.mp h
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  exact hs p hp (temoin_carre p q r)

/-- Les deux poids s'éteignent, mais les deux fondateurs demeurent. -/
theorem double_extinction_delfines (p q r : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) :
    μ ((p * q) ^ (r + 2)) = 0 ∧
    vonMangoldt ((p * q) ^ (r + 2)) = 0 ∧
    (p ∣ (p * q) ^ (r + 2) ∧ q ∣ (p * q) ^ (r + 2)) := by
  exact ⟨extinction_moebius p q r hp,
    Riemann13.puissances_delfines p q (r + 1) hp hq hne,
    Riemann13.fondateurs_conserves p q (r + 1)⟩

/-- Le poids doublement nul ne distingue pas les généalogies 35 et 55. -/
theorem lectures_identiques (r : ℕ) :
    μ (35 ^ (r + 2)) = μ (55 ^ (r + 2)) ∧
    vonMangoldt (35 ^ (r + 2)) = vonMangoldt (55 ^ (r + 2)) := by
  have h35 := double_extinction_delfines 5 7 r (by norm_num) (by norm_num) (by norm_num)
  have h55 := double_extinction_delfines 5 11 r (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h35.1.trans h55.1.symm, h35.2.1.trans h55.2.1.symm⟩

end Bastos.ARC.Riemann15

#print axioms Bastos.ARC.Riemann15.temoin_carre
#print axioms Bastos.ARC.Riemann15.extinction_moebius
#print axioms Bastos.ARC.Riemann15.double_extinction_delfines
#print axioms Bastos.ARC.Riemann15.lectures_identiques
