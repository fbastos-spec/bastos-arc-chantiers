/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC — Étape 14 : généalogie derrière le carré.
Formalisation proposée par OpenAI ; compilée (CI, 4 décembre 2026).
-/
import RiemannEtape13

namespace Bastos.ARC.Riemann14
open ArithmeticFunction

/-- Aucun fondateur premier nouveau ne naît dans la projection. -/
theorem genealogie_exacte (p q a r : ℕ) (ha : a.Prime) :
    a ∣ (p * q) ^ (r + 1) ↔ a ∣ p ∨ a ∣ q := by
  constructor
  · intro h
    exact ha.dvd_mul.mp (ha.dvd_of_dvd_pow h)
  · intro h
    obtain ⟨hp, hq⟩ := Riemann13.fondateurs_conserves p q r
    rcases h with h | h
    · exact h.trans hp
    · exact h.trans hq

/-- La liste des fondateurs premiers est invariante entre deux tours positifs. -/
theorem retour_genealogique (p q a r t : ℕ) (ha : a.Prime) :
    a ∣ (p * q) ^ (r + 1) ↔ a ∣ (p * q) ^ (t + 1) := by
  exact (genealogie_exacte p q a r ha).trans
    (genealogie_exacte p q a t ha).symm

/-- Un carré issu de deux premiers distincts reste invisible à von Mangoldt. -/
theorem carre_delfine (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : vonMangoldt (((p * q) ^ (r + 1)) ^ 2) = 0 := by
  rw [Riemann13.projection_paire]
  have h : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  rw [h]
  exact Riemann13.puissances_delfines p q (2 * r + 1) hp hq hne

/-- Deux fondateurs conservés et témoin de carré, simultanément. -/
theorem carre_et_genealogie (p q r : ℕ) :
    ∃ x : ℕ, x ^ 2 = (p * q) ^ (2 * (r + 1)) ∧ p ∣ x ∧ q ∣ x := by
  exact ⟨(p * q) ^ (r + 1), Riemann13.projection_paire (p * q) (r + 1),
    Riemann13.fondateurs_conserves p q r⟩

end Bastos.ARC.Riemann14

#print axioms Bastos.ARC.Riemann14.genealogie_exacte
#print axioms Bastos.ARC.Riemann14.retour_genealogique
#print axioms Bastos.ARC.Riemann14.carre_delfine
#print axioms Bastos.ARC.Riemann14.carre_et_genealogie
