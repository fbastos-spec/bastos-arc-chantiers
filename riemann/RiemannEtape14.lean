/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 14: the genealogy behind the square.
Formalisation proposed by OpenAI; Compiled (CI, 4 December 2026).
-/
import RiemannEtape13

namespace Bastos.ARC.Riemann14
open ArithmeticFunction

/-- No new prime founder is born in the projection. -/
theorem exact_genealogy (p q a r : ℕ) (ha : a.Prime) :
    a ∣ (p * q) ^ (r + 1) ↔ a ∣ p ∨ a ∣ q := by
  constructor
  · intro h
    exact ha.dvd_mul.mp (ha.dvd_of_dvd_pow h)
  · intro h
    obtain ⟨hp, hq⟩ := Riemann13.founders_preserved p q r
    rcases h with h | h
    · exact h.trans hp
    · exact h.trans hq

/-- The list of prime founders is invariant between two positive turns. -/
theorem genealogy_returns (p q a r t : ℕ) (ha : a.Prime) :
    a ∣ (p * q) ^ (r + 1) ↔ a ∣ (p * q) ^ (t + 1) := by
  exact (exact_genealogy p q a r ha).trans
    (exact_genealogy p q a t ha).symm

/-- A square made of two distinct primes stays invisible to von Mangoldt. -/
theorem delfine_square (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : vonMangoldt (((p * q) ^ (r + 1)) ^ 2) = 0 := by
  rw [Riemann13.even_projection]
  have h : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  rw [h]
  exact Riemann13.delfine_powers p q (2 * r + 1) hp hq hne

/-- Two founders preserved and a square witness, simultaneously. -/
theorem square_and_genealogy (p q r : ℕ) :
    ∃ x : ℕ, x ^ 2 = (p * q) ^ (2 * (r + 1)) ∧ p ∣ x ∧ q ∣ x := by
  exact ⟨(p * q) ^ (r + 1), Riemann13.even_projection (p * q) (r + 1),
    Riemann13.founders_preserved p q r⟩

-- French names kept as aliases (cited in earlier documents).
alias genealogie_exacte := exact_genealogy
alias retour_genealogique := genealogy_returns
alias carre_delfine := delfine_square
alias carre_et_genealogie := square_and_genealogy

end Bastos.ARC.Riemann14

#print axioms Bastos.ARC.Riemann14.exact_genealogy
#print axioms Bastos.ARC.Riemann14.genealogy_returns
#print axioms Bastos.ARC.Riemann14.delfine_square
#print axioms Bastos.ARC.Riemann14.square_and_genealogy
