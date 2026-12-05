/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 15: double extinction and preservation of the founders.
Formalisation proposed by OpenAI; Compiled (CI, 4 December 2026).
-/
import RiemannEtape14

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Bastos.ARC.Riemann15

/-- From the second turn on, a square of the founder divides the projection. -/
theorem square_witness (p q r : ℕ) : p * p ∣ (p * q) ^ (r + 2) := by
  rw [pow_add, pow_two]
  refine ⟨(p * q) ^ r * q * q, ?_⟩
  ring

/-- The Möbius reading is extinguished from the second turn on. -/
theorem mobius_extinction (p q r : ℕ) (hp : p.Prime) :
    μ ((p * q) ^ (r + 2)) = 0 := by
  by_contra h
  have hs := moebius_ne_zero_iff_squarefree.mp h
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  exact hs p hp (square_witness p q r)

/-- Both weights are extinguished, but both founders remain. -/
theorem delfines_double_extinction (p q r : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) :
    μ ((p * q) ^ (r + 2)) = 0 ∧
    vonMangoldt ((p * q) ^ (r + 2)) = 0 ∧
    (p ∣ (p * q) ^ (r + 2) ∧ q ∣ (p * q) ^ (r + 2)) := by
  exact ⟨mobius_extinction p q r hp,
    Riemann13.delfine_powers p q (r + 1) hp hq hne,
    Riemann13.founders_preserved p q (r + 1)⟩

/-- The doubly null weight does not distinguish the genealogies 35 and 55. -/
theorem identical_readings (r : ℕ) :
    μ (35 ^ (r + 2)) = μ (55 ^ (r + 2)) ∧
    vonMangoldt (35 ^ (r + 2)) = vonMangoldt (55 ^ (r + 2)) := by
  have h35 := delfines_double_extinction 5 7 r (by norm_num) (by norm_num) (by norm_num)
  have h55 := delfines_double_extinction 5 11 r (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h35.1.trans h55.1.symm, h35.2.1.trans h55.2.1.symm⟩

-- French names kept as aliases (cited in earlier documents).
alias temoin_carre := square_witness
alias extinction_moebius := mobius_extinction
alias double_extinction_delfines := delfines_double_extinction
alias lectures_identiques := identical_readings

end Bastos.ARC.Riemann15

#print axioms Bastos.ARC.Riemann15.square_witness
#print axioms Bastos.ARC.Riemann15.mobius_extinction
#print axioms Bastos.ARC.Riemann15.delfines_double_extinction
#print axioms Bastos.ARC.Riemann15.identical_readings
