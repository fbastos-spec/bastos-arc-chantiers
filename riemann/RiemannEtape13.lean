/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Step 13: the two founders are preserved, and the von Mangoldt weight is extinguished.
Formalisation proposed by OpenAI; Compiled (CI, 4 December 2026).
-/
import Mathlib

namespace Bastos.ARC.Riemann13
open ArithmeticFunction

/-- Each founder remains present at every positive scale. -/
theorem founders_preserved (p q r : ℕ) :
    p ∣ (p * q) ^ (r + 1) ∧ q ∣ (p * q) ^ (r + 1) := by
  rw [pow_succ]
  constructor
  · exact (dvd_mul_right p q).trans (dvd_mul_left (p * q) ((p * q) ^ r))
  · exact (dvd_mul_left q p).trans (dvd_mul_left (p * q) ((p * q) ^ r))

/-- The whole family is absent from the support of von Mangoldt. -/
theorem delfine_powers (p q r : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : vonMangoldt ((p * q) ^ (r + 1)) = 0 := by
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨a, ⟨_, _⟩, hu⟩
  obtain ⟨hdp, hdq⟩ := founders_preserved p q r
  exact hpq ((hu p ⟨hp, hdp⟩).trans (hu q ⟨hq, hdq⟩).symm)

/-- The family of 35, with no bound on the number of turns. -/
theorem family_35 (r : ℕ) : vonMangoldt (35 ^ (r + 1)) = 0 := by
  exact delfine_powers 5 7 r (by norm_num) (by norm_num) (by norm_num)

/-- An even projection carries its square witness explicitly. -/
theorem even_projection (d r : ℕ) : (d ^ r) ^ 2 = d ^ (2 * r) := by
  rw [← pow_mul, Nat.mul_comm r 2]

-- French names kept as aliases (cited in earlier documents).
alias fondateurs_conserves := founders_preserved
alias puissances_delfines := delfine_powers
alias famille_35 := family_35
alias projection_paire := even_projection

end Bastos.ARC.Riemann13

#print axioms Bastos.ARC.Riemann13.founders_preserved
#print axioms Bastos.ARC.Riemann13.delfine_powers
#print axioms Bastos.ARC.Riemann13.family_35
#print axioms Bastos.ARC.Riemann13.even_projection
