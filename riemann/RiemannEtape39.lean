/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/

import Mathlib

/-!
# Step 39 · The rules of the 234 / 567 / 891 tile, and what Robin keeps of the integers

The rules of the tile 234 / 567 / 891 are the product table of the two rails: left × left and
right × right land on the right, left × right lands on the left. The reduced modulus of their proof,
1 680, has auxiliary prime 839 = 840 − 1, and 840 = 24 × 35. And the divisor sum σ, the
only arithmetic function in Robin's criterion, keeps the delfines: σ(35) = 48 = 2 × 24,
whereas von Mangoldt is 0 there.
-/

namespace Bastos.ARC.Riemann39

open ArithmeticFunction

/-- **The rules of the tile.** -/
theorem tile_rules (a b : ℕ) :
    (a % 6 = 5 → b % 6 = 5 → a * b % 6 = 1) ∧
    (a % 6 = 1 → b % 6 = 1 → a * b % 6 = 1) ∧
    (a % 6 = 5 → b % 6 = 1 → a * b % 6 = 5) := by
  refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩ <;>
    (rw [Nat.mul_mod, ha, hb]; try norm_num)

/-- **Their reduced modulus and its auxiliary prime.** 1 680 = 2 × 24 × 35; its auxiliary
prime 839 = 1 680 / 2 − 1 is prime, and 840 = 24 × 35. -/
theorem reduced_modulus :
    (1680 : ℕ) = 2 * 24 * 35 ∧ 1680 / 2 - 1 = 839 ∧ Nat.Prime 839 ∧ (840 : ℕ) = 24 * 35 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **σ keeps the delfines, Λ erases them.** -/
theorem sigma_keeps_35 : sigma 1 35 = 48 ∧ (48 : ℕ) = 2 * 24 ∧ vonMangoldt 35 = 0 := by
  refine ⟨by first | rfl | decide | (simp [sigma_apply]; rfl), by norm_num, ?_⟩
  rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, ⟨_, _⟩, hu⟩
  have h5 := hu 5 ⟨by norm_num, by norm_num⟩
  have h7 := hu 7 ⟨by norm_num, by norm_num⟩
  omega

/-- The divisor sum of 24. -/
theorem sigma_of_24 : sigma 1 24 = 60 := by
  first | rfl | decide | (simp [sigma_apply]; rfl)

-- French names kept as aliases (cited in earlier documents).
alias regles_du_pave := tile_rules
alias module_reduit := reduced_modulus
alias sigma_garde_le_35 := sigma_keeps_35
alias sigma_du_24 := sigma_of_24

end Bastos.ARC.Riemann39

#print axioms Bastos.ARC.Riemann39.tile_rules
#print axioms Bastos.ARC.Riemann39.reduced_modulus
#print axioms Bastos.ARC.Riemann39.sigma_keeps_35
#print axioms Bastos.ARC.Riemann39.sigma_of_24
