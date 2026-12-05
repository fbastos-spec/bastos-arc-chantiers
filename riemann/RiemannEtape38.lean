/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/

import Mathlib

/-!
# Step 38 · The 3 always needs its half

The 3 enters the 2 only through the 1 and its half: 3 = 2 × (1 + ½). And this holds for all
its powers: no power of 3 splits exactly in two, each is written 2q + 1, and its half always
carries the half. No power of 2 divides a power of 3.
-/

namespace Bastos.ARC.Riemann38

/-- The 3 in the 2: the 1 and its half; what separates them is the 1; the centre of the cadastre is
three times « the 1 and its half ». -/
theorem three_in_two :
    (3 : ℚ) = 2 * (1 + 1 / 2) ∧ (3 : ℕ) - 2 = 1 ∧ (9 : ℚ) / 2 = 3 * (1 + 1 / 2) := by
  norm_num

/-- **Every power of 3 is written 2q + 1.** -/
theorem power_of_three_odd (m : ℕ) : ∃ q : ℕ, 3 ^ m = 2 * q + 1 := by
  obtain ⟨q, hq⟩ := Odd.pow (n := m) (show Odd (3 : ℕ) from ⟨1, by norm_num⟩)
  exact ⟨q, hq⟩

/-- **The 3 always needs its half.** Half of every power of 3 is an integer plus
one half. -/
theorem three_needs_its_half (m : ℕ) : ∃ q : ℕ, ((3 : ℚ) ^ m) / 2 = q + 1 / 2 := by
  obtain ⟨q, hq⟩ := power_of_three_odd m
  refine ⟨q, ?_⟩
  have h : ((3 : ℚ) ^ m) = 2 * q + 1 := by exact_mod_cast hq
  rw [h]
  ring

/-- **No power of 2 divides a power of 3.** -/
theorem two_never_divides (m k : ℕ) (hk : k ≠ 0) : ¬ (2 ^ k ∣ 3 ^ m) := by
  intro h
  have h2 : 2 ∣ 3 ^ m := (dvd_pow_self 2 hk).trans h
  obtain ⟨q, hq⟩ := power_of_three_odd m
  omega

-- French names kept as aliases (cited in earlier documents).
alias trois_dans_deux := three_in_two
alias puissance_du_trois_impaire := power_of_three_odd
alias trois_a_besoin_de_sa_demie := three_needs_its_half
alias deux_n_entre_jamais := two_never_divides

end Bastos.ARC.Riemann38

#print axioms Bastos.ARC.Riemann38.three_in_two
#print axioms Bastos.ARC.Riemann38.power_of_three_odd
#print axioms Bastos.ARC.Riemann38.three_needs_its_half
#print axioms Bastos.ARC.Riemann38.two_never_divides
