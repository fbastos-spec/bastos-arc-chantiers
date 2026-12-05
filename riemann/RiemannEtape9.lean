/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 9: zeros below zero.
(a) `zeros_below_zero`: their zeta vanishes at −2, −4, −6, …: zeros placed in the negative.
(b) `sum_of_ones`: at s = 0, the sum 1 + 1 + 1 + … of their tool is −1/2: a sum of full places
    returned below zero.
Source: Des zéros sous zéro v1.3; the author, 23 November 2026: « des 0 dans le négatif ».
-/
import Mathlib

namespace Bastos.ARC.Riemann9

/-- (a) Their « trivial » zeros are below zero. -/
theorem zeros_below_zero (n : ℕ) :
    riemannZeta (-2 * ((n:ℂ) + 1)) = 0 ∧ (-2 * ((n:ℂ) + 1)).re < 0 := by
  refine ⟨riemannZeta_neg_two_mul_nat_add_one n, ?_⟩
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg n
  simp
  linarith

/-- (b) The sum of ones, read by their tool, is −1/2. -/
theorem sum_of_ones : riemannZeta 0 = -1 / 2 := riemannZeta_zero

-- French names kept as aliases (cited in earlier documents).
alias zeros_sous_zero := zeros_below_zero
alias somme_des_uns := sum_of_ones

end Bastos.ARC.Riemann9

#print axioms Bastos.ARC.Riemann9.zeros_below_zero
#print axioms Bastos.ARC.Riemann9.sum_of_ones
