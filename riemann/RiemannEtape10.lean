/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 10: the zero of a pair is its empty centre.
(a) `zero_of_the_pair`: the gap between x and its inverse 9 − x vanishes only at 4.5, which is not an address.
(b) `pair_in_the_strip`: the same pair at the scale of the strip: s and 1 − s close only at the half.
(c) `zeros_come_in_pairs`: if s is a zero, its inverse 1 − s is one too (Riemann, 1859).
Source: Le Zéro non construisible, §1; Volume 5, [4.1] and [4.2]; ARC_compensation, sections 16 and 18.
-/
import Mathlib

namespace Bastos.ARC.Riemann10

/-- (a) The zero of a pair is at the centre 4.5. -/
theorem zero_of_the_pair (x : ℝ) : x - (9 - x) = 0 ↔ x = 9 / 2 := by
  constructor <;> intro h <;> linarith

/-- (a) The centre is not an address. -/
theorem centre_not_an_address : ¬ ∃ n : ℕ, (n : ℝ) = 9 / 2 := by
  rintro ⟨n, h⟩
  have h2 : (2 * n : ℝ) = 9 := by linarith
  have h3 : 2 * n = 9 := by exact_mod_cast h2
  omega

/-- (b) In the strip, s and 1 − s close only at the half. -/
theorem pair_in_the_strip (s : ℂ) : s.re - (1 - s).re = 0 ↔ s.re = 1 / 2 := by
  simp only [Complex.sub_re, Complex.one_re]
  constructor <;> intro h <;> linarith

/-- (b) The half is the centre 4.5 brought back onto 9. -/
theorem half_is_the_centre : (9 / 2 : ℝ) / 9 = 1 / 2 := by norm_num

/-- (c) Zeros come in pairs around the centre. -/
theorem zeros_come_in_pairs (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) (h : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  rw [riemannZeta_one_sub hs hs', h, mul_zero]

-- French names kept as aliases (cited in earlier documents).
alias zero_de_la_paire := zero_of_the_pair
alias centre_hors_adresse := centre_not_an_address
alias paire_dans_la_bande := pair_in_the_strip
alias demi_est_le_centre := half_is_the_centre
alias paire_des_zeros := zeros_come_in_pairs

end Bastos.ARC.Riemann10

#print axioms Bastos.ARC.Riemann10.zero_of_the_pair
#print axioms Bastos.ARC.Riemann10.centre_not_an_address
#print axioms Bastos.ARC.Riemann10.pair_in_the_strip
#print axioms Bastos.ARC.Riemann10.half_is_the_centre
#print axioms Bastos.ARC.Riemann10.zeros_come_in_pairs
