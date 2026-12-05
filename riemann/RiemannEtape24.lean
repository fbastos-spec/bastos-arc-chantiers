/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 24: pivot 189 and restitution of the turns.
Corpus: Filipe Bastos. CC BY 4.0. Compiled (CI, 4 December 2026).
-/
import Mathlib

namespace Bastos.ARC.Riemann24

theorem pivot_189 : (4 : ℕ)^3 + 5^3 = 189 ∧ 189 = 7*27 := by decide

theorem cubic_differential (a : ℝ) :
    a^3 + (9-a)^3 - 189 = 27*(a-4)*(a-5) := by ring

theorem restitution_of_centre (a : ℝ) :
    a^3 + (9-a)^3 = 729/4 + 27*(a-9/2)^2 := by ring

theorem unique_centre (a : ℝ) :
    a^3 + (9-a)^3 = 729/4 ↔ a = 9/2 := by
  rw [restitution_of_centre]
  constructor
  · intro h
    by_contra hn
    have hp : 0 < (a-9/2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    linarith
  · intro h
    rw [h]
    ring

theorem discrete_boundary (a : ℤ) : 189 ≤ a^3 + (9-a)^3 := by
  have h : a ≤ 4 ∨ 5 ≤ a := by omega
  have hp : 0 ≤ (a-4)*(a-5) := by
    rcases h with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have he : a^3+(9-a)^3 = 189+27*((a-4)*(a-5)) := by ring
  rw [he]
  linarith

theorem discrete_continuous_gap : (189 : ℚ) - 729/4 = 27/4 := by norm_num

theorem square_projection_of_turn (q k : ℤ) :
    (q*k+1)^2 = q*(q*k^2+2*k)+1 := by ring

theorem cubic_projection_of_turn (q k : ℤ) :
    (q*k+1)^3 = q*(q^2*k^3+3*q*k^2+3*k)+1 := by ring

theorem pascal_of_turns (q k : ℤ) :
    (q*k+1)^7 = q*(q^6*k^7+7*q^5*k^6+21*q^4*k^5+35*q^3*k^4+
      35*q^2*k^3+21*q*k^2+7*k)+1 := by ring

#print axioms pivot_189
#print axioms cubic_differential
#print axioms restitution_of_centre
#print axioms unique_centre
#print axioms discrete_boundary
#print axioms discrete_continuous_gap
#print axioms square_projection_of_turn
#print axioms cubic_projection_of_turn
#print axioms pascal_of_turns
-- French names kept as aliases (cited in earlier documents).
alias differentiel_cubique := cubic_differential
alias restitution_centre := restitution_of_centre
alias centre_unique := unique_centre
alias bord_discret := discrete_boundary
alias ecart_discret_continu := discrete_continuous_gap
alias projection_carree_du_tour := square_projection_of_turn
alias projection_cubique_du_tour := cubic_projection_of_turn
alias pascal_des_tours := pascal_of_turns

end Bastos.ARC.Riemann24
