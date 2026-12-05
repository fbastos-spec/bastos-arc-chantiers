/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 23: centre, mirror and lost information.
Corpus: Filipe Bastos. Compiled (CI, 4 December 2026). CC BY 4.0.
-/
import Mathlib

namespace Bastos.ARC.Riemann23

/-- The ratio of the two positions is one exactly at the centre. -/
theorem centre_by_ratio_balance (n k : ℚ) (hk : k + 1 ≠ 0) :
    (2*n+1-k)/(k+1) = 1 ↔ k = n := by
  rw [div_eq_iff hk]
  constructor <;> intro h <;> linarith

/-- The mirror reading keeps the sum, but not the gap. -/
theorem mirror_sum (c t : ℚ) : (c-t)+(c+t) = 2*c := by ring

theorem mirror_not_injective (c : ℚ) :
    ∃ x y : ℚ, x ≠ y ∧ x+(2*c-x) = y+(2*c-y) := by
  refine ⟨c, c+1, ?_, ?_⟩
  · intro h
    linarith
  · ring

/-- The second reading restores the signed gap. -/
theorem centre_restitution (c t : ℚ) :
    ((c+t)-(c-t))/2 = t := by ring

/-- The square of the gap distinguishes a pair from the fixed point. -/
theorem centre_by_second_moment (c t : ℚ) :
    (c-t)^2+(c+t)^2 = 2*c^2 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht
    have hp : 0 < t^2 := sq_pos_of_ne_zero ht
    nlinarith
  · intro h
    rw [h]
    ring

/-- Same address, different genealogies: an explicit witness. -/
theorem address_not_injective :
    (1 : ℕ) ≠ 18481 ∧ 18481 = 18480*1+1 ∧
    1 % 18480 = 18481 % 18480 := by decide

#print axioms centre_by_ratio_balance
#print axioms mirror_sum
#print axioms mirror_not_injective
#print axioms centre_restitution
#print axioms centre_by_second_moment
#print axioms address_not_injective
-- French names kept as aliases (cited in earlier documents).
alias centre_par_equilibre_des_rapports := centre_by_ratio_balance
alias miroir_somme := mirror_sum
alias miroir_non_injectif := mirror_not_injective
alias restitution_du_centre := centre_restitution
alias centre_par_second_moment := centre_by_second_moment
alias adresse_non_injective := address_not_injective

end Bastos.ARC.Riemann23
