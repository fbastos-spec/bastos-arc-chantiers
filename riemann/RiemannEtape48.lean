/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
# Step 48 · The line

Author's statement (29 November 2026). On the rails in order, 5, 7, 11, 13, 17, 19, 23, 25, …,
two neighbours always sum to 6 × (rank + 2): 12, 18, 24, …, 72. The sum advances by 6 at each
step, without oscillating. The integers advance by one step; generalised (Beurling) systems such
as those of Diamond, Montgomery and Vorhauer (2006) have no such step.
-/
import Mathlib

namespace Bastos.ARC.Riemann48

/-- The rails in order: 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, … -/
def g (i : ℕ) : ℕ := if i % 2 = 0 then 3 * i + 5 else 3 * i + 4

example : (List.range 12).map g = [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37] := by decide

/-- Every term of the sequence lies on a rail. -/
theorem g_on_rails (i : ℕ) : g i % 6 = 5 ∨ g i % 6 = 1 := by
  unfold g; split_ifs <;> omega

/-- The line: two neighbours sum to 6 × (rank + 2). -/
theorem the_line (i : ℕ) : g i + g (i + 1) = 6 * (i + 2) := by
  unfold g; split_ifs <;> omega

/-- The sum advances by 6 at each step. -/
theorem step_of_six (i : ℕ) : g (i + 1) + g (i + 2) = (g i + g (i + 1)) + 6 := by
  rw [the_line, the_line]; ring

-- French names kept as aliases (cited in earlier documents).
alias g_sur_rails := g_on_rails
alias la_ligne := the_line
alias pas_de_six := step_of_six

end Bastos.ARC.Riemann48

#print axioms Bastos.ARC.Riemann48.g_on_rails
#print axioms Bastos.ARC.Riemann48.the_line
#print axioms Bastos.ARC.Riemann48.step_of_six
