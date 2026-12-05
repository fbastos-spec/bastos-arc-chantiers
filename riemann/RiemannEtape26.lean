/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 26: two readings, restitution and limits.
Corpus Filipe Bastos, CC BY 4.0. Compiled (CI, 4 December 2026).
-/
import RiemannEtape15

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Bastos.ARC.Riemann26

noncomputable def reading (n : ℕ) : ℤ × ℝ := (μ n, vonMangoldt n)

theorem collision (r : ℕ) :
    reading (35 ^ (r+2)) = reading (55 ^ (r+2)) := by
  obtain ⟨h₁,h₂⟩ := Riemann15.identical_readings r
  exact Prod.ext h₁ h₂

theorem initial_collision : reading 1225 = reading 3025 := by
  simpa using collision 0

theorem reading_not_injective : ¬ Function.Injective reading := by
  intro h
  have he := h initial_collision
  norm_num at he

theorem no_restitution (g : ℤ × ℝ → ℕ) :
    ¬ (∀ n, g (reading n) = n) := by
  intro h
  have he : (1225 : ℕ) = 3025 :=
    (h 1225).symm.trans ((congrArg g initial_collision).trans (h 3025))
  norm_num at he

/-- Two domains: a zero weight does not mean the number is absent. -/
theorem occupied_hole : ∃ n : ℕ, 1 < n ∧ reading n = (0,0) := by
  refine ⟨1225, by decide, ?_⟩
  have h := Riemann15.delfines_double_extinction 5 7 0
    (by norm_num) (by norm_num) (by norm_num)
  exact Prod.ext (by simpa [reading] using h.1) (by simpa [reading] using h.2.1)

#print axioms collision
#print axioms reading_not_injective
#print axioms no_restitution
#print axioms occupied_hole
-- French names kept as aliases (cited in earlier documents).
alias lecture := reading
alias collision_initiale := initial_collision
alias lecture_non_injective := reading_not_injective
alias aucune_restitution := no_restitution
alias trou_occupe := occupied_hole

end Bastos.ARC.Riemann26
