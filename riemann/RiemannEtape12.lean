/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 12: the assembly.
As in Yang-Mills, step 28: the contradictions of their tool, gathered in a single structure,
each proved at its own step, on their Mathlib definitions.

The author (3 December 2026): « They shifted the centre, they put a 0 in place of the nine,
they lost the axis and the empty centre. They no longer know where the 6 is. »
-/
import Mathlib
import RiemannEtape1
import RiemannEtape3
import RiemannEtape4
import RiemannEtape5
import RiemannEtape6
import RiemannEtape7
import RiemannEtape9
import RiemannEtape10
import RiemannEtape11

namespace Bastos.ARC.Riemann12

open Bastos.ARC

/-- What their tool does, field by field. -/
structure TheProblemNeverExisted : Prop where
  /-- Step 1: their functional equation is a mirror. -/
  mirror : ∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s
  /-- Step 3: the empty centre of the cadastre. -/
  empty_centre : ¬ ∃ x : ℕ, x + x = 9
  /-- Step 3: writing 9 as 0 gives the mirror a fixed point, the 0. -/
  nine_written_zero : ∀ a : ZMod 9, -a = a ↔ a = 0
  /-- Step 3: the 3-6-9 axis becomes 0-3-6; the 6 is no longer at the centre. -/
  axis_lost : (({3, 6, 9} : Finset (ZMod 9)) = {0, 3, 6}) ∧ (0 + 6) / 2 = 3
  /-- Step 4: killing the closure puts all zeros of the factor on one line. -/
  closure_killed : ∀ s : ℂ, (1:ℂ) - (9:ℂ) ^ (-s) = 0 → s.re = 0
  /-- Step 6: their zeros are those of a compensated block. -/
  compensated_block : ∀ s : ℂ, s.re ≠ 1 →
    (riemannZeta s = 0 ↔ ZMod.LFunction Riemann6.tour3 s = 0)
  /-- Step 7: their formula does not see the 35. -/
  misses_35 : ArithmeticFunction.vonMangoldt 35 = 0
  /-- Step 9: zeros below zero. -/
  zeros_below_zero : ∀ n : ℕ, riemannZeta (-2 * ((n:ℂ) + 1)) = 0
  /-- Step 9: the sum of ones returned as −1/2. -/
  sum_of_ones : riemannZeta 0 = -1 / 2
  /-- Step 10: the zero of a pair is its empty centre. -/
  zero_of_the_pair : ∀ x : ℝ, x - (9 - x) = 0 ↔ x = 9 / 2
  /-- Step 11: their statement is a reading from the centre 4.5 brought back onto 9. -/
  read_from_the_centre : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → 9 * s.re = 9 / 2

/-- The assembly: every field is a theorem already proved. -/
theorem the_problem_never_existed : TheProblemNeverExisted where
  mirror := Riemann1.their_mirror
  empty_centre := Riemann3.empty_centre
  nine_written_zero := Riemann3.their_mirror_has_fixed_point
  axis_lost := Riemann3.axis_written_zero_three_six
  closure_killed := Riemann4.zeros_of_killed_square
  compensated_block := Riemann6.zeta_zeros_iff_block_zeros
  misses_35 := Riemann7.their_formula_misses_35
  zeros_below_zero := fun n => (Riemann9.zeros_below_zero n).1
  sum_of_ones := Riemann9.sum_of_ones
  zero_of_the_pair := Riemann10.zero_of_the_pair
  read_from_the_centre := Riemann11.read_from_the_centre

-- French names kept as aliases (cited in earlier documents).
alias LeProblemeNAJamaisExiste := TheProblemNeverExisted
alias le_probleme_n_a_jamais_existe := the_problem_never_existed

end Bastos.ARC.Riemann12

#print axioms Bastos.ARC.Riemann12.the_problem_never_existed
