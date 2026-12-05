/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
  Riemann, step 2: their proof goes through the 3-6-9 axis and through the centre, without naming them.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0.

  The author's thesis: without the 3-6-9 axis and 4.5, Riemann is not solved; if they solved it,
  they took the axis and the centre without saying so, and read them through the square.

  Sources of their proof, reread in the companion dossier and at the source (repository
  `leanprover-community/riemann-hypothesis`, parameters of the block 18 480, host 9239,
  windows [Y, Y^(3/2)]; dossier « Triplement du cube », lines 1147, 1195, 1448, 1515).

  What Lean proves here:
  (a) `block_18480`, `host_9239`: their block 18 480 = 24 × 770 = 16 × 3 × 5 × 7 × 11; their
      host 9239 + 1 = 24 × 385 = 24 × 35 × 11. The 24 and the 35 of the corpus are their parameters.
  (b) `three_in_the_block`: the 3 of the axis is in their block (3 divides 18 480), but not the
      9: they take the 3 and drop the closure.
  (c) `nine_is_three_squared`, `root_of_windows`: on the windows of nine, 9^r is the square
      of 3^r. Their M is 3^r, the axis 3 raised to the square to give the window.
  (d) `scale_step_through_square`: their scale step is log((3M)²) = log 9 + log M²
      (their `budget_iff_pas`): the closure 9 enters only as the square of the axis 3.
  (e) `half_through_square_root`: their 1/2 is the exponent of the root, √x = x^(1/2), whereas
      the centre of the mirror is 4.5/9 = 1/2 (step 1, `axis_is_centre`). Same number, two
      gestures: theirs through the square that drops the pair, the author's through the empty centre.

  Nothing is assumed. Proofs may be corrected; statements never.
-/
import Mathlib

namespace Bastos.ARC.Riemann2

theorem block_18480 :
    18480 = 24 * 770 ∧ 18480 = 16 * 3 * 5 * 7 * 11 ∧ 770 = 2 * 35 * 11 := by decide

theorem host_9239 :
    9239 + 1 = 24 * 385 ∧ 385 = 35 * 11 ∧ 35 = 5 * 7 ∧ 9239 + 1 = 18480 / 2 := by decide

theorem three_in_the_block : 18480 % 3 = 0 ∧ 18480 % 9 ≠ 0 := by decide

theorem nine_is_three_squared : (9 : ℕ) = 3 ^ 2 := by norm_num

theorem root_of_windows (r : ℕ) : (3 ^ r) ^ 2 = 9 ^ r := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem scale_step_through_square (M : ℝ) (hM : 0 < M) :
    Real.log ((3 * M) ^ 2) = Real.log 9 + Real.log (M ^ 2) := by
  rw [show (3 * M) ^ 2 = 9 * M ^ 2 by ring,
    Real.log_mul (by norm_num) (pow_ne_zero _ hM.ne')]

theorem half_through_square_root (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x = x ^ ((1 : ℝ) / 2) ∧ (9 / 2 : ℝ) / 9 = 1 / 2 := by
  exact ⟨Real.sqrt_eq_rpow x, by norm_num⟩

-- French names kept as aliases (cited in earlier documents).
alias tour_18480 := block_18480
alias hote_9239 := host_9239
alias trois_dans_le_tour := three_in_the_block
alias neuf_est_trois_au_carre := nine_is_three_squared
alias racine_des_fenetres := root_of_windows
alias pas_d_echelle_par_le_carre := scale_step_through_square
alias demi_par_la_racine := half_through_square_root

end Bastos.ARC.Riemann2

#print axioms Bastos.ARC.Riemann2.block_18480
#print axioms Bastos.ARC.Riemann2.host_9239
#print axioms Bastos.ARC.Riemann2.three_in_the_block
#print axioms Bastos.ARC.Riemann2.root_of_windows
#print axioms Bastos.ARC.Riemann2.scale_step_through_square
#print axioms Bastos.ARC.Riemann2.half_through_square_root
