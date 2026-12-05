/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 29: the frontier of the instrument.
Three constructions, not to be confused:
- the finite arithmetic compensation, exact at every integer, with no s, no limit, no complex numbers;
- the product of the series, in its domain of absolute convergence;
- the continuation, beyond that domain.
Method of Yang-Mills: same object, two readings, and the exact transformation between them.

(a) `compensation_before_limit`: coefficient n of the product μ * ζ is 1 if n = 1, 0 otherwise.
    No s enters: the compensation is independent of any analytic domain.
(b) `euler_domain`: the Möbius series and the series of ones converge absolutely exactly
    when Re s > 1; there, zeta times Möbius is 1, and the Euler product over the founders is zeta.
(c) `convergence_frontier`: at s = 1, neither the Möbius series nor the series of ones converges
    absolutely; Mathlib nevertheless gives their zeta a nonzero value at 1.
    (Conditional convergence on the line Re s = 1 is not formalised here.)
(d) `change_of_reading`: in the domain, their zeta is the sum of 1/n^s; at s = 0 the series
    of ones does not converge, and their zeta is −1/2; their zeta is differentiable everywhere except at 1.
    The same name carries two objects: the sum of the places, then the continued function.
(e) `genealogy_and_continuation`: at s = 0, every Euler factor 1 − p^(−s) vanishes, for every
    founder p: the Euler product no longer reads any founder. What the continuation keeps
    everywhere is the mirror s ↔ 1 − s (step 1).
(f) `witnesses_29`: 35, 55, 65, 385, 189, 24, the centre 9/2, the closure 9.
-/
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

namespace Bastos.ARC.Riemann29

/-- (a) The compensation, before the limit: no s. -/
theorem compensation_before_limit (n : ℕ) :
    (μ * ζ : ArithmeticFunction ℤ) n = if n = 1 then 1 else 0 := by
  rw [moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- (b) Euler's domain: exactly Re s > 1. -/
theorem euler_domain (s : ℂ) :
    (LSeriesSummable ↗μ s ↔ 1 < s.re) ∧ (LSeriesSummable 1 s ↔ 1 < s.re) ∧
    (1 < s.re → riemannZeta s * L ↗μ s = 1) ∧
    (1 < s.re → ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s) := by
  refine ⟨LSeriesSummable_moebius_iff, LSeriesSummable_one_iff, fun hs => ?_,
    fun hs => riemannZeta_eulerProduct_tprod hs⟩
  rw [← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs

/-- (c) The frontier: at s = 1, no more absolute convergence, and yet a value. -/
theorem convergence_frontier :
    ¬ LSeriesSummable ↗μ 1 ∧ ¬ LSeriesSummable 1 1 ∧ riemannZeta 1 ≠ 0 := by
  refine ⟨?_, ?_, riemannZeta_one_ne_zero⟩
  · rw [LSeriesSummable_moebius_iff]; simp
  · rw [LSeriesSummable_one_iff]; simp

/-- (d) The change of reading: the sum of the places, then the continued function. -/
theorem change_of_reading :
    (∀ s : ℂ, 1 < s.re → riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ) ^ s) ∧
    ¬ LSeriesSummable 1 0 ∧ riemannZeta 0 = -1 / 2 ∧
    (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) := by
  refine ⟨fun s hs => zeta_eq_tsum_one_div_nat_cpow hs, ?_, riemannZeta_zero,
    fun s hs => differentiableAt_riemannZeta hs⟩
  rw [LSeriesSummable_one_iff]; simp

/-- (e) At s = 0, every Euler factor vanishes: the product no longer reads any founder. -/
theorem euler_factor_at_zero (p : Nat.Primes) : (1 : ℂ) - (p : ℂ) ^ (-(0 : ℂ)) = 0 := by
  simp

/-- (e) What is lost, and what is kept. -/
theorem genealogy_and_continuation :
    (∀ p : Nat.Primes, (1 : ℂ) - (p : ℂ) ^ (-(0 : ℂ)) = 0) ∧ riemannZeta 0 = -1 / 2 ∧
    (∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s) :=
  ⟨euler_factor_at_zero, riemannZeta_zero, completedRiemannZeta_one_sub⟩

/-- (f) The witnesses. -/
theorem witnesses_29 :
    (35 : ℕ) = 5 * 7 ∧ (55 : ℕ) = 5 * 11 ∧ (65 : ℕ) = 5 * 13 ∧ (385 : ℕ) = 5 * 7 * 11 ∧
    4 ^ 3 + 5 ^ 3 = 189 ∧ 2 * 24 * 385 = 18480 ∧ (4 + 5 : ℚ) / 2 = 9 / 2 ∧ (9 : ZMod 9) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide⟩

-- French names kept as aliases (cited in earlier documents).
alias compensation_avant_la_limite := compensation_before_limit
alias domaine_euler := euler_domain
alias frontiere_de_convergence := convergence_frontier
alias changement_de_lecture := change_of_reading
alias facteur_d_euler_en_zero := euler_factor_at_zero
alias genealogie_et_prolongement := genealogy_and_continuation
alias temoins_29 := witnesses_29

end Bastos.ARC.Riemann29

#print axioms Bastos.ARC.Riemann29.compensation_before_limit
#print axioms Bastos.ARC.Riemann29.euler_domain
#print axioms Bastos.ARC.Riemann29.convergence_frontier
#print axioms Bastos.ARC.Riemann29.change_of_reading
#print axioms Bastos.ARC.Riemann29.euler_factor_at_zero
#print axioms Bastos.ARC.Riemann29.genealogy_and_continuation
#print axioms Bastos.ARC.Riemann29.witnesses_29
