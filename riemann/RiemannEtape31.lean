/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 31: four zeros that are not the same object, and what uniqueness guarantees.
As in Yang-Mills, steps 30 to 32: same object, several readings, the exact transformation between them.

Four objects that their vocabulary calls « zero » or routes through zero:
1. the convention zero: their tool reads 0 for a sum that does not exist (Re s ≤ 1);
2. the continuation zero: riemannZeta s = 0;
3. the von Mangoldt zero: Λ(35) = 0, the weight that does not see the junction;
4. the occupied position: 35 = 5 × 7 is a full place, of Möbius weight 1.

(a) `convention_zero`: the sum of the places read by their tool is 0 on all of Re s ≤ 1.
(b) `convention_is_not_the_cause`: at s = 0 the convention zero is there, and their zeta is −1/2:
    the convention does not manufacture the zeros of the continuation. Their zeta is not defined by this sum.
(c) `continuation_zero`: their zeta vanishes at −2, where there is no sum.
(d) `thirty_five_four_readings`: at 35, Λ is 0, the place is full (5 × 7, Möbius weight 1),
    the sum of the places exists and equals their zeta, and their zeta is not 0 there.
(e) `continuation_uniqueness`: every function differentiable off 1 that equals the sum of the places
    on Re s > 1 is their zeta everywhere off 1. The uniqueness is real.
(f) `identity_without_arithmetic_reading`: uniqueness fixes the function; it does not make the
    function the sum of the places outside the domain: at s = 0 the sum does not exist, and the function
    is not what the tool reads from the sum.
-/
import Mathlib

open ArithmeticFunction Filter Set
open scoped ArithmeticFunction.Moebius LSeries.notation Topology

namespace Bastos.ARC.Riemann31

/-- (a) The convention zero, on the whole half-plane Re s ≤ 1. -/
theorem convention_zero {s : ℂ} (hs : s.re ≤ 1) : L 1 s = 0 := by
  apply LSeries.eq_zero_of_not_LSeriesSummable
  rw [LSeriesSummable_one_iff]; linarith

/-- (b) The convention is not the cause of the zeros of the continuation. -/
theorem convention_is_not_the_cause :
    ∃ s : ℂ, L 1 s = 0 ∧ riemannZeta s ≠ 0 :=
  ⟨0, convention_zero (by simp), by rw [riemannZeta_zero]; norm_num⟩

/-- (c) The continuation zero, where there is no sum. -/
theorem continuation_zero :
    riemannZeta (-2) = 0 ∧ ¬ LSeriesSummable 1 (-2) := by
  refine ⟨?_, ?_⟩
  · have h := riemannZeta_neg_two_mul_nat_add_one 0
    norm_num at h
    exact h
  · rw [LSeriesSummable_one_iff]; norm_num

/-- (d) The 35, read in four ways. -/
theorem thirty_five_four_readings :
    vonMangoldt 35 = 0 ∧ (35 : ℕ) = 5 * 7 ∧ μ 35 = 1 ∧
    L 1 (35 : ℂ) = riemannZeta 35 ∧ riemannZeta 35 ≠ 0 := by
  refine ⟨?_, by norm_num, ?_, LSeries_one_eq_riemannZeta (by norm_num),
    riemannZeta_ne_zero_of_one_le_re (by norm_num)⟩
  · rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
    rintro ⟨r, ⟨_, _⟩, hu⟩
    have h5 := hu 5 ⟨by norm_num, by norm_num⟩
    have h7 := hu 7 ⟨by norm_num, by norm_num⟩
    omega
  · rw [show (35 : ℕ) = 5 * 7 by norm_num,
      isMultiplicative_moebius.map_mul_of_coprime (by norm_num),
      moebius_apply_prime (by norm_num), moebius_apply_prime (by norm_num)]
    norm_num

/-- (e) Uniqueness of the continuation: a single function differentiable off 1 continues the sum. -/
theorem continuation_uniqueness (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g {1}ᶜ)
    (hsum : ∀ s : ℂ, 1 < s.re → g s = L 1 s) :
    ∀ s : ℂ, s ≠ 1 → g s = riemannZeta s := by
  have hg_an : AnalyticOnNhd ℂ g {1}ᶜ := hg.analyticOnNhd isOpen_compl_singleton
  have hdemi : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have heq : EqOn g riemannZeta {1}ᶜ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOn_riemannZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by simp : (2 : ℂ) ∈ _)
      (eventuallyEq_of_mem hdemi
        (fun s hs => by rw [hsum s hs, LSeries_one_eq_riemannZeta hs]))
  intro s hs
  exact heq hs

/-- (f) Uniqueness fixes the function, not its reading as a sum of places outside the domain. -/
theorem identity_without_arithmetic_reading :
    (∀ g : ℂ → ℂ, DifferentiableOn ℂ g {1}ᶜ → (∀ s : ℂ, 1 < s.re → g s = L 1 s) →
      ∀ s : ℂ, s ≠ 1 → g s = riemannZeta s) ∧
    ¬ LSeriesSummable 1 0 ∧ riemannZeta 0 ≠ L 1 0 := by
  refine ⟨continuation_uniqueness, ?_, ?_⟩
  · rw [LSeriesSummable_one_iff]; simp
  · rw [riemannZeta_zero, convention_zero (by simp)]; norm_num

-- French names kept as aliases (cited in earlier documents).
alias zero_de_convention := convention_zero
alias convention_n_est_pas_la_cause := convention_is_not_the_cause
alias zero_du_prolongement := continuation_zero
alias trente_cinq_quatre_lectures := thirty_five_four_readings
alias unicite_du_prolongement := continuation_uniqueness
alias identite_sans_lecture_arithmetique := identity_without_arithmetic_reading

end Bastos.ARC.Riemann31

#print axioms Bastos.ARC.Riemann31.convention_zero
#print axioms Bastos.ARC.Riemann31.convention_is_not_the_cause
#print axioms Bastos.ARC.Riemann31.continuation_zero
#print axioms Bastos.ARC.Riemann31.thirty_five_four_readings
#print axioms Bastos.ARC.Riemann31.continuation_uniqueness
#print axioms Bastos.ARC.Riemann31.identity_without_arithmetic_reading
