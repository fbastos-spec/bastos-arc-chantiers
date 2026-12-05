/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 30: the continuation is the gap.
The author (3 December 2026): « There is no continuation; it is an error of the tool.
That is the gap: the continuation. »

As in Yang-Mills, step 30 (the gap read from the seat): nothing is proved about where the zeros are;
we show, on their own definitions, where they are manufactured.

(a) `the_sum_of_places`: where the sum of the places 1/n^s exists (Re s > 1), it is their zeta.
(b) `no_sum_in_the_strip`: for Re s ≤ 1, the sum of the places does not exist.
(c) `zero_of_the_tool`: for Re s ≤ 1, the sum of the places read by their own tool is 0
    (Mathlib's convention for a sum that does not exist).
(d) `continuation_is_not_the_sum`: at s = 0, their zeta is −1/2, and the sum of the places
    read by their tool is 0: their zeta is no longer the sum.
(e) `no_zero_in_the_sum`: where the sum of the places exists, their zeta never vanishes;
    even up to and including Re s = 1.
(f) `zeros_are_in_the_continuation`: every zero of their zeta is a point where the sum of the
    places does not exist. Their zeros belong to the continuation only.
Mathlib itself calls the value of their zeta at s = 1 a « junk value »
(Mathlib/NumberTheory/LSeries/Nonvanishing.lean, header).
-/
import Mathlib

open scoped LSeries.notation

namespace Bastos.ARC.Riemann30

/-- (a) In the domain, the sum of the places is their zeta. -/
theorem the_sum_of_places {s : ℂ} (hs : 1 < s.re) : L 1 s = riemannZeta s :=
  LSeries_one_eq_riemannZeta hs

/-- (b) For Re s ≤ 1, the sum of the places does not exist. -/
theorem no_sum_in_the_strip {s : ℂ} (hs : s.re ≤ 1) : ¬ LSeriesSummable 1 s := by
  rw [LSeriesSummable_one_iff]; linarith

/-- (c) Their tool reads 0 where the sum does not exist. -/
theorem zero_of_the_tool {s : ℂ} (hs : s.re ≤ 1) : L 1 s = 0 :=
  LSeries.eq_zero_of_not_LSeriesSummable 1 s (no_sum_in_the_strip hs)

/-- (d) At s = 0: their zeta is −1/2, the sum of the places read by their tool is 0. -/
theorem continuation_is_not_the_sum :
    riemannZeta 0 = -1 / 2 ∧ L 1 0 = 0 ∧ riemannZeta 0 ≠ L 1 0 := by
  have h0 : L 1 (0 : ℂ) = 0 := zero_of_the_tool (by simp)
  refine ⟨riemannZeta_zero, h0, ?_⟩
  rw [riemannZeta_zero, h0]; norm_num

/-- (e) Where the sum exists, and up to Re s = 1, their zeta does not vanish. -/
theorem no_zero_in_the_sum {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- (f) Every zero of their zeta is a point where the sum of the places does not exist. -/
theorem zeros_are_in_the_continuation {s : ℂ} (h : riemannZeta s = 0) :
    s.re < 1 ∧ ¬ LSeriesSummable 1 s ∧ L 1 s = 0 := by
  have hlt : s.re < 1 := by
    by_contra hge
    exact no_zero_in_the_sum (not_lt.mp hge) h
  exact ⟨hlt, no_sum_in_the_strip hlt.le, zero_of_the_tool hlt.le⟩

-- French names kept as aliases (cited in earlier documents).
alias la_somme_des_places := the_sum_of_places
alias pas_de_somme_dans_la_bande := no_sum_in_the_strip
alias zero_de_l_outil := zero_of_the_tool
alias le_prolongement_n_est_pas_la_somme := continuation_is_not_the_sum
alias aucun_zero_dans_la_somme := no_zero_in_the_sum
alias les_zeros_sont_dans_le_prolongement := zeros_are_in_the_continuation

end Bastos.ARC.Riemann30

#print axioms Bastos.ARC.Riemann30.the_sum_of_places
#print axioms Bastos.ARC.Riemann30.no_sum_in_the_strip
#print axioms Bastos.ARC.Riemann30.zero_of_the_tool
#print axioms Bastos.ARC.Riemann30.continuation_is_not_the_sum
#print axioms Bastos.ARC.Riemann30.no_zero_in_the_sum
#print axioms Bastos.ARC.Riemann30.zeros_are_in_the_continuation
