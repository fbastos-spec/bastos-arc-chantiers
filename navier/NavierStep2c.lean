/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import NavierStep2

/-!
# Navier–Stokes, step 2c · The peak forms outside the domain where the equation holds

The continuous equation is derived for scales that stay above the grain. In whole numbers: after
`n` subdivisions by `b` of a starting scale `L0`, the cell is still at or above a grain `g` exactly
when `g * b ^ n ≤ L0`. No division is written, no Mathlib. These are arithmetic statements; they
carry the corpus reading, they do not formalise fluid dynamics.

(a) `inside_the_domain_the_peak_is_capped`: while `g * b ^ n ≤ L0`, the peak `E * b ^ n`, weighed
    by the grain, never passes `E * L0`.
(b) `a_higher_peak_is_outside_the_domain`: a peak that passes this cap is already under the grain,
    `L0 < g * b ^ n`.
(c) `the_division_leaves_the_domain`: for `b ≥ 2` and a grain `g > 0`, the floorless division
    leaves the domain of any finite scale in a finite number of steps.
-/

namespace Bastos.ARC.Navier2c

open Bastos.ARC.Navier2

/-- (a) Inside the domain, the peak is capped. -/
theorem inside_the_domain_the_peak_is_capped (E L0 g b n : Nat) (h : g * b ^ n ≤ L0) :
    g * (E * b ^ n) ≤ E * L0 := by
  have h1 : E * (g * b ^ n) ≤ E * L0 := Nat.mul_le_mul_left E h
  have h2 : g * (E * b ^ n) = E * (g * b ^ n) := by
    rw [← Nat.mul_assoc g E (b ^ n), Nat.mul_comm g E, Nat.mul_assoc E g (b ^ n)]
  rw [h2]
  exact h1

/-- (b) A peak above the cap is already under the grain. -/
theorem a_higher_peak_is_outside_the_domain (E L0 g b n : Nat)
    (hpeak : E * L0 < g * (E * b ^ n)) : L0 < g * b ^ n := by
  by_cases h : g * b ^ n ≤ L0
  · have hcap := inside_the_domain_the_peak_is_capped E L0 g b n h
    omega
  · omega

/-- (c) The floorless division leaves the domain in a finite number of steps. -/
theorem the_division_leaves_the_domain (L0 g b : Nat) (hg : 0 < g) (hb : 2 ≤ b) :
    ∃ n, L0 < g * b ^ n := by
  have h := lt_pow b hb (L0 + 1)
  refine ⟨L0 + 1, ?_⟩
  have hle : 1 * b ^ (L0 + 1) ≤ g * b ^ (L0 + 1) :=
    Nat.mul_le_mul hg (Nat.le_refl (b ^ (L0 + 1)))
  rw [Nat.one_mul] at hle
  omega

#print axioms inside_the_domain_the_peak_is_capped
#print axioms a_higher_peak_is_outside_the_domain
#print axioms the_division_leaves_the_domain

end Bastos.ARC.Navier2c
