/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import NavierStep2

/-!
# Navier–Stokes, step 2b · The peak passes any height; the grain caps it

Step 2 reads the division: a finite quantity shared among `bⁿ` cells reaches nothing per cell.
This step reads the dual gesture, the one that makes their spike: a finite quantity `E` held in a
width `1/bⁿ` has a local amplitude that grows like `E·bⁿ`. These are arithmetic statements on `ℕ`;
they carry the corpus reading, they do not formalise fluid dynamics. No Mathlib.

(a) `the_peak_passes_any_height`: with no floor, `E·bⁿ` exceeds any threshold `M`.
(b) `the_grain_caps_the_peak`: once a grain forbids subdividing past a rank `nmax`, the amplitude
    stays bounded by `E·b^nmax`.
(c) `the_peak_creates_nothing`: amplitude times width gives back `E`. The peak is only the
    counterpart of a width with no floor.
-/

namespace Bastos.ARC.Navier2b

open Bastos.ARC.Navier2

/-- (a) With no floor, the local peak passes any height. -/
theorem the_peak_passes_any_height (E b : Nat) (hE : 0 < E) (hb : 2 ≤ b) (M : Nat) :
    ∃ n, M < E * b ^ n := by
  have h := lt_pow b hb (M + 1)
  refine ⟨M + 1, ?_⟩
  have hb1 : 1 ≤ E := hE
  have hle : b ^ (M + 1) ≤ E * b ^ (M + 1) := by
    have := Nat.mul_le_mul hb1 (Nat.le_refl (b ^ (M + 1)))
    simpa using this
  omega

/-- (b) A grain caps the peak. -/
theorem the_grain_caps_the_peak (E b nmax n : Nat) (hb : 1 ≤ b) (hn : n ≤ nmax) :
    E * b ^ n ≤ E * b ^ nmax := by
  have hpow : b ^ n ≤ b ^ nmax := Nat.pow_le_pow_right hb hn
  exact Nat.mul_le_mul (Nat.le_refl E) hpow

/-- (c) The peak creates nothing: the amplitude `E·bⁿ` over the width factor `bⁿ` is `E`. -/
theorem the_peak_creates_nothing (E b n : Nat) (hb : 0 < b) : E * b ^ n / b ^ n = E :=
  Nat.mul_div_cancel E (Nat.pow_pos hb)

#print axioms the_peak_passes_any_height
#print axioms the_grain_caps_the_peak
#print axioms the_peak_creates_nothing

end Bastos.ARC.Navier2b
