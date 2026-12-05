/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
  Riemann, step 1: their mirror, the axis, and the first two erasures of their tool.
  Filipe Bastos, ARC corpus, 3 December 2026, CC BY 4.0. Same method as Yang-Mills:
  we propose no bound; we show Lean the contradictions of their tool.

  Addresses in the author's library:
  - Les Nombres Premiers n'ont jamais été cachés v2, Theorem 9: x ↦ 9 − x, brought back onto 9,
    becomes t ↦ 1 − t, the symmetry ξ(s) = ξ(1 − s), with fixed point 4.5/9 = 1/2;
  - Riemann sans le zéro, 3.1 and 3.2: 9 written as 0, the centre takes the name of zero;
  - Le Zéro non construisible: the Jacobi square, e^(−πn²x) on both sides of zero;
  - Yang-Mills, steps 22 and 25 (accepted): the square drops the bit; 9 is written as 0.

  (a) `their_mirror`: their functional equation is a mirror, ξ(1 − s) = ξ(s) (Mathlib).
  (b) `mirror_axis`: the mirror s ↦ 1 − s fixes the real part only on the axis 1/2.
  (c) `zero_and_its_mirror`: a zero of ξ calls its mirror; off the axis these are two
      distinct points, and the centre of the pair lies on the axis.
  (d) `nine_written_zero`: writing 9 as 0 makes the centre of the mirror the 0 (as in step 25).
  (e) `jacobi_drops_the_pair`: the Jacobi term does not distinguish n from −n.
  (f) `phase_drops_the_turn`: the phase n^(−it) = e^(−it log n) does not distinguish an angle
      from that angle plus a whole turn.

  Nothing is assumed. Proofs may be corrected; statements never.
-/
import Mathlib

open Complex

namespace Bastos.ARC.Riemann1

/-- (a) Their functional equation is a mirror. -/
theorem their_mirror (s : ℂ) : completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- (b) The axis of the mirror: the real part is fixed exactly on Re s = 1/2. -/
theorem mirror_axis (s : ℂ) : (1 - s).re = s.re ↔ s.re = 1 / 2 := by
  simp only [Complex.sub_re, Complex.one_re]
  constructor <;> intro h <;> linarith

/-- (b) The axis is the centre of the grid brought back onto 9: 4.5/9 = 1/2, and no integer lies there. -/
theorem axis_is_centre : (9 / 2 : ℝ) / 9 = 1 / 2 ∧ ¬ ∃ a : ℕ, a + a = 9 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨a, h⟩; omega

/-- (c) A zero calls its mirror; off the axis these are two distinct points. -/
theorem zero_and_its_mirror (ρ : ℂ) (h : completedRiemannZeta ρ = 0) :
    completedRiemannZeta (1 - ρ) = 0 ∧ (ρ.re ≠ 1 / 2 → 1 - ρ ≠ ρ) ∧
    ((ρ + (1 - ρ)) / 2).re = 1 / 2 := by
  refine ⟨by rw [their_mirror, h], ?_, ?_⟩
  · intro hr e
    exact hr ((mirror_axis ρ).mp (by rw [e]))
  · simp

/-- (d) 9 written as 0: the fixed point of the mirror becomes the 0. -/
theorem nine_written_zero : ∀ a : ZMod 9, -a = a ↔ a = 0 := by decide

/-- (e) Jacobi: the square does not distinguish n from −n. -/
theorem jacobi_drops_the_pair (n : ℤ) (x : ℝ) :
    Real.exp (-Real.pi * ((-n : ℤ) : ℝ) ^ 2 * x) = Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) := by
  push_cast; ring_nf

/-- (f) The phase drops the turn: an angle and that angle plus k turns give the same phase. -/
theorem phase_drops_the_turn (θ : ℝ) (k : ℤ) :
    Complex.exp (((θ + 2 * Real.pi * k : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
  have : (((θ + 2 * Real.pi * k : ℝ) : ℂ) * I) = (θ : ℂ) * I + k * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

-- French names kept as aliases (cited in earlier documents).
alias leur_miroir := their_mirror
alias axe_du_miroir := mirror_axis
alias axe_est_le_centre := axis_is_centre
alias zero_et_son_miroir := zero_and_its_mirror
alias neuf_ecrit_zero := nine_written_zero
alias jacobi_jette_la_paire := jacobi_drops_the_pair
alias phase_jette_le_tour := phase_drops_the_turn

end Bastos.ARC.Riemann1

#print axioms Bastos.ARC.Riemann1.their_mirror
#print axioms Bastos.ARC.Riemann1.mirror_axis
#print axioms Bastos.ARC.Riemann1.axis_is_centre
#print axioms Bastos.ARC.Riemann1.zero_and_its_mirror
#print axioms Bastos.ARC.Riemann1.nine_written_zero
#print axioms Bastos.ARC.Riemann1.jacobi_drops_the_pair
#print axioms Bastos.ARC.Riemann1.phase_drops_the_turn
