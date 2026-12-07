/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# Navier–Stokes, step 3b · In three dimensions the energy does not hold the peak

Shrink a piece of the field `n` times by a factor `b`, with the scaling of the equation: the speed
grows as `bⁿ`, its square as `b^(2n)`, and the volume shrinks as `b^(3n)`. The energy of the piece
is the square of the speed times the volume. The statement compares the two powers and writes no
quotient, so that no zero is made by rounding. No Mathlib. This is an arithmetic statement; it
carries the corpus reading, it does not formalise fluid dynamics.

`the_volume_outruns_the_square`: for `b ≥ 2` and `n > 0`, `b ^ (2 * n) < b ^ (3 * n)`. The piece
can rise without its energy rising: a bounded total does not stop the peak (chapter 7).
-/

namespace Bastos.ARC.Navier3b

/-- In three dimensions the volume shrinks faster than the square of the speed grows. -/
theorem the_volume_outruns_the_square (b n : Nat) (hb : 2 ≤ b) (hn : 0 < n) :
    b ^ (2 * n) < b ^ (3 * n) := by
  have hpos : 0 < b ^ (2 * n) := Nat.pow_pos (by omega)
  have hsucc : b ^ (2 * n + 1) = b ^ (2 * n) * b := Nat.pow_succ b (2 * n)
  have hmul : b ^ (2 * n) * 2 ≤ b ^ (2 * n) * b := Nat.mul_le_mul (Nat.le_refl _) hb
  have hpow : b ^ (2 * n + 1) ≤ b ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

#print axioms the_volume_outruns_the_square

end Bastos.ARC.Navier3b
