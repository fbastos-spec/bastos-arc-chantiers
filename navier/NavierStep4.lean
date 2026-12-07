/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Navier–Stokes, step 4 · A line never wears; a real wall gives way

In a continuous equation a wall is a boundary condition: a line with no grain. It takes no blow
and keeps no trace. A real wall wears a little at each blow, and it has a finite endurance. This
step reads that contrast on the integers, with no Mathlib. These are arithmetic statements; they
carry the corpus reading, they do not formalise fluid dynamics.

(a) `a_line_never_wears`: with a wear of nothing per blow, any number of blows leaves nothing.
(b) `a_real_wall_gives_way`: with a wear `w > 0` per blow, any finite endurance `W` is passed in a
    finite number of blows. It is the wall that gives way.
-/

namespace Bastos.ARC.Navier4

/-- (a) A line never wears. -/
theorem a_line_never_wears (n : Nat) : n * 0 = 0 :=
  Nat.mul_zero n

/-- (b) A real wall gives way in a finite number of blows. -/
theorem a_real_wall_gives_way (W w : Nat) (hw : 0 < w) : ∃ n, W < n * w := by
  refine ⟨W + 1, ?_⟩
  have h : (W + 1) * 1 ≤ (W + 1) * w := Nat.mul_le_mul (Nat.le_refl (W + 1)) hw
  rw [Nat.mul_one] at h
  omega

#print axioms a_line_never_wears
#print axioms a_real_wall_gives_way

end Bastos.ARC.Navier4
