/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 17: union of independent turns.
Author of the corpus: Filipe Bastos. Formalisation proposed; Compiled (CI, 4 December 2026).
-/
import RiemannEtape16

namespace Bastos.ARC.Riemann17
open Riemann16

/-- The rectangle preserves the independent turns of the two founders. -/
def rectangle {R : Type*} [CommRing R] (x y : R) (m n : ℕ) : R :=
  (1 + restitution x m) * (1 + restitution y n)

/-- The double compensation leaves the four corners of the rectangle. -/
theorem four_corners {R : Type*} [CommRing R] (x y : R) (m n : ℕ) :
    (1 - x) * (1 - y) * rectangle x y m n =
      (1 - x ^ (m + 1)) * (1 - y ^ (n + 1)) := by
  have hx : (1 - x) * (1 + restitution x m) = 1 - x ^ (m + 1) := by
    rw [mul_add, mul_one, boundary_compensation]
    ring
  have hy : (1 - y) * (1 + restitution y n) = 1 - y ^ (n + 1) := by
    rw [mul_add, mul_one, boundary_compensation]
    ring
  unfold rectangle
  calc
    _ = ((1 - x) * (1 + restitution x m)) * ((1 - y) * (1 + restitution y n)) := by ring
    _ = _ := by rw [hx, hy]

/-- The union separates the seat, the two rails and their interaction. -/
theorem separation_of_families {R : Type*} [CommRing R] (x y : R) (m n : ℕ) :
    rectangle x y m n = 1 + restitution x m + restitution y n +
      restitution x m * restitution y n := by
  unfold rectangle
  ring

/-- Local exclusion: the rectangle does not vanish if its boundaries do not close. -/
theorem rectangle_exclusion {K : Type*} [Field K] (x y : K) (m n : ℕ)
    (hx : x ^ (m + 1) ≠ 1) (hy : y ^ (n + 1) ≠ 1) : rectangle x y m n ≠ 0 := by
  intro hz
  have h := four_corners x y m n
  rw [hz, mul_zero] at h
  exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx)) (sub_ne_zero.mpr (Ne.symm hy))) h.symm

/-- The diagonal of the turns is the power of the delfine. -/
theorem diagonal {R : Type*} [CommRing R] (x y : R) (r : ℕ) :
    (x * y) ^ r = x ^ r * y ^ r := mul_pow x y r

-- French names kept as aliases (cited in earlier documents).
alias quatre_coins := four_corners
alias separation_des_familles := separation_of_families
alias exclusion_rectangle := rectangle_exclusion
alias diagonale := diagonal

end Bastos.ARC.Riemann17

#print axioms Bastos.ARC.Riemann17.four_corners
#print axioms Bastos.ARC.Riemann17.separation_of_families
#print axioms Bastos.ARC.Riemann17.rectangle_exclusion
#print axioms Bastos.ARC.Riemann17.diagonal
