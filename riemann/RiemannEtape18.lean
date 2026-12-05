/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 18: multidimensional union.
Author of the corpus: Filipe Bastos. Formalisation proposed; Compiled (CI, 4 December 2026).
-/
import RiemannEtape17

namespace Bastos.ARC.Riemann18
open Riemann16

/-- Each dimension keeps its own turn rank. -/
def volume {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | a :: l => (1 + restitution a.1 a.2) * volume l

def compensation {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | a :: l => (1 - a.1) * compensation l

def boundary {R : Type*} [CommRing R] : List (R × ℕ) → R
  | [] => 1
  | a :: l => (1 - a.1 ^ (a.2 + 1)) * boundary l

/-- Exact compensation in an arbitrary number of dimensions. -/
theorem multidimensional_union {R : Type*} [CommRing R]
    (l : List (R × ℕ)) : compensation l * volume l = boundary l := by
  induction l with
  | nil => simp [compensation, volume, boundary]
  | cons a l ih =>
    have ha : (1 - a.1) * (1 + restitution a.1 a.2) =
        1 - a.1 ^ (a.2 + 1) := by
      rw [mul_add, mul_one, boundary_compensation]
      ring
    simp only [compensation, volume, boundary]
    calc
      _ = ((1 - a.1) * (1 + restitution a.1 a.2)) *
          (compensation l * volume l) := by ring
      _ = _ := by rw [ha, ih]

/-- The boundary is nonzero if each dimension has a nonzero boundary. -/
theorem boundary_ne_zero {K : Type*} [Field K] (l : List (K × ℕ))
    (h : ∀ a ∈ l, a.1 ^ (a.2 + 1) ≠ 1) : boundary l ≠ 0 := by
  induction l with
  | nil => simp [boundary]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, b.1 ^ (b.2 + 1) ≠ 1 := by
      intro b hb
      exact h b (by simp [hb])
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) (ih hl)

/-- Exclusion for every finite union, with no hypothesis on the limit. -/
theorem volume_exclusion {K : Type*} [Field K] (l : List (K × ℕ))
    (h : ∀ a ∈ l, a.1 ^ (a.2 + 1) ≠ 1) : volume l ≠ 0 := by
  intro hz
  have he := multidimensional_union l
  rw [hz, mul_zero] at he
  exact boundary_ne_zero l h he.symm

/-- The eight corners of the cube, written without erasing their signs. -/
theorem eight_corners {R : Type*} [CommRing R] (a b c : R) :
    (1-a)*(1-b)*(1-c) = 1-a-b-c+a*b+a*c+b*c-a*b*c := by ring

-- French names kept as aliases (cited in earlier documents).
alias bord := boundary
alias reunion_multidimensionnelle := multidimensional_union
alias bord_non_nul := boundary_ne_zero
alias exclusion_volume := volume_exclusion
alias huit_coins := eight_corners

end Bastos.ARC.Riemann18

#print axioms Bastos.ARC.Riemann18.multidimensional_union
#print axioms Bastos.ARC.Riemann18.boundary_ne_zero
#print axioms Bastos.ARC.Riemann18.volume_exclusion
#print axioms Bastos.ARC.Riemann18.eight_corners
