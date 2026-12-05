/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 19: tetrahedral boundary.
Author of the corpus: Filipe Bastos.
Source: Le cube est triangulaire, v0.1, sections 4.1–4.2.
Formalisation proposed; Compiled (CI, 4 December 2026).
-/
import RiemannEtape18

namespace Bastos.ARC.Riemann19

/-- Figurate volume, read on a rational rank to keep the identities exact. -/
def tetra (n : ℚ) : ℚ := n * (n + 1) * (n + 2) / 6

theorem rails_tetrahedron (k : ℚ) :
    tetra (6*k-1) = k * (6*k-1) * (6*k+1) := by
  unfold tetra
  ring

theorem foundation_35 : tetra 5 = 35 := by norm_num [tetra]

theorem tetrahedral_projection (k : ℚ) :
    tetra (6*k-1) = 36*k^3-k := by
  unfold tetra
  ring

/-- Boundary after N terms. -/
def margin (N : ℕ) : ℚ := 3 / (((N : ℚ)+1)*((N : ℚ)+2))

theorem tetrahedral_compensation (N : ℕ) :
    1 / tetra ((N : ℚ)+1) = margin N - margin (N+1) := by
  have h : (0 : ℚ) ≤ (N : ℚ) := by positivity
  have h1 : (N : ℚ)+1 ≠ 0 := by linarith
  have h2 : (N : ℚ)+2 ≠ 0 := by linarith
  have h3 : (N : ℚ)+3 ≠ 0 := by linarith
  unfold tetra margin
  push_cast
  field_simp [h1, h2, h3] <;> ring

def sumUpTo : ℕ → ℚ
  | 0 => 0
  | N+1 => sumUpTo N + 1 / tetra ((N : ℚ)+1)

theorem tetrahedral_boundary (N : ℕ) : sumUpTo N = 3/2 - margin N := by
  induction N with
  | zero => norm_num [sumUpTo, margin]
  | succ N ih =>
    change sumUpTo N + 1 / tetra ((N : ℚ)+1) = 3/2 - margin (N+1)
    rw [ih, tetrahedral_compensation]
    ring

theorem boundary_pos (N : ℕ) : 0 < margin N := by
  unfold margin
  positivity

#print axioms rails_tetrahedron
#print axioms foundation_35
#print axioms tetrahedral_projection
#print axioms tetrahedral_compensation
#print axioms tetrahedral_boundary
#print axioms boundary_pos
-- French names kept as aliases (cited in earlier documents).
alias tetraedre_des_rails := rails_tetrahedron
alias fondation_35 := foundation_35
alias projection_tetraedrique := tetrahedral_projection
alias marge := margin
alias compensation_tetraedrique := tetrahedral_compensation
alias somme := sumUpTo
alias bord_tetraedrique := tetrahedral_boundary
alias bord_positif := boundary_pos

end Bastos.ARC.Riemann19
