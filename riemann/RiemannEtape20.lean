/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 20: trinitarian subtraction of scales.
Author of the corpus: Filipe Bastos.
Sources: The Trinitarian Subtraction (May 2026),
Le cube est triangulaire (November 2026), step 19.
Formalisation proposed; Compiled (CI, 4 December 2026).
-/
import RiemannEtape19

namespace Bastos.ARC.Riemann20
open Bastos.ARC.Riemann19

def F (k : ℚ) : ℚ := tetra (6*k-1)
def delta (a k : ℚ) : ℚ := F (a*k) - a^3 * F k

theorem trinitarian_subtraction (a k : ℚ) :
    delta a k = a*k*(a-1)*(a+1) := by
  unfold delta F
  rw [tetrahedral_projection, tetrahedral_projection]
  ring

theorem three_consecutive_positions (a k : ℚ) :
    delta (a+1) k = k*a*(a+1)*(a+2) := by
  rw [trinitarian_subtraction]
  ring

theorem differential_foundation (a k : ℚ) :
    delta (a+1) k = 6*k*tetra a := by
  rw [three_consecutive_positions]
  unfold tetra
  ring

theorem tetrahedron_tripling (k : ℚ) :
    delta 3 k = 24*k := by
  rw [trinitarian_subtraction]
  ring

theorem rank_restored (k : ℚ) : delta 3 k / 24 = k := by
  rw [tetrahedron_tripling]
  ring

theorem scale_composition (a b k : ℚ) :
    delta (a*b) k = delta a (b*k) + a^3 * delta b k := by
  simp only [trinitarian_subtraction]
  ring

theorem differential_pos (a k : ℚ) (ha : 1 < a) (hk : 0 < k) :
    0 < delta a k := by
  rw [trinitarian_subtraction]
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a-1 := by linarith
  have ha2 : 0 < a+1 := by linarith
  positivity

theorem return_24 (k : ℚ) : delta 9 k = 30 * delta 3 k := by
  rw [trinitarian_subtraction, tetrahedron_tripling]
  ring

#print axioms trinitarian_subtraction
#print axioms three_consecutive_positions
#print axioms differential_foundation
#print axioms tetrahedron_tripling
#print axioms rank_restored
#print axioms scale_composition
#print axioms differential_pos
#print axioms return_24
-- French names kept as aliases (cited in earlier documents).
alias soustraction_trinitaire := trinitarian_subtraction
alias trois_positions_consecutives := three_consecutive_positions
alias fondation_du_differentiel := differential_foundation
alias triplement_du_tetraedre := tetrahedron_tripling
alias rang_restitue := rank_restored
alias composition_des_echelles := scale_composition
alias differentiel_positif := differential_pos
alias retour_24 := return_24

end Bastos.ARC.Riemann20
