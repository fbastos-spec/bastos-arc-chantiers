/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Bastos.ARC · Step 21: axis-volume separation.
Corpus: Filipe Bastos. Compiled (CI, 4 December 2026).
-/
import RiemannEtape20

namespace Bastos.ARC.Riemann21
open Bastos.ARC.Riemann20
open Bastos.ARC.Riemann19

theorem form_F (k : ℚ) : F k = 36*k^3-k := by
  unfold F
  exact tetrahedral_projection k

theorem axis_separation (k : ℚ) : F (3*k)-27*F k = 24*k := by
  simp only [form_F]
  ring

theorem volume_separation (k : ℚ) : F (3*k)-3*F k = 864*k^3 := by
  simp only [form_F]
  ring

theorem axis_restitution (k : ℚ) : (F (3*k)-27*F k)/24 = k := by
  rw [axis_separation]
  ring

theorem volume_restitution (k : ℚ) : (F (3*k)-3*F k)/864 = k^3 := by
  rw [volume_separation]
  ring

/-- The separation holds for every pair of components, without assuming V = k^3. -/
theorem general_separation (V A : ℚ) :
    let u := 36*V-A
    let v := 972*V-3*A
    (v-27*u)/24 = A ∧ (v-3*u)/864 = V := by
  dsimp
  constructor <;> ring

theorem reading_injective (k l : ℚ) (h : F k = F l)
    (h3 : F (3*k) = F (3*l)) : k = l := by
  calc
    k = (F (3*k)-27*F k)/24 := (axis_restitution k).symm
    _ = (F (3*l)-27*F l)/24 := by rw [h, h3]
    _ = l := axis_restitution l

#print axioms form_F
#print axioms axis_separation
#print axioms volume_separation
#print axioms axis_restitution
#print axioms volume_restitution
#print axioms general_separation
#print axioms reading_injective
-- French names kept as aliases (cited in earlier documents).
alias forme_F := form_F
alias separation_axe := axis_separation
alias separation_volume := volume_separation
alias restitution_axe := axis_restitution
alias restitution_volume := volume_restitution
alias separation_generale := general_separation
alias lecture_injective := reading_injective

end Bastos.ARC.Riemann21
