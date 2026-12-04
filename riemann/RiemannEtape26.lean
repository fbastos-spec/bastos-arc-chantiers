/- Bastos.ARC — Étape 26 : deux lectures, restitution et limites.
   Corpus Filipe Bastos, CC BY 4.0. Compilée (CI, 4 décembre 2026). -/
import RiemannEtape15

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Bastos.ARC.Riemann26

noncomputable def lecture (n : ℕ) : ℤ × ℝ := (μ n, vonMangoldt n)

theorem collision (r : ℕ) :
    lecture (35 ^ (r+2)) = lecture (55 ^ (r+2)) := by
  obtain ⟨h₁,h₂⟩ := Riemann15.lectures_identiques r
  exact Prod.ext h₁ h₂

theorem collision_initiale : lecture 1225 = lecture 3025 := by
  simpa using collision 0

theorem lecture_non_injective : ¬ Function.Injective lecture := by
  intro h
  have he := h collision_initiale
  norm_num at he

theorem aucune_restitution (g : ℤ × ℝ → ℕ) :
    ¬ (∀ n, g (lecture n) = n) := by
  intro h
  have he : (1225 : ℕ) = 3025 :=
    (h 1225).symm.trans ((congrArg g collision_initiale).trans (h 3025))
  norm_num at he

/-- Deux domaines : le poids nul ne signifie pas absence de nombre. -/
theorem trou_occupe : ∃ n : ℕ, 1 < n ∧ lecture n = (0,0) := by
  refine ⟨1225, by decide, ?_⟩
  have h := Riemann15.double_extinction_delfines 5 7 0
    (by norm_num) (by norm_num) (by norm_num)
  exact Prod.ext (by simpa [lecture] using h.1) (by simpa [lecture] using h.2.1)

#print axioms collision
#print axioms lecture_non_injective
#print axioms aucune_restitution
#print axioms trou_occupe
end Bastos.ARC.Riemann26
