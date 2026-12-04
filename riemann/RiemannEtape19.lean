/- Bastos.ARC — Étape 19 : bord tétraédrique.
   Auteur du corpus : Filipe Bastos.
   Source : Le cube est triangulaire, v0.1, sections 4.1–4.2.
   Formalisation proposée ; compilée (CI, 4 décembre 2026). -/
import RiemannEtape18

namespace Bastos.ARC.Riemann19

/-- Volume figuré, lu sur un rang rationnel pour garder les identités exactes. -/
def tetra (n : ℚ) : ℚ := n * (n + 1) * (n + 2) / 6

theorem tetraedre_des_rails (k : ℚ) :
    tetra (6*k-1) = k * (6*k-1) * (6*k+1) := by
  unfold tetra
  ring

theorem fondation_35 : tetra 5 = 35 := by norm_num [tetra]

theorem projection_tetraedrique (k : ℚ) :
    tetra (6*k-1) = 36*k^3-k := by
  unfold tetra
  ring

/-- Bord après N termes. -/
def marge (N : ℕ) : ℚ := 3 / (((N : ℚ)+1)*((N : ℚ)+2))

theorem compensation_tetraedrique (N : ℕ) :
    1 / tetra ((N : ℚ)+1) = marge N - marge (N+1) := by
  have h : (0 : ℚ) ≤ (N : ℚ) := by positivity
  have h1 : (N : ℚ)+1 ≠ 0 := by linarith
  have h2 : (N : ℚ)+2 ≠ 0 := by linarith
  have h3 : (N : ℚ)+3 ≠ 0 := by linarith
  unfold tetra marge
  push_cast
  field_simp [h1, h2, h3] <;> ring

def somme : ℕ → ℚ
  | 0 => 0
  | N+1 => somme N + 1 / tetra ((N : ℚ)+1)

theorem bord_tetraedrique (N : ℕ) : somme N = 3/2 - marge N := by
  induction N with
  | zero => norm_num [somme, marge]
  | succ N ih =>
    change somme N + 1 / tetra ((N : ℚ)+1) = 3/2 - marge (N+1)
    rw [ih, compensation_tetraedrique]
    ring

theorem bord_positif (N : ℕ) : 0 < marge N := by
  unfold marge
  positivity

#print axioms tetraedre_des_rails
#print axioms fondation_35
#print axioms projection_tetraedrique
#print axioms compensation_tetraedrique
#print axioms bord_tetraedrique
#print axioms bord_positif
end Bastos.ARC.Riemann19
