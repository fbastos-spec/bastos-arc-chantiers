/- Bastos.ARC — Étape 21 : séparation axe-volume.
   Corpus : Filipe Bastos. Compilée (CI, 4 décembre 2026). -/
import RiemannEtape20

namespace Bastos.ARC.Riemann21
open Bastos.ARC.Riemann20
open Bastos.ARC.Riemann19

theorem forme_F (k : ℚ) : F k = 36*k^3-k := by
  unfold F
  exact projection_tetraedrique k

theorem separation_axe (k : ℚ) : F (3*k)-27*F k = 24*k := by
  simp only [forme_F]
  ring

theorem separation_volume (k : ℚ) : F (3*k)-3*F k = 864*k^3 := by
  simp only [forme_F]
  ring

theorem restitution_axe (k : ℚ) : (F (3*k)-27*F k)/24 = k := by
  rw [separation_axe]
  ring

theorem restitution_volume (k : ℚ) : (F (3*k)-3*F k)/864 = k^3 := by
  rw [separation_volume]
  ring

/-- La séparation vaut pour tout couple de composantes, sans supposer V = k^3. -/
theorem separation_generale (V A : ℚ) :
    let u := 36*V-A
    let v := 972*V-3*A
    (v-27*u)/24 = A ∧ (v-3*u)/864 = V := by
  dsimp
  constructor <;> ring

theorem lecture_injective (k l : ℚ) (h : F k = F l)
    (h3 : F (3*k) = F (3*l)) : k = l := by
  calc
    k = (F (3*k)-27*F k)/24 := (restitution_axe k).symm
    _ = (F (3*l)-27*F l)/24 := by rw [h, h3]
    _ = l := restitution_axe l

#print axioms forme_F
#print axioms separation_axe
#print axioms separation_volume
#print axioms restitution_axe
#print axioms restitution_volume
#print axioms separation_generale
#print axioms lecture_injective
end Bastos.ARC.Riemann21
