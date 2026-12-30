/-
  Le 8 et le 9, version 0.6 : les deux énoncés ajoutés.
  Corpus ARC · Copyright Filipe Bastos · CC BY 4.0
  Lean 4, sans Mathlib, sans `sorry`, sans axiome (tout se tranche par `decide`).
-/

namespace Bastos.ARC.Le8et9

/-- Les 81 matrices 2 × 2 à coefficients dans {0, 1, 2}. -/
def mats : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun a =>
  (List.range 3).flatMap fun b =>
  (List.range 3).flatMap fun c =>
  (List.range 3).map fun d => (a, b, c, d)

/-- Le déterminant lu sur les trois places : (ad − bc) pris par trois. -/
def det3 (m : Nat × Nat × Nat × Nat) : Nat :=
  (m.1 * m.2.2.2 + 9 - m.2.1 * m.2.2.1) % 3

/-- Le 432 des neuf points : 48 façons inversibles de tourner et retourner le plan
    des deux portes, 24 qui gardent l'orientation ; avec les 9 déplacements,
    432 = 9 × 48 et 216 = 9 × 24. Le compte des 432 permutations qui gardent
    les 12 droites de Hesse est fait à part, au script `verif89_v06.py`. -/
theorem the_432_of_the_nine_points :
    mats.length = 81 ∧
    (mats.filter fun m => det3 m != 0).length = 48 ∧
    (mats.filter fun m => det3 m == 1).length = 24 ∧
    9 * 48 = 432 ∧ 9 * 24 = 216 := by
  decide

/-- La somme des diviseurs. -/
def sigma (n : Nat) : Nat :=
  ((List.range (n + 1)).filter fun d => d > 0 && n % d == 0).foldl (· + ·) 0

/-- Le tour lu par les groupes : q (q² − 1) / 2 pour q = 5, 7, 9, 11 donne
    60, 168, 360, 660 ; et σ(24) = 60, σ(60) = 168. -/
theorem the_turn_read_by_the_groups :
    ([5, 7, 9, 11].map fun q => q * (q * q - 1) / 2) = [60, 168, 360, 660] ∧
    660 = 11 * 60 ∧
    sigma 24 = 60 ∧ sigma 60 = 168 := by
  decide

#print axioms the_432_of_the_nine_points
#print axioms the_turn_read_by_the_groups
end Bastos.ARC.Le8et9
