/-
  PGCD. Quand séparer est plus fort qu'unir — Filipe Bastos, corpus ARC, CC BY 4.0
  Lean 4, sans Mathlib, sans sorry. Tout par `decide`.
  La rencontre d'Euclide (retirer le plus petit du plus grand jusqu'à l'égalité)
  rend la plus grande commune mesure.
-/
namespace Bastos.ARC.Pgcd

/-- Retirer le plus petit du plus grand jusqu'à ce que les deux se rejoignent (avec une réserve de pas). -/
def rencontre : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => if a == b then a else if a > b then rencontre f (a - b) b else rencontre f a (b - a)

/-- La plus grande commune mesure, cherchée parmi les nombres qui mesurent les deux. -/
def mesure (a b : Nat) : Nat :=
  ((List.range (a + 1)).filter fun d => d > 0 && a % d == 0 && b % d == 0).foldl max 0

theorem eighteen_and_twelve_meet_at_six :
    rencontre 2 18 12 = 6 ∧ mesure 18 12 = 6 ∧ 18 = 3 * 6 ∧ 12 = 2 * 6 := by decide

theorem the_meeting_is_the_common_measure :
    (List.range 24).all (fun a => (List.range 24).all (fun b =>
      rencontre 48 (a + 1) (b + 1) == mesure (a + 1) (b + 1))) = true := by decide

#print axioms eighteen_and_twelve_meet_at_six
#print axioms the_meeting_is_the_common_measure
end Bastos.ARC.Pgcd
