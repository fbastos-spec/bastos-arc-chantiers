/-
  Le nonagone et les paires. Corpus ARC, Filipe Bastos, 1er janvier 2027.
  Lean 4 seul, sans Mathlib.

  La Preuve par projection d'échelle, §6.2 : dans le corps du nonagone, celui de
  x³ − 3x + 1, le sort d'un premier dépend de sa seule position ; trois solutions
  sur la paire (1, 8), aucune sur (2, 7) ni sur (4, 5).

  Les trois solutions sont les trois paires d'inversion du nonagone :
  2cos(2π·1/9) = 2cos(2π·8/9), 2cos(2π·2/9) = 2cos(2π·7/9), 2cos(2π·4/9) = 2cos(2π·5/9).
  Le geste x ↦ x² − 2 double l'angle et fait tourner de paire en paire.
-/

/-- Adresse dans le tour de 9, le 9 gardé comme 9. -/
def adresse (n : Nat) : Nat := (n + 8) % 9 + 1

/-- Doubler la position fait le tour des trois paires : 1, 2, 4, 8, 7, 5,
    soit (1, 8) → (2, 7) → (4, 5) → (1, 8) → (2, 7) → (4, 5). -/
theorem le_doublement_fait_le_tour_des_paires :
    (List.range 6).map (fun k => adresse (2 ^ k)) = [1, 2, 4, 8, 7, 5] ∧
    adresse (2 ^ 6) = 1 := by decide

/-- Le tour des paires, écrit sur le polynôme : poser x² − 2 à la place de x
    redonne le nonagone, multiplié par son jumeau x³ − 3x − 1. -/
theorem le_tour_des_paires (x : Int) :
    (x * x - 2) ^ 3 - 3 * (x * x - 2) + 1 = (x ^ 3 - 3 * x - 1) * (x ^ 3 - 3 * x + 1) := by
  grind

/-- Donc une solution en appelle une autre : si p divise le nonagone en r,
    il le divise en r² − 2. Une paire ouverte ouvre les trois ; d'où trois ou aucune. -/
theorem une_paire_ouvre_les_trois (p r k : Int) (h : r ^ 3 - 3 * r + 1 = p * k) :
    ∃ m, (r * r - 2) ^ 3 - 3 * (r * r - 2) + 1 = p * m :=
  ⟨(r ^ 3 - 3 * r - 1) * k, by rw [le_tour_des_paires, h]; grind⟩

/-- Sur 19 (position 1) : les trois solutions sont 3, 7 et 9, et le geste r ↦ r² − 2
    les fait tourner, 3 → 7 → 9 → 3. Sur 17 (position 8) aussi trois ; sur 11 (position 2) aucune. -/
theorem dix_neuf :
    adresse 19 = 1 ∧
    (3 ^ 3 + 1) % 19 = (3 * 3) % 19 ∧ (7 ^ 3 + 1) % 19 = (3 * 7) % 19 ∧ (9 ^ 3 + 1) % 19 = (3 * 9) % 19 ∧
    (3 * 3 - 2) % 19 = 7 ∧ (7 * 7 - 2) % 19 = 9 ∧ (9 * 9 - 2) % 19 = 3 := by decide

/-- 11, position 2 : aucune des onze places n'ouvre le nonagone. -/
theorem onze_ferme : adresse 11 = 2 ∧ ∀ r : Fin 11, (r.val ^ 3 + 1) % 11 ≠ (3 * r.val) % 11 := by decide

#print axioms le_doublement_fait_le_tour_des_paires
#print axioms le_tour_des_paires
#print axioms une_paire_ouvre_les_trois
#print axioms dix_neuf
#print axioms onze_ferme
