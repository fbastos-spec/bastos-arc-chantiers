/-
  Le shtuka démonté : la ligne de Pascal et le Frobenius.
  Filipe Bastos, corpus ARC, 2 janvier 2027. Lean seul, sans Mathlib, sans modulo écrit comme objet :
  « % » ne sert ici qu'à lire l'adresse dans un tour, et chaque énoncé se lit sur des entiers comptés.
-/

/-- La ligne n du triangle de Pascal, terme k, par la seule règle d'addition de Pascal. -/
def pas : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pas n k + pas n (k + 1)

/-- La ligne 7 : 1 7 21 35 35 21 7 1. -/
theorem ligne_sept :
    [pas 7 0, pas 7 1, pas 7 2, pas 7 3, pas 7 4, pas 7 5, pas 7 6, pas 7 7]
      = [1, 7, 21, 35, 35, 21, 7, 1] := by decide

/-- Aux premiers 2, 3, 5, 7, 11, 13, tout le milieu de la ligne est fait de tours entiers du premier :
    c'est ce milieu que l'écriture modulo pose 0, et c'est pourquoi le Frobenius y existe. -/
theorem milieu_deux : ∀ k < 1, pas 2 (k + 1) % 2 = 0 := by decide
theorem milieu_trois : ∀ k < 2, pas 3 (k + 1) % 3 = 0 := by decide
theorem milieu_cinq : ∀ k < 4, pas 5 (k + 1) % 5 = 0 := by decide
theorem milieu_sept : ∀ k < 6, pas 7 (k + 1) % 7 = 0 := by decide
theorem milieu_onze : ∀ k < 10, pas 11 (k + 1) % 11 = 0 := by decide
theorem milieu_treize : ∀ k < 12, pas 13 (k + 1) % 13 = 0 := by decide

/-- Sur les entiers, le milieu reste : (1 + 1)^7 = 128, et 1^7 + 1^7 = 2.
    Le Frobenius n'y respecte pas l'addition. -/
theorem le_milieu_reste : (1 + 1) ^ 7 = 128 ∧ 1 ^ 7 + 1 ^ 7 = 2 := by decide

/-- La ligne 9 garde deux survivants, aux places 3 et 6, et eux seuls : C(9,3) = C(9,6) = 84,
    qui tombe à l'adresse 3 du tour de 9 ; toutes les autres places du milieu font des tours entiers. -/
theorem neuf_garde_trois_et_six :
    pas 9 3 = 84 ∧ pas 9 6 = 84 ∧ pas 9 3 % 9 = 3 ∧ pas 9 6 % 9 = 3 ∧
    pas 9 1 % 9 = 0 ∧ pas 9 2 % 9 = 0 ∧ pas 9 4 % 9 = 0 ∧
    pas 9 5 % 9 = 0 ∧ pas 9 7 % 9 = 0 ∧ pas 9 8 % 9 = 0 := by decide

#print axioms milieu_treize
#print axioms neuf_garde_trois_et_six
