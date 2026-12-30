/-
  Le carré dans le cercle de Shao Yong — Filipe Bastos, corpus ARC, CC BY 4.0
  Lean 4, sans Mathlib, sans sorry, sans axiome autre que propext. Tout par `decide`.
  Un hexagramme est lu 8 × (trigramme du haut) + (trigramme du bas), de 0 à 63.
-/
namespace Bastos.ARC.ShaoYong

/-- Racine numérique, le 0 lu 9 (règle du cadastre). -/
def dr (n : Nat) : Nat := if n % 9 == 0 then 9 else n % 9

/-- Le carré de 8 × 8 : ligne r, colonne c, avec 63 en haut à gauche. -/
def cell (i j : Nat) : Nat := 8 * (7 - i) + (7 - j)

def diag9 : List Nat := (List.range 8).map fun i => cell i i
def diag7 : List Nat := (List.range 8).map fun i => cell i (7 - i)

/-- Inverser chaque trait sur k traits, sans `xor`. -/
def flip : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (1 - n % 2) + 2 * flip k (n / 2)

/-- Le cercle : 63 jusqu'à 32 d'un côté, 0 jusqu'à 31 de l'autre. -/
def circ : List Nat := ((List.range 32).map fun i => 63 - i) ++ List.range 32

theorem the_diagonal_of_nine :
    diag9 = [63, 54, 45, 36, 27, 18, 9, 0] ∧
    diag9.all (fun v => v / 8 == v % 8) = true ∧
    diag9.map dr = [9, 9, 9, 9, 9, 9, 9, 9] := by decide

theorem the_diagonal_of_seven :
    diag7 = [56, 49, 42, 35, 28, 21, 14, 7] ∧
    diag7.all (fun v => v / 8 + v % 8 == 7) = true ∧
    diag7.map dr = [2, 4, 6, 8, 1, 3, 5, 7] := by decide

theorem the_diameters_of_sixty_three :
    circ.length = 64 ∧
    (List.range 64).all (fun n => flip 6 n == 63 - n) = true ∧
    (List.range 64).all (fun i =>
      circ.getD i 0 + circ.getD ((i + 32) % 64) 0 == 63 &&
      flip 6 (circ.getD i 0) == circ.getD ((i + 32) % 64) 0) = true ∧
    63 = 9 * 7 ∧ dr 63 = 9 := by decide

/-- Le centre, compté en doubles pour rester dans les entiers : 2 × 31,5 = 63. -/
theorem the_centre_is_a_half :
    [cell 3 3, cell 3 4, cell 4 3, cell 4 4] = [36, 35, 28, 27] ∧
    cell 3 3 + cell 4 4 = 63 ∧ cell 3 4 + cell 4 3 = 63 ∧
    2 * diag9.foldl (· + ·) 0 = 8 * 63 ∧ 2 * diag7.foldl (· + ·) 0 = 8 * 63 ∧
    9 * 7 = 63 ∧ 7 * 9 = 63 := by decide

/-- Chaque diagonale fois la moitié de l'autre, compté en doubles : 7 × 9 = 9 × 7 = 2 × 31,5.
    11 / 3,5 = 22/7 et 11 / 4,5 = 22/9, écrits sans fraction : 11 × 2 × 7 = 22 × 7, 11 × 2 × 9 = 22 × 9. -/
theorem each_diagonal_by_half_the_other :
    7 * 9 = 63 ∧ 9 * 7 = 63 ∧ 2 * (cell 3 3 + cell 4 4) = 2 * 63 ∧
    11 * 2 * 7 = 22 * 7 ∧ 11 * 2 * 9 = 22 * 9 := by decide

#print axioms the_centre_is_a_half
#print axioms each_diagonal_by_half_the_other
#print axioms the_diagonal_of_nine
#print axioms the_diagonal_of_seven
#print axioms the_diameters_of_sixty_three
end Bastos.ARC.ShaoYong
