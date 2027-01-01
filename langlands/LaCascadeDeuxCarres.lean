/-
  La cascade et les deux carrés. Corpus ARC, Filipe Bastos, 1er janvier 2027.
  Lean 4 seul, sans Mathlib, sans axiome ajouté.

  La cascade (Modulo v2.1, §2.3) : n = 9 × tours + adresse, l'adresse de 1 à 9,
  le 9 gardé comme 9, puis on recommence sur les tours.
  dsum n est la somme de tous les chiffres de la cascade.
-/

/-- Somme des chiffres de la cascade (chiffres 1 à 9, sans zéro). -/
def dsum : Nat → Nat
  | 0 => 0
  | n + 1 => (n % 9 + 1) + dsum (n / 9)
termination_by m => m

/-- Chaque nombre est la somme de sa cascade plus un paquet de huit.
    Au crayon : 9 = 8 + 1, donc chaque puissance de 9 est 8 × (entier) + 1. -/
theorem cascade_plus_huit : ∀ m : Nat, ∃ T, m = dsum m + 8 * T
  | 0 => ⟨0, by simp [dsum]⟩
  | n + 1 => by
      obtain ⟨T, hT⟩ := cascade_plus_huit (n / 9)
      refine ⟨n / 9 + T, ?_⟩
      have h1 := Nat.div_add_mod n 9
      simp only [dsum]
      omega
termination_by m => m

/-- Le nombre et la somme de sa cascade tombent à la même place dans le compte par 8,
    donc aussi dans le compte par 4 : c'est ce que la loi des deux carrés lit. -/
theorem meme_place_par_huit (m : Nat) : m % 8 = dsum m % 8 := by
  obtain ⟨T, h⟩ := cascade_plus_huit m
  omega

theorem meme_place_par_quatre (m : Nat) : m % 4 = dsum m % 4 := by
  obtain ⟨T, h⟩ := cascade_plus_huit m
  omega

/-- Pascal, la ligne 1 2 1 : passer du carré de b au carré voisin,
    c'est ajouter 2 × b (leur écart) puis 1 (leur point « à l'infini »). -/
theorem pascal_un_deux_un (b : Nat) : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

/-- Leur borne de Ramanujan sur la courbe du carré, lue dans la figure :
    si p = a² + b² avec un côté a non vide, alors b² est plus petit que p,
    donc leur écart 2 × b a un carré plus petit que 4 × p. -/
theorem ramanujan_dans_le_carre (a b p : Nat) (h : a * a + b * b = p) (ha : 0 < a) :
    b * b < p ∧ 4 * (b * b) < 4 * p := by
  have := Nat.mul_pos ha ha
  omega

/-- 137 : le premier 4² + 11², l'écart 22, le point 1, la courbe 4² + 12² = 160. -/
theorem cent_trente_sept :
    4 * 4 + 11 * 11 = 137 ∧ 137 + 2 * 11 + 1 = 160 ∧ 4 * 4 + 12 * 12 = 160 := by decide

/-- Compte direct des points de y² = x³ − x pour un premier p (plus le point « à l'infini »). -/
def pointsCourbe (p : Nat) : Nat :=
  1 + ((List.range p).map fun x =>
    ((List.range p).filter fun y => (y * y + x) % p == (x * x * x) % p).length).foldl (· + ·) 0

#eval pointsCourbe 137   -- 160
#eval dsum 137   -- 9  : cascade 1 6 2, compte par 4 sur la place 1, deux carrés (4² + 11²)
#eval dsum 163   -- 11 : cascade 1 9 1, compte par 4 sur la place 3, jamais deux carrés
#print axioms meme_place_par_quatre
#print axioms cascade_plus_huit
#print axioms meme_place_par_huit
#print axioms pascal_un_deux_un
#print axioms ramanujan_dans_le_carre
#print axioms cent_trente_sept
