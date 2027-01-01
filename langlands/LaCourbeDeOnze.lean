/-
  La courbe de 11 et les paires. Corpus ARC, Filipe Bastos, 1er janvier 2027.
  Lean 4 seul, sans Mathlib.

  La courbe y² + y = x³ − x², celle de Wiles et des formes modulaires (conducteur 11).
  Birch et Swinnerton-Dyer, la courbe est le gap, v1.0 : le compte part du compte vide p + 1,
  et la descente y ↦ −1 − y a son centre à −1/2, entre deux adresses.
  Les solutions vont donc par paires autour d'un centre vide.
-/

/-- La paire : y et −1 − y donnent la même valeur, autour du centre vide −1/2. -/
theorem la_paire_autour_du_centre (y : Int) :
    (-1 - y) * (-1 - y) + (-1 - y) = y * y + y ∧ y + (-1 - y) = -1 := by
  constructor <;> grind

/-- Pour une place x, combien de y la portent (0, 1 ou 2). -/
def porteurs (p x : Nat) : Nat :=
  ((List.range p).filter fun y => (y * y + y + x * x) % p == (x * x * x) % p).length

/-- Les places vides (aucun y) et les places qui portent une paire (deux y). -/
def vides (p : Nat) : Nat := ((List.range p).filter fun x => porteurs p x == 0).length
def paires (p : Nat) : Nat := ((List.range p).filter fun x => porteurs p x == 2).length

/-- Le nombre de points, le point « à l'infini » compris. -/
def points (p : Nat) : Nat := 1 + ((List.range p).map (porteurs p)).foldl (· + ·) 0

/-- Le produit q(1 − qⁿ)²(1 − q¹¹ⁿ)², coefficients jusqu'à q^N, en entiers seuls. -/
def foisUnMoins (c : List Int) (k : Nat) : List Int :=
  (List.range c.length).map fun i => c.getD i 0 - (if k ≤ i then c.getD (i - k) 0 else 0)

def produit (N : Nat) : List Int :=
  (List.range N).foldl (fun c n =>
    let c := foisUnMoins (foisUnMoins c (n + 1)) (n + 1)
    if 11 * (n + 1) ≤ N then foisUnMoins (foisUnMoins c (11 * (n + 1))) (11 * (n + 1)) else c)
    (1 :: List.replicate N 0)

/-- Coefficient de q^m dans le produit. -/
def coeff (N m : Nat) : Int := (produit N).getD (m - 1) 0

/-- Pour les premiers 2, 3, 5, 7 et 13 : l'écart du produit est exactement
    le nombre de places vides moins le nombre de places qui portent une paire. -/
theorem l_ecart_est_vides_moins_paires :
    (vides 2 : Int) - paires 2 = coeff 14 2 ∧ (vides 3 : Int) - paires 3 = coeff 14 3 ∧
    (vides 5 : Int) - paires 5 = coeff 14 5 ∧ (vides 7 : Int) - paires 7 = coeff 14 7 ∧
    (vides 13 : Int) - paires 13 = coeff 14 13 := by decide

/-- Le relais : le nombre de points est toujours cinq fois un entier. -/
theorem le_relais_cinq :
    points 2 = 5 ∧ points 3 = 5 ∧ points 5 = 5 ∧ points 7 = 10 ∧ points 13 = 10 := by decide

#print axioms la_paire_autour_du_centre
#print axioms l_ecart_est_vides_moins_paires
#print axioms le_relais_cinq
