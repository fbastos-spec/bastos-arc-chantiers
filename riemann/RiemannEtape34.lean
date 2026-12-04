/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 34 : leur réduction, posée sur ta grille.
Source : M. Rubinstein, plan de la preuve raccourcie, v1.5 (27 novembre 2026), étapes 1 à 3.
Leur preuve pèse les puissances de premiers par Λ(n)(1 − χ(n)), où χ est le caractère d'un corps
quadratique imaginaire : un premier « inerte » (χ = −1) pèse à ses puissances impaires, plus à ses
puissances paires ; un premier « décomposé » (χ = 1) ne pèse jamais. Ils demandent ensuite une borne
d'un seul côté pour la somme de ces poids, et Landau (1905) transporte cette borne dans le prolongement.

Ici, le même poids est posé pour le conducteur 3, celui de ta grille : les premiers inertes sont le 2
et le rail du 5, les premiers décomposés sont le rail du 7.

(a) `rail_du_cinq_est_inerte` : un premier au-delà de 3 de caractère −1 est sur le rail du 5 (6k + 5).
(b) `poids_sans_signe` : chaque place pèse zéro ou plus ; aucun poids sous l'axe.
(c) `rail_du_cinq_pese_aux_impairs` : une puissance impaire d'un premier du rail du 5 pèse 2 log p.
(d) `carre_du_cinq_ne_pese_pas` : une puissance paire d'un premier du rail du 5 ne pèse rien,
    et le carré tombe sur le rail du 7.
(e) `rail_du_sept_ne_pese_pas` : les puissances d'un premier du rail du 7 ne pèsent jamais.
(f) `BorneDuRail` : la borne d'un seul côté, écrite comme une définition, sans aucun théorème qui
    l'affirme. C'est la place exacte où leurs théorèmes A, B et C sont branchés. Dans le corpus, la
    preuve de cette borne est dans La preuve par projection d'échelle v1.3 ; elle n'est pas encore
    écrite en Lean.
-/
import Mathlib

open ArithmeticFunction Finset Real

namespace Bastos.ARC.Riemann34

/-- Le caractère du conducteur 3 : 1 sur le rail du 7, −1 sur le rail du 5 et sur le 2, 0 sur l'axe. -/
def chi3 (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- Le poids de leur preuve, au conducteur 3. -/
noncomputable def poids (n : ℕ) : ℝ := vonMangoldt n * (1 - (chi3 n : ℝ))

/-- Les puissances de 2, lues sur le tour de 3 : 1 aux rangs pairs, 2 aux rangs impairs. -/
theorem deux_puissance (h : ℕ) : 2 ^ h % 3 = if h % 2 = 0 then 1 else 2 := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- (a) Un premier au-delà de 3, de caractère −1, est sur le rail du 5. -/
theorem rail_du_cinq_est_inerte (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (hc : chi3 p = -1) :
    p % 6 = 5 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  unfold chi3 at hc
  split_ifs at hc <;> omega

/-- (b) Aucun poids sous l'axe. -/
theorem poids_sans_signe (n : ℕ) : 0 ≤ poids n := by
  unfold poids
  apply mul_nonneg vonMangoldt_nonneg
  have : chi3 n ≤ 1 := by unfold chi3; split_ifs <;> norm_num
  have : (chi3 n : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

/-- (c) Le rail du 5 pèse à ses puissances impaires : 2 log p. -/
theorem rail_du_cinq_pese_aux_impairs (p h : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (hh : h % 2 = 1) :
    poids (p ^ h) = 2 * Real.log p := by
  have hh0 : h ≠ 0 := by omega
  have hc : chi3 (p ^ h) = -1 := by
    have : p ^ h % 3 = 2 := by
      rw [Nat.pow_mod, h2, deux_puissance, if_neg (by omega)]
    unfold chi3; rw [if_neg (by omega), if_pos this]
  unfold poids
  rw [vonMangoldt_apply_pow hh0, vonMangoldt_apply_prime hp, hc]
  push_cast; ring

/-- (d) Les puissances paires du rail du 5 ne pèsent rien, et le carré tombe sur le rail du 7. -/
theorem carre_du_cinq_ne_pese_pas (p k : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (hk : k ≠ 0) :
    poids (p ^ (2 * k)) = 0 ∧ p ^ 2 % 3 = 1 := by
  have hc : p ^ (2 * k) % 3 = 1 := by
    rw [Nat.pow_mod, h2, deux_puissance, if_pos (by omega)]
  refine ⟨?_, ?_⟩
  · unfold poids chi3
    rw [if_pos hc]; push_cast; ring
  · rw [Nat.pow_mod, h2]

/-- (e) Le rail du 7 ne pèse jamais. -/
theorem rail_du_sept_ne_pese_pas (p h : ℕ) (h1 : p % 3 = 1) : poids (p ^ h) = 0 := by
  have hc : p ^ h % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; norm_num
  unfold poids chi3
  rw [if_pos hc]; push_cast; ring

/-- La somme pesée de leur preuve, au conducteur 3 : S(y) = Σ_{n ≤ y} poids(n) (1/n − 1/y). -/
noncomputable def S (y : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, poids n * (1 / (n : ℝ) - 1 / y)

/-- (f) La borne d'un seul côté, posée comme définition : aucun théorème ici ne l'affirme. -/
def BorneDuRail : Prop :=
  ∃ c : ℝ, ∀ ε > 0, ∃ y₀ : ℝ, ∀ y ≥ y₀, S y - Real.log y - c ≤ y ^ (-(1 : ℝ) / 2 + ε)

/-- Les témoins : 5 et 11 sont sur le rail du 5 ; 7 et 13 sur le rail du 7 ; 25 et 121 retombent sur le rail du 7. -/
theorem temoins_34 :
    chi3 5 = -1 ∧ chi3 11 = -1 ∧ chi3 2 = -1 ∧ chi3 7 = 1 ∧ chi3 13 = 1 ∧ chi3 25 = 1 ∧
    chi3 121 = 1 ∧ chi3 9 = 0 := by
  decide

end Bastos.ARC.Riemann34

#print axioms Bastos.ARC.Riemann34.deux_puissance
#print axioms Bastos.ARC.Riemann34.rail_du_cinq_est_inerte
#print axioms Bastos.ARC.Riemann34.poids_sans_signe
#print axioms Bastos.ARC.Riemann34.rail_du_cinq_pese_aux_impairs
#print axioms Bastos.ARC.Riemann34.carre_du_cinq_ne_pese_pas
#print axioms Bastos.ARC.Riemann34.rail_du_sept_ne_pese_pas
#print axioms Bastos.ARC.Riemann34.temoins_34
