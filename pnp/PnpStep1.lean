/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
P contre NP, étape 1 (20 décembre 2026) : la racine a deux faces.
Un cercle de 16 pas. Mettre au carré, c'est doubler l'adresse (la paire marche deux pas quand
la position en marche un : La Figure fondamentale, 4.7 quinquies). Les tours sont gardés :
un nombre est (tours, adresse), 16 × tours + adresse.
Lean seul, sans Mathlib, sans tactique de décision par l'absurde. Aucun énoncé sur le coût d'un calcul n'est fait ici.
-/
namespace Bastos.ARC.Pnp1

/-- (a) Monter est un seul geste, et il ne confond rien tant que les tours sont gardés. -/
theorem doubling_keeps_everything (a b : Nat) (h : 2 * a = 2 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (by decide) h

/-- (b) Une position et son opposée (huit pas plus loin) ont le même carré, à un tour près :
    la racine a deux faces, et c'est le tour qui les distingue. -/
theorem a_root_has_two_faces (k : Nat) : 2 * (k + 8) = 2 * k + 16 * 1 := by
  rw [Nat.mul_add]

/-- (c) 1/16 et 9/16 sont opposés ; leurs carrés, 1/8 et 9/8, sont la même direction à un tour d'écart. -/
theorem one_eighth_and_nine_eighths_again : 9 = 1 + 8 ∧ 2 * 9 = 2 * 1 + 16 ∧ 2 * 1 = 2 := by decide

/-- (d) Après n montées, 2^n positions ont la même adresse : elles ne diffèrent que par les tours.
    Pour tout pas c et tout j, la position k + j × c monte sur celle de k, plus j fois (2^n × c). -/
theorem after_n_squarings (n k j c : Nat) :
    2 ^ n * (k + j * c) = 2 ^ n * k + j * (2 ^ n * c) := by
  rw [Nat.mul_add, Nat.mul_left_comm]

/-- (e) Les bits sortis par le pli sont l'écriture du compte des tours (Volume 5, [8.4]).
    Les adresses vont de 1 à 16 ; 16 est la clôture et reste 16, jamais 0.
    Si 2^n × x = 16 × w + r avec r de 1 à 16, doubler donne 16 × (2w) + 2r tant que 2r
    ne dépasse pas la clôture, et 16 × (2w + 1) + (2r − 16) dès qu'il la dépasse.
    Dans les deux cas la nouvelle adresse est encore de 1 à 16.
    (Correction du 20 décembre 2026 : la première écriture inscrivait un tour dès l'égalité
    et une adresse nulle. Règle première du corpus : jamais de 0.) -/
theorem the_bits_are_the_turns (w r : Nat) (h1 : 1 ≤ r) (h16 : r ≤ 16) :
    (2 * r ≤ 16 ∧ 1 ≤ 2 * r ∧ 2 * (16 * w + r) = 16 * (2 * w) + 2 * r) ∨
    (16 < 2 * r ∧ 1 ≤ 2 * r - 16 ∧ 2 * r - 16 ≤ 16 ∧
      2 * (16 * w + r) = 16 * (2 * w + 1) + (2 * r - 16)) := by
  cases Nat.lt_or_ge 16 (2 * r) with
  | inr h =>
    exact Or.inl ⟨h, Nat.le_trans h1 (Nat.le_mul_of_pos_left r (by decide)),
      by rw [Nat.mul_add, Nat.mul_left_comm]⟩
  | inl h =>
    refine Or.inr ⟨h, Nat.sub_pos_of_lt h, ?_, ?_⟩
    · exact Nat.sub_le_of_le_add (Nat.mul_le_mul_left 2 h16)
    · rw [Nat.mul_add 2, Nat.mul_left_comm, Nat.mul_add 16, Nat.mul_one, Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt h)]

/-- (e bis) À la clôture même : le double de 8 est 16, et 16 reste 16. Aucun tour ne s'écrit. -/
theorem the_closure_stays_the_closure (w : Nat) : 2 * (16 * w + 8) = 16 * (2 * w) + 16 := by
  rw [Nat.mul_add, Nat.mul_left_comm]

/-- (f) Avec le compte des tours en main, la descente est un seul geste et n'a qu'une réponse. -/
theorem with_the_turns_the_way_back_is_unique (n x y : Nat) (h : 2 ^ n * x = 2 ^ n * y) : x = y :=
  Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h

end Bastos.ARC.Pnp1
#print axioms Bastos.ARC.Pnp1.doubling_keeps_everything
#print axioms Bastos.ARC.Pnp1.a_root_has_two_faces
#print axioms Bastos.ARC.Pnp1.one_eighth_and_nine_eighths_again
#print axioms Bastos.ARC.Pnp1.after_n_squarings
#print axioms Bastos.ARC.Pnp1.the_bits_are_the_turns
#print axioms Bastos.ARC.Pnp1.the_closure_stays_the_closure
#print axioms Bastos.ARC.Pnp1.with_the_turns_the_way_back_is_unique
