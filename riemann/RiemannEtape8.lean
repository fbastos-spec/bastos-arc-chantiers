/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 8 : les carrés en 1-4-7, et les tables inversées.
(a) `tables_inversees` : la colonne k de la table de 9 − n est la colonne 9 − k de la table de n ;
    les 81 cases, le 9 gardé comme 9.
(b) `carre_sur_147` : le carré de tout occupant hors de l'axe 3-6-9 tombe sur 1, 4 ou 7.
(c) `la_boucle`, `boucle_partout` : 5 × 5 = 25 (7), 7 × 7 = 49 (4) ; le carré fait tourner 4 et 7
    l'un dans l'autre, pour tout n, et le 1 reste.
Source : ARC_compensation_2026-11-29_v3, sections 1 et 15 ; Volume 4, Th 6.
-/
import Mathlib

namespace Bastos.ARC.Riemann8

/-- La racine, le 9 gardé comme 9. -/
def racine (n : ℕ) : ℕ := if n % 9 = 0 then 9 else n % 9

/-- (a) Les tables de n et de 9 − n se lisent l'une dans l'autre, inversées. -/
theorem tables_inversees : ∀ n, n < 9 → 0 < n → ∀ k, k < 9 → 0 < k →
    racine (k * (9 - n)) = racine ((9 - k) * n) := by decide

/-- (b) Les carrés hors de l'axe tombent sur 1, 4 ou 7. -/
theorem carre_sur_147 : ∀ r, r < 9 → r % 3 ≠ 0 →
    racine (r * r) = 1 ∨ racine (r * r) = 4 ∨ racine (r * r) = 7 := by decide

/-- (c) La boucle. -/
theorem la_boucle : racine (5 * 5) = 7 ∧ racine (7 * 7) = 4 ∧ racine (4 * 4) = 7 ∧
    racine (1 * 1) = 1 := by decide

/-- (c) La boucle 4 ↔ 7 tient pour tout n. -/
theorem boucle_partout (n : ℕ) (h : racine n = 4 ∨ racine n = 7) :
    (racine n = 4 → racine (n * n) = 7) ∧ (racine n = 7 → racine (n * n) = 4) := by
  unfold racine at *
  have hm : n * n % 9 = (n % 9) * (n % 9) % 9 := Nat.mul_mod n n 9
  have hr : n % 9 < 9 := Nat.mod_lt _ (by norm_num)
  constructor <;> intro h' <;> split_ifs at h' ⊢ <;> simp_all <;> omega

end Bastos.ARC.Riemann8

#print axioms Bastos.ARC.Riemann8.tables_inversees
#print axioms Bastos.ARC.Riemann8.carre_sur_147
#print axioms Bastos.ARC.Riemann8.la_boucle
#print axioms Bastos.ARC.Riemann8.boucle_partout
