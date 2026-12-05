/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic).

Riemann, étape 50 : le tour ouvert à la place 4.
(a) `compte_jusqu_a_6T_plus_4` : sur les entiers 1 à 6T + 4, les comptes des quatre familles sont
    2T + 1 (rails), 2T + 2 (famille du 2), T + 1 (famille du 3), T (axe). Les T tours fermés
    donnent 2T, 2T, T, T ; le tour ouvert ajoute ses places 1, 2, 3, 4.
(b) `puissances_de_dix` : toute puissance de 10 (k ≥ 1) s'écrit 6T + 4 ; les comptes de 1 à 10^k
    sont donc ceux de (a). Retirer 1, 2, 3 donne, de 4 à 10^k : 2T, 2T + 1, T, T
    (333…332, 333…333, 166…66, 166…66). Le compte par script devient un théorème.
-/
import RiemannEtape40

namespace Bastos.ARC.Riemann50

open Bastos.ARC.Riemann40

/-- (a) Les comptes sur 1 … 6T + 4. -/
theorem compte_jusqu_a_6T_plus_4 (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T + 4) = 2 * T + 1 ∧
    Nat.count (fun n => deux ((n + 1) % 6)) (6 * T + 4) = 2 * T + 2 ∧
    Nat.count (fun n => trois ((n + 1) % 6)) (6 * T + 4) = T + 1 ∧
    Nat.count (fun n => axe ((n + 1) % 6)) (6 * T + 4) = T := by
  obtain ⟨h1, h2, h3, h4⟩ := quatre_familles_par_tour T
  have m0 : (6 * T + 1) % 6 = 1 := by omega
  have m1 : (6 * T + 1 + 1) % 6 = 2 := by omega
  have m2 : (6 * T + 2 + 1) % 6 = 3 := by omega
  have m3 : (6 * T + 3 + 1) % 6 = 4 := by omega
  have e : ∀ (q : ℕ → Prop) [DecidablePred q],
      Nat.count q (6 * T + 4) = Nat.count q (6 * T) + (if q (6 * T) then 1 else 0)
        + (if q (6 * T + 1) then 1 else 0) + (if q (6 * T + 2) then 1 else 0)
        + (if q (6 * T + 3) then 1 else 0) := by
    intro q _
    rw [show 6 * T + 4 = 6 * T + 3 + 1 from rfl, Nat.count_succ,
      show 6 * T + 3 = 6 * T + 2 + 1 from rfl, Nat.count_succ,
      show 6 * T + 2 = 6 * T + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, h1]; simp only [m0, m1, m2, m3, rail, deux, trois, axe]; split_ifs <;> omega
  · rw [e, h2]; simp only [m0, m1, m2, m3, rail, deux, trois, axe]; split_ifs <;> omega
  · rw [e, h3]; simp only [m0, m1, m2, m3, rail, deux, trois, axe]; split_ifs <;> omega
  · rw [e, h4]; simp only [m0, m1, m2, m3, rail, deux, trois, axe]; split_ifs <;> omega

/-- (b) Toute puissance de 10 est 6T + 4. -/
theorem puissances_de_dix (k : ℕ) (hk : 1 ≤ k) : ∃ T, 10 ^ k = 6 * T + 4 := by
  have h := puissance_de_dix_adresse_quatre k hk
  exact ⟨10 ^ k / 6, by omega⟩

end Bastos.ARC.Riemann50

#print axioms Bastos.ARC.Riemann50.compte_jusqu_a_6T_plus_4
#print axioms Bastos.ARC.Riemann50.puissances_de_dix
