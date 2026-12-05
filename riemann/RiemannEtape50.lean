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

/-- Le compte sur 1 … 6T + 4 : le tour ouvert (4 places) puis T tours relus depuis la place 5. -/
theorem compte_6T4 (p : ℕ → Prop) [DecidablePred p] (T : ℕ) :
    Nat.count (fun n => p ((n + 1) % 6)) (6 * T + 4) =
      Nat.count (fun n => p ((n + 1) % 6)) 4 + Nat.count (fun k => p ((k + 5) % 6)) 6 * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∀ k, (6 * T + 4 + k + 1) % 6 = (k + 5) % 6 := fun k => by omega
    rw [show 6 * (T + 1) + 4 = (6 * T + 4) + 6 by ring, Nat.count_add, ih]
    simp only [h]
    ring

/-- (a) Les comptes sur 1 … 6T + 4. -/
theorem compte_jusqu_a_6T_plus_4 (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T + 4) = 2 * T + 1 ∧
    Nat.count (fun n => deux ((n + 1) % 6)) (6 * T + 4) = 2 * T + 2 ∧
    Nat.count (fun n => trois ((n + 1) % 6)) (6 * T + 4) = T + 1 ∧
    Nat.count (fun n => axe ((n + 1) % 6)) (6 * T + 4) = T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compte_6T4 rail T]
    have a : Nat.count (fun n => rail ((n + 1) % 6)) 4 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => rail ((k + 5) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring
  · rw [compte_6T4 deux T]
    have a : Nat.count (fun n => deux ((n + 1) % 6)) 4 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => deux ((k + 5) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring
  · rw [compte_6T4 trois T]
    have a : Nat.count (fun n => trois ((n + 1) % 6)) 4 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => trois ((k + 5) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring
  · rw [compte_6T4 axe T]
    have a : Nat.count (fun n => axe ((n + 1) % 6)) 4 = 0 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => axe ((k + 5) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring

/-- (b) Toute puissance de 10 est 6T + 4. -/
theorem puissances_de_dix (k : ℕ) (hk : 1 ≤ k) : ∃ T, 10 ^ k = 6 * T + 4 := by
  have h := puissance_de_dix_adresse_quatre k hk
  exact ⟨10 ^ k / 6, by omega⟩

end Bastos.ARC.Riemann50

#print axioms Bastos.ARC.Riemann50.compte_jusqu_a_6T_plus_4
#print axioms Bastos.ARC.Riemann50.puissances_de_dix
