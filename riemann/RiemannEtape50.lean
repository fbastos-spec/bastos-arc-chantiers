/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
# Step 50 · The open block at place 4

(a) `count_up_to_6T_plus_4`: on the integers 1 to 6T + 4, the four classes count 2T + 1 (rails),
    2T + 2 (class of 2), T + 1 (class of 3), T (axis): T closed blocks give 2T, 2T, T, T and the
    open block adds its places 1, 2, 3, 4.
(b) `powers_of_ten`: every power of 10 (k ≥ 1) is 6T + 4; removing 1, 2, 3 gives, from 4 to 10^k,
    2T, 2T + 1, T, T (333…332, 333…333, 166…66, 166…66).
-/
import RiemannEtape40

namespace Bastos.ARC.Riemann50

open Bastos.ARC.Riemann40

/-- The count on 1 … 6T + 4: the open block (4 places), then T blocks read from place 5. -/
theorem count_6T4 (p : ℕ → Prop) [DecidablePred p] (T : ℕ) :
    Nat.count (fun n => p ((n + 1) % 6)) (6 * T + 4) =
      Nat.count (fun n => p ((n + 1) % 6)) 4 + Nat.count (fun k => p ((k + 5) % 6)) 6 * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∀ k, (6 * T + 4 + k + 1) % 6 = (k + 5) % 6 := fun k => by omega
    rw [show 6 * (T + 1) + 4 = (6 * T + 4) + 6 by ring, Nat.count_add, ih]
    simp only [h]
    ring

/-- (a) The counts on 1 … 6T + 4. -/
theorem count_up_to_6T_plus_4 (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T + 4) = 2 * T + 1 ∧
    Nat.count (fun n => two ((n + 1) % 6)) (6 * T + 4) = 2 * T + 2 ∧
    Nat.count (fun n => three ((n + 1) % 6)) (6 * T + 4) = T + 1 ∧
    Nat.count (fun n => axis ((n + 1) % 6)) (6 * T + 4) = T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_6T4 rail T]
    have a : Nat.count (fun n => rail ((n + 1) % 6)) 4 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => rail ((k + 5) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring
  · rw [count_6T4 two T]
    have a : Nat.count (fun n => two ((n + 1) % 6)) 4 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => two ((k + 5) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring
  · rw [count_6T4 three T]
    have a : Nat.count (fun n => three ((n + 1) % 6)) 4 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => three ((k + 5) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring
  · rw [count_6T4 axis T]
    have a : Nat.count (fun n => axis ((n + 1) % 6)) 4 = 0 := by
      first | decide | rfl | simp [Nat.count_succ]
    have b : Nat.count (fun k => axis ((k + 5) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [a, b]; ring

/-- (b) Every power of 10 is 6T + 4. -/
theorem powers_of_ten (k : ℕ) (hk : 1 ≤ k) : ∃ T, 10 ^ k = 6 * T + 4 := by
  have h := power_of_ten_at_place_four k hk
  exact ⟨10 ^ k / 6, by omega⟩

-- French names kept as aliases (cited in earlier documents).
alias compte_6T4 := count_6T4
alias compte_jusqu_a_6T_plus_4 := count_up_to_6T_plus_4
alias puissances_de_dix := powers_of_ten

end Bastos.ARC.Riemann50

#print axioms Bastos.ARC.Riemann50.count_up_to_6T_plus_4
#print axioms Bastos.ARC.Riemann50.powers_of_ten
