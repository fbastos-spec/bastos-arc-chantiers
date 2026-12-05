/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
import Mathlib

/-!
# Step 40 · The world of 6: four classes, the mirror, powers of ten

On every block of six consecutive integers the places fall into four classes: places 1 and 5
(the rails: integers prime to 6), places 2 and 4 (divisible by 2 only), place 3 (divisible by 3
only) and place 6 (divisible by 6, the closure of the block). On T closed blocks they count
2T, 2T, T and T places, at every scale. Each class is stable under the mirror x ↦ 6 − x of the
places 1 to 5 (centre 3), the place 6 being the closure.

Mirror rule (ARC corpus, Volume 4, Theorem 13): for every M prime to 6, the two rail addresses
of M are conjugate, r₊ + r₋ ≡ 0 on the block of M.

Every power of 10 sits at place 4 of its block of six: 10 = 6 + 4.
-/

namespace Bastos.ARC.Riemann40

/-- The rails: places 1 and 5 of the block of six. -/
abbrev rail (r : ℕ) : Prop := r = 1 ∨ r = 5
/-- Class of 2: places 2 and 4. -/
abbrev two (r : ℕ) : Prop := r = 2 ∨ r = 4
/-- Class of 3: place 3, the centre. -/
abbrev three (r : ℕ) : Prop := r = 3
/-- The axis: place 6, the closure of the block (written 0 by the residue). -/
abbrev axis (r : ℕ) : Prop := r = 0

/-- **Count per block.** For any class of places, the count on T closed blocks (the integers
1 to 6T) is T times the count on one block. -/
theorem count_per_block (p : ℕ → Prop) [DecidablePred p] (T : ℕ) :
    Nat.count (fun n => p ((n + 1) % 6)) (6 * T) =
      Nat.count (fun n => p ((n + 1) % 6)) 6 * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∀ k, (6 * T + k + 1) % 6 = (k + 1) % 6 := fun k => by omega
    rw [show 6 * (T + 1) = 6 * T + 6 by ring, Nat.count_add, ih]
    simp only [h]
    ring

/-- **The four classes do not move.** On T closed blocks: 2T places on the rails, 2T in the
class of 2, T in the class of 3, T on the axis. -/
theorem four_classes_per_block (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T) = 2 * T ∧
    Nat.count (fun n => two ((n + 1) % 6)) (6 * T) = 2 * T ∧
    Nat.count (fun n => three ((n + 1) % 6)) (6 * T) = T ∧
    Nat.count (fun n => axis ((n + 1) % 6)) (6 * T) = T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_per_block rail T]
    have h : Nat.count (fun n => rail ((n + 1) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h]
  · rw [count_per_block two T]
    have h : Nat.count (fun n => two ((n + 1) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h]
  · rw [count_per_block three T]
    have h : Nat.count (fun n => three ((n + 1) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h, one_mul]
  · rw [count_per_block axis T]
    have h : Nat.count (fun n => axis ((n + 1) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h, one_mul]

/-- **The mirror of the block of six.** x and 6 − x lie in the same class: places 1 and 5, and
places 2 and 4, are exchanged; the centre 3 and the closure 6 are their own images. -/
theorem classes_stable_under_mirror (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 6) :
    (rail (x % 6) ↔ rail ((6 - x) % 6)) ∧ (two (x % 6) ↔ two ((6 - x) % 6)) ∧
    (three (x % 6) ↔ three ((6 - x) % 6)) ∧ (axis (x % 6) ↔ axis ((6 - x) % 6)) := by
  obtain ⟨h1, h6⟩ := hx
  interval_cases x <;> decide

/-- **Mirror rule** (Volume 4, Theorem 13). For every M prime to 6, if M divides 6a + 1 and
6b − 1, then M divides a + b: the two rail addresses are conjugate. -/
theorem mirror_rule (M a b : ℤ) (hM : IsCoprime M 6)
    (ha : M ∣ 6 * a + 1) (hb : M ∣ 6 * b - 1) : M ∣ a + b := by
  have h : M ∣ 6 * (a + b) := by
    have e : 6 * a + 1 + (6 * b - 1) = 6 * (a + b) := by ring
    rw [← e]
    exact dvd_add ha hb
  exact hM.dvd_of_dvd_mul_left h

/-- The mirror rule on 35: 35 divides 6 × 29 + 1 = 175 and 6 × 6 − 1 = 35, and 29 + 6 = 35. -/
theorem mirror_of_35 :
    (35 : ℤ) ∣ 6 * 29 + 1 ∧ (35 : ℤ) ∣ 6 * 6 - 1 ∧ (29 : ℤ) + 6 = 35 := by
  refine ⟨⟨5, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩

/-- **Every power of 10 sits at place 4 of the block of six.** -/
theorem power_of_ten_at_place_four (k : ℕ) (hk : 1 ≤ k) : 10 ^ k % 6 = 4 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    all_goals norm_num

-- French names kept as aliases (cited in earlier documents).
alias compte_par_tour := count_per_block
alias quatre_familles_par_tour := four_classes_per_block
alias familles_sont_les_orbites_du_miroir := classes_stable_under_mirror
alias regle_des_miroirs := mirror_rule
alias miroir_du_35 := mirror_of_35
alias puissance_de_dix_adresse_quatre := power_of_ten_at_place_four

end Bastos.ARC.Riemann40

#print axioms Bastos.ARC.Riemann40.count_per_block
#print axioms Bastos.ARC.Riemann40.four_classes_per_block
#print axioms Bastos.ARC.Riemann40.classes_stable_under_mirror
#print axioms Bastos.ARC.Riemann40.mirror_rule
#print axioms Bastos.ARC.Riemann40.mirror_of_35
#print axioms Bastos.ARC.Riemann40.power_of_ten_at_place_four
