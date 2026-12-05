/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
# Step 51 · Nine is the unique balanced closure (ARC corpus, *La Genèse*, v0.3)

« Among all closures divisible by 3, only one has the order of its axis equal to its index, only
one has a pure centre (4.5, between two places), only one carries four complete pairs: 9 = 3².
Even closures have their centre on an occupied place. Nine is the unique balanced closure. »

A closure m carries the places 1 to m; the mirror is x ↦ m − x.
(a) `axis_closed_iff_three_dvd`: the multiples of 3 are stable under the mirror iff 3 divides m.
(b) `even_closure_centre_occupied`: an even closure has its centre on the place m / 2.
(c) `odd_closure_centre_empty`: an odd closure has no place fixed by the mirror.
(d) `axis_order`: on 3k places, the axis has exactly k places.
(e) `complete_pairs`: an odd closure 2j + 1 carries exactly j pairs.
(f) `nine_unique_balanced_closure`: among closures divisible by 3, empty centre, axis of order 3
    and four complete pairs together hold for 9 and only 9.
The block of six has a full centre (3); the block of nine has an empty centre (4.5).
-/
import Mathlib

namespace Bastos.ARC.Riemann51

/-- (a) The axis is closed under the mirror iff 3 divides the closure. -/
theorem axis_closed_iff_three_dvd (m : ℕ) (hm : 3 ≤ m) :
    (∀ x, 3 ∣ x → x ≤ m → 3 ∣ m - x) ↔ 3 ∣ m := by
  constructor
  · intro h
    have := h 3 (dvd_refl 3) hm
    omega
  · intro h x hx _
    omega

/-- (b) An even closure has its centre on a place. -/
theorem even_closure_centre_occupied (m : ℕ) (hm : 0 < m) (h : 2 ∣ m) :
    ∃ a, 0 < a ∧ a < m ∧ m - a = a := ⟨m / 2, by omega, by omega, by omega⟩

/-- (c) An odd closure has no place fixed by the mirror. -/
theorem odd_closure_centre_empty (m : ℕ) (h : m % 2 = 1) : ¬ ∃ a, a ≤ m ∧ m - a = a := by
  rintro ⟨a, h1, h2⟩
  omega

/-- (d) On 3k places, the axis (the multiples of 3) has exactly k places. -/
theorem axis_order (k : ℕ) : Nat.count (fun n => (n + 1) % 3 = 0) (3 * k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∀ j, (3 * k + j + 1) % 3 = (j + 1) % 3 := fun j => by omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Nat.count_add, ih]
    simp only [h]
    have h3 : Nat.count (fun j => (j + 1) % 3 = 0) 3 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h3]

/-- (e) An odd closure 2j + 1 carries exactly j pairs (a, 2j + 1 − a), 1 ≤ a ≤ j. -/
theorem complete_pairs (j : ℕ) :
    Nat.count (fun a => 0 < a ∧ 2 * a < 2 * j + 1) (2 * j + 1) = j := by
  rw [Nat.count_eq_card_filter_range]
  have e : (Finset.range (2 * j + 1)).filter (fun a => 0 < a ∧ 2 * a < 2 * j + 1)
      = Finset.Icc 1 j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [e, Nat.card_Icc]
  omega

/-- (f) Nine is the unique balanced closure. -/
theorem nine_unique_balanced_closure (m : ℕ) (h3 : 3 ∣ m) :
    ((¬ ∃ a, a ≤ m ∧ m - a = a) ∧ m / 3 = 3 ∧ (m - 1) / 2 = 4) ↔ m = 9 := by
  constructor
  · rintro ⟨_, h, _⟩
    omega
  · rintro rfl
    refine ⟨odd_closure_centre_empty 9 (by norm_num), by norm_num, by norm_num⟩

/-- The block of nine: axis of order 3, four pairs, empty centre. -/
example : Nat.count (fun n => (n + 1) % 3 = 0) 9 = 3 := axis_order 3
example : Nat.count (fun a => 0 < a ∧ 2 * a < 9) 9 = 4 := complete_pairs 4

/-- The block of six: full centre, at 3. -/
example : ∃ a, 0 < a ∧ a < 6 ∧ 6 - a = a := even_closure_centre_occupied 6 (by norm_num) (by norm_num)

-- French names kept as aliases (cited in earlier documents).
alias axe_ssi_trois_divise := axis_closed_iff_three_dvd
alias centre_pair_occupe := even_closure_centre_occupied
alias centre_impair_vide := odd_closure_centre_empty
alias ordre_de_l_axe := axis_order
alias paires_completes := complete_pairs
alias neuf_unique_cloture_equilibree := nine_unique_balanced_closure

end Bastos.ARC.Riemann51

#print axioms Bastos.ARC.Riemann51.axis_closed_iff_three_dvd
#print axioms Bastos.ARC.Riemann51.even_closure_centre_occupied
#print axioms Bastos.ARC.Riemann51.odd_closure_centre_empty
#print axioms Bastos.ARC.Riemann51.axis_order
#print axioms Bastos.ARC.Riemann51.complete_pairs
#print axioms Bastos.ARC.Riemann51.nine_unique_balanced_closure
