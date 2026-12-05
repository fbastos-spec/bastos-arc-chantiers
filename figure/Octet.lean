/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# The octet theorem

ARC corpus, Volume 2, chapter 10 (*The Octet Rule as Arithmetic Necessity*, v6.0, March 2026),
É 10.3, É 10.5, É 10.7.

(a) `octet_theorem`: every subset of 1 to 9 that closes entirely by pairs under x ↦ 9 − x lies in
    1 to 8, so has at most eight elements; 1 to 8 itself closes, with exactly four pairs. The 9
    cannot take part: its partner would be 0, which is not in the system. Eight is the largest
    set closed by complete inversion pairs under the closure 9.
(b) `bipolarity`: no element is its own partner (that would require 4.5), and x ↦ 9 − x is its
    own inverse on 1 to 8.
(c) `pivot_unique`: turning 1 to 8 around a pivot p, the spheres of the two members of every pair
    coincide exactly when p = 4.5.
(d) `four_shells`: four shells of radii 0.5, 1.5, 2.5, 3.5, one pair each: 4 × 2 = 8.
Chemistry (F): Abegg (1904), v⁺ + v⁻ = 8; Lewis (1916), the cubic atom and the shared pair.
-/

namespace Bastos.ARC.Octet

/-- (a) The octet theorem. -/
theorem octet_theorem :
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 9 → (∀ x ∈ S, 1 ≤ 9 - x ∧ 9 - x ∈ S) →
        S ⊆ Finset.Icc 1 8 ∧ S.card ≤ 8) ∧
    (∀ x ∈ Finset.Icc 1 8, 9 - x ∈ Finset.Icc 1 8) ∧
    ((Finset.Icc 1 8).filter (fun x => x < 9 - x)).card = 4 ∧
    (Finset.Icc 1 8).card = 8 := by
  refine ⟨fun S hS hpair => ?_, by decide, by decide, by decide⟩
  have hsub : S ⊆ Finset.Icc 1 8 := by
    intro x hx
    have h19 := Finset.mem_Icc.mp (hS hx)
    have h1 := (hpair x hx).1
    exact Finset.mem_Icc.mpr ⟨h19.1, by omega⟩
  exact ⟨hsub, by simpa using Finset.card_le_card hsub⟩

/-- (b) Bipolarity: no element is its own partner, and the pairing is its own inverse. -/
theorem bipolarity : (∀ x : ℕ, x + x ≠ 9) ∧ (∀ x : ℕ, x ≤ 9 → 9 - (9 - x) = x) :=
  ⟨fun x => by omega, fun x h => by omega⟩

/-- (c) The spheres of every pair coincide exactly when the pivot is 4.5. -/
theorem pivot_unique (p : ℝ) : (∀ x : ℝ, |x - p| = |9 - x - p|) ↔ p = 9 / 2 := by
  constructor
  · intro h
    have h1 := h 1
    rcases abs_eq_abs.mp h1 with h2 | h2 <;> linarith
  · rintro rfl x
    rw [show 9 - x - 9 / 2 = -(x - 9 / 2) by ring, abs_neg]

/-- (d) Four shells, one pair each. -/
theorem four_shells :
    ((4 : ℝ) - 9 / 2 = -(1 / 2) ∧ (3 : ℝ) - 9 / 2 = -(3 / 2) ∧ (2 : ℝ) - 9 / 2 = -(5 / 2) ∧
      (1 : ℝ) - 9 / 2 = -(7 / 2)) ∧ 4 * 2 = 8 := by
  norm_num

end Bastos.ARC.Octet

#print axioms Bastos.ARC.Octet.octet_theorem
#print axioms Bastos.ARC.Octet.bipolarity
#print axioms Bastos.ARC.Octet.pivot_unique
#print axioms Bastos.ARC.Octet.four_shells
