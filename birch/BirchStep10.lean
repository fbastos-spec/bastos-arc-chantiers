/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 10 · Aligned is not closed (dated correction, 5 December 2026)

Correction of step 7, `nine_is_the_first_case`, and of step 9, `modulo_closes_the_circle`.
Both were written by the scribe on the labels of the modulo, where the 9 is put to 0, and both
used the word « closes ». The author (5 December 2026): « The modulo does not close the circle.
It creates the shift of rank. » « We remove the 9. The centre is shifted. It is a scrambling. »

Here the same count is made on the numbers, the 9 kept as 9.

(a) `aligned_not_closed`: k × (9 − m) and (9 − k) × m differ by 9 × (k − m): same address,
    k − m turns apart.
(b) `equal_only_when_same`: as numbers they are equal only when k = m.
(c) `walk_never_returns`: a number moved by t turns of 9, t > 0, is never the number it left.
(d) `labels_forget_turns`: the modulo gives 1, 10 and 19 the same label; the numbers differ.
(e) `centre_empty_nine_kept`: with the 9 kept, the mirror x ↦ 9 − x has no fixed number: the
    centre is empty (4.5).
(f) `centre_occupied_under_modulo`: on the labels of the modulo, the mirror has exactly one
    fixed label, 0: the 9, put to 0, sits at the centre.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch10

/-- (a) Same address, k − m turns apart. -/
theorem aligned_not_closed (k m : ℤ) : k * (9 - m) - (9 - k) * m = 9 * (k - m) := by ring

/-- (b) As numbers, the two sides are equal only when k = m. -/
theorem equal_only_when_same (k m : ℤ) : k * (9 - m) = (9 - k) * m ↔ k = m := by
  constructor
  · intro h
    have h2 : 9 * (k - m) = 0 := by linear_combination h
    omega
  · intro h
    subst h
    ring

/-- (c) Turns never bring a number back to itself. -/
theorem walk_never_returns (n t : ℕ) (ht : 0 < t) : n + 9 * t ≠ n := by omega

/-- (d) The modulo gives 1, 10 and 19 the same label; the numbers differ. -/
theorem labels_forget_turns :
    ((10 : ZMod 9) = 1 ∧ (19 : ZMod 9) = 1) ∧ ((10 : ℕ) ≠ 1 ∧ (19 : ℕ) ≠ 1 ∧ (19 : ℕ) ≠ 10) :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- (e) With the 9 kept, the mirror has no fixed number: the centre is empty. -/
theorem centre_empty_nine_kept (x : ℤ) : 9 - x ≠ x := by omega

/-- (f) Under the modulo, the mirror has exactly one fixed label: 0, the 9 put to 0. -/
theorem centre_occupied_under_modulo : ∀ x : ZMod 9, -x = x ↔ x = 0 := by decide

end Bastos.ARC.Birch10
