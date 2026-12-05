/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 3: the shifted centre, the lost axis, the lost 6.
Same method as Yang-Mills: we propose no bound; we show Lean what their tool erases.

The author (3 December 2026): « They shifted the centre, they put a 0 in place of the nine,
they lost the axis and the empty centre. They no longer know where the 6 is. »

(a) `mirror_without_fixed_point`: on the cadastre 1 to 8, the mirror x ↦ 9 − x has no fixed point;
    the centre 4.5 is empty (Volume 5, [4.1]; Le Zéro non construisible, §1).
(b) `their_mirror_has_fixed_point`: once 9 is written as 0, the mirror becomes a ↦ −a, and its only
    fixed point is 0: the empty centre is replaced by an address (same gesture as Yang-Mills, step 25).
(c) `axis_centre_six`: the 3-6-9 axis has its centre at 6.
(d) `axis_written_zero_three_six`: once 9 is written as 0, the axis becomes 0-3-6; its centre moves from 6 to 3.
(e) `rails_around_six`: the two rails are held by the 6: 6k + 5 and 6k + 7 have their centre at 6k + 6.
(f) `six_written_zero`: on the block of 6, the 6 is written 0; the rails 5 and 7 become −1 and +1 around 0,
    and the mirror a ↦ −a fixes two addresses, 0 and 3: the axis is taken for a fixed point.
Nothing is assumed. Proofs may be corrected; statements never.
-/
import Mathlib

namespace Bastos.ARC.Riemann3

/-- (a) The cadastre: the mirror x ↦ 9 − x has no fixed point from 1 to 8. The centre 4.5 is empty. -/
theorem mirror_without_fixed_point : ∀ x : ℕ, 1 ≤ x → x ≤ 8 → 9 - x ≠ x := by
  intro x _ _; omega

/-- (a) No integer is at the centre: x + x = 9 has no solution. -/
theorem empty_centre : ¬ ∃ x : ℕ, x + x = 9 := by
  rintro ⟨x, h⟩; omega

/-- (b) 9 written as 0: the mirror becomes a ↦ −a, and it fixes exactly 0. -/
theorem their_mirror_has_fixed_point : ∀ a : ZMod 9, -a = a ↔ a = 0 := by decide

/-- (b) 9 is written as 0. -/
theorem nine_written_zero : (9 : ZMod 9) = 0 := by decide

/-- (c) The 3-6-9 axis has its centre at 6. -/
theorem axis_centre_six : (3 + 9) / 2 = 6 ∧ 3 + 6 + 9 = 3 * 6 := by norm_num

/-- (d) 9 written as 0: the axis {3, 6, 9} becomes {0, 3, 6}. -/
theorem axis_written_zero_three_six :
    (({3, 6, 9} : Finset (ZMod 9)) = {0, 3, 6}) ∧ (0 + 6) / 2 = 3 := by
  refine ⟨by decide, by norm_num⟩

/-- (e) The two rails are held by the 6: their centre is 6k + 6. -/
theorem rails_around_six (k : ℕ) : (6 * k + 5) + (6 * k + 7) = 2 * (6 * k + 6) := by ring

/-- (f) On the block of 6, the 6 is written 0, and the rails become −1 and +1 around 0. -/
theorem six_written_zero : (6 : ZMod 6) = 0 ∧ (5 : ZMod 6) = -1 ∧ (7 : ZMod 6) = 1 := by decide

/-- (f) The mirror a ↦ −a of the block of 6 fixes two addresses, 0 and 3: the axis is taken for a fixed point. -/
theorem mirror_of_block_six : ∀ a : ZMod 6, -a = a ↔ a = 0 ∨ a = 3 := by decide

-- French names kept as aliases (cited in earlier documents).
alias miroir_sans_point_fixe := mirror_without_fixed_point
alias centre_vide := empty_centre
alias leur_miroir_a_un_point_fixe := their_mirror_has_fixed_point
alias neuf_ecrit_zero := nine_written_zero
alias axe_centre_six := axis_centre_six
alias axe_ecrit_zero_trois_six := axis_written_zero_three_six
alias rails_autour_du_six := rails_around_six
alias six_ecrit_zero := six_written_zero
alias miroir_du_tour_de_six := mirror_of_block_six

end Bastos.ARC.Riemann3

#print axioms Bastos.ARC.Riemann3.mirror_without_fixed_point
#print axioms Bastos.ARC.Riemann3.empty_centre
#print axioms Bastos.ARC.Riemann3.their_mirror_has_fixed_point
#print axioms Bastos.ARC.Riemann3.nine_written_zero
#print axioms Bastos.ARC.Riemann3.axis_centre_six
#print axioms Bastos.ARC.Riemann3.axis_written_zero_three_six
#print axioms Bastos.ARC.Riemann3.rails_around_six
#print axioms Bastos.ARC.Riemann3.six_written_zero
#print axioms Bastos.ARC.Riemann3.mirror_of_block_six
