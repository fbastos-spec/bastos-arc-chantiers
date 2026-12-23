/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 9 · When there is no address: the third takes a player

The third for each passes every count (step 7). So a player whose value the counts fix
is fixed at the third, and a player at the third is neither chosen nor left out.
(a) The local third, five players: three lines hold players b, c, f together with a and e,
    a fourth line holds b, c, f alone. Whatever the closure d, the counts force b = c = f
    and three times b = d: these three are fixed at the third, while a and e keep some play.
(b) Three times a whole number is never one: at the closure 1, the third is no position.
(c) Third level, six players: an instance with no address at all...
(d) ...where nobody is fixed: at the same closure 6 the counts have two answers
    that differ on every player.
Small cases, by evaluation and by direct rewriting. The count over all instances with
4, 5 and 6 players is made by script. No `sorry`, no Mathlib.
-/
namespace Bastos.ARC.Pnp9

def n (b : Bool) : Nat := if b then 1 else 0
def one3 (a b c : Bool) : Bool := n a + n b + n c == 1

theorem three_times (b : Nat) : 3 * b = b + b + b := by
  rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]

/-- (a) The local third: the counts fix b, c and f at the third of the closure. -/
theorem the_third_takes_three_players (a b c f e d : Nat)
    (h1 : a + b + e = d) (h2 : a + c + e = d) (h3 : a + f + e = d) (h4 : b + c + f = d) :
    b = c ∧ c = f ∧ 3 * b = d := by
  have hbc : b = c := Nat.add_left_cancel (Nat.add_right_cancel (h1.trans h2.symm))
  have hcf : c = f := Nat.add_left_cancel (Nat.add_right_cancel (h2.trans h3.symm))
  refine ⟨hbc, hcf, ?_⟩
  rw [three_times, ← h4, ← hcf, ← hbc]

/-- (b) Three times a whole number is never one. -/
theorem the_third_is_no_position : ∀ b : Nat, 3 * b ≠ 1
  | 0 => by decide
  | b + 1 => by
    intro h
    rw [Nat.mul_succ] at h
    injection h with h
    injection h

/-- (c) Third level: six players, five lines, and no address at all. -/
theorem an_instance_with_no_address : ∀ a b c d e f : Bool,
    (one3 a e f && one3 b c f && one3 b d f && one3 c d e && one3 c d f) = false := by decide

/-- (d) ...and nobody is fixed: two answers of the counts at the closure 6, different on every player. -/
theorem and_nobody_is_fixed :
    (2 + 2 + 2 = 6 ∧ 2 + 2 + 2 = 6 ∧ 2 + 2 + 2 = 6 ∧ 2 + 2 + 2 = 6 ∧ 2 + 2 + 2 = 6) ∧
    (6 + 0 + 0 = 6 ∧ 3 + 3 + 0 = 6 ∧ 3 + 3 + 0 = 6 ∧ 3 + 3 + 0 = 6 ∧ 3 + 3 + 0 = 6) ∧
    (2 ≠ 6 ∧ 2 ≠ 3 ∧ 2 ≠ 0) := by decide

end Bastos.ARC.Pnp9

#print axioms Bastos.ARC.Pnp9.the_third_takes_three_players
#print axioms Bastos.ARC.Pnp9.the_third_is_no_position
#print axioms Bastos.ARC.Pnp9.an_instance_with_no_address
#print axioms Bastos.ARC.Pnp9.and_nobody_is_fixed
