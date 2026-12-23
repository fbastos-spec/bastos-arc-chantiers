/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# Hodge, aside 1 · Over the rationals no finite turn survives (reading of Volume 5, [13.15]; kept outside the chain)

A finite turn is a point that is not nothing and that comes back to nothing after a finite number
of steps. The simplest one is a switch: one step flips it, two steps bring it back.

(a) `no_finite_turn_over_the_rationals`: a rational number that n steps bring back to nothing,
    with n not zero, is already nothing.
(b) `a_finite_turn_exists`: on the switch, one step is not nothing and two steps are nothing.
(c) `a_rational_reading_sends_it_to_nothing`: every reading of the switch into the rationals
    that keeps the law of addition sends the step onto nothing.
(d) `the_turn_is_kept_where_the_closure_is`: a reading into a closed circle keeps the step.

What is not here, and is cited, not proved: that their cohomology is written with rational
coefficients (their own statement reads `H^1(X; ℚ)` and `Hdg^p(X; ℚ)`); that with whole
coefficients their statement fails, and fails on finite turns (Atiyah and Hirzebruch, 1962).
Statement (a) is on the rationals themselves; the same statement for every rational vector space
needs Mathlib and is to be compiled in the repository.
This file imports nothing. Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.HodgeAside1

/-- (a) Over the rationals, what n steps bring back to nothing is already nothing. -/
theorem no_finite_turn_over_the_rationals (n : Nat) (hn : n ≠ 0) (x : Rat)
    (h : (n : Rat) * x = 0) : x = 0 := by
  rcases Rat.mul_eq_zero.mp h with h1 | h1
  · exact absurd (by exact_mod_cast h1) hn
  · exact h1

/-- (b) The switch: one step is not nothing, two steps are nothing. -/
theorem a_finite_turn_exists : true ≠ false ∧ Bool.xor true true = false := by
  constructor
  · decide
  · decide

/-- (c) Every reading of the switch into the rationals that keeps the law of addition
sends the step onto nothing. -/
theorem a_rational_reading_sends_it_to_nothing (f : Bool → Rat)
    (hf : ∀ a b : Bool, f (Bool.xor a b) = f a + f b) : f true = 0 := by
  have h0 : f false = f false + f false := by simpa using hf false false
  have h1 : f false = f true + f true := by simpa using hf true true
  grind

/-- (d) A reading into a closed circle keeps the step. -/
theorem the_turn_is_kept_where_the_closure_is :
    ∃ g : Bool → Bool, (∀ a b : Bool, g (Bool.xor a b) = Bool.xor (g a) (g b)) ∧
      g true ≠ g false :=
  ⟨id, fun _ _ => rfl, by decide⟩

end Bastos.ARC.HodgeAside1

#print axioms Bastos.ARC.HodgeAside1.no_finite_turn_over_the_rationals
#print axioms Bastos.ARC.HodgeAside1.a_finite_turn_exists
#print axioms Bastos.ARC.HodgeAside1.a_rational_reading_sends_it_to_nothing
#print axioms Bastos.ARC.HodgeAside1.the_turn_is_kept_where_the_closure_is
