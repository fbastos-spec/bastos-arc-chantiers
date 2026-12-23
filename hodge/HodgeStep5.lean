/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# Hodge, step 5 · The repair of 1962: "a multiple is enough"

Their gesture, isolated. When every cycle of a variety comes with a count
that is a multiple of g (Kollár 1992: on some threefolds every curve has a
degree divisible by g), the cycles reach only the multiples of g.
With integers the generator 1 is not reached as soon as g ≥ 2.
With rational coefficients the question becomes "is SOME multiple reached?",
and the answer is yes for every g: the number g can no longer be read.
No `sorry`, no Mathlib.
-/
namespace Bastos.ARC.Hodge5

/-- What the cycles reach with integer coefficients: the multiples of g. -/
def reachInt (g x : Nat) : Prop := ∃ k, g * k = x

/-- What the rational statement asks: that some multiple n·x, n ≥ 1, be reached. -/
def reachRat (g x : Nat) : Prop := ∃ n, 0 < n ∧ reachInt g (n * x)

/-- With integers, the generator is reached only when g = 1. -/
theorem the_generator_is_reached_only_by_one (g : Nat) : reachInt g 1 ↔ g = 1 := by
  constructor
  · intro ⟨k, h⟩
    exact Nat.dvd_one.mp ⟨k, h.symm⟩
  · intro h
    exact ⟨1, by rw [h]⟩

/-- Kollár's case in small: every count is a multiple of 5, the generator is missed. -/
theorem five_misses_the_generator : ¬ reachInt 5 1 := by
  intro h
  exact absurd ((the_generator_is_reached_only_by_one 5).mp h) (by decide)

/-- The multiple g·x is always reached: it is the class taken g times. -/
theorem the_multiple_is_reached (g x : Nat) : reachInt g (g * x) := ⟨x, rfl⟩

/-- With rational coefficients everything is reached, whatever g is. -/
theorem over_the_rationals_everything_is_reached (g x : Nat) (hg : 0 < g) :
    reachRat g x := ⟨g, hg, x, rfl⟩

/-- So the rational reading gives the same answer for g = 1 and for g = 5:
the number g, read by the integers, is thrown. -/
theorem the_rational_reading_cannot_read_g :
    (reachRat 1 1 ∧ reachRat 5 1) ∧ (reachInt 1 1 ∧ ¬ reachInt 5 1) :=
  ⟨⟨over_the_rationals_everything_is_reached 1 1 (by decide),
    over_the_rationals_everything_is_reached 5 1 (by decide)⟩,
   ⟨⟨1, rfl⟩, five_misses_the_generator⟩⟩

end Bastos.ARC.Hodge5

#print axioms Bastos.ARC.Hodge5.the_generator_is_reached_only_by_one
#print axioms Bastos.ARC.Hodge5.five_misses_the_generator
#print axioms Bastos.ARC.Hodge5.the_multiple_is_reached
#print axioms Bastos.ARC.Hodge5.over_the_rationals_everything_is_reached
#print axioms Bastos.ARC.Hodge5.the_rational_reading_cannot_read_g
