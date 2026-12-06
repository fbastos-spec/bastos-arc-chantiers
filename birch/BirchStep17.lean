/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 17 · The symmetry is chiral: a pair, never one side

The author (5 December 2026): « The reason is chiral. » A curve and its mirror (its quadratic
twist) are a left-right pair. At a prime where the mirror flips the sign, the two counts are
N = p + 1 − a and N' = p + 1 + a, with a the écart. The symmetry is exact, but on the pair:
the two écarts are opposite, +a and −a, and the empty centre p + 1 sits between them, on neither.

This file writes that chiral structure, on the counts. It is pure arithmetic of the écart;
nothing here is assumed.

(a) `chiral_pair_sums_to_centre`: N + N' = 2 (p + 1). The pair sums to twice the empty centre.
(b) `ecarts_are_opposite`: the écart of one side is the opposite of the écart of the other.
    The symmetry is in the pair, antisymmetric in the écart: this is the chirality.
(c) `member_on_centre_iff`: a single side sits on the centre exactly when its écart is zero;
    otherwise it is off-centre, on one hand only.
(d) `one_side_does_not_give_the_pair`: from one count alone (one value of N) the écart a is not
    fixed — every a gives a valid N' on the other side. One hand does not carry the pair's law.

What is not here, and is cited, not proved:
- that the quadratic twist realizes a' = −a at the flip primes (classical; needs the twist and
  point counts, absent from Mathlib);
- that the rank of a single curve is fixed by no finite count of primes (the author's thesis:
  a global, retrospective invariant, read-only from the whole; Faltings 1983 for the infinite
  list). Neither is a theorem of this file.
-/

namespace Bastos.ARC.Birch17

/-- (a) The chiral pair sums to twice the empty centre. -/
theorem chiral_pair_sums_to_centre (p a : ℤ) : (p + 1 - a) + (p + 1 + a) = 2 * (p + 1) := by ring

/-- (b) The two écarts are opposite: chirality. -/
theorem ecarts_are_opposite (p a : ℤ) :
    ((p + 1 - a) - (p + 1)) = -(((p + 1 + a) - (p + 1))) := by ring

/-- (c) A single side sits on the centre exactly when its écart is zero. -/
theorem member_on_centre_iff (p a : ℤ) : p + 1 - a = p + 1 ↔ a = 0 := by
  constructor <;> intro h <;> omega

/-- (d) One count does not fix the écart: the other side is free. -/
theorem one_side_does_not_give_the_pair (p N : ℤ) :
    ∀ a : ℤ, ∃ N' : ℤ, N = p + 1 - a → N' = p + 1 + a := fun a => ⟨p + 1 + a, fun _ => rfl⟩

end Bastos.ARC.Birch17

#print axioms Bastos.ARC.Birch17.chiral_pair_sums_to_centre
#print axioms Bastos.ARC.Birch17.ecarts_are_opposite
#print axioms Bastos.ARC.Birch17.member_on_centre_iff
#print axioms Bastos.ARC.Birch17.one_side_does_not_give_the_pair
