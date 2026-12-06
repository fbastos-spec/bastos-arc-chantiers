/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# Birch and Swinnerton-Dyer, step 18 · On the counts, one side gives the other
# (dated correction of step 17 (d), 6 December 2026)

Step 17 (d), `one_side_does_not_give_the_pair`, was written by the scribe with a statement that
holds for every number N and therefore says nothing; and the sentence placed on it, « from one
count alone the écart is not fixed », is contradicted by step 17 (a) itself. Step 17 is kept in
the repository as it was (nothing is erased); this step states what the counts do say.

A curve and its mirror, at a prime p where the mirror flips the sign: N = p + 1 − a and
N' = p + 1 + a. The empty count is p + 1.

(a) `one_side_gives_the_other`: N' = 2 (p + 1) − N. On the counts the pair is one single datum.
(b) `ecart_fixed_by_one_side`: one count N, with p, fixes the écart a.
(c) `centre_on_neither_side`: when the écart is not zero, neither side sits on the centre p + 1.
(d) `sides_equal_iff`: the two sides are the same number only when the écart is zero.
(e) `mirror_has_no_fixed_side`: the mirror N ↦ 2 (p + 1) − N fixes only the centre p + 1 itself.

What is not here, and is cited, not proved: that the *rank* of a curve and the rank of its mirror
are independent (the author's chirality lives there, not on the counts).
This file imports nothing. Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch18

/-- (a) On the counts, one side gives the other. -/
theorem one_side_gives_the_other (p a N N' : Int) (h : N = p + 1 - a) (h' : N' = p + 1 + a) :
    N' = 2 * (p + 1) - N := by omega

/-- (b) One count, with p, fixes the écart. -/
theorem ecart_fixed_by_one_side (p N a a' : Int) (h : N = p + 1 - a) (h' : N = p + 1 - a') :
    a = a' := by omega

/-- (c) When the écart is not zero, neither side sits on the centre. -/
theorem centre_on_neither_side (p a : Int) (ha : a ≠ 0) :
    p + 1 - a ≠ p + 1 ∧ p + 1 + a ≠ p + 1 := by
  constructor <;> omega

/-- (d) The two sides are the same number only when the écart is zero. -/
theorem sides_equal_iff (p a : Int) : p + 1 - a = p + 1 + a ↔ a = 0 := by
  constructor <;> intro h <;> omega

/-- (e) The mirror of the counts fixes only the centre. -/
theorem mirror_has_no_fixed_side (p N : Int) : 2 * (p + 1) - N = N ↔ N = p + 1 := by
  constructor <;> intro h <;> omega

end Bastos.ARC.Birch18

#print axioms Bastos.ARC.Birch18.one_side_gives_the_other
#print axioms Bastos.ARC.Birch18.ecart_fixed_by_one_side
#print axioms Bastos.ARC.Birch18.centre_on_neither_side
#print axioms Bastos.ARC.Birch18.sides_equal_iff
#print axioms Bastos.ARC.Birch18.mirror_has_no_fixed_side
