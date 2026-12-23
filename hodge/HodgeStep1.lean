/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-!
# Hodge, step 1 · The diamond and its two mirrors: the centre and the axis

The Hodge numbers of a form of dimension n sit on the positions (p, q), with p and q from 0 to n.
Two mirrors act on these positions (received facts, cited, not proved here):
the mirror of Serre, (p, q) ↦ (n − p, n − q), and conjugation, (p, q) ↦ (q, p).
A Hodge class is, by their definition, a class of type (p, p).

(a) `serre_is_a_mirror`: applied twice, the mirror of Serre gives back the position.
(b) `odd_dimension_centre_empty`: when n is odd, the mirror of Serre fixes no position.
(c) `even_dimension_centre_occupied`: when n is even, it fixes exactly one position, the middle.
(d) `the_axis_is_the_pp_positions`: conjugation fixes exactly the positions (p, p).

What is not here, and is cited, not proved: that the classes their conjecture speaks of are the
classes of type (p, p). With (d), these are the positions on the axis of the conjugation mirror.
This file imports nothing. Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Hodge1

/-- (a) The mirror of Serre is a mirror: twice gives back the position. -/
theorem serre_is_a_mirror (n p : Nat) (h : p ≤ n) : n - (n - p) = p := by omega

/-- (b) Odd dimension: no position is its own image. The centre is empty. -/
theorem odd_dimension_centre_empty (k p : Nat) (_h : p ≤ 2 * k + 1) : 2 * k + 1 - p ≠ p := by
  omega

/-- (c) Even dimension: the middle position is its own image, and it is the only one.
The centre is occupied. -/
theorem even_dimension_centre_occupied (k : Nat) :
    2 * k - k = k ∧ ∀ p : Nat, p ≤ 2 * k → 2 * k - p = p → p = k := by
  constructor
  · omega
  · intro p _ h; omega

/-- (d) Conjugation fixes exactly the positions (p, p): the axis. -/
theorem the_axis_is_the_pp_positions (p q : Nat) : (q, p) = (p, q) ↔ p = q := by
  constructor
  · intro h; exact (Prod.mk.inj h).2
  · intro h; subst h; rfl

end Bastos.ARC.Hodge1

#print axioms Bastos.ARC.Hodge1.serre_is_a_mirror
#print axioms Bastos.ARC.Hodge1.odd_dimension_centre_empty
#print axioms Bastos.ARC.Hodge1.even_dimension_centre_occupied
#print axioms Bastos.ARC.Hodge1.the_axis_is_the_pp_positions
