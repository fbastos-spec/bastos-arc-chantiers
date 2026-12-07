/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse

/-!
# Navier–Stokes, step 3 · The movement does not divide; it compresses and expresses

The movement of a fluid is not a fragmentation. It compresses, it expresses, and nothing is
lost in the passage. This step reads that round trip on the integers, with no Mathlib. These are
arithmetic statements; they carry the corpus reading, they do not formalise fluid dynamics.

(a) `express_undoes_compress`: packing `k` into a cell of size `b`, then releasing it, gives back
    `k`. Compressed is not destroyed, it is stored; expressed, it returns whole.
(b) `nothing_lost_in_compression`: a packed quantity leaves no remainder on release. Nothing of the
    stored movement is lost.
(c) `the_stored_is_recovered_entire`: the round trip equals the start. The energy was recorded the
    whole time, and it comes out whole through the neck.
(d) `two_columns`: what leaves one column and what stays in it make the total. The continuum has
    one column; the grain keeps the other.
-/

namespace Bastos.ARC.Navier3

/-- (a) Compression stores, expression returns. -/
theorem express_undoes_compress (k b : Nat) (hb : 0 < b) : k * b / b = k :=
  Nat.mul_div_cancel k hb

/-- (b) Nothing is lost in compression. -/
theorem nothing_lost_in_compression (k b : Nat) : k * b % b = 0 :=
  Nat.mul_mod_left k b

/-- (c) The round trip returns the whole: comprimé puis exprimé, rien perdu. -/
theorem the_stored_is_recovered_entire (k b : Nat) (hb : 0 < b) :
    (k * b / b) * b = k * b := by
  rw [express_undoes_compress k b hb]

/-- (d) Two columns: what leaves the first and what stays in it make the total. -/
theorem two_columns (E d : Nat) (h : d ≤ E) : (E - d) + d = E :=
  Nat.sub_add_cancel h

#print axioms express_undoes_compress
#print axioms nothing_lost_in_compression
#print axioms the_stored_is_recovered_entire
#print axioms two_columns

end Bastos.ARC.Navier3
