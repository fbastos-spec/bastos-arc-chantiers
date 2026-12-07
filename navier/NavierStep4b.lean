/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Adresse
import NavierStep3

/-!
# Navier–Stokes, step 4b · The grain keeps the second column, by address, with no modulo

An energy `E > 0` is handed to the grain by quanta of size `w > 0`. Written as the corpus writes a
number, `E = w × turns + address`: the turns are what the grain column has received, the address
is what stays in the first column, and it is never nothing. No modulo, no Mathlib. This is an
arithmetic statement; it carries the corpus reading, it does not formalise fluid dynamics.

`the_grain_keeps_the_second_column`: the grain column `w * turns w E` fits in `E`; the two columns
give `E` back; the first column is the address, between `1` and `w`.
-/

namespace Bastos.ARC.Navier4b

open Bastos.ARC.Adresse Bastos.ARC.Navier3

/-- The two columns, read by turns and address. -/
theorem the_grain_keeps_the_second_column (E w : Nat) (hE : 0 < E) (hw : 0 < w) :
    w * turns w E ≤ E ∧
    (E - w * turns w E) + w * turns w E = E ∧
    E - w * turns w E = address w E ∧
    1 ≤ address w E ∧ address w E ≤ w := by
  have hx : E = w * turns w E + address w E := helix w E
  have hb := address_bounds w E hw hE
  have hd : w * turns w E ≤ E := by omega
  exact ⟨hd, two_columns E (w * turns w E) hd, by omega, hb.1, hb.2⟩

#print axioms the_grain_keeps_the_second_column

end Bastos.ARC.Navier4b
