/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.

Riemann, step 8: the squares on 1-4-7, and the inverted tables.
(a) `inverted_tables`: column k of the table of 9 − n is column 9 − k of the table of n;
    all 81 cells, with 9 kept as 9.
(b) `square_on_147`: the square of every occupant off the 3-6-9 axis lands on 1, 4 or 7.
(c) `the_loop`, `loop_everywhere`: 5 × 5 = 25 (7), 7 × 7 = 49 (4); the square turns 4 and 7
    into each other, for every n, and 1 stays.
Source: ARC_compensation_2026-11-29_v3, sections 1 and 15; Volume 4, Th 6.
-/
import Mathlib

namespace Bastos.ARC.Riemann8

/-- The digital root, with 9 kept as 9. -/
def droot (n : ℕ) : ℕ := if n % 9 = 0 then 9 else n % 9

/-- (a) The tables of n and of 9 − n read into each other, inverted. -/
theorem inverted_tables : ∀ n, n < 9 → 0 < n → ∀ k, k < 9 → 0 < k →
    droot (k * (9 - n)) = droot ((9 - k) * n) := by decide

/-- (b) Squares off the axis land on 1, 4 or 7. -/
theorem square_on_147 : ∀ r, r < 9 → r % 3 ≠ 0 →
    droot (r * r) = 1 ∨ droot (r * r) = 4 ∨ droot (r * r) = 7 := by decide

/-- (c) The loop. -/
theorem the_loop : droot (5 * 5) = 7 ∧ droot (7 * 7) = 4 ∧ droot (4 * 4) = 7 ∧
    droot (1 * 1) = 1 := by decide

/-- (c) The loop 4 ↔ 7 holds for every n. -/
theorem loop_everywhere (n : ℕ) (h : droot n = 4 ∨ droot n = 7) :
    (droot n = 4 → droot (n * n) = 7) ∧ (droot n = 7 → droot (n * n) = 4) := by
  unfold droot at *
  have hm : n * n % 9 = (n % 9) * (n % 9) % 9 := Nat.mul_mod n n 9
  have hr : n % 9 < 9 := Nat.mod_lt _ (by norm_num)
  constructor <;> intro h' <;> split_ifs at h' ⊢ <;> simp_all <;> omega

-- French names kept as aliases (cited in earlier documents).
alias racine := droot
alias tables_inversees := inverted_tables
alias carre_sur_147 := square_on_147
alias la_boucle := the_loop
alias boucle_partout := loop_everywhere

end Bastos.ARC.Riemann8

#print axioms Bastos.ARC.Riemann8.inverted_tables
#print axioms Bastos.ARC.Riemann8.square_on_147
#print axioms Bastos.ARC.Riemann8.the_loop
#print axioms Bastos.ARC.Riemann8.loop_everywhere
