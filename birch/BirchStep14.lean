/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep8

/-!
# Birch and Swinnerton-Dyer, step 14 · The statement, with the curve inside

Until this step the law « one per turn » (step 8) was written for a quantity B and a number r
given from outside. Here both are taken from the curve itself.

A curve W with whole coefficients.
(a) `count`: N_p, the number of points of W read modulo p (the labels of step 11), the point
    at infinity counted.
(b) `product`: the product of the N_p / p over the primes p up to X.
(c) `turningPoints`: r, the number of independent circles that do not close among the
    rational points of W (step 9).
(d) `Statement`: the product follows the law « one per turn » with r = the turning points.
    This is the statement of Birch and Swinnerton-Dyer (1965), in its first form.
(e) `statement_doubles`: if the statement holds for W, then from the scale X to the scale X²
    the product takes the proportion 2 per turning point.
(f) `statement_reads_one_rank`: if the product of W follows the law with r and with r', and
    its proportions are the ones of (e), then r = r'. One curve, one rank.
Nothing is assumed beyond what each statement says.

What is not here: a proof of `Statement W`. It is counted on three curves (11.a1, 37.a1,
389.a1), with the author's reading in the document; Lean has not accepted it.
-/

namespace Bastos.ARC.Birch14

open Filter Topology

/-- (a) N_p: the count of the curve read modulo p, the point at infinity counted. -/
noncomputable def count (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Nat.card (WeierstrassCurve.Affine.Point (W.map (Int.castRingHom (ZMod p))))

/-- (b) The product of the counts N_p / p over the primes up to X. -/
noncomputable def product (W : WeierstrassCurve ℤ) (X : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime, (count W p : ℝ) / (p : ℝ)

/-- (c) r: the number of independent circles that do not close among the rational points. -/
noncomputable def turningPoints (W : WeierstrassCurve ℤ) : ℕ :=
  Module.finrank ℤ (WeierstrassCurve.Affine.Point (W.map (Int.castRingHom ℚ)))

/-- (d) The statement: the product follows the law « one per turn », r taken on the curve. -/
def Statement (W : WeierstrassCurve ℤ) : Prop :=
  Bastos.ARC.Birch8.OnePerTurn (product W) (turningPoints W)

/-- (e) Under the statement, the product takes 2 per turning point from X to X². -/
theorem statement_doubles (W : WeierstrassCurve ℤ) (h : Statement W) :
    Tendsto (fun X : ℝ => product W (X ^ 2) / product W X) atTop
      (𝓝 (2 ^ turningPoints W)) :=
  Bastos.ARC.Birch8.one_per_turn_doubles (product W) (turningPoints W) h

/-- (f) One curve, one rank: the law with r and with r' forces r = r'. -/
theorem statement_reads_one_rank (W : WeierstrassCurve ℤ) (r r' : ℕ)
    (h : Bastos.ARC.Birch8.OnePerTurn (product W) r)
    (h' : Bastos.ARC.Birch8.OnePerTurn (product W) r') : r = r' := by
  have t := Bastos.ARC.Birch8.one_per_turn_doubles (product W) r h
  have t' := Bastos.ARC.Birch8.one_per_turn_doubles (product W) r' h'
  have e : (2 : ℝ) ^ r = 2 ^ r' := tendsto_nhds_unique t t'
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e)

end Bastos.ARC.Birch14

#print axioms Bastos.ARC.Birch14.statement_doubles
#print axioms Bastos.ARC.Birch14.statement_reads_one_rank
