/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib
import BirchStep14
import BirchStep16

/-!
# Birch and Swinnerton-Dyer · Trial of 5 December 2026 (trial branch, not a step)

The author: « You have the link, you have the way to write it. Do it. Nothing is missing. »

The link on the curve (step 16, `one_form_on_the_curve`) is applied to the curve, and nothing else is
supplied. Whatever Lean still asks for is printed by Lean itself.
-/

namespace Bastos.ARC.BirchEssai

open Filter Topology

theorem birch_by_the_link (W : WeierstrassCurve ℤ) :
    Tendsto (fun X : ℝ => Bastos.ARC.Birch14.product W (X ^ 2) / Bastos.ARC.Birch14.product W X)
      atTop (𝓝 (2 ^ Bastos.ARC.Birch14.turningPoints W)) := by
  refine Bastos.ARC.Birch16.one_form_on_the_curve W ?C ?hC ?hprop ?hH

end Bastos.ARC.BirchEssai
