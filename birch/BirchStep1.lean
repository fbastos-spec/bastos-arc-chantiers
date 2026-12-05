/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/
import Mathlib

/-!
# Birch and Swinnerton-Dyer, step 1 · Their mirror, their centre, and their plug

The author (4 December 2026): « Hodge and Birch are an inverted Riemann. »
Riemann asks that what the tool manufactures (the zeros) fall on the axis of its mirror.
Birch asks that what sits at the centre of its mirror (the zero at s = 1) be counted: its order
should be the rank of the curve.

Mathlib has Weierstrass curves and their group law, but not the L-function of an elliptic curve,
nor its continuation to s = 1. Their statement itself begins by assuming that continuation.
So, as for Riemann (step 36, « the plug »), we name their hypothesis without filling it, and we
prove what follows from the form of their mirror alone.

Their functional equation: the completed function Λ satisfies Λ(2 − s) = ε Λ(s), with ε = ±1
(the root number).

(a) `mirror_fixes_re_one`: the mirror s ↦ 2 − s fixes the real part exactly on Re s = 1.
(b) `zero_calls_its_mirror`: a zero of Λ calls its mirror; the centre of the pair is on Re s = 1.
(c) `forced_centre_zero`: when ε = −1, Λ vanishes at the centre s = 1, by the sign alone,
    before any point of the curve is counted.
(d) `shift_by_half`: Birch's mirror is Riemann's mirror shifted by one half:
    s ↦ 2 − s is t ↦ 1 − t read at s = t + 1/2. Birch's centre 1 is Riemann's centre ½ plus ½.
(e) `centre_is_half`: on the strip from 0 to 2, the centre 1 is the half; on the cadastre 1 to 8,
    the centre 4.5 over the closure 9 is the half.
(f) `TheirPlug`: their hypothesis, named as a definition and filled by nothing here.
Nothing is assumed beyond what each statement says.
-/

namespace Bastos.ARC.Birch1

/-- Their mirror. -/
def mirror (s : ℂ) : ℂ := 2 - s

/-- (a) The mirror fixes the real part exactly on Re s = 1. -/
theorem mirror_fixes_re_one (s : ℂ) : (mirror s).re = s.re ↔ s.re = 1 := by
  have h : (mirror s).re = 2 - s.re := by simp [mirror]
  rw [h]; constructor <;> intro h' <;> linarith

/-- (b) A zero calls its mirror, for any nonzero sign ε. -/
theorem zero_calls_its_mirror (Λ : ℂ → ℂ) (ε : ℂ) (hε : ε ≠ 0)
    (hfe : ∀ s, Λ (2 - s) = ε * Λ s) (s : ℂ) :
    (Λ s = 0 ↔ Λ (mirror s) = 0) ∧ (s + mirror s) / 2 = 1 := by
  refine ⟨?_, by simp only [mirror]; ring⟩
  simp only [mirror, hfe s, mul_eq_zero, hε, false_or]

/-- (c) With root number −1, the centre is a zero by the sign alone. -/
theorem forced_centre_zero (Λ : ℂ → ℂ) (hfe : ∀ s, Λ (2 - s) = -Λ s) : Λ 1 = 0 := by
  have h := hfe 1
  norm_num at h
  linear_combination h / 2

/-- (c) With root number +1, nothing is forced at the centre: the constant function 1 satisfies
    the mirror and does not vanish there. -/
theorem no_forced_zero_plus : ∃ Λ : ℂ → ℂ, (∀ s, Λ (2 - s) = Λ s) ∧ Λ 1 ≠ 0 :=
  ⟨fun _ => 1, fun _ => rfl, one_ne_zero⟩

/-- (d) Birch's mirror is Riemann's mirror shifted by one half. -/
theorem shift_by_half (t : ℂ) : mirror (t + 1 / 2) = (1 - t) + 1 / 2 := by
  simp [mirror]; ring

/-- (e) The centre is the half: 1 on the strip from 0 to 2, 4.5 on the closure 9. -/
theorem centre_is_half : (1 : ℝ) / 2 = 1 / 2 ∧ (9 / 2 : ℝ) / 9 = 1 / 2 ∧ ((0 : ℝ) + 2) / 2 = 1 := by
  norm_num

/-- (f) Their plug: a completed function, differentiable everywhere, with the mirror Λ(2 − s) = ε Λ(s)
    and ε² = 1. For an elliptic curve over ℚ this is a theorem of modularity (Wiles, Breuil–Conrad–
    Diamond–Taylor); it is not in Mathlib, and it is not filled here. -/
def TheirPlug (Λ : ℂ → ℂ) (ε : ℂ) : Prop :=
  Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = ε * Λ s) ∧ ε ^ 2 = 1

/-- Plugged in, the plug gives the paired zeros and, with ε = −1, the forced zero at the centre. -/
theorem plug_gives_pairs_and_centre (Λ : ℂ → ℂ) (ε : ℂ) (h : TheirPlug Λ ε) :
    (∀ s, Λ s = 0 ↔ Λ (mirror s) = 0) ∧ (ε = -1 → Λ 1 = 0) := by
  obtain ⟨-, hfe, hε2⟩ := h
  have hε : ε ≠ 0 := by rintro rfl; norm_num at hε2
  refine ⟨fun s => (zero_calls_its_mirror Λ ε hε hfe s).1, ?_⟩
  rintro rfl
  exact forced_centre_zero Λ (fun s => by rw [hfe s]; ring)

end Bastos.ARC.Birch1

#print axioms Bastos.ARC.Birch1.mirror_fixes_re_one
#print axioms Bastos.ARC.Birch1.zero_calls_its_mirror
#print axioms Bastos.ARC.Birch1.forced_centre_zero
#print axioms Bastos.ARC.Birch1.shift_by_half
#print axioms Bastos.ARC.Birch1.plug_gives_pairs_and_centre
