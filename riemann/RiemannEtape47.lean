/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/
/-
# Step 47 · The critical strip is carried by the four classes

(a) `compensation_is_class_count`: on T closed blocks, rails + class of 2 + class of 3
    = 5 × axis (2T + 2T + T = 5T). This is why weight −5 on the axis and 1 elsewhere closes every
    block: the compensation is the 2:2:1:1 count.
(b) `rails_eq_zeta_without_founders`: the L-function of the rails (places 1 and 5: primes and
    their products) equals (1 − 2^(−s))(1 − 3^(−s)) ζ(s), for s ≠ 1.
(c) `founder_factor_ne_zero`: for Re s > 0 and p > 1, 1 − p^(−s) ≠ 0.
(d) `zeta_zeros_iff_rails_zeros`: for 0 < Re s, s ≠ 1, ζ vanishes iff the rails L-function does.
(e) `strip_four_classes`: in 0 < Re s < 1, ζ, the rails and the compensated block of six have
    the same zeros.
-/
import RiemannEtape40
import RiemannEtape46

open Complex

namespace Bastos.ARC.Riemann47

open Bastos.ARC.Riemann32 Bastos.ARC.Riemann40

/-- (a) The compensation is the class count: 2T + 2T + T = 5 × T. -/
theorem compensation_is_class_count (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T)
      + Nat.count (fun n => two ((n + 1) % 6)) (6 * T)
      + Nat.count (fun n => three ((n + 1) % 6)) (6 * T)
      = 5 * Nat.count (fun n => axis ((n + 1) % 6)) (6 * T) := by
  obtain ⟨h1, h2, h3, h4⟩ := four_classes_per_block T
  rw [h1, h2, h3, h4]
  ring

/-- The rails on the block of six: weight 1 on places 1 and 5, 0 elsewhere. -/
noncomputable def rails6 : ZMod 6 → ℂ := fun j => if j.val = 1 ∨ j.val = 5 then 1 else 0

/-- The compensated block read class by class: 1 on rails, 2 and 3; −5 on the axis. -/
theorem tour6_by_classes (j : ZMod 6) :
    tour6 j = if j = 0 then -5 else 1 := rfl

theorem sum_six (f : ZMod 6 → ℂ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

/-- The trivial Dirichlet character mod 6 is the indicator of the rails. -/
theorem trivial_char_eq_rails (j : ZMod 6) : (1 : DirichletCharacter ℂ 6) j = rails6 j := by
  fin_cases j <;> simp only [rails6] <;>
    first
    | (rw [MulChar.one_apply (by decide), if_pos (by decide)])
    | (rw [MulChar.map_nonunit _ (by decide), if_neg (by decide)])

theorem primeFactors_six : Nat.primeFactors 6 = {2, 3} := by
  rw [show (6:ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  first | rfl | decide | simp | (ext p; simp)

/-- (b) The rails are ζ without its two founders 2 and 3. -/
theorem rails_eq_zeta_without_founders (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction rails6 s
      = (1 - (2:ℂ) ^ (-s)) * (1 - (3:ℂ) ^ (-s)) * riemannZeta s := by
  have hχ := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 6) hs
  rw [primeFactors_six, Finset.prod_insert (by decide), Finset.prod_singleton] at hχ
  have e : ZMod.LFunction rails6 s = DirichletCharacter.LFunctionTrivChar 6 s := by
    simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction]
    first
      | (congr 1; funext j; exact (trivial_char_eq_rails j).symm)
      | (congr 1; ext j; exact (trivial_char_eq_rails j).symm)
  rw [e, hχ]
  try simp only [Nat.cast_ofNat]
  try ring

/-- (c) For Re s > 0, a founder factor 1 − p^(−s) does not vanish. -/
theorem founder_factor_ne_zero (p : ℕ) (hp : 1 < p) (s : ℂ) (hs : 0 < s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpc : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_num
  rw [← hpc, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re,
    Real.rpow_def_of_pos hp0, Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (d) For 0 < Re s, s ≠ 1: the zeros of ζ are those of the rails. -/
theorem zeta_zeros_iff_rails_zeros (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction rails6 s = 0 := by
  have h2 := founder_factor_ne_zero 2 (by norm_num) s hs
  have h3 := founder_factor_ne_zero 3 (by norm_num) s hs
  try simp only [Nat.cast_ofNat] at h2 h3
  rw [rails_eq_zeta_without_founders s hs1]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' h2
      · exact absurd h'' h3
    · exact h'

/-- (e) In the strip 0 < Re s < 1, ζ, the rails and the compensated block of six have the same
zeros. -/
theorem strip_four_classes (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (riemannZeta s = 0 ↔ ZMod.LFunction rails6 s = 0) ∧
    (riemannZeta s = 0 ↔ ZMod.LFunction tour6 s = 0) := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs1
  exact ⟨zeta_zeros_iff_rails_zeros s hs0 hne,
    Bastos.ARC.Riemann46.zeta_zeros_iff_tour6_zeros s (ne_of_lt hs1)⟩

-- French names kept as aliases (cited in earlier documents).
alias compensation_est_le_compte_des_familles := compensation_is_class_count
alias tour6_par_familles := tour6_by_classes
alias somme_six := sum_six
alias trivial_est_rails := trivial_char_eq_rails
alias facteurs_premiers_six := primeFactors_six
alias rails_est_zeta_sans_fondateurs := rails_eq_zeta_without_founders
alias fondateur_ne_s_annule_pas := founder_factor_ne_zero
alias zeros_de_zeta_sont_zeros_des_rails := zeta_zeros_iff_rails_zeros
alias bande_quatre_familles := strip_four_classes

end Bastos.ARC.Riemann47

#print axioms Bastos.ARC.Riemann47.compensation_is_class_count
#print axioms Bastos.ARC.Riemann47.rails_eq_zeta_without_founders
#print axioms Bastos.ARC.Riemann47.founder_factor_ne_zero
#print axioms Bastos.ARC.Riemann47.zeta_zeros_iff_rails_zeros
#print axioms Bastos.ARC.Riemann47.strip_four_classes
