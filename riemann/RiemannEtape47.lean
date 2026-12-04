/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic).

Riemann, étape 47 : la bande, ce sont les quatre familles.
(a) `compensation_est_le_compte_des_familles` : sur tout nombre de tours fermés, rails + famille
    du 2 + famille du 3 = 5 × axe (2T + 2T + T = 5 × T). C'est exactement pourquoi le poids −5
    sur l'axe et 1 ailleurs compense chaque tour : la compensation est le 2:2:1:1.
(b) `rails_est_zeta_sans_fondateurs` : la fonction L de la famille des rails (1 et 5 : premiers
    et delfines) vaut (1 − 2^(−s))(1 − 3^(−s)) ζ(s), partout sauf en 1.
(c) `fondateur_ne_s_annule_pas` : pour Re s > 0, le facteur d'un fondateur 1 − p^(−s) ne
    s'annule pas.
(d) `zeros_de_zeta_sont_zeros_des_rails` : dans 0 < Re s, hors de 1, un zéro de ζ est exactement
    un zéro de la famille des rails.
(e) `bande_quatre_familles` : dans 0 < Re s < 1, trois choses sont équivalentes : ζ s'annule ;
    la famille des rails s'annule ; le tour de 6 compensé (rails, 2, 3 à 1, axe à −5) s'annule.
-/
import RiemannEtape40
import RiemannEtape46

open Complex

namespace Bastos.ARC.Riemann47

open Bastos.ARC.Riemann32 Bastos.ARC.Riemann40

/-- (a) La compensation est le compte des familles : 2T + 2T + T = 5 × T. -/
theorem compensation_est_le_compte_des_familles (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T)
      + Nat.count (fun n => deux ((n + 1) % 6)) (6 * T)
      + Nat.count (fun n => trois ((n + 1) % 6)) (6 * T)
      = 5 * Nat.count (fun n => axe ((n + 1) % 6)) (6 * T) := by
  obtain ⟨h1, h2, h3, h4⟩ := quatre_familles_par_tour T
  rw [h1, h2, h3, h4]
  ring

/-- La famille des rails sur le tour de 6 : 1 aux places 1 et 5, 0 ailleurs. -/
noncomputable def rails6 : ZMod 6 → ℂ := fun j => if j.val = 1 ∨ j.val = 5 then 1 else 0

/-- Le tour compensé se lit famille par famille : 1 sur rails, 2 et 3 ; −5 sur l'axe. -/
theorem tour6_par_familles (j : ZMod 6) :
    tour6 j = if j = 0 then -5 else 1 := rfl

theorem somme_six (f : ZMod 6 → ℂ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := Fin.sum_univ_six f

/-- Le caractère trivial modulo 6 est la famille des rails. -/
theorem trivial_est_rails (j : ZMod 6) : (1 : DirichletCharacter ℂ 6) j = rails6 j := by
  fin_cases j <;> simp only [rails6] <;>
    first
    | (rw [MulChar.one_apply (by decide), if_pos (by decide)])
    | (rw [MulChar.map_nonunit _ (by decide), if_neg (by decide)])

theorem facteurs_premiers_six : Nat.primeFactors 6 = {2, 3} := by
  rw [show (6:ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  first | rfl | decide | simp | (ext p; simp)

/-- (b) La famille des rails est leur zêta sans les deux fondateurs. -/
theorem rails_est_zeta_sans_fondateurs (s : ℂ) (hs : s ≠ 1) :
    ZMod.LFunction rails6 s
      = (1 - (2:ℂ) ^ (-s)) * (1 - (3:ℂ) ^ (-s)) * riemannZeta s := by
  have hχ := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 6) hs
  rw [facteurs_premiers_six, Finset.prod_insert (by decide), Finset.prod_singleton] at hχ
  have e : ZMod.LFunction rails6 s = DirichletCharacter.LFunctionTrivChar 6 s := by
    simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction]
    first
      | (congr 1; funext j; exact (trivial_est_rails j).symm)
      | (congr 1; ext j; exact (trivial_est_rails j).symm)
  rw [e, hχ]
  try simp only [Nat.cast_ofNat]
  try ring

/-- (c) Pour Re s > 0, le facteur d'un fondateur ne s'annule pas. -/
theorem fondateur_ne_s_annule_pas (p : ℕ) (hp : 1 < p) (s : ℂ) (hs : 0 < s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpc : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_num
  rw [← hpc, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re,
    Real.rpow_def_of_pos hp0, Real.exp_eq_one_iff] at h1
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rcases mul_eq_zero.mp h1 with h2 | h2 <;> linarith

/-- (d) Dans 0 < Re s, hors de 1 : les zéros de ζ sont ceux de la famille des rails. -/
theorem zeros_de_zeta_sont_zeros_des_rails (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 0 ↔ ZMod.LFunction rails6 s = 0 := by
  have h2 := fondateur_ne_s_annule_pas 2 (by norm_num) s hs
  have h3 := fondateur_ne_s_annule_pas 3 (by norm_num) s hs
  try simp only [Nat.cast_ofNat] at h2 h3
  rw [rails_est_zeta_sans_fondateurs s hs1]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' h2
      · exact absurd h'' h3
    · exact h'

/-- (e) Dans la bande 0 < Re s < 1 : ζ, la famille des rails et le tour compensé des quatre
familles ont les mêmes zéros. -/
theorem bande_quatre_familles (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (riemannZeta s = 0 ↔ ZMod.LFunction rails6 s = 0) ∧
    (riemannZeta s = 0 ↔ ZMod.LFunction tour6 s = 0) := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs1
  exact ⟨zeros_de_zeta_sont_zeros_des_rails s hs0 hne,
    Bastos.ARC.Riemann46.zeros_de_zeta_sont_zeros_du_tour_six s (ne_of_lt hs1)⟩

end Bastos.ARC.Riemann47

#print axioms Bastos.ARC.Riemann47.compensation_est_le_compte_des_familles
#print axioms Bastos.ARC.Riemann47.rails_est_zeta_sans_fondateurs
#print axioms Bastos.ARC.Riemann47.fondateur_ne_s_annule_pas
#print axioms Bastos.ARC.Riemann47.zeros_de_zeta_sont_zeros_des_rails
#print axioms Bastos.ARC.Riemann47.bande_quatre_familles
