/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 31 : quatre zéros qui ne sont pas le même objet, et ce que l'unicité garantit.
Comme Yang-Mills, étapes 30 à 32 : même objet, plusieurs lectures, la transformation exacte entre elles.

Quatre objets que leur vocabulaire appelle tous « zéro » ou fait passer par zéro :
1. le zéro de convention : leur outil lit 0 une somme qui n'existe pas (Re s ≤ 1) ;
2. le zéro du prolongement : riemannZeta s = 0 ;
3. le zéro de von Mangoldt : Λ(35) = 0, le poids qui ne voit pas la jonction ;
4. la position occupée : 35 = 5 × 7 est une place pleine, de poids de Möbius 1.

(a) `zero_de_convention` : la somme des places lue par leur outil vaut 0 sur tout Re s ≤ 1.
(b) `convention_n_est_pas_la_cause` : en s = 0 le zéro de convention est là, et leur zêta vaut −1/2 :
    la convention ne fabrique pas les zéros du prolongement. Leur zêta n'est pas défini par cette somme.
(c) `zero_du_prolongement` : leur zêta s'annule en −2, là où il n'y a pas de somme.
(d) `trente_cinq_quatre_lectures` : en 35, Λ vaut 0, la place est pleine (5 × 7, poids de Möbius 1),
    la somme des places existe et vaut leur zêta, et leur zêta n'y vaut pas 0.
(e) `unicite_du_prolongement` : toute fonction dérivable hors de 1 qui égale la somme des places
    sur Re s > 1 est leur zêta partout hors de 1. L'unicité est réelle.
(f) `identite_sans_lecture_arithmetique` : l'unicité fixe la fonction ; elle ne fait pas de la
    fonction la somme des places hors du domaine : en s = 0, la somme n'existe pas, et la fonction
    n'est pas ce que l'outil lit de la somme.
-/
import Mathlib

open ArithmeticFunction Filter Set
open scoped ArithmeticFunction.Moebius LSeries.notation Topology

namespace Bastos.ARC.Riemann31

/-- (a) Le zéro de convention, sur tout le demi-plan Re s ≤ 1. -/
theorem zero_de_convention {s : ℂ} (hs : s.re ≤ 1) : L 1 s = 0 := by
  apply LSeries.eq_zero_of_not_LSeriesSummable
  rw [LSeriesSummable_one_iff]; linarith

/-- (b) La convention n'est pas la cause des zéros du prolongement. -/
theorem convention_n_est_pas_la_cause :
    ∃ s : ℂ, L 1 s = 0 ∧ riemannZeta s ≠ 0 :=
  ⟨0, zero_de_convention (by simp), by rw [riemannZeta_zero]; norm_num⟩

/-- (c) Le zéro du prolongement, là où il n'y a pas de somme. -/
theorem zero_du_prolongement :
    riemannZeta (-2) = 0 ∧ ¬ LSeriesSummable 1 (-2) := by
  refine ⟨?_, ?_⟩
  · have h := riemannZeta_neg_two_mul_nat_add_one 0
    norm_num at h
    exact h
  · rw [LSeriesSummable_one_iff]; norm_num

/-- (d) Le 35, lu de quatre façons. -/
theorem trente_cinq_quatre_lectures :
    vonMangoldt 35 = 0 ∧ (35 : ℕ) = 5 * 7 ∧ μ 35 = 1 ∧
    L 1 (35 : ℂ) = riemannZeta 35 ∧ riemannZeta 35 ≠ 0 := by
  refine ⟨?_, by norm_num, ?_, LSeries_one_eq_riemannZeta (by norm_num),
    riemannZeta_ne_zero_of_one_le_re (by norm_num)⟩
  · rw [vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
    rintro ⟨r, ⟨_, _⟩, hu⟩
    have h5 := hu 5 ⟨by norm_num, by norm_num⟩
    have h7 := hu 7 ⟨by norm_num, by norm_num⟩
    omega
  · rw [show (35 : ℕ) = 5 * 7 by norm_num,
      isMultiplicative_moebius.map_mul_of_coprime (by norm_num),
      moebius_apply_prime (by norm_num), moebius_apply_prime (by norm_num)]
    norm_num

/-- (e) L'unicité du prolongement : une seule fonction dérivable hors de 1 prolonge la somme. -/
theorem unicite_du_prolongement (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g {1}ᶜ)
    (hsum : ∀ s : ℂ, 1 < s.re → g s = L 1 s) :
    ∀ s : ℂ, s ≠ 1 → g s = riemannZeta s := by
  have hg_an : AnalyticOnNhd ℂ g {1}ᶜ := hg.analyticOnNhd isOpen_compl_singleton
  have hdemi : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have heq : EqOn g riemannZeta {1}ᶜ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOn_riemannZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by simp : (2 : ℂ) ∈ _)
      (eventuallyEq_of_mem hdemi
        (fun s hs => by rw [hsum s hs, LSeries_one_eq_riemannZeta hs]))
  intro s hs
  exact heq hs

/-- (f) L'unicité fixe la fonction, pas sa lecture comme somme des places hors du domaine. -/
theorem identite_sans_lecture_arithmetique :
    (∀ g : ℂ → ℂ, DifferentiableOn ℂ g {1}ᶜ → (∀ s : ℂ, 1 < s.re → g s = L 1 s) →
      ∀ s : ℂ, s ≠ 1 → g s = riemannZeta s) ∧
    ¬ LSeriesSummable 1 0 ∧ riemannZeta 0 ≠ L 1 0 := by
  refine ⟨unicite_du_prolongement, ?_, ?_⟩
  · rw [LSeriesSummable_one_iff]; simp
  · rw [riemannZeta_zero, zero_de_convention (by simp)]; norm_num

end Bastos.ARC.Riemann31

#print axioms Bastos.ARC.Riemann31.zero_de_convention
#print axioms Bastos.ARC.Riemann31.convention_n_est_pas_la_cause
#print axioms Bastos.ARC.Riemann31.zero_du_prolongement
#print axioms Bastos.ARC.Riemann31.trente_cinq_quatre_lectures
#print axioms Bastos.ARC.Riemann31.unicite_du_prolongement
#print axioms Bastos.ARC.Riemann31.identite_sans_lecture_arithmetique
