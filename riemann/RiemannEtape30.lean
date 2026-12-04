/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 30 : le prolongement est le gap.
L'auteur (3 décembre 2026) : « Il n'y a pas de prolongement, c'est une erreur de l'outil.
C'est ça le gap : le prolongement. »

Comme Yang-Mills, étape 30 (le gap lu depuis le siège) : on ne démontre rien sur l'emplacement
des zéros ; on montre, sur leurs propres définitions, où ils sont fabriqués.

(a) `la_somme_des_places` : là où la somme des places 1/n^s existe (Re s > 1), elle est leur zêta.
(b) `pas_de_somme_dans_la_bande` : pour Re s ≤ 1, la somme des places n'existe pas.
(c) `zero_de_l_outil` : pour Re s ≤ 1, la somme des places lue par leur propre outil vaut 0
    (convention de Mathlib pour une somme qui n'existe pas).
(d) `le_prolongement_n_est_pas_la_somme` : en s = 0, leur zêta vaut −1/2, et la somme des places
    lue par leur outil vaut 0 : leur zêta n'est plus la somme.
(e) `aucun_zero_dans_la_somme` : là où la somme des places existe, leur zêta ne s'annule jamais ;
    même jusqu'à Re s = 1 compris.
(f) `les_zeros_sont_dans_le_prolongement` : tout zéro de leur zêta est un point où la somme des
    places n'existe pas. Leurs zéros n'appartiennent qu'au prolongement.
Mathlib elle-même appelle « junk value » la valeur de leur zêta en s = 1
(Mathlib/NumberTheory/LSeries/Nonvanishing.lean, en-tête).
-/
import Mathlib

open scoped LSeries.notation

namespace Bastos.ARC.Riemann30

/-- (a) Dans le domaine, la somme des places est leur zêta. -/
theorem la_somme_des_places {s : ℂ} (hs : 1 < s.re) : L 1 s = riemannZeta s :=
  LSeries_one_eq_riemannZeta hs

/-- (b) Pour Re s ≤ 1, la somme des places n'existe pas. -/
theorem pas_de_somme_dans_la_bande {s : ℂ} (hs : s.re ≤ 1) : ¬ LSeriesSummable 1 s := by
  rw [LSeriesSummable_one_iff]; linarith

/-- (c) Leur outil lit 0 là où la somme n'existe pas. -/
theorem zero_de_l_outil {s : ℂ} (hs : s.re ≤ 1) : L 1 s = 0 :=
  LSeries.eq_zero_of_not_LSeriesSummable 1 s (pas_de_somme_dans_la_bande hs)

/-- (d) En s = 0 : leur zêta vaut −1/2, la somme des places lue par leur outil vaut 0. -/
theorem le_prolongement_n_est_pas_la_somme :
    riemannZeta 0 = -1 / 2 ∧ L 1 0 = 0 ∧ riemannZeta 0 ≠ L 1 0 := by
  have h0 : L 1 (0 : ℂ) = 0 := zero_de_l_outil (by simp)
  refine ⟨riemannZeta_zero, h0, ?_⟩
  rw [riemannZeta_zero, h0]; norm_num

/-- (e) Là où la somme existe, et jusqu'à Re s = 1, leur zêta ne s'annule pas. -/
theorem aucun_zero_dans_la_somme {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- (f) Tout zéro de leur zêta est un point où la somme des places n'existe pas. -/
theorem les_zeros_sont_dans_le_prolongement {s : ℂ} (h : riemannZeta s = 0) :
    s.re < 1 ∧ ¬ LSeriesSummable 1 s ∧ L 1 s = 0 := by
  have hlt : s.re < 1 := by
    by_contra hge
    exact aucun_zero_dans_la_somme (not_lt.mp hge) h
  exact ⟨hlt, pas_de_somme_dans_la_bande hlt.le, zero_de_l_outil hlt.le⟩

end Bastos.ARC.Riemann30

#print axioms Bastos.ARC.Riemann30.la_somme_des_places
#print axioms Bastos.ARC.Riemann30.pas_de_somme_dans_la_bande
#print axioms Bastos.ARC.Riemann30.zero_de_l_outil
#print axioms Bastos.ARC.Riemann30.le_prolongement_n_est_pas_la_somme
#print axioms Bastos.ARC.Riemann30.aucun_zero_dans_la_somme
#print axioms Bastos.ARC.Riemann30.les_zeros_sont_dans_le_prolongement
