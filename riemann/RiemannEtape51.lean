/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic).

Étape 51 : neuf est l'unique clôture équilibrée (La Genèse, v0.3).
« La tripartition rails et axe exige que 3 divise la clôture, et parmi toutes les clôtures
divisibles par 3, une seule a l'ordre de son axe égal à son indice, une seule a son centre pur
(4,5 dans le vide interstitiel), une seule porte quatre paires complètes : 9 = 3². Les clôtures
premières n'ont aucun axe. Les clôtures paires ont leur centre parasité par une position
occupée. Neuf est l'unique clôture équilibrée. »

Une clôture m porte les positions 1 à m ; le miroir est x ↦ m − x.
(a) `axe_ssi_trois_divise` : les multiples de 3 sont stables par le miroir exactement quand 3
    divise la clôture (pour une clôture première autre que 3, l'axe ne se referme pas).
(b) `centre_pair_occupe` : une clôture paire a son centre sur une position, m / 2.
(c) `centre_impair_vide` : une clôture impaire n'a aucune position fixe sous le miroir.
(d) `ordre_de_l_axe` : sur 3k positions, l'axe compte exactement k positions.
(e) `paires_completes` : une clôture impaire 2j + 1 porte exactement j paires.
(f) `neuf_unique_cloture_equilibree` : parmi les clôtures divisibles par 3, centre vide, axe
    d'ordre 3 et quatre paires complètes ensemble, c'est 9, et seulement 9.
Le tour de 6 a son centre plein (3) ; le tour de 9 a son centre vide (4,5).
-/
import Mathlib

namespace Bastos.ARC.Riemann51

/-- (a) L'axe se referme sous le miroir exactement quand 3 divise la clôture. -/
theorem axe_ssi_trois_divise (m : ℕ) (hm : 3 ≤ m) :
    (∀ x, 3 ∣ x → x ≤ m → 3 ∣ m - x) ↔ 3 ∣ m := by
  constructor
  · intro h
    have := h 3 (dvd_refl 3) hm
    omega
  · intro h x hx _
    omega

/-- (b) Une clôture paire a son centre sur une position. -/
theorem centre_pair_occupe (m : ℕ) (hm : 0 < m) (h : 2 ∣ m) :
    ∃ a, 0 < a ∧ a < m ∧ m - a = a := ⟨m / 2, by omega, by omega, by omega⟩

/-- (c) Une clôture impaire n'a aucune position fixe sous le miroir. -/
theorem centre_impair_vide (m : ℕ) (h : m % 2 = 1) : ¬ ∃ a, a ≤ m ∧ m - a = a := by
  rintro ⟨a, h1, h2⟩
  omega

/-- (d) Sur 3k positions, l'axe (les multiples de 3) compte exactement k positions. -/
theorem ordre_de_l_axe (k : ℕ) : Nat.count (fun n => (n + 1) % 3 = 0) (3 * k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∀ j, (3 * k + j + 1) % 3 = (j + 1) % 3 := fun j => by omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Nat.count_add, ih]
    simp only [h]
    have h3 : Nat.count (fun j => (j + 1) % 3 = 0) 3 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h3]

/-- (e) Une clôture impaire 2j + 1 porte exactement j paires (a, 2j + 1 − a), 1 ≤ a ≤ j. -/
theorem paires_completes (j : ℕ) :
    Nat.count (fun a => 0 < a ∧ 2 * a < 2 * j + 1) (2 * j + 1) = j := by
  rw [Nat.count_eq_card_filter_range]
  have e : (Finset.range (2 * j + 1)).filter (fun a => 0 < a ∧ 2 * a < 2 * j + 1)
      = Finset.Icc 1 j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [e, Nat.card_Icc]
  omega

/-- (f) Neuf est l'unique clôture équilibrée. -/
theorem neuf_unique_cloture_equilibree (m : ℕ) (h3 : 3 ∣ m) :
    ((¬ ∃ a, a ≤ m ∧ m - a = a) ∧ m / 3 = 3 ∧ (m - 1) / 2 = 4) ↔ m = 9 := by
  constructor
  · rintro ⟨_, h, _⟩
    omega
  · rintro rfl
    refine ⟨centre_impair_vide 9 (by norm_num), by norm_num, by norm_num⟩

/-- Le tour de 9 : axe d'ordre 3, quatre paires, centre vide. -/
example : Nat.count (fun n => (n + 1) % 3 = 0) 9 = 3 := ordre_de_l_axe 3
example : Nat.count (fun a => 0 < a ∧ 2 * a < 9) 9 = 4 := paires_completes 4

/-- Le tour de 6 : centre plein, en 3. -/
example : ∃ a, 0 < a ∧ a < 6 ∧ 6 - a = a := centre_pair_occupe 6 (by norm_num) (by norm_num)

end Bastos.ARC.Riemann51

#print axioms Bastos.ARC.Riemann51.axe_ssi_trois_divise
#print axioms Bastos.ARC.Riemann51.centre_pair_occupe
#print axioms Bastos.ARC.Riemann51.centre_impair_vide
#print axioms Bastos.ARC.Riemann51.ordre_de_l_axe
#print axioms Bastos.ARC.Riemann51.paires_completes
#print axioms Bastos.ARC.Riemann51.neuf_unique_cloture_equilibree
