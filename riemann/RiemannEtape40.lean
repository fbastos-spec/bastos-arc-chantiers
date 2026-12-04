import Mathlib

/-!
# Étape 40 — Le monde de 6 : les quatre familles, le miroir, la puissance de 10

Volume 5, chapitre 12 : « les deux fondateurs, 2 et 3, créent le monde de 6 et n'y jouent
jamais ». Sur chaque tour de 6, les places se rangent en quatre familles, qui sont les orbites
du miroir x ↦ 6 − x : la paire 1-5 (les rails), la paire 2-4 (la famille du 2), le centre 3
(la famille du 3) et la clôture 6 (l'axe). Elles comptent 2, 2, 1 et 1 places sur tout tour
fermé, à toute échelle : la symétrie ne bouge jamais.

Volume 4, Théorème 13 (la règle des miroirs) : pour tout générateur M étranger à 6, les
adresses des deux rails sont conjuguées exactes, r₊ + r₋ ≡ 0 sur le tour de M.

Et toute puissance de 10 tombe à l'adresse 4 du tour de 6 : 10 = 6 + 4, et 4 × 10 = 40 = 6 × 6 + 4.
-/

namespace Bastos.ARC.Riemann40

/-- Les rails : la paire 1-5 du tour de 6. -/
abbrev rail (r : ℕ) : Prop := r = 1 ∨ r = 5
/-- La famille du 2 : la paire 2-4 du tour de 6. -/
abbrev deux (r : ℕ) : Prop := r = 2 ∨ r = 4
/-- La famille du 3 : le centre du tour de 6. -/
abbrev trois (r : ℕ) : Prop := r = 3
/-- L'axe : la clôture du tour de 6 (la place 6, écrite 0 par le reste). -/
abbrev axe (r : ℕ) : Prop := r = 0

/-- **Le compte par tour.** Pour toute famille de places du tour de 6, le compte sur T tours
fermés (les nombres 1 à 6T) est T fois le compte sur un seul tour. -/
theorem compte_par_tour (p : ℕ → Prop) [DecidablePred p] (T : ℕ) :
    Nat.count (fun n => p ((n + 1) % 6)) (6 * T) =
      Nat.count (fun n => p ((n + 1) % 6)) 6 * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ∀ k, (6 * T + k + 1) % 6 = (k + 1) % 6 := fun k => by omega
    rw [show 6 * (T + 1) = 6 * T + 6 by ring, Nat.count_add, ih]
    simp only [h]
    ring

/-- **Les quatre familles ne bougent jamais.** Sur T tours fermés du monde de 6 : 2T places
de rail, 2T de la famille du 2, T de la famille du 3, T de l'axe. -/
theorem quatre_familles_par_tour (T : ℕ) :
    Nat.count (fun n => rail ((n + 1) % 6)) (6 * T) = 2 * T ∧
    Nat.count (fun n => deux ((n + 1) % 6)) (6 * T) = 2 * T ∧
    Nat.count (fun n => trois ((n + 1) % 6)) (6 * T) = T ∧
    Nat.count (fun n => axe ((n + 1) % 6)) (6 * T) = T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compte_par_tour rail T]
    have h : Nat.count (fun n => rail ((n + 1) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h]
  · rw [compte_par_tour deux T]
    have h : Nat.count (fun n => deux ((n + 1) % 6)) 6 = 2 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h]
  · rw [compte_par_tour trois T]
    have h : Nat.count (fun n => trois ((n + 1) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h, one_mul]
  · rw [compte_par_tour axe T]
    have h : Nat.count (fun n => axe ((n + 1) % 6)) 6 = 1 := by
      first | decide | rfl | simp [Nat.count_succ]
    rw [h, one_mul]

/-- **Le miroir du tour de 6.** x et 6 − x sont dans la même famille : la paire 1-5 et la paire
2-4 s'échangent en elles-mêmes, le centre 3 et la clôture 6 sont leurs propres reflets. -/
theorem familles_sont_les_orbites_du_miroir (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 6) :
    (rail (x % 6) ↔ rail ((6 - x) % 6)) ∧ (deux (x % 6) ↔ deux ((6 - x) % 6)) ∧
    (trois (x % 6) ↔ trois ((6 - x) % 6)) ∧ (axe (x % 6) ↔ axe ((6 - x) % 6)) := by
  obtain ⟨h1, h6⟩ := hx
  interval_cases x <;> decide

/-- **La règle des miroirs** (Volume 4, Théorème 13). Pour tout générateur M étranger à 6,
si M tombe à l'adresse a sur le rail du 7 (M divise 6a + 1) et à l'adresse b sur le rail du 5
(M divise 6b − 1), alors les deux adresses sont conjuguées : M divise a + b. -/
theorem regle_des_miroirs (M a b : ℤ) (hM : IsCoprime M 6)
    (ha : M ∣ 6 * a + 1) (hb : M ∣ 6 * b - 1) : M ∣ a + b := by
  have h : M ∣ 6 * (a + b) := by
    have e : 6 * a + 1 + (6 * b - 1) = 6 * (a + b) := by ring
    rw [← e]
    exact dvd_add ha hb
  exact hM.dvd_of_dvd_mul_left h

/-- La règle des miroirs sur le premier joint : 35 tombe à l'adresse 29 sur le rail du 7
(6 × 29 + 1 = 175 = 5 × 35) et à l'adresse 6 sur le rail du 5 (6 × 6 − 1 = 35) ; 29 + 6 = 35. -/
theorem miroir_du_35 :
    (35 : ℤ) ∣ 6 * 29 + 1 ∧ (35 : ℤ) ∣ 6 * 6 - 1 ∧ (29 : ℤ) + 6 = 35 := by
  refine ⟨⟨5, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩

/-- **Toute puissance de 10 tombe à l'adresse 4 du tour de 6.** -/
theorem puissance_de_dix_adresse_quatre (k : ℕ) (hk : 1 ≤ k) : 10 ^ k % 6 = 4 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    all_goals norm_num

end Bastos.ARC.Riemann40

#print axioms Bastos.ARC.Riemann40.compte_par_tour
#print axioms Bastos.ARC.Riemann40.quatre_familles_par_tour
#print axioms Bastos.ARC.Riemann40.familles_sont_les_orbites_du_miroir
#print axioms Bastos.ARC.Riemann40.regle_des_miroirs
#print axioms Bastos.ARC.Riemann40.miroir_du_35
#print axioms Bastos.ARC.Riemann40.puissance_de_dix_adresse_quatre
