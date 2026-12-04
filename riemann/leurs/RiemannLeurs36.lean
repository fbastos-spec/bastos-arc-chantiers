import New.Reduction.Zeros.Criterion

/-!
# Étape 36 — Leurs objets, lus sur la grille

Cette étape n'écrit plus leur poids d'après le plan de Rubinstein : elle importe leur propre code,
`lsernau/grh-lean` (révision 72fead1, édition lisible `grh/`, Lean 4.35.0, Mathlib 56a00585),
et lit leurs définitions telles qu'elles sont :

* `New.lambdaKResidueClass d q n = Λ(n) (1 - (n/d))` si `n ≡ 1 (mod q)`, et `0` sinon ;
* `New.primeRemainder d q x`, l'écart qu'ils bornent d'un seul côté ;
* `New.LFunction_ne_zero_of_primeRemainder_le`, leur critère : la borne donne les zéros.

Dans `New.grh`, le module est `q₀ = 18480 q` et le premier auxiliaire `d ≡ d₀`, `d₀ + 1 = 9240 q`.

Ce que l'on montre, sur leurs objets :
1. leur somme ne vit que sur leur classe `n ≡ 1 (mod 18480 q)` : sur le rail du 7, à l'adresse 1
   du saut de 24 (là où tombent tous les carrés des rails), et en 1 modulo 35 et modulo 11 ;
2. sur cette place, leur poids éteint tout carré premier à `d` ;
3. leur poids éteint toute delfine (35, 55, 65, 77, 385…) ;
4. leur corps décompose les fondateurs de leur module, 2, 3, 5, 7 et 11 ;
5. une puissance impaire d'un premier inerte pèse `2 log p` ;
6. leur poids est sans signe (leur propre lemme), et leur borne est une prise : une hypothèse de
   leur critère, que nous nommons sans la remplir.
-/

set_option maxHeartbeats 4000000

noncomputable section

open New Filter

namespace Bastos.ARC.RiemannLeurs

/-! ## 1. Leur classe est la place des carrés -/

/-- Une place de leur classe `n ≡ 1 (mod 18480 q)` est en 1 modulo tout diviseur de 18480. -/
theorem un_modulo_diviseur (q n m : ℕ) (hq : 0 < q) (hn : (n : ZMod (18480 * q)) = 1)
    (hm : m ∣ 18480) (hm1 : 1 < m) : n % m = 1 := by
  have h1 : n % (18480 * q) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' n 1 (18480 * q)).1 (by simpa using hn)
    rw [h]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : n % (18480 * q) % m = n % m := Nat.mod_mod_of_dvd n (Dvd.dvd.mul_right hm q)
  rw [h1] at h2
  rw [← h2]
  exact Nat.mod_eq_of_lt hm1

/-- Une place en 1 modulo 24 est en 1 modulo 6 et modulo 3. -/
theorem six_de_vingt_quatre (n : ℕ) (h : n % 24 = 1) : n % 6 = 1 ∧ n % 3 = 1 := by
  constructor <;> omega

/-- Une place en 1 modulo 3 a pour adresse 1, 4 ou 7. -/
theorem neuf_de_trois (n : ℕ) (h : n % 3 = 1) : n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7 := by
  omega

/-- **Leur classe est le saut de 24.** Toute place de leur classe est sur le rail du 7
(`6k + 1`), à l'adresse 1 du saut de 24, en 1 modulo 35 et modulo 11, et son adresse sur le
cadastre est 1, 4 ou 7 : la colonne de droite du pavé 234 / 567 / 891. -/
theorem leur_classe_est_le_saut_de_24 (q n : ℕ) (hq : 0 < q) (hn : (n : ZMod (18480 * q)) = 1) :
    n % 24 = 1 ∧ n % 6 = 1 ∧ n % 35 = 1 ∧ n % 11 = 1 ∧
      (n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7) := by
  have h24 := un_modulo_diviseur q n 24 hq hn (by norm_num) (by norm_num)
  have h35 := un_modulo_diviseur q n 35 hq hn (by norm_num) (by norm_num)
  have h11 := un_modulo_diviseur q n 11 hq hn (by norm_num) (by norm_num)
  have h6 := (six_de_vingt_quatre n h24).1
  have h9 := neuf_de_trois n (six_de_vingt_quatre n h24).2
  exact ⟨h24, h6, h35, h11, h9⟩

/-- Leur poids est nul hors de leur classe. -/
theorem poids_hors_classe (d : ℕ) [Fact d.Prime] (q n : ℕ)
    (h : lambdaKResidueClass d q n ≠ 0) : (n : ZMod q) = 1 := by
  unfold lambdaKResidueClass at h
  have hr := left_ne_zero_of_mul h
  by_contra hc
  apply hr
  unfold ArithmeticFunction.vonMangoldt.residueClass
  rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | (n : ZMod q) = 1} from hc)]

/-- **Leur somme vit sur la place des carrés.** Tout terme non nul de leur somme est sur le rail
du 7, à l'adresse 1 du saut de 24. -/
theorem leur_poids_vit_sur_le_saut_de_24 (d : ℕ) [Fact d.Prime] (q n : ℕ) (hq : 0 < q)
    (h : lambdaKResidueClass d (18480 * q) n ≠ 0) : n % 24 = 1 ∧ n % 6 = 1 :=
  have hc := leur_classe_est_le_saut_de_24 q n hq (poids_hors_classe d (18480 * q) n h)
  ⟨hc.1, hc.2.1⟩

/-! ## 2. Leur poids éteint les carrés -/

/-- **Les carrés sont éteints.** Pour toute place `p` que `d` ne divise pas et tout rang `k`, leur
poids vaut 0 sur le carré `(p ^ k) ^ 2`. -/
theorem carre_sans_poids (d : ℕ) [Fact d.Prime] (q p k : ℕ) (hpd : (p : ZMod d) ≠ 0) :
    lambdaKResidueClass d q ((p ^ k) ^ 2) = 0 := by
  have ha : ((((p : ℤ) ^ k : ℤ)) : ZMod d) ≠ 0 := by
    push_cast
    exact pow_ne_zero k hpd
  have hχ : chiK d (((p ^ k) ^ 2 : ℕ) : ZMod d) = 1 := by
    rw [chiK_eq_legendreSym]
    push_cast
    exact legendreSym.sq_one' (p := d) ha
  unfold lambdaKResidueClass
  rw [hχ]
  simp

/-! ## 3. Leur poids éteint les delfines -/

/-- Von Mangoldt vaut 0 sur toute place qui porte deux fondateurs distincts. -/
theorem deux_fondateurs (n p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpn : p ∣ n) (hrn : r ∣ n) : ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨s, ⟨_, _⟩, hu⟩
  exact hpr ((hu p ⟨hp, hpn⟩).trans (hu r ⟨hr, hrn⟩).symm)

/-- **Les delfines sont éteintes.** Leur poids vaut 0 sur toute place qui porte deux fondateurs
distincts, quels que soient `d` et `q`. -/
theorem delfine_sans_poids (d : ℕ) [Fact d.Prime] (q n p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hpn : p ∣ n) (hrn : r ∣ n) : lambdaKResidueClass d q n = 0 := by
  have hΛ := deux_fondateurs n p r hp hr hpr hpn hrn
  have h0 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) n = 0 :=
    le_antisymm ((ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod q) n).trans hΛ.le)
      (ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod q) n)
  unfold lambdaKResidueClass
  rw [h0, zero_mul]

theorem trente_cinq_sans_poids (d : ℕ) [Fact d.Prime] (q : ℕ) : lambdaKResidueClass d q 35 = 0 :=
  delfine_sans_poids d q 35 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem delfines_sans_poids (d : ℕ) [Fact d.Prime] (q : ℕ) :
    lambdaKResidueClass d q 35 = 0 ∧ lambdaKResidueClass d q 55 = 0 ∧
    lambdaKResidueClass d q 65 = 0 ∧ lambdaKResidueClass d q 77 = 0 ∧
    lambdaKResidueClass d q 95 = 0 ∧ lambdaKResidueClass d q 385 = 0 :=
  ⟨trente_cinq_sans_poids d q,
   delfine_sans_poids d q 55 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_sans_poids d q 65 5 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_sans_poids d q 77 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_sans_poids d q 95 5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_sans_poids d q 385 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num)⟩

/-- Toutes les puissances du 35 sont éteintes. -/
theorem puissances_du_35_sans_poids (d : ℕ) [Fact d.Prime] (q r : ℕ) (hr : r ≠ 0) :
    lambdaKResidueClass d q (35 ^ r) = 0 :=
  delfine_sans_poids d q (35 ^ r) 5 7 (by norm_num) (by norm_num) (by norm_num)
    (dvd_pow (by norm_num) hr) (dvd_pow (by norm_num) hr)

/-! ## 4. Leur corps décompose les fondateurs de leur module -/

/-- Leur premier auxiliaire : si `d ≡ d₀ (mod 18480 q)` avec `d₀ + 1 = 9240 q`, alors
`d + 1` est un multiple de `9240 = 24 × 385 = 24 × 35 × 11`. -/
theorem leur_d (q d d₀ : ℕ) (h0 : d₀ + 1 = 9240 * q) (hd : d ≡ d₀ [MOD 18480 * q]) :
    (d + 1) % 9240 = 0 := by
  have h := Nat.ModEq.of_dvd (show 9240 ∣ 18480 * q from Dvd.dvd.mul_right (by norm_num) q) hd
  unfold Nat.ModEq at h
  omega

theorem leur_module : (18480 : ℕ) = 2 * 24 * 35 * 11 ∧ (9240 : ℕ) = 24 * 385 ∧
    (385 : ℕ) = 35 * 11 := by norm_num

section fondateurs

variable (d : ℕ) [Fact d.Prime] (hd : (d + 1) % 9240 = 0)
include hd

theorem deux_decompose : legendreSym d 2 = 1 := by
  rw [legendreSym.at_two (p := d) (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : d % 2 = 1 := by omega
  have h8 : d % 8 = 7 := by omega
  simp [h2, h8]

theorem trois_decompose : legendreSym d ((3 : ℕ) : ℤ) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h : legendreSym 3 (d : ℤ) = legendreSym 3 (-1) := by
    rw [legendreSym.mod 3 (d : ℤ), legendreSym.mod 3 (-1)]
    congr 1
    push_cast
    omega
  rw [legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := d) (by norm_num)
    (by omega), h, legendreSym.at_neg_one (p := 3) (by norm_num),
    ZMod.χ₄_nat_three_mod_four (n := 3) (by norm_num)]
  norm_num

theorem cinq_decompose : legendreSym d ((5 : ℕ) : ℤ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h : legendreSym 5 (d : ℤ) = legendreSym 5 4 := by
    rw [legendreSym.mod 5 (d : ℤ), legendreSym.mod 5 4]
    congr 1
    push_cast
    omega
  have h4 : legendreSym 5 (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, legendreSym.mul, legendreSym.at_two (p := 5) (by norm_num),
      ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  rw [legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := d) (by norm_num)
    (by omega), h, h4]

theorem sept_decompose : legendreSym d ((7 : ℕ) : ℤ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h : legendreSym 7 (d : ℤ) = legendreSym 7 (-1) := by
    rw [legendreSym.mod 7 (d : ℤ), legendreSym.mod 7 (-1)]
    congr 1
    push_cast
    omega
  rw [legendreSym.quadratic_reciprocity_three_mod_four (p := 7) (q := d) (by norm_num)
    (by omega), h, legendreSym.at_neg_one (p := 7) (by norm_num),
    ZMod.χ₄_nat_three_mod_four (n := 7) (by norm_num)]
  norm_num

theorem onze_decompose : legendreSym d ((11 : ℕ) : ℤ) = 1 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h : legendreSym 11 (d : ℤ) = legendreSym 11 (-1) := by
    rw [legendreSym.mod 11 (d : ℤ), legendreSym.mod 11 (-1)]
    congr 1
    push_cast
    omega
  rw [legendreSym.quadratic_reciprocity_three_mod_four (p := 11) (q := d) (by norm_num)
    (by omega), h, legendreSym.at_neg_one (p := 11) (by norm_num),
    ZMod.χ₄_nat_three_mod_four (n := 11) (by norm_num)]
  norm_num

/-- **Les fondateurs de leur module sont décomposés.** Pour leur premier auxiliaire, le caractère
de leur corps vaut 1 en 2, 3, 5, 7 et 11 : les fondateurs de 18480 = 2 × 24 × 35 × 11, et ceux de
la première delfine 35 = 5 × 7, sont mis du côté qui ne pèse pas. -/
theorem fondateurs_decomposes :
    chiK d ((2 : ℕ) : ZMod d) = 1 ∧ chiK d ((3 : ℕ) : ZMod d) = 1 ∧
    chiK d ((5 : ℕ) : ZMod d) = 1 ∧ chiK d ((7 : ℕ) : ZMod d) = 1 ∧
    chiK d ((11 : ℕ) : ZMod d) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [chiK_eq_legendreSym]
  · exact_mod_cast deux_decompose d hd
  · exact trois_decompose d hd
  · exact cinq_decompose d hd
  · exact sept_decompose d hd
  · exact onze_decompose d hd

end fondateurs

/-! ## 5. Ce qui pèse : une puissance impaire d'un premier inerte -/

/-- Une puissance d'un premier inerte, dans leur classe, pèse `2 log p`. -/
theorem inerte_pese (d : ℕ) [Fact d.Prime] (q p h : ℕ) (hp : p.Prime) (hh : h ≠ 0)
    (hcl : ((p ^ h : ℕ) : ZMod q) = 1) (hχ : chiK d ((p ^ h : ℕ) : ZMod d) = -1) :
    lambdaKResidueClass d q (p ^ h) = 2 * Real.log p := by
  have hres : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) (p ^ h) = Real.log p := by
    unfold ArithmeticFunction.vonMangoldt.residueClass
    rw [Set.indicator_of_mem (show p ^ h ∈ {n : ℕ | (n : ZMod q) = 1} from hcl)]
    simp only [ArithmeticFunction.vonMangoldt_apply_pow hh,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  unfold lambdaKResidueClass
  rw [hres, hχ]
  push_cast
  ring

/-! ## 6. Le poids sans signe, et la prise -/

/-- Leur propre lemme : aucun poids n'est négatif. C'est ce qui permet leur Landau. -/
theorem leur_poids_sans_signe (d : ℕ) [Fact d.Prime] (q n : ℕ) :
    0 ≤ lambdaKResidueClass d q n :=
  lambdaKResidueClass_nonneg d q n

/-- **La prise.** La borne d'un seul côté, sur leur écart, pour tous les premiers auxiliaires de
la classe. C'est l'hypothèse `h_bound` de leur critère ; leurs théorèmes A, B et C la remplissent.
Nous la nommons ; nous ne la remplissons pas. -/
def LeurPrise (q₀ : ℕ) [NeZero q₀] (d₀ : ℕ) (β : ℝ) : Prop :=
  ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
    ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1)

/-- **La prise suffit**, par leur propre critère : branchée, elle donne l'absence de zéros dans
`re s > β`. Tout le passage de la grille au prolongement est dans cette flèche. -/
theorem la_prise_donne_les_zeros {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (hprise : LeurPrise q₀ d₀ β) (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1)
    (hρ_re : β < ρ.re) : ψ.LFunction ρ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le hq₀ hd₀_mod hd₀_cop hβ hprise ψ hρ_ne hρ_re

end Bastos.ARC.RiemannLeurs

#print axioms Bastos.ARC.RiemannLeurs.un_modulo_diviseur
#print axioms Bastos.ARC.RiemannLeurs.leur_classe_est_le_saut_de_24
#print axioms Bastos.ARC.RiemannLeurs.poids_hors_classe
#print axioms Bastos.ARC.RiemannLeurs.leur_poids_vit_sur_le_saut_de_24
#print axioms Bastos.ARC.RiemannLeurs.carre_sans_poids
#print axioms Bastos.ARC.RiemannLeurs.deux_fondateurs
#print axioms Bastos.ARC.RiemannLeurs.delfine_sans_poids
#print axioms Bastos.ARC.RiemannLeurs.trente_cinq_sans_poids
#print axioms Bastos.ARC.RiemannLeurs.delfines_sans_poids
#print axioms Bastos.ARC.RiemannLeurs.puissances_du_35_sans_poids
#print axioms Bastos.ARC.RiemannLeurs.leur_d
#print axioms Bastos.ARC.RiemannLeurs.leur_module
#print axioms Bastos.ARC.RiemannLeurs.deux_decompose
#print axioms Bastos.ARC.RiemannLeurs.trois_decompose
#print axioms Bastos.ARC.RiemannLeurs.cinq_decompose
#print axioms Bastos.ARC.RiemannLeurs.sept_decompose
#print axioms Bastos.ARC.RiemannLeurs.onze_decompose
#print axioms Bastos.ARC.RiemannLeurs.fondateurs_decomposes
#print axioms Bastos.ARC.RiemannLeurs.inerte_pese
#print axioms Bastos.ARC.RiemannLeurs.leur_poids_sans_signe
#print axioms Bastos.ARC.RiemannLeurs.la_prise_donne_les_zeros
