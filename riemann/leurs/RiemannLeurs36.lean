/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/

import New.Reduction.Zeros.Criterion

/-!
# Step 36 · Their objects, read on the grid

This step no longer writes their weight from Rubinstein's plan: it imports their own code,
`lsernau/grh-lean` (revision 72fead1, readable edition `grh/`, Lean 4.35.0, Mathlib 56a00585),
and reads their definitions as they are:

* `New.lambdaKResidueClass d q n = Λ(n) (1 - (n/d))` if `n ≡ 1 (mod q)`, and `0` otherwise;
* `New.primeRemainder d q x`, the gap they bound on one side;
* `New.LFunction_ne_zero_of_primeRemainder_le`, their criterion: the bound gives the zeros.

In `New.grh`, the modulus is `q₀ = 18480 q` and the auxiliary prime `d ≡ d₀`, `d₀ + 1 = 9240 q`.

What we show, on their objects:
1. their sum lives only on their class `n ≡ 1 (mod 18480 q)`: on the rail of 7, at address 1
   of the 24-step (where all squares of the rails land), and at 1 modulo 35 and modulo 11;
2. on that place, their weight extinguishes every square prime to `d`;
3. their weight extinguishes every delfine (35, 55, 65, 77, 385…);
4. their field splits the founders of their modulus, 2, 3, 5, 7 and 11;
5. an odd power of an inert prime weighs `2 log p`;
6. their weight is unsigned (their own lemma), and their bound is a plug: a hypothesis of
   their criterion, which we name without filling it.
-/

set_option maxHeartbeats 4000000

noncomputable section

open New Filter

namespace Bastos.ARC.RiemannLeurs

/-! ## 1. Their class is the place of the squares -/

/-- A place of their class `n ≡ 1 (mod 18480 q)` is at 1 modulo every divisor of 18480. -/
theorem one_mod_divisor (q n m : ℕ) (hq : 0 < q) (hn : (n : ZMod (18480 * q)) = 1)
    (hm : m ∣ 18480) (hm1 : 1 < m) : n % m = 1 := by
  have h1 : n % (18480 * q) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' n 1 (18480 * q)).1 (by simpa using hn)
    rw [h]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : n % (18480 * q) % m = n % m := Nat.mod_mod_of_dvd n (Dvd.dvd.mul_right hm q)
  rw [h1] at h2
  rw [← h2]
  exact Nat.mod_eq_of_lt hm1

/-- A place at 1 modulo 24 is at 1 modulo 6 and modulo 3. -/
theorem six_of_twenty_four (n : ℕ) (h : n % 24 = 1) : n % 6 = 1 ∧ n % 3 = 1 := by
  constructor <;> omega

/-- A place at 1 modulo 3 has address 1, 4 or 7. -/
theorem nine_of_three (n : ℕ) (h : n % 3 = 1) : n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7 := by
  omega

/-- **Their class is the 24-step.** Every place of their class is on the rail of 7
(`6k + 1`), at address 1 of the 24-step, at 1 modulo 35 and modulo 11, and its address on the
cadastre is 1, 4 or 7: the right-hand column of the tile 234 / 567 / 891. -/
theorem their_class_is_the_24_step (q n : ℕ) (hq : 0 < q) (hn : (n : ZMod (18480 * q)) = 1) :
    n % 24 = 1 ∧ n % 6 = 1 ∧ n % 35 = 1 ∧ n % 11 = 1 ∧
      (n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7) := by
  have h24 := one_mod_divisor q n 24 hq hn (by norm_num) (by norm_num)
  have h35 := one_mod_divisor q n 35 hq hn (by norm_num) (by norm_num)
  have h11 := one_mod_divisor q n 11 hq hn (by norm_num) (by norm_num)
  have h6 := (six_of_twenty_four n h24).1
  have h9 := nine_of_three n (six_of_twenty_four n h24).2
  exact ⟨h24, h6, h35, h11, h9⟩

/-- Their weight is zero outside their class. -/
theorem weight_off_class (d : ℕ) [Fact d.Prime] (q n : ℕ)
    (h : lambdaKResidueClass d q n ≠ 0) : (n : ZMod q) = 1 := by
  unfold lambdaKResidueClass at h
  have hr := left_ne_zero_of_mul h
  by_contra hc
  apply hr
  unfold ArithmeticFunction.vonMangoldt.residueClass
  rw [Set.indicator_of_notMem (show n ∉ {n : ℕ | (n : ZMod q) = 1} from hc)]

/-- **Their sum lives on the place of the squares.** Every nonzero term of their sum is on the rail
of 7, at address 1 of the 24-step. -/
theorem their_weight_lives_on_the_24_step (d : ℕ) [Fact d.Prime] (q n : ℕ) (hq : 0 < q)
    (h : lambdaKResidueClass d (18480 * q) n ≠ 0) : n % 24 = 1 ∧ n % 6 = 1 :=
  have hc := their_class_is_the_24_step q n hq (weight_off_class d (18480 * q) n h)
  ⟨hc.1, hc.2.1⟩

/-! ## 2. Their weight extinguishes the squares -/

/-- **The squares are extinguished.** For every place `p` not divisible by `d` and every rank `k`, their
weight is 0 on the square `(p ^ k) ^ 2`. -/
theorem square_weightless (d : ℕ) [Fact d.Prime] (q p k : ℕ) (hpd : (p : ZMod d) ≠ 0) :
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

/-! ## 3. Their weight extinguishes the delfines -/

/-- Von Mangoldt is 0 on every place carrying two distinct founders. -/
theorem two_founders (n p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hpn : p ∣ n) (hrn : r ∣ n) : ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨s, ⟨_, _⟩, hu⟩
  exact hpr ((hu p ⟨hp, hpn⟩).trans (hu r ⟨hr, hrn⟩).symm)

/-- **The delfines are extinguished.** Their weight is 0 on every place carrying two distinct
founders, whatever `d` and `q`. -/
theorem delfine_weightless (d : ℕ) [Fact d.Prime] (q n p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hpn : p ∣ n) (hrn : r ∣ n) : lambdaKResidueClass d q n = 0 := by
  have hΛ := two_founders n p r hp hr hpr hpn hrn
  have h0 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) n = 0 :=
    le_antisymm ((ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod q) n).trans hΛ.le)
      (ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod q) n)
  unfold lambdaKResidueClass
  rw [h0, zero_mul]

theorem thirty_five_weightless (d : ℕ) [Fact d.Prime] (q : ℕ) : lambdaKResidueClass d q 35 = 0 :=
  delfine_weightless d q 35 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem delfines_weightless (d : ℕ) [Fact d.Prime] (q : ℕ) :
    lambdaKResidueClass d q 35 = 0 ∧ lambdaKResidueClass d q 55 = 0 ∧
    lambdaKResidueClass d q 65 = 0 ∧ lambdaKResidueClass d q 77 = 0 ∧
    lambdaKResidueClass d q 95 = 0 ∧ lambdaKResidueClass d q 385 = 0 :=
  ⟨thirty_five_weightless d q,
   delfine_weightless d q 55 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_weightless d q 65 5 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_weightless d q 77 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_weightless d q 95 5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num),
   delfine_weightless d q 385 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num)⟩

/-- All powers of 35 are extinguished. -/
theorem powers_of_35_weightless (d : ℕ) [Fact d.Prime] (q r : ℕ) (hr : r ≠ 0) :
    lambdaKResidueClass d q (35 ^ r) = 0 :=
  delfine_weightless d q (35 ^ r) 5 7 (by norm_num) (by norm_num) (by norm_num)
    (dvd_pow (by norm_num) hr) (dvd_pow (by norm_num) hr)

/-! ## 4. Their field splits the founders of their modulus -/

/-- Their auxiliary prime: if `d ≡ d₀ (mod 18480 q)` with `d₀ + 1 = 9240 q`, then
`d + 1` is a multiple of `9240 = 24 × 385 = 24 × 35 × 11`. -/
theorem their_d (q d d₀ : ℕ) (h0 : d₀ + 1 = 9240 * q) (hd : d ≡ d₀ [MOD 18480 * q]) :
    (d + 1) % 9240 = 0 := by
  have h := Nat.ModEq.of_dvd (show 9240 ∣ 18480 * q from Dvd.dvd.mul_right (by norm_num) q) hd
  unfold Nat.ModEq at h
  omega

theorem their_modulus : (18480 : ℕ) = 2 * 24 * 35 * 11 ∧ (9240 : ℕ) = 24 * 385 ∧
    (385 : ℕ) = 35 * 11 := by norm_num

section fondateurs

variable (d : ℕ) [Fact d.Prime] (hd : (d + 1) % 9240 = 0)
include hd

theorem two_splits : legendreSym d 2 = 1 := by
  rw [legendreSym.at_two (p := d) (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : d % 2 = 1 := by omega
  have h8 : d % 8 = 7 := by omega
  simp [h2, h8]

theorem three_splits : legendreSym d ((3 : ℕ) : ℤ) = 1 := by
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

theorem five_splits : legendreSym d ((5 : ℕ) : ℤ) = 1 := by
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

theorem seven_splits : legendreSym d ((7 : ℕ) : ℤ) = 1 := by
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

theorem eleven_splits : legendreSym d ((11 : ℕ) : ℤ) = 1 := by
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

/-- **The founders of their modulus are split.** For their auxiliary prime, the character
of their field is 1 at 2, 3, 5, 7 and 11: the founders of 18480 = 2 × 24 × 35 × 11, and those of
the first delfine 35 = 5 × 7, are put on the side that does not weigh. -/
theorem founders_split :
    chiK d ((2 : ℕ) : ZMod d) = 1 ∧ chiK d ((3 : ℕ) : ZMod d) = 1 ∧
    chiK d ((5 : ℕ) : ZMod d) = 1 ∧ chiK d ((7 : ℕ) : ZMod d) = 1 ∧
    chiK d ((11 : ℕ) : ZMod d) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [chiK_eq_legendreSym]
  · exact_mod_cast two_splits d hd
  · exact three_splits d hd
  · exact five_splits d hd
  · exact seven_splits d hd
  · exact eleven_splits d hd

end fondateurs

/-! ## 5. What weighs: an odd power of an inert prime -/

/-- A power of an inert prime, in their class, weighs `2 log p`. -/
theorem inert_weighs (d : ℕ) [Fact d.Prime] (q p h : ℕ) (hp : p.Prime) (hh : h ≠ 0)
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

/-! ## 6. The unsigned weight, and the plug -/

/-- Their own lemma: no weight is negative. This is what makes their Landau work. -/
theorem their_weight_nonneg (d : ℕ) [Fact d.Prime] (q n : ℕ) :
    0 ≤ lambdaKResidueClass d q n :=
  lambdaKResidueClass_nonneg d q n

/-- **The plug.** The one-sided bound on their gap, for all auxiliary primes of
the class. It is the hypothesis `h_bound` of their criterion; their theorems A, B and C fill it.
We name it; we do not fill it. -/
def TheirPlug (q₀ : ℕ) [NeZero q₀] (d₀ : ℕ) (β : ℝ) : Prop :=
  ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
    ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1)

/-- **The plug suffices**, by their own criterion: plugged in, it gives the absence of zeros in
`re s > β`. The whole passage from the grid to the continuation is in this arrow. -/
theorem the_plug_gives_the_zeros {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (hprise : TheirPlug q₀ d₀ β) (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1)
    (hρ_re : β < ρ.re) : ψ.LFunction ρ ≠ 0 :=
  LFunction_ne_zero_of_primeRemainder_le hq₀ hd₀_mod hd₀_cop hβ hprise ψ hρ_ne hρ_re

-- French names kept as aliases (cited in earlier documents).
alias un_modulo_diviseur := one_mod_divisor
alias six_de_vingt_quatre := six_of_twenty_four
alias neuf_de_trois := nine_of_three
alias leur_classe_est_le_saut_de_24 := their_class_is_the_24_step
alias poids_hors_classe := weight_off_class
alias leur_poids_vit_sur_le_saut_de_24 := their_weight_lives_on_the_24_step
alias carre_sans_poids := square_weightless
alias deux_fondateurs := two_founders
alias delfine_sans_poids := delfine_weightless
alias trente_cinq_sans_poids := thirty_five_weightless
alias delfines_sans_poids := delfines_weightless
alias puissances_du_35_sans_poids := powers_of_35_weightless
alias leur_d := their_d
alias leur_module := their_modulus
alias deux_decompose := two_splits
alias trois_decompose := three_splits
alias cinq_decompose := five_splits
alias sept_decompose := seven_splits
alias onze_decompose := eleven_splits
alias fondateurs_decomposes := founders_split
alias inerte_pese := inert_weighs
alias leur_poids_sans_signe := their_weight_nonneg
alias LeurPrise := TheirPlug
alias la_prise_donne_les_zeros := the_plug_gives_the_zeros

end Bastos.ARC.RiemannLeurs

#print axioms Bastos.ARC.RiemannLeurs.one_mod_divisor
#print axioms Bastos.ARC.RiemannLeurs.their_class_is_the_24_step
#print axioms Bastos.ARC.RiemannLeurs.weight_off_class
#print axioms Bastos.ARC.RiemannLeurs.their_weight_lives_on_the_24_step
#print axioms Bastos.ARC.RiemannLeurs.square_weightless
#print axioms Bastos.ARC.RiemannLeurs.two_founders
#print axioms Bastos.ARC.RiemannLeurs.delfine_weightless
#print axioms Bastos.ARC.RiemannLeurs.thirty_five_weightless
#print axioms Bastos.ARC.RiemannLeurs.delfines_weightless
#print axioms Bastos.ARC.RiemannLeurs.powers_of_35_weightless
#print axioms Bastos.ARC.RiemannLeurs.their_d
#print axioms Bastos.ARC.RiemannLeurs.their_modulus
#print axioms Bastos.ARC.RiemannLeurs.two_splits
#print axioms Bastos.ARC.RiemannLeurs.three_splits
#print axioms Bastos.ARC.RiemannLeurs.five_splits
#print axioms Bastos.ARC.RiemannLeurs.seven_splits
#print axioms Bastos.ARC.RiemannLeurs.eleven_splits
#print axioms Bastos.ARC.RiemannLeurs.founders_split
#print axioms Bastos.ARC.RiemannLeurs.inert_weighs
#print axioms Bastos.ARC.RiemannLeurs.their_weight_nonneg
#print axioms Bastos.ARC.RiemannLeurs.the_plug_gives_the_zeros
