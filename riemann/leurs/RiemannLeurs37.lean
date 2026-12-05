/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic) and OpenAI Codex.
-/

import RiemannLeurs36

/-!
# Step 37 · The trap of the rail of 5 returns on the right, as a power, and is barred there

Left × left lands on the right. A place of the rail of 5 (`6k + 5`) enters their class
`n ≡ 1 (mod 18480 q)` only at an even power: it returns to the rail of 7 as a square, and
their weight extinguishes it there. The delfines made of the founders of their modulus (35, 55, 77, 385)
never enter: 5, 7 and 11 divide the modulus.
-/

set_option maxHeartbeats 4000000

noncomputable section

open New

namespace Bastos.ARC.RiemannLeurs37

open Bastos.ARC.RiemannLeurs

/-- A place of the rail of 5 returns to 1 modulo 3 only at an even power. -/
theorem even_return (n e : ℕ) (h5 : n % 6 = 5) (he : n ^ e % 3 = 1) : e % 2 = 0 := by
  have h3 : n % 3 = 2 := by omega
  rw [Nat.pow_mod, h3] at he
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · omega
  · subst hk
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at he
    norm_num at he

/-- **The rail of 5 returns on the right, as a square.** If a power of a place of the rail of 5 enters
their class, it is an even power, hence a square, placed on the rail of 7. -/
theorem returns_as_square (q n e : ℕ) (hq : 0 < q) (h5 : n % 6 = 5)
    (hcl : ((n ^ e : ℕ) : ZMod (18480 * q)) = 1) :
    e % 2 = 0 ∧ n ^ e = (n ^ (e / 2)) ^ 2 ∧ n ^ e % 6 = 1 := by
  have h3 : n ^ e % 3 = 1 := one_mod_divisor q (n ^ e) 3 hq hcl (by norm_num) (by norm_num)
  have h6 : n ^ e % 6 = 1 := one_mod_divisor q (n ^ e) 6 hq hcl (by norm_num) (by norm_num)
  have he := even_return n e h5 h3
  refine ⟨he, ?_, h6⟩
  rw [← pow_mul]
  congr 1
  clear hcl h3 h6
  omega

/-- **And it is barred there.** The return of the rail of 5 into their class weighs 0. -/
theorem returns_extinguished (d : ℕ) [Fact d.Prime] (q n e : ℕ) (hq : 0 < q) (h5 : n % 6 = 5)
    (hpd : (n : ZMod d) ≠ 0) (hcl : ((n ^ e : ℕ) : ZMod (18480 * q)) = 1) :
    lambdaKResidueClass d (18480 * q) (n ^ e) = 0 := by
  rw [(returns_as_square q n e hq h5 hcl).2.1]
  exact square_weightless d (18480 * q) n (e / 2) hpd

/-- **The delfines of the founders never enter.** No power of a place carrying 5, 7 or
11 is in their class: 35, 55, 77, 385 and all their powers are excluded. -/
theorem founders_off_class (q n e : ℕ) (hq : 0 < q) (he : e ≠ 0)
    (hf : 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) : ((n ^ e : ℕ) : ZMod (18480 * q)) ≠ 1 := by
  intro hcl
  rcases hf with h | h | h
  · have h1 := one_mod_divisor q (n ^ e) 5 hq hcl (by norm_num) (by norm_num)
    have h2 : 5 ∣ n ^ e := dvd_pow h he
    clear hcl
    omega
  · have h1 := one_mod_divisor q (n ^ e) 7 hq hcl (by norm_num) (by norm_num)
    have h2 : 7 ∣ n ^ e := dvd_pow h he
    clear hcl
    omega
  · have h1 := one_mod_divisor q (n ^ e) 11 hq hcl (by norm_num) (by norm_num)
    have h2 : 11 ∣ n ^ e := dvd_pow h he
    clear hcl
    omega

theorem thirty_five_off_class (q e : ℕ) (hq : 0 < q) (he : e ≠ 0) :
    ((35 ^ e : ℕ) : ZMod (18480 * q)) ≠ 1 :=
  founders_off_class q 35 e hq he (Or.inl (by norm_num))

-- French names kept as aliases (cited in earlier documents).
alias retour_pair := even_return
alias revient_en_carre := returns_as_square
alias revient_eteint := returns_extinguished
alias fondateurs_hors_classe := founders_off_class
alias trente_cinq_hors_classe := thirty_five_off_class

end Bastos.ARC.RiemannLeurs37

#print axioms Bastos.ARC.RiemannLeurs37.even_return
#print axioms Bastos.ARC.RiemannLeurs37.returns_as_square
#print axioms Bastos.ARC.RiemannLeurs37.returns_extinguished
#print axioms Bastos.ARC.RiemannLeurs37.founders_off_class
#print axioms Bastos.ARC.RiemannLeurs37.thirty_five_off_class
