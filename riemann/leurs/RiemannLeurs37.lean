import RiemannLeurs36

/-!
# Étape 37 — Le piège du rail du 5 revient à droite, en puissance, et y est barré

Gauche × gauche tombe à droite. Une place du rail du 5 (`6k + 5`) n'entre dans leur classe
`n ≡ 1 (mod 18480 q)` qu'à une puissance paire : elle revient sur le rail du 7 comme un carré, et
leur poids l'y éteint. Les delfines faites des fondateurs de leur module (35, 55, 77, 385) n'y
entrent jamais : 5, 7 et 11 divisent le module.
-/

set_option maxHeartbeats 4000000

noncomputable section

open New

namespace Bastos.ARC.RiemannLeurs37

open Bastos.ARC.RiemannLeurs

/-- Une place du rail du 5 ne revient en 1 modulo 3 qu'à une puissance paire. -/
theorem retour_pair (n e : ℕ) (h5 : n % 6 = 5) (he : n ^ e % 3 = 1) : e % 2 = 0 := by
  have h3 : n % 3 = 2 := by omega
  rw [Nat.pow_mod, h3] at he
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · omega
  · subst hk
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at he
    norm_num at he

/-- **Le rail du 5 revient à droite, en carré.** Si une puissance d'une place du rail du 5 entre
dans leur classe, c'est une puissance paire, donc un carré, posé sur le rail du 7. -/
theorem revient_en_carre (q n e : ℕ) (hq : 0 < q) (h5 : n % 6 = 5)
    (hcl : ((n ^ e : ℕ) : ZMod (18480 * q)) = 1) :
    e % 2 = 0 ∧ n ^ e = (n ^ (e / 2)) ^ 2 ∧ n ^ e % 6 = 1 := by
  have h3 : n ^ e % 3 = 1 := un_modulo_diviseur q (n ^ e) 3 hq hcl (by norm_num) (by norm_num)
  have h6 : n ^ e % 6 = 1 := un_modulo_diviseur q (n ^ e) 6 hq hcl (by norm_num) (by norm_num)
  have he := retour_pair n e h5 h3
  refine ⟨he, ?_, h6⟩
  rw [← pow_mul]
  congr 1
  clear hcl h3 h6
  omega

/-- **Et il y est barré.** Le retour du rail du 5 dans leur classe pèse 0. -/
theorem revient_eteint (d : ℕ) [Fact d.Prime] (q n e : ℕ) (hq : 0 < q) (h5 : n % 6 = 5)
    (hpd : (n : ZMod d) ≠ 0) (hcl : ((n ^ e : ℕ) : ZMod (18480 * q)) = 1) :
    lambdaKResidueClass d (18480 * q) (n ^ e) = 0 := by
  rw [(revient_en_carre q n e hq h5 hcl).2.1]
  exact carre_sans_poids d (18480 * q) n (e / 2) hpd

/-- **Les delfines des fondateurs n'entrent jamais.** Aucune puissance d'une place portant 5, 7 ou
11 n'est dans leur classe : 35, 55, 77, 385 et toutes leurs puissances en sont exclues. -/
theorem fondateurs_hors_classe (q n e : ℕ) (hq : 0 < q) (he : e ≠ 0)
    (hf : 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n) : ((n ^ e : ℕ) : ZMod (18480 * q)) ≠ 1 := by
  intro hcl
  rcases hf with h | h | h
  · have h1 := un_modulo_diviseur q (n ^ e) 5 hq hcl (by norm_num) (by norm_num)
    have h2 : 5 ∣ n ^ e := dvd_pow h he
    clear hcl
    omega
  · have h1 := un_modulo_diviseur q (n ^ e) 7 hq hcl (by norm_num) (by norm_num)
    have h2 : 7 ∣ n ^ e := dvd_pow h he
    clear hcl
    omega
  · have h1 := un_modulo_diviseur q (n ^ e) 11 hq hcl (by norm_num) (by norm_num)
    have h2 : 11 ∣ n ^ e := dvd_pow h he
    clear hcl
    omega

theorem trente_cinq_hors_classe (q e : ℕ) (hq : 0 < q) (he : e ≠ 0) :
    ((35 ^ e : ℕ) : ZMod (18480 * q)) ≠ 1 :=
  fondateurs_hors_classe q 35 e hq he (Or.inl (by norm_num))

end Bastos.ARC.RiemannLeurs37

#print axioms Bastos.ARC.RiemannLeurs37.retour_pair
#print axioms Bastos.ARC.RiemannLeurs37.revient_en_carre
#print axioms Bastos.ARC.RiemannLeurs37.revient_eteint
#print axioms Bastos.ARC.RiemannLeurs37.fondateurs_hors_classe
#print axioms Bastos.ARC.RiemannLeurs37.trente_cinq_hors_classe
