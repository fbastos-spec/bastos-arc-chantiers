/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture de la Cohérence Relationnelle · https://bastosfilipe.com
Formalisation assistée : Claude (Anthropic) et OpenAI Codex.

Riemann, étape 5 : la matriochka.
(a) `cloture_scindee` : la somme jusqu'à 9N est 9^(−s) fois la somme jusqu'à N, plus les seules
    adresses 1 à 8. La clôture rend la somme d'un étage plus bas.
(b) `repli_complet` : tour après tour, la somme se replie sur elle-même ; ce qui n'est pas replié est fait des
    adresses 1 à 8. Leur zêta est ce repli dont on a jeté le 9.
Source : ARC_compensation_2026-11-29_v3, section 12 ; Poincaré est la matriochka.
-/
import Mathlib

open Finset

namespace Bastos.ARC.Riemann5

/-- La somme de Riemann jusqu'à M. -/
noncomputable def S (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ Icc 1 M, (n:ℂ) ^ (-s)
/-- La même somme sans la clôture : les seules adresses 1 à 8 de chaque tour. -/
noncomputable def A (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ (Icc 1 M).filter (fun n => ¬ 9 ∣ n), (n:ℂ) ^ (-s)

/-- (a) La clôture scinde la somme. -/
theorem cloture_scindee (N : ℕ) (s : ℂ) : S s (9 * N) = (9:ℂ) ^ (-s) * S s N + A s (9 * N) := by
  unfold S A
  rw [← sum_filter_add_sum_filter_not (Icc 1 (9 * N)) (fun n => 9 ∣ n)]
  congr 1
  rw [mul_sum]
  symm
  apply sum_nbij' (fun m => 9 * m) (fun n => n / 9)
  · intro m hm; simp only [mem_Icc, mem_filter] at hm ⊢; omega
  · intro n hn; simp only [mem_Icc, mem_filter] at hn ⊢; omega
  · intro m _; simp
  · intro n hn; simp only [mem_filter] at hn; exact Nat.mul_div_cancel' hn.2
  · intro m _; push_cast
    have := Complex.natCast_mul_natCast_cpow 9 m (-s); push_cast at this; rw [this]

/-- (b) Le repli complet, comme une matriochka. -/
theorem repli_complet (s : ℂ) (K : ℕ) :
    S s (9 ^ K) = ((9:ℂ) ^ (-s)) ^ K + ∑ k ∈ range K, ((9:ℂ) ^ (-s)) ^ k * A s (9 ^ (K - k)) := by
  induction K with
  | zero => simp [S]
  | succ K ih =>
    rw [pow_succ', cloture_scindee, ih, sum_range_succ']
    simp only [Nat.succ_sub_succ, pow_zero, one_mul, Nat.sub_zero, pow_succ, mul_add, mul_sum]
    ring_nf

end Bastos.ARC.Riemann5

#print axioms Bastos.ARC.Riemann5.cloture_scindee
#print axioms Bastos.ARC.Riemann5.repli_complet
