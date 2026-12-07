import Adresse
namespace Bastos.ARC.Navier2b

theorem lt_pow (b : Nat) (hb : 2 ≤ b) : ∀ n, n < b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hsucc : b ^ (k + 1) = b ^ k * b := Nat.pow_succ b k
    have hmul : 2 * b ^ k ≤ b ^ k * b := by
      rw [Nat.mul_comm (b ^ k) b]
      exact Nat.mul_le_mul hb (Nat.le_refl (b ^ k))
    omega

theorem the_peak_passes_any_height (E b : Nat) (hE : 0 < E) (hb : 2 ≤ b) (M : Nat) :
    ∃ n, M < E * b ^ n := by
  have h := lt_pow b hb (M + 1)
  refine ⟨M + 1, ?_⟩
  have hb1 : 1 ≤ E := hE
  have hle : b ^ (M + 1) ≤ E * b ^ (M + 1) := by
    have := Nat.mul_le_mul hb1 (Nat.le_refl (b ^ (M + 1)))
    simpa using this
  omega

theorem the_grain_caps_the_peak (E b nmax n : Nat) (hb : 1 ≤ b) (hn : n ≤ nmax) :
    E * b ^ n ≤ E * b ^ nmax := by
  have hpow : b ^ n ≤ b ^ nmax := Nat.pow_le_pow_right hb hn
  exact Nat.mul_le_mul (Nat.le_refl E) hpow

#print axioms the_peak_passes_any_height
#print axioms the_grain_caps_the_peak
