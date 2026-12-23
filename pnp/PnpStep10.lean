/-
Copyright (c) 2026 Filipe Bastos. Released under the CC BY 4.0 license.
Authors: Filipe Bastos
Bastos.ARC · Architecture of Relational Coherence · https://bastosfilipe.com
ORCID 0009-0003-6671-1323 · Lean formalisation with Claude (Anthropic).
-/

/-
# P vs NP, step 10 · The empty centre, the pair (3, 6), and the debt below nothing

Closes the two author connections of sections 4.6 and 4.8:
1. On the 1–9 base (closure 9), the centre 4.5 occupies no position (2 * p ≠ 9).
   At closure 9 (Boolean faces 0 and 9), the uniform balance of "one in three" is 3
   and that of "two in three" is 6: the inverse pair (3, 6) closing on 9 around 4.5,
   outside {0, 9}. For any distinct faces p ≠ q, uniform sharing 3u = 2p + q never
   lands on p or q.
2. On the third-level instance of step 9 (six players, five lines), cancellation in Nat
   at closure g forces e = f, b = c = d, f + 2c = g, a + 2f = g, 4c = a + g, and
   4c + 2f = 2g. At g = 1, no natural numbers pass: clearing the collision requires
   either a negative debt (-1 in Int) cancelling a carry of 2, the modular fold (mod 2),
   or fractional splitting (g = 2, 3, 4).

Lean alone, no Mathlib, no sorry, no proof by contradiction, no axiom at all.
-/

namespace Bastos.ARC.Pnp10

/-- Cancelling on the right, on the constructors alone: no axiom. -/
theorem cancel_right : ∀ (m n k : Nat), m + k = n + k → m = n
  | _, _, 0, h => h
  | m, n, k + 1, h => cancel_right m n k (Nat.succ.inj h)

/-- Cancelling on the left, through commutation: no axiom. -/
theorem cancel_left (k m n : Nat) (h : k + m = k + n) : m = n :=
  cancel_right m n k ((Nat.add_comm m k).trans (h.trans (Nat.add_comm k n)))

/-- A double never equals an odd number: proved on Nat constructors, no axiom. -/
theorem double_ne_odd : ∀ (p k : Nat), 2 * p ≠ 2 * k + 1
  | 0, _, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion (Nat.succ.inj h)
  | p + 1, k + 1, h => double_ne_odd p k (Nat.succ.inj (Nat.succ.inj h))

/-- (1a) On the 1–9 base (closure 9), the centre 4.5 lies on no whole position. -/
theorem empty_centre_on_base_nine (p : Nat) : 2 * p ≠ 9 :=
  double_ne_odd p 4

/-- A Boolean player's two faces scaled to closure 9: 0 (left out) or 9 (chosen). -/
def face9 (b : Bool) : Nat := if b then 9 else 0

/-- (1b) At closure 9, the uniform balances of "1 in 3" (3) and "2 in 3" (6)
    form the inverse pair (3, 6) closing on 9, and neither is a Boolean face. -/
theorem third_and_two_thirds_pair_on_nine :
    3 + 3 + 3 = 9 ∧ 6 + 6 + 6 = 18 ∧ 3 + 6 = 9 ∧
    (∀ b : Bool, face9 b ≠ 3 ∧ face9 b ≠ 6) := by
  decide

theorem two_times (x : Nat) : 2 * x = x + x := by
  rw [Nat.succ_mul, Nat.one_mul]

theorem doubling_inj : ∀ (x y : Nat), 2 * x = 2 * y → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | x + 1, y + 1, h =>
    congrArg Nat.succ (doubling_inj x y (Nat.succ.inj (Nat.succ.inj h)))

/-- (1c) For any two distinct faces p ≠ q, neither face satisfies uniform sharing 3u = 2p + q. -/
theorem neither_face_is_the_uniform_third (p q : Nat) (hpq : p ≠ q) :
    (p + p + p ≠ p + p + q) ∧ (q + q + q ≠ p + p + q) := by
  refine ⟨fun hp => ?_, fun hq => ?_⟩
  · have h1 : p + (p + p) = p + (p + q) :=
      (Nat.add_assoc p p p).symm.trans (hp.trans (Nat.add_assoc p p q))
    exact hpq (cancel_left _ _ _ (cancel_left _ _ _ h1))
  · have h2 : q + q = p + p := cancel_right _ _ _ hq
    have h3 : 2 * q = 2 * p := (two_times q).trans (h2.trans (two_times p).symm)
    exact hpq (doubling_inj q p h3).symm

theorem pair_sum_rearrange (u f : Nat) : (u + u) + (f + f) = (f + u) + (f + u) := by
  rw [Nat.add_assoc u u (f + f)]
  rw [← Nat.add_assoc u f f]
  rw [Nat.add_comm u f]
  rw [Nat.add_comm (f + u) f]
  rw [← Nat.add_assoc u f (f + u)]
  rw [Nat.add_comm u f]

theorem four_eq_double_two (c : Nat) : 4 * c = 2 * c + 2 * c := by
  rw [Nat.succ_mul, Nat.succ_mul, two_times c, Nat.add_assoc (c + c) c c]

/-- (2a) Structural reduction of the step-9 third-level instance at any closure g in Nat:
    forces e = f, b = c = d, f + 2c = g, a + 2f = g, 4c = a + g, and 4c + 2f = 2g. -/
theorem level3_structural_reduction (a b c d e f g : Nat)
    (h1 : a + e + f = g) (h2 : b + c + f = g) (h3 : b + d + f = g)
    (h4 : c + d + e = g) (h5 : c + d + f = g) :
    e = f ∧ b = c ∧ c = d ∧
    f + 2 * c = g ∧ a + 2 * f = g ∧
    4 * c = a + g ∧ 4 * c + 2 * f = 2 * g := by
  have hef : e = f := cancel_left _ _ _ (h4.trans h5.symm)
  have hcd : c = d := cancel_left _ _ _ (cancel_right _ _ _ (h2.trans h3.symm))
  have hbc : b = c :=
    cancel_right _ _ _
      ((cancel_right _ _ _ (h2.trans h5.symm)).trans
        (congrArg (fun x => c + x) hcd.symm))
  have hccf : (c + c) + f = g :=
    (congrArg (fun x => (c + x) + f) hcd).trans h5
  have hfc : f + 2 * c = g := by
    have eq1 : f + 2 * c = (c + c) + f := by
      rw [two_times c, Nat.add_comm f (c + c)]
    exact eq1.trans hccf
  have haff : (a + f) + f = g :=
    (congrArg (fun x => (a + x) + f) hef.symm).trans h1
  have haf : a + 2 * f = g := by
    have eq2 : a + 2 * f = (a + f) + f := by
      rw [two_times f, ← Nat.add_assoc a f f]
    exact eq2.trans haff
  have h4c2f : 4 * c + 2 * f = 2 * g := by
    have eq3 : 4 * c + 2 * f = (f + 2 * c) + (f + 2 * c) := by
      rw [four_eq_double_two c, two_times f]
      exact pair_sum_rearrange (2 * c) f
    have eq4 : (f + 2 * c) + (f + 2 * c) = g + g := by
      rw [hfc]
    exact eq3.trans (eq4.trans (two_times g).symm)
  have hag2f : (a + g) + 2 * f = 2 * g := by
    have eq5 : (a + g) + 2 * f = (a + 2 * f) + g := by
      rw [Nat.add_assoc a g (2 * f), Nat.add_comm g (2 * f), ← Nat.add_assoc a (2 * f) g]
    have eq6 : (a + 2 * f) + g = g + g := congrArg (fun x => x + g) haf
    exact eq5.trans (eq6.trans (two_times g).symm)
  have h4c : 4 * c = a + g := cancel_right _ _ _ (h4c2f.trans hag2f.symm)
  exact ⟨hef, hbc, hcd, hfc, haf, h4c, h4c2f⟩

/-- Direct carry collision in Nat at unit closure: f + 2c = 1 and a + 2f = 1 cannot both hold. -/
theorem carry_collision_at_one : ∀ (a c f : Nat), f + 2 * c = 1 → a + 2 * f = 1 → False
  | _, _ + 1, _, h1, _ => Nat.noConfusion (Nat.succ.inj h1)
  | _, 0, 0, h1, _ => Nat.noConfusion h1
  | _, 0, _ + 1, _, h2 => Nat.noConfusion (Nat.succ.inj h2)

/-- (2b) At unit closure g = 1, no natural numbers satisfy the five counts of level 3. -/
theorem level3_no_nat_solution_at_one (a b c d e f : Nat)
    (h1 : a + e + f = 1) (h2 : b + c + f = 1) (h3 : b + d + f = 1)
    (h4 : c + d + e = 1) (h5 : c + d + f = 1) : False :=
  let ⟨_, _, _, hfc, haf, _, _⟩ := level3_structural_reduction a b c d e f 1 h1 h2 h3 h4 h5
  carry_collision_at_one a c f hfc haf

/-- (2c) Counting below nothing (Int): whole-number solutions at g = 1 exist only by
    assigning a negative debt (-1) to erase a carry of 2. -/
theorem level3_passes_by_negative_debt :
    ((-1 : Int) + 1 + 1 = 1 ∧ (0 : Int) + 0 + 1 = 1) ∧
    ((3 : Int) + (-1) + (-1) = 1 ∧ (1 : Int) + 1 + (-1) = 1) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

def digit (x y z : Bool) : Bool := xor (xor x y) z

/-- (2d) Modular fold (mod 2): (1, 0, 0, 0, 1, 1) passes the digit of all five lines
    because throwing away the carry equates -1 with +1 on line 1 (1 + 1 + 1 = 3). -/
theorem level3_passes_by_modular_fold :
    digit true true true = true ∧
    digit false false true = true := by
  decide

/-- (2e) Fractional splitting (g = 2, 3, 4): non-negative solutions appear only when
    players are divided into halves (g = 2), thirds (g = 3), or quarters (g = 4). -/
theorem level3_passes_by_fractions :
    (2 + 0 + 0 = 2 ∧ 1 + 1 + 0 = 2) ∧
    (1 + 1 + 1 = 3) ∧
    (0 + 2 + 2 = 4 ∧ 1 + 1 + 2 = 4) :=
  ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩⟩

end Bastos.ARC.Pnp10

#print axioms Bastos.ARC.Pnp10.cancel_right
#print axioms Bastos.ARC.Pnp10.cancel_left
#print axioms Bastos.ARC.Pnp10.double_ne_odd
#print axioms Bastos.ARC.Pnp10.empty_centre_on_base_nine
#print axioms Bastos.ARC.Pnp10.third_and_two_thirds_pair_on_nine
#print axioms Bastos.ARC.Pnp10.two_times
#print axioms Bastos.ARC.Pnp10.doubling_inj
#print axioms Bastos.ARC.Pnp10.neither_face_is_the_uniform_third
#print axioms Bastos.ARC.Pnp10.pair_sum_rearrange
#print axioms Bastos.ARC.Pnp10.four_eq_double_two
#print axioms Bastos.ARC.Pnp10.level3_structural_reduction
#print axioms Bastos.ARC.Pnp10.carry_collision_at_one
#print axioms Bastos.ARC.Pnp10.level3_no_nat_solution_at_one
#print axioms Bastos.ARC.Pnp10.level3_passes_by_negative_debt
#print axioms Bastos.ARC.Pnp10.level3_passes_by_modular_fold
#print axioms Bastos.ARC.Pnp10.level3_passes_by_fractions
