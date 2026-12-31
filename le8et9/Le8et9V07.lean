/-
  Le 8 et le 9, v0.7 — Filipe Bastos, corpus ARC, CC BY 4.0
  Lean 4, sans Mathlib, sans sorry. Tout par `decide`.
-/
namespace Bastos.ARC.Le8et9V07

/-- Un pas de Fibonacci modulo 9. -/
def step (p : Nat × Nat) : Nat × Nat := (p.2, (p.1 + p.2) % 9)

def iter : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => iter n (step p)

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fibonacci_turns_in_24 :
    iter 24 (0, 1) = (0, 1) ∧
    (List.range 23).all (fun k => iter (k + 1) (0, 1) != (0, 1)) = true := by decide

theorem the_24th_and_its_ranks :
    fib 24 = 46368 ∧ 46368 = 9 * 5152 ∧
    7 * 46368 = 324576 ∧ 2 * 324576 = 648000 + 1152 ∧
    4 * 46368 + 1152 = 432 * 432 ∧
    216 = 9 * 24 ∧ 648 = 3 * 216 ∧ 1296 = 6 * 216 := by decide

#print axioms fibonacci_turns_in_24
#print axioms the_24th_and_its_ranks
end Bastos.ARC.Le8et9V07
