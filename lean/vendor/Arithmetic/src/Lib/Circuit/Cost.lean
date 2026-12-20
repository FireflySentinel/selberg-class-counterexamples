module

public import Mathlib

@[expose] public section

namespace Cost
variable {a b i j : ℕ}

theorem le_two_pow_of_exponent_le (h : a ≤ 2 ^ i) (e : i ≤ j) : a ≤ 2 ^ j :=
  h.trans (Nat.pow_le_pow_right two_pos e)

theorem add_le_two_pow_max_add_one (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) :
    a + b ≤ 2 ^ (max i j + 1) := by
  grw [le_two_pow_of_exponent_le h (le_max_left i j),
    le_two_pow_of_exponent_le h' (le_max_right i j), pow_succ, mul_two]

theorem log_mul (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) : a * b ≤ 2 ^ (i + j) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add ..).symm

theorem log_pow (h : a ≤ 2 ^ i) : a ^ j ≤ 2 ^ (i * j) :=
  (Nat.pow_le_pow_left h j).trans_eq (pow_mul ..).symm

syntax "log_step" : tactic
macro_rules | `(tactic| log_step) => `(tactic| with_reducible first
  | exact le_rfl | assumption
  | (apply add_le_two_pow_max_add_one; log_step; log_step)
  | (apply log_mul; log_step; log_step)
  | (apply log_pow; log_step)
  | exact Nat.lt_two_pow_self.le)

macro "log_bound" : tactic => `(tactic| (
  try simp only [← pow_add, ← pow_mul, one_mul, mul_one]
  with_reducible apply le_two_pow_of_exponent_le
  log_step
  lia))

end Cost
