module

public import Mathlib

@[expose] public section

open Asymptotics Filter

theorem le_apply_zero {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α] {a : α}
    {f : ℝ → α} (le : ∀ ε > 0, a ≤ f ε) (hf : Continuous f := by fun_prop) : a ≤ f 0 :=
  ge_of_tendsto hf.continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi 0) le)

theorem Real.eventually_mul_log_le_self (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x := by
  filter_upwards [(isLittleO_log_id_atTop.const_mul_left C).eventuallyLE,
    eventually_ge_atTop 0] with x le nonneg
  exact (le_abs_self _).trans (le.trans_eq (abs_of_nonneg nonneg))

section

variable {ι : Type*} {l : Filter ι} {r e : ι → ℝ} {a b c : ℝ} (hr : Tendsto r l atTop)
include hr

theorem le_of_frequently_mul_le_add_of_isLittleO (he : e =o[l] r)
    (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) : a ≤ b := by
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)

theorem le_of_frequently_mul_le_add (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h

end

theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add tendsto_natCast_atTop_atTop (.of_forall h)

theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  have shift : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have error : (fun x => a - b + c + d * Real.log x) =o[atTop] id :=
    (isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left d)
  refine le_of_frequently_mul_le_add_of_isLittleO shift (error.comp_tendsto shift)
    (h.mono fun n le => ?_)
  simp only [Function.comp]
  linarith

theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  choose j lower upper using fun k => exists_nat_pow_near (Nat.one_le_pow k M hM) hN
  have log_ge (k : ℕ) : j k * Real.log N ≤ k * Real.log M := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (lower k))
  have log_le (k : ℕ) : k * Real.log M ≤ (j k + 1) * Real.log N := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (upper k).le)
  have value_le (k : ℕ) : k * a ≤ (j k + 1) * b := mod_cast le k _ (upper k).le
  apply le_antisymm <;> refine le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => ?_
  · linear_combination Real.log N * value_le k + b * log_ge k
  · linear_combination Real.log N * ge _ k (lower k) + b * log_le k

open NNReal in

theorem Real.eq_mul_of_superadditive {g : ℝ≥0 → ℝ} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t))
    (scaling : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v) (v : ℝ≥0) : g v = v * g 1 := by
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    refine le_of_frequently_mul_le_add (c := g d) (tendsto_coe_atTop.2 tendsto_id)
      (scaling.mono fun r scale => show r * (a * g d) ≤ r * g (a * d) + g d from ?_)
    let n := ⌊r * a⌋₊
    obtain ⟨u, eq⟩ : ∃ u, r * a = n + u := exists_add_of_le (Nat.floor_le zero_le)
    have lt : (r * a : ℝ) < n + 1 := mod_cast Nat.lt_floor_add_one (r * a)
    have fits : n * g d ≤ r * g (a * d) := by grw [← scale, ← mul_assoc, eq, add_mul, ← multiples]
    have near : r * a * g d ≤ (n + 1) * g d := mul_le_mul_of_nonneg_right lt.le (nonneg d)
    linear_combination near + fits
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v

theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d)
    ((eventually_gt_atTop 0).frequently.mono fun n pos => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n pos)

theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)

theorem Real.le_mul_exp_of_forall_lt_exp {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, b < exp x → a ≤ exp (c + x)) : a ≤ b * exp c :=
  (div_le_iff₀ (exp_pos c)).1 <| le_of_forall_lt_exp hb fun x lt => by
    simpa [div_le_iff₀' (exp_pos c), exp_add] using h x lt
