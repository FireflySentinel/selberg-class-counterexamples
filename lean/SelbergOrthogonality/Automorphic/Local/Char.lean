module

public import SelbergDefinitions.Automorphic.Local.Char
public import SelbergOrthogonality.Automorphic.Local.Basic

@[expose] public section

noncomputable section

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime]

theorem p_pow_ne_zero (k : ℕ) : (p : ℚ_[p]) ^ k ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem norm_p_pow' (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) := by
  rw [norm_pow, Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]

theorem exists_frac (x : ℚ_[p]) : ∃ r, IsFrac x r := by
  have hp1 := one_lt_p (p := p)
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hk : ‖x * (p : ℚ_[p]) ^ N‖ ≤ 1 := by
    rw [norm_mul, norm_p_pow', zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      div_le_one (pow_pos (by linarith) _)]
    refine le_trans hN.le ?_
    exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  set y : ℤ_[p] := ⟨x * (p : ℚ_[p]) ^ N, hk⟩
  refine ⟨(((PadicInt.appr y N : ℕ) : ℤ), N), ?_⟩
  have hn := (PadicInt.norm_le_pow_iff_mem_span_pow _ N).mpr (PadicInt.appr_spec N y)
  rw [PadicInt.norm_def, PadicInt.coe_sub] at hn
  have e : x - (((PadicInt.appr y N : ℕ) : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ N =
      ((y : ℚ_[p]) - ((PadicInt.appr y N : ℕ) : ℤ_[p])) / (p : ℚ_[p]) ^ N := by
    have hy : (y : ℚ_[p]) = x * (p : ℚ_[p]) ^ N := rfl
    rw [hy, sub_div, mul_div_assoc, div_self (p_pow_ne_zero N), mul_one]
    push_cast
    rfl
  rw [IsFrac, e, norm_div, norm_p_pow', div_le_one (bnd_pos _)]
  exact hn

theorem frac_int {a b : ℤ} {k l : ℕ}
    (h : ‖(a : ℚ_[p]) / (p : ℚ_[p]) ^ k - (b : ℚ_[p]) / (p : ℚ_[p]) ^ l‖ ≤ 1) :
    ∃ m : ℤ, (a : ℝ) / (p : ℝ) ^ k - (b : ℝ) / (p : ℝ) ^ l = m := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set c : ℤ := a * (p : ℤ) ^ l - b * (p : ℤ) ^ k
  have ec : (a : ℚ_[p]) / (p : ℚ_[p]) ^ k - (b : ℚ_[p]) / (p : ℚ_[p]) ^ l =
      (c : ℚ_[p]) / (p : ℚ_[p]) ^ (k + l) := by
    rw [div_sub_div _ _ (p_pow_ne_zero k) (p_pow_ne_zero l), pow_add]
    push_cast [c]; ring
  rw [ec, norm_div, norm_p_pow', div_le_one (bnd_pos _)] at h
  obtain ⟨m, hm⟩ := (Padic.norm_int_le_pow_iff_dvd c (k + l)).mp h
  refine ⟨m, ?_⟩
  have ec' : (a : ℝ) / (p : ℝ) ^ k - (b : ℝ) / (p : ℝ) ^ l = (c : ℝ) / (p : ℝ) ^ (k + l) := by
    rw [div_sub_div _ _ (pow_ne_zero _ hp0) (pow_ne_zero _ hp0), pow_add]
    push_cast [c]; ring
  rw [ec', hm]
  push_cast
  field_simp

theorem fracExp_eq {x : ℚ_[p]} {r r' : ℤ × ℕ} (h : IsFrac x r) (h' : IsFrac x r') :
    fracExp (p := p) r = fracExp (p := p) r' := by
  have hd : ‖(r'.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r'.2 - (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2‖ ≤ 1 := by
    have := Padic.nonarchimedean (x - (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2)
      (-(x - (r'.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r'.2))
    rw [norm_neg] at this
    refine le_trans (le_of_eq ?_) (this.trans (max_le h h'))
    congr 1; ring
  obtain ⟨m, hm⟩ := frac_int hd
  rw [fracExp, fracExp, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-m, ?_⟩
  rw [show ((r'.1 : ℝ) / (p : ℝ) ^ r'.2 : ℝ) = (r.1 : ℝ) / (p : ℝ) ^ r.2 + m by linarith]
  push_cast; ring

def stdChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ where
  toFun x := fracExp (p := p) (Classical.epsilon (IsFrac x))
  map_zero_eq_one' := by
    have h0 : IsFrac (0 : ℚ_[p]) (0, 0) := by simp [IsFrac]
    rw [fracExp_eq (Classical.epsilon_spec (exists_frac 0)) h0, fracExp]
    simp
  map_add_eq_mul' x y := by
    set r := Classical.epsilon (IsFrac x)
    set r' := Classical.epsilon (IsFrac y)
    have hr : IsFrac x r := Classical.epsilon_spec (exists_frac x)
    have hr' : IsFrac y r' := Classical.epsilon_spec (exists_frac y)
    have hs : IsFrac (x + y) (r.1 * (p : ℤ) ^ r'.2 + r'.1 * (p : ℤ) ^ r.2, r.2 + r'.2) := by
      have e : x + y - (((r.1 * (p : ℤ) ^ r'.2 + r'.1 * (p : ℤ) ^ r.2 : ℤ) : ℚ_[p]) /
          (p : ℚ_[p]) ^ (r.2 + r'.2)) = (x - (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2) +
            (y - (r'.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r'.2) := by
        rw [pow_add]; push_cast
        field_simp [p_pow_ne_zero (p := p) r.2, p_pow_ne_zero (p := p) r'.2]
        ring
      rw [IsFrac, e]
      exact (Padic.nonarchimedean _ _).trans (max_le hr hr')
    change fracExp (Classical.epsilon (IsFrac (x + y))) = fracExp r * fracExp r'
    rw [fracExp_eq (Classical.epsilon_spec (exists_frac (x + y))) hs, fracExp, fracExp, fracExp,
      ← Complex.exp_add]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    congr 1
    push_cast
    field_simp
    ring

theorem stdChar_apply {x : ℚ_[p]} {r : ℤ × ℕ} (h : IsFrac x r) :
    stdChar p x = fracExp (p := p) r :=
  fracExp_eq (Classical.epsilon_spec (exists_frac x)) h

theorem stdChar_std : StdChar (stdChar p) := by
  intro x
  obtain ⟨r, hr⟩ := exists_frac x
  rw [stdChar_apply hr]
  constructor
  · intro h1
    rw [fracExp, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hm' : ((r.1 : ℝ) / (p : ℝ) ^ r.2 : ℝ) = (m : ℝ) := by
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have := mul_left_cancel₀ h2 (hm.trans (mul_comm _ _))
      exact_mod_cast this
    have hq : (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2 = (m : ℚ_[p]) := by
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have : (r.1 : ℝ) = (m : ℝ) * (p : ℝ) ^ r.2 := by
        field_simp at hm'; linarith
      have hz : r.1 = m * (p : ℤ) ^ r.2 := by exact_mod_cast this
      rw [hz]; push_cast
      field_simp [p_pow_ne_zero (p := p) r.2]
    have := Padic.nonarchimedean (x - (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2) (m : ℚ_[p])
    rw [hq, sub_add_cancel] at this
    exact this.trans (max_le (hq ▸ hr) (Padic.norm_int_le_one m))
  · intro hx
    have h0 : IsFrac x (0, 0) := by simpa [IsFrac] using hx
    rw [fracExp_eq hr h0, fracExp]; simp

end Selberg.Automorphic.Local
