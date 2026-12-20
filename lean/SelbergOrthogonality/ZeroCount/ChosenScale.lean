module

public import SelbergOrthogonality.ZeroCount.Law
public import SelbergOrthogonality.RadialEuler.Heights

@[expose] public section

noncomputable section

open Filter Topology Set
open Selberg.RadialEuler

namespace Selberg.ZeroCount

def groupZeros (F : ℂ → ℂ) (c δ : ℝ) (k : ℕ) (i : Fin 2) : Set ℂ :=
  {ρ : ℂ | F ρ = 0 ∧ analyticOrderAt F ρ = 1 ∧ |ρ.re - c| ≤ δ ∧
    groupLow k i - 1 ≤ ρ.im ∧ ρ.im ≤ groupHigh k i + 1}

theorem simpleNear_finite' {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hnot : ∃ z : ℂ, F z ≠ 0)
    (c δ T : ℝ) : (simpleNear F c δ T).Finite := by
  refine (zeros_finite hF hnot (|c| + |δ| + |T| + |2 * T|)).subset ?_
  rintro ρ ⟨h0, -, h1, h2, h3⟩
  refine ⟨h0, (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_⟩
  have e1 : |ρ.re| ≤ |c| + |δ| := by
    have := abs_sub_abs_le_abs_sub ρ.re c
    linarith [le_abs_self δ]
  have e2 : |ρ.im| ≤ |T| + |2 * T| :=
    abs_le.mpr ⟨by linarith [neg_abs_le T, abs_nonneg (2 * T)],
      by linarith [le_abs_self (2 * T), abs_nonneg T]⟩
  linarith

theorem groupZeros_subset {F : ℂ → ℂ} {c δ T : ℝ} {k : ℕ} {i : Fin 2}
    (hlo : T ≤ groupLow k i - 1) (hhi : groupHigh k i + 1 ≤ 2 * T) :
    groupZeros F c δ k i ⊆ simpleNear F c δ T := by
  rintro ρ ⟨h0, h1, h2, h3, h4⟩
  exact ⟨h0, h1, h2, by linarith, by linarith⟩

theorem chosen_of_scales {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hnot : ∃ z : ℂ, F z ≠ 0) {d : ℝ}
    (h : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ i : Fin 2,
      (2 : ℝ) ^ ((γ - δ / 2) * k) ≤ ((groupZeros F (1 - γ / d) δ k i).ncard : ℝ)) :
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop,
      T ^ (γ - δ) ≤ ((simpleNear F (1 - γ / d) δ T).ncard : ℝ) := by
  intro γ hγ0 hγ1 δ hδ
  have hK : Tendsto (fun T : ℝ => ⌊Real.logb 2 T⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop one_lt_two)
  have hev := hK.eventually ((h γ hγ0 hγ1 δ hδ).and
    ((eventually_ge_atTop ⌈2 / δ⌉₊).and (eventually_ge_atTop 3)))
  filter_upwards [hev, hK.eventually ((h γ hγ0 hγ1 δ hδ).comap (· + 1) |>.filter_mono
    (tendsto_add_atTop_nat 1).le_comap), eventually_ge_atTop (1 : ℝ)] with T hT hT' hT1
  obtain ⟨hk, hkδ, hk3⟩ := hT
  set k := ⌊Real.logb 2 T⌋₊ with hkdef
  have hT0 : 0 < T := by linarith
  set L := Real.logb 2 T with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two hT1
  have hkL : (k : ℝ) ≤ L := Nat.floor_le hL0
  have hLk : L < k + 1 := Nat.lt_floor_add_one L
  have h2k : (2 : ℝ) ^ k ≤ T := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two hT0).mp hkL
  have h2k' : T < 2 * 2 ^ k := by
    have := (Real.logb_lt_iff_lt_rpow one_lt_two hT0).mp hLk
    rwa [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_comm] at this
  have h8 : (8 : ℝ) ≤ 2 ^ k := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk3
  have hkδ' : 2 / δ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hkδ)
  have hkδ'' : 2 ≤ δ * k := by rwa [div_le_iff₀ hδ, mul_comm] at hkδ'
  have hTpow : T ^ (γ - δ) = (2 : ℝ) ^ ((γ - δ) * L) := by
    conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hT0]
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  have hfin := simpleNear_finite' hF hnot (1 - γ / d) δ T
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hR := scaleR_pos k
  by_cases hcase : T ≤ 3 / 2 * 2 ^ k
  · have hsub : groupZeros F (1 - γ / d) δ k 1 ⊆ simpleNear F (1 - γ / d) δ T := by
      apply groupZeros_subset
      · simp only [groupLow, scaleR]; norm_num; linarith
      · simp only [groupHigh, scaleR]; norm_num; linarith
    refine le_trans ?_ (show ((groupZeros F (1 - γ / d) δ k 1).ncard : ℝ) ≤ _ by
      exact_mod_cast Set.ncard_le_ncard hsub hfin)
    refine le_trans ?_ (hk 1)
    rw [hTpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    by_cases hs : 0 ≤ γ - δ
    · nlinarith
    · nlinarith
  · push Not at hcase
    have hsub : groupZeros F (1 - γ / d) δ (k + 1) 0 ⊆ simpleNear F (1 - γ / d) δ T := by
      apply groupZeros_subset
      · simp only [groupLow, scaleR, pow_succ]; norm_num; linarith
      · simp only [groupHigh, scaleR, pow_succ]; norm_num; linarith
    refine le_trans ?_ (show ((groupZeros F (1 - γ / d) δ (k + 1) 0).ncard : ℝ) ≤ _ by
      exact_mod_cast Set.ncard_le_ncard hsub hfin)
    refine le_trans ?_ (hT' 0)
    rw [hTpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    by_cases hs : 0 ≤ γ - δ
    · nlinarith
    · nlinarith

end Selberg.ZeroCount
