module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Selberg.Induction.ArchInduced

def RadialBoundaryEstimate (m : ℕ) (a b : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : ℕ → ℝ → ℂ) (M : ℝ), 0 ≤ M →
    ContinuousOn (F 0) (Icc (1 / 2 : ℝ) 1) →
    (∀ j : ℕ, j ≤ m → ∀ r ∈ Ico (1 / 2 : ℝ) 1,
      HasDerivAt (F j) ((a * F j r + b * F (j + 1) r) / (r : ℂ)) r) →
    (∀ j : ℕ, j ≤ m + 1 → ∀ r ∈ Ico (1 / 2 : ℝ) 1,
      ‖F j r‖ ≤ M / (1 - r) ^ m) →
    ‖F 0 1‖ ≤ C * M

theorem radialBoundaryEstimate (m : ℕ) (a b : ℂ) : RadialBoundaryEstimate m a b := by
  let A : ℝ := Real.exp ‖a‖
  let B : ℝ := 2 * ‖b‖
  let C₀ : ℝ := A * (2 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), B ^ j
  let C₁ : ℝ := A * B ^ (m + 1)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ B := by positivity
  have hC₀ : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg hA (by positivity)) (Finset.sum_nonneg fun j _ => pow_nonneg hB j)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hA (pow_nonneg hB _)
  refine ⟨C₀ + C₁ + 1, by linarith, ?_⟩
  intro F M hM hFcont hFder hFbound
  have hbound : ∀ r ∈ Ico (1 / 2 : ℝ) 1, ‖F 0 r‖ ≤ (C₀ + C₁) * M := by
    intro r hr
    let d : ℝ → ℂ := fun x => (Real.log r - Real.log x : ℝ)
    let E : ℝ → ℂ := fun x => Complex.exp (a * d x)
    let W : ℕ → ℝ → ℂ := fun j x => (b * d x) ^ j / (j.factorial : ℂ)
    let G : ℝ → ℂ := fun x => ∑ j ∈ Finset.range (m + 1), W j x * (E x * F j x)
    have hrpos : 0 < r := by linarith [hr.1]
    have hdelta (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) r) :
        0 ≤ Real.log r - Real.log x ∧ Real.log r - Real.log x ≤ 2 * (1 - x) := by
      have hxpos : 0 < x := by linarith [hx.1]
      have hxr : x ≤ r := hx.2
      refine ⟨sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hxpos hrpos hxr), ?_⟩
      rw [← Real.log_div hrpos.ne' hxpos.ne']
      calc Real.log (r / x) ≤ r / x - 1 := Real.log_le_sub_one_of_pos (div_pos hrpos hxpos)
        _ = (r - x) / x := by rw [sub_div, div_self hxpos.ne']
        _ ≤ 2 * (1 - x) := by
          apply (div_le_iff₀ hxpos).mpr
          have hp := mul_nonneg (show 0 ≤ 1 - x by linarith [hr.2]) (show 0 ≤ 2 * x - 1 by linarith [hx.1])
          nlinarith [hr.2]
    have hEbound (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) r) : ‖E x‖ ≤ A := by
      have hd := hdelta x hx
      rw [show E x = Complex.exp (a * d x) from rfl, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (a * d x).re ≤ ‖a * d x‖ := Complex.re_le_norm _
        _ = ‖a‖ * (Real.log r - Real.log x) := by
          rw [norm_mul, show d x = ((Real.log r - Real.log x : ℝ) : ℂ) from rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
        _ ≤ ‖a‖ := by
          simpa using mul_le_mul_of_nonneg_left (show Real.log r - Real.log x ≤ 1 by linarith [hd.2, hx.1])
            (norm_nonneg a)
    have hWbound (j : ℕ) (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) r) :
        ‖W j x‖ ≤ B ^ j * (1 - x) ^ j := by
      have hd := hdelta x hx
      have hw : ‖b * d x‖ ≤ B * (1 - x) := by
        rw [norm_mul, show d x = ((Real.log r - Real.log x : ℝ) : ℂ) from rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
        exact (mul_le_mul_of_nonneg_left hd.2 (norm_nonneg b)).trans_eq (by dsimp [B]; ring)
      have hj : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [show W j x = (b * d x) ^ j / (j.factorial : ℂ) from rfl, norm_div, norm_pow, Complex.norm_natCast]
      calc ‖b * d x‖ ^ j / (j.factorial : ℝ) ≤ ‖b * d x‖ ^ j :=
          div_le_self (pow_nonneg (norm_nonneg _) _) hj
        _ ≤ (B * (1 - x)) ^ j := pow_le_pow_left₀ (norm_nonneg _) hw _
        _ = B ^ j * (1 - x) ^ j := mul_pow _ _ _
    have hGder (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) r) :
        HasDerivAt G (W m x * (b / (x : ℂ)) * (E x * F (m + 1) x)) x := by
      have hxpos : 0 < x := by linarith [hx.1]
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      have hx' : x ∈ Ico (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt hr.2⟩
      have hd : HasDerivAt d (-(x : ℂ)⁻¹) x := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_inv] using
          (((Real.hasDerivAt_log hxpos.ne').const_sub (Real.log r)).ofReal_comp)
      have he : HasDerivAt E (-(a / (x : ℂ)) * E x) x := by
        convert (hd.const_mul a).cexp using 1
        simp only [E, div_eq_mul_inv, mul_neg, neg_mul]
        ring
      have hef (j : ℕ) (hj : j ≤ m) :
          HasDerivAt (fun y => E y * F j y) ((b / (x : ℂ)) * (E x * F (j + 1) x)) x := by
        convert he.mul (hFder j hj x hx') using 1
        simp only [div_eq_mul_inv]
        ring
      have hw (j : ℕ) : HasDerivAt (W (j + 1)) (-(b / (x : ℂ)) * W j x) x := by
        convert ((hd.const_mul b).pow (j + 1)).div_const ((j + 1).factorial : ℂ) using 1
        simp only [W, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
        have hs : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        field_simp
      have hsum (k : ℕ) (hk : k ≤ m) :
          HasDerivAt (fun y => ∑ j ∈ Finset.range (k + 1), W j y * (E y * F j y))
            (W k x * (b / (x : ℂ)) * (E x * F (k + 1) x)) x := by
        induction k with
        | zero => simpa [W] using hef 0 (Nat.zero_le _)
        | succ k ih =>
          simp_rw [Finset.sum_range_succ (n := k + 1)]
          convert (ih (Nat.le_of_succ_le hk)).add ((hw k).mul (hef (k + 1) hk)) using 1
          ring
      exact hsum m le_rfl
    have hGder_bound (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) r) :
        ‖W m x * (b / (x : ℂ)) * (E x * F (m + 1) x)‖ ≤ C₁ * M := by
      have hx' : x ∈ Ico (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt hr.2⟩
      have hxpos : 0 < x := by linarith [hx.1]
      have hxpow : 0 < (1 - x) ^ m := pow_pos (sub_pos.mpr hx'.2) _
      have hbdiv : ‖b / (x : ℂ)‖ ≤ B := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
        apply (div_le_iff₀ hxpos).mpr
        dsimp [B]
        nlinarith [mul_nonneg (norm_nonneg b) (show 0 ≤ 2 * x - 1 by linarith [hx.1])]
      calc ‖W m x * (b / (x : ℂ)) * (E x * F (m + 1) x)‖
          ≤ (B ^ m * (1 - x) ^ m * B) * (A * (M / (1 - x) ^ m)) := by
            simp only [norm_mul]
            exact mul_le_mul (mul_le_mul (hWbound m x hx) hbdiv (norm_nonneg _)
                (mul_nonneg (pow_nonneg hB _) hxpow.le))
              (mul_le_mul (hEbound x hx) (hFbound _ le_rfl x hx') (norm_nonneg _) hA)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (mul_nonneg (pow_nonneg hB _) hxpow.le) hB)
        _ = C₁ * M := by dsimp [C₁]; rw [pow_succ]; field_simp
    have hleft : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) r := ⟨le_rfl, hr.1⟩
    have hright : r ∈ Icc (1 / 2 : ℝ) r := ⟨hr.1, le_rfl⟩
    have hGleft : ‖G (1 / 2)‖ ≤ C₀ * M := by
      unfold G
      refine (norm_sum_le _ _).trans ?_
      have hcut : (1 / 2 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      calc ∑ j ∈ Finset.range (m + 1), ‖W j (1 / 2) * (E (1 / 2) * F j (1 / 2))‖
          ≤ ∑ j ∈ Finset.range (m + 1), B ^ j * (A * ((2 : ℝ) ^ m * M)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' : j ≤ m + 1 := (Finset.mem_range.mp hj).le
            have hw := (hWbound j _ hleft).trans
              (mul_le_of_le_one_right (pow_nonneg hB _) (pow_le_one₀ (by norm_num) (by norm_num)))
            have hf : ‖F j (1 / 2)‖ ≤ (2 : ℝ) ^ m * M := by
              refine (hFbound j hj' _ hcut).trans_eq ?_
              rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, inv_pow, div_inv_eq_mul, mul_comm]
            rw [norm_mul, norm_mul]
            exact mul_le_mul hw (mul_le_mul (hEbound _ hleft) hf (norm_nonneg _) hA)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hB _)
        _ = C₀ * M := by rw [← Finset.sum_mul]; dsimp [C₀]; ring
    have hGr : G r = F 0 r := by
      unfold G
      rw [Finset.sum_eq_single 0]
      · simp [d, E, W]
      · intro j _ hj
        simp [d, E, W, zero_pow (by exact hj)]
      · simp
    have hmv := (convex_Icc (1 / 2 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (fun x hx => (hGder x hx).hasDerivWithinAt) hGder_bound hleft hright
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at hmv
    calc ‖F 0 r‖ = ‖G r - G (1 / 2) + G (1 / 2)‖ := by rw [sub_add_cancel, hGr]
      _ ≤ ‖G r - G (1 / 2)‖ + ‖G (1 / 2)‖ := norm_add_le _ _
      _ ≤ (C₁ * M) * (r - 1 / 2) + C₀ * M := add_le_add hmv hGleft
      _ ≤ (C₀ + C₁) * M := by
        have ht := mul_le_mul_of_nonneg_left (show r - 1 / 2 ≤ 1 by linarith [hr.2]) (mul_nonneg hC₁ hM)
        linarith
  have hcont : ContinuousWithinAt (F 0) (Ico (1 / 2 : ℝ) 1) 1 :=
    (hFcont 1 ⟨by norm_num, le_rfl⟩).mono Ico_subset_Icc_self
  have hpos : (1 / 2 : ℝ) < 1 := by norm_num
  have : (𝓝[Ico (1 / 2 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hpos]
    exact nhdsLT_neBot_of_exists_lt ⟨1 / 2, hpos⟩
  have hmem : Ico (1 / 2 : ℝ) 1 ∈ 𝓝[Ico (1 / 2 : ℝ) 1] (1 : ℝ) := self_mem_nhdsWithin
  have hb := le_of_tendsto hcont.tendsto.norm (Filter.mem_of_superset hmem fun r hr => hbound r hr)
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) hM)

end Selberg.Induction.ArchInduced
