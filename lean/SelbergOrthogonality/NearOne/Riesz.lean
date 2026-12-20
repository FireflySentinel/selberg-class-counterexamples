module

public import PrimeNumberTheoremAnd.PerronFormula
public import Mathlib.NumberTheory.LSeries.Basic

@[expose] public section

noncomputable section

open Complex Set Filter Topology MeasureTheory LSeries

namespace Selberg.NearOne

theorem vertical_perron_one {σ : ℝ} (hσ : 0 < σ) : VerticalIntegral (Perron.f 1) σ = 0 := by
  have hcont : ContinuousAt (fun y : ℝ => ∫ t : ℝ, Perron.f y (σ + t * I)) 1 := by
    refine continuousAt_of_dominated (bound := fun t => 2 ^ σ * ‖Perron.f 1 (σ + t * I)‖) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
        with y hy
      exact (Perron.isIntegrable (by linarith [hy.1]) hσ.ne' (by linarith)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
        with y hy
      refine Eventually.of_forall fun t => ?_
      have e : Perron.f y (σ + t * I) = (y : ℂ) ^ ((σ : ℂ) + t * I) * Perron.f 1 (σ + t * I) := by
        simp [Perron.f, div_eq_mul_inv]
      rw [e, norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      gcongr
      · linarith [hy.1]
      · exact hy.2.le
    · exact ((Perron.isIntegrable one_pos hσ.ne' (by linarith)).norm).const_mul _
    · refine Eventually.of_forall fun t => ?_
      simp only [Perron.f]
      exact (continuousAt_ofReal_cpow_const 1 _ (Or.inr one_ne_zero)).div_const _
  have hzero : ∀ y ∈ Ioo (1 / 2 : ℝ) 1, ∫ t : ℝ, Perron.f y (σ + t * I) = 0 := by
    intro y hy
    have h := Perron.formulaLtOne (by linarith [hy.1]) hy.2 hσ
    simp only [VerticalIntegral, smul_eq_mul, mul_eq_zero, I_ne_zero, false_or] at h
    exact h
  have hlim : Tendsto (fun y : ℝ => ∫ t : ℝ, Perron.f y (σ + t * I)) (𝓝[<] 1)
      (𝓝 (∫ t : ℝ, Perron.f 1 (σ + t * I))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun y : ℝ => ∫ t : ℝ, Perron.f y (σ + t * I)) =ᶠ[𝓝[<] 1] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy using hzero y hy
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  simp only [VerticalIntegral, this, smul_zero]

theorem riesz_kernel {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    VerticalIntegral' (fun s => (x : ℂ) ^ s / (s * (s + 1))) σ = ((max 0 (1 - 1 / x) : ℝ) : ℂ) := by
  rcases lt_trichotomy x 1 with h | h | h
  · have h0 : max 0 (1 - 1 / x) = 0 := max_eq_left (by
      have : 1 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
      linarith)
    rw [h0]
    simp only [VerticalIntegral']
    rw [show (fun s : ℂ => (x : ℂ) ^ s / (s * (s + 1))) = Perron.f x from rfl,
      Perron.formulaLtOne hx h hσ]
    simp
  · subst h
    simp only [VerticalIntegral']
    rw [show (fun s : ℂ => ((1 : ℝ) : ℂ) ^ s / (s * (s + 1))) = Perron.f 1 from rfl,
      vertical_perron_one hσ]
    simp
  · have h0 : max 0 (1 - 1 / x) = 1 - 1 / x := max_eq_right (by
      have : 1 / x < 1 := by rw [div_lt_iff₀ hx]; linarith
      linarith)
    rw [h0, Perron.formulaGtOne h hσ]
    push_cast
    ring

def rieszSum (c : ℕ → ℂ) (X : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, c n * ((X : ℂ) - n)

theorem term_mul_riesz {c : ℕ → ℂ} {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    term c s n * (X : ℂ) ^ (s + 1) / (s * (s + 1)) = c n * X * Perron.f (X / n) s := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [term_of_ne_zero hn, ← Perron.f_mul_eq_f hX hn' s, cpow_add _ _ (by exact_mod_cast hX.ne'),
    cpow_one, Complex.cpow_neg]
  simp only [Perron.f]
  push_cast
  field_simp

theorem perron_riesz {c : ℕ → ℂ} (hc : LSeriesSummable c 2) {X : ℝ} (hX : 0 < X) :
    VerticalIntegral' (fun s => LSeries c s * (X : ℂ) ^ (s + 1) / (s * (s + 1))) 2 =
      rieszSum c X := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℂ, ∀ n t, F n t = term c (((2 : ℝ) : ℂ) + t * I) n *
      (X : ℂ) ^ ((((2 : ℝ) : ℂ) + t * I) + 1) /
        ((((2 : ℝ) : ℂ) + t * I) * ((((2 : ℝ) : ℂ) + t * I) + 1)) := ⟨_, fun _ _ => rfl⟩
  have hFn : ∀ n t, F n t = if n = 0 then 0 else c n * X * Perron.f (X / n) ((2 : ℝ) + t * I) := by
    intro n t
    rcases eq_or_ne n 0 with hn | hn
    · simp [hF, hn]
    · simp only [hn, ↓reduceIte]
      rw [hF, term_mul_riesz hX hn]
  have hint1 : Integrable fun t : ℝ => Perron.f 1 ((2 : ℝ) + t * I) :=
    Perron.isIntegrable one_pos (by norm_num) (by norm_num)
  have hnormF : ∀ n t, ‖F n t‖ = ‖term c (2 : ℝ) n‖ * X ^ 3 * ‖Perron.f 1 ((2 : ℝ) + t * I)‖ := by
    intro n t
    rw [hFn]
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have e : Perron.f (X / n) ((2 : ℝ) + t * I) =
          ((X / n : ℝ) : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) * Perron.f 1 ((2 : ℝ) + t * I) := by
        simp [Perron.f, div_eq_mul_inv]
      rw [e, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (div_pos hX hn'), norm_term_eq]
      simp only [hn, ↓reduceIte, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
      rw [Real.div_rpow hX.le hn'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_natCast]
      field_simp
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    refine (hint1.norm.const_mul (‖term c (2 : ℝ) n‖ * X ^ 3)).mono' ?_ ?_
    · rcases eq_or_ne n 0 with hn | hn
      · have h0 : F n = fun _ => 0 := funext fun t => by rw [hFn]; simp [hn]
        rw [h0]; exact aestronglyMeasurable_const
      · have : Integrable fun t : ℝ => Perron.f (X / n) ((2 : ℝ) + t * I) :=
          Perron.isIntegrable (div_pos hX (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))) (by norm_num)
            (by norm_num)
        have h2 := (this.const_mul (c n * X)).aestronglyMeasurable
        refine h2.congr (Eventually.of_forall fun t => ?_)
        rw [hFn]; simp [hn]
    · exact Eventually.of_forall fun t => by rw [hnormF]
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp_rw [hnormF, integral_const_mul]
    exact (hc.norm.mul_right _).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  have hLS : ∀ t : ℝ, LSeries c (((2 : ℝ) : ℂ) + t * I) * (X : ℂ) ^ ((((2 : ℝ) : ℂ) + t * I) + 1) /
      ((((2 : ℝ) : ℂ) + t * I) * ((((2 : ℝ) : ℂ) + t * I) + 1)) = ∑' n, F n t := by
    intro t
    simp only [hF]
    rw [LSeries, ← tsum_mul_right, ← tsum_div_const]
  have hn_int : ∀ n, ∫ t, F n t = if n = 0 then 0 else
      c n * X * (2 * Real.pi * ((max 0 (1 - 1 / (X / n)) : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with hn | hn
    · simp [hFn, hn]
    · have hk : VerticalIntegral' (Perron.f (X / n)) 2 = ((max 0 (1 - 1 / (X / n)) : ℝ) : ℂ) :=
        riesz_kernel (div_pos hX (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))
          (show (0 : ℝ) < 2 by norm_num)
      simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul] at hk
      have hk' : ∫ t : ℝ, Perron.f (X / n) ((2 : ℝ) + t * I) =
          2 * Real.pi * ((max 0 (1 - 1 / (X / n)) : ℝ) : ℂ) := by
        generalize (∫ t : ℝ, Perron.f (X / n) ((2 : ℝ) + t * I)) = J at hk ⊢
        rw [← hk]
        field_simp
      simp only [hn, ↓reduceIte]
      simp_rw [hFn]
      simp only [hn, ↓reduceIte]
      rw [integral_const_mul, hk']
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  rw [show (fun t : ℝ => LSeries c (((2 : ℝ) : ℂ) + t * I) *
      (X : ℂ) ^ ((((2 : ℝ) : ℂ) + t * I) + 1) /
      ((((2 : ℝ) : ℂ) + t * I) * ((((2 : ℝ) : ℂ) + t * I) + 1))) = fun t => ∑' n, F n t
      from funext hLS, ← hswap]
  simp_rw [hn_int]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊)]
  · rw [rieszSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hn0 : n ≠ 0 := by omega
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans (Nat.floor_le hX.le)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    simp only [hn0, ↓reduceIte]
    rw [max_eq_right (by rw [one_div_div, sub_nonneg, div_le_one hX]; exact hnX)]
    have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    push_cast
    field_simp
  · intro n hn
    rcases eq_or_ne n 0 with h0 | h0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hnX : X < n := by
        by_contra hle
        exact hn (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (not_lt.1 hle)⟩)
      rw [max_eq_left (by rw [one_div_div, sub_nonpos, one_le_div hX]; exact hnX.le)]
      simp

end Selberg.NearOne
