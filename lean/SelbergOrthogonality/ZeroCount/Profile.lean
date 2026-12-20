module

public import SelbergOrthogonality.ZeroCount.Law
public import SelbergOrthogonality.DensityUpper.Main

@[expose] public section

noncomputable section

open Filter Topology Set

namespace Selberg.ZeroCount

theorem ne_zero_of_right {a : Coeff} (hS : SelbergClass a) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) {s : ℂ} (hs : 1 < s.re) : g s ≠ 0 := by
  obtain ⟨-, -, he, A, m, g', h'⟩ := hS
  have hid : g' = fun s => g s * (s - 1) ^ m := by
    apply entire_identity h'.entire (by fun_prop) (z := 2)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with w hw
    have hw' : 1 < w.re := hw
    have hn : (w - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr fun h1 => by
      rw [h1] at hw'; simp at hw')
    have := (h'.series w hw').LSeries_eq.symm.trans (hgs w hw').LSeries_eq
    rw [div_eq_iff hn] at this
    exact this
  intro h0
  apply h'.ne_zero_right he hs
  rw [hid]
  simp [h0]

theorem zeros_rect_finite {a : Coeff} (hS : SelbergClass a) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) (σ T : ℝ) :
    {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}.Finite := by
  have hnot : ∃ z : ℂ, g z ≠ 0 := ⟨2, ne_zero_of_right hS hg hgs (by norm_num)⟩
  refine (zeros_finite hg hnot (|σ| + 1 + |T| + |2 * T|)).subset ?_
  rintro ρ ⟨h0, h1, h2, h3⟩
  refine ⟨h0, ?_⟩
  have hre : ρ.re ≤ 1 := by
    by_contra hlt
    exact ne_zero_of_right hS hg hgs (not_le.mp hlt) h0
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ |σ| + 1 + |T| + |2 * T| := by
        have : |ρ.re| ≤ |σ| + 1 := abs_le.mpr ⟨by linarith [neg_abs_le σ], by linarith [abs_nonneg σ]⟩
        have : |ρ.im| ≤ |T| + |2 * T| :=
          abs_le.mpr ⟨by linarith [neg_abs_le T, abs_nonneg (2 * T)],
            by linarith [le_abs_self (2 * T), abs_nonneg T]⟩
        linarith

theorem simple_le_zeroCount {a : Coeff} (hS : SelbergClass a) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) (σ T : ℝ) :
    simpleZeroCount g σ T ≤ zeroCount g σ T := by
  classical
  have hfin := zeros_rect_finite hS hg hgs σ T
  set S := {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T}
  set S₁ := {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ analyticOrderAt g ρ = 1}
  have hsub : S₁ ⊆ S := fun ρ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hfin₁ := hfin.subset hsub
  have e₁ : simpleZeroCount g σ T = ∑ᶠ ρ ∈ S₁, (analyticOrderNatAt g ρ : ℝ) :=
    (finsum_simple_eq_ncard hfin₁ fun ρ h => h.2.2.2.2).symm
  have e : zeroCount g σ T = ∑ᶠ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ) := rfl
  rw [e₁, e, finsum_mem_eq_finite_toFinset_sum _ hfin₁, finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finite.toFinset_subset_toFinset.mpr hsub)
    fun _ _ _ => Nat.cast_nonneg _

theorem simpleZeroCount_anti {a : Coeff} (hS : SelbergClass a) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) {σ σ' : ℝ}
    (hσ : σ ≤ σ') (T : ℝ) : simpleZeroCount g σ' T ≤ simpleZeroCount g σ T := by
  unfold simpleZeroCount
  have h1 : {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ analyticOrderAt g ρ = 1} ⊆
      {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T} := by
    rintro ρ ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  have h2 : {ρ : ℂ | g ρ = 0 ∧ σ' ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ analyticOrderAt g ρ = 1} ⊆
      {ρ : ℂ | g ρ = 0 ∧ σ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧ analyticOrderAt g ρ = 1} := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, hσ.trans h2, h3, h4, h5⟩
  exact_mod_cast Set.ncard_le_ncard h2 ((zeros_rect_finite hS hg hgs σ T).subset h1)

theorem simpleNear_le {a : Coeff} (hS : SelbergClass a) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) (c δ T : ℝ) :
    ((simpleNear g c δ T).ncard : ℝ) ≤ simpleZeroCount g (c - δ) T := by
  unfold simpleZeroCount
  have h1 : {ρ : ℂ | g ρ = 0 ∧ c - δ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧
      analyticOrderAt g ρ = 1} ⊆ {ρ : ℂ | g ρ = 0 ∧ c - δ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T} := by
    rintro ρ ⟨h1, h2, h3, h4, -⟩
    exact ⟨h1, h2, h3, h4⟩
  have h2 : simpleNear g c δ T ⊆ {ρ : ℂ | g ρ = 0 ∧ c - δ ≤ ρ.re ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧
      analyticOrderAt g ρ = 1} := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, by linarith [(abs_le.mp h3).1], h4, h5, h2⟩
  exact_mod_cast Set.ncard_le_ncard h2 ((zeros_rect_finite hS hg hgs (c - δ) T).subset h1)

theorem profile_of {a : Coeff} (hS : SelbergClass a) {d : ℝ} (hd : 3 < d) (hdeg : HasDegree a d)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s))
    (hchosen : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ T in atTop,
      T ^ (γ - δ) ≤ ((simpleNear g (1 - γ / d) δ T).ncard : ℝ)) :
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 →
      Tendsto (fun T => Real.log (1 + simpleZeroCount g σ T) / Real.log T) atTop
        (𝓝 (min 1 (d * (1 - σ)))) ∧
      Tendsto (fun T => Real.log (1 + zeroCount g σ T) / Real.log T) atTop
        (𝓝 (min 1 (d * (1 - σ)))) := by
  intro σ hσ0 hσ1
  have hd0 : 0 < d := by linarith
  set μ := min 1 (d * (1 - σ)) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (mul_pos hd0 (by linarith))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμd : μ ≤ d * (1 - σ) := min_le_right _ _
  have hmax : max 3 d = d := max_eq_right hd.le
  have hsimp0 : ∀ T, 0 ≤ simpleZeroCount g σ T := fun T => Nat.cast_nonneg _
  have hle : ∀ T, simpleZeroCount g σ T ≤ zeroCount g σ T :=
    simple_le_zeroCount hS hg hgs σ
  have lower : ∀ x : ℝ, x < μ → ∀ᶠ T in atTop,
      x < Real.log (1 + simpleZeroCount g σ T) / Real.log T := by
    intro x hx
    set x' := max x 0
    have hx' : x' < μ := max_lt hx hμ0
    set γ := (x' + μ) / 2 with hγdef
    have hγ0 : 0 < γ := by have : 0 ≤ x' := le_max_right _ _; positivity
    have hγx : x' < γ := by rw [hγdef]; linarith
    have hγμ : γ < μ := by rw [hγdef]; linarith
    have hγ1 : γ < 1 := by linarith
    set δ := min ((γ - x') / 2) ((d * (1 - σ) - γ) / d)
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) hd0)
    have hδ1 : δ ≤ (γ - x') / 2 := min_le_left _ _
    have hδ2 : δ ≤ (d * (1 - σ) - γ) / d := min_le_right _ _
    have hσδ : σ ≤ 1 - γ / d - δ := by
      have : (d * (1 - σ) - γ) / d = 1 - σ - γ / d := by field_simp
      linarith
    filter_upwards [hchosen γ hγ0 hγ1 δ hδ0, eventually_gt_atTop 1] with T h1 hT
    have hlogT : 0 < Real.log T := Real.log_pos hT
    have hT0 : 0 < T := by linarith
    have hcount : T ^ (γ - δ) ≤ 1 + simpleZeroCount g σ T := by
      have := (h1.trans (simpleNear_le hS hg hgs (1 - γ / d) δ T)).trans
        (simpleZeroCount_anti hS hg hgs hσδ T)
      linarith
    have hlog : (γ - δ) * Real.log T ≤ Real.log (1 + simpleZeroCount g σ T) := by
      rw [← Real.log_rpow hT0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hT0 _) hcount
    rw [lt_div_iff₀ hlogT]
    have : x ≤ x' := le_max_left _ _
    nlinarith
  have upper : ∀ y : ℝ, μ < y → ∀ᶠ T in atTop,
      Real.log (1 + zeroCount g σ T) / Real.log T < y := by
    intro y hy
    set ε := (y - μ) / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    obtain ⟨C, hC⟩ := densityUpper_entire hS hdeg hg hgs hσ0 hσ1.le hε
    rw [hmax, ← hμ] at hC
    have hlim : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    filter_upwards [hC, eventually_gt_atTop 1,
      hlim.eventually_gt_atTop (Real.log (1 + |C|) / ε)] with T h1 hT hL
    have hlogT : 0 < Real.log T := Real.log_pos hT
    have hT0 : 0 < T := by linarith
    have hpow : 1 ≤ T ^ (μ + ε) := Real.one_le_rpow hT.le (by linarith)
    have hN0 : 0 ≤ zeroCount g σ T := (hsimp0 T).trans (hle T)
    have hbound : 1 + zeroCount g σ T ≤ (1 + |C|) * T ^ (μ + ε) := by
      have : C * T ^ (μ + ε) ≤ |C| * T ^ (μ + ε) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      nlinarith [abs_nonneg C]
    have hlog : Real.log (1 + zeroCount g σ T) ≤ Real.log (1 + |C|) + (μ + ε) * Real.log T := by
      calc Real.log (1 + zeroCount g σ T) ≤ Real.log ((1 + |C|) * T ^ (μ + ε)) :=
            Real.log_le_log (by linarith) hbound
        _ = Real.log (1 + |C|) + (μ + ε) * Real.log T := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hT0]
    rw [div_lt_iff₀ hlogT]
    rw [div_lt_iff₀ hε] at hL
    have : y = μ + 2 * ε := by rw [hεdef]; ring
    nlinarith
  have hmono : ∀ T, 1 < T → Real.log (1 + simpleZeroCount g σ T) / Real.log T ≤
      Real.log (1 + zeroCount g σ T) / Real.log T := by
    intro T hT
    apply div_le_div_of_nonneg_right _ (Real.log_pos hT).le
    exact Real.log_le_log (by linarith [hsimp0 T]) (by linarith [hle T])
  refine ⟨tendsto_order.2 ⟨lower, fun y hy => ?_⟩, tendsto_order.2 ⟨fun x hx => ?_, upper⟩⟩
  · filter_upwards [upper y hy, eventually_gt_atTop 1] with T h1 hT
    exact (hmono T hT).trans_lt h1
  · filter_upwards [lower x hx, eventually_gt_atTop 1] with T h1 hT
    exact h1.trans_le (hmono T hT)

end Selberg.ZeroCount
