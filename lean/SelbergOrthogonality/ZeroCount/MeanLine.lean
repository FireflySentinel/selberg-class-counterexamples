module

public import SelbergOrthogonality.ZeroCount.MeanIdent
public import SelbergOrthogonality.ZeroCount.MeanMargin

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem cpow_line {y : ℝ} (hy : 0 < y) (σ u : ℝ) :
    (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)) = (y : ℂ) ^ (-(σ : ℂ)) * (y : ℂ) ^ (-(u : ℂ) * I) := by
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hy.ne')]
  congr 1
  ring

theorem mellin_line_l1 {P P' : ℝ} (hP : 0 < P) (hPP : P ≤ P') {f : ℝ → ℂ} (hf : Measurable f)
    {σ B : ℝ} (hB : ∀ y, P ≤ y → y ≤ P' → ‖f y‖ * y ^ (-σ) ≤ B) {T : ℝ} (hT : 1 ≤ T) :
    Continuous (fun u : ℝ => ∫ y in P..P', f y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))) ∧
      ∫ u in (T - 1)..(2 * T + 1), ‖∫ y in P..P', f y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ ≤
        Real.sqrt ((T + 2) * (8 * Real.pi * P' * ((P' - P) * B ^ 2))) := by
  set g : ℝ → ℂ := fun y => f y * (y : ℂ) ^ (-(σ : ℂ)) with hg
  have hgm : Measurable g := hf.mul (Complex.measurable_ofReal.pow_const _)
  have hgB : ∀ y, P ≤ y → y ≤ P' → ‖g y‖ ≤ B := by
    intro y h1 h2
    have hy : 0 < y := hP.trans_le h1
    rw [hg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simpa using hB y h1 h2
  have heq : (fun u : ℝ => ∫ y in P..P', f y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))) =
      fun u : ℝ => ∫ y in P..P', g y * (y : ℂ) ^ (-(u : ℂ) * I) := by
    funext u
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hPP] at hy
    have hy0 : 0 < y := hP.trans_le hy.1
    simp only [hg]
    rw [cpow_line hy0, mul_assoc]
  have hc : Continuous fun u : ℝ => ∫ y in P..P', g y * (y : ℂ) ^ (-(u : ℂ) * I) :=
    continuous_mellin_gen hP hPP hgm hgB
  refine ⟨heq ▸ hc, ?_⟩
  have e2 : ∫ u in (T - 1)..(2 * T + 1),
      ‖∫ y in P..P', f y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ =
      ∫ u in (T - 1)..(2 * T + 1), ‖∫ y in P..P', g y * (y : ℂ) ^ (-(u : ℂ) * I)‖ :=
    intervalIntegral.integral_congr fun u _ => by
      rw [congrFun heq u]
  rw [e2]
  have hT1 : T - 1 ≤ 2 * T + 1 := by linarith
  refine (l1_le_sqrt hc hT1).trans (Real.sqrt_le_sqrt ?_)
  rw [show 2 * T + 1 - (T - 1) = T + 2 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hms := mellin_ms_gen hP hPP (T := 2 * T + 1) (by linarith) hgm hgB
  have hmono : ∫ u in (T - 1)..(2 * T + 1), ‖∫ y in P..P', g y * (y : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 ≤
      ∫ u in -(2 * T + 1)..(2 * T + 1), ‖∫ y in P..P', g y * (y : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) hT1 le_rfl
      (Eventually.of_forall fun _ => sq_nonneg _) ((hc.norm.pow 2).intervalIntegrable _ _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hgB P le_rfl hPP)
  have hg2 : ∫ y in P..P', ‖g y‖ ^ 2 ≤ (P' - P) * B ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := P') (C := B ^ 2)
      (f := fun y => ‖g y‖ ^ 2) fun y hy => by
        rw [uIoc_of_le hPP] at hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgB y hy.1.le hy.2) 2
    rw [abs_of_nonneg (by linarith)] at h
    exact (le_abs_self _).trans (h.trans (le_of_eq (by ring)))
  refine hmono.trans (hms.trans ?_)
  have hP'0 : 0 < P' := hP.trans_le hPP
  exact mul_le_mul_of_nonneg_left hg2 (by positivity)

theorem init_small {v : ℝ → ℂ} (hv : Measurable v) {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M) {σ u ε₀ : ℝ}
    (hσ1 : σ < 1) (hε₀ : 0 < ε₀) :
    IntervalIntegrable (fun y : ℝ => v y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))) volume 0 ε₀ ∧
      ‖∫ y in (0 : ℝ)..ε₀, v y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ ≤
        M * ε₀ ^ (1 - σ) / (1 - σ) := by
  have hm : AEStronglyMeasurable (fun y : ℝ => v y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)))
      (volume.restrict (uIoc 0 ε₀)) :=
    (hv.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hgi : IntervalIntegrable (fun y : ℝ => M * y ^ (-σ)) volume 0 ε₀ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M
  have hpt : ∀ y ∈ Ioc 0 ε₀, ‖v y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ ≤ M * y ^ (-σ) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have : (-((σ : ℂ) + (u : ℂ) * I)).re = -σ := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hM y) (Real.rpow_nonneg hy0.le _)
  have hint : IntervalIntegrable (fun y : ℝ => v y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I)))
      volume 0 ε₀ := by
    refine hgi.mono_fun' hm ?_
    rw [uIoc_of_le hε₀.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc hpt
  refine ⟨hint, ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le hε₀.le
    (Eventually.of_forall fun y hy => hpt y hy) hgi
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith)]
  ring_nf

theorem tail_l1 (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {C : ℝ}
    (hC : ∀ i (l : Fin lv.L), X.i₀ ≤ i → ∀ x : ℝ, σ₁ ≤ x → x ≤ 1 - σ₁ →
      ∀ T : ℝ, 1 ≤ T → ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
        ∫ u in (T - 1)..(2 * T + 1),
            ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖ ≤
          C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)))
    {J : ℕ} (hJ : X.i₀ ≤ J) {x : ℝ} (hx1 : σ₁ ≤ x) (hx2 : x ≤ 1 - σ₁) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {T : ℝ} (hT : 2 ≤ T) :
    IntervalIntegrable (fun u : ℝ => ∑' i, ‖if J ≤ i then ∑ l : Fin lv.L,
        blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0‖)
        volume (T - 1) (2 * T + 1) ∧
      (∀ u ∈ Icc (T - 1) (2 * T + 1), ‖∑' i, (if J ≤ i then ∑ l : Fin lv.L,
        blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0)‖ ≤
        ∑' i, ‖if J ≤ i then ∑ l : Fin lv.L,
          blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0‖) ∧
      ∫ u in (T - 1)..(2 * T + 1), ∑' i, ‖if J ≤ i then ∑ l : Fin lv.L,
          blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0‖ ≤
        ∑ l : Fin lv.L, (∑ i ∈ Finset.range (dyIdx (T ^ ((1 + lv.eta0) / lv.u l))),
          (if J ≤ i then C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)) else 0) +
        (T + 2) * (|K σ₁| * Q ^ (-(b / 4)) * (2 * T + 3) ^ lv.k) *
          (T ^ ((1 + lv.eta0) / lv.u l)) ^ (-(lv.u l * lv.k - lv.rho l + x)) /
            (1 - (2 : ℝ) ^ (-(lv.u l * lv.k - lv.rho l + x)))) := by
  have hx0 : 0 ≤ x := by linarith
  have hab : T - 1 ≤ 2 * T + 1 := by linarith
  set F : ℕ → ℝ → ℂ := fun i u => if J ≤ i then ∑ l : Fin lv.L,
    blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0 with hF
  set G : ℕ → Fin lv.L → ℝ → ℂ := fun i l u => if J ≤ i then
    blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0 with hG
  have hGc : ∀ i l, Continuous (G i l) := by
    intro i l
    simp only [hG]
    split_ifs with h
    · obtain ⟨_, hbv, hbm⟩ := hspec.block_bound i l (hJ.trans h)
      have hP : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hc := continuous_blockE (a := X.ba i l) hP hbm hbv hx0
      exact hc.comp (continuous_const.mul continuous_id)
    · exact continuous_const
  have hFG : ∀ i u, F i u = ∑ l : Fin lv.L, G i l u := by
    intro i u
    simp only [hF, hG]
    split_ifs <;> simp
  have hFc : ∀ i, Continuous (F i) := fun i => by
    have : F i = fun u => ∑ l : Fin lv.L, G i l u := funext (hFG i)
    rw [this]
    exact continuous_finsetSum _ fun l _ => hGc i l
  set c := lv.L * (|K σ₁| * Q ^ (-(b / 4)) * (2 + (2 * T + 1)) ^ lv.k) with hc
  have hB : ∀ i, ∀ u ∈ Icc (T - 1) (2 * T + 1), ‖F i u‖ ≤
      c * ((2 : ℝ) ^ (-(lv.u0 * lv.k - 1))) ^ i := by
    intro i u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have habs : |ς * u| ≤ 2 * T + 1 := by
      rcases hς with rfl | rfl
      · simp [abs_of_nonneg hu0, hu.2]
      · simp [abs_of_nonneg hu0, hu.2]
    exact tail_term_le hspec hlv hQ hσ₁ hJ hx1 hx2 habs i
  obtain ⟨hii, hint, hsum, hpt⟩ := tsum_norm_facts hFc hab hB (tail_bound_summable hlv c)
  refine ⟨hii, hpt, ?_⟩
  rw [hint]
  have hlev := fun l : Fin lv.L => level_tail hspec hlv hQ hσ₁ hC l hJ hx1 hx2 hς hT
  have hGi : ∀ i, ∫ u in (T - 1)..(2 * T + 1), ‖F i u‖ ≤
      ∑ l : Fin lv.L, ∫ u in (T - 1)..(2 * T + 1), ‖G i l u‖ := by
    intro i
    rw [← intervalIntegral.integral_finsetSum fun l _ => ((hGc i l).norm).intervalIntegrable _ _]
    refine intervalIntegral.integral_mono_on hab ((hFc i).norm.intervalIntegrable _ _)
      ((continuous_finsetSum _ fun l _ => (hGc i l).norm).intervalIntegrable _ _) fun u _ => ?_
    rw [hFG]
    exact norm_sum_le _ _
  have hsumG : Summable fun i => ∑ l : Fin lv.L, ∫ u in (T - 1)..(2 * T + 1), ‖G i l u‖ :=
    summable_sum fun l _ => (hlev l).1
  refine (Summable.tsum_le_tsum hGi hsum hsumG).trans ?_
  rw [Summable.tsum_finsetSum fun l _ => (hlev l).1]
  exact Finset.sum_le_sum fun l _ => (hlev l).2

theorem tailB_le (hlv : LevelProps d b lv) (l : Fin lv.L) {x : ℝ} (hx0 : 0 ≤ x) {T c : ℝ}
    (hT : 1 ≤ T) (hc : 0 ≤ c) :
    (T + 2) * (c * (2 * T + 3) ^ lv.k) *
        (T ^ ((1 + lv.eta0) / lv.u l)) ^ (-(lv.u l * lv.k - lv.rho l + x)) /
          (1 - (2 : ℝ) ^ (-(lv.u l * lv.k - lv.rho l + x))) ≤
      3 * 5 ^ lv.k * c / (1 - (2 : ℝ) ^ (-(lv.u0 * lv.k - 1))) * T ^ (-2 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hu : 0 < lv.u l := hu0.trans_le (hlv.u_ge l)
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  have hρ : lv.rho l ≤ 1 := by rw [hlv.rho_eq l]; exact min_le_left _ _
  set θ := lv.u l * lv.k - lv.rho l + x with hθ
  set θ₀ := lv.u0 * lv.k - 1 with hθ₀
  set E := (1 + lv.eta0) / lv.u l with hE
  set E₀ := (1 + lv.eta0) / lv.u0 with hE₀
  have hθθ : θ₀ ≤ θ := theta_pos hlv l hx0
  have hθ0 : 0 < θ₀ := by rw [hθ₀]; linarith [ku0_gt hlv]
  obtain ⟨hr0, hr1⟩ := geom_ratio hθ0
  have hden : (2 : ℝ) ^ (-θ) ≤ (2 : ℝ) ^ (-θ₀) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hden0 : 0 < 1 - (2 : ℝ) ^ (-θ₀) := by linarith
  obtain ⟨hE0, hEE⟩ := margin_E hlv l
  have hEθ : (1 + lv.eta0) * lv.k - E₀ ≤ E * θ := by
    have e : E * θ = (1 + lv.eta0) * lv.k - E * (lv.rho l - x) := by
      rw [hE, hθ]; field_simp; ring
    rw [e]
    have : E * (lv.rho l - x) ≤ E₀ := by
      rcases le_or_gt (lv.rho l - x) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos hE0.le h
        have : 0 < E₀ := by positivity
        linarith
      · calc E * (lv.rho l - x) ≤ E * 1 := mul_le_mul_of_nonneg_left (by linarith) hE0.le
          _ ≤ E₀ := by rw [mul_one]; exact hEE
    linarith
  have hpow : (T ^ E) ^ (-θ) ≤ T ^ (-((1 + lv.eta0) * lv.k - E₀)) := by
    rw [← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (by nlinarith)
  have hk : (2 * T + 3) ^ lv.k ≤ 5 ^ lv.k * T ^ (lv.k : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hexp : T * T ^ (lv.k : ℝ) * T ^ (-((1 + lv.eta0) * lv.k - E₀)) ≤ T ^ (-2 : ℝ) := by
    rw [← Real.rpow_one_add' hT0.le (by positivity), ← Real.rpow_add hT0]
    refine Real.rpow_le_rpow_of_exponent_le hT ?_
    have hkl := hlv.k_large
    rw [← hE₀] at hkl
    nlinarith
  have hpos1 : 0 ≤ (T ^ E) ^ (-θ) := by positivity
  calc (T + 2) * (c * (2 * T + 3) ^ lv.k) * (T ^ E) ^ (-θ) / (1 - (2 : ℝ) ^ (-θ))
      ≤ (T + 2) * (c * (2 * T + 3) ^ lv.k) * (T ^ E) ^ (-θ) / (1 - (2 : ℝ) ^ (-θ₀)) := by
        gcongr
    _ ≤ (3 * T) * (c * (5 ^ lv.k * T ^ (lv.k : ℝ))) * T ^ (-((1 + lv.eta0) * lv.k - E₀)) /
          (1 - (2 : ℝ) ^ (-θ₀)) := by
        gcongr
        linarith
    _ = 3 * 5 ^ lv.k * c / (1 - (2 : ℝ) ^ (-θ₀)) *
          (T * T ^ (lv.k : ℝ) * T ^ (-((1 + lv.eta0) * lv.k - E₀))) := by ring
    _ ≤ 3 * 5 ^ lv.k * c / (1 - (2 : ℝ) ^ (-θ₀)) * T ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

theorem nsq_le (hlv : LevelProps d b lv) (l : Fin lv.L) {T : ℝ} (hT : 1 ≤ T) :
    ((dyIdx (T ^ ((1 + lv.eta0) / lv.u l)) : ℕ) : ℝ) ^ 2 ≤
      ((1 + lv.eta0) / lv.u0 * Real.logb 2 T + 1) ^ 2 := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hE0, hEE⟩ := margin_E hlv l
  have h1 : 1 ≤ T ^ ((1 + lv.eta0) / lv.u l) := Real.one_le_rpow hT hE0.le
  have h2 := dyIdx_le h1
  rw [Real.logb_rpow_eq_mul_logb_of_pos hT0] at h2
  have hl := Real.logb_nonneg one_lt_two hT
  have h3 : (1 + lv.eta0) / lv.u l * Real.logb 2 T ≤ (1 + lv.eta0) / lv.u0 * Real.logb 2 T :=
    mul_le_mul_of_nonneg_right hEE hl
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2

theorem sqrt_T2_le {T : ℝ} (hT : 1 ≤ T) : Real.sqrt (T + 2) ≤ 2 * T ^ (1 / 2 : ℝ) := by
  have h : Real.sqrt (T + 2) ≤ Real.sqrt (4 * T) := Real.sqrt_le_sqrt (by linarith)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num), h4] at h
  rwa [← Real.sqrt_eq_rpow]

end Selberg.ZeroCount
