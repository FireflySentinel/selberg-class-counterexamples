module

public import SelbergOrthogonality.Positive.R0Sum
public import SelbergOrthogonality.Line

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Complex

namespace Selberg.Positive

theorem integrableOn_bnd {σ a₁ a₂ : ℝ} (h1 : a₁ < σ) (h2 : σ < a₂) :
    IntegrableOn (fun u : ℝ => u ^ (σ - 1) * min (u ^ (-a₁)) (u ^ (-a₂))) (Ioi 0) := by
  have hc : ∀ a : ℝ, ContinuousOn (fun u : ℝ => u ^ a) (Ioi 0) := fun a =>
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  refine integrableOn_Ioi_split (A := 1) (B := 1) (p := σ - 1 - a₁) (q := σ - 1 - a₂)
    (by linarith) (by linarith) ?_ (fun x hx _ => ?_) (fun x hx => ?_)
  · have hm : ContinuousOn (fun u : ℝ => min (u ^ (-a₁)) (u ^ (-a₂))) (Ioi 0) :=
      continuous_min.comp_continuousOn ((hc _).prodMk (hc _))
    exact ((hc _).mul hm).aestronglyMeasurable measurableSet_Ioi
  · rw [abs_of_nonneg (by positivity), one_mul, sub_eq_add_neg (σ - 1), Real.rpow_add hx]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · have hx0 : 0 < x := by linarith
    rw [abs_of_nonneg (by positivity), one_mul, sub_eq_add_neg (σ - 1), Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

theorem integral_bnd_scale {σ a₁ a₂ b : ℝ} (hb : 0 < b) (h1 : a₁ < σ) (h2 : σ < a₂) :
    IntegrableOn (fun y : ℝ => y ^ (σ - 1) * min ((b * y) ^ (-a₁)) ((b * y) ^ (-a₂))) (Ioi 0) ∧
      ∫ y in Ioi 0, y ^ (σ - 1) * min ((b * y) ^ (-a₁)) ((b * y) ^ (-a₂)) =
        b ^ (-σ) * ∫ u in Ioi 0, u ^ (σ - 1) * min (u ^ (-a₁)) (u ^ (-a₂)) := by
  set g : ℝ → ℝ := fun u => u ^ (σ - 1) * min (u ^ (-a₁)) (u ^ (-a₂)) with hg
  have hb1 : b ^ (1 - σ) * b ^ (σ - 1) = 1 := by
    rw [← Real.rpow_add hb]; simp
  have he : EqOn (fun y : ℝ => y ^ (σ - 1) * min ((b * y) ^ (-a₁)) ((b * y) ^ (-a₂)))
      (fun y => b ^ (1 - σ) * g (b * y)) (Ioi 0) := by
    intro y hy
    simp only [hg]
    rw [Real.mul_rpow (z := σ - 1) hb.le (le_of_lt hy)]
    linear_combination (-(y ^ (σ - 1) * min ((b * y) ^ (-a₁)) ((b * y) ^ (-a₂)))) * hb1
  have hgi : IntegrableOn (fun y => g (b * y)) (Ioi 0) := by
    have h := integrableOn_bnd h1 h2
    rw [← mul_zero b, ← integrableOn_Ioi_comp_mul_left_iff g 0 hb] at h
    exact h
  have h3 : IntegrableOn (fun y => b ^ (1 - σ) * g (b * y)) (Ioi 0) := hgi.const_mul _
  refine ⟨h3.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 hb, mul_zero, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add hb]
  ring_nf

theorem mellin_add' {f g : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hg : MellinConvergent g s) :
    mellin (fun t => f t + g t) s = mellin f s + mellin g s := by
  simp only [mellin, smul_add]
  exact integral_add hf hg

theorem muIntC_clm {c : ℕ → ℝ} {ρ : ℝ → ℝ} {f : ℝ → ℂ} {X : ℝ} (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    (hf : ∀ x, X < x → f x = 0) (hi : IntegrableOn (fun x => (ρ x : ℂ) * f x) (Ioi 0)) :
    L (muIntC c ρ f) = muInt c ρ (fun x => L (f x)) := by
  have h1 : ∑' n : ℕ, (c n : ℂ) * f n = ∑ n ∈ Finset.range (⌊X⌋₊ + 1), (c n : ℂ) * f n :=
    tsum_eq_range fun n hn => by rw [hf n hn, mul_zero]
  have h2 : ∑' n : ℕ, c n * L (f n) = ∑ n ∈ Finset.range (⌊X⌋₊ + 1), c n * L (f n) :=
    tsum_eq_range fun n hn => by rw [hf n hn, map_zero, mul_zero]
  have h3 := L.integral_comp_comm hi
  simp only [muIntC, muInt, map_sub, h1, h2, map_sum, hL, ← h3]

theorem cpow_testFn {σ₀ : ℝ} (hσ : 0 < σ₀) {L₀ : ℝ} (hL₀ : 0 < L₀) (j : ℕ) {s : ℂ}
    (hs : s.re = σ₀) (L : ℂ →L[ℝ] ℝ) (hL1 : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) :
    TestFn (L₀ * 2 ^ j) ((1 + 2 * cutoffM) * ((1 + ‖s‖) * (L₀ * 2 ^ j) ^ (-σ₀)))
      (fun x => piece L₀ j x * L ((x : ℂ) ^ (-s)))
      (fun x => piece' L₀ j x * L ((x : ℂ) ^ (-s)) +
        piece L₀ j x * L ((-s) * (x : ℂ) ^ (-s - 1))) := by
  have hZ : 0 < L₀ * 2 ^ j := by positivity
  have hd : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := fun x hx =>
    ((Complex.hasStrictDerivAt_cpow_const (c := -s) (ofReal_mem_slitPlane.2 hx)).hasDerivAt).comp_ofReal
  have hg : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun x : ℝ => L ((x : ℂ) ^ (-s))) (L ((-s) * (x : ℂ) ^ (-s - 1))) x :=
    fun x hx => L.hasFDerivAt.comp_hasDerivAt x (hd x hx)
  have hgc : ContinuousOn (fun x : ℝ => L ((x : ℂ) ^ (-s))) (Ioi 0) :=
    L.continuous.comp_continuousOn (NearOne.cpow_continuousOn _)
  have hgc' : ContinuousOn (fun x : ℝ => L ((-s) * (x : ℂ) ^ (-s - 1))) (Ioi 0) :=
    L.continuous.comp_continuousOn (continuousOn_const.mul (NearOne.cpow_continuousOn _))
  have hg2 : ContDiffOn ℝ 2 (fun x : ℝ => L ((x : ℂ) ^ (-s))) (Ioi 0) := by
    have h1 : ContDiffOn ℝ 2 (fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * (-s))) (Ioi 0) :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiffOn_log.mono
        fun x hx => Set.mem_compl_singleton_iff.mpr (mem_Ioi.mp hx).ne')).mul contDiffOn_const).cexp
    refine (L.contDiff.comp_contDiffOn h1).congr fun x hx => ?_
    simp only [Function.comp_apply]
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 (mem_Ioi.mp hx).ne'),
      Complex.ofReal_log (mem_Ioi.mp hx).le]
  refine testFn_piece_mul hL₀ j hg hgc hgc' hg2 fun x hx _ => ?_
  have hx0 : 0 < x := lt_of_lt_of_le hZ hx
  have e : (x : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1)) = (-s) * (x : ℂ) ^ (-s) := by
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
    rw [sub_eq_add_neg, cpow_add _ _ hx', cpow_neg_one]
    field_simp
  have hn : ‖(x : ℂ) ^ (-s)‖ = x ^ (-σ₀) := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0, neg_re, hs]
  have hxZ : x ^ (-σ₀) ≤ (L₀ * 2 ^ j) ^ (-σ₀) :=
    Real.rpow_le_rpow_of_nonpos hZ hx (by linarith)
  rw [← hL, e]
  calc |L ((x : ℂ) ^ (-s))| + |L ((-s) * (x : ℂ) ^ (-s))|
      ≤ ‖(x : ℂ) ^ (-s)‖ + ‖(-s) * (x : ℂ) ^ (-s)‖ := add_le_add (hL1 _) (hL1 _)
    _ = (1 + ‖s‖) * x ^ (-σ₀) := by rw [norm_mul, norm_neg, hn]; ring
    _ ≤ (1 + ‖s‖) * (L₀ * 2 ^ j) ^ (-σ₀) :=
        mul_le_mul_of_nonneg_left hxZ (by positivity)

namespace R0Data

variable {c : ℕ → ℝ} {ρ : ℝ → ℝ} {Φ Φ' : ℝ → ℝ} {σ₀ a₁ a₂ β ε K CΦ : ℝ}

theorem block_s_bound (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ CW κ : ℝ}
    (hW : WeakBound c ρ L₀ CW κ) (hL₀ : 0 < L₀) (j : ℕ) {s : ℂ} (hs : s.re = σ₀) :
    ‖muIntC c ρ (fun x => (piece L₀ j x : ℂ) * (x : ℂ) ^ (-s))‖ ≤
      2 * (CW * ((1 + 2 * cutoffM) * ((1 + ‖s‖) * (L₀ * 2 ^ j) ^ (-σ₀))) *
        (L₀ * 2 ^ j) ^ (1 - κ)) := by
  have hLZ : L₀ ≤ L₀ * 2 ^ j := le_mul_of_one_le_right hL₀.le (one_le_pow₀ (by norm_num))
  have hi := D.integrableOn_weight (weight_piece hL₀ j) hs
  have hsupp : ∀ x, 4 * (L₀ * 2 ^ j) < x → (piece L₀ j x : ℂ) * (x : ℂ) ^ (-s) = 0 :=
    fun x hx => by rw [(weight_piece hL₀ j).supp x hx, ofReal_zero, zero_mul]
  have hi' : IntegrableOn (fun x => (ρ x : ℂ) * ((piece L₀ j x : ℂ) * (x : ℂ) ^ (-s)))
      (Ioi 0) := hi
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z : ℂ, |L z| ≤ ‖z‖) →
      (∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) →
      |L (muIntC c ρ (fun x => (piece L₀ j x : ℂ) * (x : ℂ) ^ (-s)))| ≤
        CW * ((1 + 2 * cutoffM) * ((1 + ‖s‖) * (L₀ * 2 ^ j) ^ (-σ₀))) *
          (L₀ * 2 ^ j) ^ (1 - κ) := by
    intro L hL1 hL
    rw [muIntC_clm L hL hsupp hi']
    simp only [hL]
    exact hW _ _ hLZ _ _ (cpow_testFn D.σ0 hL₀ j hs L hL1 hL)
  have hre := key reCLM (fun z => by simpa using Complex.abs_re_le_norm z)
    (fun r z => by simp)
  have him := key imCLM (fun z => by simpa using Complex.abs_im_le_norm z)
    (fun r z => by simp)
  simp only [reCLM_apply, imCLM_apply] at hre him
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith

theorem block0_bound (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ : ℝ} (hL₀ : 0 < L₀) {s : ℂ}
    (hs : s.re = σ₀) :
    ‖muIntC c ρ (fun x => (piece0 L₀ x : ℂ) * (x : ℂ) ^ (-s))‖ ≤
      ∑ n ∈ Finset.range (⌊2 * L₀⌋₊ + 1), |c n| * (n : ℝ) ^ (-σ₀) +
        ∫ x in Ioi 0, |ρ x| * (|piece0 L₀ x| * x ^ (-σ₀)) := by
  rw [muIntC, tsum_eq_range (X := 2 * L₀) (fun n hn => by
    rw [piece0_eq_zero hL₀ hn.le, ofReal_zero, zero_mul, mul_zero])]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [D.c0]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hn', neg_re, hs]
      have h1 : |piece0 L₀ n| ≤ 1 := (weight_piece0 hL₀).le n hn'
      calc |c n| * (|piece0 L₀ n| * (n : ℝ) ^ (-σ₀)) ≤ |c n| * (1 * (n : ℝ) ^ (-σ₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity))
              (abs_nonneg _)
        _ = _ := by ring
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hx, neg_re, hs]

theorem integral_block (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ CW κ : ℝ}
    (hW : WeakBound c ρ L₀ CW κ) (hCW : 0 ≤ CW) (hL₀ : 0 < L₀) (j : ℕ) {Q : ℝ} (hQ : 0 < Q)
    {s : ℂ} (hs : s.re = σ₀) :
    ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (s - 1) • ((thetaW c ρ Φ Q (piece L₀ j) y : ℝ) : ℂ)‖ ≤
      CW * ((1 + 2 * cutoffM) * CΦ) *
        (∫ u in Ioi 0, u ^ (σ₀ - 1) * min (u ^ (-a₁)) (u ^ (-a₂))) * Q ^ σ₀ *
          (L₀ * 2 ^ j) ^ (1 - κ - σ₀) := by
  set Z := L₀ * 2 ^ j with hZdef
  have hZ : 0 < Z := by positivity
  have hb : 0 < Z / Q := div_pos hZ hQ
  have hM := cutoffM_nonneg
  have hC := D.CΦ0
  set A := CW * ((1 + 2 * cutoffM) * CΦ) * Z ^ (1 - κ) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨hint, hval⟩ := integral_bnd_scale hb D.a1σ (by linarith [D.a2, D.σ1, D.ε0] : σ₀ < a₂)
  have hle : ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (s - 1) • ((thetaW c ρ Φ Q (piece L₀ j) y : ℝ) : ℂ)‖ ≤
      ∫ y : ℝ in Ioi 0, A * (y ^ (σ₀ - 1) * min ((Z / Q * y) ^ (-a₁)) ((Z / Q * y) ^ (-a₂))) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
      (hint.const_mul A) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hy, sub_re, one_re, hs, Complex.norm_real,
      Real.norm_eq_abs]
    have h := D.thetaW_piece_bound hW hL₀ j hQ hy
    calc y ^ (σ₀ - 1) * |thetaW c ρ Φ Q (piece L₀ j) y| ≤
        y ^ (σ₀ - 1) * (CW * ((1 + 2 * cutoffM) * (CΦ * min ((Z / Q * y) ^ (-a₁))
          ((Z / Q * y) ^ (-a₂)))) * Z ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (le_of_lt hy) _)
      _ = A * (y ^ (σ₀ - 1) * min ((Z / Q * y) ^ (-a₁)) ((Z / Q * y) ^ (-a₂))) := by
          rw [hA]; ring
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, hval, hA, Real.div_rpow hZ.le hQ.le, Real.rpow_neg hZ.le,
    Real.rpow_neg hQ.le, sub_eq_add_neg (1 - κ) σ₀, Real.rpow_add hZ, Real.rpow_neg hZ.le]
  field_simp

theorem hasSum_thetaW (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ CW κ : ℝ}
    (hW : WeakBound c ρ L₀ CW κ) (hCW : 0 ≤ CW) (hL₀ : 0 < L₀) (hκ : 1 - σ₀ < κ) {Q y : ℝ}
    (hQ : 0 < Q) (hy : 0 < y) :
    HasSum (fun j => thetaW c ρ Φ Q (piece L₀ j) y)
      (muInt c ρ (fun x => Φ (x * y / Q)) - thetaW c ρ Φ Q (piece0 L₀) y) := by
  have he : 1 - κ - a₂ < 0 := by linarith [D.a2, D.ε0, D.σ1]
  have hM := cutoffM_nonneg
  have hC := D.CΦ0
  have hsum : Summable fun j => thetaW c ρ Φ Q (piece L₀ j) y := by
    refine Summable.of_norm_bounded ((geom_rpow hL₀ he).summable.mul_left
      (CW * ((1 + 2 * cutoffM) * CΦ) * (y / Q) ^ (-a₂))) fun j => ?_
    rw [Real.norm_eq_abs]
    refine (D.thetaW_piece_bound hW hL₀ j hQ hy).trans ?_
    have hZ : 0 < L₀ * 2 ^ j := by positivity
    have hB : (L₀ * 2 ^ j / Q * y) ^ (-a₂) * (L₀ * 2 ^ j) ^ (1 - κ) =
        (y / Q) ^ (-a₂) * (L₀ * 2 ^ j) ^ (1 - κ - a₂) := by
      rw [show L₀ * 2 ^ j / Q * y = (L₀ * 2 ^ j) * (y / Q) by ring,
        Real.mul_rpow hZ.le (by positivity), sub_eq_add_neg (1 - κ), Real.rpow_add hZ]
      ring
    calc CW * ((1 + 2 * cutoffM) * (CΦ * min ((L₀ * 2 ^ j / Q * y) ^ (-a₁))
          ((L₀ * 2 ^ j / Q * y) ^ (-a₂)))) * (L₀ * 2 ^ j) ^ (1 - κ)
        ≤ CW * ((1 + 2 * cutoffM) * (CΦ * (L₀ * 2 ^ j / Q * y) ^ (-a₂))) *
            (L₀ * 2 ^ j) ^ (1 - κ) := by
          gcongr
          exact min_le_right _ _
      _ = _ := by linear_combination (CW * ((1 + 2 * cutoffM) * CΦ)) * hB
  rw [hsum.hasSum_iff_tendsto_nat]
  refine ((D.tendsto_thetaW_cut hL₀ hQ hy).sub_const (thetaW c ρ Φ Q (piece0 L₀) y)).congr
    fun N => ?_
  rw [D.thetaW_telescope hL₀ hQ hy N]
  ring

end R0Data

end Selberg.Positive
