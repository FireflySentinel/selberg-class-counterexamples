module

public import SelbergOrthogonality.RadialEuler.Heights.Basic
public import SelbergOrthogonality.RadialEuler.Heights.Mean
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory

namespace Selberg.RadialEuler

variable {D cW ϑ : ℝ}

theorem mRad_differentiableAt_line (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (t : ℝ) : DifferentiableAt ℂ (mRad D cW ϑ) (7 / 5 + t * I) := by
  have hre : (7 / 5 + (t : ℂ) * I).re = 7 / 5 := by simp
  have hΓ : ∀ m : ℕ, (D : ℂ) * (7 / 5 + t * I) ≠ -m := by
    intro m h
    have h1 := congrArg Complex.re h
    simp at h1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hfun : mRad D cW ϑ = fun s => (Real.pi : ℂ) ^ ((D : ℂ) * s) * mainH D cW ϑ s /
      Complex.Gamma (D * s) := rfl
  rw [hfun]
  apply DifferentiableAt.div
  · apply DifferentiableAt.mul
    · exact (differentiableAt_id.const_mul _).const_cpow
        (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
    · exact mainH_differentiableAt (by linarith) hcW hϑ0 hϑ1 (by rw [hre]; norm_num)
        (by rw [hre])
  · exact (Complex.differentiableAt_Gamma _ hΓ).comp _ (differentiableAt_id.const_mul _)
  · exact Complex.Gamma_ne_zero hΓ

theorem cos_line_ne (y t : ℝ) : Complex.cos ((7 / 5 + t * I) - 1 / 2 - y * I) ≠ 0 := by
  intro h
  have h1 := normSq_cos_shift y (7 / 5 + t * I)
  rw [h, map_zero] at h1
  have hre : (7 / 5 + (t : ℂ) * I).re = 7 / 5 := by simp
  rw [hre] at h1
  have hc := cos_pos_of_strip (σ := 7 / 5) (by norm_num) le_rfl
  nlinarith [sq_nonneg (Real.sinh ((7 / 5 + (t : ℂ) * I).im - y))]

theorem hInv_integrand_cont (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {x : ℝ} (hx : 0 < x) : Continuous (fun p : ℝ × ℝ =>
      mRad D cW ϑ (7 / 5 + p.2 * I) * (pY p.1 (7 / 5 + p.2 * I) + pY (-p.1) (7 / 5 + p.2 * I)) *
        (x : ℂ) ^ ((7 / 5 + p.2 * I) - 1)) := by
  have hM : Continuous (fun p : ℝ × ℝ => mRad D cW ϑ (7 / 5 + p.2 * I)) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact ContinuousAt.comp (g := mRad D cW ϑ)
      (mRad_differentiableAt_line hD hcW hϑ0 hϑ1 p.2).continuousAt (by fun_prop)
  have hP1 : Continuous (fun p : ℝ × ℝ => pY p.1 (7 / 5 + p.2 * I)) := by
    unfold pY
    exact Continuous.inv₀ (by fun_prop) fun p => cos_line_ne p.1 p.2
  have hP2 : Continuous (fun p : ℝ × ℝ => pY (-p.1) (7 / 5 + p.2 * I)) := by
    unfold pY
    exact Continuous.inv₀ (by fun_prop) fun p => cos_line_ne (-p.1) p.2
  have hX : Continuous (fun p : ℝ × ℝ => (x : ℂ) ^ ((7 / 5 + p.2 * I) - 1)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx.ne'))
  exact (hM.mul (hP1.add hP2)).mul hX

theorem hInv_measurable (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    {x : ℝ} (hx : 0 < x) : Measurable (fun y => hInv D cW ϑ y x) := by
  have h := (hInv_integrand_cont hD hcW hϑ0 hϑ1 hx).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  exact h.measurable.const_mul ((1 / (2 * Real.pi) : ℂ))

theorem lamExp_pos (hD : 0 < D) : 0 < lamExp D := by
  unfold lamExp; exact lt_min (by norm_num) (by positivity)

theorem min_le_one_aux {A x l : ℝ} (hA : 0 < A) (hx : 0 < x) (hl : 0 ≤ l) :
    min (A / x) ((x / A) ^ l) ≤ 1 := by
  rcases le_total A x with h | h
  · exact le_trans (min_le_left _ _) (by rw [div_le_one hx]; exact h)
  · exact le_trans (min_le_right _ _)
      (Real.rpow_le_one (by positivity) (by rw [div_le_one hA]; exact h) hl)

theorem hInv_bound' (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y x : ℝ, 0 < x →
      ‖hInv D cW ϑ y x‖ ≤ C * (1 + |y|) ^ (-(1 / 2 : ℝ)) *
        min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) := by
  obtain ⟨C, hC⟩ := hInv_bound hD hcW hϑ0 hϑ1
  refine ⟨max C 0, le_max_right _ _, fun y x hx => le_trans (hC y x hx) ?_⟩
  have hY : 0 < 1 + |y| := by positivity
  have hYD : 0 < (1 + |y|) ^ D := Real.rpow_pos_of_pos hY D
  have hm0 : 0 ≤ min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) :=
    le_min (by positivity) (by positivity)
  have hr : 0 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) := by positivity
  gcongr
  exact le_max_left _ _

theorem hInv_unif (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R y x : ℝ, 1 ≤ R → R ≤ y → 0 < x →
      ‖hInv D cW ϑ y x‖ ≤ C / Real.sqrt R := by
  obtain ⟨C, hC0, hC⟩ := hInv_bound' hD hcW hϑ0 hϑ1
  refine ⟨C, hC0, fun R y x hR hy hx => le_trans (hC y x hx) ?_⟩
  have hy0 : 0 ≤ y := by linarith
  have hY : 0 < 1 + |y| := by positivity
  have hYD : 0 < (1 + |y|) ^ D := Real.rpow_pos_of_pos hY D
  have hm := min_le_one_aux hYD hx (lamExp_pos (D := D) (by linarith)).le
  have hm0 : 0 ≤ min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D) :=
    le_min (by positivity) (by positivity)
  have hr : (1 + |y|) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt R)⁻¹ := by
    rw [Real.rpow_neg hY.le, ← Real.sqrt_eq_rpow]
    apply inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
    apply Real.sqrt_le_sqrt
    rw [abs_of_nonneg hy0]; linarith
  have hr0 : 0 ≤ (1 + |y|) ^ (-(1 / 2 : ℝ)) := by positivity
  calc C * (1 + |y|) ^ (-(1 / 2 : ℝ)) * min ((1 + |y|) ^ D / x) ((x / (1 + |y|) ^ D) ^ lamExp D)
      ≤ C * (Real.sqrt R)⁻¹ * 1 := by gcongr
    _ = C / Real.sqrt R := by ring

theorem hInv_large (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R y x : ℝ, 1 ≤ R → R ≤ y → y ≤ 2 * R → R ^ (D + 1 / 2) ≤ x →
      ‖hInv D cW ϑ y x‖ ≤ C / R := by
  obtain ⟨C, hC0, hC⟩ := hInv_bound' hD hcW hϑ0 hϑ1
  refine ⟨C * 3 ^ (D - 1 / 2), by positivity, fun R y x hR hy hy2 hx => ?_⟩
  have hR0 : 0 < R := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hxp : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hx
  have hY' : 0 < 1 + y := by linarith
  have hYD : 0 < (1 + y) ^ D := Real.rpow_pos_of_pos hY' D
  refine le_trans (hC y x hxp) ?_
  rw [abs_of_nonneg hy0]
  have hr0 : 0 ≤ (1 + y) ^ (-(1 / 2 : ℝ)) := by positivity
  have h1 : C * (1 + y) ^ (-(1 / 2 : ℝ)) * min ((1 + y) ^ D / x) ((x / (1 + y) ^ D) ^ lamExp D) ≤
      C * ((1 + y) ^ (-(1 / 2 : ℝ)) * (1 + y) ^ D) / x := by
    rw [mul_div_assoc, mul_div_assoc, mul_assoc]
    gcongr
    exact min_le_left _ _
  refine le_trans h1 ?_
  rw [← Real.rpow_add hY', show -(1 / 2 : ℝ) + D = D - 1 / 2 by ring]
  have h3 : (1 + y) ^ (D - 1 / 2) ≤ (3 * R) ^ (D - 1 / 2) :=
    Real.rpow_le_rpow hY'.le (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hR0.le] at h3
  have h4 : R ^ (D - 1 / 2) = R ^ (D + 1 / 2) / R := by
    rw [show D - 1 / 2 = (D + 1 / 2) - 1 by ring, Real.rpow_sub hR0, Real.rpow_one]
  rw [h4] at h3
  have hRp : 0 < R ^ (D + 1 / 2) := Real.rpow_pos_of_pos hR0 _
  rw [div_le_div_iff₀ hxp hR0]
  have h5 : (1 + y) ^ (D - 1 / 2) * R ≤ 3 ^ (D - 1 / 2) * R ^ (D + 1 / 2) := by
    have := mul_le_mul_of_nonneg_right h3 hR0.le
    rwa [mul_assoc, div_mul_cancel₀ _ hR0.ne'] at this
  have h6 : 3 ^ (D - 1 / 2) * R ^ (D + 1 / 2) ≤ 3 ^ (D - 1 / 2) * x := by gcongr
  nlinarith

theorem hInv_small (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R y x : ℝ, 1 ≤ R → R ≤ y → 0 < x →
      x ≤ R ^ (D - 1 / (2 * lamExp D)) → ‖hInv D cW ϑ y x‖ ≤ C / R := by
  obtain ⟨C, hC0, hC⟩ := hInv_bound' hD hcW hϑ0 hϑ1
  refine ⟨C, hC0, fun R y x hR hy hx hxs => ?_⟩
  have hR0 : 0 < R := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hl := lamExp_pos (D := D) (by linarith)
  have hY' : 0 < 1 + y := by linarith
  have hYD : 0 < (1 + y) ^ D := Real.rpow_pos_of_pos hY' D
  refine le_trans (hC y x hx) ?_
  rw [abs_of_nonneg hy0]
  have h1 : min ((1 + y) ^ D / x) ((x / (1 + y) ^ D) ^ lamExp D) ≤ (Real.sqrt R)⁻¹ := by
    refine le_trans (min_le_right _ _) ?_
    have h2 : x / (1 + y) ^ D ≤ R ^ (-(1 / (2 * lamExp D))) := by
      rw [div_le_iff₀ hYD]
      have h3 : R ^ D ≤ (1 + y) ^ D := Real.rpow_le_rpow hR0.le (by linarith) (by linarith)
      have h4 : R ^ (D - 1 / (2 * lamExp D)) = R ^ (-(1 / (2 * lamExp D))) * R ^ D := by
        rw [← Real.rpow_add hR0]; ring_nf
      rw [h4] at hxs
      have h5 : 0 ≤ R ^ (-(1 / (2 * lamExp D))) := by positivity
      nlinarith
    calc (x / (1 + y) ^ D) ^ lamExp D ≤ (R ^ (-(1 / (2 * lamExp D)))) ^ lamExp D :=
          Real.rpow_le_rpow (by positivity) h2 hl.le
      _ = (Real.sqrt R)⁻¹ := by
          rw [← Real.rpow_mul hR0.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hR0.le]
          congr 1
          field_simp
  have h2 : (1 + y) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt R)⁻¹ := by
    rw [Real.rpow_neg hY'.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hR0) (Real.sqrt_le_sqrt (by linarith))
  have hm0 : 0 ≤ min ((1 + y) ^ D / x) ((x / (1 + y) ^ D) ^ lamExp D) :=
    le_min (by positivity) (by positivity)
  have hr0 : 0 ≤ (1 + y) ^ (-(1 / 2 : ℝ)) := by positivity
  calc C * (1 + y) ^ (-(1 / 2 : ℝ)) * min ((1 + y) ^ D / x) ((x / (1 + y) ^ D) ^ lamExp D)
      ≤ C * (Real.sqrt R)⁻¹ * (Real.sqrt R)⁻¹ := by gcongr
    _ = C / R := by
        rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hR0.le, div_eq_mul_inv]

theorem hoeffding_two_sided {a L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf : Measurable f) (hfb : ∀ y ∈ Set.Icc a (a + L), |f y| ≤ B) (U : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin U => unifMeas a L).real
      {ω | t ≤ |∑ u, (f (ω u) - ∫ y, f y ∂unifMeas a L)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (U * B ^ 2))) := by
  have := unifMeas_isProb (a := a) hL
  set μ := unifMeas a L
  set ν := Measure.pi fun _ : Fin U => μ
  set g : ℝ → ℝ := fun y => f y - ∫ y, f y ∂μ with hg
  have hgm : Measurable g := hf.sub_const _
  have hb : ∀ᵐ y ∂μ, f y ∈ Set.Icc (-B) B := by
    filter_upwards [unifMeas_ae_mem] with y hy
    exact abs_le.mp (hfb y hy)
  have hsg : HasSubgaussianMGF g ((‖B - -B‖₊ / 2) ^ 2) μ :=
    hasSubgaussianMGF_of_mem_Icc hf.aemeasurable hb
  set c : NNReal := (‖B - -B‖₊ / 2) ^ 2 with hc
  have hcR : (c : ℝ) = B ^ 2 := by
    rw [hc]
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, sub_neg_eq_add]
    rw [abs_of_nonneg (by linarith)]
    norm_num
  have hsgu : ∀ u : Fin U, HasSubgaussianMGF (fun ω : Fin U → ℝ => g (ω u)) c ν := by
    intro u
    have hmap : ν.map (fun ω : Fin U → ℝ => ω u) = μ := (measurePreserving_eval _ u).map_eq
    exact HasSubgaussianMGF.of_map (μ := ν) (measurable_pi_apply u).aemeasurable
      (X := g) (by rw [hmap]; exact hsg)
  have hind : iIndepFun (fun u (ω : Fin U → ℝ) => g (ω u)) ν :=
    iIndepFun_pi (X := fun _ => g) fun _ => hgm.aemeasurable
  have hind' : iIndepFun (fun u (ω : Fin U → ℝ) => -g (ω u)) ν :=
    iIndepFun_pi (X := fun _ y => -g y) fun _ => hgm.neg.aemeasurable
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => c) (s := Finset.univ)
    (fun u _ => hsgu u) ht
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' (c := fun _ => c) (s := Finset.univ)
    (fun u _ => (hsgu u).neg) ht
  have hsum : ((∑ _u ∈ (Finset.univ : Finset (Fin U)), c : NNReal) : ℝ) = U * B ^ 2 := by
    rw [NNReal.coe_sum]; simp [hcR]
  simp only [hsum] at h1 h2
  have hsub : {ω : Fin U → ℝ | t ≤ |∑ u, (f (ω u) - ∫ y, f y ∂μ)|} ⊆
      {ω | t ≤ ∑ u, g (ω u)} ∪ {ω | t ≤ ∑ u, -g (ω u)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; exact h
    · right; rw [Finset.sum_neg_distrib]; exact h
  calc ν.real {ω : Fin U → ℝ | t ≤ |∑ u, (f (ω u) - ∫ y, f y ∂μ)|}
      ≤ ν.real ({ω | t ≤ ∑ u, g (ω u)} ∪ {ω | t ≤ ∑ u, -g (ω u)}) := measureReal_mono hsub
    _ ≤ ν.real {ω | t ≤ ∑ u, g (ω u)} + ν.real {ω | t ≤ ∑ u, -g (ω u)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (U * B ^ 2))) + Real.exp (-t ^ 2 / (2 * (U * B ^ 2))) :=
        add_le_add h1 h2
    _ = 2 * Real.exp (-t ^ 2 / (2 * (U * B ^ 2))) := by ring

theorem sqrt_facts {U R L : ℝ} (hU : 1 ≤ U) (hR : 1 ≤ R) (hlog : 1 ≤ Real.log R) (hL : 0 < L)
    (hUL : U * R ≤ L ^ 2 * Real.log R) (hUR : U ≤ R) :
    U / L ≤ Real.sqrt (U * Real.log R / R) ∧
      U * Real.sqrt R / R ^ 2 ≤ Real.sqrt (U * Real.log R / R) ∧
      U / R ≤ Real.sqrt (U * Real.log R / R) := by
  have hR0 : 0 < R := by linarith
  have hU0 : 0 < U := by linarith
  have hsR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
  have hsR0 : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_div_iff₀ (by positivity) hR0]
    nlinarith
  · rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, hsR,
      div_le_div_iff₀ (by positivity) hR0]
    have h1 : U ≤ R ^ 2 * Real.log R := by nlinarith
    have h2 : U ^ 2 * R * R ≤ U * Real.log R * (R ^ 2) ^ 2 := by
      have : U * (R * R) ≤ R ^ 2 * Real.log R * R ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_div_iff₀ (by positivity) hR0]
    have : U ≤ R * Real.log R := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ U * R)]

theorem grid_index {lx ℓ h W : ℝ} (hh : 0 < h) (h1 : ℓ ≤ lx) (h2 : lx ≤ ℓ + W) :
    ∃ n : ℕ, n ≤ ⌈W / h⌉₊ ∧ ℓ + n * h ≤ lx ∧ lx - (ℓ + n * h) ≤ h := by
  have hq0 : 0 ≤ (lx - ℓ) / h := div_nonneg (by linarith) hh.le
  refine ⟨⌊(lx - ℓ) / h⌋₊, ?_, ?_, ?_⟩
  · refine le_trans (Nat.floor_le_floor ?_) (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_right (by linarith) hh.le
  · have := Nat.floor_le hq0
    rw [le_div_iff₀ hh] at this
    linarith
  · have := Nat.lt_floor_add_one ((lx - ℓ) / h)
    rw [div_lt_iff₀ hh] at this
    linarith

theorem mean_bound_aux {a L C₁ C₃ : ℝ} {F : ℝ → ℂ} (hL : 0 < L) (hF : Measurable F)
    (hC₁ : ∀ y ∈ Set.Ioc a (a + L), ‖F y‖ ≤ C₁)
    (hC₃ : ‖∫ y in a..a + L, F y‖ ≤ C₃) :
    |∫ y, (F y).re ∂unifMeas a L| ≤ max C₃ 0 / L := by
  have hint : IntegrableOn F (Set.Ioc a (a + L)) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hF.aestronglyMeasurable.restrict C₁ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall hC₁
  have hmeq : ∫ y, (F y).re ∂unifMeas a L = L⁻¹ * (∫ y in a..a + L, F y).re := by
    rw [integral_unifMeas hL, smul_eq_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    exact integral_re hint
  rw [hmeq, abs_mul, abs_inv, abs_of_pos hL]
  calc L⁻¹ * |(∫ y in a..a + L, F y).re| ≤ L⁻¹ * ‖∫ y in a..a + L, F y‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hL.le)
    _ ≤ L⁻¹ * max C₃ 0 :=
        mul_le_mul_of_nonneg_left (le_trans hC₃ (le_max_left _ _)) (inv_nonneg.mpr hL.le)
    _ = max C₃ 0 / L := by ring

theorem sum_split_bound {U : ℕ} (F G : ℝ → ℂ) (ω : Fin U → ℝ) (m t M K : ℝ)
    (hF : ∀ u, (F (ω u)).im = 0) (hdev : |∑ u, ((G (ω u)).re - m)| < t) (hm : |m| ≤ M)
    (hlip : ∀ u, ‖F (ω u) - G (ω u)‖ ≤ K) :
    ‖∑ u, F (ω u)‖ ≤ t + U * M + U * K := by
  have h1 : ∑ u, F (ω u) = ((∑ u, (F (ω u)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]; exact hF u
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : ∑ u, (F (ω u)).re = ∑ u, ((G (ω u)).re - m) + U * m +
      ∑ u, ((F (ω u)).re - (G (ω u)).re) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp
  rw [hsplit]
  have h2 : |∑ u, ((F (ω u)).re - (G (ω u)).re)| ≤ U * K := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ u, |(F (ω u)).re - (G (ω u)).re| ≤ ∑ _u : Fin U, K := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← Complex.sub_re]
          exact le_trans (Complex.abs_re_le_norm _) (hlip u)
      _ = U * K := by simp
  have h3 : |(U : ℝ) * m| ≤ U * M := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  calc |∑ u, ((G (ω u)).re - m) + U * m + ∑ u, ((F (ω u)).re - (G (ω u)).re)|
      ≤ |∑ u, ((G (ω u)).re - m)| + |(U : ℝ) * m| + |∑ u, ((F (ω u)).re - (G (ω u)).re)| :=
        abs_add_three _ _ _
    _ ≤ t + U * M + U * K := by linarith

theorem lip_aux {C₂ R y h l : ℝ} {z : ℂ} (hR : 1 ≤ R) (hy0 : 0 ≤ y) (hy : y ≤ 2 * R)
    (hl : |l| ≤ h) (hz : ‖z‖ ≤ C₂ * (1 + |y|) ^ (1 / 2 : ℝ) * |l|) :
    ‖z‖ ≤ max C₂ 0 * (2 * Real.sqrt R) * h := by
  have e1 : (1 + |y|) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt R := by
    rw [← Real.sqrt_eq_rpow, abs_of_nonneg hy0]
    calc Real.sqrt (1 + y) ≤ Real.sqrt (4 * R) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt R := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have e3 : 0 ≤ (1 + |y|) ^ (1 / 2 : ℝ) := by positivity
  calc ‖z‖ ≤ C₂ * (1 + |y|) ^ (1 / 2 : ℝ) * |l| := hz
    _ ≤ max C₂ 0 * (1 + |y|) ^ (1 / 2 : ℝ) * |l| := by gcongr; exact le_max_left _ _
    _ ≤ max C₂ 0 * (2 * Real.sqrt R) * h := by gcongr

theorem sup_block (hD : 3 / 2 < D) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    ∃ C : ℝ, ∃ k₁ : ℕ, ∀ (k U : ℕ) (a L : ℝ), k₁ ≤ k → (2 : ℝ) ^ k ≤ a → a + L ≤ 2 * 2 ^ k →
      0 < L → (U : ℝ) * 2 ^ k ≤ L ^ 2 * Real.log (2 ^ k) → (U : ℝ) ≤ 2 ^ k →
      (Measure.pi fun _ : Fin U => unifMeas a L).real
        {ω | ∃ x : ℝ, 0 < x ∧ C * Real.sqrt (U * Real.log (2 ^ k) / 2 ^ k) <
          ‖∑ u, hInv D cW ϑ (ω u) x‖} ≤ 1 / 4 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hInv_unif hD hcW hϑ0 hϑ1
  obtain ⟨C₂, hC₂⟩ := hInv_lipschitz hD hcW hϑ0 hϑ1
  obtain ⟨C₃, R₀, hC₃⟩ := hInv_mean_bound hD hcW hϑ0 hϑ1
  obtain ⟨C₄, hC₄0, hC₄⟩ := hInv_large hD hcW hϑ0 hϑ1
  obtain ⟨C₅, hC₅0, hC₅⟩ := hInv_small hD hcW hϑ0 hϑ1
  have hlam : 0 < lamExp D := lamExp_pos (by linarith)
  set A : ℝ := 1 / 2 + 1 / (2 * lamExp D) with hA
  have hA0 : 0 < A := by positivity
  set C₂' := max C₂ 0 with hC₂'
  set C₃' := max C₃ 0 with hC₃'
  have hC₂'0 : 0 ≤ C₂' := le_max_right _ _
  have hC₃'0 : 0 ≤ C₃' := le_max_right _ _
  set T : ℝ := 4 * (C₁ + 1) with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop
      (max R₀ (max (Real.exp 1) (8 * (A + 2)))))
  refine ⟨T + C₃' + 2 * C₂' + C₄ + C₅, k₁, fun k U a L hk ha haL hL hULL hUR => ?_⟩
  set R : ℝ := 2 ^ k with hRdef
  have hRk := hk₁ k hk
  have hR₀ : R₀ ≤ R := le_trans (le_max_left _ _) hRk
  have hRe : Real.exp 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRk
  have hRA : 8 * (A + 2) ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRk
  have hR1 : 1 ≤ R := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hRe
  have hR0 : 0 < R := by linarith
  have hlog1 : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le hR0]; exact hRe
  set Cf := T + C₃' + 2 * C₂' + C₄ + C₅ with hCf
  rcases Nat.eq_zero_or_pos U with hU0 | hUpos
  · subst hU0
    have : {ω : Fin 0 → ℝ | ∃ x : ℝ, 0 < x ∧ Cf * Real.sqrt (((0 : ℕ) : ℝ) * Real.log R / R) <
        ‖∑ u, hInv D cW ϑ (ω u) x‖} = ∅ := by
      ext ω; simp
    rw [this]; simp
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hUpos
  have := unifMeas_isProb (a := a) hL
  set μ := unifMeas a L with hμ
  set ν := Measure.pi fun _ : Fin U => μ with hν
  set S : ℝ := Real.sqrt (U * Real.log R / R) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨hQ1, hQ2, hQ3⟩ := sqrt_facts hU1 hR1 hlog1 hL hULL hUR
  set ℓ : ℝ := (D - 1 / (2 * lamExp D)) * Real.log R with hℓ
  set h : ℝ := 1 / R ^ 2 with hh
  have hh0 : 0 < h := by positivity
  set N : ℕ := ⌈A * Real.log R * R ^ 2⌉₊ with hN
  set xg : ℕ → ℝ := fun n => Real.exp (ℓ + n * h) with hxg
  set f : ℝ → ℝ → ℝ := fun x y => (hInv D cW ϑ y x).re with hf
  set t : ℝ := T * S with ht
  set E : ℕ → Set (Fin U → ℝ) :=
    fun n => {ω | t ≤ |∑ u, (f (xg n) (ω u) - ∫ y, f (xg n) y ∂μ)|} with hE
  set Dset := {ω : Fin U → ℝ | ∃ u, ω u ∉ Set.Icc a (a + L)} with hDset
  have hEb : ∀ n, ν.real (E n) ≤ 2 / R ^ 8 := by
    intro n
    have hB : 0 ≤ (C₁ + 1) / Real.sqrt R := by positivity
    have hfb : ∀ y ∈ Set.Icc a (a + L), |f (xg n) y| ≤ (C₁ + 1) / Real.sqrt R := by
      intro y hy
      calc |f (xg n) y| ≤ ‖hInv D cW ϑ y (xg n)‖ := Complex.abs_re_le_norm _
        _ ≤ C₁ / Real.sqrt R := hC₁ R y (xg n) hR1 (by linarith [hy.1]) (Real.exp_pos _)
        _ ≤ (C₁ + 1) / Real.sqrt R := by gcongr; linarith
    have hfm : Measurable (f (xg n)) :=
      Complex.measurable_re.comp (hInv_measurable hD hcW hϑ0 hϑ1 (Real.exp_pos _))
    refine le_trans (hoeffding_two_sided hL hB hfm hfb U (t := t) (by positivity)) ?_
    have hsR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
    have hSq : S ^ 2 = U * Real.log R / R := Real.sq_sqrt (by positivity)
    have hexp : -t ^ 2 / (2 * (U * ((C₁ + 1) / Real.sqrt R) ^ 2)) = -(8 * Real.log R) := by
      rw [ht, mul_pow, hSq, div_pow, hsR, hT]
      field_simp
      ring
    have h8 : Real.exp (8 * Real.log R) = R ^ 8 := by
      rw [show (8 : ℝ) * Real.log R = ((8 : ℕ) : ℝ) * Real.log R by norm_num, Real.exp_nat_mul,
        Real.exp_log hR0]
    rw [hexp, Real.exp_neg, h8, div_eq_mul_inv]
  have hgrid : ν.real (⋃ n ∈ Finset.range (N + 1), E n) ≤ 1 / 4 := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun n _ => hEb n) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN1 : (N : ℝ) < A * Real.log R * R ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlogR : Real.log R ≤ R := Real.log_le_self hR0.le
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ A * R ^ 3 + 2 := by
      push_cast
      have : A * Real.log R * R ^ 2 ≤ A * R * R ^ 2 := by gcongr
      nlinarith
    have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
    have h2 : 8 * (A * R ^ 3 + 2) ≤ R ^ 8 := by
      have : R ^ 4 ≤ R ^ 8 := pow_le_pow_right₀ hR1 (by norm_num)
      nlinarith
    have hR8 : 0 < R ^ 8 := by positivity
    calc ((N + 1 : ℕ) : ℝ) * (2 / R ^ 8) ≤ (A * R ^ 3 + 2) * (2 / R ^ 8) := by gcongr
      _ ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hR8 (by norm_num)]
          linarith
  have hbad : {ω : Fin U → ℝ | ∃ x : ℝ, 0 < x ∧ Cf * S < ‖∑ u, hInv D cW ϑ (ω u) x‖} ⊆
      (⋃ n ∈ Finset.range (N + 1), E n) ∪ Dset := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
    obtain ⟨hnE, hnD⟩ := hcon
    obtain ⟨x, hx, hlt⟩ := hω
    have hmem : ∀ u, ω u ∈ Set.Icc a (a + L) := fun u => by
      by_contra hu; exact hnD ⟨u, hu⟩
    have hyR : ∀ u, R ≤ ω u ∧ ω u ≤ 2 * R := fun u =>
      ⟨by linarith [(hmem u).1], by linarith [(hmem u).2]⟩
    refine absurd hlt (not_lt.mpr ?_)
    have hnorm_sum : ‖∑ u, hInv D cW ϑ (ω u) x‖ ≤ ∑ u, ‖hInv D cW ϑ (ω u) x‖ := norm_sum_le _ _
    by_cases hbig : (D + 1 / 2) * Real.log R < Real.log x
    · have hxb : R ^ (D + 1 / 2) ≤ x := by
        rw [Real.rpow_def_of_pos hR0]
        calc Real.exp (Real.log R * (D + 1 / 2)) ≤ Real.exp (Real.log x) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = x := Real.exp_log hx
      have hs : ∑ u, ‖hInv D cW ϑ (ω u) x‖ ≤ U * (C₄ / R) := by
        calc ∑ u, ‖hInv D cW ϑ (ω u) x‖ ≤ ∑ _u : Fin U, C₄ / R :=
              Finset.sum_le_sum fun u _ => hC₄ R (ω u) x hR1 (hyR u).1 (hyR u).2 hxb
          _ = U * (C₄ / R) := by simp
      calc ‖∑ u, hInv D cW ϑ (ω u) x‖ ≤ U * (C₄ / R) := le_trans hnorm_sum hs
        _ = C₄ * (U / R) := by ring
        _ ≤ C₄ * S := by gcongr
        _ ≤ Cf * S := by gcongr; rw [hCf]; linarith
    by_cases hsmall : Real.log x < ℓ
    · have hxs : x ≤ R ^ (D - 1 / (2 * lamExp D)) := by
        rw [Real.rpow_def_of_pos hR0]
        calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
          _ ≤ Real.exp (Real.log R * (D - 1 / (2 * lamExp D))) :=
              Real.exp_le_exp.mpr (by rw [hℓ] at hsmall; linarith)
      have hs : ∑ u, ‖hInv D cW ϑ (ω u) x‖ ≤ U * (C₅ / R) := by
        calc ∑ u, ‖hInv D cW ϑ (ω u) x‖ ≤ ∑ _u : Fin U, C₅ / R :=
              Finset.sum_le_sum fun u _ => hC₅ R (ω u) x hR1 (hyR u).1 hx hxs
          _ = U * (C₅ / R) := by simp
      calc ‖∑ u, hInv D cW ϑ (ω u) x‖ ≤ U * (C₅ / R) := le_trans hnorm_sum hs
        _ = C₅ * (U / R) := by ring
        _ ≤ C₅ * S := by gcongr
        _ ≤ Cf * S := by gcongr; rw [hCf]; linarith
    push Not at hbig hsmall
    have hW : Real.log x ≤ ℓ + A * Real.log R := by
      rw [hℓ, hA]; linarith
    obtain ⟨n, hnN', hn1, hn2⟩ := grid_index hh0 hsmall hW
    have hnN : n ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine le_trans hnN' (le_of_eq ?_)
      rw [hN, hh, div_div_eq_mul_div, div_one]
    have hxn0 : 0 < xg n := Real.exp_pos _
    have hlogxn : Real.log (xg n) = ℓ + n * h := Real.log_exp _
    have hxnx : xg n ≤ x := by
      rw [← Real.exp_log hx]
      exact Real.exp_le_exp.mpr hn1
    have hxnle : xg n ≤ R ^ (D + 1 / 2) := by
      refine le_trans hxnx ?_
      rw [Real.rpow_def_of_pos hR0, ← Real.exp_log hx]
      exact Real.exp_le_exp.mpr (by linarith)
    have hnotE := hnE n hnN
    simp only [hE, Set.mem_ofPred_eq, not_le] at hnotE
    have hmb := mean_bound_aux (F := fun y => hInv D cW ϑ y (xg n)) hL
      (hInv_measurable hD hcW hϑ0 hϑ1 hxn0)
      (fun y hy => hC₁ R y (xg n) hR1 (le_trans ha hy.1.le) hxn0)
      (hC₃ R a (a + L) (xg n) hR₀ ha (le_add_of_nonneg_right hL.le) haL hxn0 hxnle)
    have hlogd : |Real.log x - Real.log (xg n)| ≤ h := by
      rw [hlogxn, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hfin := sum_split_bound (fun y => hInv D cW ϑ y x) (fun y => hInv D cW ϑ y (xg n)) ω
      (∫ y, f (xg n) y ∂μ) t (C₃' / L) (C₂' * (2 * Real.sqrt R) * h)
      (fun u => hInv_real hD hcW hϑ0 hϑ1 (ω u) hx) hnotE hmb
      (fun u => lip_aux hR1 (le_trans hR0.le (hyR u).1) (hyR u).2 hlogd (hC₂ (ω u) x (xg n) hx hxn0))
    refine le_trans hfin ?_
    have hUm : (U : ℝ) * (C₃' / L) ≤ C₃' * S := by
      calc (U : ℝ) * (C₃' / L) = C₃' * (U / L) := by ring
        _ ≤ C₃' * S := mul_le_mul_of_nonneg_left hQ1 hC₃'0
    have hlast : (U : ℝ) * (C₂' * (2 * Real.sqrt R) * h) ≤ 2 * C₂' * S := by
      have : (U : ℝ) * (C₂' * (2 * Real.sqrt R) * h) = 2 * C₂' * (U * Real.sqrt R / R ^ 2) := by
        rw [hh]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hQ2 (by positivity)
    have hC45 : 0 ≤ (C₄ + C₅) * S := mul_nonneg (add_nonneg hC₄0 hC₅0) hS0
    have hCfS : Cf * S = T * S + C₃' * S + 2 * C₂' * S + (C₄ + C₅) * S := by rw [hCf]; ring
    calc t + U * (C₃' / L) + U * (C₂' * (2 * Real.sqrt R) * h)
        ≤ T * S + C₃' * S + 2 * C₂' * S := by rw [ht]; linarith
      _ ≤ Cf * S := by rw [hCfS]; linarith
  calc ν.real {ω : Fin U → ℝ | ∃ x : ℝ, 0 < x ∧ Cf * S < ‖∑ u, hInv D cW ϑ (ω u) x‖}
      ≤ ν.real ((⋃ n ∈ Finset.range (N + 1), E n) ∪ Dset) := measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ ν.real (⋃ n ∈ Finset.range (N + 1), E n) + ν.real Dset := measureReal_union_le _ _
    _ ≤ 1 / 4 + 0 := add_le_add hgrid (le_of_eq (unif_pi_box hL U))
    _ = 1 / 4 := by ring

end Selberg.RadialEuler
