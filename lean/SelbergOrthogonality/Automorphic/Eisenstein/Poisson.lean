module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def intVec (m : Fin n → ℤ) : Fin n → ℝ := fun j => (m j : ℝ)

def dotR (x y : Fin n → ℝ) : ℝ := ∑ j, x j * y j

def fourierR (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  ∫ x : Fin n → ℝ, f x * exp (-(2 * Real.pi * I * (dotR x y : ℂ)))

def weight1 (t : ℝ) : ℝ := ((1 + |t|) ^ 2)⁻¹

def weight (x : Fin n → ℝ) : ℝ := ∏ j, weight1 (x j)

def periodize (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑' m : Fin n → ℤ, f (x + intVec m)

def toTorus (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => (x i : AddCircle (1 : ℝ))

lemma weight1_pos (t : ℝ) : 0 < weight1 t := by unfold weight1; positivity

lemma weight_pos (x : Fin n → ℝ) : 0 < weight x :=
  Finset.prod_pos fun _ _ => weight1_pos _

lemma summable_weight1 : Summable fun k : ℤ => weight1 (k : ℝ) := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [Real.norm_eq_abs, abs_of_pos (weight1_pos _), weight1, one_div]
  apply inv_anti₀ (by positivity)
  rw [← sq_abs]
  have := abs_nonneg (k : ℝ)
  nlinarith

lemma summable_prod_of_summable {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) :
    Summable fun m : Fin n → ℤ => ∏ j, a (m j) := by
  classical
  refine summable_of_sum_le (c := (∑' k, a k) ^ n)
    (fun m => Finset.prod_nonneg fun j _ => ha _) ?_
  intro u
  calc ∑ m ∈ u, ∏ j, a (m j)
      ≤ ∑ m ∈ Fintype.piFinset (fun j : Fin n => u.image (fun m => m j)), ∏ j, a (m j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rw [Fintype.mem_piFinset]
          intro j
          exact Finset.mem_image_of_mem _ hm
        · intro m _ _
          exact Finset.prod_nonneg fun j _ => ha _
    _ = ∏ j : Fin n, ∑ k ∈ u.image (fun m => m j), a k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _j : Fin n, ∑' k, a k := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact Finset.sum_nonneg fun k _ => ha k
        · intro j _
          exact Summable.sum_le_tsum _ (fun k _ => ha k) hs
    _ = (∑' k, a k) ^ n := by simp

lemma summable_weight_int : Summable fun m : Fin n → ℤ => weight (intVec m) := by
  have h := summable_prod_of_summable (n := n) (fun k => (weight1_pos (k : ℝ)).le) summable_weight1
  simpa only [weight, intVec] using h

lemma weight1_shift_le (t k R : ℝ) (ht : |t| ≤ R) :
    weight1 (t + k) ≤ (1 + R) ^ 2 * weight1 k := by
  unfold weight1
  have hR : 0 ≤ R := (abs_nonneg t).trans ht
  have h1 : 1 + |k| ≤ (1 + |t + k|) * (1 + R) := by
    have : |k| ≤ |t + k| + |t| := by
      have := abs_sub_le (t + k) 0 t
      simp only [sub_zero, add_sub_cancel_left] at this
      calc |k| = |t + k - t| := by ring_nf
        _ ≤ |t + k| + |t| := abs_sub _ _
    nlinarith [abs_nonneg (t + k), abs_nonneg k]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h2 : 0 ≤ 1 + |k| := by positivity
  calc (1 + |k|) ^ 2 ≤ ((1 + |t + k|) * (1 + R)) ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (1 + R) ^ 2 * (1 + |t + k|) ^ 2 := by ring

lemma integrable_weight1 : Integrable weight1 := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [weight1, Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

lemma integrable_weight : Integrable (weight (n := n)) :=
  Integrable.fintype_prod (f := fun _ t => weight1 t) fun _ => integrable_weight1

lemma intVec_add (m m' : Fin n → ℤ) : intVec (m + m') = intVec m + intVec m' := by
  funext j; simp [intVec]

lemma periodize_add_intVec (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    periodize f (x + intVec k) = periodize f x := by
  unfold periodize
  rw [← (Equiv.addLeft k).tsum_eq (fun m : Fin n → ℤ => f (x + intVec m))]
  congr 1 with m
  simp [intVec_add, add_assoc]

lemma isOpenQuotientMap_toTorus : IsOpenQuotientMap (toTorus (n := n)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

lemma continuous_toTorus : Continuous (toTorus (n := n)) :=
  continuous_pi fun i => (continuous_quotient_mk').comp (continuous_apply i)

lemma toTorus_eq_iff {x y : Fin n → ℝ} (h : toTorus x = toTorus y) :
    ∃ k : Fin n → ℤ, y = x + intVec k := by
  have hk : ∀ j, ∃ k : ℤ, (k : ℝ) = y j - x j := by
    intro j
    have hj : ((y j - x j : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have := congrFun h j
      simp only [toTorus] at this
      rw [AddCircle.coe_sub, this, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hj
    exact ⟨m, by simpa using hm⟩
  choose k hk using hk
  exact ⟨k, funext fun j => by simp [intVec, hk j]⟩

lemma toTorus_add_intVec (x : Fin n → ℝ) (m : Fin n → ℤ) :
    toTorus (x + intVec m) = toTorus x := by
  funext i
  simp only [toTorus, intVec, Pi.add_apply, AddCircle.coe_add, add_eq_left]
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨m i, by simp⟩

lemma weight_shift_le (x : Fin n → ℝ) (m : Fin n → ℤ) (R : ℝ) (hx : ∀ j, |x j| ≤ R) :
    weight (x + intVec m) ≤ ((1 + R) ^ 2) ^ n * weight (intVec m) := by
  unfold weight
  calc ∏ j, weight1 ((x + intVec m) j) ≤ ∏ j, ((1 + R) ^ 2 * weight1 (intVec m j)) :=
        Finset.prod_le_prod₀ (fun j _ => (weight1_pos _).le)
          fun j _ => weight1_shift_le (x j) (intVec m j) R (hx j)
    _ = ((1 + R) ^ 2) ^ n * ∏ j, weight1 (intVec m j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {f : (Fin n → ℝ) → ℂ}

lemma continuous_periodize (hf : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * weight x) :
    Continuous (periodize f) := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left h0 (weight_pos 0)
  rw [continuous_iff_continuousAt]
  intro x₀
  have hball : ∀ x ∈ Metric.closedBall x₀ 1, ∀ j, |x j| ≤ ‖x₀‖ + 1 := by
    intro x hx j
    have h1 : ‖x - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using hx
    have h2 : |x j - x₀ j| ≤ 1 := by
      have := norm_le_pi_norm (x - x₀) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    have h3 : |x₀ j| ≤ ‖x₀‖ := by
      have := norm_le_pi_norm x₀ j
      rwa [Real.norm_eq_abs] at this
    have h4 := abs_add_le (x j - x₀ j) (x₀ j)
    rw [sub_add_cancel] at h4
    linarith
  have hcont : ContinuousOn (periodize f) (Metric.closedBall x₀ 1) := by
    refine continuousOn_tsum (u := fun m : Fin n → ℤ =>
      C * (((1 + (‖x₀‖ + 1)) ^ 2) ^ n * weight (intVec m)))
      (fun m => (hf.comp (continuous_id.add continuous_const)).continuousOn) ?_ ?_
    · exact ((summable_weight_int (n := n)).mul_left _).mul_left C
    · intro m x hx
      exact (hC _).trans (mul_le_mul_of_nonneg_left
        (weight_shift_le x m _ (hball x hx)) hC0)
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x₀ one_pos)

lemma exists_torus_lift (hf : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * weight x) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x, F (toTorus x) = periodize f x := by
  have hq := isOpenQuotientMap_toTorus (n := n)
  have hr : ∀ x, periodize f (Function.surjInv hq.surjective (toTorus x)) = periodize f x := by
    intro x
    obtain ⟨k, hk⟩ := toTorus_eq_iff (Function.surjInv_eq hq.surjective (toTorus x)).symm
    rw [hk, periodize_add_intVec]
  refine ⟨⟨fun t => periodize f (Function.surjInv hq.surjective t), ?_⟩, fun x => hr x⟩
  rw [hq.isQuotientMap.continuous_iff]
  have : (fun t => periodize f (Function.surjInv hq.surjective t)) ∘ toTorus = periodize f :=
    funext hr
  rw [this]
  exact continuous_periodize hf hb

lemma mFourier_toTorus (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier m (toTorus x) = exp (2 * Real.pi * I * (dotR (intVec m) x : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [dotR, intVec]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hasSum_integral_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : (Fin n → ℝ) → E} (hφ : Integrable φ) :
    HasSum (fun m : Fin n → ℤ => ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      φ (x + intVec m)) (∫ x, φ x) := by
  let s : (Fin n → ℤ) → Set (Fin n → ℝ) :=
    fun m => {x | ∀ i, x i ∈ Set.Ioc (m i : ℝ) (m i + 1)}
  have hm : ∀ m, MeasurableSet (s m) := by
    intro m
    have : s m = Set.univ.pi fun i => Set.Ioc (m i : ℝ) (m i + 1) := by ext; simp [s]
    rw [this]
    exact MeasurableSet.univ_pi fun i => measurableSet_Ioc
  have hceil : ∀ (m : Fin n → ℤ) (x : Fin n → ℝ) (i : Fin n), x ∈ s m → m i = ⌈x i⌉ - 1 := by
    intro m x i hx
    have h1 := (hx i).1
    have h2 := (hx i).2
    have : ⌈x i⌉ = m i + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    omega
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro m m' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact hne (funext fun i => (hceil m x i hx).trans (hceil m' x i hx').symm)
  have hU : ⋃ m, s m = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
    push_cast
    constructor
    · linarith [Int.ceil_lt_add_one (x i)]
    · linarith [Int.le_ceil (x i)]
  have hsum := hasSum_integral_iUnion hm hd (by rw [hU]; exact hφ.integrableOn)
  rw [hU, Measure.restrict_univ] at hsum
  convert hsum using 1
  funext m
  have hpre : (fun x => x + intVec m) ⁻¹' s m =
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp only [s, intVec, Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_right volume _).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) φ (s m)

lemma mFourierCoeff_lift (hf : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * weight x)
    (F : C(UnitAddTorus (Fin n), ℂ)) (hF : ∀ x, F (toTorus x) = periodize f x)
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = fourierR f (intVec m) := by
  obtain ⟨C, hC⟩ := hb
  let h : (Fin n → ℝ) → ℂ := fun x => UnitAddTorus.mFourier (-m) (toTorus x) * f x
  have hh : Integrable h := by
    refine (integrable_weight.const_mul C).mono'
      (((UnitAddTorus.mFourier (-m)).continuous.comp continuous_toTorus).mul
        hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    calc ‖h x‖ = ‖UnitAddTorus.mFourier (-m) (toTorus x)‖ * ‖f x‖ := norm_mul _ _
      _ ≤ 1 * ‖f x‖ := by
        gcongr
        exact (ContinuousMap.norm_coe_le_norm _ _).trans UnitAddTorus.mFourier_norm.le
      _ ≤ C * weight x := by rw [one_mul]; exact hC x
  have hL : fourierR f (intVec m) = ∫ x, h x := by
    unfold fourierR
    congr 1
    funext x
    simp only [h]
    rw [mFourier_toTorus, mul_comm]
    congr 2
    simp only [dotR, intVec, Pi.neg_apply, Int.cast_neg]
    push_cast
    rw [mul_comm]
    simp [Finset.sum_neg_distrib, mul_comm]
  rw [hL, UnitAddTorus.mFourierCoeff, UnitAddTorus.integral_preimage _ 0]
  have hbox : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext
    simp
  rw [hbox]
  have hpt : ∀ x : Fin n → ℝ, UnitAddTorus.mFourier (-m) (fun i => (x i : AddCircle (1 : ℝ))) •
      F (fun i => (x i : AddCircle (1 : ℝ))) = ∑' k : Fin n → ℤ, h (x + intVec k) := by
    intro x
    have hx : F (fun i => (x i : AddCircle (1 : ℝ))) = periodize f x := hF x
    rw [smul_eq_mul, hx, periodize, ← tsum_mul_left]
    congr 1
    funext k
    simp only [h]
    rw [toTorus_add_intVec]
    rfl
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm]
  · exact (hasSum_integral_box hh).tsum_eq
  · intro k
    exact (hh.comp_add_right _).integrableOn
  · exact (hasSum_integral_box hh.norm).summable

theorem poisson (hf : Continuous f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * weight x)
    (hs : Summable fun m : Fin n → ℤ => fourierR f (intVec m)) (x : Fin n → ℝ) :
    HasSum (fun m : Fin n → ℤ => fourierR f (intVec m) *
      exp (2 * Real.pi * I * (dotR (intVec m) x : ℂ))) (∑' m : Fin n → ℤ, f (x + intVec m)) := by
  obtain ⟨F, hF⟩ := exists_torus_lift hf hb
  have hc : UnitAddTorus.mFourierCoeff F = fun m => fourierR f (intVec m) :=
    funext (mFourierCoeff_lift hf hb F hF)
  have h0 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (hc ▸ hs) (toTorus x)
  rw [hF] at h0
  simpa only [hc, smul_eq_mul, mFourier_toTorus, periodize] using h0

end Selberg.Automorphic.Eisenstein
