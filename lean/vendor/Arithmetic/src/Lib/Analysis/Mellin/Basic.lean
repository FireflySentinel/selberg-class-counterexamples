module

public import Mathlib

@[expose] public section

open Complex MeasureTheory Set
open scoped ENNReal

theorem MeasureTheory.integrable_tsum_of_summable_integral_norm {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] [NormedAddCommGroup E] [CompleteSpace E] {F : ι → α → E}
    (integrable : ∀ i, Integrable (F i) μ) (summable : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨.tsum fun i => (integrable i).aestronglyMeasurable, ?_⟩
  calc ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ
      ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i => (integrable i).aestronglyMeasurable.enorm
    _ = ∑' i, ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) :=
        tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (integrable i)).symm
    _ < ⊤ := summable.tsum_ofReal_lt_top

theorem MeasureTheory.Integrable.tsum_mul_comp_sub {ι : Type*} [Countable ι] {W : ℝ → ℂ}
    (hW : Integrable W) {a : ι → ℂ} (ha : Summable a) (v : ι → ℝ) :
    (Integrable fun u => ∑' i, a i * W (v i - u)) ∧
      ∫ u, ∑' i, a i * W (v i - u) = (∑' i, a i) * ∫ u, W u := by
  have integrable (i) := (hW.comp_sub_left (v i)).const_mul (a i)
  have summable : Summable fun i => ∫ u, ‖a i * W (v i - u)‖ := by
    simpa [integral_const_mul, integral_sub_left_eq_self (‖W ·‖)] using ha.norm.mul_right _
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_const_mul,
    integral_sub_left_eq_self, tsum_mul_right]

section Unfolding

variable {G α : Type*} [AddGroup G] [Countable G] [AddAction G α] [MeasurableSpace α]
  [MeasurableConstVAdd G α]

theorem Measurable.exists_tsum_vadd_eq_one {f : α → ℝ} (hf : Measurable f)
    (summable : ∀ x, Summable fun g : G => f (g +ᵥ x)) (ne : ∀ x, ∃ g : G, f (g +ᵥ x) ≠ 0) :
    ∃ h : α → ℝ≥0∞, Measurable h ∧ ∀ x, ∑' g : G, h (-g +ᵥ x) = 1 := by
  let Ω (x) := ∑' g : G, ‖f (g +ᵥ x)‖ₑ
  let h (x) := ‖f x‖ₑ * (Ω x)⁻¹
  have invariant (g : G) (x) : Ω (g +ᵥ x) = Ω x := by
    simp [Ω, add_vadd, ← (Equiv.addRight g).tsum_eq fun g => ‖f (g +ᵥ x)‖ₑ]
  refine ⟨h, hf.enorm.mul (Measurable.tsum (by fun_prop)).inv,
    fun x => ((Equiv.neg G).tsum_eq fun g => h (g +ᵥ x)).trans ?_⟩
  simp only [h, invariant, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (by simpa using ne x)
    (tsum_enorm_ne_top_iff_summable_norm.2 (summable x).norm)

variable {ι : Type*} [Countable ι] (T : ι → α ≃ᵐ α) {μ : Measure α}
  (preserving : ∀ i, MeasurePreserving (T i) μ μ) {h : α → ℝ≥0∞} (hh : Measurable h)
  (unity : ∀ x, ∑' i, h ((T i).symm x) = 1)
include preserving hh unity

theorem MeasureTheory.Measure.sum_map_withDensity :
    sum (fun i => (μ.withDensity h).map (T i)) = μ := by
  ext s hs
  have translate (i) : (μ.withDensity h).map (T i) s = ∫⁻ x in s, h ((T i).symm x) ∂μ := by
    rw [← (preserving i).setLIntegral_comp_preimage hs (by fun_prop), (T i).map_apply,
      withDensity_apply _ ((T i).measurable hs)]
    simp
  calc _ = ∑' i, ∫⁻ x in s, h ((T i).symm x) ∂μ := by simp [Measure.sum_apply _ hs, translate]
    _ = ∫⁻ x in s, ∑' i, h ((T i).symm x) ∂μ := (lintegral_tsum (by fun_prop)).symm
    _ = μ s := by simp [unity]

theorem MeasureTheory.Integrable.tsum_comp_withDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : α → E} (hf : Integrable f μ) :
    Integrable (fun x => ∑' i, f (T i x)) (μ.withDensity h) ∧
      ∫ x, ∑' i, f (T i x) ∂μ.withDensity h = ∫ x, f x ∂μ := by
  set ρ := μ.withDensity h
  have tiling : .sum (fun i => ρ.map (T i)) = μ :=
    Measure.sum_map_withDensity T preserving hh unity
  rw [← tiling] at hf ⊢
  obtain ⟨integrable, summable⟩ :
      (∀ i, Integrable (fun x => f (T i x)) ρ) ∧ Summable fun i => ∫ x, ‖f (T i x)‖ ∂ρ := by
    simpa [integrable_sum_measure_iff, integrable_map_equiv, integral_map_equiv] using! hf
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_sum_measure hf,
    integral_map_equiv]

end Unfolding

section Quotient

variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A] (p : Γ →+ A)

noncomputable def AddMonoidHom.periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : A → E) : A ⧸ p.range → E :=
  Quotient.lift (fun a => ∑' γ, g (p γ + a)) fun a b same => by
    obtain ⟨γ, eq⟩ := QuotientAddGroup.leftRel_apply.1 same
    simp [← (Equiv.addRight γ).tsum_eq fun γ => g (p γ + a), eq, add_assoc]

theorem AddMonoidHom.periodize_mul (g : A → ℂ) (F : A ⧸ p.range → ℂ) :
    p.periodize (fun a => g a * F a) = p.periodize g * F :=
  funext <| Quotient.ind fun a => by
    simp [periodize, tsum_mul_right, (QuotientAddGroup.eq_zero_iff _).2, QuotientAddGroup.mk]

variable [MeasurableSpace A] [MeasurableAdd A] [MeasurableNeg A] {H : AddSubgroup A}

open QuotientAddGroup (measurable_coe)

attribute [fun_prop] measurable_coe

instance : MeasurableAdd (A ⧸ H) where
  measurable_const_add := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_const_add b))
  measurable_add_const := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_add_const b))

instance : MeasurableNeg (A ⧸ H) :=
  ⟨measurable_from_quotient.2 (measurable_coe.comp measurable_neg)⟩

theorem AddMonoidHom.exists_invariant_measure_integral_periodize [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f : A → ℝ} (hf : Measurable f)
    (summable : ∀ a, Summable fun γ => f (p γ + a)) (ne : ∀ a, ∃ γ, f (p γ + a) ≠ 0) :
    ∃ ν : Measure (A ⧸ p.range), ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
      ∀ g : A → ℂ, Measurable g → Integrable g μ →
        Integrable (p.periodize g) ν ∧ ∫ x, p.periodize g x ∂ν = ∫ a, g a ∂μ := by
  let : AddAction Γ A := .compHom A p
  have : MeasurableConstVAdd Γ A := ⟨fun γ => measurable_const_add (p γ)⟩
  have preserving (γ) := measurePreserving_add_left μ (p γ)
  obtain ⟨h, hh, unity : ∀ a, ∑' γ, h (p (-γ) + a) = 1⟩ := hf.exists_tsum_vadd_eq_one summable ne
  let ρ := μ.withDensity h
  let ν : Measure (A ⧸ p.range) := ρ.map (↑)
  have reflect (b : A) : MeasurePreserving ((b : A ⧸ p.range) - ·) ν ν := by
    refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
    let g (a : A) := h a * F a
    have translates (a : A) : F a = ∑' γ, g (p (-γ) + a) := by
      simp [g, (QuotientAddGroup.eq_zero_iff _).2, ENNReal.tsum_mul_right, unity, -map_neg]
    calc ∫⁻ x, F x ∂ν.map ((b : A ⧸ p.range) - ·)
      _ = ∫⁻ a, F (b - a : A) ∂ρ := by
          rw [lintegral_map hF (by fun_prop), lintegral_map (by fun_prop) measurable_coe]
          rfl
      _ = ∫⁻ a, ∑' γ, g (b - (p γ + a)) ∂ρ := by
          simp only [translates, map_neg, neg_add_eq_sub, sub_add_eq_sub_sub_swap]
      _ = ∫⁻ a, g (b - a) ∂μ := by
          rw [lintegral_tsum (by fun_prop),
            ← Measure.sum_map_withDensity .vadd preserving hh unity, lintegral_sum_measure]
          exact tsum_congr fun γ => (lintegral_map_equiv (g <| b - ·) (.vadd γ)).symm
      _ = ∫⁻ a, g a ∂μ := lintegral_sub_left_eq_self ..
      _ = ∫⁻ x, F x ∂ν := by
          rw [lintegral_map hF measurable_coe,
            lintegral_withDensity_eq_lintegral_mul μ hh (by fun_prop)]
          rfl
  have neg : MeasurePreserving Neg.neg ν ν := by simpa using reflect 0
  have add (b : A) : ν.map ((b : A ⧸ p.range) + ·) = ν := by
    simpa [Function.comp_def] using ((reflect b).comp neg).map_eq
  refine ⟨ν, ⟨Quotient.ind add⟩, ⟨neg.map_eq⟩, fun g hg integrable => ?_⟩
  have measurable : AEStronglyMeasurable (p.periodize g) ν :=
    (measurable_from_quotient.2 (.tsum (by fun_prop))).aestronglyMeasurable
  rw [integrable_map_measure measurable (by fun_prop), integral_map (by fun_prop) measurable]
  exact integrable.tsum_comp_withDensity .vadd preserving hh unity

end Quotient

theorem mellin_comp_exp (f : ℝ → ℂ) (z : ℂ) :
    (MellinConvergent f z ↔ Integrable fun x : ℝ => f x.exp * exp (z * x)) ∧
      mellin f z = ∫ x : ℝ, f x.exp * exp (z * x) := by
  have integrand (x : ℝ) : x.exp • (x.exp : ℂ) ^ (z - 1) • f x.exp = f x.exp * exp (z * x) := by
    rw [cpow_def_of_ne_zero (by simp), ← ofReal_log x.exp_nonneg, Real.log_exp]
    simp [mul_sub, exp_sub, mul_comm z, field]
  simp only [MellinConvergent, mellin, ← integrable_comp_exp, ← integral_comp_exp, integrand,
    and_self]

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {φ : α → ℂ} {s : ℂ} {a b : ℝ}

theorem Complex.hasDerivAt_integral_of_norm_le {F : ℂ → α → ℂ}
    (entire : ∀ u, Differentiable ℂ (F · u)) (hF : ∀ z, AEStronglyMeasurable (F z) ν)
    {B : α → ℝ} (hB : Integrable B ν) {U : Set ℂ} (hU : U ∈ nhds s)
    (le : ∀ᵐ u ∂ν, ∀ z ∈ U, ‖F z u‖ ≤ B u) :
    Integrable (fun u => deriv (F · u) s) ν ∧
      HasDerivAt (∫ u, F · u ∂ν) (∫ u, deriv (F · u) s ∂ν) s := by
  let F' (z u) := deriv (F · u) z
  have hF' : AEStronglyMeasurable (F' s) ν :=
    aestronglyMeasurable_of_tendsto_ae _ (fun z => ((hF z).sub (hF s)).const_smul (z - s)⁻¹)
      (.of_forall fun u => (entire u s).hasDerivAt.tendsto_slope)
  obtain ⟨r, pos, inside⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have cauchy : ∀ᵐ u ∂ν, ∀ z ∈ Metric.ball s (r / 2), ‖F' z u‖ ≤ B u / (r / 2) := by
    filter_upwards [le] with u le z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos pos) (entire u).diffContOnCl
      fun w (hw : dist w z = r / 2) => le w (inside ?_)
    grw [Metric.mem_closedBall, dist_triangle w z s, hw, Metric.mem_ball.1 hz, add_halves]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (half_pos pos))
    (.of_forall hF) (hB.mono' (hF s) (le.mono fun u le => le s (mem_of_mem_nhds hU))) hF' cauchy
    (hB.div_const _) (.of_forall fun u z _ => (entire u z).hasDerivAt)

theorem Complex.convexOn_norm_mul_exp (c : ℂ) (t : ℝ) :
    ConvexOn ℝ univ fun σ : ℝ => ‖c * exp (σ * t)‖ := by
  simpa [norm_exp] using (convexOn_exp.comp_linearMap (.mulRight ℝ t)).smul (norm_nonneg c)

theorem norm_integral_mul_exp_le {φ : α → ℝ} (nonneg : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Icc a b) :
    ‖∫ u, φ u * exp (s * X u) ∂ν‖ ≤
      max (∫ u, φ u * exp (a * X u) ∂ν).re (∫ u, φ u * exp (b * X u) ∂ν).re := by
  obtain ⟨p, q, hp, hq, one, eq⟩ := Icc_subset_segment hs
  let F (z : ℂ) (u) := ‖φ u * exp (z * X u)‖
  have convex (u) : F s u ≤ p * F a u + q * F b u := by
    simpa [F, norm_exp, ← eq] using (convexOn_norm_mul_exp (φ u) (X u)).2 trivial trivial hp hq one
  have positive (t : ℝ) : ∫ u, φ u * exp (t * X u) ∂ν = ∫ u, F t u ∂ν := by
    simp [F, ← integral_complex_ofReal, norm_exp, abs_of_nonneg, nonneg]
  have left := ha.norm.const_mul p
  have right := hb.norm.const_mul q
  grw [norm_integral_le_of_norm_le (left.add right) (.of_forall convex), integral_add' left right,
    integral_const_mul, integral_const_mul, positive, positive]
  exact Convex.combo_le_max _ _ hp hq one

variable (hX : Measurable X)
include hX

theorem aestronglyMeasurable_of_mul_exp (hφ : Integrable (fun u => φ u * exp (s * X u)) ν) :
    AEStronglyMeasurable φ ν := by
  simpa [mul_assoc, ← exp_add] using hφ.1.fun_mul (g := fun u => exp (-(s * X u))) (by fun_prop)

theorem hasDerivAt_integral_mul_exp (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Ioo a b) :
    Integrable (fun u => X u * φ u * exp (s * X u)) ν ∧
      HasDerivAt (fun s => ∫ u, φ u * exp (s * X u) ∂ν) (∫ u, X u * φ u * exp (s * X u) ∂ν) s := by
  have measurable : AEStronglyMeasurable φ ν := aestronglyMeasurable_of_mul_exp hX ha
  let F (z : ℂ) (u) := φ u * exp (z * X u)
  have dominated (u z) (hz : z.re ∈ Icc a b) : ‖F z u‖ ≤ max ‖F a u‖ ‖F b u‖ := by
    simpa [F, norm_exp] using
      (convexOn_norm_mul_exp (φ u) (X u)).le_max_of_mem_Icc trivial trivial hz
  have derivative (u) : deriv (F · u) s = X u * φ u * exp (s * X u) := by simp [F, field]
  simpa only [derivative] using hasDerivAt_integral_of_norm_le (F := F) (by fun_prop) (by fun_prop)
    (ha.norm.sup hb.norm) (continuous_re.continuousAt (Icc_mem_nhds hs.1 hs.2))
    (.of_forall dominated)

theorem differentiable_integral_mul_exp
    (right : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp (s * X u)) ν)
    (left : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp ((1 - s) * X u)) ν) :
    Differentiable ℂ fun s => ∫ u, φ u * exp (s * X u) ∂ν := by
  intro s
  obtain ⟨b, large, strip⟩ : ∃ b > 1, s.re ∈ Ioo (1 - b) b := ⟨|s.re| + 2, by grind⟩
  exact (hasDerivAt_integral_mul_exp hX (by simpa using left b large) (right b large)
    strip).2.differentiableAt
