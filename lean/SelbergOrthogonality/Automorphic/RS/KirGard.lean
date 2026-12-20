module

public import SelbergOrthogonality.Automorphic.RS.KirT
public import SelbergOrthogonality.Automorphic.Measure.GLReal
public import SelbergOrthogonality.Automorphic.RS.WhitBound
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import SelbergOrthogonality.Automorphic.Arch.Lie
public import SelbergOrthogonality.Automorphic.RSGlobal.SmoothAuto
public import SelbergOrthogonality.Automorphic.Arch.WhitU
public import SelbergOrthogonality.Automorphic.Arch.KirSmoothVec

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Measure

variable {n : ℕ} {V W : Submodule ℂ (AdelicGL n → ℂ)} {φ : AdelicGL n → ℂ} {τ : ℝ}

theorem integrable_gard (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) :
    Integrable (fun g => α g • kirRepL hK g v) (haarR n) :=
  (hα.smul (continuous_kirRepL hK v)).integrable_of_hasCompactSupport (hαc.smul_right)

def gardL (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) : KirH φ →ₗ[ℂ] KirH φ where
  toFun v := ∫ g, α g • kirRepL hK g v ∂haarR n
  map_add' v w := by
    rw [← integral_add (integrable_gard hK hα hαc v) (integrable_gard hK hα hαc w)]
    congr 1
    funext g
    rw [map_add, smul_add]
  map_smul' c v := by
    rw [RingHom.id_apply, ← integral_smul]
    congr 1
    funext g
    rw [map_smul, smul_comm]

theorem norm_gardL_le (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) :
    ‖gardL hK hα hαc v‖ ≤ (∫ g, ‖α g‖ ∂haarR n) * ‖v‖ := by
  show ‖∫ g, α g • kirRepL hK g v ∂haarR n‖ ≤ _
  calc ‖∫ g, α g • kirRepL hK g v ∂haarR n‖ ≤ ∫ g, ‖α g • kirRepL hK g v‖ ∂haarR n :=
        norm_integral_le_integral_norm _
    _ = ∫ g, ‖α g‖ * ‖v‖ ∂haarR n := by
        congr 1
        funext g
        rw [norm_smul, norm_kirRepL]
    _ = (∫ g, ‖α g‖ ∂haarR n) * ‖v‖ := integral_mul_const _ _

def gard (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) : KirH φ →L[ℂ] KirH φ :=
  (gardL hK hα hαc).mkContinuous (∫ g, ‖α g‖ ∂haarR n) (norm_gardL_le hK hα hαc)

theorem gard_apply (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) :
    gard hK hα hαc v = ∫ g, α g • kirRepL hK g v ∂haarR n := rfl

theorem KirHyp.exists_inv (hK : KirHyp V W φ τ) :
    ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      U ≤ Reduce.Kf n ∧ ∀ ψ ∈ TrSpan φ, ∀ h ∈ U, rightFinite h ψ = ψ := by
  obtain ⟨U, hUo, hU⟩ := (hK.rep.1 φ hK.mem).locallyConstant
  refine ⟨U ⊓ Reduce.Kf n, hUo.inter Reduce.isOpen_Kf, inf_le_right, ?_⟩
  let R : Submodule ℂ (AdelicGL n → ℂ) :=
    { carrier := {ψ | ∀ h ∈ U, rightFinite h ψ = ψ}
      add_mem' := fun {a b} ha hb h hh => by
        funext x
        simp only [rightFinite, Pi.add_apply]
        rw [show a (x.1, x.2 * h) = rightFinite h a x from rfl, ha h hh,
          show b (x.1, x.2 * h) = rightFinite h b x from rfl, hb h hh]
      zero_mem' := fun h _ => rfl
      smul_mem' := fun c a ha h hh => by
        funext x
        simp only [rightFinite, Pi.smul_apply]
        rw [show a (x.1, x.2 * h) = rightFinite h a x from rfl, ha h hh] }
  have hA : ArchSpan φ ≤ R := archSpan_le hU
    (fun ψ hψ X h hh => by
      funext x
      have e : (fun t : ℝ => ψ (x.1 * expGL (t • X), x.2 * h)) =
          fun t => ψ (x.1 * expGL (t • X), x.2) :=
        funext fun t => congrFun (hψ h hh) (x.1 * expGL (t • X), x.2)
      show deriv (fun t : ℝ => ψ (x.1 * expGL (t • X), x.2 * h)) 0 = _
      rw [e]
      rfl)
    (fun ψ hψ k _ h hh => by
      funext x
      have e := congrFun (hψ h hh) (x.1 * k, x.2)
      exact e)
  have hT : TrSpan φ ≤ R := by
    rw [TrSpan, Submodule.span_le]
    rintro _ ⟨g, χ, hχ, rfl⟩ h hh
    funext x
    exact congrFun (hA hχ h hh) (x.1 * g, x.2)
  exact fun ψ hψ h hh => hT hψ h (Subgroup.mem_inf.mp hh).1

theorem absSum_le_realHeight (g : GL (Fin n) ℝ) :
    Reduce.absSum (g : Matrix (Fin n) (Fin n) ℝ) ≤ realHeight g := by
  rw [Reduce.realHeight_eq]
  linarith [Reduce.absSum_nonneg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)]

theorem finite_rat_mem_compact {D : Set (AdelicGL n)} (hD : IsCompact D) :
    {δ : GL (Fin n) ℚ | rationalPoint δ ∈ D}.Finite := by
  have hDf : IsCompact (Prod.snd '' D) := hD.image continuous_snd
  obtain ⟨T, hT⟩ := hDf.elim_finite_subcover
    (fun t : GL (Fin n) FiniteAdeles => (fun y => t⁻¹ * y) ⁻¹' (Reduce.Kf n : Set _))
    (fun t => Reduce.isOpen_Kf.preimage (continuous_const.mul continuous_id))
    (fun y _ => mem_iUnion.mpr ⟨y, by
      show y⁻¹ * y ∈ Reduce.Kf n
      rw [inv_mul_cancel]
      exact (Reduce.Kf n).one_mem⟩)
  have hDr : IsCompact (Prod.fst '' D) := hD.image continuous_fst
  obtain ⟨R, hR⟩ := hDr.exists_bound_of_continuousOn
    (Reduce.continuous_realHeight (n := n)).continuousOn
  have hfin : ∀ t ∈ T, {δ : GL (Fin n) ℚ | rationalPoint δ ∈ D ∧
      t⁻¹ * Reduce.ratGL n δ ∈ Reduce.Kf n}.Finite := by
    intro t _
    by_cases hne : ∃ δ₀ : GL (Fin n) ℚ, rationalPoint δ₀ ∈ D ∧ t⁻¹ * Reduce.ratGL n δ₀ ∈ Reduce.Kf n
    · obtain ⟨δ₀, -, hδ₀K⟩ := hne
      set g₀ : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) δ₀ with hg₀
      have hfinE := finite_absSum_le (1 : GL (Fin n) ℝ)
        (Reduce.absSum ((g₀⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * R)
      refine (hfinE.image fun ε => δ₀ * Reduce.intGL n ε).subset ?_
      rintro δ ⟨hδD, hδK⟩
      have hK : Reduce.ratGL n (δ₀⁻¹ * δ) ∈ Reduce.Kf n := by
        have := mul_mem (inv_mem hδ₀K) hδK
        rw [map_mul, map_inv]
        simpa [mul_assoc] using this
      obtain ⟨ε, hε⟩ := exists_intGL_of_mem_Kf hK
      refine ⟨ε, ?_, show δ₀ * Reduce.intGL n ε = δ by rw [hε, mul_inv_cancel_left]⟩
      show Reduce.absSum ((Reduce.intGLR n ε * 1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ _
      rw [mul_one, ← Reduce.map_intGL_real, hε, map_mul, map_inv, Units.val_mul]
      have hb : Reduce.absSum ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) δ :
          GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ R := by
        refine (absSum_le_realHeight _).trans ?_
        have h1 : ‖realHeight (rationalPoint δ).1‖ ≤ R := hR _ ⟨rationalPoint δ, hδD, rfl⟩
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans h1
      exact (Reduce.absSum_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hb (Reduce.absSum_nonneg _))
    · refine Set.finite_empty.subset fun δ hδ => absurd ⟨δ, hδ⟩ hne
  refine (T.finite_toSet.biUnion hfin).subset fun δ hδ => ?_
  obtain ⟨t, ht, hmem⟩ := mem_iUnion₂.mp (hT ⟨rationalPoint δ, hδ, rfl⟩)
  exact mem_iUnion₂.mpr ⟨t, ht, hδ, hmem⟩

theorem tsum_indicator_le_card {E₁ : Set (AdelicGL n)} {D : Set (GL (Fin n) ℚ)}
    (hD : D.Finite)
    (hDE : ∀ γ γ₀ : GL (Fin n) ℚ, ∀ x : AdelicGL n, γ⁻¹ • x ∈ E₁ → γ₀⁻¹ • x ∈ E₁ →
      γ⁻¹ * γ₀ ∈ D) (x : AdelicGL n) :
    ∑' γ : GL (Fin n) ℚ, E₁.indicator (fun _ => (1 : ENNReal)) (γ⁻¹ • x) ≤ hD.toFinset.card := by
  by_cases hA : ∃ γ₀ : GL (Fin n) ℚ, γ₀⁻¹ • x ∈ E₁
  · obtain ⟨γ₀, hγ₀⟩ := hA
    set B := (fun d => γ₀ * d⁻¹) '' D with hBd
    have hB : B.Finite := hD.image _
    have hle : ∀ γ, E₁.indicator (fun _ => (1 : ENNReal)) (γ⁻¹ • x) ≤
        B.indicator (fun _ => (1 : ENNReal)) γ := by
      intro γ
      by_cases hγ : γ⁻¹ • x ∈ E₁
      · rw [indicator_of_mem hγ, indicator_of_mem]
        exact ⟨γ⁻¹ * γ₀, hDE γ γ₀ x hγ hγ₀, by group⟩
      · rw [indicator_of_notMem hγ]
        exact bot_le
    calc ∑' γ, E₁.indicator (fun _ => (1 : ENNReal)) (γ⁻¹ • x)
        ≤ ∑' γ, B.indicator (fun _ => (1 : ENNReal)) γ := ENNReal.tsum_le_tsum hle
      _ = ∑ γ ∈ hB.toFinset, B.indicator (fun _ => (1 : ENNReal)) γ := by
          refine tsum_eq_sum fun γ hγ => ?_
          rw [Set.Finite.mem_toFinset] at hγ
          exact indicator_of_notMem hγ _
      _ = hB.toFinset.card := by
          rw [Finset.sum_congr rfl fun γ hγ => indicator_of_mem
            ((Set.Finite.mem_toFinset hB).mp hγ) _]
          simp
      _ ≤ hD.toFinset.card := by
          have : hB.toFinset ⊆ hD.toFinset.image fun d => γ₀ * d⁻¹ := by
            intro γ hγ
            obtain ⟨d, hd, rfl⟩ := (Set.Finite.mem_toFinset hB).mp hγ
            exact Finset.mem_image.mpr ⟨d, (Set.Finite.mem_toFinset hD).mpr hd, rfl⟩
          exact_mod_cast (Finset.card_le_card this).trans Finset.card_image_le
  · push Not at hA
    simp only [indicator_of_notMem (hA _), tsum_zero]
    exact bot_le

theorem lintegral_haar1_le' {E₁ : Set (AdelicGL n)} (D : Finset (GL (Fin n) ℚ))
    (hD : ∀ δ : GL (Fin n) ℚ, rationalPoint δ ∈
      (fun p : AdelicGL n × AdelicGL n => p.1 * p.2⁻¹) '' (E₁ ×ˢ E₁) → δ ∈ D)
    (hEm : MeasurableSet E₁) (f : AdelicGL n → ENNReal) (hf : Measurable f)
    (hfinv : ∀ (γ : GL (Fin n) ℚ) (x : AdelicGL n), f (rationalPoint γ * x) = f x) :
    ∫⁻ x in E₁, f x ∂haar1 n ≤ D.card * ∫⁻ x, f x ∂rsMeasure n := by
  have hDf : (D : Set (GL (Fin n) ℚ)).Finite := D.finite_toSet
  have hDE : ∀ γ γ₀ : GL (Fin n) ℚ, ∀ x : AdelicGL n, γ⁻¹ • x ∈ E₁ → γ₀⁻¹ • x ∈ E₁ →
      γ⁻¹ * γ₀ ∈ (D : Set (GL (Fin n) ℚ)) := by
    intro γ γ₀ x h1 h2
    refine hD _ ⟨(γ⁻¹ • x, γ₀⁻¹ • x), ⟨h1, h2⟩, ?_⟩
    simp only [smul_def, mul_inv_rev, ← rationalHom_apply, map_mul, map_inv]
    group
  rw [← lintegral_indicator hEm, isFundamentalDomain_haar1.lintegral_eq_tsum']
  have e : ∀ γ : GL (Fin n) ℚ, ∫⁻ x in fundA n, E₁.indicator f (γ⁻¹ • x) ∂haar1 n =
      ∫⁻ x in fundA n, E₁.indicator (fun _ => (1 : ENNReal)) (γ⁻¹ • x) * f x ∂haar1 n := by
    intro γ
    refine lintegral_congr fun x => ?_
    by_cases h : γ⁻¹ • x ∈ E₁
    · rw [indicator_of_mem h, indicator_of_mem h, one_mul, smul_def, hfinv]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  simp_rw [e]
  have hmeas : ∀ γ : GL (Fin n) ℚ, AEMeasurable
      (fun x => E₁.indicator (fun _ => (1 : ENNReal)) (γ⁻¹ • x) * f x)
      ((haar1 n).restrict (fundA n)) := fun γ =>
    (((measurable_const.indicator hEm).comp (measurable_const_smul γ⁻¹)).mul hf).aemeasurable
  rw [← lintegral_tsum hmeas]
  simp_rw [ENNReal.tsum_mul_right]
  rw [rsMeasure, ← lintegral_const_mul _ hf]
  refine lintegral_mono fun x => ?_
  have hx := tsum_indicator_le_card hDf hDE x
  rw [Finset.finite_toSet_toFinset] at hx
  gcongr

theorem lintegral_haar1_le {E₁ : Set (AdelicGL n)} (hE : IsCompact E₁) :
    ∃ N : ℕ, ∀ f : AdelicGL n → ENNReal, Measurable f →
      (∀ (γ : GL (Fin n) ℚ) (x : AdelicGL n), f (rationalPoint γ * x) = f x) →
      ∫⁻ x in E₁, f x ∂haar1 n ≤ N * ∫⁻ x, f x ∂rsMeasure n := by
  have hP : IsCompact ((fun p : AdelicGL n × AdelicGL n => p.1 * p.2⁻¹) '' (E₁ ×ˢ E₁)) :=
    (hE.prod hE).image (continuous_fst.mul continuous_snd.inv)
  have hD := finite_rat_mem_compact hP
  exact ⟨hD.toFinset.card, lintegral_haar1_le' hD.toFinset
    (fun δ hδ => (Set.Finite.mem_toFinset hD).mpr hδ) hE.isClosed.measurableSet⟩

theorem continuous_scal_fun {X : Type*} [TopologicalSpace X] {c : X → ℝ} {g : X → GL (Fin n) ℝ}
    (hc : Continuous c) (hc0 : ∀ x, c x ≠ 0) (hg : Continuous g) :
    Continuous fun x => scal (c x) (g x) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have e : (Units.val ∘ fun x => scal (c x) (g x)) =
        fun x => c x • ((g x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      funext fun x => val_scal (hc0 x) (g x)
    rw [e]
    exact hc.smul (Units.continuous_val.comp hg)
  · have e : (fun x => ↑(scal (c x) (g x))⁻¹ : X → Matrix (Fin n) (Fin n) ℝ) =
        fun x => (c x)⁻¹ • (((g x)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      funext fun x => val_inv_scal (hc0 x) (g x)
    rw [e]
    exact (hc.inv₀ hc0).smul (Units.continuous_coe_inv.comp hg)

theorem continuous_toOne' : Continuous (toOne (n := n)) := by
  refine Continuous.prodMk ?_ continuous_snd
  exact continuous_scal_fun
    (continuous_adNorm.rpow_const fun x => Or.inl (adNorm_pos x).ne')
    (fun x => (Real.rpow_pos_of_pos (adNorm_pos x) _).ne') continuous_fst

theorem scA_zero (x : AdelicGL n) : scA 0 x = x := by
  unfold scA
  rw [Real.exp_zero]
  ext1
  · ext1
    rw [val_scal one_ne_zero, one_smul]
  · rfl

theorem toOne_scA_of_one (hn : 0 < n) {g : AdelicGL n} (hg : adNorm g = 1) (u : ℝ) :
    toOne (scA u g) = g := by
  rw [toOne_eq_scA, adNorm_scA, hg, mul_one, Real.log_exp, scA_scA]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show -((n : ℝ) * u / n) + u = 0 by field_simp; ring, scA_zero]

theorem exists_adNorm_bounds {Y : Set (AdelicGL n)} (hY : IsCompact Y) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ y ∈ Y, a ≤ adNorm y ∧ adNorm y ≤ b := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, le_rfl, fun y hy => hy.elim⟩
  obtain ⟨ya, hya, hmin⟩ := hY.exists_isMinOn hne continuous_adNorm.continuousOn
  obtain ⟨yb, hyb, hmax⟩ := hY.exists_isMaxOn hne continuous_adNorm.continuousOn
  exact ⟨adNorm ya, adNorm yb, adNorm_pos ya, hmin hyb, fun y hy => ⟨hmin hy, hmax hy⟩⟩

theorem lintegral_haarA_le' (hn : 0 < n) {E : Set (AdelicGL n)} (hE : IsCompact E) {a b : ℝ}
    (ha : 0 < a) (hab : ∀ y ∈ E, a ≤ adNorm y ∧ adNorm y ≤ b) (f : AdelicGL n → ENNReal)
    (hf : Measurable f) (hfinv : ∀ u x, f (scA u x) = f x) :
    ∫⁻ x in E, f x ∂haarA n ≤
      ENNReal.ofReal (Real.log b / n - Real.log a / n) * ∫⁻ x in toOne '' E, f x ∂haar1 n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hEm : MeasurableSet E := hE.isClosed.measurableSet
  have hE1 : IsCompact (toOne '' E) := hE.image continuous_toOne'
  have hE1m : MeasurableSet (toOne '' E) := hE1.isClosed.measurableSet
  rw [← lintegral_indicator hEm, lintegral_haarA hn (hf.indicator hEm),
    ← lintegral_indicator hE1m, ← lintegral_const_mul _ (hf.indicator hE1m)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_adNorm_haar1] with g hg
  set S := {u : ℝ | scA u g ∈ E} with hSd
  have hSm : MeasurableSet S := hEm.preimage
    (measurable_scA.comp (measurable_const.prodMk measurable_id))
  have e1 : (fun u => E.indicator f (scA u g)) = S.indicator fun _ => f g := by
    funext u
    by_cases hu : scA u g ∈ E
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ S from hu), hfinv]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ S from hu)]
  rw [e1, lintegral_indicator_const hSm]
  by_cases hg1 : g ∈ toOne '' E
  · rw [indicator_of_mem hg1, mul_comm]
    gcongr
    have hsub : S ⊆ Icc (Real.log a / n) (Real.log b / n) := by
      intro u hu
      obtain ⟨h1, h2⟩ := hab _ hu
      rw [adNorm_scA, hg, mul_one] at h1 h2
      constructor
      · rw [div_le_iff₀ hn', mul_comm, ← Real.log_exp (n * u)]
        exact Real.log_le_log ha h1
      · rw [le_div_iff₀ hn', mul_comm, ← Real.log_exp (n * u)]
        exact Real.log_le_log (Real.exp_pos _) h2
    exact (measure_mono hsub).trans (by rw [Real.volume_Icc])
  · have hS0 : S = ∅ := by
      ext u
      simp only [mem_empty_iff_false, iff_false]
      intro hu
      exact hg1 ⟨scA u g, hu, toOne_scA_of_one hn hg u⟩
    rw [hS0, measure_empty, mul_zero]
    exact bot_le

theorem lintegral_haarA_le (hn : 0 < n) {E : Set (AdelicGL n)} (hE : IsCompact E) :
    ∃ L : ENNReal, L ≠ ⊤ ∧ ∀ f : AdelicGL n → ENNReal, Measurable f →
      (∀ u x, f (scA u x) = f x) →
      ∫⁻ x in E, f x ∂haarA n ≤ L * ∫⁻ x in toOne '' E, f x ∂haar1 n := by
  obtain ⟨a, b, ha, -, hab⟩ := exists_adNorm_bounds hE
  exact ⟨_, ENNReal.ofReal_ne_top, lintegral_haarA_le' hn hE ha hab⟩

theorem key_bound (hK : KirHyp V W φ τ) {C : Set (AdelicGL n)} (hC : IsCompact C)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ x ∈ C, ∀ ψ ∈ TrSpan φ,
      ∫⁻ g in S, ‖ψ (x * ((g, 1) : AdelicGL n))‖ₑ ^ 2 ∂haarR n ≤
        M * ∫⁻ y, ‖ψ y‖ₑ ^ 2 ∂rsMeasure n := by
  have hn := hK.pos
  obtain ⟨U, hUo, hUK, hUinv⟩ := hK.exists_inv
  have hUc : IsCompact (U : Set (GL (Fin n) FiniteAdeles)) :=
    isCompact_Kf.of_isClosed_subset (U.isClosed_of_isOpen hUo) hUK
  have hU0 : haarF n U ≠ 0 :=
    (hUo.measure_pos (haarF n) ⟨1, U.one_mem⟩).ne'
  have hUt : haarF n U ≠ ⊤ := hUc.measure_lt_top.ne
  set E := (fun p : AdelicGL n × AdelicGL n => p.1 * p.2) '' (C ×ˢ (S ×ˢ (U : Set _))) with hEd
  have hE : IsCompact E := (hC.prod (hS.prod hUc)).image (continuous_fst.mul continuous_snd)
  obtain ⟨L, hLt, hL⟩ := lintegral_haarA_le hn hE
  obtain ⟨N, hN⟩ := lintegral_haar1_le (hE.image continuous_toOne')
  refine ⟨L * N * (haarF n U)⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top hLt
    (ENNReal.natCast_ne_top N)) (ENNReal.inv_ne_top.mpr hU0), fun x hx ψ hψ => ?_⟩
  have hG := hK.good hψ
  set F : AdelicGL n → ENNReal := fun y => ‖ψ y‖ₑ ^ 2 with hFd
  have hFm : Measurable F := hG.cont.measurable.enorm.pow_const 2
  have hFinv : ∀ (γ : GL (Fin n) ℚ) (y : AdelicGL n), F (rationalPoint γ * y) = F y := by
    intro γ y
    simp only [hFd, hG.left γ y]
  have hFsc : ∀ u y, F (scA u y) = F y := by
    intro u y
    simp only [hFd, scA]
    rw [← ofReal_norm, ← ofReal_norm, norm_unitCentral hG.cent (Real.exp_pos u)]
  have hstep1 : (∫⁻ g in S, F (x * ((g, 1) : AdelicGL n)) ∂haarR n) * haarF n U =
      ∫⁻ y in S ×ˢ (U : Set _), F (x * y) ∂haarA n := by
    rw [haarA, ← Measure.prod_restrict, lintegral_prod (fun y => F (x * y))
      ((hFm.comp (measurable_const_mul x)).aemeasurable), ← lintegral_mul_const (haarF n U)
      (show Measurable (fun g : GL (Fin n) ℝ => F (x * ((g, 1) : AdelicGL n))) from
        hFm.comp ((measurable_const_mul x).comp (measurable_id.prodMk measurable_const)))]
    refine lintegral_congr fun g => ?_
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun_ae hUo.measurableSet ?_
    refine Eventually.of_forall fun k hk => ?_
    show F (x.1 * g, x.2 * 1) = F (x.1 * g, x.2 * k)
    rw [mul_one]
    have := congrFun (hUinv ψ hψ k hk) (x.1 * g, x.2)
    simp only [rightFinite] at this
    rw [hFd]
    simp only
    rw [this]
  have hstep2 : ∫⁻ y in S ×ˢ (U : Set _), F (x * y) ∂haarA n ≤ ∫⁻ y in E, F y ∂haarA n := by
    have hSU : MeasurableSet (S ×ˢ (U : Set (GL (Fin n) FiniteAdeles))) :=
      hS.isClosed.measurableSet.prod hUo.measurableSet
    rw [← lintegral_indicator hSU, ← lintegral_indicator hE.isClosed.measurableSet,
      ← lintegral_mul_left_eq_self _ x⁻¹]
    refine lintegral_mono fun y => ?_
    by_cases hy : x⁻¹ * y ∈ S ×ˢ (U : Set (GL (Fin n) FiniteAdeles))
    · rw [indicator_of_mem hy, indicator_of_mem]
      · rw [mul_inv_cancel_left]
      · exact ⟨(x, x⁻¹ * y), ⟨hx, hy⟩, by simp⟩
    · rw [indicator_of_notMem hy]
      exact bot_le
  have hstep3 := hL F hFm hFsc
  have hstep4 := hN F hFm hFinv
  have hmain : (∫⁻ g in S, F (x * ((g, 1) : AdelicGL n)) ∂haarR n) * haarF n U ≤
      L * N * ∫⁻ y, F y ∂rsMeasure n := by
    rw [hstep1]
    calc _ ≤ ∫⁻ y in E, F y ∂haarA n := hstep2
      _ ≤ L * ∫⁻ y in toOne '' E, F y ∂haar1 n := hstep3
      _ ≤ L * (N * ∫⁻ y, F y ∂rsMeasure n) := by gcongr
      _ = L * N * ∫⁻ y, F y ∂rsMeasure n := by ring
  calc ∫⁻ g in S, F (x * ((g, 1) : AdelicGL n)) ∂haarR n
      = (∫⁻ g in S, F (x * ((g, 1) : AdelicGL n)) ∂haarR n) * haarF n U * (haarF n U)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hU0 hUt, mul_one]
    _ ≤ L * N * (∫⁻ y, F y ∂rsMeasure n) * (haarF n U)⁻¹ := by gcongr
    _ = L * N * (haarF n U)⁻¹ * ∫⁻ y, F y ∂rsMeasure n := by ring

def gardF (α : GL (Fin n) ℝ → ℂ) (ψ : AdelicGL n → ℂ) (x : AdelicGL n) : ℂ :=
  ∫ g, α g * ψ (x * ((g, 1) : AdelicGL n)) ∂haarR n

theorem enorm_gardF_le_slice {α : GL (Fin n) ℝ → ℂ} (hα : Measurable α)
    {S : Set (GL (Fin n) ℝ)} (hSm : MeasurableSet S) (hαS : ∀ g ∉ S, α g = 0)
    {ψ : AdelicGL n → ℂ} (hψ : Continuous ψ) (x : AdelicGL n) :
    ‖gardF α ψ x‖ₑ ≤ (∫⁻ g, ‖α g‖ₑ ^ (2 : ℝ) ∂haarR n) ^ (1 / 2 : ℝ) *
      (∫⁻ g in S, ‖ψ (x * ((g, 1) : AdelicGL n))‖ₑ ^ 2 ∂haarR n) ^ (1 / 2 : ℝ) := by
  have hcont : Continuous fun g : GL (Fin n) ℝ => ψ (x * ((g, 1) : AdelicGL n)) :=
    hψ.comp (continuous_const.mul (continuous_id.prodMk continuous_const))
  have e1 : ∀ g, ‖α g * ψ (x * ((g, 1) : AdelicGL n))‖ₑ =
      ‖α g‖ₑ * S.indicator (fun g => ‖ψ (x * ((g, 1) : AdelicGL n))‖ₑ) g := by
    intro g
    by_cases hg : g ∈ S
    · rw [indicator_of_mem hg, enorm_mul]
    · rw [indicator_of_notMem hg, hαS g hg, zero_mul, enorm_zero, mul_zero]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (haarR n) Real.HolderConjugate.two_two
    hα.enorm.aemeasurable
    ((hcont.measurable.enorm.indicator hSm).aemeasurable)
  have e2 : ∫⁻ g, S.indicator (fun g => ‖ψ (x * ((g, 1) : AdelicGL n))‖ₑ) g ^ (2 : ℝ) ∂haarR n =
      ∫⁻ g in S, ‖ψ (x * ((g, 1) : AdelicGL n))‖ₑ ^ 2 ∂haarR n := by
    rw [← lintegral_indicator hSm]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ S
    · rw [indicator_of_mem hg, indicator_of_mem hg, ENNReal.rpow_two]
    · rw [indicator_of_notMem hg, indicator_of_notMem hg, ENNReal.zero_rpow_of_pos two_pos]
  calc ‖gardF α ψ x‖ₑ ≤ ∫⁻ g, ‖α g * ψ (x * ((g, 1) : AdelicGL n))‖ₑ ∂haarR n :=
        enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ g, ((fun g => ‖α g‖ₑ) * S.indicator
          (fun g => ‖ψ (x * ((g, 1) : AdelicGL n))‖ₑ)) g ∂haarR n :=
        lintegral_congr fun g => e1 g
    _ ≤ _ := hhold
    _ = _ := by rw [e2]

theorem enorm_gardF_le (hK : KirHyp V W φ τ) {C : Set (AdelicGL n)} (hC : IsCompact C)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ α : GL (Fin n) ℝ → ℂ, Measurable α → (∀ g ∉ S, α g = 0) →
      ∀ x ∈ C, ∀ ψ ∈ TrSpan φ, ‖gardF α ψ x‖ₑ ≤
        (∫⁻ g, ‖α g‖ₑ ^ (2 : ℝ) ∂haarR n) ^ (1 / 2 : ℝ) *
          (M * ∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂rsMeasure n) ^ (1 / 2 : ℝ) := by
  obtain ⟨M, hM, hB⟩ := key_bound hK hC hS
  refine ⟨M, hM, fun α hα hαS x hx ψ hψ => ?_⟩
  refine (enorm_gardF_le_slice hα hS.isClosed.measurableSet hαS (hK.good hψ).cont x).trans ?_
  have e3 : ∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂rsMeasure n = ∫⁻ y, ‖ψ y‖ₑ ^ 2 ∂rsMeasure n := by
    simp_rw [ENNReal.rpow_two]
  rw [e3]
  gcongr
  exact hB x hx ψ hψ

theorem eLpNorm_two_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  norm_num

theorem norm_gardF_le (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {C : Set (AdelicGL n)} (hC : IsCompact C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ C, ∀ ψ : TrSpan φ,
      ‖gardF α (ψ : AdelicGL n → ℂ) x‖ ≤ c * ‖kirE hK ψ‖ := by
  obtain ⟨M, hM, hB⟩ := enorm_gardF_le hK hC hαc
  have hαL : MemLp α 2 (haarR n) := hα.memLp_of_hasCompactSupport hαc
  refine ⟨(eLpNorm α 2 (haarR n)).toReal * (M ^ (1 / 2 : ℝ)).toReal,
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, fun x hx ψ => ?_⟩
  have hb := hB α hα.measurable (fun g hg => image_eq_zero_of_notMem_tsupport hg) x hx ψ ψ.2
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← eLpNorm_two_eq hα.aestronglyMeasurable,
    ← eLpNorm_two_eq (hK.good ψ.2).int.aestronglyMeasurable] at hb
  have hfin : eLpNorm α 2 (haarR n) * (M ^ (1 / 2 : ℝ) *
      eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n)) ≠ ⊤ :=
    ENNReal.mul_ne_top hαL.eLpNorm_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM) (hK.good ψ.2).memLp.eLpNorm_ne_top)
  rw [norm_kirE]
  calc ‖gardF α (ψ : AdelicGL n → ℂ) x‖ = (‖gardF α (ψ : AdelicGL n → ℂ) x‖ₑ).toReal := by
        rw [toReal_enorm]
    _ ≤ (eLpNorm α 2 (haarR n) * (M ^ (1 / 2 : ℝ) *
          eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n))).toReal := ENNReal.toReal_mono hfin hb
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]

theorem integrable_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (x : AdelicGL n) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    Integrable (fun g => α g * ψ (x * ((g, 1) : AdelicGL n))) (haarR n) :=
  (hα.mul ((hK.good hψ).cont.comp (continuous_const.mul
    (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport hαc.mul_right

def gardLin (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (x : AdelicGL n) : TrSpan φ →ₗ[ℂ] ℂ where
  toFun ψ := gardF α (ψ : AdelicGL n → ℂ) x
  map_add' a b := by
    simp only [gardF, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_gardF hK hα hαc x a.2) (integrable_gardF hK hα hαc x b.2)
  map_smul' c a := by
    simp only [gardF, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext g
    ring

theorem gardLin_bound (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {C : Set (AdelicGL n)} (hC : IsCompact C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ C, ∀ ψ : TrSpan φ, ‖gardLin hK hα hαc x ψ‖ ≤ c * ‖kirE hK ψ‖ :=
  norm_gardF_le hK hα hαc hC

def gardEval (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (x : AdelicGL n) : KirH φ →L[ℂ] ℂ :=
  (gardLin hK hα hαc x).extendOfNorm (kirE hK)

def gardFun (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) (x : AdelicGL n) : ℂ :=
  gardEval hK hα hαc x v

theorem gardFun_kirE (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (ψ : TrSpan φ) (x : AdelicGL n) :
    gardFun hK hα hαc (kirE hK ψ) x = gardF α (ψ : AdelicGL n → ℂ) x := by
  obtain ⟨c, -, hc⟩ := gardLin_bound hK hα hαc (isCompact_singleton (x := x))
  exact LinearMap.extendOfNorm_eq (kirE_denseRange hK)
    ⟨c, fun ψ => hc x (mem_singleton x) ψ⟩ ψ

theorem norm_gardFun_le (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {C : Set (AdelicGL n)} (hC : IsCompact C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ C, ∀ v : KirH φ, ‖gardFun hK hα hαc v x‖ ≤ c * ‖v‖ := by
  obtain ⟨c, hc0, hc⟩ := gardLin_bound hK hα hαc hC
  exact ⟨c, hc0, fun x hx v => LinearMap.norm_extendOfNorm_apply_le (kirE_denseRange hK) c
    (fun ψ => hc x hx ψ) v⟩

theorem gardFun_sub (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v w : KirH φ) (x : AdelicGL n) :
    gardFun hK hα hαc v x - gardFun hK hα hαc w x = gardFun hK hα hαc (v - w) x := by
  simp only [gardFun, map_sub]

theorem continuous_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    Continuous (gardF α ψ) := by
  have hG := hK.good hψ
  obtain ⟨B, hB⟩ := hG.bdd
  obtain ⟨U, hUo, -, hUinv⟩ := hK.exists_inv
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  set G : GL (Fin n) ℝ → ℂ := fun y => ∫ g, α g * ψ (y * g, x₀.2) ∂haarR n with hGd
  have hGc : Continuous G := by
    refine continuous_of_dominated (bound := fun g => ‖α g‖ * B) (fun y => ?_)
      (fun y => Eventually.of_forall fun g => ?_)
      ((hα.integrable_of_hasCompactSupport hαc).norm.mul_const B)
      (Eventually.of_forall fun g => ?_)
    · exact (hα.mul (hG.cont.comp ((continuous_const.mul continuous_id).prodMk
        continuous_const))).aestronglyMeasurable
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · exact continuous_const.mul (hG.cont.comp ((continuous_id.mul continuous_const).prodMk
        continuous_const))
  have hnhds : {x : AdelicGL n | x₀.2⁻¹ * x.2 ∈ U} ∈ 𝓝 x₀ := by
    refine (hUo.preimage (continuous_const.mul continuous_snd)).mem_nhds ?_
    show x₀.2⁻¹ * x₀.2 ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  have heq : (fun x : AdelicGL n => G x.1) =ᶠ[𝓝 x₀] gardF α ψ := by
    filter_upwards [hnhds] with x hx
    simp only [hGd, gardF]
    congr 1
    funext g
    have := congrFun (hUinv ψ hψ _ hx) (x.1 * g, x₀.2)
    simp only [rightFinite, mul_inv_cancel_left] at this
    show α g * ψ (x.1 * g, x₀.2) = α g * ψ (x.1 * g, x.2 * 1)
    rw [mul_one, this]
  exact ((hGc.comp continuous_fst).continuousAt).congr heq

theorem continuous_gardFun (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) : Continuous (gardFun hK hα hαc v) := by
  refine continuous_of_locally_uniform_approx_of_continuousAt fun x u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨t, htc, ht⟩ := exists_compact_mem_nhds x
  obtain ⟨c, hc0, hc⟩ := norm_gardFun_le hK hα hαc htc
  obtain ⟨ψ, hψ⟩ := (kirE_denseRange hK).exists_dist_lt v
    (show 0 < ε / (c + 1) by positivity)
  refine ⟨t, ht, gardF α (ψ : AdelicGL n → ℂ),
    (continuous_gardF hK hα hαc ψ.2).continuousAt, fun y hy => hεu ?_⟩
  rw [dist_eq_norm, ← gardFun_kirE hK hα hαc ψ y, gardFun_sub]
  calc ‖gardFun hK hα hαc (v - kirE hK ψ) y‖ ≤ c * ‖v - kirE hK ψ‖ := hc y hy _
    _ ≤ c * (ε / (c + 1)) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left hψ.le hc0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem gardEval_eq_of_kirE (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {x y : AdelicGL n}
    (h : ∀ ψ : TrSpan φ, gardF α (ψ : AdelicGL n → ℂ) x = gardF α (ψ : AdelicGL n → ℂ) y)
    (v : KirH φ) : gardFun hK hα hαc v x = gardFun hK hα hαc v y := by
  refine (kirE_denseRange hK).induction_on v
    (isClosed_eq (gardEval hK hα hαc x).continuous (gardEval hK hα hαc y).continuous)
    fun ψ => ?_
  show gardFun hK hα hαc (kirE hK ψ) x = gardFun hK hα hαc (kirE hK ψ) y
  rw [gardFun_kirE, gardFun_kirE, h]

theorem gardFun_leftInv (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) : LeftInv (gardFun hK hα hαc v) := by
  intro γ x
  refine gardEval_eq_of_kirE hK hα hαc (fun ψ => ?_) v
  simp only [gardF, mul_assoc, (hK.good ψ.2).left γ]

theorem gardFun_rightFinite (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : ∀ ψ ∈ TrSpan φ, ∀ h ∈ U, rightFinite h ψ = ψ) (v : KirH φ) {h : GL (Fin n) FiniteAdeles}
    (hh : h ∈ U) : rightFinite h (gardFun hK hα hαc v) = gardFun hK hα hαc v := by
  funext x
  refine gardEval_eq_of_kirE hK hα hαc (fun ψ => ?_) v
  simp only [gardF]
  congr 1
  funext g
  have := congrFun (hU ψ ψ.2 h hh) (x.1 * g, x.2)
  simp only [rightFinite] at this
  show α g * (ψ : AdelicGL n → ℂ) (x.1 * g, x.2 * h * 1) = α g * (ψ : AdelicGL n → ℂ) (x.1 * g, x.2 * 1)
  rw [mul_one, mul_one, this]

theorem lintegral_mul_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ENNReal}
    (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => a x ^ (1 / 2 : ℝ)) (g := fun x => a x ^ (1 / 2 : ℝ) * b x)
    (ha.pow_const _).aemeasurable ((ha.pow_const _).mul hb).aemeasurable
  have e1 : ∀ x, (fun x => a x ^ (1 / 2 : ℝ)) x * (fun x => a x ^ (1 / 2 : ℝ) * b x) x =
      a x * b x := by
    intro x
    simp only
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ x, (a x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a x := by
    intro x
    rw [← ENNReal.rpow_mul]
    norm_num
  have e3 : ∀ x, (a x ^ (1 / 2 : ℝ) * b x) ^ (2 : ℝ) = a x * b x ^ 2 := by
    intro x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [Pi.mul_apply] at h
  simp_rw [e1, e2, e3] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, a x * b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

theorem lintegral_mul_enorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  rw [eLpNorm_two_eq hf, eLpNorm_two_eq hg]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.enorm hg.enorm
  simpa only [Pi.mul_apply, one_div] using h

theorem gardFun_eq_mul (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {x y : AdelicGL n} {a : ℂ}
    (h : ∀ ψ : TrSpan φ, gardF α (ψ : AdelicGL n → ℂ) x = a * gardF α (ψ : AdelicGL n → ℂ) y)
    (v : KirH φ) : gardFun hK hα hαc v x = a * gardFun hK hα hαc v y := by
  refine (kirE_denseRange hK).induction_on v
    (isClosed_eq (gardEval hK hα hαc x).continuous
      (continuous_const.mul (gardEval hK hα hαc y).continuous)) fun ψ => ?_
  show gardFun hK hα hαc (kirE hK ψ) x = a * gardFun hK hα hαc (kirE hK ψ) y
  rw [gardFun_kirE, gardFun_kirE, h]

theorem gardFun_unitCentral (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) : UnitCentral τ (gardFun hK hα hαc v) := by
  intro c hc x
  refine gardFun_eq_mul hK hα hαc (fun ψ => ?_) v
  simp only [gardF]
  rw [← integral_const_mul]
  congr 1
  funext g
  have hc' : (ψ : AdelicGL n → ℂ) (scal c (x.1 * g), x.2 * 1) =
      (c : ℂ) ^ ((τ : ℂ) * Complex.I) * (ψ : AdelicGL n → ℂ) (x.1 * g, x.2 * 1) :=
    (hK.good ψ.2).cent c hc (x.1 * g, x.2 * 1)
  show α g * (ψ : AdelicGL n → ℂ) (scal c x.1 * g, x.2 * 1) =
    (c : ℂ) ^ ((τ : ℂ) * Complex.I) * (α g * (ψ : AdelicGL n → ℂ) (x.1 * g, x.2 * 1))
  rw [← scal_mul_right, hc']
  ring

theorem gardFun_whitOK (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) : WhitOK (gardFun hK hα hαc v) := by
  obtain ⟨U, hUo, -, hU⟩ := hK.exists_inv
  exact ⟨gardFun_leftInv hK hα hαc v, ⟨U, hUo, fun h hh => gardFun_rightFinite hK hα hαc hU v hh⟩,
    fun h => (continuous_gardFun hK hα hαc v).comp (continuous_id.prodMk continuous_const)⟩

def dpi (hK : KirHyp V W φ τ) (X : Matrix (Fin n) (Fin n) ℝ) (u : KirH φ) : KirH φ :=
  deriv (fun t : ℝ => kirRepL hK (expGL (t • X)) u) 0

def dpiW (hK : KirHyp V W φ τ) (w : List (Matrix (Fin n) (Fin n) ℝ)) (u : KirH φ) : KirH φ :=
  w.foldr (fun X u => dpi hK X u) u

theorem dpiW_cons (hK : KirHyp V W φ τ) (X : Matrix (Fin n) (Fin n) ℝ)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) (u : KirH φ) :
    dpiW hK (X :: w) u = dpi hK X (dpiW hK w u) := rfl

def SmoothFam (hK : KirHyp V W φ τ) (u : GL (Fin n) ℝ → KirH φ) : Prop :=
  (∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) (h : GL (Fin n) ℝ),
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (dpiW hK w (u h)))
      (dpiW hK (X :: w) (u h)) 0) ∧
  ∀ w : List (Matrix (Fin n) (Fin n) ℝ), Continuous fun h => dpiW hK w (u h)

def SmoothVec (hK : KirHyp V W φ τ) (v : KirH φ) : Prop :=
  SmoothFam hK fun g => kirRepL hK g v

theorem kirRepL_expGL (hK : KirHyp V W φ τ) (X : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ)
    (u : KirH φ) : kirRepL hK (expGL (t • X)) u =
      kirRepL hK (expGL (s • X)) (kirRepL hK (expGL ((t - s) • X)) u) := by
  have e : s + (t - s) = t := by ring
  rw [show kirRepL hK (expGL (s • X)) (kirRepL hK (expGL ((t - s) • X)) u) =
    kirRepL hK (expGL (s • X) * expGL ((t - s) • X)) u by rw [kirRepL_mul]; rfl,
    Arch.KirR.expGL_add_smul, e]

theorem hasDerivAt_orbit (hK : KirHyp V W φ τ) {X : Matrix (Fin n) (Fin n) ℝ} {u z : KirH φ}
    (h : HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) z 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) (kirRepL hK (expGL (s • X)) z) s := by
  have h0 : HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) z (s - s) := by
    rw [sub_self]
    exact h
  have h2 := ((kirRepL hK (expGL (s • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (h0.comp_sub_const s s)
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => kirRepL_expGL hK X s t u)

theorem hasDerivAt_integral_orbit (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ}
    (hα : Continuous α) (hαc : HasCompactSupport α) {X : Matrix (Fin n) (Fin n) ℝ}
    {u z : GL (Fin n) ℝ → KirH φ} (hu : Continuous u) (hz : Continuous z)
    (hd : ∀ g, HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (u g)) (z g) 0) :
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (∫ g, α g • u g ∂haarR n))
      (∫ g, α g • z g ∂haarR n) 0 := by
  have hint : ∀ t : ℝ, Integrable (fun g => α g • kirRepL hK (expGL (t • X)) (u g)) (haarR n) :=
    fun t => (hα.smul ((kirRepL hK _).continuous.comp hu)).integrable_of_hasCompactSupport
      hαc.smul_right
  have hui : Integrable (fun g => α g • u g) (haarR n) :=
    (hα.smul hu).integrable_of_hasCompactSupport hαc.smul_right
  have e : ∀ t : ℝ, kirRepL hK (expGL (t • X)) (∫ g, α g • u g ∂haarR n) =
      ∫ g, α g • kirRepL hK (expGL (t • X)) (u g) ∂haarR n := by
    intro t
    rw [← (kirRepL hK (expGL (t • X))).integral_comp_comm hui]
    congr 1
    funext g
    rw [map_smul]
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarR n) (x₀ := (0 : ℝ))
    (F := fun t g => α g • kirRepL hK (expGL (t • X)) (u g))
    (F' := fun t g => α g • kirRepL hK (expGL (t • X)) (z g))
    (bound := fun g => ‖α g‖ * ‖z g‖) Filter.univ_mem
    (Eventually.of_forall fun t => (hint t).aestronglyMeasurable) (hint 0)
    ((hα.smul ((kirRepL hK _).continuous.comp hz)).aestronglyMeasurable)
    (Eventually.of_forall fun g t _ => le_of_eq (by rw [norm_smul, norm_kirRepL]))
    ((hα.norm.mul hz.norm).integrable_of_hasCompactSupport hαc.norm.mul_right)
    (Eventually.of_forall fun g t _ => (hasDerivAt_orbit hK (hd g) t).const_smul (α g))
  have e0 : ∀ g, α g • kirRepL hK (expGL ((0 : ℝ) • X)) (z g) = α g • z g := by
    intro g
    rw [zero_smul, Cusp.expGL_zero, kirRepL_one]
    rfl
  simp only [e0] at hD
  exact hD.2.congr_of_eventuallyEq (Eventually.of_forall e)

theorem dpiW_integral (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {u : GL (Fin n) ℝ → KirH φ} (hu : SmoothFam hK u)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    dpiW hK w (∫ g, α g • u g ∂haarR n) = ∫ g, α g • dpiW hK w (u g) ∂haarR n := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    rw [dpiW_cons, ih]
    exact (hasDerivAt_integral_orbit hK hα hαc (hu.2 w) (hu.2 (X :: w))
      (fun g => hu.1 w X g)).deriv

theorem dpiW_gard (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {v : KirH φ} (hv : SmoothVec hK v)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    dpiW hK w (gard hK hα hαc v) = ∫ g, α g • dpiW hK w (kirRepL hK g v) ∂haarR n :=
  dpiW_integral hK hα hαc hv w

theorem kirRepL_gard (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (v : KirH φ) (g : GL (Fin n) ℝ) :
    kirRepL hK g (gard hK hα hαc v) = ∫ h, α h • kirRepL hK (g * h) v ∂haarR n := by
  rw [gard_apply, ← (kirRepL hK g).integral_comp_comm (integrable_gard hK hα hαc v)]
  congr 1
  funext h
  rw [map_smul, kirRepL_mul]
  rfl

theorem lintegral_sq_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {E : ENNReal} (h : eLpNorm f 2 μ ≤ E) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ E ^ 2 := by
  rw [eLpNorm_two_eq hf] at h
  have h2 := ENNReal.rpow_le_rpow h (z := 2) (by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  simp_rw [ENNReal.rpow_two] at h2
  exact h2

theorem toLp_integral_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] {α : Y → ℂ} (hαm : Measurable α)
    (hα : Integrable α ν) {Φ : X → Y → ℂ} (hΦ : Measurable (Function.uncurry Φ))
    (hm : ∀ y, MemLp (fun x => Φ x y) 2 μ) {E₀ : ENNReal} (hE₀ : E₀ ≠ ⊤)
    (hE : ∀ y, eLpNorm (fun x => Φ x y) 2 μ ≤ E₀)
    (hT : Integrable (fun y => α y • (hm y).toLp (fun x => Φ x y)) ν) :
    ∃ hF : MemLp (fun x => ∫ y, α y * Φ x y ∂ν) 2 μ,
      hF.toLp _ = ∫ y, α y • (hm y).toLp (fun x => Φ x y) ∂ν := by
  have hΦs : ∀ y, Measurable fun x => Φ x y := fun y =>
    hΦ.comp (measurable_id.prodMk measurable_const)
  have hΦx : ∀ x, Measurable fun y => Φ x y := fun x =>
    hΦ.comp (measurable_const.prodMk measurable_id)
  have hFm : AEStronglyMeasurable (fun x => ∫ y, α y * Φ x y ∂ν) μ :=
    (((hαm.comp measurable_snd).mul hΦ).stronglyMeasurable.integral_prod_right
      (f := fun x y => α y * Φ x y)).aestronglyMeasurable
  have hA : ∫⁻ y, ‖α y‖ₑ ∂ν ≠ ⊤ := hα.2.ne
  have hj : Measurable (Function.uncurry fun (x : X) (y : Y) => ‖α y‖ₑ * ‖Φ x y‖ₑ ^ 2) :=
    (hαm.comp measurable_snd).enorm.mul (hΦ.enorm.pow_const 2)
  have hpt : ∀ x, ‖∫ y, α y * Φ x y ∂ν‖ₑ ^ 2 ≤ (∫⁻ y, ‖α y‖ₑ ∂ν) *
      ∫⁻ y, ‖α y‖ₑ * ‖Φ x y‖ₑ ^ 2 ∂ν := by
    intro x
    calc ‖∫ y, α y * Φ x y ∂ν‖ₑ ^ 2 ≤ (∫⁻ y, ‖α y‖ₑ * ‖Φ x y‖ₑ ∂ν) ^ 2 := by
          gcongr
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          simp only [enorm_mul]
      _ ≤ _ := lintegral_mul_sq_le hαm.enorm (hΦx x).enorm
  have hsq : ∫⁻ x, ‖∫ y, α y * Φ x y ∂ν‖ₑ ^ 2 ∂μ ≤ (∫⁻ y, ‖α y‖ₑ ∂ν) ^ 2 * E₀ ^ 2 := by
    calc ∫⁻ x, ‖∫ y, α y * Φ x y ∂ν‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ x, (∫⁻ y, ‖α y‖ₑ ∂ν) * ∫⁻ y, ‖α y‖ₑ * ‖Φ x y‖ₑ ^ 2 ∂ν ∂μ := lintegral_mono hpt
      _ = (∫⁻ y, ‖α y‖ₑ ∂ν) * ∫⁻ y, ‖α y‖ₑ * ∫⁻ x, ‖Φ x y‖ₑ ^ 2 ∂μ ∂ν := by
          rw [lintegral_const_mul _ (show Measurable fun x => ∫⁻ y, ‖α y‖ₑ * ‖Φ x y‖ₑ ^ 2 ∂ν from
            hj.lintegral_prod_right'), lintegral_lintegral_swap hj.aemeasurable]
          congr 1
          refine lintegral_congr fun y => ?_
          exact lintegral_const_mul _ ((hΦs y).enorm.pow_const 2)
      _ ≤ (∫⁻ y, ‖α y‖ₑ ∂ν) * ∫⁻ y, ‖α y‖ₑ * E₀ ^ 2 ∂ν := by
          gcongr with y
          exact lintegral_sq_le_of_eLpNorm_le (hm y).aestronglyMeasurable (hE y)
      _ = (∫⁻ y, ‖α y‖ₑ ∂ν) ^ 2 * E₀ ^ 2 := by
          rw [lintegral_mul_const _ hαm.enorm]
          ring
  have hF : MemLp (fun x => ∫ y, α y * Φ x y ∂ν) 2 μ := by
    rw [MemLp, eLpNorm_two_eq hFm]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    simp_rw [ENNReal.rpow_two]
    exact hsq.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hA.lt_top)
      (ENNReal.pow_lt_top hE₀.lt_top))
  refine ⟨hF, ext_inner_left ℂ fun u => ?_⟩
  have hum : Measurable fun x => (u : X → ℂ) x := (Lp.stronglyMeasurable u).measurable
  set H : X → Y → ℂ := fun x y => starRingEnd ℂ (u x) * (α y * Φ x y) with hHd
  have hHm : Measurable (Function.uncurry H) :=
    (Complex.continuous_conj.measurable.comp (hum.comp measurable_fst)).mul
      ((hαm.comp measurable_snd).mul hΦ)
  have hfin : ∀ y, ∫⁻ x, ‖u x‖ₑ * ‖Φ x y‖ₑ ∂μ ≤ eLpNorm u 2 μ * E₀ := fun y =>
    (lintegral_mul_enorm_le hum.aestronglyMeasurable (hm y).aestronglyMeasurable).trans
      (by gcongr; exact hE y)
  have hj2 : Measurable (Function.uncurry fun (x : X) (y : Y) =>
      ‖α y‖ₑ * (‖u x‖ₑ * ‖Φ x y‖ₑ)) :=
    (hαm.comp measurable_snd).enorm.mul ((hum.comp measurable_fst).enorm.mul hΦ.enorm)
  have hHi : Integrable (Function.uncurry H) (μ.prod ν) := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hHm.enorm.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, ‖Function.uncurry H (x, y)‖ₑ ∂ν ∂μ
        = ∫⁻ x, ∫⁻ y, ‖α y‖ₑ * (‖u x‖ₑ * ‖Φ x y‖ₑ) ∂ν ∂μ := by
          refine lintegral_congr fun x => lintegral_congr fun y => ?_
          simp only [Function.uncurry_apply_pair, hHd, enorm_mul, RCLike.enorm_conj]
          ring
      _ = ∫⁻ y, ∫⁻ x, ‖α y‖ₑ * (‖u x‖ₑ * ‖Φ x y‖ₑ) ∂μ ∂ν :=
          lintegral_lintegral_swap hj2.aemeasurable
      _ = ∫⁻ y, ‖α y‖ₑ * ∫⁻ x, ‖u x‖ₑ * ‖Φ x y‖ₑ ∂μ ∂ν :=
          lintegral_congr fun y => lintegral_const_mul _ (hum.enorm.mul (hΦs y).enorm)
      _ ≤ ∫⁻ y, ‖α y‖ₑ * (eLpNorm u 2 μ * E₀) ∂ν :=
          lintegral_mono fun y => by
            gcongr
            exact hfin y
      _ = (∫⁻ y, ‖α y‖ₑ ∂ν) * (eLpNorm u 2 μ * E₀) := lintegral_mul_const _ hαm.enorm
      _ < ⊤ := ENNReal.mul_lt_top hA.lt_top
          (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top u) hE₀.lt_top)
  have hL : inner ℂ u (hF.toLp (fun x => ∫ y, α y * Φ x y ∂ν)) = ∫ x, ∫ y, H x y ∂ν ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hF] with x hx
    rw [hx, RCLike.inner_apply, mul_comm, ← integral_const_mul]
  have hR : inner ℂ u (∫ y, α y • (hm y).toLp (fun x => Φ x y) ∂ν) = ∫ y, ∫ x, H x y ∂μ ∂ν := by
    rw [← integral_inner hT u]
    congr 1
    funext y
    rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hm y)] with x hx
    rw [hx, RCLike.inner_apply, hHd]
    ring
  rw [hL, hR, integral_integral_swap hHi]

theorem gardF_eq_conv (α : GL (Fin n) ℝ → ℂ) (ψ : AdelicGL n → ℂ) :
    gardF α ψ = conv (haarR n) α id ψ := by
  funext x
  simp only [gardF, conv, convK, id]
  congr 1
  funext g
  show α g * ψ (x.1 * g, x.2 * 1) = α g * ψ (x.1 * g, x.2)
  rw [mul_one]

theorem kernel_haarR {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α) :
    Kernel (haarR n) α id :=
  ⟨hα.aestronglyMeasurable, measurable_id, fun N =>
    (hα.norm.mul (Reduce.continuous_realHeight.pow N)).integrable_of_hasCompactSupport
      hαc.norm.mul_right⟩

theorem whit_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) (g : AdelicGL n) :
    whit (gardF α ψ) g = ∫ x, α x * whit ψ (g.1 * x, g.2) ∂haarR n := by
  obtain ⟨B, hB⟩ := (hK.good hψ).bdd
  have hm : FormGrowth ψ := fun h => ⟨B, 0, fun y => by simpa using hB (y, h)⟩
  rw [gardF_eq_conv, whit_conv (hK.whitOK hψ) hm (kernel_haarR hα hαc)]
  rfl

theorem kirT_gard_kirE {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {α : GL (Fin (r + 2)) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α)
    (ψ : TrSpan φ) :
    ∃ hm : MemLp (fun p => kirF (gardF α (ψ : AdelicGL (r + 2) → ℂ)) (Arch.iwPt p)) 2 (Arch.μK r),
      kirT hK hL hκ hK0 (gard hK hα hαc (kirE hK ψ)) = hm.toLp _ := by
  have : SFinite (Arch.μK r) := by
    unfold Arch.μK
    infer_instance
  have hW := hK.whitOK ψ.2
  set Φ : ((Fin (r + 1) → ℝ) × Ksub (r + 1)) → GL (Fin (r + 2)) ℝ → ℂ := fun p g =>
    whit (ψ : AdelicGL (r + 2) → ℂ) (Arch.blkGL (r + 1) 1 (Arch.iwPt p) * g, 1) with hΦd
  have hΦc : Continuous (Function.uncurry Φ) :=
    (continuous_whit' hW).comp ((((Arch.continuous_blkGL (r + 1) 1).comp
      ((Arch.continuous_iwPt (r + 1)).comp continuous_fst)).mul continuous_snd).prodMk continuous_const)
  have hrr : ∀ g p, kirF (rightReal g (ψ : AdelicGL (r + 2) → ℂ)) (Arch.iwPt p) = Φ p g := by
    intro g p
    have e := congrFun (Arch.whit_rightReal hW g 1) (Arch.blkGL (r + 1) 1 (Arch.iwPt p))
    simp only [Arch.rTr] at e
    exact e
  have hm : ∀ g, MemLp (fun p => Φ p g) 2 (Arch.μK r) := fun g => by
    have h := hL _ (rtL g ψ).2
    rw [coe_rtL] at h
    simp only [hrr] at h
    exact h
  have hTg : ∀ g, kirT hK hL hκ hK0 (α g • kirRepL hK g (kirE hK ψ)) =
      α g • (hm g).toLp (fun p => Φ p g) := by
    intro g
    rw [map_smul, kirRepL_kirE, kirT_kirE, coe_kirT₀]
    congr 1
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun p => hrr g p)
  have hE : ∀ g, eLpNorm (fun p => Φ p g) 2 (Arch.μK r) =
      ENNReal.ofReal (Real.sqrt κ * ‖kirE hK ψ‖) := by
    intro g
    have h1 : ‖kirT hK hL hκ hK0 (kirE hK (rtL g ψ))‖ = Real.sqrt κ * ‖kirE hK ψ‖ := by
      rw [norm_kirT, norm_kirE_rtL]
    have h2 : kirT hK hL hκ hK0 (kirE hK (rtL g ψ)) = (hm g).toLp (fun p => Φ p g) := by
      rw [kirT_kirE, coe_kirT₀]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun p => hrr g p)
    rw [h2, Lp.norm_toLp] at h1
    rw [← h1, ENNReal.ofReal_toReal (hm g).eLpNorm_ne_top]
  have hT : Integrable (fun g => α g • (hm g).toLp (fun p => Φ p g)) (haarR (r + 2)) :=
    ((kirT hK hL hκ hK0).integrable_comp (integrable_gard hK hα hαc (kirE hK ψ))).congr
      (Eventually.of_forall fun g => hTg g)
  obtain ⟨hF, hFe⟩ := toLp_integral_eq hα.measurable (hα.integrable_of_hasCompactSupport hαc)
    hΦc.measurable hm ENNReal.ofReal_ne_top (fun g => (hE g).le) hT
  have hfun : (fun p => kirF (gardF α (ψ : AdelicGL (r + 2) → ℂ)) (Arch.iwPt p)) =
      fun p => ∫ g, α g * Φ p g ∂haarR (r + 2) :=
    funext fun p => whit_gardF hK hα hαc ψ.2 _
  rw [hfun]
  refine ⟨hF, ?_⟩
  rw [hFe, gard_apply, ← (kirT hK hL hκ hK0).integral_comp_comm (integrable_gard hK hα hαc _)]
  congr 1
  funext g
  exact hTg g

theorem hasDerivAt_left_neg {α α' : GL (Fin n) ℝ → ℂ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ g, HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (α' g) 0) (g : GL (Fin n) ℝ)
    (s : ℝ) :
    HasDerivAt (fun t : ℝ => α (expGL ((-t) • X) * g)) (-α' (expGL ((-s) • X) * g)) s := by
  have h1 : HasDerivAt (fun u : ℝ => α (expGL (u • X) * (expGL ((-s) • X) * g)))
      (α' (expGL ((-s) • X) * g)) (-(s - s)) := by
    rw [sub_self, neg_zero]
    exact hd _
  have h2 : HasDerivAt (fun t : ℝ => -(t - s)) (-1) s := ((hasDerivAt_id' s).sub_const s).neg
  have h3 := h1.scomp s h2
  rw [neg_one_smul] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show α (expGL ((-t) • X) * g) = α (expGL ((-(t - s)) • X) * (expGL ((-s) • X) * g))
  rw [← mul_assoc, Arch.KirR.expGL_add_smul, show -(t - s) + -s = -t by ring]

theorem norm_left_sub_le {α α' : GL (Fin n) ℝ → ℂ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ g, HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (α' g) 0) {B : ℝ}
    (hB : ∀ g, ‖α' g‖ ≤ B) (g : GL (Fin n) ℝ) (t : ℝ) :
    ‖α (expGL ((-t) • X) * g) - α g‖ ≤ B * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => α (expGL ((-t) • X) * g))
    (f' := fun s => -α' (expGL ((-s) • X) * g)) (s := univ) (C := B)
    (fun s _ => (hasDerivAt_left_neg hd g s).hasDerivWithinAt)
    (fun s _ => by rw [norm_neg]; exact hB _) convex_univ (mem_univ 0) (mem_univ t)
  simpa [Cusp.expGL_zero] using h

theorem gardF_mul_expGL (α : GL (Fin n) ℝ → ℂ) (ψ : AdelicGL n → ℂ) (x : AdelicGL n)
    (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    gardF α ψ (x.1 * expGL (t • X), x.2) = gardF (fun g => α (expGL ((-t) • X) * g)) ψ x := by
  simp only [gardF]
  rw [← integral_mul_left_eq_self (μ := haarR n)
    (fun g => α (expGL ((-t) • X) * g) * ψ (x * ((g, 1) : AdelicGL n))) (expGL (t • X))]
  congr 1
  funext g
  show α g * ψ ((x.1 * expGL (t • X), x.2) * ((g, 1) : AdelicGL n)) =
    α (expGL ((-t) • X) * (expGL (t • X) * g)) * ψ (x * ((expGL (t • X) * g, 1) : AdelicGL n))
  rw [← mul_assoc, Arch.KirR.expGL_add_smul, neg_add_cancel, zero_smul, Cusp.expGL_zero, one_mul]
  congr 1
  exact congrArg ψ (Prod.ext (mul_assoc _ _ _) rfl)

theorem gardF_lin (hK : KirHyp V W φ τ) {β γ δ : GL (Fin n) ℝ → ℂ} (hβ : Continuous β)
    (hβc : HasCompactSupport β) (hγ : Continuous γ) (hγc : HasCompactSupport γ)
    (hδ : Continuous δ) (hδc : HasCompactSupport δ) (c : ℂ) {ψ : AdelicGL n → ℂ}
    (hψ : ψ ∈ TrSpan φ) (x : AdelicGL n) :
    gardF (fun g => β g - γ g + c * δ g) ψ x = gardF β ψ x - gardF γ ψ x + c * gardF δ ψ x := by
  simp only [gardF]
  have h1 : Integrable (fun g => β g * ψ (x * ((g, 1) : AdelicGL n)) -
      γ g * ψ (x * ((g, 1) : AdelicGL n))) (haarR n) :=
    (integrable_gardF hK hβ hβc x hψ).sub (integrable_gardF hK hγ hγc x hψ)
  have h2 : Integrable (fun g => c * (δ g * ψ (x * ((g, 1) : AdelicGL n)))) (haarR n) :=
    (integrable_gardF hK hδ hδc x hψ).const_mul c
  rw [← integral_const_mul, ← integral_sub (integrable_gardF hK hβ hβc x hψ)
    (integrable_gardF hK hγ hγc x hψ), ← integral_add h1 h2]
  congr 1
  funext g
  ring

theorem norm_gardF_le' (hK : KirHyp V W φ τ) {C : Set (AdelicGL n)} (hC : IsCompact C)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ β : GL (Fin n) ℝ → ℂ, Measurable β → (∀ g ∉ S, β g = 0) →
      MemLp β 2 (haarR n) → ∀ x ∈ C, ∀ ψ : TrSpan φ,
        ‖gardF β (ψ : AdelicGL n → ℂ) x‖ ≤ (eLpNorm β 2 (haarR n)).toReal * c * ‖kirE hK ψ‖ := by
  obtain ⟨M, hM, hB⟩ := enorm_gardF_le hK hC hS
  refine ⟨(M ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun β hβ hβS hβL x hx ψ => ?_⟩
  have hb := hB β hβ hβS x hx ψ ψ.2
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← eLpNorm_two_eq hβ.aestronglyMeasurable,
    ← eLpNorm_two_eq (hK.good ψ.2).int.aestronglyMeasurable] at hb
  have hfin : eLpNorm β 2 (haarR n) * (M ^ (1 / 2 : ℝ) *
      eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n)) ≠ ⊤ :=
    ENNReal.mul_ne_top hβL.eLpNorm_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM) (hK.good ψ.2).memLp.eLpNorm_ne_top)
  rw [norm_kirE]
  calc ‖gardF β (ψ : AdelicGL n → ℂ) x‖ = (‖gardF β (ψ : AdelicGL n → ℂ) x‖ₑ).toReal := by
        rw [toReal_enorm]
    _ ≤ (eLpNorm β 2 (haarR n) * (M ^ (1 / 2 : ℝ) *
          eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n))).toReal := ENNReal.toReal_mono hfin hb
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]

def bt (α α' : GL (Fin n) ℝ → ℂ) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (g : GL (Fin n) ℝ) : ℂ :=
  α (expGL ((-t) • X) * g) - α g + (t : ℂ) * α' g

theorem norm_gardFun_lin_le (hK : KirHyp V W φ τ) {α α' : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hα' : Continuous α') (hα'c : HasCompactSupport α')
    (X : Matrix (Fin n) (Fin n) ℝ) (x : AdelicGL n) :
    ∃ S : Set (GL (Fin n) ℝ), IsCompact S ∧ (∀ t : ℝ, |t| ≤ 1 → ∀ g ∉ S, bt α α' X t g = 0) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ v : KirH φ,
      ‖gardFun hK hα hαc v (x.1 * expGL (t • X), x.2) - gardFun hK hα hαc v x +
          (t : ℂ) * gardFun hK hα' hα'c v x‖ ≤
        (eLpNorm (bt α α' X t) 2 (haarR n)).toReal * c * ‖v‖ := by
  set S : Set (GL (Fin n) ℝ) := (fun p : ℝ × GL (Fin n) ℝ => expGL (p.1 • X) * p.2) ''
    (Icc (-1) 1 ×ˢ tsupport α) ∪ tsupport α' with hSd
  have hS : IsCompact S := ((isCompact_Icc.prod hαc).image
    (((Cusp.continuous_expGL X).comp continuous_fst).mul continuous_snd)).union hα'c
  have hzero : ∀ t : ℝ, |t| ≤ 1 → ∀ g ∉ S, bt α α' X t g = 0 := by
    intro t ht g hg
    have h1 : g ∉ tsupport α := fun hg' => hg (Or.inl ⟨(0, g), ⟨⟨by norm_num, by norm_num⟩, hg'⟩,
      by simp [Cusp.expGL_zero]⟩)
    have h2 : g ∉ tsupport α' := fun hg' => hg (Or.inr hg')
    have h3 : expGL ((-t) • X) * g ∉ tsupport α := fun hg' => hg (Or.inl
      ⟨(t, expGL ((-t) • X) * g), ⟨⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩, hg'⟩, by
        show expGL (t • X) * (expGL ((-t) • X) * g) = g
        rw [← mul_assoc, Arch.KirR.expGL_add_smul, add_neg_cancel, zero_smul, Cusp.expGL_zero,
          one_mul]⟩)
    simp only [bt, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      image_eq_zero_of_notMem_tsupport h3, sub_zero, mul_zero, add_zero]
  obtain ⟨c, hc0, hc⟩ := norm_gardF_le' hK (isCompact_singleton (x := x)) hS
  refine ⟨S, hS, hzero, c, hc0, fun t ht v => ?_⟩
  have hαt : Continuous fun g => α (expGL ((-t) • X) * g) := hα.comp (continuous_const.mul continuous_id)
  have hαtc : HasCompactSupport fun g => α (expGL ((-t) • X) * g) :=
    hαc.comp_homeomorph (Homeomorph.mulLeft (expGL ((-t) • X)))
  have hbc : Continuous (bt α α' X t) := (hαt.sub hα).add (continuous_const.mul hα')
  have hbL : MemLp (bt α α' X t) 2 (haarR n) :=
    hbc.memLp_of_hasCompactSupport (HasCompactSupport.intro hS (hzero t ht))
  refine (kirE_denseRange hK).induction_on v (isClosed_le ?_ ?_) fun ψ => ?_
  · exact (((gardEval hK hα hαc _).continuous.sub (gardEval hK hα hαc x).continuous).add
      (continuous_const.mul (gardEval hK hα' hα'c x).continuous)).norm
  · exact continuous_const.mul continuous_norm
  · show ‖gardFun hK hα hαc (kirE hK ψ) (x.1 * expGL (t • X), x.2) -
      gardFun hK hα hαc (kirE hK ψ) x + (t : ℂ) * gardFun hK hα' hα'c (kirE hK ψ) x‖ ≤ _
    rw [gardFun_kirE, gardFun_kirE, gardFun_kirE, gardF_mul_expGL,
      ← gardF_lin hK hαt hαtc hα hαc hα' hα'c _ ψ.2]
    exact hc _ hbc.measurable (hzero t ht) hbL x (mem_singleton x) ψ

theorem real_inv_smul_add {t : ℝ} (ht : t ≠ 0) (a b : ℂ) :
    t⁻¹ • (a + (t : ℂ) * b) = t⁻¹ • a + b := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [smul_add]
  congr 1
  rw [Complex.real_smul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]

theorem eventually_abs_le_one : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| ≤ 1 :=
  nhdsWithin_le_nhds (by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simpa [Real.dist_eq] using ht)

theorem tendsto_bt {α α' : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hα' : Continuous α')
    (hα'c : HasCompactSupport α') {X : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ g, HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (α' g) 0)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S)
    (hzero : ∀ t : ℝ, |t| ≤ 1 → ∀ g ∉ S, bt α α' X t g = 0) :
    Tendsto (fun t : ℝ => |t|⁻¹ * (eLpNorm (bt α α' X t) 2 (haarR n)).toReal) (𝓝[≠] 0)
      (𝓝 0) := by
  obtain ⟨B, hB⟩ := hα'.bounded_above_of_compact_support hα'c
  have hbc : ∀ t, Continuous (bt α α' X t) := fun t =>
    ((hα.comp (continuous_const.mul continuous_id)).sub hα).add (continuous_const.mul hα')
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  have hlim : Tendsto (fun t : ℝ => ∫⁻ g, ‖t⁻¹ • bt α α' X t g‖ₑ ^ (2 : ℝ) ∂haarR n) (𝓝[≠] 0)
      (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := haarR n)
      (l := 𝓝[≠] (0 : ℝ)) (F := fun t g => ‖t⁻¹ • bt α α' X t g‖ₑ ^ (2 : ℝ))
      (f := fun _ => 0) (S.indicator fun _ => ENNReal.ofReal (2 * B) ^ (2 : ℝ))
      (Eventually.of_forall fun t =>
        (((hbc t).const_smul t⁻¹).measurable.enorm.pow_const (2 : ℝ))) ?_ ?_ ?_
    · simpa using this
    · filter_upwards [eventually_abs_le_one, hne] with t ht ht0
      refine Eventually.of_forall fun g => ?_
      by_cases hg : g ∈ S
      · rw [indicator_of_mem hg]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have h1 := norm_left_sub_le hd hB g t
        have h2 : ‖(t : ℂ) * α' g‖ ≤ |t| * B := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hB g) (abs_nonneg t)
        have ht1 : 0 < |t| := abs_pos.mpr ht0
        calc |t|⁻¹ * ‖bt α α' X t g‖ ≤ |t|⁻¹ * (B * |t| + |t| * B) :=
              mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
                (inv_nonneg.mpr ht1.le)
          _ = 2 * B := by field_simp; ring
      · rw [hzero t ht g hg, smul_zero, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        exact zero_le
    · rw [lintegral_indicator_const hS.isClosed.measurableSet]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        hS.measure_lt_top.ne
    · refine Eventually.of_forall fun g => ?_
      have hd0 := hasDerivAt_left_neg hd g 0
      simp only [neg_zero, zero_smul, Cusp.expGL_zero, one_mul] at hd0
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd0
      simp only [zero_add, neg_zero, zero_smul, Cusp.expGL_zero, one_mul] at hs
      have hs2 := hs.add_const (α' g)
      rw [neg_add_cancel] at hs2
      have hs3 : Tendsto (fun t : ℝ => t⁻¹ • bt α α' X t g) (𝓝[≠] 0) (𝓝 0) := by
        refine hs2.congr' ?_
        filter_upwards [hne] with t ht0
        rw [bt, real_inv_smul_add ht0]
      have h5 := (continuous_enorm.tendsto (0 : ℂ)).comp hs3
      rw [enorm_zero] at h5
      have hs4 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h5
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hs4
      exact hs4
  have hc : Tendsto (fun y : ENNReal => (y ^ (1 / 2 : ℝ)).toReal) (𝓝 0) (𝓝 0) := by
    have h1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rwa [ENNReal.toReal_zero] at h2
  refine (hc.comp hlim).congr' ?_
  filter_upwards [hne] with t ht0
  have hm : AEStronglyMeasurable (t⁻¹ • bt α α' X t) (haarR n) :=
    ((hbc t).const_smul t⁻¹).aestronglyMeasurable
  show ((∫⁻ g, ‖t⁻¹ • bt α α' X t g‖ₑ ^ (2 : ℝ) ∂haarR n) ^ (1 / 2 : ℝ)).toReal = _
  have e : (∫⁻ g, ‖t⁻¹ • bt α α' X t g‖ₑ ^ (2 : ℝ) ∂haarR n) ^ (1 / 2 : ℝ) =
      eLpNorm (t⁻¹ • bt α α' X t) 2 (haarR n) := by
    rw [eLpNorm_two_eq hm]
    rfl
  rw [e, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, abs_inv]

theorem hasDerivAt_gardFun (hK : KirHyp V W φ τ) {α α' : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hα' : Continuous α') (hα'c : HasCompactSupport α')
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ g, HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (α' g) 0) (v : KirH φ)
    (x : AdelicGL n) :
    HasDerivAt (fun t : ℝ => gardFun hK hα hαc v (x.1 * expGL (t • X), x.2))
      (-gardFun hK hα' hα'c v x) 0 := by
  obtain ⟨S, hS, hzero, c, hc0, hc⟩ := norm_gardFun_lin_le hK hα hαc hα' hα'c X x
  have hT := (tendsto_bt hα hα' hα'c hd hS hzero).mul_const (c * ‖v‖)
  rw [zero_mul] at hT
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hT
  filter_upwards [eventually_abs_le_one, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  rw [zero_add, zero_smul, Cusp.expGL_zero, mul_one, sub_neg_eq_add,
    ← real_inv_smul_add ht0', norm_smul, Real.norm_eq_abs, abs_inv]
  calc |t|⁻¹ * ‖gardFun hK hα hαc v (x.1 * expGL (t • X), x.2) - gardFun hK hα hαc v (x.1, x.2) +
        (t : ℂ) * gardFun hK hα' hα'c v x‖ ≤
        |t|⁻¹ * ((eLpNorm (bt α α' X t) 2 (haarR n)).toReal * c * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hc t ht v) (inv_nonneg.mpr (abs_nonneg t))
    _ = _ := by ring

theorem lieDeriv_gardFun (hK : KirHyp V W φ τ) {α α' : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hα' : Continuous α') (hα'c : HasCompactSupport α')
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ g, HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (α' g) 0) (v : KirH φ) :
    lieDeriv X (gardFun hK hα hαc v) = -gardFun hK hα' hα'c v := by
  funext x
  exact (hasDerivAt_gardFun hK hα hαc hα' hα'c hd v x).deriv

theorem contDiff_det' {m : ℕ} {E : Arch.Mat m → Matrix (Fin m) (Fin m) ℝ}
    (hE : ∀ i j, ContDiff ℝ ∞ fun M => E M i j) : ContDiff ℝ ∞ fun M => (E M).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hE _ _)

theorem contDiffOn_toMat_inv :
    ContDiffOn ℝ ∞ (fun M : Arch.Mat n => Arch.toMat ((Matrix.of M)⁻¹)) (Arch.unitSet n) := by
  refine contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => ?_
  have hd : ContDiff ℝ ∞ fun M : Arch.Mat n => (Matrix.of M).det :=
    contDiff_det' fun i j => contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j
  have ha : ContDiff ℝ ∞ fun M : Arch.Mat n => (Matrix.of M).adjugate a b := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_det' fun i j => ?_
    simp only [Matrix.updateRow_apply]
    by_cases hib : i = b
    · simp only [hib, ↓reduceIte]
      exact contDiff_const
    · simp only [hib, ↓reduceIte]
      exact contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j
  have e : (fun M : Arch.Mat n => Arch.toMat ((Matrix.of M)⁻¹) a b) =
      fun M => ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate a b := by
    funext M
    show (Matrix.of M)⁻¹ a b = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [e]
  exact (hd.contDiffOn.inv fun M hM => ((Matrix.isUnit_iff_isUnit_det _).1 hM).ne_zero).mul
    ha.contDiffOn

theorem smooth_comp_inv {α : GL (Fin n) ℝ → ℂ} (hα : Arch.Smooth α) :
    Arch.Smooth fun g => α g⁻¹ := by
  unfold Arch.Smooth
  refine (hα.comp contDiffOn_toMat_inv fun M hM => ?_).congr fun M hM => ?_
  · exact Matrix.isUnit_nonsing_inv_iff.mpr hM
  · have hM' : IsUnit (Matrix.of M) := hM
    have e1 : M = Arch.toMat ((hM'.unit : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hM'.unit_spec]
      rfl
    have e2 : Arch.toMat ((Matrix.of M)⁻¹) =
        Arch.toMat ((hM'.unit⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.coe_units_inv, hM'.unit_spec]
    show _ = Arch.ext α (Arch.toMat ((Matrix.of M)⁻¹))
    rw [e2, Arch.ext_toMat]
    exact (congrArg (Arch.ext fun g => α g⁻¹) e1).trans (Arch.ext_toMat _ _)

theorem continuous_toMatGL' :
    Continuous fun g : GL (Fin n) ℝ => Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ) :=
  continuous_pi fun i => continuous_pi fun j => Units.continuous_val.matrix_elem i j

theorem support_ext_subset' (Ψ : GL (Fin n) ℝ → ℂ) :
    Function.support (Arch.ext Ψ) ⊆
      (fun g : GL (Fin n) ℝ => Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ)) '' tsupport Ψ := by
  intro M hM
  by_cases hu : IsUnit (Matrix.of M)
  · have h1 : Ψ hu.unit ≠ 0 := by simpa [Arch.ext, hu] using hM
    exact ⟨hu.unit, subset_tsupport _ h1, rfl⟩
  · exact absurd (by simp [Arch.ext, hu]) hM

theorem contDiff_ext_cc {Ψ : GL (Fin n) ℝ → ℂ} (hΨ : Arch.Smooth Ψ) (hΨc : HasCompactSupport Ψ) :
    ContDiff ℝ ∞ (Arch.ext Ψ) := by
  set Kt := (fun g : GL (Fin n) ℝ => Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ)) ''
    tsupport Ψ with hKtdef
  have hKt : IsCompact Kt := hΨc.image continuous_toMatGL'
  have hKtU : Kt ⊆ Arch.unitSet n := by
    rintro _ ⟨g, -, rfl⟩
    exact Arch.toMat_mem g
  rw [contDiff_iff_contDiffAt]
  intro M
  by_cases hM : M ∈ Arch.unitSet n
  · exact hΨ.contDiffAt (Arch.isOpen_unitSet.mem_nhds hM)
  · have hMK : M ∉ Kt := fun h => hM (hKtU h)
    have hev : Arch.ext Ψ =ᶠ[𝓝 M] fun _ => 0 := by
      filter_upwards [hKt.isClosed.isOpen_compl.mem_nhds hMK] with M' hM'
      by_contra h
      exact hM' (support_ext_subset' Ψ h)
    exact contDiffAt_const.congr_of_eventuallyEq hev

open Classical in
def unitOf (M : Arch.Mat n) : GL (Fin n) ℝ := if h : IsUnit (Matrix.of M) then h.unit else 1

theorem unitOf_val {M : Arch.Mat n} (hM : M ∈ Arch.unitSet n) :
    ((unitOf M : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.of M := by
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [unitOf, hM', ↓reduceDIte]
  exact hM'.unit_spec

theorem toMat_unitOf {M : Arch.Mat n} (hM : M ∈ Arch.unitSet n) :
    Arch.toMat ((unitOf M : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = M := by
  rw [unitOf_val hM]
  rfl

theorem continuousOn_unitOf : ContinuousOn (unitOf (n := n)) (Arch.unitSet n) := by
  rw [Units.isEmbedding_embedProduct.continuousOn_iff]
  have hinv : ContinuousOn (fun M : Arch.Mat n => (Matrix.of M)⁻¹) (Arch.unitSet n) :=
    contDiffOn_toMat_inv.continuousOn
  refine ContinuousOn.congr (f := fun M : Arch.Mat n => (Matrix.of M, MulOpposite.op (Matrix.of M)⁻¹))
    ((show Continuous fun M : Arch.Mat n => Matrix.of M from continuous_id).continuousOn.prodMk
      (MulOpposite.continuous_op.comp_continuousOn hinv)) fun M hM => ?_
  show ((unitOf M : Matrix (Fin n) (Fin n) ℝ), MulOpposite.op
    (((unitOf M)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = _
  rw [Matrix.coe_units_inv, unitOf_val hM]

theorem iteratedFDeriv_slice' {H P : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (Φ : H × P → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (m : ℕ)
    (M : H) (u : P) :
    iteratedFDeriv ℝ m (fun M => Φ (M, u)) M =
      (iteratedFDeriv ℝ m Φ (M, u)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ H P := by
  have e : (fun M => Φ (M, u)) = (fun z => Φ (z + ((0 : H), u))) ∘
      ContinuousLinearMap.inl ℝ H P := by
    funext M
    simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ (f := fun z => Φ (z + ((0 : H), u)))
    (by exact hΦ.comp (contDiff_id.add contDiff_const)) _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

theorem slice_bound (hK : KirHyp V W φ τ) (h : GL (Fin n) FiniteAdeles)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ψ : TrSpan φ,
      MemLp (fun y : GL (Fin n) ℝ => (ψ : AdelicGL n → ℂ) (y, h)) 2 ((haarR n).restrict S) ∧
      (eLpNorm (fun y : GL (Fin n) ℝ => (ψ : AdelicGL n → ℂ) (y, h)) 2
        ((haarR n).restrict S)).toReal ≤ c * ‖kirE hK ψ‖ := by
  obtain ⟨M, hM, hB⟩ := key_bound hK
    (isCompact_singleton (x := (((1 : GL (Fin n) ℝ), h) : AdelicGL n))) hS
  refine ⟨(M ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun ψ => ?_⟩
  have hG := hK.good ψ.2
  have hcont : Continuous fun y : GL (Fin n) ℝ => (ψ : AdelicGL n → ℂ) (y, h) :=
    hG.cont.comp (continuous_id.prodMk continuous_const)
  have hb := hB _ (mem_singleton _) ψ ψ.2
  have e : ∀ g : GL (Fin n) ℝ,
      (((1 : GL (Fin n) ℝ), h) : AdelicGL n) * ((g, 1) : AdelicGL n) = (g, h) :=
    fun g => Prod.ext (one_mul g) (mul_one h)
  simp only [e] at hb
  have hle : eLpNorm (fun y : GL (Fin n) ℝ => (ψ : AdelicGL n → ℂ) (y, h)) 2
      ((haarR n).restrict S) ≤ M ^ (1 / 2 : ℝ) * eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n) := by
    rw [eLpNorm_two_eq hcont.aestronglyMeasurable, eLpNorm_two_eq hG.int.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simp_rw [ENNReal.rpow_two]
    exact hb
  have hfin : M ^ (1 / 2 : ℝ) * eLpNorm (ψ : AdelicGL n → ℂ) 2 (rsMeasure n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM) hG.memLp.eLpNorm_ne_top
  refine ⟨lt_of_le_of_lt hle hfin.lt_top, ?_⟩
  rw [norm_kirE, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin hle

theorem memLp_slice (hK : KirHyp V W φ τ) (h : GL (Fin n) FiniteAdeles)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) (ψ : TrSpan φ) :
    MemLp (fun y : GL (Fin n) ℝ => (ψ : AdelicGL n → ℂ) (y, h)) 2 ((haarR n).restrict S) := by
  obtain ⟨c, -, hc⟩ := slice_bound hK h hS
  exact (hc ψ).1

def sliceLin (hK : KirHyp V W φ τ) (h : GL (Fin n) FiniteAdeles) {S : Set (GL (Fin n) ℝ)}
    (hS : IsCompact S) : TrSpan φ →ₗ[ℂ] Lp ℂ 2 ((haarR n).restrict S) where
  toFun ψ := (memLp_slice hK h hS ψ).toLp _
  map_add' a b := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun y => rfl)
  map_smul' c a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun y => rfl)

theorem sliceLin_bound (hK : KirHyp V W φ τ) (h : GL (Fin n) FiniteAdeles)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) :
    ∃ c : ℝ, ∀ ψ : TrSpan φ, ‖sliceLin hK h hS ψ‖ ≤ c * ‖kirE hK ψ‖ := by
  obtain ⟨c, -, hc⟩ := slice_bound hK h hS
  refine ⟨c, fun ψ => ?_⟩
  show ‖(memLp_slice hK h hS ψ).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact (hc ψ).2

def sliceL (hK : KirHyp V W φ τ) (h : GL (Fin n) FiniteAdeles) {S : Set (GL (Fin n) ℝ)}
    (hS : IsCompact S) : KirH φ →L[ℂ] Lp ℂ 2 ((haarR n).restrict S) :=
  (sliceLin hK h hS).extendOfNorm (kirE hK)

theorem sliceL_kirE (hK : KirHyp V W φ τ) (h : GL (Fin n) FiniteAdeles)
    {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) (ψ : TrSpan φ) :
    sliceL hK h hS (kirE hK ψ) = sliceLin hK h hS ψ :=
  LinearMap.extendOfNorm_eq (kirE_denseRange hK) (sliceLin_bound hK h hS) ψ

theorem integral_mul_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X} {β : X → ℂ}
    (hβ : MemLp β 2 μ) (w : Lp ℂ 2 μ) :
    ∫ x, β x * (w : X → ℂ) x ∂μ = inner ℂ (hβ.star.toLp (star β)) w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hβ.star.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Pi.star_apply, RCLike.star_def, RCLike.conj_conj, mul_comm]

theorem gardF_eq_translate (α : GL (Fin n) ℝ → ℂ) (ψ : AdelicGL n → ℂ) (g : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) :
    gardF α ψ (g, h) = ∫ z, α (g⁻¹ * z) * ψ (z, h) ∂haarR n := by
  rw [gardF, ← integral_mul_left_eq_self (μ := haarR n) (fun z => α (g⁻¹ * z) * ψ (z, h)) g]
  congr 1
  funext y
  show α y * ψ ((g, h) * ((y, 1) : AdelicGL n)) = α (g⁻¹ * (g * y)) * ψ (g * y, h)
  rw [inv_mul_cancel_left]
  exact congrArg (fun w => α y * ψ w) (Prod.ext rfl (mul_one h))

theorem gardFun_eq_slice (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (h : GL (Fin n) FiniteAdeles) {S : Set (GL (Fin n) ℝ)}
    (hS : IsCompact S) {g : GL (Fin n) ℝ} (hg : ∀ z, α (g⁻¹ * z) ≠ 0 → z ∈ S) (v : KirH φ) :
    gardFun hK hα hαc v (g, h) =
      ∫ z in S, α (g⁻¹ * z) * (sliceL hK h hS v : GL (Fin n) ℝ → ℂ) z ∂haarR n := by
  have hβ : MemLp (fun z => α (g⁻¹ * z)) 2 ((haarR n).restrict S) :=
    ((hα.comp (continuous_const.mul continuous_id)).memLp_of_hasCompactSupport
      (hαc.comp_homeomorph (Homeomorph.mulLeft g⁻¹))).restrict S
  rw [integral_mul_Lp hβ]
  refine (kirE_denseRange hK).induction_on v (isClosed_eq (gardEval hK hα hαc (g, h)).continuous
    (continuous_const.inner (sliceL hK h hS).continuous)) fun ψ => ?_
  show gardFun hK hα hαc (kirE hK ψ) (g, h) = _
  rw [gardFun_kirE, sliceL_kirE, ← integral_mul_Lp hβ, gardF_eq_translate]
  calc ∫ z, α (g⁻¹ * z) * (ψ : AdelicGL n → ℂ) (z, h) ∂haarR n
      = ∫ z in S, α (g⁻¹ * z) * (ψ : AdelicGL n → ℂ) (z, h) ∂haarR n := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        by_contra hne
        exact hz (hg z (left_ne_zero_of_mul hne))
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_slice hK h hS ψ).coeFn_toLp] with z hz
        rw [show (sliceLin hK h hS ψ : GL (Fin n) ℝ → ℂ) = (memLp_slice hK h hS ψ).toLp _ from rfl,
          hz]

theorem realSmooth_gardFun (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hαs : Arch.Smooth α) (v : KirH φ) :
    Cusp.RealSmooth (gardFun hK hα hαc v) := by
  intro h
  show ContDiffOn ℝ ∞ (Arch.ext fun g => gardFun hK hα hαc v (g, h)) (Arch.unitSet n)
  set α' : GL (Fin n) ℝ → ℂ := fun g => α g⁻¹ with hα'd
  have hα'c : HasCompactSupport α' := hαc.comp_homeomorph (Homeomorph.inv _)
  set A : Arch.Mat n × Arch.Mat n → ℂ :=
    fun p => Arch.ext α' (Arch.toMat (Matrix.of p.2 * Matrix.of p.1)) with hAd
  have hA : ContDiff ℝ ∞ A := by
    refine (contDiff_ext_cc (smooth_comp_inv hαs) hα'c).comp ?_
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    show ContDiff ℝ ∞ fun p : Arch.Mat n × Arch.Mat n => (Matrix.of p.2 * Matrix.of p.1) i j
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ =>
      ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i k).comp contDiff_snd).mul
        ((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) k j).comp contDiff_fst)
  set Zz : GL (Fin n) ℝ → Arch.Mat n :=
    fun z => Arch.toMat ((z⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) with hZd
  have hZc : Continuous Zz := continuous_toMatGL'.comp continuous_inv
  have hcd : ∀ z, ContDiff ℝ ∞ (fun M => A (M, Zz z)) := fun z =>
    hA.comp (contDiff_id.prodMk contDiff_const)
  refine contDiffOn_of_locally_contDiffOn fun M₀ hM₀ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Arch.isOpen_unitSet M₀ hM₀
  have hcb : Metric.closedBall M₀ (ε / 2) ⊆ Arch.unitSet n :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  set B := unitOf '' Metric.closedBall M₀ (ε / 2) with hBd
  have hB : IsCompact B :=
    (isCompact_closedBall M₀ (ε / 2)).image_of_continuousOn (continuousOn_unitOf.mono hcb)
  set S := (fun p : GL (Fin n) ℝ × GL (Fin n) ℝ => p.1 * p.2) '' (B ×ˢ tsupport α) with hSd
  have hS : IsCompact S := (hB.prod hαc).image (continuous_fst.mul continuous_snd)
  have : IsFiniteMeasure ((haarR n).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  set k : GL (Fin n) ℝ → ℂ := (sliceL hK h hS v : GL (Fin n) ℝ → ℂ) with hkd
  have hk : Integrable k ((haarR n).restrict S) :=
    (Lp.memLp (sliceL hK h hS v)).integrable one_le_two
  set Φ : Arch.Mat n → GL (Fin n) ℝ → ℂ := fun M z => k z • A (M, Zz z) with hΦd
  have hΦ : ∀ z, ContDiffOn ℝ ∞ (fun M => Φ M z) (Metric.ball M₀ (ε / 2)) := fun z =>
    ((hcd z).const_smul (k z)).contDiffOn
  have hder : ∀ (m : ℕ) M z, iteratedFDeriv ℝ m (fun M => Φ M z) M =
      k z • (iteratedFDeriv ℝ m A (M, Zz z)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inl ℝ (Arch.Mat n) (Arch.Mat n) := by
    intro m M z
    rw [iteratedFDeriv_const_smul_apply' ((hcd z).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_slice' A hA]
  have hPB : Arch.ParamBound ((haarR n).restrict S) (Metric.ball M₀ (ε / 2)) Φ := by
    intro m
    refine ⟨fun M _ => ?_, fun M₁ _ => ?_⟩
    · simp_rw [hder]
      have hcz : Continuous fun z => (iteratedFDeriv ℝ m A (M, Zz z)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inl ℝ (Arch.Mat n) (Arch.Mat n) :=
        (ContinuousMultilinearMap.continuous_precomp
          fun _ => ContinuousLinearMap.inl ℝ (Arch.Mat n) (Arch.Mat n)).comp
          ((hA.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
            (continuous_const.prodMk hZc))
      exact (Lp.aestronglyMeasurable (sliceL hK h hS v)).smul hcz.aestronglyMeasurable
    · have hKc : IsCompact (Metric.closedBall M₁ 1 ×ˢ (Zz '' S)) :=
        (isCompact_closedBall M₁ 1).prod (hS.image hZc)
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
        (hA.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).continuousOn
      refine ⟨1, one_pos, fun z => max C 0 * ‖k z‖, hk.norm.const_mul _, ?_⟩
      filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with z hz M hM
      rw [hder, norm_smul]
      have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m A (M, Zz z))
        fun _ => ContinuousLinearMap.inl ℝ (Arch.Mat n) (Arch.Mat n)
      have hprod : ∏ _i : Fin m, ‖ContinuousLinearMap.inl ℝ (Arch.Mat n) (Arch.Mat n)‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
      have hCb : ‖iteratedFDeriv ℝ m A (M, Zz z)‖ ≤ max C 0 :=
        (hC (M, Zz z) ⟨Metric.ball_subset_closedBall hM, mem_image_of_mem Zz hz⟩).trans
          (le_max_left _ _)
      calc ‖k z‖ * ‖(iteratedFDeriv ℝ m A (M, Zz z)).compContinuousLinearMap
            fun _ => ContinuousLinearMap.inl ℝ (Arch.Mat n) (Arch.Mat n)‖
          ≤ ‖k z‖ * (max C 0 * 1) := by
            refine mul_le_mul_of_nonneg_left (hle.trans ?_) (norm_nonneg _)
            exact mul_le_mul hCb hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (le_max_right _ _)
        _ = max C 0 * ‖k z‖ := by ring
  have hint := Arch.contDiffOn_paramIntegral Metric.isOpen_ball hΦ hPB
  refine ⟨Metric.ball M₀ (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hε), ?_⟩
  refine (hint.congr fun M hM => ?_).mono inter_subset_right
  have hMu : M ∈ Arch.unitSet n := hcb (Metric.ball_subset_closedBall hM)
  have hg : ∀ z, α ((unitOf M)⁻¹ * z) ≠ 0 → z ∈ S := fun z hz =>
    ⟨(unitOf M, (unitOf M)⁻¹ * z), ⟨⟨M, Metric.ball_subset_closedBall hM, rfl⟩,
      subset_tsupport _ hz⟩, mul_inv_cancel_left (unitOf M) z⟩
  have e1 : Arch.ext (fun g => gardFun hK hα hαc v (g, h)) M =
      gardFun hK hα hαc v (unitOf M, h) := by
    have := Arch.ext_toMat (fun g => gardFun hK hα hαc v (g, h)) (unitOf M)
    rwa [toMat_unitOf hMu] at this
  rw [e1, gardFun_eq_slice hK hα hαc h hS hg v]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e2 : Arch.toMat (Matrix.of (Zz z) * Matrix.of M) =
      Arch.toMat (((z⁻¹ * unitOf M : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Units.val_mul, unitOf_val hMu]
    rfl
  show α ((unitOf M)⁻¹ * z) * k z = k z • Arch.ext α' (Arch.toMat (Matrix.of (Zz z) * Matrix.of M))
  rw [e2, Arch.ext_toMat, smul_eq_mul, mul_comm]
  show k z * α ((unitOf M)⁻¹ * z) = k z * α ((z⁻¹ * unitOf M)⁻¹)
  rw [mul_inv_rev, inv_inv]

theorem unitOf_toMat (g : GL (Fin n) ℝ) :
    unitOf (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ)) = g :=
  Units.ext (unitOf_val (Arch.toMat_mem g))

def famJ (G : GL (Fin n) ℝ → AdelicGL n → ℂ) (h : GL (Fin n) FiniteAdeles) :
    Arch.Mat n × Arch.Mat n → ℂ :=
  fun p => G (unitOf p.1) (unitOf p.2, h)

def JSmooth (G : GL (Fin n) ℝ → AdelicGL n → ℂ) : Prop :=
  ∀ h, ContDiffOn ℝ ∞ (famJ G h) (Arch.unitSet n ×ˢ Arch.unitSet n)

theorem famJ_toMat (G : GL (Fin n) ℝ → AdelicGL n → ℂ) (g y : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) :
    famJ G h (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ), Arch.toMat (y : Matrix (Fin n) (Fin n) ℝ)) =
      G g (y, h) := by
  simp only [famJ, unitOf_toMat]

def dfam (G : GL (Fin n) ℝ → AdelicGL n → ℂ) (h : GL (Fin n) FiniteAdeles)
    (X : Matrix (Fin n) (Fin n) ℝ) (p : Arch.Mat n × Arch.Mat n) : ℂ :=
  fderiv ℝ (famJ G h) p (0, Arch.toMat (Matrix.of p.2 * X))

theorem isOpen_unitSet2 : IsOpen (Arch.unitSet n ×ˢ Arch.unitSet n) :=
  Arch.isOpen_unitSet.prod Arch.isOpen_unitSet

theorem contDiffOn_dfam {G : GL (Fin n) ℝ → AdelicGL n → ℂ} (hG : JSmooth G)
    (h : GL (Fin n) FiniteAdeles) (X : Matrix (Fin n) (Fin n) ℝ) :
    ContDiffOn ℝ ∞ (dfam G h X) (Arch.unitSet n ×ˢ Arch.unitSet n) := by
  have h1 := (hG h).fderiv_of_isOpen isOpen_unitSet2 (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ (fun p : Arch.Mat n × Arch.Mat n =>
      ((0 : Arch.Mat n), Arch.toMat (Matrix.of p.2 * X))) :=
    contDiff_const.prodMk ((Arch.contDiff_mulRight X).comp contDiff_snd)
  exact h1.clm_apply h2.contDiffOn

theorem hasDerivAt_curve' (y : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Arch.toMat (((y * expGL (s • X) : GL (Fin n) ℝ)) :
        Matrix (Fin n) (Fin n) ℝ))
      (Arch.toMat (((y * expGL (t • X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X)) t := by
  have h := Arch.hasDerivAt_curve (y * expGL (t • X)) X
  have h2 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show Arch.toMat (((y * expGL (s • X) : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) =
    Arch.toMat (((y * expGL (t • X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      NormedSpace.exp ((s - t) • X))
  rw [← Cusp.expGL_val, ← Units.val_mul, mul_assoc, Arch.KirR.expGL_add_smul, add_sub_cancel]

theorem hasDerivAt_fam {G : GL (Fin n) ℝ → AdelicGL n → ℂ} (hG : JSmooth G)
    (g y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G g (y * expGL (s • X), h))
      (dfam G h X (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ),
        Arch.toMat (((y * expGL (t • X) : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ))) t := by
  have hmem : (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ),
      Arch.toMat (((y * expGL (t • X) : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)) ∈
        Arch.unitSet n ×ˢ Arch.unitSet n := ⟨Arch.toMat_mem g, Arch.toMat_mem (y * expGL (t • X))⟩
  have hd : DifferentiableAt ℝ (famJ G h) _ :=
    ((hG h).contDiffAt (isOpen_unitSet2.mem_nhds hmem)).differentiableAt (by simp)
  have hc : HasDerivAt (fun s : ℝ => (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ),
      Arch.toMat (((y * expGL (s • X) : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)))
      ((0 : Arch.Mat n),
        Arch.toMat (((y * expGL (t • X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X)) t :=
    (hasDerivAt_const t _).prodMk (hasDerivAt_curve' y X t)
  have := hd.hasFDerivAt.comp_hasDerivAt t hc
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (famJ_toMat G g _ h).symm

theorem JSmooth.lieDeriv {G : GL (Fin n) ℝ → AdelicGL n → ℂ} (hG : JSmooth G)
    (X : Matrix (Fin n) (Fin n) ℝ) : JSmooth fun g => lieDeriv X (G g) := by
  intro h
  refine (contDiffOn_dfam hG h X).congr fun p hp => ?_
  have e := (hasDerivAt_fam hG (unitOf p.1) (unitOf p.2) h X 0).deriv
  rw [zero_smul, Cusp.expGL_zero, mul_one, toMat_unitOf hp.1, toMat_unitOf hp.2] at e
  exact e

theorem continuous_fam {G : GL (Fin n) ℝ → AdelicGL n → ℂ} (hG : JSmooth G) (x : AdelicGL n) :
    Continuous fun g => G g x := by
  have e : (fun g => G g x) = fun g : GL (Fin n) ℝ =>
      famJ G x.2 (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ),
        Arch.toMat (x.1 : Matrix (Fin n) (Fin n) ℝ)) := by
    funext g
    rw [famJ_toMat]
  rw [e]
  exact (hG x.2).continuousOn.comp_continuous (continuous_toMatGL'.prodMk continuous_const)
    fun g => ⟨Arch.toMat_mem g, Arch.toMat_mem _⟩

theorem lieDeriv_int {G : GL (Fin n) ℝ → AdelicGL n → ℂ} (hG : JSmooth G)
    {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv X (fun x => ∫ g, α g * G g x ∂haarR n) =
      fun x => ∫ g, α g * lieDeriv X (G g) x ∂haarR n := by
  funext x
  set c : ℝ → Arch.Mat n := fun t =>
    Arch.toMat (((x.1 * expGL (t • X) : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) with hcd
  have hcc : Continuous c :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_curve' x.1 X t).continuousAt
  set D : ℝ × GL (Fin n) ℝ → ℂ := fun q =>
    dfam G x.2 X (Arch.toMat (q.2 : Matrix (Fin n) (Fin n) ℝ), c q.1) with hDd
  have hD : Continuous D :=
    (contDiffOn_dfam hG x.2 X).continuousOn.comp_continuous
      ((continuous_toMatGL'.comp continuous_snd).prodMk (hcc.comp continuous_fst))
      fun q => ⟨Arch.toMat_mem q.2, Arch.toMat_mem (x.1 * expGL (q.1 • X))⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hαc).exists_bound_of_continuousOn
    hD.continuousOn
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarR n)
    (F := fun t g => α g * G g (x.1 * expGL (t • X), x.2)) (F' := fun t g => α g * D (t, g))
    (x₀ := 0) (bound := fun g => ‖α g‖ * max C 0) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hα.mul (continuous_fam hG _)).aestronglyMeasurable)
    ((hα.mul (continuous_fam hG _)).integrable_of_hasCompactSupport hαc.mul_right)
    (hα.mul (hD.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun g t ht => ?_)
    ((hα.norm.mul continuous_const).integrable_of_hasCompactSupport hαc.norm.mul_right)
    (ae_of_all _ fun g t _ => (hasDerivAt_fam hG g x.1 x.2 X t).const_mul (α g))).2
  · show deriv (fun t : ℝ => ∫ g, α g * G g (x.1 * expGL (t • X), x.2) ∂haarR n) 0 = _
    rw [key.deriv]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show α g * D (0, g) = α g * deriv (fun t : ℝ => G g (x.1 * expGL (t • X), x.2)) 0
    rw [(hasDerivAt_fam hG g x.1 x.2 X 0).deriv]
  · rw [norm_mul]
    by_cases hg : g ∈ tsupport α
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
        exact ⟨ht.1.le, ht.2.le⟩
      exact mul_le_mul_of_nonneg_left ((hC (t, g) ⟨ht', hg⟩).trans (le_max_left _ _))
        (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero, zero_mul, zero_mul]

theorem fold_int {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α) :
    ∀ (Xs : List (Matrix (Fin n) (Fin n) ℝ)) {G : GL (Fin n) ℝ → AdelicGL n → ℂ}, JSmooth G →
      JSmooth (fun g => (Xs.map lieDeriv).foldr (fun D acc => D ∘ acc) id (G g)) ∧
      (Xs.map lieDeriv).foldr (fun D acc => D ∘ acc) id (fun x => ∫ g, α g * G g x ∂haarR n) =
        fun x => ∫ g, α g * (Xs.map lieDeriv).foldr (fun D acc => D ∘ acc) id (G g) x ∂haarR n
  | [], _, hG => ⟨hG, rfl⟩
  | X :: Xs, G, hG => by
    obtain ⟨h1, h2⟩ := fold_int hα hαc Xs hG
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    exact ⟨h1.lieDeriv X, by rw [h2]; exact lieDeriv_int h1 hα hαc X⟩

theorem casimir_int {G : GL (Fin n) ℝ → AdelicGL n → ℂ} (hG : JSmooth G)
    {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α) (k : ℕ) :
    casimir k (fun x => ∫ g, α g * G g x ∂haarR n) =
      fun x => ∫ g, α g * casimir k (G g) x ∂haarR n := by
  funext x
  have e : ∀ i : Fin k → Fin n, List.ofFn (fun r : Fin k =>
      lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (List.ofFn fun r : Fin k => Matrix.single (i r) (i (finRotate k r)) (1 : ℝ)).map lieDeriv :=
    fun i => by rw [List.map_ofFn]; rfl
  simp only [casimir, Finset.sum_apply, e]
  simp_rw [Finset.mul_sum]
  have hint : ∀ i : Fin k → Fin n, Integrable (fun g => α g *
      ((List.ofFn fun r : Fin k => Matrix.single (i r) (i (finRotate k r)) (1 : ℝ)).map
        lieDeriv).foldr (fun D acc => D ∘ acc) id (G g) x) (haarR n) := fun i =>
    (hα.mul (continuous_fam (fold_int hα hαc _ hG).1 x)).integrable_of_hasCompactSupport
      hαc.mul_right
  rw [integral_finsetSum Finset.univ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => congrFun (fold_int hα hαc _ hG).2 x

theorem jSmooth_rightReal {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ) :
    JSmooth fun g => rightReal g ψ := by
  intro h
  have hm : ContDiff ℝ ∞ (fun p : Arch.Mat n × Arch.Mat n =>
      Arch.toMat (Matrix.of p.2 * Matrix.of p.1)) := by
    unfold Arch.toMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  refine ((hψ h).comp hm.contDiffOn fun p hp => ?_).congr fun p hp => ?_
  · exact (show IsUnit (Matrix.of p.2 * Matrix.of p.1) from IsUnit.mul hp.2 hp.1)
  · have e : Arch.toMat (Matrix.of p.2 * Matrix.of p.1) =
        Arch.toMat (((unitOf p.2 * unitOf p.1 : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Units.val_mul, unitOf_val hp.1, unitOf_val hp.2]
    show ψ (unitOf p.2 * unitOf p.1, h) =
      Arch.ext (fun g => ψ (g, h)) (Arch.toMat (Matrix.of p.2 * Matrix.of p.1))
    rw [e, Arch.ext_toMat]

theorem gardF_eq_int (α : GL (Fin n) ℝ → ℂ) (ψ : AdelicGL n → ℂ) :
    gardF α ψ = fun x => ∫ g, α g * rightReal g ψ x ∂haarR n := by
  funext x
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  show α g * ψ (x.1 * g, x.2 * 1) = α g * ψ (x.1 * g, x.2)
  rw [mul_one]

theorem casimir_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) {c : ℕ → ℂ}
    (hc : ∀ ψ ∈ TrSpan φ, ∀ k, 1 ≤ k → k ≤ n → casimir k ψ = c k • ψ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) : casimir k (gardF α ψ) = c k • gardF α ψ := by
  rw [gardF_eq_int, casimir_int (jSmooth_rightReal (hK.realSmooth hψ)) hα hαc]
  funext x
  simp only [hc _ (rightReal_mem_trSpan hψ _) k hk1 hkn, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  ring

theorem gardF_eq_gardFun (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    gardF α ψ = gardFun hK hα hαc (kirE hK ⟨ψ, hψ⟩) :=
  funext fun x => (gardFun_kirE hK hα hαc ⟨ψ, hψ⟩ x).symm

theorem norm_gardF_le_bdd {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α)
    {ψ : AdelicGL n → ℂ} {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) (x : AdelicGL n) :
    ‖gardF α ψ x‖ ≤ (∫ g, ‖α g‖ ∂haarR n) * B := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hα.norm.mul continuous_const).integrable_of_hasCompactSupport hαc.norm.mul_right)
    (Eventually.of_forall fun g => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem isSmoothAuto_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hαs : Arch.Smooth α) {ψ : AdelicGL n → ℂ}
    (hψ : ψ ∈ TrSpan φ) : RSGlobal.IsSmoothAuto (gardF α ψ) where
  rational := gardF_eq_gardFun hK hα hαc hψ ▸ gardFun_leftInv hK hα hαc _
  smooth h := gardF_eq_gardFun hK hα hαc hψ ▸ realSmooth_gardFun hK hα hαc hαs _ h
  locallyConstant := by
    obtain ⟨U, hUo, -, hUinv⟩ := hK.exists_inv
    exact ⟨U, hUo, fun h hh => gardF_eq_gardFun hK hα hαc hψ ▸
      gardFun_rightFinite hK hα hαc hUinv _ hh⟩
  moderate _ := by
    obtain ⟨B, hB⟩ := (hK.good hψ).bdd
    exact ⟨(∫ g, ‖α g‖ ∂haarR n) * B, 0, fun g => by
      rw [pow_zero, mul_one]
      exact norm_gardF_le_bdd hα hαc hB _⟩

theorem gardF_whitOK (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) : WhitOK (gardF α ψ) :=
  gardF_eq_gardFun hK hα hαc hψ ▸ gardFun_whitOK hK hα hαc _

theorem gardF_unitCentral (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    UnitCentral τ (gardF α ψ) :=
  gardF_eq_gardFun hK hα hαc hψ ▸ gardFun_unitCentral hK hα hαc _

theorem isCuspForm_trSpan (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    Cusp.IsCuspForm ψ := by
  induction hψ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, χ, hχ, rfl⟩ := hf
    have hV := (archSpan_le_ucSub hK.rep hK.mem hK.cent hχ).1
    intro a ha han
    rw [Cusp.ct_rightReal ((hK.rep.1 χ hV).whitOK.nice a), hK.cusp χ hV a ha han]
    rfl
  | zero =>
    intro a _ _
    have h := Cusp.ct_smul ((hK.rep.1 φ hK.mem).whitOK.nice a) 0
    rwa [zero_smul, zero_smul] at h
  | add a b ha hb iha ihb =>
    intro k hk hkn
    rw [Cusp.ct_add ((hK.whitOK ha).nice k) ((hK.whitOK hb).nice k), iha k hk hkn, ihb k hk hkn,
      add_zero]
  | smul c a ha ih =>
    intro k hk hkn
    rw [Cusp.ct_smul ((hK.whitOK ha).nice k), ih k hk hkn, smul_zero]

theorem ct_gardF {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α)
    {ψ : AdelicGL n → ℂ} (hW : WhitOK ψ) (hψc : Continuous ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B)
    (hWg : WhitOK (gardF α ψ)) (a : ℕ) (x : AdelicGL n) :
    Cusp.ct a (gardF α ψ) x = ∫ z, α z * Cusp.ct a ψ (x.1 * z, x.2) ∂haarR n := by
  obtain ⟨L, hL, hP⟩ := hW.per a x.2
  have hP' : Cusp.Per a (gardF α ψ) x.2 L := fun k y => by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show α z * ψ (Cusp.unip a (Cusp.lat L k) * y * z, x.2 * 1) = α z * ψ (y * z, x.2 * 1)
    rw [mul_assoc, mul_one, hP k (y * z)]
  rw [Cusp.ct_eq (hWg.cont x.2) hL hP']
  have e : ∀ z, Cusp.ct a ψ (x.1 * z, x.2) = Cusp.ctAux a ψ L (x.1 * z, x.2) := fun z =>
    Cusp.ct_eq (g := (x.1 * z, x.2)) (hW.cont x.2) hL hP
  simp_rw [e]
  set F : (Cusp.Idx n → ℝ) × GL (Fin n) ℝ → ℂ := fun q =>
    α q.2 * ψ (Cusp.unip a (Cusp.scl L q.1) * (x.1 * q.2), x.2) with hFd
  have hFc : Continuous F := (hα.comp continuous_snd).mul (hψc.comp
    ((((Cusp.continuous_unip_real a).comp ((Cusp.continuous_scl L).comp continuous_fst)).mul
      (continuous_const.mul continuous_snd)).prodMk continuous_const))
  have hint : Integrable (fun q : UnitAddTorus (Cusp.Idx n) × GL (Fin n) ℝ =>
      F (Cusp.liftT q.1, q.2)) ((volume : Measure (UnitAddTorus (Cusp.Idx n))).prod (haarR n)) := by
    refine Integrable.mono' ((integrable_const B).mul_prod
      (hα.norm.integrable_of_hasCompactSupport hαc.norm)) ?_ (Eventually.of_forall fun q => ?_)
    · exact (hFc.measurable.comp ((Cusp.measurable_liftT.comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable
    · show ‖α q.2 * ψ _‖ ≤ B * ‖α q.2‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hs := integral_integral_swap (μ := (volume : Measure (UnitAddTorus (Cusp.Idx n))))
    (ν := haarR n) (f := fun t z => F (Cusp.liftT t, z)) hint
  unfold Cusp.ctAux Cusp.torusAvg Cusp.fiber
  simp_rw [← integral_const_mul]
  refine Eq.trans ?_ (hs.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show α z * ψ (Cusp.unip a (Cusp.scl L (Cusp.liftT t)) * x.1 * z, x.2 * 1) = F (Cusp.liftT t, z)
    rw [mul_assoc, mul_one]
  · rfl

theorem isCuspForm_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    Cusp.IsCuspForm (gardF α ψ) := by
  intro a ha han
  funext x
  obtain ⟨B, hB⟩ := (hK.good hψ).bdd
  rw [ct_gardF hα hαc (hK.whitOK hψ) (hK.good hψ).cont hB (gardF_whitOK hK hα hαc hψ) a x]
  simp [isCuspForm_trSpan hK hψ a ha han]

def lft (X : Matrix (Fin n) (Fin n) ℝ) (α : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℂ :=
  deriv (fun t : ℝ => α (expGL (t • X) * g)) 0

theorem expGL_neg_inv (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (expGL (t • -X))⁻¹ = expGL (t • X) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [smul_neg, ← neg_smul, Arch.KirR.expGL_add_smul, neg_add_cancel, zero_smul, Cusp.expGL_zero]

theorem hasDerivAt_lft {α : GL (Fin n) ℝ → ℂ} (hα : Arch.Smooth α) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (Arch.R (-X) (fun h => α h⁻¹) g⁻¹) 0 := by
  have h := Arch.hasDerivAt_R (smooth_comp_inv hα) (-X) g⁻¹
  rw [← Arch.R_eq (smooth_comp_inv hα)] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show α (expGL (t • X) * g) = α (g⁻¹ * expGL (t • -X))⁻¹
  rw [mul_inv_rev, inv_inv, expGL_neg_inv]

theorem lft_eq {α : GL (Fin n) ℝ → ℂ} (hα : Arch.Smooth α) (X : Matrix (Fin n) (Fin n) ℝ) :
    lft X α = fun g => Arch.R (-X) (fun h => α h⁻¹) g⁻¹ :=
  funext fun g => (hasDerivAt_lft hα X g).deriv

theorem smooth_lft {α : GL (Fin n) ℝ → ℂ} (hα : Arch.Smooth α) (X : Matrix (Fin n) (Fin n) ℝ) :
    Arch.Smooth (lft X α) := by
  rw [lft_eq hα X]
  exact smooth_comp_inv (Arch.smooth_R (smooth_comp_inv hα) (-X))

theorem continuous_of_smooth {V : GL (Fin n) ℝ → ℂ} (hV : Arch.Smooth V) : Continuous V := by
  have e : V = fun g : GL (Fin n) ℝ => Arch.ext V (Arch.toMat (g : Matrix (Fin n) (Fin n) ℝ)) :=
    funext fun g => (Arch.ext_toMat V g).symm
  rw [e]
  exact hV.continuousOn.comp_continuous continuous_toMatGL' fun g => Arch.toMat_mem g

theorem hasCompactSupport_lft {α : GL (Fin n) ℝ → ℂ} (hαc : HasCompactSupport α) (X : Matrix (Fin n) (Fin n) ℝ) : HasCompactSupport (lft X α) := by
  refine hαc.mono' fun g hg => ?_
  by_contra hgs
  apply hg
  have hc : Continuous fun t : ℝ => expGL (t • X) * g :=
    (Cusp.continuous_expGL X).mul continuous_const
  have hmem : (fun t : ℝ => expGL (t • X) * g) ⁻¹' (tsupport α)ᶜ ∈ 𝓝 (0 : ℝ) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    show (tsupport α)ᶜ ∈ 𝓝 (expGL ((0 : ℝ) • X) * g)
    rw [zero_smul, Cusp.expGL_zero, one_mul]
    exact (isClosed_tsupport α).isOpen_compl.mem_nhds hgs
  have hev : (fun t : ℝ => α (expGL (t • X) * g)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hmem] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  show deriv _ 0 = 0
  rw [hev.deriv_eq, deriv_const]

theorem lieDeriv_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hαs : Arch.Smooth α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (X : Matrix (Fin n) (Fin n) ℝ) : lieDeriv X (gardF α ψ) = -gardF (lft X α) ψ := by
  have hd : ∀ g, HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (lft X α g) 0 := fun g => by
    rw [lft_eq hαs X]
    exact hasDerivAt_lft hαs X g
  rw [gardF_eq_gardFun hK hα hαc hψ, gardF_eq_gardFun hK (continuous_of_smooth (smooth_lft hαs X))
    (hasCompactSupport_lft hαc X) hψ]
  exact lieDeriv_gardFun hK hα hαc _ _ hd _

theorem bword_gardF (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    ∀ (b : List (Cusp.Idx n)) {α : GL (Fin n) ℝ → ℂ}, Arch.Smooth α → HasCompactSupport α →
      ∃ β : GL (Fin n) ℝ → ℂ, Arch.Smooth β ∧ HasCompactSupport β ∧
        ∃ s : ℂ, Reduce.bword b (gardF α ψ) = s • gardF β ψ
  | [], α, hαs, hαc => ⟨α, hαs, hαc, 1, by rw [one_smul]; rfl⟩
  | rs :: b, α, hαs, hαc => by
    obtain ⟨β, hβs, hβc, s, hs⟩ := bword_gardF hK hψ b hαs hαc
    refine ⟨lft (Matrix.single rs.1 rs.2 (1 : ℝ)) β, smooth_lft hβs _,
      hasCompactSupport_lft hβc _, -s, ?_⟩
    rw [Reduce.bword_cons, hs, Cusp.lieDeriv_smul,
      lieDeriv_gardF hK (continuous_of_smooth hβs) hβc hβs hψ, smul_neg, neg_smul]

theorem gardF_decay (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hαs : Arch.Smooth α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (h : GL (Fin n) FiniteAdeles) (M : ℕ) :
    ∃ C : ℝ, ∀ y ∈ Reduce.siegel n, |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
      ‖gardF α ψ (y, h)‖ * realHeight y ^ M ≤ C := by
  have hW := gardF_whitOK hK hα hαc hψ
  have hRS := (isSmoothAuto_gardF hK hα hαc hαs hψ).realSmooth
  have hU : ∀ b : List (Cusp.Idx n), ∃ C : ℝ, ∀ g : GL (Fin n) ℝ,
      ‖Reduce.bword b (gardF α ψ) (g, h)‖ ≤ C * realHeight g ^ 0 := by
    intro b
    obtain ⟨β, hβs, hβc, s, hs⟩ := bword_gardF hK hψ b hαs hαc
    obtain ⟨B, hB⟩ := (hK.good hψ).bdd
    refine ⟨‖s‖ * ((∫ g, ‖β g‖ ∂haarR n) * B), fun g => ?_⟩
    rw [hs, pow_zero, mul_one, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_gardF_le_bdd (continuous_of_smooth hβs) hβc hB _)
      (norm_nonneg _)
  obtain ⟨C, hC⟩ := Reduce.decay_det_of hK.two ⟨0, fun a ha han m =>
    Reduce.cusp_decay hRS ha han (fun h => hW.per a h) (isCuspForm_gardF hK hα hαc hψ a ha han)
      h hU m⟩ one_pos M
  exact ⟨C, fun y hy hdet => hC y hy (by rw [hdet]; norm_num) hdet.le⟩

theorem admissible_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hαs : Arch.Smooth α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    RSGlobal.Admissible (rsMeasure n) fun g => gardF α ψ g * starRingEnd ℂ (gardF α ψ g) := by
  have hS := isSmoothAuto_gardF hK hα hαc hαs hψ
  have hc := RSGlobal.continuous_of_isSmoothAuto hS
  obtain ⟨B, hB⟩ := (hK.good hψ).bdd
  have hb : ∀ x, ‖gardF α ψ x‖ ≤ (∫ g, ‖α g‖ ∂haarR n) * B := norm_gardF_le_bdd hα hαc hB
  refine RSGlobal.admissible_rsMeasure (hc.mul (Complex.continuous_conj.comp hc)).measurable ?_
  obtain ⟨U, hUo, hU⟩ := hS.locallyConstant
  refine RSGlobal.siegelRapid_of_uniform ?_ ?_
  · obtain ⟨t, ht⟩ := Cusp.isCompact_Kf.elim_finite_subcover
      (fun i : GL (Fin n) FiniteAdeles =>
        (fun g => i⁻¹ * g) ⁻¹' (U : Set (GL (Fin n) FiniteAdeles)))
      (fun i => hUo.preimage (by fun_prop))
      (fun k _ => mem_iUnion.mpr ⟨k, by
        show k⁻¹ * k ∈ U
        rw [inv_mul_cancel]
        exact U.one_mem⟩)
    refine ⟨t, fun k hk => ?_⟩
    obtain ⟨i, hi, hki⟩ := mem_iUnion₂.mp (ht hk)
    refine ⟨i, hi, fun g => ?_⟩
    have e := congrFun (hU _ hki) (g, i)
    simp only [rightFinite, mul_inv_cancel_left] at e
    simp only [e]
  · intro h K
    obtain ⟨C, hC⟩ := gardF_decay hK hα hαc hαs hψ h K
    refine ⟨(∫ g, ‖α g‖ ∂haarR n) * B * C, fun y hy hdet => ?_⟩
    rw [norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul (hb _) (hC y hy hdet)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [Reduce.one_le_realHeight y]) _))
      ((norm_nonneg (gardF α ψ (y, h))).trans (hb _))

theorem lft_neg {α : GL (Fin n) ℝ → ℂ} (hα : Arch.Smooth α) (X : Matrix (Fin n) (Fin n) ℝ) :
    lft (-X) α = fun g => -lft X α g := by
  funext g
  have h0 : HasDerivAt (fun t : ℝ => α (expGL (t • X) * g)) (lft X α g) (-(0 : ℝ)) := by
    rw [neg_zero, lft_eq hα X]
    exact hasDerivAt_lft hα X g
  have h1 := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have e : (fun t : ℝ => α (expGL (t • X) * g)) ∘ Neg.neg =
      fun t : ℝ => α (expGL (t • -X) * g) := by
    funext t
    simp only [Function.comp_apply, neg_smul, smul_neg]
  rw [e, neg_one_smul] at h1
  exact h1.deriv

theorem hasDerivAt_lft_at {α : GL (Fin n) ℝ → ℂ} (hα : Arch.Smooth α)
    (Y : Matrix (Fin n) (Fin n) ℝ) (h : GL (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => α (expGL (s • Y) * h)) (lft Y α (expGL (t • Y) * h)) t := by
  have h0 : HasDerivAt (fun s : ℝ => α (expGL (s • Y) * (expGL (t • Y) * h)))
      (lft Y α (expGL (t • Y) * h)) 0 := by
    rw [lft_eq hα Y]
    exact hasDerivAt_lft hα Y _
  have h1 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h0)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show α (expGL (s • Y) * h) = α (expGL ((s - t) • Y) * (expGL (t • Y) * h))
  rw [← mul_assoc, Arch.KirR.expGL_add_smul, sub_add_cancel]

theorem kirRepL_gard_eq (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (u : KirH φ) (g : GL (Fin n) ℝ) :
    kirRepL hK g (gard hK hα hαc u) = ∫ h, α (g⁻¹ * h) • kirRepL hK h u ∂haarR n := by
  rw [kirRepL_gard, ← integral_mul_left_eq_self (μ := haarR n)
    (fun h => α (g⁻¹ * h) • kirRepL hK h u) g]
  congr 1
  funext h
  rw [inv_mul_cancel_left]

theorem hasDerivAt_kirRepL_gard (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hαs : Arch.Smooth α) (X : Matrix (Fin n) (Fin n) ℝ)
    (u : KirH φ) :
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (gard hK hα hαc u))
      (-gard hK (continuous_of_smooth (smooth_lft hαs X)) (hasCompactSupport_lft hαc X) u) 0 := by
  have hβs := smooth_lft hαs (-X)
  have hβ := continuous_of_smooth hβs
  have hβc := hasCompactSupport_lft hαc (-X)
  have ei : ∀ t : ℝ, (expGL (t • X))⁻¹ = expGL (t • -X) := fun t => by
    have := expGL_neg_inv (-X) t
    rwa [neg_neg] at this
  obtain ⟨C, hC⟩ := hβ.bounded_above_of_compact_support hβc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  set K' := (fun q : ℝ × GL (Fin n) ℝ => expGL (q.1 • X) * q.2) ''
    (Icc (-1 : ℝ) 1 ×ˢ tsupport (lft (-X) α)) with hK'
  have hK'c : IsCompact K' := (isCompact_Icc.prod hβc).image
    (((Cusp.continuous_expGL X).comp continuous_fst).mul continuous_snd)
  have e : ∀ t : ℝ, kirRepL hK (expGL (t • X)) (gard hK hα hαc u) =
      ∫ h, α (expGL (t • -X) * h) • kirRepL hK h u ∂haarR n := fun t => by
    rw [kirRepL_gard_eq, ei]
  have hF : ∀ t : ℝ, Continuous fun h => α (expGL (t • -X) * h) • kirRepL hK h u := fun t =>
    (hα.comp (continuous_const.mul continuous_id)).smul (continuous_kirRepL hK u)
  have hF' : ∀ t : ℝ, Continuous fun h => lft (-X) α (expGL (t • -X) * h) • kirRepL hK h u :=
    fun t => (hβ.comp (continuous_const.mul continuous_id)).smul (continuous_kirRepL hK u)
  have hF0 : Integrable (fun h => α (expGL ((0 : ℝ) • -X) * h) • kirRepL hK h u) (haarR n) := by
    have e1 : (fun h => α (expGL ((0 : ℝ) • -X) * h) • kirRepL hK h u) =
        fun h => α h • kirRepL hK h u := by
      funext h
      rw [zero_smul, Cusp.expGL_zero, one_mul]
    rw [e1]
    exact integrable_gard hK hα hαc u
  have hbi : Integrable (K'.indicator fun _ => C * ‖u‖) (haarR n) :=
    (integrableOn_const (C := C * ‖u‖) hK'c.measure_lt_top.ne).integrable_indicator
      hK'c.measurableSet
  have hbd : ∀ h : GL (Fin n) ℝ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖lft (-X) α (expGL (t • -X) * h) • kirRepL hK h u‖ ≤ K'.indicator (fun _ => C * ‖u‖) h := by
    intro h t ht
    rw [norm_smul, norm_kirRepL]
    by_cases hm : expGL (t • -X) * h ∈ tsupport (lft (-X) α)
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
        exact ⟨ht.1.le, ht.2.le⟩
      have hh : h ∈ K' := ⟨(t, expGL (t • -X) * h), ⟨ht', hm⟩, by
        show expGL (t • X) * (expGL (t • -X) * h) = h
        rw [← ei, mul_inv_cancel_left]⟩
      rw [Set.indicator_of_mem hh]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hC0 (norm_nonneg _)) _
  have hdd : ∀ h : GL (Fin n) ℝ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => α (expGL (t • -X) * h) • kirRepL hK h u)
        (lft (-X) α (expGL (t • -X) * h) • kirRepL hK h u) t := fun h t _ =>
    (hasDerivAt_lft_at hαs (-X) h t).smul_const (kirRepL hK h u)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarR n) (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    hF0 (hF' 0).aestronglyMeasurable (ae_of_all _ hbd) hbi (ae_of_all _ hdd)
  have e0 : ∫ h, lft (-X) α (expGL ((0 : ℝ) • -X) * h) • kirRepL hK h u ∂haarR n =
      -gard hK (continuous_of_smooth (smooth_lft hαs X)) (hasCompactSupport_lft hαc X) u := by
    rw [gard_apply, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [zero_smul, Cusp.expGL_zero, one_mul, lft_neg hαs X]
    exact neg_smul (lft X α h) (kirRepL hK h u)
  rw [← e0]
  exact key.2.congr_of_eventuallyEq (Eventually.of_forall e)

def lieWord (w : List (Matrix (Fin n) (Fin n) ℝ)) (F : AdelicGL n → ℂ) : AdelicGL n → ℂ :=
  w.foldr (fun X acc => lieDeriv X acc) F

theorem word_gard (hK : KirHyp V W φ τ) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ) :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) {α : GL (Fin n) ℝ → ℂ} (hαs : Arch.Smooth α)
      (hαc : HasCompactSupport α),
      ∃ β : GL (Fin n) ℝ → ℂ, ∃ hβs : Arch.Smooth β, ∃ hβc : HasCompactSupport β, ∃ s : ℂ,
        lieWord w (gardF α ψ) = s • gardF β ψ ∧
        ∀ u : KirH φ, dpiW hK w (gard hK (continuous_of_smooth hαs) hαc u) =
          s • gard hK (continuous_of_smooth hβs) hβc u
  | [], α, hαs, hαc => ⟨α, hαs, hαc, 1, by rw [one_smul]; rfl, fun u => by rw [one_smul]; rfl⟩
  | X :: w, α, hαs, hαc => by
    obtain ⟨β, hβs, hβc, s, h1, h2⟩ := word_gard hK hψ w hαs hαc
    refine ⟨lft X β, smooth_lft hβs X, hasCompactSupport_lft hβc X, -s, ?_, fun u => ?_⟩
    · show lieDeriv X (lieWord w (gardF α ψ)) = _
      rw [h1, Cusp.lieDeriv_smul, lieDeriv_gardF hK (continuous_of_smooth hβs) hβc hβs hψ,
        smul_neg, neg_smul]
    · rw [dpiW_cons, h2]
      have hd := (hasDerivAt_kirRepL_gard hK (continuous_of_smooth hβs) hβc hβs X u).const_smul s
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => map_smul _ s _)).deriv.trans ?_
      rw [smul_neg]
      exact (neg_smul s (gard hK (continuous_of_smooth (smooth_lft hβs X))
        (hasCompactSupport_lft hβc X) u)).symm

theorem kirT_lieWord_gardF {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {α : GL (Fin (r + 2)) ℝ → ℂ} (hαs : Arch.Smooth α) (hαc : HasCompactSupport α)
    {ψ : AdelicGL (r + 2) → ℂ} (hψ : ψ ∈ TrSpan φ) (w : List (Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ)) :
    ∃ hm : MemLp (fun p => kirF (lieWord w (gardF α ψ)) (Arch.iwPt p)) 2 (Arch.μK r),
      kirT hK hL hκ hK0 (dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ⟨ψ, hψ⟩))) =
        hm.toLp _ := by
  obtain ⟨β, hβs, hβc, s, h1, h2⟩ := word_gard hK hψ w hαs hαc
  obtain ⟨hm, hk⟩ := kirT_gard_kirE hK hL hκ hK0 (continuous_of_smooth hβs) hβc ⟨ψ, hψ⟩
  have e : (fun p => kirF (lieWord w (gardF α ψ)) (Arch.iwPt p)) =
      fun p => s * kirF (gardF β ψ) (Arch.iwPt p) := by
    funext p
    rw [h1]
    exact whit_smul (gardF_whitOK hK (continuous_of_smooth hβs) hβc hψ) s _
  rw [e, h2, map_smul, hk]
  exact ⟨hm.const_mul s, (MemLp.toLp_const_smul s hm).symm⟩

theorem gardF_rightReal (β : GL (Fin n) ℝ → ℂ) (ψ : AdelicGL n → ℂ) (g : GL (Fin n) ℝ) :
    rightReal g (gardF β ψ) = gardF (fun z => β (g⁻¹ * z)) ψ := by
  funext x
  show gardF β ψ (x.1 * g, x.2) = gardF (fun z => β (g⁻¹ * z)) ψ x
  rw [gardF, gardF, ← integral_mul_left_eq_self (μ := haarR n)
    (fun z => β (g⁻¹ * z) * ψ (x * ((z, 1) : AdelicGL n))) g]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show β z * ψ (x.1 * g * z, x.2 * 1) = β (g⁻¹ * (g * z)) * ψ (x.1 * (g * z), x.2 * 1)
  rw [inv_mul_cancel_left, mul_assoc]

theorem Rw_whit_gardF (hK : KirHyp V W φ τ) {α : GL (Fin n) ℝ → ℂ} (hαs : Arch.Smooth α)
    (hαc : HasCompactSupport α) {ψ : AdelicGL n → ℂ} (hψ : ψ ∈ TrSpan φ)
    (h : GL (Fin n) FiniteAdeles) : ∀ w : List (Matrix (Fin n) (Fin n) ℝ),
      Arch.Rw w (fun y => whit (gardF α ψ) (y, h)) = fun y => whit (lieWord w (gardF α ψ)) (y, h)
  | [] => rfl
  | X :: w => by
    rw [Arch.Rw_cons, Rw_whit_gardF hK hαs hαc hψ h w]
    obtain ⟨β, hβs, hβc, s, h1, -⟩ := word_gard hK hψ w hαs hαc
    have hRS : Cusp.RealSmooth (lieWord w (gardF α ψ)) := by
      rw [h1]
      exact (isSmoothAuto_gardF hK (continuous_of_smooth hβs) hβc hβs hψ).realSmooth.smul s
    have hW : WhitOK (lieWord w (gardF α ψ)) := by
      rw [h1]
      exact (gardF_whitOK hK (continuous_of_smooth hβs) hβc hψ).smul s
    exact (Arch.whit_lieDeriv hRS hW h X).symm

theorem kirN_gardF {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {α : GL (Fin (r + 2)) ℝ → ℂ} (hαs : Arch.Smooth α) (hαc : HasCompactSupport α)
    {ψ : AdelicGL (r + 2) → ℂ} (hψ : ψ ∈ TrSpan φ) (w : List (Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ))
    (g : GL (Fin (r + 2)) ℝ) :
    eLpNorm (fun p => Arch.rTr g (Arch.Rw w (fun y => whit (gardF α ψ) (y, 1)))
      (Arch.blkGL (r + 1) 1 (Arch.iwPt p))) 2 (Arch.μK r) =
      ENNReal.ofReal (Real.sqrt κ *
        ‖dpiW hK w (gard hK (continuous_of_smooth hαs) hαc (kirE hK ⟨ψ, hψ⟩))‖) := by
  obtain ⟨β, hβs, hβc, s, h1, h2⟩ := word_gard hK hψ w hαs hαc
  have hβ := continuous_of_smooth hβs
  have hβ' : Continuous fun z => β (g⁻¹ * z) := hβ.comp (continuous_const.mul continuous_id)
  have hβ'c : HasCompactSupport fun z => β (g⁻¹ * z) := hβc.comp_homeomorph (Homeomorph.mulLeft g⁻¹)
  have hWβ := gardF_whitOK hK hβ hβc hψ
  have eF : Arch.rTr g (Arch.Rw w (fun y => whit (gardF α ψ) (y, 1))) =
      fun y => s * whit (gardF (fun z => β (g⁻¹ * z)) ψ) (y, 1) := by
    rw [Rw_whit_gardF hK hαs hαc hψ 1 w, h1, ← Arch.whit_rightReal (hWβ.smul s) g 1]
    funext y
    rw [show rightReal g (s • gardF β ψ) = s • rightReal g (gardF β ψ) from rfl, gardF_rightReal]
    exact whit_smul (gardF_whitOK hK hβ' hβ'c hψ) s _
  obtain ⟨hm, hk⟩ := kirT_gard_kirE hK hL hκ hK0 hβ' hβ'c ⟨ψ, hψ⟩
  have eg : gard hK hβ' hβ'c (kirE hK ⟨ψ, hψ⟩) = kirRepL hK g (gard hK hβ hβc (kirE hK ⟨ψ, hψ⟩)) := by
    rw [kirRepL_gard_eq, gard_apply]
  have eN : eLpNorm (fun p => kirF (gardF (fun z => β (g⁻¹ * z)) ψ) (Arch.iwPt p)) 2 (Arch.μK r) =
      ENNReal.ofReal (Real.sqrt κ * ‖gard hK hβ hβc (kirE hK ⟨ψ, hψ⟩)‖) := by
    rw [← norm_kirRepL hK g, ← eg, ← norm_kirT hK hL hκ hK0, hk, Lp.norm_toLp,
      ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  rw [eF, h2, norm_smul, mul_left_comm, ENNReal.ofReal_mul (norm_nonneg _), ← eN, ofReal_norm]
  exact eLpNorm_const_smul s (fun p => kirF (gardF (fun z => β (g⁻¹ * z)) ψ) (Arch.iwPt p)) 2 _

theorem kirN_gardF_bdd {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    {α : GL (Fin (r + 2)) ℝ → ℂ} (hαs : Arch.Smooth α) (hαc : HasCompactSupport α)
    {ψ : AdelicGL (r + 2) → ℂ} (hψ : ψ ∈ TrSpan φ) (w : List (Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ)) :
    ∃ B : ENNReal, B ≠ ⊤ ∧
      ∀ g, eLpNorm (fun p => Arch.rTr g (Arch.Rw w (fun y => whit (gardF α ψ) (y, 1)))
        (Arch.blkGL (r + 1) 1 (Arch.iwPt p))) 2 (Arch.μK r) ≤ B :=
  ⟨_, ENNReal.ofReal_ne_top, fun g => (kirN_gardF hK hL hκ hK0 hαs hαc hψ w g).le⟩

def DVec (hK : KirHyp V W φ τ) (u : KirH φ) : Prop :=
  ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ),
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (dpiW hK w u)) (dpiW hK (X :: w) u) 0

theorem dpiW_append (hK : KirHyp V W φ τ) (w w' : List (Matrix (Fin n) (Fin n) ℝ)) (u : KirH φ) :
    dpiW hK (w ++ w') u = dpiW hK w (dpiW hK w' u) := by
  simp only [dpiW, List.foldr_append]

theorem DVec.dpiW {hK : KirHyp V W φ τ} {u : KirH φ} (hu : DVec hK u)
    (w' : List (Matrix (Fin n) (Fin n) ℝ)) : DVec hK (dpiW hK w' u) := fun w X => by
  rw [← dpiW_append, ← dpiW_append]
  exact hu (w ++ w') X

theorem DVec.dpi {hK : KirHyp V W φ τ} {u : KirH φ} (hu : DVec hK u)
    (X : Matrix (Fin n) (Fin n) ℝ) : DVec hK (dpi hK X u) :=
  hu.dpiW [X]

theorem dpiW_zero (hK : KirHyp V W φ τ) : ∀ w : List (Matrix (Fin n) (Fin n) ℝ), dpiW hK w 0 = 0
  | [] => rfl
  | X :: w => by
    rw [dpiW_cons, dpiW_zero hK w]
    show deriv (fun t : ℝ => kirRepL hK (expGL (t • X)) 0) 0 = 0
    simp only [map_zero, deriv_const]

theorem dVec_zero (hK : KirHyp V W φ τ) : DVec hK 0 := fun w X => by
  rw [dpiW_zero, dpiW_zero]
  simp only [map_zero]
  exact hasDerivAt_const _ _

theorem dpiW_add (hK : KirHyp V W φ τ) {a b : KirH φ} (ha : DVec hK a) (hb : DVec hK b) :
    ∀ w : List (Matrix (Fin n) (Fin n) ℝ), dpiW hK w (a + b) = dpiW hK w a + dpiW hK w b
  | [] => rfl
  | X :: w => by
    rw [dpiW_cons, dpiW_add hK ha hb w]
    exact (((ha w X).add (hb w X)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => map_add _ _ _)).deriv

theorem dpiW_smul (hK : KirHyp V W φ τ) {a : KirH φ} (ha : DVec hK a) (c : ℂ) :
    ∀ w : List (Matrix (Fin n) (Fin n) ℝ), dpiW hK w (c • a) = c • dpiW hK w a
  | [] => rfl
  | X :: w => by
    rw [dpiW_cons, dpiW_smul hK ha c w]
    exact (((ha w X).const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun t => map_smul _ _ _)).deriv

theorem DVec.add {hK : KirHyp V W φ τ} {a b : KirH φ} (ha : DVec hK a) (hb : DVec hK b) :
    DVec hK (a + b) := fun w X => by
  rw [dpiW_add hK ha hb, dpiW_add hK ha hb]
  exact ((ha w X).add (hb w X)).congr_of_eventuallyEq (Eventually.of_forall fun t => map_add _ _ _)

theorem DVec.smul {hK : KirHyp V W φ τ} {a : KirH φ} (ha : DVec hK a) (c : ℂ) :
    DVec hK (c • a) := fun w X => by
  rw [dpiW_smul hK ha, dpiW_smul hK ha]
  exact ((ha w X).const_smul c).congr_of_eventuallyEq
    (Eventually.of_forall fun t => map_smul _ _ _)

theorem dpiW_sum (hK : KirHyp V W φ τ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) {z : ι → KirH φ}
    (hz : ∀ i, DVec hK (z i)) (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    DVec hK (∑ i ∈ s, c i • z i) ∧
      dpiW hK w (∑ i ∈ s, c i • z i) = ∑ i ∈ s, c i • dpiW hK w (z i) := by
  classical
  refine Finset.induction_on s ⟨by simpa using dVec_zero hK, by simp [dpiW_zero]⟩ ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact ⟨((hz a).smul (c a)).add ih.1,
    by rw [dpiW_add hK ((hz a).smul (c a)) ih.1, dpiW_smul hK (hz a), ih.2]⟩

theorem dpi_eq_of {hK : KirHyp V W φ τ} {X : Matrix (Fin n) (Fin n) ℝ} {u z : KirH φ}
    (h : HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) z 0) : dpi hK X u = z :=
  h.deriv

theorem inner_kirRepL (hK : KirHyp V W φ τ) (g : GL (Fin n) ℝ) (a b : KirH φ) :
    inner ℂ (kirRepL hK g a) (kirRepL hK g b) = inner ℂ a b :=
  (kirRep hK g).inner_map_map a b

theorem inner_dpi (hK : KirHyp V W φ τ) {X : Matrix (Fin n) (Fin n) ℝ} {u z : KirH φ}
    (hz : HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) z 0) (ψ : TrSpan φ) :
    inner ℂ z (kirE hK ψ) = -inner ℂ u (kirE hK (lieT hK X ψ)) := by
  have h := hz.inner ℂ (hasDerivAt_kirE hK X ψ)
  have hc : (fun t : ℝ => inner ℂ (kirRepL hK (expGL (t • X)) u)
      (kirRepL hK (expGL (t • X)) (kirE hK ψ))) = fun _ => inner ℂ u (kirE hK ψ) :=
    funext fun t => inner_kirRepL hK _ u _
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) (inner ℂ u (kirE hK ψ)))
  simp only [zero_smul, Cusp.expGL_zero, kirRepL_one, ContinuousLinearMap.id_apply] at h0
  linear_combination h0

theorem eq_zero_of_inner_kirE (hK : KirHyp V W φ τ) {z : KirH φ}
    (hz : ∀ ψ : TrSpan φ, inner ℂ z (kirE hK ψ) = 0) : z = 0 := by
  have e := (kirE_denseRange hK).equalizer (g := fun x : KirH φ => inner ℂ z x)
    (h := fun _ => (0 : ℂ))
    (by exact (innerSL ℂ z).continuous) continuous_const (funext hz)
  exact inner_self_eq_zero.mp (congrFun e z)

theorem lieDeriv_addX {ψ : AdelicGL n → ℂ} (hψ : Cusp.RealSmooth ψ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : lieDeriv (X + Y) ψ = lieDeriv X ψ + lieDeriv Y ψ := by
  funext g
  rw [Pi.add_apply, hψ.lieDeriv_eq, hψ.lieDeriv_eq, hψ.lieDeriv_eq, ← map_add]
  congr 1
  funext i j
  simp [Cusp.toPi, Matrix.mul_add]

theorem dpi_addX (hK : KirHyp V W φ τ) {u : KirH φ} (hu : DVec hK u)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : dpi hK (X + Y) u = dpi hK X u + dpi hK Y u := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_kirE hK fun ψ => ?_
  have e : lieT hK (X + Y) ψ = lieT hK X ψ + lieT hK Y ψ :=
    Subtype.ext (lieDeriv_addX (hK.realSmooth ψ.2) X Y)
  rw [inner_sub_left, inner_add_left, inner_dpi hK (z := dpi hK (X + Y) u) (hu [] (X + Y)) ψ,
    inner_dpi hK (z := dpi hK X u) (hu [] X) ψ, inner_dpi hK (z := dpi hK Y u) (hu [] Y) ψ, e,
    map_add, inner_add_right]
  ring

theorem dpi_smulX (hK : KirHyp V W φ τ) {u : KirH φ} (hu : DVec hK u) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : dpi hK (c • X) u = (c : ℂ) • dpi hK X u := by
  have h0 : HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) (dpi hK X u) (c * 0) := by
    rw [mul_zero]
    exact hu [] X
  have hl : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h := h0.scomp (0 : ℝ) hl
  have e : dpi hK (c • X) u = c • dpi hK X u := by
    refine dpi_eq_of (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp only [Function.comp_apply, smul_smul, mul_comm c t]
  rw [e]
  exact (algebraMap_smul ℂ c (dpi hK X u)).symm

theorem dpi_zeroX (hK : KirHyp V W φ τ) (u : KirH φ) : dpi hK 0 u = 0 := by
  show deriv (fun t : ℝ => kirRepL hK (expGL (t • (0 : Matrix (Fin n) (Fin n) ℝ))) u) 0 = 0
  simp only [smul_zero, Cusp.expGL_zero, kirRepL_one, ContinuousLinearMap.id_apply, deriv_const]

theorem dpi_sumX (hK : KirHyp V W φ τ) {u : KirH φ} (hu : DVec hK u) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (Z : ι → Matrix (Fin n) (Fin n) ℝ) :
    dpi hK (∑ i ∈ s, c i • Z i) u = ∑ i ∈ s, (c i : ℂ) • dpi hK (Z i) u := by
  classical
  refine Finset.induction_on s (by simpa using dpi_zeroX hK u) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, dpi_addX hK hu, dpi_smulX hK hu, ih]

theorem continuous_dpiW_fam (hK : KirHyp V W φ τ) {T : Type*} [TopologicalSpace T] :
    ∀ w : List (T → Matrix (Fin n) (Fin n) ℝ), (∀ Y ∈ w, Continuous Y) → ∀ v : KirH φ,
      DVec hK v → Continuous fun t => dpiW hK (w.map fun Y => Y t) v := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ v _; exact continuous_const
  | append_singleton w Y ih =>
    intro hw v hv
    have hY : Continuous Y := hw Y (by simp)
    have hw' : ∀ Z ∈ w, Continuous Z := fun Z hZ => hw Z (by simp [hZ])
    let b := Module.finBasis ℝ (Matrix (Fin n) (Fin n) ℝ)
    have e : (fun t => dpiW hK ((w ++ [Y]).map fun Z => Z t) v) = fun t =>
        ∑ i, ((b.equivFun (Y t) i : ℝ) : ℂ) • dpiW hK (w.map fun Z => Z t) (dpi hK (b i) v) := by
      funext t
      rw [List.map_append, dpiW_append, List.map_singleton]
      show dpiW hK _ (dpi hK (Y t) v) = _
      conv_lhs => rw [← b.sum_equivFun (Y t)]
      rw [dpi_sumX hK hv]
      exact (dpiW_sum hK _ _ (fun i => hv.dpi (b i)) _).2
    rw [e]
    have hb : Continuous fun t => b.equivFun (Y t) :=
      (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap).comp hY
    exact continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp hb)).smul
        (ih hw' _ (hv.dpi (b i)))

theorem hasDerivAt_Ad (hK : KirHyp V W φ τ) (h : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    {u z : KirH φ} (hz : HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • Arch.Ad h X)) u) z 0) :
    HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) (kirRepL hK h u)) (kirRepL hK h z) 0 := by
  have h2 := ((kirRepL hK h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show kirRepL hK (expGL (t • X)) (kirRepL hK h u) = kirRepL hK h (kirRepL hK (expGL (t • Arch.Ad h X)) u)
  rw [Arch.expGL_Ad]
  show ((kirRepL hK (expGL (t • X))).comp (kirRepL hK h)) u =
    ((kirRepL hK h).comp (kirRepL hK (h⁻¹ * expGL (t • X) * h))) u
  rw [← kirRepL_mul, ← kirRepL_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem dpiW_kirRepL (hK : KirHyp V W φ τ) {v : KirH φ} (hv : DVec hK v) (h : GL (Fin n) ℝ) :
    ∀ w : List (Matrix (Fin n) (Fin n) ℝ),
      dpiW hK w (kirRepL hK h v) = kirRepL hK h (dpiW hK (w.map (Arch.Ad h)) v)
  | [] => rfl
  | X :: w => by
    rw [dpiW_cons, dpiW_kirRepL hK hv h w]
    exact dpi_eq_of (hasDerivAt_Ad hK h X (hv (w.map (Arch.Ad h)) (Arch.Ad h X)))

theorem DVec.kirRepL {hK : KirHyp V W φ τ} {v : KirH φ} (hv : DVec hK v) (h : GL (Fin n) ℝ) :
    DVec hK (kirRepL hK h v) := fun w X => by
  rw [dpiW_kirRepL hK hv h w, dpiW_kirRepL hK hv h (X :: w)]
  exact hasDerivAt_Ad hK h X (hv (w.map (Arch.Ad h)) (Arch.Ad h X))

theorem continuous_kirRepL_fam (hK : KirHyp V W φ τ) {T : Type*} [TopologicalSpace T]
    {g : T → GL (Fin n) ℝ} {a : T → KirH φ} (hg : Continuous g) (ha : Continuous a) :
    Continuous fun t => kirRepL hK (g t) (a t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ t, ‖kirRepL hK (g t) (a t) - kirRepL hK (g t₀) (a t₀)‖ ≤
      ‖a t - a t₀‖ + ‖kirRepL hK (g t) (a t₀) - kirRepL hK (g t₀) (a t₀)‖ := by
    intro t
    have e1 : kirRepL hK (g t) (a t) - kirRepL hK (g t₀) (a t₀) =
        kirRepL hK (g t) (a t - a t₀) + (kirRepL hK (g t) (a t₀) - kirRepL hK (g t₀) (a t₀)) := by
      rw [map_sub]
      abel
    rw [e1, ← norm_kirRepL hK (g t) (a t - a t₀)]
    exact norm_add_le _ _
  refine squeeze_zero (fun t => norm_nonneg _) e ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (ha.tendsto t₀)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (((continuous_kirRepL hK (a t₀)).comp hg).tendsto t₀)
  simpa using h1.add h2

theorem continuous_Ad (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun h : GL (Fin n) ℝ => Arch.Ad h X :=
  (Units.continuous_coe_inv.matrix_mul continuous_const).matrix_mul Units.continuous_val

theorem smoothVec_of_dVec (hK : KirHyp V W φ τ) {v : KirH φ} (hv : DVec hK v) : SmoothVec hK v := by
  refine ⟨fun w X h => hv.kirRepL h w X, fun w => ?_⟩
  have e : (fun h => dpiW hK w (kirRepL hK h v)) = fun h =>
      kirRepL hK h (dpiW hK ((w.map fun X h => Arch.Ad h X).map fun Y => Y h) v) := by
    funext h
    rw [dpiW_kirRepL hK hv h w, List.map_map]
    rfl
  rw [e]
  refine continuous_kirRepL_fam hK continuous_id (continuous_dpiW_fam hK _ ?_ v hv)
  intro Y hY
  obtain ⟨X, -, rfl⟩ := List.mem_map.mp hY
  exact continuous_Ad X

theorem dVec_of_closed (hK : KirHyp V W φ τ) {P : KirH φ → Prop}
    (hP : ∀ u, P u → ∀ X, ∃ u', P u' ∧ HasDerivAt (fun t : ℝ => kirRepL hK (expGL (t • X)) u) u' 0)
    {v : KirH φ} (hv : P v) : DVec hK v := by
  have hw : ∀ w : List (Matrix (Fin n) (Fin n) ℝ), P (dpiW hK w v) := by
    intro w
    induction w with
    | nil => exact hv
    | cons X w ih =>
      obtain ⟨u', hu', hd⟩ := hP _ ih X
      rw [dpiW_cons, dpi_eq_of hd]
      exact hu'
  intro w X
  obtain ⟨u', -, hd⟩ := hP _ (hw w) X
  rw [dpiW_cons, dpi_eq_of hd]
  exact hd

theorem smoothVec_of_kirSmooth {r : ℕ} {V W : Submodule ℂ (AdelicGL (r + 2) → ℂ)}
    {φ : AdelicGL (r + 2) → ℂ} {τ : ℝ} (hK : KirHyp V W φ τ)
    (hL : ∀ ψ ∈ TrSpan φ, MemLp (fun p => kirF ψ (Arch.iwPt p)) 2 (Arch.μK r)) {κ : ℝ} (hκ : 0 < κ)
    (hK0 : ∀ ψ₁ ∈ TrSpan φ, ∀ ψ₂ ∈ TrSpan φ,
      ∫ p, kirF ψ₁ (Arch.iwPt p) * starRingEnd ℂ (kirF ψ₂ (Arch.iwPt p)) ∂Arch.μK r =
        κ * ∫ g, ψ₁ g * starRingEnd ℂ (ψ₂ g) ∂rsMeasure (r + 2))
    (hne : ∃ g : GL (Fin (r + 2)) ℝ, whit φ (g, 1) ≠ 0) {v : KirH φ}
    (hv : KirSmooth hK hL hκ hK0 hne v) : SmoothVec hK v :=
  smoothVec_of_dVec hK (dVec_of_closed hK
    (fun _ hu X => KirSmooth.hasDerivAt hK hL hκ hK0 hne hu X) hv)

end Selberg.Automorphic.RS
