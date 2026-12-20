module

public import SelbergOrthogonality.Automorphic.RS.Step
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.RS.ConvClass

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset Matrix Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal
open Selberg.Automorphic.Eisenstein (Euc FinSB eisenstein finPart ratToR congrSet isOpen_congrSet
  one_mem_congrSet chosenPair chosenPair_spec)
open Set
open scoped ENNReal SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem fs_lt_top (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {σ : ℝ} (hσ : 1 < σ) (g : AdelicGL n) : fs Φ Φf σ g < ⊤ := by
  have h := (eisenstein_eq_tsum hn hΦ hΦf hσ g).1
  set c₀ : Cos (mira n) := Quotient.mk _ (1 : GL (Fin n) ℚ)
  have hr : Measure.rep c₀ ∈ mira n := by
    have := rightRel_rep_mk (mira n) 1
    rw [one_mul] at this
    exact (mira n).inv_mem_iff.mp this
  calc fs Φ Φf σ g = fs Φ Φf σ (Measure.rep c₀ • g) := (fs_smul_mira hr g).symm
    _ ≤ ∑' c : Cos (mira n), fs Φ Φf σ (Measure.rep c • g) :=
        ENNReal.le_tsum (f := fun c : Cos (mira n) => fs Φ Φf σ (Measure.rep c • g)) c₀
    _ < ⊤ := lt_top_iff_ne_top.mpr h

theorem integral_polar {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C D : α → ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ x, (A x - B x + I * C x - I * D x) / 4 ∂μ =
      ((∫ x, A x ∂μ) - (∫ x, B x ∂μ) + I * (∫ x, C x ∂μ) - I * (∫ x, D x ∂μ)) / 4 := by
  have h1 : Integrable (fun x => A x - B x + I * C x) μ := (hA.sub hB).add (hC.const_mul I)
  have h2 : Integrable (fun x => A x - B x) μ := hA.sub hB
  rw [integral_div, integral_sub h1 (hD.const_mul I), integral_add h2 (hC.const_mul I),
    integral_sub hA hB, integral_const_mul, integral_const_mul]

theorem isCuspForm_add_smul {φ φ' : AdelicGL n → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    (hc : IsCuspForm φ) (hc' : IsCuspForm φ') (c : ℂ) : IsCuspForm (φ + c • φ') := by
  intro a ha han
  rw [ct_add (hφ.nice a) ((hφ'.smul c).nice a), ct_smul (hφ'.nice a), hc a ha han,
    hc' a ha han, smul_zero, add_zero]

theorem continuous_whit' {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) : Continuous (whit φ) := by
  have e : whit φ = sA φ n := funext (whit_eq_sA hφ)
  rw [e]
  exact continuous_sA hφ le_rfl

theorem toReal_lintegral_sq {S : Set (AdelicGL n)} {μ : Measure (AdelicGL n)}
    {W : AdelicGL n → ℂ} (hW : Measurable W) {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f)
    (hft : ∀ x, f x < ⊤) (hfin : ∫⁻ x in S, ‖W x‖ₑ ^ 2 * f x ∂μ ≠ ⊤) :
    Integrable (fun x => ‖W x‖ ^ 2 * (f x).toReal) (μ.restrict S) ∧
      (∫⁻ x in S, ‖W x‖ₑ ^ 2 * f x ∂μ).toReal = ∫ x in S, ‖W x‖ ^ 2 * (f x).toReal ∂μ := by
  have e : ∀ x, ‖W x‖ₑ ^ 2 * f x = ENNReal.ofReal (‖W x‖ ^ 2 * (f x).toReal) := fun x => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hft x).ne,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e] at hfin ⊢
  have hm : Measurable fun x => ‖W x‖ ^ 2 * (f x).toReal :=
    (hW.norm.pow_const 2).mul hf.ennreal_toReal
  have h0 : ∀ x, 0 ≤ ‖W x‖ ^ 2 * (f x).toReal := fun x => by positivity
  refine ⟨⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).mpr (lt_top_iff_ne_top.mpr hfin)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]

structure WInv {β : Type*} (f : AdelicGL n → β) : Prop where
  mira : ∀ γ ∈ mira n, ∀ x, f (γ • x) = f x
  col : ∀ c, c < n → ∀ (a : Fin n → ℝ) x, f (colGL c a * x.1, x.2) = f x
  fin : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
    ∀ x, ∀ u ∈ U, f (x.1, x.2 * u) = f x

theorem WInv.comp {β β' : Type*} {f : AdelicGL n → β} (hf : WInv f) (u : β → β') :
    WInv fun x => u (f x) := by
  obtain ⟨U, hU, hUf⟩ := hf.fin
  exact ⟨fun γ hγ x => by rw [hf.mira γ hγ x], fun c hc a x => by rw [hf.col c hc a x],
    ⟨U, hU, fun x v hv => by rw [hUf x v hv]⟩⟩

theorem exists_open_stab {β : Type*} {f : AdelicGL n → β} {S : Set (GL (Fin n) FiniteAdeles)}
    (hS : S ∈ 𝓝 (1 : GL (Fin n) FiniteAdeles)) (h : ∀ u ∈ S, ∀ x, f (x.1, x.2 * u) = f x) :
    ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, f (x.1, x.2 * u) = f x := by
  let U : Subgroup (GL (Fin n) FiniteAdeles) :=
    { carrier := {u | ∀ x : AdelicGL n, f (x.1, x.2 * u) = f x}
      mul_mem' := fun {a b} ha hb x => by
        rw [← mul_assoc]
        exact (hb (x.1, x.2 * a)).trans (ha x)
      one_mem' := fun x => by rw [mul_one]
      inv_mem' := fun {a} ha x => by
        have := ha (x.1, x.2 * a⁻¹)
        simp only [inv_mul_cancel_right] at this
        exact this.symm }
  exact ⟨U, Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hS h), fun x u hu => hu x⟩

theorem polar_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {a b : α → ℂ} {A B : β → ℂ} {f : α → ℝ} {F : β → ℝ}
    (h : ∀ c : ℂ, Integrable (fun x => ‖a x + c * b x‖ ^ 2 * f x) μ ∧
      Integrable (fun x => ‖A x + c * B x‖ ^ 2 * F x) ν ∧
      ∫ x, ‖a x + c * b x‖ ^ 2 * f x ∂μ = ∫ x, ‖A x + c * B x‖ ^ 2 * F x ∂ν) :
    Integrable (fun x => a x * starRingEnd ℂ (b x) * (f x : ℂ)) μ ∧
    Integrable (fun x => A x * starRingEnd ℂ (B x) * (F x : ℂ)) ν ∧
    ∫ x, a x * starRingEnd ℂ (b x) * (f x : ℂ) ∂μ =
      ∫ x, A x * starRingEnd ℂ (B x) * (F x : ℂ) ∂ν := by
  have hpt : ∀ (u v : ℂ) (r : ℝ), u * starRingEnd ℂ v * (r : ℂ) =
      (((‖u + 1 * v‖ ^ 2 * r : ℝ) : ℂ) - ((‖u + (-1) * v‖ ^ 2 * r : ℝ) : ℂ) +
        I * ((‖u + I * v‖ ^ 2 * r : ℝ) : ℂ) - I * ((‖u + (-I) * v‖ ^ 2 * r : ℝ) : ℂ)) / 4 := by
    intro u v r
    have hn : ∀ w : ℂ, ((‖w‖ ^ 2 * r : ℝ) : ℂ) = w * starRingEnd ℂ w * r := fun w => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hn, hn, hn, hn]
    simp only [map_add, map_mul, map_neg, map_one, Complex.conj_I]
    linear_combination (1 / 2 : ℂ) * (u * starRingEnd ℂ v - v * starRingEnd ℂ u) * r *
      Complex.I_sq
  have hI1 : ∀ c, Integrable (fun x => ((‖a x + c * b x‖ ^ 2 * f x : ℝ) : ℂ)) μ :=
    fun c => (h c).1.ofReal
  have hI2 : ∀ c, Integrable (fun x => ((‖A x + c * B x‖ ^ 2 * F x : ℝ) : ℂ)) ν :=
    fun c => (h c).2.1.ofReal
  simp only [hpt]
  refine ⟨((((hI1 1).sub (hI1 (-1))).add ((hI1 I).const_mul I)).sub
      ((hI1 (-I)).const_mul I)).div_const 4, ((((hI2 1).sub (hI2 (-1))).add
      ((hI2 I).const_mul I)).sub ((hI2 (-I)).const_mul I)).div_const 4, ?_⟩
  rw [integral_polar (hI1 1) (hI1 (-1)) (hI1 I) (hI1 (-I)),
    integral_polar (hI2 1) (hI2 (-1)) (hI2 I) (hI2 (-I))]
  simp only [integral_complex_ofReal, (h _).2.2]

theorem integral_pair_wt (hn : 0 < n) {φ φ' : AdelicGL n → ℂ} (hφ : WhitOK φ) (hφ' : WhitOK φ')
    (hc : IsCuspForm φ) (hc' : IsCuspForm φ') (μ : Measure (AdelicGL n))
    [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ] {f : AdelicGL n → ℝ≥0∞}
    (hf : Measurable f) (hft : ∀ x, f x < ⊤) (hI : WInv f)
    (hfin : ∀ c : ℂ, ∫⁻ x in fundH (mira n), ‖(φ + c • φ') x‖ₑ ^ 2 * f x ∂μ ≠ ⊤)
    (hB2 : ∀ j, 1 ≤ j → j < n → ColAvgB2 μ j) :
    Integrable (fun x => φ x * starRingEnd ℂ (φ' x) * ((f x).toReal : ℂ))
      (μ.restrict (fundH (mira n))) ∧
    Integrable (fun x => whit φ x * starRingEnd ℂ (whit φ' x) * ((f x).toReal : ℂ))
      (μ.restrict (fundH (Hj (n := n) 0))) ∧
    ∫ x in fundH (mira n), φ x * starRingEnd ℂ (φ' x) * ((f x).toReal : ℂ) ∂μ =
      ∫ x in fundH (Hj (n := n) 0), whit φ x * starRingEnd ℂ (whit φ' x) *
        ((f x).toReal : ℂ) ∂μ := by
  refine polar_eq fun c => ?_
  have hok : WhitOK (φ + c • φ') := hφ.add (hφ'.smul c)
  have heq := lintegral_mira_eq_whit hok (isCuspForm_add_smul hφ hφ' hc hc' c) hn μ hf hI.mira
    hI.col hI.fin hB2
  have hcont : Continuous (φ + c • φ') := continuous_sA hok (d := 0) (Nat.zero_le n)
  obtain ⟨h1, h2⟩ := toReal_lintegral_sq hcont.measurable hf hft (hfin c)
  obtain ⟨h3, h4⟩ := toReal_lintegral_sq (continuous_whit' hok).measurable hf hft
    (by rw [← heq]; exact hfin c)
  have key := h2.symm.trans ((congrArg ENNReal.toReal heq).trans h4)
  have e1 : ∀ x, (φ + c • φ') x = φ x + c * φ' x := fun x => rfl
  have e2 : ∀ x, whit (φ + c • φ') x = whit φ x + c * whit φ' x := fun x => by
    rw [whit_add hφ (hφ'.smul c), whit_smul hφ']
  simp only [e1, e2] at h1 h3 key
  exact ⟨h1, h3, key⟩

theorem integral_pair_wtR (hn : 0 < n) {φ φ' : AdelicGL n → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ') (μ : Measure (AdelicGL n))
    [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ] {f : AdelicGL n → ℝ}
    (hf : Measurable f) (hI : WInv f) {g : AdelicGL n → ℝ≥0∞}
    (hg : ∀ x, ENNReal.ofReal |f x| ≤ g x)
    (hfin : ∀ c : ℂ, ∫⁻ x in fundH (mira n), ‖(φ + c • φ') x‖ₑ ^ 2 * g x ∂μ ≠ ⊤)
    (hB2 : ∀ j, 1 ≤ j → j < n → ColAvgB2 μ j) :
    Integrable (fun x => φ x * starRingEnd ℂ (φ' x) * (f x : ℂ)) (μ.restrict (fundH (mira n))) ∧
    Integrable (fun x => whit φ x * starRingEnd ℂ (whit φ' x) * (f x : ℂ))
      (μ.restrict (fundH (Hj (n := n) 0))) ∧
    ∫ x in fundH (mira n), φ x * starRingEnd ℂ (φ' x) * (f x : ℂ) ∂μ =
      ∫ x in fundH (Hj (n := n) 0), whit φ x * starRingEnd ℂ (whit φ' x) * (f x : ℂ) ∂μ := by
  have hfin' : ∀ r : ℝ → ℝ, (∀ t, r t ≤ |t|) → ∀ c : ℂ,
      ∫⁻ x in fundH (mira n), ‖(φ + c • φ') x‖ₑ ^ 2 * ENNReal.ofReal (r (f x)) ∂μ ≠ ⊤ :=
    fun r hr c => ne_top_of_le_ne_top (hfin c) (lintegral_mono fun x => by
      gcongr
      exact (ENNReal.ofReal_le_ofReal (hr _)).trans (hg x))
  obtain ⟨a1, b1, e1⟩ := integral_pair_wt hn hφ hφ' hc hc' μ
    (f := fun x => ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hf)
    (fun _ => ENNReal.ofReal_lt_top) (hI.comp fun t => ENNReal.ofReal t) (hfin' (fun t => t) le_abs_self)
    hB2
  obtain ⟨a2, b2, e2⟩ := integral_pair_wt hn hφ hφ' hc hc' μ
    (f := fun x => ENNReal.ofReal (-f x)) (ENNReal.measurable_ofReal.comp hf.neg)
    (fun _ => ENNReal.ofReal_lt_top) (hI.comp fun t => ENNReal.ofReal (-t))
    (hfin' (fun t => -t) neg_le_abs) hB2
  have hpt : ∀ (u : ℂ) x, u * (f x : ℂ) = u * ((ENNReal.ofReal (f x)).toReal : ℂ) -
      u * ((ENNReal.ofReal (-f x)).toReal : ℂ) := fun u x => by
    rw [← mul_sub, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← Complex.ofReal_sub,
      max_zero_sub_max_neg_zero_eq_self]
  simp only [hpt]
  exact ⟨a1.sub a2, b1.sub b2, by rw [integral_sub a1 a2, integral_sub b1 b2, e1, e2]⟩

theorem integral_pair_wtC (hn : 0 < n) {φ φ' : AdelicGL n → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ') (μ : Measure (AdelicGL n))
    [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ] {f : AdelicGL n → ℂ}
    (hf : Measurable f) (hI : WInv f) {g : AdelicGL n → ℝ≥0∞} (hg : ∀ x, ‖f x‖ₑ ≤ g x)
    (hfin : ∀ c : ℂ, ∫⁻ x in fundH (mira n), ‖(φ + c • φ') x‖ₑ ^ 2 * g x ∂μ ≠ ⊤)
    (hB2 : ∀ j, 1 ≤ j → j < n → ColAvgB2 μ j) :
    Integrable (fun x => φ x * starRingEnd ℂ (φ' x) * f x) (μ.restrict (fundH (mira n))) ∧
    Integrable (fun x => whit φ x * starRingEnd ℂ (whit φ' x) * f x)
      (μ.restrict (fundH (Hj (n := n) 0))) ∧
    ∫ x in fundH (mira n), φ x * starRingEnd ℂ (φ' x) * f x ∂μ =
      ∫ x in fundH (Hj (n := n) 0), whit φ x * starRingEnd ℂ (whit φ' x) * f x ∂μ := by
  obtain ⟨a1, b1, e1⟩ := integral_pair_wtR hn hφ hφ' hc hc' μ (f := fun x => (f x).re)
    (Complex.measurable_re.comp hf) (hI.comp Complex.re) (fun x =>
      ((ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans_eq (ofReal_norm _)).trans (hg x))
    hfin hB2
  obtain ⟨a2, b2, e2⟩ := integral_pair_wtR hn hφ hφ' hc hc' μ (f := fun x => (f x).im)
    (Complex.measurable_im.comp hf) (hI.comp Complex.im) (fun x =>
      ((ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)).trans_eq (ofReal_norm _)).trans (hg x))
    hfin hB2
  have hpt : ∀ (u : ℂ) x, u * f x = u * ((f x).re : ℂ) + I * (u * ((f x).im : ℂ)) :=
    fun u x => by
      conv_lhs => rw [← Complex.re_add_im (f x)]
      ring
  simp only [hpt]
  exact ⟨a1.add (a2.const_mul I), b1.add (b2.const_mul I), by
    rw [integral_add a1 (a2.const_mul I), integral_add b1 (b2.const_mul I), integral_const_mul,
      integral_const_mul, e1, e2]⟩

def fsC (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (s : ℂ) (g : AdelicGL n) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℂ) * s - 1) * (‖term Φ Φf g t (eLast n)‖ : ℂ)

theorem norm_term_eq (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) (t : ℝ) :
    ‖term Φ Φf g t (eLast n)‖ = ‖Φ (WithLp.toLp 2 (Matrix.vecMul (t • ratToR (eLast n))
      (g.1 : Matrix (Fin n) (Fin n) ℝ)))‖ * ‖finPart Φf g.2 (eLast n)‖ := by
  rw [term, norm_mul]

theorem measurable_fsC (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (s : ℂ) : Measurable (fsC Φ Φf s) := by
  have h1 : Measurable fun p : AdelicGL n × ℝ => ‖term Φ Φf p.1 p.2 (eLast n)‖ := by
    simp only [norm_term_eq]
    exact ((continuous_phiLine Φ).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((continuous_finPart Φf (eLast n)).measurable.comp measurable_fst.snd).norm
  have h2 : Measurable fun p : AdelicGL n × ℝ =>
      (p.2 : ℂ) ^ ((n : ℂ) * s - 1) * (‖term Φ Φf p.1 p.2 (eLast n)‖ : ℂ) :=
    ((Complex.measurable_ofReal.comp measurable_snd).pow_const _).mul
      (Complex.measurable_ofReal.comp h1)
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem lintegral_enorm_kernel (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (s : ℂ) (g : AdelicGL n) :
    ∫⁻ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((n : ℂ) * s - 1) * (‖term Φ Φf g t (eLast n)‖ : ℂ)‖ₑ =
      fs Φ Φf s.re g := by
  rw [← lintegral_term]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have e : ((n : ℂ) * s - 1).re = (n : ℝ) * s.re - 1 := by simp
  rw [← ofReal_norm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), e]

theorem enorm_fsC_le (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (s : ℂ) (g : AdelicGL n) :
    ‖fsC Φ Φf s g‖ₑ ≤ fs Φ Φf s.re g :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_enorm_kernel Φ Φf s g).le

theorem term_colGL {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} {c : ℕ} (hc : c < n) (a : Fin n → ℝ)
    (x : AdelicGL n) (t : ℝ) :
    term Φ Φf (colGL c a * x.1, x.2) t (eLast n) = term Φ Φf x t (eLast n) := by
  simp only [term]
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, coe_colGL, vecMul_last_colM hc]
  intro r hr
  simp [ratToR, eLast, hr]

theorem term_mul_congr {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} {u : GL (Fin n) FiniteAdeles}
    (hu : u ∈ congrSet n (Φf.N * Φf.M)) (x : AdelicGL n) (t : ℝ) :
    term Φ Φf (x.1, x.2 * u) t (eLast n) = term Φ Φf x t (eLast n) := by
  simp only [term, finPart]
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, Φf.vecMul_congr hu]

theorem fsC_winv (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (s : ℂ) : WInv (fsC Φ Φf s) := by
  refine ⟨fun γ hγ x => ?_, fun c hc a x => ?_, exists_open_stab
    ((isOpen_congrSet (n := n) (Φf.N * Φf.M)).mem_nhds (one_mem_congrSet _)) fun u hu x => ?_⟩
  · unfold fsC
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← term_lastRow, mem_mira.mp hγ]
  · unfold fsC
    simp only [term_colGL hc]
  · unfold fsC
    simp only [term_mul_congr hu]

theorem hasSum_fsC (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {s : ℂ} (hs : 1 < s.re) (g : AdelicGL n) :
    HasSum (fun c : Cos (mira n) => fsC Φ Φf s (Measure.rep c • g)) (eisenstein Φ Φf g s) := by
  obtain ⟨hk, hf, hf₀⟩ := chosenPair_spec hn Φ Φf g
  set P := chosenPair hn Φ Φf g with hP
  have hs' : P.k < ((n : ℂ) * s).re := by
    rw [hk]
    have e : ((n : ℂ) * s).re = n * s.re := by simp
    rw [e]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  obtain ⟨-, hmel⟩ := P.hasMellin hs'
  have hfin := (eisenstein_eq_tsum hn hΦ hΦf hs g).1
  set K : Cos (mira n) → ℝ → ℂ := fun c t =>
    (t : ℂ) ^ ((n : ℂ) * s - 1) * (‖term Φ Φf (Measure.rep c • g) t (eLast n)‖ : ℂ) with hK
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℂ) * s - 1) • (P.f t - P.f₀) = ∑' c, K c t := by
    intro t ht
    have e := tsum_ite_eq_tsum_cos hn (fun ξ => ‖term Φ Φf g t ξ‖)
    rw [hf t ht, hf₀, (hasSum_thetaRest hΦ hΦf g ht).2, smul_eq_mul, thetaRest, e,
      Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [hK, cosRow, term_lastRow]
  have hE : eisenstein Φ Φf g s = ∫ t in Ioi (0 : ℝ), ∑' c, K c t := by
    rw [eisenstein, dite_eq_left hn, ← hmel]
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hmK : ∀ c, AEStronglyMeasurable (K c) (volume.restrict (Ioi (0 : ℝ))) := fun c =>
    ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
      (continuous_term Φ Φf _ (eLast n)).norm.measurable)).aestronglyMeasurable
  have hK1 : ∀ c, ∫⁻ t in Ioi (0 : ℝ), ‖K c t‖ₑ = fs Φ Φf s.re (Measure.rep c • g) :=
    fun c => lintegral_enorm_kernel Φ Φf s _
  have hT := integral_tsum hmK (by simp only [hK1]; exact hfin)
  have hsum : Summable fun c : Cos (mira n) => fsC Φ Φf s (Measure.rep c • g) := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun c => ?_
    have h1 := enorm_fsC_le Φ Φf s (Measure.rep c • g)
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (fs_lt_top hn hΦ hΦf hs _).ne).mp h1
  rw [hE, hT]
  exact hsum.hasSum

theorem rsInt_eq_fundHC (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {s : ℂ} (hs : 1 < s.re) {F : AdelicGL n → ℂ}
    (hF : Admissible (rsMeasure n) F) (hFinv : ∀ (γ : GL (Fin n) ℚ) x, F (γ • x) = F x)
    (hFm : Measurable F) :
    (∫⁻ x in fundH (mira n), ‖F x‖ₑ * fs Φ Φf s.re x ∂haar1 n) ≠ ⊤ ∧
    rsInt (rsMeasure n) F Φ Φf s = ∫ x in fundH (mira n), F x * fsC Φ Φf s x ∂haar1 n := by
  have hF' : Admissible (rsMeasure n) fun g => ((‖F g‖ : ℝ) : ℂ) :=
    ⟨hF.kf, Complex.continuous_ofReal.comp_aestronglyMeasurable hF.meas.norm,
      fun A => by simpa using hF.int A⟩
  have hfin := (rsInt_eq_fundH hn hΦ hΦf hs hF'
    (fun x => Complex.zero_le_real.mpr (norm_nonneg _)) (fun γ x => by rw [hFinv])
    (Complex.measurable_ofReal.comp hFm.norm)).1
  have e : ∀ x, ‖((‖F x‖ : ℝ) : ℂ)‖ₑ = ‖F x‖ₑ := fun x => by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, norm_norm]
  simp only [e] at hfin
  refine ⟨hfin, ?_⟩
  have hm : StronglyMeasurable fun x => F x * fsC Φ Φf s x :=
    (hFm.mul (measurable_fsC Φ Φf s)).stronglyMeasurable
  have hint : IntegrableOn (fun x => F x * fsC Φ Φf s x) (fundH (mira n)) (haar1 n) := by
    refine ⟨hm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin.lt_top⟩
    rw [enorm_mul]
    gcongr
    exact enorm_fsC_le Φ Φf s x
  obtain ⟨-, -, hU⟩ := integral_unfold (haar1 n) (mira n) hm hint
  unfold rsInt rsMeasure
  rw [← hU]
  refine setIntegral_congr_fun measurableSet_fundA fun g _ => ?_
  simp only [hFinv]
  exact ((hasSum_fsC hn hΦ hΦf hs g).mul_left (F g)).tsum_eq.symm

theorem rsInt_eq_whitC (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {s : ℂ} (hs : 1 < s.re) {φ φ' : AdelicGL n → ℂ} (hφ : WhitOK φ)
    (hφ' : WhitOK φ') (hc : IsCuspForm φ) (hc' : IsCuspForm φ')
    (hA : ∀ c : ℂ, Admissible (rsMeasure n)
      fun g => (φ + c • φ') g * starRingEnd ℂ ((φ + c • φ') g))
    (hA' : Admissible (rsMeasure n) fun g => φ g * starRingEnd ℂ (φ' g)) :
    Integrable (fun x => whit φ x * starRingEnd ℂ (whit φ' x) * fsC Φ Φf s x)
      ((haar1 n).restrict (fundH (Hj (n := n) 0))) ∧
    rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ' g)) Φ Φf s =
      ∫ x in fundH (Hj (n := n) 0), whit φ x * starRingEnd ℂ (whit φ' x) * fsC Φ Φf s x
        ∂haar1 n := by
  have hcont : ∀ {ψ : AdelicGL n → ℂ}, WhitOK ψ → Continuous ψ := fun h =>
    continuous_sA h (d := 0) (Nat.zero_le n)
  have hinv : ∀ {ψ : AdelicGL n → ℂ}, WhitOK ψ → ∀ (γ : GL (Fin n) ℚ) x, ψ (γ • x) = ψ x :=
    fun h γ x => by rw [Measure.smul_def, h.rat]
  have hfin : ∀ c : ℂ, ∫⁻ x in fundH (mira n), ‖(φ + c • φ') x‖ₑ ^ 2 * fs Φ Φf s.re x
      ∂haar1 n ≠ ⊤ := by
    intro c
    have hok : WhitOK (φ + c • φ') := hφ.add (hφ'.smul c)
    have h := (rsInt_eq_fundHC hn hΦ hΦf hs (hA c) (fun γ x => by rw [hinv hok])
      ((hcont hok).mul (Complex.continuous_conj.comp (hcont hok))).measurable).1
    have e : ∀ x, ‖(φ + c • φ') x * starRingEnd ℂ ((φ + c • φ') x)‖ₑ =
        ‖(φ + c • φ') x‖ₑ ^ 2 := fun x => by
      rw [enorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj, ← sq]
    simpa only [e] using h
  obtain ⟨-, hW, heq⟩ := integral_pair_wtC hn hφ hφ' hc hc' (haar1 n) (measurable_fsC Φ Φf s)
    (fsC_winv Φ Φf s) (enorm_fsC_le Φ Φf s) hfin (fun _ _ hj => colAvgB2_haar1 hj)
  refine ⟨hW, ?_⟩
  rw [(rsInt_eq_fundHC hn hΦ hΦf hs hA' (fun γ x => by rw [hinv hφ, hinv hφ'])
    ((hcont hφ).mul (Complex.continuous_conj.comp (hcont hφ'))).measurable).2, heq]

end Selberg.Automorphic.RS
