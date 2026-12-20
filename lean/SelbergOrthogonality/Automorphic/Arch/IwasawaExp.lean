module

public import SelbergOrthogonality.Automorphic.Measure.IwasawaNA
public import SelbergOrthogonality.Automorphic.Arch.JPSSDefs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {m : ℕ}

theorem TIdx.dg_row_of_eq {p : TIdx m} (h : p.row = p.col) : TIdx.dg p.row = p := by
  have key : ∀ (i j : Fin m) (hij : i ≤ j), i = j → TIdx.mk i i le_rfl = TIdx.mk i j hij := by
    rintro i j hij rfl
    rfl
  exact (key p.row p.col p.row_le h).trans (TIdx.mk_row_col p)

theorem TIdx.dg_row_of_not_lt {p : TIdx m} (h : ¬ p.row < p.col) : TIdx.dg p.row = p :=
  TIdx.dg_row_of_eq (le_antisymm p.row_le (not_lt.mp h))

def cEx (Z : TC m) : TIdx m → ℝ := fun p => if p.row < p.col then 1 else Real.exp (Z p)

def ex (Z : TC m) : TC m := fun p => if p.row < p.col then Z p else Real.exp (Z p)

def dEx (Z : TC m) : TC m →L[ℝ] TC m :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (diagonal (cEx Z)))

theorem dEx_apply (Z H : TC m) (p : TIdx m) : dEx Z H p = cEx Z p * H p := by
  simp [dEx, Matrix.toLin'_apply, mulVec_diagonal]

theorem hasFDerivAt_ex (Z : TC m) : HasFDerivAt ex (dEx Z) Z := by
  refine hasFDerivAt_pi'.mpr fun p => ?_
  by_cases h : p.row < p.col
  · convert hasFDerivAt_apply (𝕜 := ℝ) p Z using 1
    · funext Y
      simp [ex, h]
    · refine ContinuousLinearMap.ext fun H => ?_
      simp [dEx_apply, cEx, h]
  · convert (hasFDerivAt_apply (𝕜 := ℝ) p Z).exp using 1
    · funext Y
      simp [ex, h]
    · refine ContinuousLinearMap.ext fun H => ?_
      simp [dEx_apply, cEx, h]

theorem det_dEx (Z : TC m) : (dEx Z).det = ∏ p, cEx Z p := by
  show LinearMap.det (Matrix.toLin' (diagonal (cEx Z))) = _
  rw [LinearMap.det_toLin', det_diagonal]

theorem ex_injective : Function.Injective (ex (m := m)) := by
  intro Z Z' h
  funext p
  have hp := congrFun h p
  simp only [ex] at hp
  split_ifs at hp
  · exact hp
  · exact Real.exp_injective hp

theorem range_ex : range (ex (m := m)) = OB m := by
  ext X
  constructor
  · rintro ⟨Z, rfl⟩ i
    simp only [ex, TIdx.dg, TIdx.row_mk, TIdx.col_mk, lt_irrefl, ↓reduceIte]
    exact Real.exp_pos _
  · intro hX
    refine ⟨fun p => if p.row < p.col then X p else Real.log (X p), ?_⟩
    funext p
    simp only [ex]
    split_ifs with h
    · rfl
    · have hp : 0 < X p := by
        have := hX p.row
        rwa [TIdx.dg_row_of_not_lt h] at this
      exact Real.exp_log hp

theorem lintegral_OB_ex (G : TC m → ℝ≥0∞) :
    ∫⁻ X in OB m, G X = ∫⁻ Z, ENNReal.ofReal (∏ p, cEx Z p) * G (ex Z) := by
  have hpos : ∀ Z : TC m, 0 < ∏ p, cEx Z p := fun Z => Finset.prod_pos fun p _ => by
    unfold cEx
    split_ifs
    · exact one_pos
    · exact Real.exp_pos _
  rw [← range_ex, ← image_univ, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    MeasurableSet.univ (fun Z _ => (hasFDerivAt_ex Z).hasFDerivWithinAt) ex_injective.injOn G,
    Measure.restrict_univ]
  refine lintegral_congr fun Z => ?_
  rw [det_dEx, abs_of_pos (hpos Z)]

theorem prod_cEx (Z : TC m) : ∏ p, cEx Z p = ∏ i, Real.exp (diagC Z i) := by
  symm
  refine Fintype.prod_of_injective TIdx.dg (fun i j h => congrArg TIdx.row h) _ _
    (fun p hp => ?_) (fun i => ?_)
  · have h : p.row < p.col := by
      by_contra h
      exact hp ⟨p.row, TIdx.dg_row_of_not_lt h⟩
    simp [cEx, h]
  · simp [cEx, diagC, TIdx.dg]

theorem rhoB_eq (z : Fin m → ℝ) :
    rhoB z = ∑ p : TIdx m, if p.row < p.col then z p.row - z p.col else 0 := by
  rw [rhoB, ← Fintype.sum_prod_type' (f := fun i j => if i < j then z i - z j else 0)]
  symm
  refine Fintype.sum_of_injective (fun p : TIdx m => (p.row, p.col)) ?_ _ _
    (fun q hq => ?_) (fun p => rfl)
  · intro p q h
    have h1 : p.row = q.row := congrArg Prod.fst h
    have h2 : p.col = q.col := congrArg Prod.snd h
    apply Subtype.ext
    change toLex (p.col, p.row) = toLex (q.col, q.row)
    rw [h1, h2]
  · split_ifs with h
    · exact absurd ⟨TIdx.mk q.1 q.2 h.le, rfl⟩ hq
    · rfl

theorem diagC_ex (Z : TC m) : diagC (ex Z) = fun i => Real.exp (diagC Z i) :=
  funext fun i => by simp [diagC, ex, TIdx.dg]

theorem weight_ex (Z : TC m) :
    ENNReal.ofReal (∏ p, cEx Z p) *
      ENNReal.ofReal ((deltaB (diagC (ex Z)))⁻¹ * ∏ i, (diagC (ex Z) i)⁻¹) =
    ENNReal.ofReal (Real.exp (-rhoB (diagC Z))) := by
  have hJ : 0 ≤ ∏ p, cEx Z p := Finset.prod_nonneg fun p _ => by
    unfold cEx
    split_ifs
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul hJ, diagC_ex, prod_cEx]
  congr 1
  have hδ : deltaB (fun i => Real.exp (diagC Z i)) = Real.exp (rhoB (diagC Z)) := by
    rw [deltaB, rhoB_eq, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs
    · exact (Real.exp_sub _ _).symm
    · exact Real.exp_zero.symm
  have ha : ∏ i, Real.exp (diagC Z i) ≠ 0 := (Finset.prod_pos fun i _ => Real.exp_pos _).ne'
  rw [hδ, Finset.prod_inv_distrib, Real.exp_neg, mul_left_comm, mul_inv_cancel₀ ha, mul_one]

theorem nMat_ex (Z : TC m) : nMat (ex Z) = nMat Z := by
  ext i j
  simp only [nMat]
  split_ifs with h
  · simp [ex, h]
  · rfl
  · rfl

theorem nGL_ex (Z : TC m) : nGL (ex Z) = nGL Z :=
  Units.ext (nMat_ex Z)

theorem aGL_exp (z : Fin m → ℝ) : aGL (fun i => Real.exp (z i)) = expDiag z := by
  refine Units.ext ?_
  rw [aGL_val fun i => (Real.exp_pos _).ne']
  rfl

theorem lintegral_iwasawa_ex {f : GL (Fin m) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR m = (iwC (haarB m) : ℝ≥0∞) *
      ∫⁻ Z, ENNReal.ofReal (Real.exp (-rhoB (diagC Z))) *
        ∫⁻ k, f (nGL Z * expDiag (diagC Z) * (k : GL (Fin m) ℝ)) ∂haarK m := by
  rw [lintegral_iwasawa_nak hf, lintegral_OB_ex]
  congr 1
  refine lintegral_congr fun Z => ?_
  rw [← mul_assoc, weight_ex, nGL_ex, diagC_ex, aGL_exp]

abbrev OffIdx (m : ℕ) := {p : TIdx m // ¬ (p.row = p.col)}

def dgEquiv (m : ℕ) : Fin m ≃ {p : TIdx m // p.row = p.col} where
  toFun i := ⟨TIdx.dg i, rfl⟩
  invFun p := p.1.row
  left_inv _ := rfl
  right_inv p := Subtype.ext (TIdx.dg_row_of_eq p.2)

def splE (m : ℕ) : (Fin m → ℝ) × (OffIdx m → ℝ) ≃ᵐ TC m :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (dgEquiv m))
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun p : TIdx m => p.row = p.col)).symm

theorem splE_apply (q : (Fin m → ℝ) × (OffIdx m → ℝ)) (p : TIdx m) :
    splE m q p = if h : p.row = p.col then q.1 p.row else q.2 ⟨p, h⟩ := by
  change (Equiv.piEquivPiSubtypeProd (fun p : TIdx m => p.row = p.col) (fun _ => ℝ)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (dgEquiv m) q.1, q.2) p = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  by_cases h : p.row = p.col
  · simp only [h, dite_true]
    rw [show (⟨p, h⟩ : {p : TIdx m // p.row = p.col}) = dgEquiv m p.row from
      Subtype.ext (TIdx.dg_row_of_eq h).symm, MeasurableEquiv.piCongrLeft_apply_apply, h]
  · simp only [h, dite_false]

theorem mp_splE : MeasurePreserving (splE m) volume volume :=
  (MeasurePreserving.symm _ (volume_preserving_piEquivPiSubtypeProd (fun _ : TIdx m => ℝ)
    (fun p : TIdx m => p.row = p.col))).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (dgEquiv m)).prod
      (MeasurePreserving.id volume))

theorem lintegral_splE (G : TC m → ℝ≥0∞) :
    ∫⁻ Z, G Z = ∫⁻ q : (Fin m → ℝ) × (OffIdx m → ℝ), G (splE m q) :=
  (mp_splE.lintegral_comp_emb (splE m).measurableEmbedding G).symm

theorem diagC_splE (q : (Fin m → ℝ) × (OffIdx m → ℝ)) : diagC (splE m q) = q.1 :=
  funext fun i => by simp [diagC, splE_apply, TIdx.dg]

def nMatU (u : OffIdx m → ℝ) : Mat m := fun i j =>
  if h : i < j then u ⟨TIdx.mk i j h.le, h.ne⟩ else if i = j then 1 else 0

theorem nMat_splE (q : (Fin m → ℝ) × (OffIdx m → ℝ)) : nMat (splE m q) = nMatU q.2 := by
  ext i j
  simp only [nMat, nMatU]
  split_ifs with h
  · rw [splE_apply]
    simp [h.ne]
  · rfl
  · rfl

def nU (u : OffIdx m → ℝ) : GL (Fin m) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (nMatU u)
    (by rw [← nMat_splE ((0 : Fin m → ℝ), u), det_nMat]; exact one_ne_zero)

theorem nGL_splE (q : (Fin m → ℝ) × (OffIdx m → ℝ)) : nGL (splE m q) = nU q.2 :=
  Units.ext (nMat_splE q)

theorem unipU_nU (u : OffIdx m → ℝ) : UnipU (nU u) := by
  refine ⟨?_, fun i => ?_⟩
  · show (nMatU u).IsUpperTriangular
    rw [← nMat_splE ((0 : Fin m → ℝ), u)]
    exact nMat_upper _
  · show nMatU u i i = 1
    simp [nMatU]

theorem continuous_nU : Continuous (nU (m := m)) := by
  refine (isOpenEmbedding_val_GL m).isInducing.continuous_iff.mpr ?_
  show Continuous fun u : OffIdx m → ℝ => nMatU u
  refine continuous_matrix fun i j => ?_
  unfold nMatU
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_const

theorem continuous_nUPt :
    Continuous fun x : ((Fin m → ℝ) × (OffIdx m → ℝ)) × Ksub m =>
      nU x.1.2 * expDiag x.1.1 * (x.2 : GL (Fin m) ℝ) :=
  ((continuous_nU.comp continuous_fst.snd).mul ((continuous_expDiag m).comp continuous_fst.fst)).mul
    (continuous_subtype_val.comp continuous_snd)

theorem measurable_rhoW :
    Measurable fun z : Fin m → ℝ => ENNReal.ofReal (Real.exp (-rhoB z)) :=
  (continuous_rhoB m).neg.rexp.measurable.ennreal_ofReal

theorem lintegral_iwasawa_exp {f : GL (Fin m) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR m = (iwC (haarB m) : ℝ≥0∞) *
      ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) *
        (∫⁻ u : OffIdx m → ℝ, f (nU u * iwPt p)) ∂iwMeas m := by
  rw [lintegral_iwasawa_ex hf, lintegral_splE]
  refine congrArg (fun x => (iwC (haarB m) : ℝ≥0∞) * x) ?_
  simp only [diagC_splE, nGL_splE, iwPt, ← mul_assoc]
  have hF : Measurable fun x : ((Fin m → ℝ) × (OffIdx m → ℝ)) × Ksub m =>
      f (nU x.1.2 * expDiag x.1.1 * (x.2 : GL (Fin m) ℝ)) := hf.comp continuous_nUPt.measurable
  have hG : Measurable fun x : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ) =>
      f (nU x.2 * expDiag x.1.1 * (x.1.2 : GL (Fin m) ℝ)) :=
    hf.comp (((continuous_nU.comp continuous_snd).mul
      ((continuous_expDiag m).comp continuous_fst.fst)).mul
        (continuous_subtype_val.comp continuous_fst.snd)).measurable
  have hm1 : Measurable fun q : (Fin m → ℝ) × (OffIdx m → ℝ) =>
      ENNReal.ofReal (Real.exp (-rhoB q.1)) *
        ∫⁻ k, f (nU q.2 * expDiag q.1 * (k : GL (Fin m) ℝ)) ∂haarK m :=
    (measurable_rhoW.comp measurable_fst).mul hF.lintegral_prod_right'
  have hm2 : Measurable fun p : (Fin m → ℝ) × Ksub m =>
      ENNReal.ofReal (Real.exp (-rhoB p.1)) *
        ∫⁻ u : OffIdx m → ℝ, f (nU u * expDiag p.1 * (p.2 : GL (Fin m) ℝ)) :=
    (measurable_rhoW.comp measurable_fst).mul hG.lintegral_prod_right'
  have h1 := lintegral_prod (μ := (volume : Measure (Fin m → ℝ)))
    (ν := (volume : Measure (OffIdx m → ℝ))) _ hm1.aemeasurable
  have h2 := lintegral_prod (μ := (volume : Measure (Fin m → ℝ))) (ν := haarK m) _ hm2.aemeasurable
  rw [iwMeas]
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine lintegral_congr fun z => ?_
  have hs : AEMeasurable (Function.uncurry fun (u : OffIdx m → ℝ) (k : Ksub m) =>
      f (nU u * expDiag z * (k : GL (Fin m) ℝ))) ((volume : Measure (OffIdx m → ℝ)).prod (haarK m)) :=
    (hf.comp (((continuous_nU.comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd)).measurable).aemeasurable
  dsimp only
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_const_mul' _ _ ofReal_ne_top,
    lintegral_lintegral_swap hs]

def iwPsi (m : ℕ) (q : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ)) : GL (Fin m) ℝ :=
  nU q.2 * iwPt q.1

def iwDens (q : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-rhoB q.1.1))

def iwMeasN (m : ℕ) : Measure (((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ)) :=
  (iwMeas m).prod volume

theorem continuous_iwPsi : Continuous (iwPsi m) :=
  (continuous_nU.comp continuous_snd).mul ((continuous_iwPt m).comp continuous_fst)

theorem measurable_iwDens : Measurable (iwDens (m := m)) :=
  measurable_rhoW.comp measurable_fst.fst

theorem haarR_eq_iw :
    haarR m = (iwC (haarB m) : ℝ≥0∞) • ((iwMeasN m).withDensity iwDens).map (iwPsi m) := by
  ext s hs
  have hpre : MeasurableSet (iwPsi m ⁻¹' s) := continuous_iwPsi.measurable hs
  rw [Measure.smul_apply, smul_eq_mul, map_apply continuous_iwPsi.measurable hs,
    withDensity_apply _ hpre, ← lintegral_indicator_one hs,
    lintegral_iwasawa_exp (measurable_one.indicator hs), ← lintegral_indicator hpre, iwMeasN,
    lintegral_prod _ (measurable_iwDens.indicator hpre).aemeasurable]
  congr 1
  refine lintegral_congr fun p => ?_
  rw [← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  by_cases h : nU u * iwPt p ∈ s
  · have h' : (p, u) ∈ iwPsi m ⁻¹' s := h
    rw [indicator_of_mem h, indicator_of_mem h', Pi.one_apply, mul_one]
    rfl
  · have h' : (p, u) ∉ iwPsi m ⁻¹' s := h
    rw [indicator_of_notMem h, indicator_of_notMem h', mul_zero]

theorem iwC_coe_ne_zero : (iwC (haarB m) : ℝ≥0∞) ≠ 0 :=
  ENNReal.coe_ne_zero.mpr (iwC_ne_zero (haarB m))

theorem aestronglyMeasurable_iw {E : Type*} [TopologicalSpace E] {F : GL (Fin m) ℝ → E}
    (hF : AEStronglyMeasurable F (haarR m)) :
    AEStronglyMeasurable F (((iwMeasN m).withDensity iwDens).map (iwPsi m)) := by
  rw [haarR_eq_iw] at hF
  exact hF.mono_ac (absolutelyContinuous_smul iwC_coe_ne_zero)

theorem integral_iwasawa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : GL (Fin m) ℝ → E} (hF : AEStronglyMeasurable F (haarR m)) :
    ∫ g, F g ∂haarR m =
      (iwC (haarB m) : ℝ) • ∫ q, Real.exp (-rhoB q.1.1) • F (iwPsi m q) ∂iwMeasN m := by
  have hF' := aestronglyMeasurable_iw hF
  rw [haarR_eq_iw, integral_smul_measure, integral_map continuous_iwPsi.measurable.aemeasurable hF',
    integral_withDensity_eq_integral_toReal_smul measurable_iwDens
      (ae_of_all _ fun _ => ofReal_lt_top)]
  simp only [iwDens, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.coe_toReal]

theorem integrable_iwasawa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : GL (Fin m) ℝ → E} (hF : Integrable F (haarR m)) :
    Integrable (fun q => Real.exp (-rhoB q.1.1) • F (iwPsi m q)) (iwMeasN m) := by
  have hF' := aestronglyMeasurable_iw hF.1
  rw [haarR_eq_iw, integrable_smul_measure iwC_coe_ne_zero coe_ne_top,
    integrable_map_measure hF' continuous_iwPsi.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' measurable_iwDens
      (ae_of_all _ fun _ => ofReal_lt_top)] at hF
  simpa only [iwDens, ENNReal.toReal_ofReal (Real.exp_pos _).le, Function.comp_apply] using hF

instance sFinite_iwMeas : SFinite (iwMeas m) := by
  unfold iwMeas
  infer_instance

theorem integral_cutoff {H φ : GL (Fin m) ℝ → ℂ}
    (hH : ∀ u g : GL (Fin m) ℝ, UnipU u → H (u * g) = H g)
    (hφ : ∀ p, ∫ u : OffIdx m → ℝ, φ (nU u * iwPt p) = 1)
    (hint : Integrable (fun g => φ g * H g) (haarR m)) :
    ∫ g, φ g * H g ∂haarR m =
      (iwC (haarB m) : ℝ) • ∫ p, Real.exp (-rhoB p.1) • H (iwPt p) ∂iwMeas m := by
  rw [integral_iwasawa hint.1]
  congr 1
  have hI := integrable_iwasawa hint
  rw [iwMeasN, integral_prod (μ := iwMeas m) (ν := volume) _ hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hp : ∀ u, H (nU u * iwPt p) = H (iwPt p) := fun u => hH _ _ (unipU_nU u)
  dsimp only [iwPsi]
  simp only [hp]
  rw [integral_smul, integral_mul_const, hφ, one_mul]

theorem det_eq_one_of_unipU {u : GL (Fin m) ℝ} (hu : UnipU u) :
    ((u : GL (Fin m) ℝ) : Mat m).det = 1 := by
  rw [det_of_isUpperTriangular hu.1]
  exact Finset.prod_eq_one fun i _ => hu.2 i

theorem abs_det_iwPt (p : (Fin m → ℝ) × Ksub m) :
    |((iwPt p : GL (Fin m) ℝ) : Mat m).det| = Real.exp (∑ i, p.1 i) := by
  have hk : ((p.2 : GL (Fin m) ℝ) : Mat m).det * ((p.2 : GL (Fin m) ℝ) : Mat m).det = 1 := by
    have h := congrArg Matrix.det p.2.2
    rwa [det_mul, det_transpose, det_one] at h
  have hk' : |((p.2 : GL (Fin m) ℝ) : Mat m).det| = 1 := by
    rcases mul_self_eq_one_iff.mp hk with h | h <;> simp [h]
  rw [iwPt, Units.val_mul, det_mul, abs_mul, hk', mul_one, Real.exp_sum]
  change |(diagonal fun i => Real.exp (p.1 i)).det| = _
  rw [det_diagonal, abs_of_pos (Finset.prod_pos fun i _ => Real.exp_pos _)]

theorem integral_cutoff_iwInt {F φ : GL (Fin m) ℝ → ℂ} (s : ℂ)
    (hF : ∀ u g : GL (Fin m) ℝ, UnipU u → F (u * g) = F g)
    (hφ : ∀ p, ∫ u : OffIdx m → ℝ, φ (nU u * iwPt p) = 1)
    (hint : Integrable (fun g => φ g *
      (F g * Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Mat m).det|))) (haarR m)) :
    ∫ g, φ g * (F g * Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Mat m).det|)) ∂haarR m =
      ((iwC (haarB m) : ℝ) : ℂ) * iwInt m F s := by
  have hH : ∀ u g : GL (Fin m) ℝ, UnipU u →
      F (u * g) * Complex.exp (s * Real.log |((u * g : GL (Fin m) ℝ) : Mat m).det|) =
        F g * Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Mat m).det|) := fun u g hu => by
    rw [hF u g hu, Units.val_mul, det_mul, det_eq_one_of_unipU hu, one_mul]
  rw [integral_cutoff hH hφ hint, Complex.real_smul, iwInt]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Complex.real_smul, abs_det_iwPt, Real.log_exp, Complex.ofReal_exp, sub_eq_add_neg,
    Complex.exp_add, Complex.ofReal_neg]
  ring

theorem nMatU_upper (u : OffIdx m → ℝ) : (nMatU u).IsUpperTriangular := by
  rw [← nMat_splE ((0 : Fin m → ℝ), u)]
  exact nMat_upper _

theorem nMatU_diag (u : OffIdx m → ℝ) (i : Fin m) : nMatU u i i = 1 := by
  simp [nMatU]

theorem nU_expDiag_val (u : OffIdx m → ℝ) (y : Fin m → ℝ) :
    ((nU u * expDiag y : GL (Fin m) ℝ) : Mat m) = nMatU u * diagonal fun i => Real.exp (y i) :=
  rfl

theorem mem_B_nU_expDiag (u : OffIdx m → ℝ) (y : Fin m → ℝ) : nU u * expDiag y ∈ Bsub m := by
  refine ⟨?_, fun i => ?_⟩
  · rw [nU_expDiag_val]
    exact (nMatU_upper u).mul (blockTriangular_diagonal _)
  · rw [nU_expDiag_val, upper_mul_diag (nMatU_upper u) (blockTriangular_diagonal _), nMatU_diag,
      one_mul, diagonal_apply_eq]
    exact Real.exp_pos _

theorem nMatU_off (u : OffIdx m → ℝ) (q : OffIdx m) (h : q.1.row < q.1.col) :
    nMatU u q.1.row q.1.col = u q := by
  simp only [nMatU, h, dite_true]
  rfl

theorem iwPsi_injective : Function.Injective (iwPsi m) := by
  rintro ⟨⟨y, k⟩, u⟩ ⟨⟨y', k'⟩, u'⟩ h
  simp only [iwPsi, iwPt, ← mul_assoc] at h
  set b := nU u * expDiag y with hb
  set b' := nU u' * expDiag y' with hb'
  have h1 : b'⁻¹ * b = (k' : GL (Fin m) ℝ) * (k : GL (Fin m) ℝ)⁻¹ := by
    calc b'⁻¹ * b = b'⁻¹ * (b * k) * (k : GL (Fin m) ℝ)⁻¹ := by group
      _ = b'⁻¹ * (b' * k') * (k : GL (Fin m) ℝ)⁻¹ := by rw [h]
      _ = (k' : GL (Fin m) ℝ) * (k : GL (Fin m) ℝ)⁻¹ := by group
  have hB : b'⁻¹ * b ∈ Bsub m := mul_mem (inv_mem (mem_B_nU_expDiag u' y')) (mem_B_nU_expDiag u y)
  have hK : b'⁻¹ * b ∈ Ksub m := h1 ▸ mul_mem k'.2 (inv_mem k.2)
  have e := eq_one_of_mem_B_K hB hK
  have hbb : b' = b := inv_mul_eq_one.mp e
  have hkk : (k' : GL (Fin m) ℝ) = k := mul_inv_eq_one.mp (h1 ▸ e)
  have hm : nMatU u * diagonal (fun i => Real.exp (y i)) =
      nMatU u' * diagonal (fun i => Real.exp (y' i)) := by
    rw [← nU_expDiag_val, ← nU_expDiag_val]
    exact congrArg Units.val hbb.symm
  have hy : y = y' := funext fun i => by
    have := congrFun (congrFun hm i) i
    rw [mul_diagonal, mul_diagonal, nMatU_diag, nMatU_diag, one_mul, one_mul] at this
    exact Real.exp_injective this
  subst hy
  have hu : u = u' := funext fun q => by
    have hlt : q.1.row < q.1.col := lt_of_le_of_ne q.1.row_le q.2
    have := congrFun (congrFun hm q.1.row) q.1.col
    rw [mul_diagonal, mul_diagonal, nMatU_off u q hlt, nMatU_off u' q hlt] at this
    exact mul_right_cancel₀ (Real.exp_pos _).ne' this
  rw [hu, Subtype.ext hkk]

theorem iwPsi_surjective : Function.Surjective (iwPsi m) := by
  intro g
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa g
  refine ⟨((fun i => Real.log ((b : Mat m) i i), ⟨k, hk⟩),
    fun q => (b : Mat m) q.1.row q.1.col / (b : Mat m) q.1.col q.1.col), ?_⟩
  show nU _ * (expDiag _ * k) = b * k
  rw [← mul_assoc]
  congr 1
  apply Units.ext
  rw [nU_expDiag_val]
  ext i j
  rw [mul_diagonal]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp only [nMatU, hij, dite_true, TIdx.row_mk, TIdx.col_mk]
    rw [Real.exp_log (hb.2 j), div_mul_cancel₀ _ (hb.2 j).ne']
  · rw [nMatU_diag, one_mul, Real.exp_log (hb.2 i)]
  · simp only [nMatU, not_lt.mpr hij.le, hij.ne', dite_false, ite_false, zero_mul]
    exact (hb.1 hij).symm

theorem measurableEmbedding_iwPsi : MeasurableEmbedding (iwPsi m) :=
  continuous_iwPsi.measurableEmbedding iwPsi_injective

def iwCoord (g : GL (Fin m) ℝ) : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ) :=
  measurableEmbedding_iwPsi.equivRange.symm ⟨g, iwPsi_surjective g⟩

theorem iwPsi_iwCoord (g : GL (Fin m) ℝ) : iwPsi m (iwCoord g) = g := by
  have h := congrArg Subtype.val
    (measurableEmbedding_iwPsi.equivRange.apply_symm_apply ⟨g, iwPsi_surjective (m := m) g⟩)
  rw [MeasurableEmbedding.equivRange_apply] at h
  exact h

theorem iwCoord_iwPsi (q : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ)) : iwCoord (iwPsi m q) = q :=
  iwPsi_injective (iwPsi_iwCoord _)

theorem measurable_iwCoord : Measurable (iwCoord (m := m)) :=
  measurableEmbedding_iwPsi.equivRange.symm.measurable.comp (measurable_id.subtype_mk)

def nCut (χ : (OffIdx m → ℝ) → ℂ) (g : GL (Fin m) ℝ) : ℂ := χ (iwCoord g).2

theorem nCut_iwPsi (χ : (OffIdx m → ℝ) → ℂ) (p : (Fin m → ℝ) × Ksub m) (u : OffIdx m → ℝ) :
    nCut χ (nU u * iwPt p) = χ u := by
  rw [nCut, show nU u * iwPt p = iwPsi m (p, u) from rfl, iwCoord_iwPsi]

theorem integral_cutoff_nCut_iwInt {F : GL (Fin m) ℝ → ℂ} {χ : (OffIdx m → ℝ) → ℂ} (s : ℂ)
    (hF : ∀ u g : GL (Fin m) ℝ, UnipU u → F (u * g) = F g) (hχ : ∫ u, χ u = 1)
    (hint : Integrable (fun g => nCut χ g *
      (F g * Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Mat m).det|))) (haarR m)) :
    ∫ g, nCut χ g * (F g * Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Mat m).det|))
      ∂haarR m = ((iwC (haarB m) : ℝ) : ℂ) * iwInt m F s :=
  integral_cutoff_iwInt s hF (fun p => by simp only [nCut_iwPsi, hχ]) hint

end Selberg.Automorphic.Arch
