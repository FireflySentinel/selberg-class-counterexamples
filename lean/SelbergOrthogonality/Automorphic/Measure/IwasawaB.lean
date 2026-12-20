module

public import SelbergOrthogonality.Automorphic.Measure.Iwasawa

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Measure

variable {n : ℕ}

abbrev TIdx (n : ℕ) := {p : Fin n ×ₗ Fin n // (ofLex p).2 ≤ (ofLex p).1}

namespace TIdx

def col (p : TIdx n) : Fin n := (ofLex p.1).1

def row (p : TIdx n) : Fin n := (ofLex p.1).2

theorem row_le (p : TIdx n) : p.row ≤ p.col := p.2

def mk (i j : Fin n) (h : i ≤ j) : TIdx n := ⟨toLex (j, i), h⟩

@[simp] theorem row_mk (i j : Fin n) (h : i ≤ j) : (mk i j h).row = i := rfl

@[simp] theorem col_mk (i j : Fin n) (h : i ≤ j) : (mk i j h).col = j := rfl

theorem mk_row_col (p : TIdx n) : mk p.row p.col p.row_le = p := rfl

def dg (i : Fin n) : TIdx n := mk i i le_rfl

theorem lt_iff {p q : TIdx n} : q < p ↔ q.col < p.col ∨ q.col = p.col ∧ q.row < p.row :=
  Prod.Lex.lt_iff

end TIdx

abbrev TC (n : ℕ) := TIdx n → ℝ

def tri (X : TC n) : Mat n := fun i j => if h : i ≤ j then X (TIdx.mk i j h) else 0

def tco (M : Mat n) : TC n := fun p => M p.row p.col

theorem tri_upper (X : TC n) : (tri X).IsUpperTriangular := fun i j h => by
  have h' : ¬ i ≤ j := not_le.mpr (show j < i from h)
  simp only [tri, h', dite_false]

theorem tri_diag (X : TC n) (i : Fin n) : tri X i i = X (TIdx.dg i) := by
  simp only [tri, le_refl, dite_true]
  rfl

theorem tco_tri (X : TC n) : tco (tri X) = X := by
  funext p
  simp only [tco, tri, p.row_le, dite_true]
  rfl

theorem tri_tco {M : Mat n} (hM : M.IsUpperTriangular) : tri (tco M) = M := by
  ext i j
  simp only [tri, tco]
  split_ifs with h
  · rfl
  · exact (hM (not_le.mp h)).symm

theorem continuous_tri : Continuous (tri (n := n)) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i ≤ j
  · simp only [tri, h, dite_true]
    exact continuous_apply _
  · simp only [tri, h, dite_false]
    exact continuous_const

def triL (n : ℕ) : TC n →ₗ[ℝ] Mat n where
  toFun := tri
  map_add' X Y := by
    ext i j
    simp only [tri, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c X := by
    ext i j
    simp only [tri, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def tcoL (n : ℕ) : Mat n →ₗ[ℝ] TC n where
  toFun := tco
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lmulT (b : Mat n) : TC n →ₗ[ℝ] TC n := tcoL n ∘ₗ LinearMap.mulLeft ℝ b ∘ₗ triL n

theorem lmulT_apply (b : Mat n) (X : TC n) : lmulT b X = tco (b * tri X) := rfl

theorem tri_single (q : TIdx n) (i j : Fin n) :
    tri (Pi.single q (1 : ℝ)) i j = if i = q.row ∧ j = q.col then 1 else 0 := by
  by_cases hq : i = q.row ∧ j = q.col
  · obtain ⟨rfl, rfl⟩ := hq
    simp only [tri, q.row_le, dite_true, TIdx.mk_row_col, Pi.single_eq_same, and_self, ite_true]
  · rw [ite_eq_right hq]
    simp only [tri]
    split_ifs with h1
    · rw [Pi.single_apply, ite_eq_right]
      intro h2
      subst h2
      exact hq ⟨rfl, rfl⟩
    · rfl

theorem toMatrix'_lmulT (b : Mat n) (p q : TIdx n) :
    LinearMap.toMatrix' (lmulT b) p q = if p.col = q.col then b p.row q.row else 0 := by
  rw [LinearMap.toMatrix'_apply, lmulT_apply]
  simp only [tco, Matrix.mul_apply, tri_single]
  split_ifs with h
  · rw [Finset.sum_eq_single q.row]
    · rw [ite_eq_left ⟨rfl, h⟩, mul_one]
    · intro m _ hm
      rw [ite_eq_right (fun h' : m = q.row ∧ p.col = q.col => hm h'.1), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [ite_eq_right (fun h' : m = q.row ∧ p.col = q.col => h h'.2), mul_zero]

theorem det_lmulT {b : Mat n} (hb : b.IsUpperTriangular) :
    LinearMap.det (lmulT b) = ∏ p : TIdx n, b p.row p.row := by
  rw [← LinearMap.det_toMatrix', det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [toMatrix'_lmulT, ite_eq_left rfl]
  · intro p q hqp
    change q < p at hqp
    rw [toMatrix'_lmulT]
    rcases TIdx.lt_iff.mp hqp with h | ⟨h1, h2⟩
    · rw [ite_eq_right (ne_of_gt h)]
    · rw [ite_eq_left h1.symm]
      exact hb h2

def dprod (X : TC n) : ℝ := ∏ p : TIdx n, |X (TIdx.dg p.row)|

def wT (X : TC n) : ℝ≥0∞ := ENNReal.ofReal (dprod X)⁻¹

theorem continuous_dprod : Continuous (dprod (n := n)) := by
  unfold dprod
  fun_prop

theorem measurable_wT : Measurable (wT (n := n)) :=
  ENNReal.measurable_ofReal.comp continuous_dprod.measurable.inv

theorem lmulT_dg {b : Mat n} (hb : b.IsUpperTriangular) (X : TC n) (i : Fin n) :
    lmulT b X (TIdx.dg i) = b i i * X (TIdx.dg i) := by
  rw [lmulT_apply]
  show (b * tri X) i i = _
  rw [upper_mul_diag hb (tri_upper X), tri_diag]

theorem dprod_lmulT {b : Mat n} (hb : b.IsUpperTriangular) (X : TC n) :
    dprod (lmulT b X) = |LinearMap.det (lmulT b)| * dprod X := by
  rw [det_lmulT hb, dprod, dprod, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [lmulT_dg hb, abs_mul]

theorem wT_lmulT {b : Mat n} (hb : b.IsUpperTriangular) (X : TC n) :
    wT (lmulT b X) = ENNReal.ofReal |LinearMap.det (lmulT b)|⁻¹ * wT X := by
  rw [wT, wT, dprod_lmulT hb, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]

theorem withDensity_preimage_linear {ι : Type*} [Fintype ι] {w : (ι → ℝ) → ℝ≥0∞}
    (hw_meas : Measurable w) (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hdet : LinearMap.det L ≠ 0)
    (hw : ∀ X, w (L X) = ENNReal.ofReal |LinearMap.det L|⁻¹ * w X) {B : Set (ι → ℝ)}
    (hB : MeasurableSet B) :
    (volume.withDensity w) (L ⁻¹' B) = (volume.withDensity w) B := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hd : 0 < |LinearMap.det L| := abs_pos.mpr hdet
  rw [withDensity_apply _ (hB.preimage hLc.measurable), withDensity_apply _ hB]
  have key : ∀ X, (L ⁻¹' B).indicator w X =
      B.indicator (fun Y => ENNReal.ofReal |LinearMap.det L| * w Y) (L X) := by
    intro X
    by_cases hX : L X ∈ B
    · rw [indicator_of_mem (show X ∈ L ⁻¹' B from hX), indicator_of_mem hX, hw, ← mul_assoc,
        ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem (show X ∉ L ⁻¹' B from hX), indicator_of_notMem hX]
  rw [← lintegral_indicator (hB.preimage hLc.measurable), ← lintegral_indicator hB]
  simp_rw [key]
  rw [← lintegral_map (f := B.indicator fun Y => ENNReal.ofReal |LinearMap.det L| * w Y)
    ((hw_meas.const_mul _).indicator hB) hLc.measurable,
    map_linearMap_addHaar_eq_smul_addHaar _ hdet, lintegral_smul_measure,
    lintegral_indicator hB, lintegral_indicator hB, lintegral_const_mul _ hw_meas, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, inv_mul_cancel₀ hd.ne',
    ENNReal.ofReal_one, one_mul]

def cB (b : Bsub n) : TC n := tco ((b : GL (Fin n) ℝ) : Mat n)

theorem upper_B (b : Bsub n) : ((b : GL (Fin n) ℝ) : Mat n).IsUpperTriangular := b.2.1

theorem tri_cB (b : Bsub n) : tri (cB b) = ((b : GL (Fin n) ℝ) : Mat n) := tri_tco (upper_B b)

theorem continuous_cB : Continuous (cB (n := n)) :=
  continuous_pi fun p => (continuous_entry p.row p.col).comp continuous_subtype_val

theorem cB_injective : Function.Injective (cB (n := n)) := fun b b' h => by
  have : ((b : GL (Fin n) ℝ) : Mat n) = ((b' : GL (Fin n) ℝ) : Mat n) := by
    rw [← tri_cB, h, tri_cB]
  exact Subtype.ext (Units.ext this)

theorem measurableEmbedding_cB : MeasurableEmbedding (cB (n := n)) :=
  continuous_cB.measurableEmbedding cB_injective

theorem isInducing_cB : IsInducing (cB (n := n)) := by
  have h : tri ∘ cB = fun b : Bsub n => ((b : GL (Fin n) ℝ) : Mat n) := funext tri_cB
  refine IsInducing.of_comp continuous_cB continuous_tri ?_
  rw [h]
  exact (isOpenEmbedding_val_GL n).isInducing.comp IsInducing.subtypeVal

def OB (n : ℕ) : Set (TC n) := {X | ∀ i, 0 < X (TIdx.dg i)}

theorem isOpen_OB : IsOpen (OB n) := by
  simp only [OB, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

theorem det_tri (X : TC n) : (tri X).det = ∏ i, X (TIdx.dg i) := by
  rw [det_of_isUpperTriangular (tri_upper X)]
  exact Finset.prod_congr rfl fun i _ => tri_diag X i

def triGL (X : TC n) : GL (Fin n) ℝ :=
  if h : (tri X).det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero (tri X) h else 1

theorem triGL_val {X : TC n} (hX : X ∈ OB n) : ((triGL X : GL (Fin n) ℝ) : Mat n) = tri X := by
  have h : (tri X).det ≠ 0 := by
    rw [det_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hX i).ne'
  simp only [triGL, ne_eq, h, not_false_eq_true, dite_true]
  rfl

theorem triGL_mem {X : TC n} (hX : X ∈ OB n) : triGL X ∈ Bsub n := by
  refine ⟨?_, fun i => ?_⟩
  · rw [triGL_val hX]
    exact tri_upper X
  · rw [triGL_val hX, tri_diag]
    exact hX i

theorem cB_triGL {X : TC n} (hX : X ∈ OB n) : cB ⟨triGL X, triGL_mem hX⟩ = X := by
  show tco _ = X
  rw [triGL_val hX, tco_tri]

theorem range_cB : range (cB (n := n)) = OB n := by
  ext X
  constructor
  · rintro ⟨b, rfl⟩ i
    exact b.2.2 i
  · intro hX
    exact ⟨_, cB_triGL hX⟩

theorem triGL_cB (b : Bsub n) : triGL (cB b) = b := by
  have hX : cB b ∈ OB n := range_cB ▸ mem_range_self b
  exact congrArg Subtype.val (cB_injective (cB_triGL hX))

theorem cB_mul (b0 b : Bsub n) : cB (b0 * b) = lmulT ((b0 : GL (Fin n) ℝ) : Mat n) (cB b) := by
  rw [lmulT_apply, tri_cB]
  rfl

def muT (n : ℕ) : Measure (TC n) := volume.withDensity wT

def haarB (n : ℕ) : Measure (Bsub n) := (muT n).comap cB

theorem lmulT_det_ne_zero (b : Bsub n) : LinearMap.det (lmulT ((b : GL (Fin n) ℝ) : Mat n)) ≠ 0 := by
  rw [det_lmulT (upper_B b)]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => (b.2.2 p.row).ne'

instance isMulLeftInvariant_haarB : IsMulLeftInvariant (haarB n) := by
  refine ⟨fun b0 => ?_⟩
  ext E hE
  rw [map_apply (measurable_const_mul b0) hE, haarB, measurableEmbedding_cB.comap_apply,
    measurableEmbedding_cB.comap_apply]
  have e : cB '' ((fun b => b0 * b) ⁻¹' E) =
      lmulT ((b0 : GL (Fin n) ℝ) : Mat n) ⁻¹' (cB '' E) := by
    ext X
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b0 * b, hb, cB_mul b0 b⟩
    · rintro ⟨e, he, hX⟩
      have hXO : X ∈ OB n := fun i => by
        have h1 := congrFun hX (TIdx.dg i)
        rw [lmulT_dg (upper_B b0)] at h1
        have h2 : 0 < cB e (TIdx.dg i) := e.2.2 i
        rw [h1] at h2
        exact (pos_iff_pos_of_mul_pos h2).mp (b0.2.2 i)
      have hXr : X ∈ range cB := range_cB.symm ▸ hXO
      obtain ⟨b, rfl⟩ := hXr
      refine ⟨b, ?_, rfl⟩
      show b0 * b ∈ E
      have : cB (b0 * b) = cB e := by rw [cB_mul, hX]
      rwa [cB_injective this]
  rw [e]
  exact withDensity_preimage_linear measurable_wT _ (lmulT_det_ne_zero b0) (wT_lmulT (upper_B b0))
    (measurableEmbedding_cB.measurableSet_image' hE)

instance isFiniteMeasureOnCompacts_haarB : IsFiniteMeasureOnCompacts (haarB n) := by
  refine ⟨fun C hC => ?_⟩
  rw [haarB, measurableEmbedding_cB.comap_apply]
  have hK : IsCompact (cB '' C) := hC.image continuous_cB
  rcases (cB '' C).eq_empty_or_nonempty with he | hne
  · rw [he, measure_empty]
    exact ENNReal.zero_lt_top
  obtain ⟨X₀, hX₀, hmin⟩ := hK.exists_isMinOn hne continuous_dprod.continuousOn
  have hδ : 0 < dprod X₀ := by
    obtain ⟨b, -, rfl⟩ := hX₀
    exact Finset.prod_pos fun p _ => abs_pos.mpr (b.2.2 p.row).ne'
  calc muT n (cB '' C) = ∫⁻ X in cB '' C, wT X := withDensity_apply _ hK.measurableSet
    _ ≤ ∫⁻ _ in cB '' C, ENNReal.ofReal (dprod X₀)⁻¹ := by
        refine setLIntegral_mono measurable_const fun X hX => ENNReal.ofReal_le_ofReal ?_
        exact inv_anti₀ hδ (hmin hX)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem closedBall_subset_OB :
    Metric.closedBall (tco (1 : Mat n)) (1 / 2) ⊆ OB n := fun X hX i => by
  have h := (dist_le_pi_dist X (tco (1 : Mat n)) (TIdx.dg i)).trans (Metric.mem_closedBall.mp hX)
  have h1 : tco (1 : Mat n) (TIdx.dg i) = 1 := one_apply_eq i
  rw [h1, Real.dist_eq, abs_le] at h
  linarith [h.1]

instance isOpenPosMeasure_haarB : IsOpenPosMeasure (haarB n) := by
  set X0 : TC n := tco (1 : Mat n)
  have hsub := closedBall_subset_OB (n := n)
  refine isOpenPosMeasure_of_mulLeftInvariant_of_compact (cB ⁻¹' Metric.closedBall X0 (1 / 2))
    ?_ ?_
  · rw [isInducing_cB.isCompact_preimage_iff (range_cB.symm ▸ hsub)]
    exact isCompact_closedBall _ _
  · rw [haarB, measurableEmbedding_cB.comap_apply, image_preimage_eq_of_subset
      (range_cB.symm ▸ hsub)]
    set c : ℝ := ((3 / 2 : ℝ) ^ Fintype.card (TIdx n))⁻¹
    have hc : 0 < c := inv_pos.mpr (pow_pos (by norm_num) _)
    have hpos : ∀ X ∈ Metric.closedBall X0 (1 / 2), ENNReal.ofReal c ≤ wT X := by
      intro X hX
      have hb : ∀ i, |X (TIdx.dg i)| ≤ 3 / 2 := by
        intro i
        have h := (dist_le_pi_dist X X0 (TIdx.dg i)).trans (Metric.mem_closedBall.mp hX)
        have h1 : X0 (TIdx.dg i) = 1 := one_apply_eq i
        rw [h1, Real.dist_eq, abs_le] at h
        rw [abs_le]
        constructor <;> linarith [h.1, h.2]
      have hd : 0 < dprod X := Finset.prod_pos fun p _ => abs_pos.mpr (hsub hX p.row).ne'
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ hd ?_)
      calc dprod X ≤ ∏ _p : TIdx n, (3 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p _ => hb p.row
        _ = (3 / 2 : ℝ) ^ Fintype.card (TIdx n) := by rw [Finset.prod_const, Finset.card_univ]
    refine ne_of_gt ?_
    calc (0 : ℝ≥0∞) < ENNReal.ofReal c * volume (Metric.closedBall X0 (1 / 2)) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
            (Metric.measure_closedBall_pos volume X0 (by norm_num)).ne'
      _ = ∫⁻ _ in Metric.closedBall X0 (1 / 2), ENNReal.ofReal c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ X in Metric.closedBall X0 (1 / 2), wT X := setLIntegral_mono measurable_wT hpos
      _ = muT n (Metric.closedBall X0 (1 / 2)) :=
          (withDensity_apply _ Metric.isClosed_closedBall.measurableSet).symm

instance isHaarMeasure_haarB : IsHaarMeasure (haarB n) where

theorem lintegral_haarB (F : GL (Fin n) ℝ → ℝ≥0∞) :
    ∫⁻ b, F b ∂haarB n = ∫⁻ X in OB n, wT X * F (triGL X) := by
  have h : (fun b : Bsub n => F b) = fun b => (fun X => F (triGL X)) (cB b) :=
    funext fun b => by simp only [triGL_cB]
  rw [h, ← measurableEmbedding_cB.lintegral_map (μ := haarB n) (fun X => F (triGL X)), haarB,
    measurableEmbedding_cB.map_comap, range_cB,
    muT, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ measurable_wT _
      isOpen_OB.measurableSet (Filter.Eventually.of_forall fun X => ENNReal.ofReal_lt_top)]
  rfl

theorem lintegral_iwasawa_tri {f : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR n =
      (iwC (haarB n) : ℝ≥0∞) *
        ∫⁻ X in OB n, wT X * ∫⁻ k, f (triGL X * (k : GL (Fin n) ℝ)) ∂haarK n := by
  rw [lintegral_iwasawa (haarB n) hf]
  congr 1
  exact lintegral_haarB (fun g => ∫⁻ k, f (g * (k : GL (Fin n) ℝ)) ∂haarK n)

end Selberg.Automorphic.Measure
