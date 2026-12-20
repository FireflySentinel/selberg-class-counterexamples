module

public import SelbergDefinitions.Induction.ArchIwasawa
public import SelbergOrthogonality.Automorphic.Measure.IwasawaNA
public import SelbergOrthogonality.Induction.Real

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set Finset
open Selberg.Automorphic.Measure hiding tri

namespace Selberg.Induction.ArchModel

variable {n : ℕ}

theorem modCharR_pos {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) : 0 < modCharR n b :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hb.2 i) _

theorem modCharR_one : modCharR n 1 = 1 := by
  unfold modCharR
  refine Finset.prod_eq_one fun i _ => ?_
  simp

theorem modCharR_mul {a b : GL (Fin n) ℝ} (ha : a ∈ Bsub n) (hb : b ∈ Bsub n) :
    modCharR n (a * b) = modCharR n a * modCharR n b := by
  unfold modCharR
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_mul, upper_mul_diag ha.1 hb.1, Real.mul_rpow (ha.2 i).le (hb.2 i).le]

theorem sum_modCharR_exp (n : ℕ) : ∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.val : ℝ)) = 0 := by
  have hrev : ∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.val : ℝ)) =
      ∑ i : Fin n, -((n : ℝ) - 1 - 2 * (i.val : ℝ)) := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi : i.val + 1 ≤ n := i.isLt
    have hcast : ((n - (i.val + 1) : ℕ) : ℝ) = (n : ℝ) - ((i.val : ℝ) + 1) := by
      rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring
  rw [Finset.sum_neg_distrib] at hrev
  linarith

theorem modCharR_scal {a : ℝ} (ha : 0 < a) {z : GL (Fin n) ℝ} (hz : (z : Mat n) = a • 1) :
    modCharR n z = 1 := by
  unfold modCharR
  have h1 : ∀ i : Fin n, ((z : Mat n) i i) ^ ((n : ℝ) - 1 - 2 * (i.val : ℝ)) =
      a ^ ((n : ℝ) - 1 - 2 * (i.val : ℝ)) := fun i => by
    rw [hz, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  simp_rw [h1]
  rw [← Real.rpow_sum_of_pos ha, sum_modCharR_exp, Real.rpow_zero]

theorem card_TIdx_row (i : Fin n) :
    (Finset.univ.filter fun p : TIdx n => p.row = i).card = n - i.val := by
  let e : {j : Fin n // i ≤ j} ≃ {p : TIdx n // p.row = i} :=
    { toFun := fun j => ⟨TIdx.mk i j.1 j.2, rfl⟩
      invFun := fun p => ⟨p.1.col, le_of_eq_of_le p.2.symm p.1.row_le⟩
      left_inv := fun j => rfl
      right_inv := fun p => by
        rcases p with ⟨⟨⟨c, r⟩, h⟩, hr⟩
        change r = i at hr
        subst hr
        rfl }
  have h1 : (Finset.univ.filter fun p : TIdx n => p.row = i).card =
      Fintype.card {p : TIdx n // p.row = i} := (Fintype.card_subtype _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_subtype]
  have h2 : (Finset.univ.filter fun j : Fin n => i ≤ j) = Finset.Ici i := by ext; simp
  rw [h2, Fin.card_Ici]

theorem card_TIdx_col (i : Fin n) :
    (Finset.univ.filter fun p : TIdx n => p.col = i).card = i.val + 1 := by
  let e : {j : Fin n // j ≤ i} ≃ {p : TIdx n // p.col = i} :=
    { toFun := fun j => ⟨TIdx.mk j.1 i j.2, rfl⟩
      invFun := fun p => ⟨p.1.row, le_of_le_of_eq p.1.row_le p.2⟩
      left_inv := fun j => rfl
      right_inv := fun p => by
        rcases p with ⟨⟨⟨c, r⟩, h⟩, hc⟩
        change c = i at hc
        subst hc
        rfl }
  have h1 : (Finset.univ.filter fun p : TIdx n => p.col = i).card =
      Fintype.card {p : TIdx n // p.col = i} := (Fintype.card_subtype _).symm
  rw [h1, ← Fintype.card_congr e, Fintype.card_subtype]
  have h2 : (Finset.univ.filter fun j : Fin n => j ≤ i) = Finset.Iic i := by ext; simp
  rw [h2, Fin.card_Iic]

theorem prod_TIdx_row (a : Fin n → ℝ) :
    ∏ p : TIdx n, a p.row = ∏ i : Fin n, a i ^ (n - i.val) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := TIdx.row) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc ∏ p ∈ Finset.univ.filter (fun p : TIdx n => p.row = i), a p.row
      = ∏ _p ∈ Finset.univ.filter (fun p : TIdx n => p.row = i), a i :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    _ = a i ^ (n - i.val) := by rw [Finset.prod_const, card_TIdx_row]

theorem prod_TIdx_col (a : Fin n → ℝ) :
    ∏ p : TIdx n, a p.col = ∏ i : Fin n, a i ^ (i.val + 1) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := TIdx.col) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc ∏ p ∈ Finset.univ.filter (fun p : TIdx n => p.col = i), a p.col
      = ∏ _p ∈ Finset.univ.filter (fun p : TIdx n => p.col = i), a i :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    _ = a i ^ (i.val + 1) := by rw [Finset.prod_const, card_TIdx_col]

theorem deltaB_eq_prod {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    deltaB a = ∏ i : Fin n, a i ^ ((n : ℝ) - 1 - 2 * i.val) := by
  have h1 : deltaB a = (∏ p : TIdx n, a p.row) / (∏ p : TIdx n, a p.col) := by
    rw [deltaB, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hlt : p.row < p.col
    · simp [hlt]
    · have heq : p.row = p.col := le_antisymm p.row_le (not_lt.mp hlt)
      simp [heq, div_self (ha p.col).ne']
  rw [h1, prod_TIdx_row, prod_TIdx_col, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (ha i)]
  congr 1
  have hi : i.val ≤ n := i.isLt.le
  rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
  ring

theorem modCharR_eq_deltaB {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    modCharR n b = deltaB (fun i => (b : Mat n) i i) :=
  (deltaB_eq_prod hb.2).symm

def rmulT (b : Mat n) : TC n →ₗ[ℝ] TC n := tcoL n ∘ₗ LinearMap.mulRight ℝ b ∘ₗ triL n

theorem rmulT_apply (b : Mat n) (X : TC n) :
    rmulT b X = tco (Selberg.Automorphic.Measure.tri X * b) := rfl

theorem toMatrix'_rmulT (b : Mat n) (p q : TIdx n) :
    LinearMap.toMatrix' (rmulT b) p q = if p.row = q.row then b q.col p.col else 0 := by
  rw [LinearMap.toMatrix'_apply, rmulT_apply]
  simp only [tco, Matrix.mul_apply, tri_single]
  split_ifs with h
  · rw [Finset.sum_eq_single q.col]
    · rw [ite_eq_left ⟨h, rfl⟩, one_mul]
    · intro m _ hm
      rw [ite_eq_right (fun h' : p.row = q.row ∧ m = q.col => hm h'.2), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [ite_eq_right (fun h' : p.row = q.row ∧ m = q.col => h h'.1), zero_mul]

theorem det_rmulT {b : Mat n} (hb : b.IsUpperTriangular) :
    LinearMap.det (rmulT b) = ∏ p : TIdx n, b p.col p.col := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose, det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [transpose_apply, toMatrix'_rmulT, ite_eq_left rfl]
  · intro p q hqp
    change q < p at hqp
    rw [transpose_apply, toMatrix'_rmulT]
    rcases TIdx.lt_iff.mp hqp with h | ⟨h1, h2⟩
    · split_ifs
      · exact hb h
      · rfl
    · rw [ite_eq_right (ne_of_lt h2)]

theorem rmulT_det_ne_zero (b : Bsub n) :
    LinearMap.det (rmulT ((b : GL (Fin n) ℝ) : Mat n)) ≠ 0 := by
  rw [det_rmulT (upper_B b)]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => (b.2.2 p.col).ne'

theorem det_lmulT_div_det_rmulT {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    LinearMap.det (lmulT (b : Mat n)) / LinearMap.det (rmulT (b : Mat n)) = modCharR n b := by
  rw [det_lmulT hb.1, det_rmulT hb.1, modCharR_eq_deltaB hb, deltaB, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hlt : p.row < p.col
  · simp [hlt]
  · have heq : p.row = p.col := le_antisymm p.row_le (not_lt.mp hlt)
    simp [heq, div_self (hb.2 p.col).ne']

theorem rmulT_dg {b : Mat n} (hb : b.IsUpperTriangular) (X : TC n) (i : Fin n) :
    rmulT b X (TIdx.dg i) = X (TIdx.dg i) * b i i := by
  rw [rmulT_apply]
  show (Selberg.Automorphic.Measure.tri X * b) i i = _
  rw [upper_mul_diag (tri_upper X) hb, tri_diag]

theorem dprod_rmulT {b : Mat n} (hb : b.IsUpperTriangular) (X : TC n) :
    dprod (rmulT b X) = |LinearMap.det (lmulT b)| * dprod X := by
  rw [det_lmulT hb, dprod, dprod, Finset.abs_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [rmulT_dg hb, abs_mul, mul_comm]

theorem wT_rmulT {b : Mat n} (hb : b.IsUpperTriangular) (X : TC n) :
    wT (rmulT b X) = ENNReal.ofReal |LinearMap.det (lmulT b)|⁻¹ * wT X := by
  rw [wT, wT, dprod_rmulT hb, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]

theorem cB_mul_right (b b0 : Bsub n) :
    cB (b * b0) = rmulT ((b0 : GL (Fin n) ℝ) : Mat n) (cB b) := by
  rw [rmulT_apply, tri_cB]
  rfl

theorem muT_preimage_rmulT (b0 : Bsub n) {S : Set (TC n)} (hS : MeasurableSet S) :
    muT n (rmulT ((b0 : GL (Fin n) ℝ) : Mat n) ⁻¹' S) =
      ENNReal.ofReal (modCharR n b0) * muT n S := by
  set L := rmulT ((b0 : GL (Fin n) ℝ) : Mat n)
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hdetR : LinearMap.det L ≠ 0 := rmulT_det_ne_zero b0
  have hdetL : 0 < LinearMap.det (lmulT ((b0 : GL (Fin n) ℝ) : Mat n)) := by
    rw [det_lmulT (upper_B b0)]
    exact Finset.prod_pos fun p _ => b0.2.2 p.row
  have hdetR_pos : 0 < LinearMap.det L := by
    rw [det_rmulT (upper_B b0)]
    exact Finset.prod_pos fun p _ => b0.2.2 p.col
  have hdL : 0 < |LinearMap.det (lmulT ((b0 : GL (Fin n) ℝ) : Mat n))| := abs_pos.mpr hdetL.ne'
  rw [muT, withDensity_apply _ (hS.preimage hLc.measurable), withDensity_apply _ hS]
  have key : ∀ X, (L ⁻¹' S).indicator wT X =
      S.indicator (fun Y => ENNReal.ofReal |LinearMap.det (lmulT ((b0 : GL (Fin n) ℝ) : Mat n))| *
        wT Y) (L X) := by
    intro X
    by_cases hX : L X ∈ S
    · rw [indicator_of_mem (show X ∈ L ⁻¹' S from hX), indicator_of_mem hX, wT_rmulT (upper_B b0),
        ← mul_assoc, ← ENNReal.ofReal_mul hdL.le, mul_inv_cancel₀ hdL.ne', ENNReal.ofReal_one,
        one_mul]
    · rw [indicator_of_notMem (show X ∉ L ⁻¹' S from hX), indicator_of_notMem hX]
  rw [← lintegral_indicator (hS.preimage hLc.measurable), ← lintegral_indicator hS]
  simp_rw [key]
  rw [← lintegral_map (f := S.indicator fun Y =>
        ENNReal.ofReal |LinearMap.det (lmulT ((b0 : GL (Fin n) ℝ) : Mat n))| * wT Y)
      ((measurable_wT.const_mul _).indicator hS) hLc.measurable,
    map_linearMap_addHaar_eq_smul_addHaar _ hdetR, lintegral_smul_measure,
    lintegral_indicator hS, lintegral_indicator hS, lintegral_const_mul _ measurable_wT,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
    abs_of_pos hdetL, abs_of_pos hdetR_pos, mul_comm (LinearMap.det L)⁻¹, ← div_eq_mul_inv,
    det_lmulT_div_det_rmulT b0.2]

theorem map_mul_right_haarB (b0 : Bsub n) :
    (haarB n).map (· * b0) = ENNReal.ofReal (modCharR n b0) • haarB n := by
  ext E hE
  rw [map_apply (measurable_mul_const b0) hE, Measure.smul_apply, smul_eq_mul, haarB,
    measurableEmbedding_cB.comap_apply, measurableEmbedding_cB.comap_apply]
  have e : cB '' ((fun b => b * b0) ⁻¹' E) =
      rmulT ((b0 : GL (Fin n) ℝ) : Mat n) ⁻¹' (cB '' E) := by
    ext X
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b * b0, hb, cB_mul_right b b0⟩
    · rintro ⟨e, he, hX⟩
      have hXO : X ∈ OB n := fun i => by
        have h1 := congrFun hX (TIdx.dg i)
        rw [rmulT_dg (upper_B b0)] at h1
        have h2 : 0 < cB e (TIdx.dg i) := e.2.2 i
        rw [h1] at h2
        exact (pos_iff_pos_of_mul_pos h2).mpr (b0.2.2 i)
      have hXr : X ∈ range cB := range_cB.symm ▸ hXO
      obtain ⟨b, rfl⟩ := hXr
      refine ⟨b, ?_, rfl⟩
      show b * b0 ∈ E
      have : cB (b * b0) = cB e := by rw [cB_mul_right, hX]
      rwa [cB_injective this]
  rw [e]
  exact muT_preimage_rmulT b0 (measurableEmbedding_cB.measurableSet_image' hE)

theorem tri_mul_B {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) (g : GL (Fin n) ℝ) :
    tri (b * g) = b * tri g :=
  (split_eq ((Bsub n).mul_mem hb (tri_mem g)) (ort_mem g)
    (by rw [mul_assoc, ← split_real])).1

theorem ort_mul_B {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) (g : GL (Fin n) ℝ) :
    ort (b * g) = ort g :=
  (split_eq ((Bsub n).mul_mem hb (tri_mem g)) (ort_mem g)
    (by rw [mul_assoc, ← split_real])).2

theorem tri_mul_K (g : GL (Fin n) ℝ) {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) :
    tri (g * k) = tri g :=
  (split_eq (tri_mem g) ((Ksub n).mul_mem (ort_mem g) hk)
    (by rw [← mul_assoc, ← split_real])).1

theorem tri_K {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) : tri k = 1 :=
  (split_eq (Bsub n).one_mem hk (one_mul k).symm).1

theorem ort_K {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) : ort k = k :=
  (split_eq (Bsub n).one_mem hk (one_mul k).symm).2

theorem asGL_ev (g : GL (Fin n) ℝ) : asGL (ev g) = g := by
  have hu : IsUnit (Matrix.of (ev g)) := g.isUnit
  simp only [asGL, hu, dite_true]
  exact Units.ext rfl

theorem continuous_ort : Continuous (ort (n := n)) := by
  rw [(isOpenEmbedding_val_GL n).isInducing.continuous_iff]
  refine continuous_matrix fun i l => ?_
  have hcont : ContinuousOn (fun M : Fin n → Fin n → ℝ => (ort (asGL M) : RM n) i l)
      (Selberg.Automorphic.Cusp.unitSet n) :=
    (iw_smooth i).2 l |>.continuousOn
  have hev : MapsTo (ev (n := n)) univ (Selberg.Automorphic.Cusp.unitSet n) :=
    fun g _ => g.isUnit
  have hcomp : Continuous fun g : GL (Fin n) ℝ => (ort (asGL (ev g)) : RM n) i l :=
    hcont.comp_continuous isOpenEmbedding_ev.continuous fun g => hev (mem_univ g)
  exact hcomp.congr fun g => by simp [asGL_ev]

theorem continuous_tri : Continuous (tri (n := n)) := by
  have h : (tri (n := n)) = fun g => g * (ort g)⁻¹ := funext fun g => by
    calc tri g = tri g * ort g * (ort g)⁻¹ := by group
      _ = g * (ort g)⁻¹ := by rw [← split_real]
  rw [h]
  exact continuous_id.mul continuous_ort.inv

theorem continuous_modCharR_tri : Continuous fun g : GL (Fin n) ℝ => modCharR n (tri g) := by
  unfold modCharR
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_entry i i).comp continuous_tri).rpow continuous_const
    (fun g => Or.inl ((tri_mem g).2 i).ne')

theorem lintegral_iwasawa_inv {f : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfb : ∀ b ∈ Bsub n, ∀ x, f (b * x) = ENNReal.ofReal (modCharR n b) * f x)
    (g : GL (Fin n) ℝ) :
    ∫⁻ k : Ksub n, f ((k : GL (Fin n) ℝ) * g) ∂haarK n = ∫⁻ k : Ksub n, f k ∂haarK n := by
  set U : Set (Bsub n) := cB ⁻¹' Metric.closedBall (tco (1 : Mat n)) (1 / 2)
  have hU_compact : IsCompact U := by
    rw [isInducing_cB.isCompact_preimage_iff (range_cB.symm ▸ closedBall_subset_OB)]
    exact isCompact_closedBall _ _
  have hU_meas : MeasurableSet U := hU_compact.isClosed.measurableSet
  have hU_pos : haarB n U ≠ 0 := by
    have hball_open : IsOpen (cB ⁻¹' Metric.ball (tco (1 : Mat n)) (1 / 2)) :=
      Metric.isOpen_ball.preimage continuous_cB
    have hball_ne : (cB ⁻¹' Metric.ball (tco (1 : Mat n)) (1 / 2)).Nonempty :=
      ⟨1, by
        change cB (1 : Bsub n) ∈ Metric.ball (tco (1 : Mat n)) (1 / 2)
        have hc1 : cB (1 : Bsub n) = tco (1 : Mat n) := rfl
        rw [hc1]
        exact Metric.mem_ball_self (by norm_num)⟩
    exact ne_of_gt (lt_of_lt_of_le (hball_open.measure_pos (haarB n) hball_ne)
      (measure_mono (preimage_mono Metric.ball_subset_closedBall)))
  have hU_lt : haarB n U < ⊤ := hU_compact.measure_lt_top
  let triB : GL (Fin n) ℝ → Bsub n := fun x => ⟨tri x, tri_mem x⟩
  have htriB_meas : Measurable triB := continuous_tri.subtype_mk (fun x => tri_mem x) |>.measurable
  let H : GL (Fin n) ℝ → ℝ≥0∞ := fun x => U.indicator 1 (triB x) * f (ort x)
  have hH_meas : Measurable H :=
    ((measurable_const.indicator hU_meas).comp htriB_meas).mul (hf.comp continuous_ort.measurable)
  have hLHS : ∫⁻ x, H x ∂haarR n =
      (iwC (haarB n) : ℝ≥0∞) * (haarB n U * ∫⁻ k : Ksub n, f k ∂haarK n) := by
    rw [lintegral_iwasawa (haarB n) hH_meas]
    congr 1
    have hinner : ∀ b : Bsub n,
        ∫⁻ k : Ksub n, H ((b : GL (Fin n) ℝ) * k) ∂haarK n =
          U.indicator 1 b * ∫⁻ k : Ksub n, f k ∂haarK n := by
      intro b
      have heq : (fun k : Ksub n => H ((b : GL (Fin n) ℝ) * k)) =
          fun k : Ksub n => U.indicator 1 b * f k := by
        funext k
        have htb : triB ((b : GL (Fin n) ℝ) * k) = b := Subtype.ext (by
          change tri ((b : GL (Fin n) ℝ) * (k : GL (Fin n) ℝ)) = (b : GL (Fin n) ℝ)
          rw [tri_mul_B b.2, tri_K k.2, mul_one])
        simp only [H, htb, ort_mul_B b.2, ort_K k.2]
      rw [heq, lintegral_const_mul (f := fun k : Ksub n => f k) _
        (hf.comp continuous_subtype_val.measurable)]
    simp_rw [hinner]
    rw [lintegral_mul_const (f := U.indicator (1 : Bsub n → ℝ≥0∞)) _
        (measurable_const.indicator hU_meas),
      lintegral_indicator_one hU_meas]
  have hRHS : ∫⁻ x, H (x * g) ∂haarR n =
      (iwC (haarB n) : ℝ≥0∞) * (haarB n U * ∫⁻ k : Ksub n, f ((k : GL (Fin n) ℝ) * g) ∂haarK n) := by
    rw [lintegral_iwasawa (haarB n) (f := fun x => H (x * g))
      (hH_meas.comp (measurable_mul_const g))]
    congr 1
    have hpair : Measurable fun p : Bsub n × Ksub n =>
        H (((p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)) * g) :=
      hH_meas.comp (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).mul continuous_const).measurable
    rw [lintegral_lintegral_swap hpair.aemeasurable]
    have hinner : ∀ k : Ksub n,
        ∫⁻ b : Bsub n, H (((b : GL (Fin n) ℝ) * k) * g) ∂haarB n =
          haarB n U * f ((k : GL (Fin n) ℝ) * g) := by
      intro k
      set b0 : Bsub n := triB ((k : GL (Fin n) ℝ) * g)
      have hmod_pos : 0 < modCharR n b0 := modCharR_pos b0.2
      have hfk : f (ort ((k : GL (Fin n) ℝ) * g)) =
          ENNReal.ofReal (modCharR n b0)⁻¹ * f ((k : GL (Fin n) ℝ) * g) := by
        have h1 : f ((k : GL (Fin n) ℝ) * g) =
            ENNReal.ofReal (modCharR n b0) * f (ort ((k : GL (Fin n) ℝ) * g)) := by
          conv_lhs => rw [split_real ((k : GL (Fin n) ℝ) * g)]
          exact hfb _ b0.2 _
        rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmod_pos.le),
          inv_mul_cancel₀ hmod_pos.ne', ENNReal.ofReal_one, one_mul]
      have heq : (fun b : Bsub n => H (((b : GL (Fin n) ℝ) * k) * g)) =
          fun b : Bsub n => U.indicator 1 (b * b0) *
            (ENNReal.ofReal (modCharR n b0)⁻¹ * f ((k : GL (Fin n) ℝ) * g)) := by
        funext b
        simp only [H]
        rw [mul_assoc (b : GL (Fin n) ℝ), ort_mul_B b.2, hfk]
        congr 2
        exact Subtype.ext (tri_mul_B b.2 _)
      rw [heq, lintegral_mul_const (f := fun b : Bsub n => U.indicator 1 (b * b0)) _
        ((measurable_const.indicator hU_meas).comp (measurable_mul_const b0))]
      have hind : ∫⁻ b : Bsub n, U.indicator 1 (b * b0) ∂haarB n =
          ENNReal.ofReal (modCharR n b0) * haarB n U := by
        have hcomp : (fun b : Bsub n => U.indicator (1 : Bsub n → ℝ≥0∞) (b * b0)) =
            ((· * b0) ⁻¹' U).indicator 1 := by
          funext b
          by_cases hb : b * b0 ∈ U
          · rw [indicator_of_mem hb, indicator_of_mem (show b ∈ (· * b0) ⁻¹' U from hb)]; rfl
          · rw [indicator_of_notMem hb, indicator_of_notMem (show b ∉ (· * b0) ⁻¹' U from hb)]
        rw [hcomp, lintegral_indicator_one (hU_meas.preimage (measurable_mul_const b0)),
          ← Measure.map_apply (measurable_mul_const b0) hU_meas, map_mul_right_haarB b0,
          Measure.smul_apply, smul_eq_mul]
      rw [hind, mul_comm (ENNReal.ofReal (modCharR n b0)), mul_assoc, ← mul_assoc (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul hmod_pos.le, mul_inv_cancel₀ hmod_pos.ne', ENNReal.ofReal_one,
        one_mul]
    simp_rw [hinner]
    rw [lintegral_const_mul (f := fun y : Ksub n => f ((y : GL (Fin n) ℝ) * g)) _
      (hf.comp (continuous_subtype_val.mul continuous_const).measurable)]
  have hinv : ∫⁻ x, H (x * g) ∂haarR n = ∫⁻ x, H x ∂haarR n :=
    lintegral_mul_right_eq_self H g
  rw [hLHS, hRHS] at hinv
  have hcw_ne : (iwC (haarB n) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (iwC_ne_zero (haarB n))
  have hinv1 := (ENNReal.mul_right_inj hcw_ne ENNReal.coe_ne_top).mp hinv
  exact (ENNReal.mul_right_inj hU_pos hU_lt.ne).mp hinv1

theorem integral_iwasawa_inv_real {F : GL (Fin n) ℝ → ℝ} (hFc : Continuous F)
    (hFb : ∀ b ∈ Bsub n, ∀ x, F (b * x) = modCharR n b * F x) (g : GL (Fin n) ℝ) :
    ∫ k : Ksub n, F ((k : GL (Fin n) ℝ) * g) ∂haarK n = ∫ k : Ksub n, F k ∂haarK n := by
  have hint1 : Integrable (fun k : Ksub n => F ((k : GL (Fin n) ℝ) * g)) (haarK n) :=
    (hFc.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun k : Ksub n => F k) (haarK n) :=
    (hFc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint1,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint2]
  have hpos : ∫⁻ k : Ksub n, ENNReal.ofReal (F ((k : GL (Fin n) ℝ) * g)) ∂haarK n =
      ∫⁻ k : Ksub n, ENNReal.ofReal (F k) ∂haarK n :=
    lintegral_iwasawa_inv (f := fun x => ENNReal.ofReal (F x))
      (ENNReal.measurable_ofReal.comp hFc.measurable)
      (fun b hb x => by rw [hFb b hb x, ENNReal.ofReal_mul (modCharR_pos hb).le]) g
  have hneg : ∫⁻ k : Ksub n, ENNReal.ofReal (-F ((k : GL (Fin n) ℝ) * g)) ∂haarK n =
      ∫⁻ k : Ksub n, ENNReal.ofReal (-F k) ∂haarK n :=
    lintegral_iwasawa_inv (f := fun x => ENNReal.ofReal (-F x))
      (ENNReal.measurable_ofReal.comp hFc.neg.measurable)
      (fun b hb x => by
        rw [hFb b hb x, ← mul_neg, ENNReal.ofReal_mul (modCharR_pos hb).le]) g
  rw [hpos, hneg]

theorem integral_iwasawa_inv {F : GL (Fin n) ℝ → ℂ} (hFc : Continuous F)
    (hFb : ∀ b ∈ Bsub n, ∀ x, F (b * x) = (modCharR n b : ℂ) * F x) (g : GL (Fin n) ℝ) :
    ∫ k : Ksub n, F ((k : GL (Fin n) ℝ) * g) ∂haarK n = ∫ k : Ksub n, F k ∂haarK n := by
  have hint1 : Integrable (fun k : Ksub n => F ((k : GL (Fin n) ℝ) * g)) (haarK n) :=
    (hFc.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun k : Ksub n => F k) (haarK n) :=
    (hFc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · change RCLike.re (∫ k : Ksub n, F ((k : GL (Fin n) ℝ) * g) ∂haarK n) =
      RCLike.re (∫ k : Ksub n, F k ∂haarK n)
    rw [← integral_re hint1, ← integral_re hint2]
    exact integral_iwasawa_inv_real (Complex.continuous_re.comp hFc)
      (fun b hb x => by simp [hFb b hb x]) g
  · change RCLike.im (∫ k : Ksub n, F ((k : GL (Fin n) ℝ) * g) ∂haarK n) =
      RCLike.im (∫ k : Ksub n, F k ∂haarK n)
    rw [← integral_im hint1, ← integral_im hint2]
    exact integral_iwasawa_inv_real (Complex.continuous_im.comp hFc)
      (fun b hb x => by simp [hFb b hb x]) g

end Selberg.Induction.ArchModel
