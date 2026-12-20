module

public import SelbergDefinitions.Automorphic.Measure.Iwasawa
public import SelbergOrthogonality.Automorphic.Measure.GLReal
public import SelbergOrthogonality.Automorphic.Reduce.Siegel
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

theorem upper_mul_diag {M N : Mat n} (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular)
    (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · simp

theorem eq_one_of_mem_B_K {g : GL (Fin n) ℝ} (hB : g ∈ Bsub n) (hK : g ∈ Ksub n) : g = 1 := by
  have hinvB := (Bsub n).inv_mem hB
  have ht : ((g⁻¹ : GL (Fin n) ℝ) : Mat n) = (g : Mat n)ᵀ := by
    rw [Matrix.coe_units_inv]
    exact Matrix.inv_eq_left_inv hK
  have hdiag : ∀ i j, i ≠ j → (g : Mat n) i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have := hinvB.1 h
      rwa [ht, transpose_apply] at this
    · exact hB.1 h
  refine Units.ext ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    have h1 := congrFun (congrFun (show (g : Mat n)ᵀ * g = 1 from hK) i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hk => by rw [transpose_apply, hdiag k i hk, zero_mul]) (by simp),
      transpose_apply, one_apply_eq] at h1
    have hp := hB.2 i
    rw [Units.val_one, one_apply_eq]
    nlinarith
  · rw [hdiag i j hij, Units.val_one, one_apply_ne hij]

theorem exists_udu_of_pd : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ), PD S →
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), (∀ i, U i i = 1) ∧
      (∀ i j, j < i → U i j = 0) ∧ (∀ i, 0 < d i) ∧ S = U * diagonal d * Uᵀ
  | 0, S, _ => ⟨1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by ext i; exact i.elim0⟩
  | n + 1, S, hS => by
    obtain ⟨U', d', hU1, hU0, hd0, hSeq⟩ := exists_udu_of_pd n (schur S) hS.schur
    set c := S (Fin.last n) (Fin.last n) with hc
    have hc0 : 0 < c := hS.diag_pos _
    let col : Fin n → ℝ := fun i => S i.castSucc (Fin.last n) / c
    let d : Fin (n + 1) → ℝ := fun k => Fin.lastCases (motive := fun _ => ℝ) c d' k
    refine ⟨blk U' col, d, fun i => ?_, fun i j hij => ?_, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [hU1]
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => simp
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last i).le)
        | cast j => simpa using hU0 i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    · induction i using Fin.lastCases with
      | last => simpa [d] using hc0
      | cast i => simpa [d] using hd0 i
    · have e2 : ∀ k : Fin n, diagonal d k.castSucc (Fin.last n) = 0 := fun k => by
        simp [Fin.castSucc_ne_last]
      have e3 : ∀ l : Fin n, diagonal d (Fin.last n) l.castSucc = 0 := fun l => by
        simp [(Fin.castSucc_ne_last l).symm]
      have e4 : diagonal d (Fin.last n) (Fin.last n) = c := by simp [d]
      ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rw [conj_blk_last_last, e4]
        | cast j =>
          rw [conj_blk_last_cs]
          simp only [e3, zero_mul, Finset.sum_const_zero, zero_add, e4, col]
          rw [hS.symm_apply j.castSucc (Fin.last n)]
          field_simp
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [conj_blk_cs_last]
          simp only [e2, mul_zero, Finset.sum_const_zero, zero_add, e4, col]
          field_simp
        | cast j =>
          rw [conj_blk_cs_cs]
          have e1 : ∑ k, ∑ l, U' i k * diagonal d k.castSucc l.castSucc * U' j l =
              schur S i j := by
            rw [hSeq, conj_apply]
            simp [d, diagonal_apply]
          simp only [e2, e3, e4, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, e1]
          simp only [schur, col]
          rw [← hc, hS.symm_apply j.castSucc (Fin.last n)]
          field_simp
          ring

theorem exists_iwasawa (g : GL (Fin n) ℝ) : ∃ b ∈ Bsub n, ∃ k ∈ Ksub n, g = b * k := by
  obtain ⟨U, d, h1, h0, hd, heq⟩ := exists_udu_of_pd n _ (pd_mul_transpose g)
  set A := U * diagonal (fun i => √(d i)) with hAdef
  have hUu : U.IsUpperTriangular := fun i j hij => h0 i j hij
  have hdetU : U.det = 1 := by
    rw [det_of_isUpperTriangular hUu]
    simp [h1]
  have hA : IsUnit A.det := by
    rw [hAdef, det_mul, hdetU, det_diagonal, one_mul]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hd i)).ne').isUnit
  have hAA : A * Aᵀ = (g : Mat n) * (g : Mat n)ᵀ := by
    rw [heq, hAdef, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 3
    funext i
    exact Real.mul_self_sqrt (hd i).le
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  let b : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det A).mpr hA).unit
  have hb : (b : Mat n) = A := rfl
  have hAu : A.IsUpperTriangular := hUu.mul (blockTriangular_diagonal _)
  have hbB : b ∈ Bsub n := by
    refine ⟨hb ▸ hAu, fun i => ?_⟩
    rw [hb, hAdef, upper_mul_diag hUu (blockTriangular_diagonal _), h1, diagonal_apply_eq, one_mul]
    exact Real.sqrt_pos.mpr (hd i)
  refine ⟨b, hbB, b⁻¹ * g, ?_, by group⟩
  show ((b⁻¹ * g : GL (Fin n) ℝ) : Mat n)ᵀ * ((b⁻¹ * g : GL (Fin n) ℝ) : Mat n) = 1
  rw [Units.val_mul, Matrix.coe_units_inv, hb]
  refine mul_eq_one_comm.mp ?_
  calc A⁻¹ * (g : Mat n) * (A⁻¹ * (g : Mat n))ᵀ =
      A⁻¹ * ((g : Mat n) * (g : Mat n)ᵀ) * (A⁻¹)ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * Aᵀ) * (Aᵀ)⁻¹ := by rw [hAA, transpose_nonsing_inv]
    _ = 1 := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul, mul_nonsing_inv _ hAt]

instance polishSpace_GL : PolishSpace (GL (Fin n) ℝ) := by
  have h := isOpenEmbedding_ev (n := n)
  have : PolishSpace (range (ev (n := n))) := h.isOpen_range.polishSpace
  exact h.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

theorem continuous_entry (i j : Fin n) : Continuous fun g : GL (Fin n) ℝ => (g : Mat n) i j :=
  Units.continuous_val.matrix_elem i j

theorem isClosed_Bsub : IsClosed (Bsub n : Set (GL (Fin n) ℝ)) := by
  have e : (Bsub n : Set (GL (Fin n) ℝ)) =
      {g : GL (Fin n) ℝ | ∀ i j, j < i → (g : Mat n) i j = 0} ∩
        {g : GL (Fin n) ℝ | ∀ i, 0 ≤ (g : Mat n) i i} := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j h => h1 h, fun i => (h2 i).le⟩
    · rintro ⟨h1, h2⟩
      have hu : (g : Mat n).IsUpperTriangular := fun i j h => h1 i j h
      refine ⟨hu, fun i => lt_of_le_of_ne (h2 i) (Ne.symm ?_)⟩
      have hdet := (Matrix.isUnits_det_units g).ne_zero
      rw [det_of_isUpperTriangular hu] at hdet
      exact Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ _)
  rw [e]
  refine IsClosed.inter ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_entry i j) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_entry i i)

theorem isCompact_Ksub : IsCompact (Ksub n : Set (GL (Fin n) ℝ)) :=
  isCompact_iff_compactSpace.mpr (compactSpace_Ksub (n := n))

instance polishSpace_Bsub : PolishSpace (Bsub n) := isClosed_Bsub.polishSpace

instance locallyCompactSpace_Bsub : LocallyCompactSpace (Bsub n) :=
  isClosed_Bsub.isClosedEmbedding_subtypeVal.locallyCompactSpace

instance polishSpace_Ksub : PolishSpace (Ksub n) :=
  isCompact_Ksub.isClosed.polishSpace

instance isHaarMeasure_haarK : IsHaarMeasure (haarK n) := isHaarMeasure_haarMeasure _

theorem haarK_univ : haarK n univ = 1 := haarMeasure_self (K₀ := ⊤)

instance isProbabilityMeasure_haarK : IsProbabilityMeasure (haarK n) := ⟨haarK_univ⟩

instance isMulRightInvariant_haarK : IsMulRightInvariant (haarK n) := by
  refine ⟨fun k => ?_⟩
  have h := map_right_mul_eq_modularCharacterFun_smul (haarK n) k
  have h1 : modularCharacterFun k = 1 := by
    have hu := congrArg (fun μ : Measure (Ksub n) => μ univ) h
    simp only [Measure.smul_apply, haarK_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    rw [map_apply (measurable_mul_const k) MeasurableSet.univ, preimage_univ, haarK_univ] at hu
    exact_mod_cast hu.symm
  rw [h, h1, one_smul]

instance isInvInvariant_haarK : IsInvInvariant (haarK n) := by
  refine ⟨?_⟩
  have h := isMulInvariant_eq_smul_of_compactSpace (haarK n).inv (haarK n)
  have h1 : haarScalarFactor (haarK n).inv (haarK n) = 1 := by
    have hu := congrArg (fun μ : Measure (Ksub n) => μ univ) h
    simp only [Measure.smul_apply, haarK_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      Measure.inv_apply, inv_univ] at hu
    exact_mod_cast hu.symm
  rw [h1, one_smul] at h
  exact h

def iwMap (n : ℕ) : Bsub n × Ksub n → GL (Fin n) ℝ := fun p =>
  (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)⁻¹

theorem continuous_iwMap : Continuous (iwMap n) :=
  (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd).inv

theorem iwMap_injective : Function.Injective (iwMap n) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  simp only [iwMap] at h
  have h1 : (b' : GL (Fin n) ℝ)⁻¹ * b = (k' : GL (Fin n) ℝ)⁻¹ * k := by
    calc (b' : GL (Fin n) ℝ)⁻¹ * b = (b' : GL (Fin n) ℝ)⁻¹ * (b * (k : GL (Fin n) ℝ)⁻¹) * k := by
          group
      _ = (b' : GL (Fin n) ℝ)⁻¹ * (b' * (k' : GL (Fin n) ℝ)⁻¹) * k := by rw [h]
      _ = (k' : GL (Fin n) ℝ)⁻¹ * k := by group
  have hB : (b' : GL (Fin n) ℝ)⁻¹ * b ∈ Bsub n := mul_mem (inv_mem b'.2) b.2
  have hK : (b' : GL (Fin n) ℝ)⁻¹ * b ∈ Ksub n := h1 ▸ mul_mem (inv_mem k'.2) k.2
  have e := eq_one_of_mem_B_K hB hK
  rw [e, eq_comm, inv_mul_eq_one] at h1
  rw [inv_mul_eq_one] at e
  rw [Subtype.ext e.symm, Subtype.ext h1.symm]

theorem iwMap_surjective : Function.Surjective (iwMap n) := by
  intro g
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa g
  exact ⟨(⟨b, hb⟩, ⟨k⁻¹, inv_mem hk⟩), by simp [iwMap]⟩

theorem iwMap_mul (p q : Bsub n × Ksub n) :
    iwMap n (p * q) = (p.1 : GL (Fin n) ℝ) * (iwMap n q * (p.2 : GL (Fin n) ℝ)⁻¹) := by
  simp only [iwMap, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
  group

theorem measurableEmbedding_iwMap : MeasurableEmbedding (iwMap n) :=
  continuous_iwMap.measurableEmbedding iwMap_injective

def iwNu (n : ℕ) : Measure (Bsub n × Ksub n) := (haarR n).comap (iwMap n)

theorem map_iwNu : (iwNu n).map (iwMap n) = haarR n := by
  rw [iwNu, measurableEmbedding_iwMap.map_comap, iwMap_surjective.range_eq, restrict_univ]

instance isMulLeftInvariant_iwNu : IsMulLeftInvariant (iwNu n) := by
  refine ⟨fun p => ?_⟩
  ext E hE
  rw [map_apply (measurable_const_mul p) hE, iwNu, measurableEmbedding_iwMap.comap_apply,
    measurableEmbedding_iwMap.comap_apply]
  have e : iwMap n '' ((fun q => p * q) ⁻¹' E) =
      (fun g => (p.1 : GL (Fin n) ℝ) * (g * (p.2 : GL (Fin n) ℝ)⁻¹)) ⁻¹' (iwMap n '' E) := by
    ext g
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨p * q, hq, iwMap_mul p q⟩
    · rintro ⟨q', hq', hg⟩
      obtain ⟨q, rfl⟩ := iwMap_surjective g
      refine ⟨q, ?_, rfl⟩
      have : iwMap n (p * q) = iwMap n q' := by rw [iwMap_mul, hg]
      show p * q ∈ E
      rwa [iwMap_injective this]
  rw [e]
  exact (measure_preimage_mul_right (haarR n) (p.2 : GL (Fin n) ℝ)⁻¹
    ((fun g => (p.1 : GL (Fin n) ℝ) * g) ⁻¹' (iwMap n '' E))).trans
    (measure_preimage_mul (haarR n) _ _)

instance isFiniteMeasureOnCompacts_iwNu : IsFiniteMeasureOnCompacts (iwNu n) := by
  refine ⟨fun C hC => ?_⟩
  rw [iwNu, measurableEmbedding_iwMap.comap_apply]
  exact (hC.image continuous_iwMap).measure_lt_top

def iwC (μB : Measure (Bsub n)) [IsHaarMeasure μB] : NNReal := haarScalarFactor (iwNu n) (μB.prod (haarK n))

theorem iwNu_eq (μB : Measure (Bsub n)) [IsHaarMeasure μB] :
    iwNu n = iwC μB • μB.prod (haarK n) :=
  isMulLeftInvariant_eq_smul _ _

theorem iwC_ne_zero (μB : Measure (Bsub n)) [IsHaarMeasure μB] : iwC μB ≠ 0 := by
  intro h0
  have h := iwNu_eq μB
  rw [h0, zero_smul] at h
  have : haarR n univ = 0 := by
    rw [← map_iwNu, map_apply continuous_iwMap.measurable MeasurableSet.univ, preimage_univ, h,
      Measure.coe_zero, Pi.zero_apply]
  exact (isOpen_univ.measure_pos (haarR n) univ_nonempty).ne' this

def bkMul (n : ℕ) : Bsub n × Ksub n → GL (Fin n) ℝ := fun p => (p.1 : GL (Fin n) ℝ) * p.2

theorem continuous_bkMul : Continuous (bkMul n) :=
  (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

theorem haarR_eq_map (μB : Measure (Bsub n)) [IsHaarMeasure μB] :
    haarR n = iwC μB • (μB.prod (haarK n)).map (bkMul n) := by
  have hinv : (μB.prod (haarK n)).map (Prod.map id (fun k : Ksub n => k⁻¹)) = μB.prod (haarK n) := by
    rw [← map_prod_map _ _ measurable_id measurable_inv, Measure.map_id,
      show (haarK n).map (fun k : Ksub n => k⁻¹) = (haarK n).inv from rfl, Measure.inv_eq_self]
  have hcomp : iwMap n = bkMul n ∘ Prod.map id (fun k : Ksub n => k⁻¹) := by
    funext p
    simp [iwMap, bkMul]
  rw [← map_iwNu, iwNu_eq μB, Measure.map_smul, hcomp, ← Measure.map_map continuous_bkMul.measurable
    (measurable_id.prodMap measurable_inv), hinv]
  exact continuous_iwMap.measurable.aemeasurable

theorem lintegral_iwasawa (μB : Measure (Bsub n)) [IsHaarMeasure μB] {f : GL (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR n = (iwC μB : ℝ≥0∞) * ∫⁻ b, ∫⁻ k, f ((b : GL (Fin n) ℝ) * k) ∂haarK n ∂μB := by
  conv_lhs => rw [haarR_eq_map μB]
  rw [lintegral_smul_measure, lintegral_map hf continuous_bkMul.measurable,
    lintegral_prod (fun a => f (bkMul n a)) (hf.comp continuous_bkMul.measurable).aemeasurable]
  rfl

end Selberg.Automorphic.Measure
