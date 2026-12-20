module

public import SelbergOrthogonality.Automorphic.Cusp.CtInv

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace Selberg.Automorphic.Cusp

open Selberg

section Param

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [Fintype ι] in
theorem param_bound {F : Type} [NormedAddCommGroup F] {U : Set E} {G : E → (ι → ℝ) → F}
    (hG : ContinuousOn (fun p : E × (ι → ℝ) => G p.1 p.2) (U ×ˢ univ)) {M₀ : E} {r : ℝ}
    (hr : closedBall M₀ r ⊆ U) :
    ∃ C, ∀ M ∈ closedBall M₀ r, ∀ s : UnitAddTorus ι, ‖G M (liftT s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall M₀ r).prod (isCompact_box (ι := ι))).exists_bound_of_continuousOn
    (hG.mono (prod_mono hr (subset_univ _)))
  exact ⟨C, fun M hM s => hC (M, liftT s) ⟨hM, liftT_mem s⟩⟩

omit [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem param_cont_snd {F : Type} [NormedAddCommGroup F] {U : Set E} {G : E → (ι → ℝ) → F}
    (hG : ContinuousOn (fun p : E × (ι → ℝ) => G p.1 p.2) (U ×ˢ univ)) {M : E} (hM : M ∈ U) :
    Continuous (G M) :=
  hG.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hM, mem_univ x⟩

omit [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem param_cont_fst {F : Type} [NormedAddCommGroup F] {U : Set E} (hU : IsOpen U)
    {G : E → (ι → ℝ) → F} (hG : ContinuousOn (fun p : E × (ι → ℝ) => G p.1 p.2) (U ×ˢ univ))
    {M : E} (hM : M ∈ U) (x : ι → ℝ) : ContinuousAt (fun M => G M x) M := by
  have h : ContinuousAt (fun p : E × (ι → ℝ) => G p.1 p.2) (M, x) :=
    hG.continuousAt (prod_mem_nhds (hU.mem_nhds hM) univ_mem)
  exact h.comp (f := fun M : E => (M, x)) (continuous_id.prodMk continuous_const).continuousAt

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_closedBall_sub {U : Set E} (hU : IsOpen U) {M₀ : E} (hM₀ : M₀ ∈ U) :
    ∃ r > 0, closedBall M₀ r ⊆ U := by
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU M₀ hM₀
  exact ⟨r / 2, half_pos hr0, (closedBall_subset_ball (half_lt_self hr0)).trans hr⟩

theorem contDiffOn_param_nat (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {U : Set E}, IsOpen U → ∀ {G : E → (ι → ℝ) → F},
    ContDiffOn ℝ ∞ (fun p : E × (ι → ℝ) => G p.1 p.2) (U ×ˢ univ) →
    ContDiffOn ℝ n (fun M => ∫ s : UnitAddTorus ι, G M (liftT s)) U := by
  induction n with
  | zero =>
    intro F _ _ _ U hU G hG
    rw [Nat.cast_zero, contDiffOn_zero]
    intro M₀ hM₀
    obtain ⟨r, hr0, hcb⟩ := exists_closedBall_sub hU hM₀
    obtain ⟨C, hC⟩ := param_bound hG.continuousOn hcb
    refine (continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_).continuousWithinAt
    · filter_upwards [hU.mem_nhds hM₀] with M hM
      exact (param_cont_snd hG.continuousOn hM).comp_aestronglyMeasurable
        measurable_liftT.aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds M₀ hr0] with M hM
      exact ae_of_all _ fun s => hC M hM s
    · exact ae_of_all _ fun s => param_cont_fst hU hG.continuousOn hM₀ (liftT s)
  | succ n ih =>
    intro F _ _ _ U hU G hG
    set H : E × (ι → ℝ) → F := fun p => G p.1 p.2 with hHdef
    have hUo : IsOpen (U ×ˢ (univ : Set (ι → ℝ))) := hU.prod isOpen_univ
    have hHd : DifferentiableOn ℝ H (U ×ˢ univ) := hG.differentiableOn (by simp)
    have hH' : ContDiffOn ℝ ∞ (fderiv ℝ H) (U ×ˢ univ) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hUo).mp hG).2
    set G' : E → (ι → ℝ) → (E →L[ℝ] F) :=
      fun M x => (fderiv ℝ H (M, x)).comp (ContinuousLinearMap.inl ℝ E (ι → ℝ)) with hG'def
    have hG' : ContDiffOn ℝ ∞ (fun p : E × (ι → ℝ) => G' p.1 p.2) (U ×ˢ univ) :=
      hH'.clm_comp contDiffOn_const
    have hpartial : ∀ M ∈ U, ∀ x, HasFDerivAt (fun M => G M x) (G' M x) M := by
      intro M hM x
      have h1 : HasFDerivAt H (fderiv ℝ H (M, x)) (M, x) :=
        (hHd.differentiableAt (hUo.mem_nhds ⟨hM, mem_univ x⟩)).hasFDerivAt
      exact h1.comp M (hasFDerivAt_prodMk_left (𝕜 := ℝ) M x)
    have hI : ∀ M ∈ U, HasFDerivAt (fun M => ∫ s : UnitAddTorus ι, G M (liftT s))
        (∫ s : UnitAddTorus ι, G' M (liftT s)) M := by
      intro M₀ hM₀
      obtain ⟨r, hr0, hcb⟩ := exists_closedBall_sub hU hM₀
      obtain ⟨C, hC⟩ := param_bound hG'.continuousOn hcb
      obtain ⟨C₀, hC₀⟩ := param_bound hG.continuousOn hcb
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
        (closedBall_mem_nhds M₀ hr0) ?_ ?_ ?_ (ae_of_all _ fun s M hM => hC M hM s)
        (integrable_const C) (ae_of_all _ fun s M hM => hpartial M (hcb hM) (liftT s))
      · filter_upwards [hU.mem_nhds hM₀] with M hM
        exact (param_cont_snd hG.continuousOn hM).comp_aestronglyMeasurable
          measurable_liftT.aestronglyMeasurable
      · exact Integrable.of_bound ((param_cont_snd hG.continuousOn hM₀).comp_aestronglyMeasurable
          measurable_liftT.aestronglyMeasurable) C₀
          (ae_of_all _ fun s => hC₀ M₀ (mem_closedBall_self hr0.le) s)
      · exact (param_cont_snd hG'.continuousOn hM₀).comp_aestronglyMeasurable
          measurable_liftT.aestronglyMeasurable
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      ⟨fun M hM => (hI M hM).differentiableAt.differentiableWithinAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · exact (ih hU hG').congr fun M hM => (hI M hM).fderiv

theorem contDiffOn_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {G : E → (ι → ℝ) → F}
    (hG : ContDiffOn ℝ ∞ (fun p : E × (ι → ℝ) => G p.1 p.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun M => ∫ s : UnitAddTorus ι, G M (liftT s)) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_param_nat n hU hG

end Param

variable {n : ℕ}

theorem contDiff_unipMat_entry (a L : ℕ) (i k : Fin n) :
    ContDiff ℝ ∞ (fun x : Idx n → ℝ => unipMat a (scl L x) i k) := by
  by_cases hb : InBlk a i k
  · simp only [unipMat, nilp, scl, Matrix.add_apply, hb, ↓reduceIte]
    exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : Idx n => ℝ) (i, k)))
  · simp only [unipMat, nilp, Matrix.add_apply, hb, ↓reduceIte]
    exact contDiff_const

theorem contDiff_unipMul (a L : ℕ) :
    ContDiff ℝ ∞ (fun p : (Fin n → Fin n → ℝ) × (Idx n → ℝ) =>
      toPi (unipMat a (scl L p.2) * Matrix.of p.1)) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [toPi, Matrix.mul_apply, Matrix.of_apply]
  exact ContDiff.sum fun k _ => ((contDiff_unipMat_entry a L i k).comp contDiff_snd).mul
    ((contDiff_apply ℝ (fun _ : Fin n => ℝ) j).comp
      ((contDiff_apply ℝ (fun _ : Fin n => Fin n → ℝ) k).comp contDiff_fst))

theorem ct_realSmooth {a : ℕ} {φ : Fn n} (hφ : RealSmooth φ)
    (hper : ∀ h, ∃ L, 0 < L ∧ Per a φ h L) : RealSmooth (ct a φ) := by
  rw [realSmooth_iff]
  intro h
  obtain ⟨L, hL, hP⟩ := hper h
  set G : (Fin n → Fin n → ℝ) → (Idx n → ℝ) → ℂ :=
    fun M x => realFun φ h (toPi (unipMat a (scl L x) * Matrix.of M)) with hGdef
  have hG : ContDiffOn ℝ ∞ (fun p : (Fin n → Fin n → ℝ) × (Idx n → ℝ) => G p.1 p.2)
      (unitSet n ×ˢ univ) := by
    refine (realSmooth_iff.mp hφ h).comp (contDiff_unipMul a L).contDiffOn ?_
    rintro ⟨M, x⟩ ⟨hM, -⟩
    show IsUnit (Matrix.of (toPi (unipMat a (scl L x) * Matrix.of M)))
    exact (unip a (scl L x)).isUnit.mul hM
  refine (contDiffOn_param isOpen_unitSet hG).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  have e1 : realFun (ct a φ) h M = ct a φ (hM'.unit, h) := by
    unfold realFun
    rw [dite_eq_left hM']
  rw [e1, ct_eq (hφ.continuous h) hL hP]
  unfold ctAux torusAvg
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [fiber, hGdef]
  rw [← realFun_toPi φ h (unip a (scl L (liftT s)) * hM'.unit)]
  congr 2

end Selberg.Automorphic.Cusp
