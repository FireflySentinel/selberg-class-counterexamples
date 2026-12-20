module

public import SelbergOrthogonality.Induction.ArchIndGK
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff

namespace Selberg.Induction.ArchIndKFiniteDensity

universe u

private theorem eventually_uniform_norm_sub {H E X : Type*}
    [TopologicalSpace H] [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    {s : Set H} {f : H → X → E}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Set.univ))
    {x : H} (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[s] x, ∀ z, ‖f y z - f x z‖ < ε := by
  let g : s × X → E := fun p => f p.1 p.2 - f x p.2
  have hc : Continuous g := by
    apply Continuous.sub
    · exact hf.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
        fun p => ⟨p.1.property, Set.mem_univ _⟩
    · exact hf.comp_continuous (continuous_const.prodMk continuous_snd)
        fun _ => ⟨hx, Set.mem_univ _⟩
  let U : Set (s × X) := {p | ‖g p‖ < ε}
  have hU : IsOpen U := isOpen_lt hc.norm continuous_const
  have hsub : ({(⟨x, hx⟩ : s)} : Set s) ×ˢ (Set.univ : Set X) ⊆ U := by
    rintro ⟨y, z⟩ ⟨hy, _⟩
    have he : y = ⟨x, hx⟩ := Set.mem_singleton_iff.mp hy
    subst y
    simpa [U, g] using hε
  obtain ⟨V, W, hV, _, hxV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hsub
  rw [nhdsWithin_eq_map_subtype_coe hx]
  change ∀ᶠ y : s in 𝓝 ⟨x, hx⟩, ∀ z : X, ‖f y z - f x z‖ < ε
  filter_upwards [hV.mem_nhds (hxV rfl)] with y hy
  intro z
  exact hVW (show (y, z) ∈ V ×ˢ W from ⟨hy, hW (Set.mem_univ z)⟩)

private theorem integrable_compact_section {H E X : Type*}
    [TopologicalSpace H] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
    {s : Set H} {f : H → X → E}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Set.univ)) {x : H} (hx : x ∈ s) :
    Integrable (f x) μ := by
  have hc : Continuous (f x) := hf.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨hx, Set.mem_univ _⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hasFDerivWithinAt_integral_compact {H E X : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set H} {f : H → X → E} {D : H → X → H →L[ℝ] E}
    (hlocal : ∀ x ∈ s, ∃ r > 0, Convex ℝ (s ∩ Metric.ball x r))
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hD : ContinuousOn (Function.uncurry D) (s ×ˢ Set.univ))
    (hderiv : ∀ x ∈ s, ∀ z, HasFDerivWithinAt (fun y => f y z) (D x z) s x)
    {x : H} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∫ z, f y z ∂μ) (∫ z, D x z ∂μ) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hconv⟩ := hlocal x hx
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_uniform_norm_sub hD hx hε)
  let T := s ∩ Metric.ball x (min r δ)
  have hT : T ∈ 𝓝[s] x := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hr hδ)))
  have hxT : x ∈ T := ⟨hx, Metric.mem_ball_self (lt_min hr hδ)⟩
  have hcT : Convex ℝ T := by
    change Convex ℝ (s ∩ Metric.ball x (min r δ))
    have hb : Metric.ball x (min r δ) = Metric.ball x r ∩ Metric.ball x δ := by
      ext w; simp [Metric.mem_ball, lt_min_iff]
    rw [hb, ← Set.inter_assoc]
    exact hconv.inter (convex_ball _ _)
  filter_upwards [hT] with y hy
  have hdy : Integrable (D x) μ := integrable_compact_section hD hx
  have hmap := (ContinuousLinearMap.apply ℝ E (y - x)).integral_comp_comm hdy
  have hfsub : Integrable (fun z => f y z - f x z) μ :=
    (integrable_compact_section (μ := μ) hf hy.1).sub (integrable_compact_section hf hx)
  have hdsub : Integrable (fun z => D x z (y - x)) μ :=
    (ContinuousLinearMap.apply ℝ E (y - x)).integrable_comp hdy
  change ‖(∫ z, f y z ∂μ) - (∫ z, f x z ∂μ) - (∫ z, D x z ∂μ) (y - x)‖ ≤
    ε * ‖y - x‖
  change (∫ z, D x z (y - x) ∂μ) = (∫ z, D x z ∂μ) (y - x) at hmap
  rw [← hmap, ← integral_sub (integrable_compact_section hf hy.1)
    (integrable_compact_section hf hx), ← integral_sub hfsub hdsub]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (C := ε * ‖y - x‖)
      (Eventually.of_forall fun z => hcT.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun y => f y z) (f' := fun y => D y z) (φ := D x z)
        (fun w hw => (hderiv w hw.1 z).mono Set.inter_subset_left)
        (fun w hw => (hδsmall ⟨Metric.ball_subset_ball (min_le_right r δ) hw.2, hw.1⟩ z).le) hxT hy))

private def partialFDeriv {H J E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set H) (t : Set J) (f : H × J → E) (q : H × J) : H →L[ℝ] E :=
  (fderivWithin ℝ f (s ×ˢ t) q).comp (ContinuousLinearMap.inl ℝ H J)

private theorem contDiffOn_partialFDeriv {H J E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set H} {t : Set J} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    {f : H × J → E} (hf : ContDiffOn ℝ ∞ f (s ×ˢ t)) :
    ContDiffOn ℝ ∞ (partialFDeriv s t f) (s ×ˢ t) := by
  let L : (H × J →L[ℝ] E) →L[ℝ] H →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ H (H × J) E).flip (ContinuousLinearMap.inl ℝ H J)
  have hL : ContDiff ℝ ∞ L := L.contDiff
  exact hL.comp_contDiffOn (hf.fderivWithin (hs.prod ht) (by simp))

private theorem hasFDerivWithinAt_partialFDeriv {H J E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set H} {t : Set J} {f : H × J → E}
    (hf : ContDiffOn ℝ ∞ f (s ×ˢ t)) {y : H} (hy : y ∈ s) {b : J} (hb : b ∈ t) :
    HasFDerivWithinAt (fun w => f (w, b)) (partialFDeriv s t f (y, b)) s y := by
  exact ((hf.differentiableOn (by simp) (y, b) ⟨hy, hb⟩).hasFDerivWithinAt).comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const b y)).hasFDerivWithinAt
    (show MapsTo (fun w => (w, b)) s (s ×ˢ t) from fun _ hw => ⟨hw, hb⟩)

private theorem hasFDerivWithinAt_integral_partialFDeriv {H J E X : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set H} {t : Set J} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hlocal : ∀ x ∈ s, ∃ r > 0, Convex ℝ (s ∩ Metric.ball x r))
    {p : X → J} (hp : Continuous p) (hpt : ∀ z, p z ∈ t)
    {f : H × J → E} (hf : ContDiffOn ℝ ∞ f (s ×ˢ t)) {x : H} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∫ z, f (y, p z) ∂μ)
      (∫ z, partialFDeriv s t f (x, p z) ∂μ) s x := by
  have hmap : MapsTo (fun q : H × X => (q.1, p q.2)) (s ×ˢ Set.univ) (s ×ˢ t) :=
    fun q hq => ⟨hq.1, hpt q.2⟩
  have hc : ContinuousOn (fun q : H × X => (q.1, p q.2)) (s ×ˢ Set.univ) :=
    (continuous_fst.prodMk (hp.comp continuous_snd)).continuousOn
  refine hasFDerivWithinAt_integral_compact (μ := μ)
    (f := fun y z => f (y, p z)) (D := fun y z => partialFDeriv s t f (y, p z))
    hlocal (hf.continuousOn.comp hc hmap)
    ((contDiffOn_partialFDeriv hs ht hf).continuousOn.comp hc hmap) (fun y hy z => ?_) hx
  exact hasFDerivWithinAt_partialFDeriv hf hy (hpt z)

private theorem contDiffOn_integral_compact {H J E : Type u} {X : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set H} {t : Set J} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hlocal : ∀ x ∈ s, ∃ r > 0, Convex ℝ (s ∩ Metric.ball x r))
    {p : X → J} (hp : Continuous p) (hpt : ∀ z, p z ∈ t)
    {f : H × J → E} (hf : ContDiffOn ℝ ∞ f (s ×ˢ t)) :
    ContDiffOn ℝ ∞ (fun x => ∫ z, f (x, p z) ∂μ) s := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivWithinAt_integral_partialFDeriv (μ := μ)
      hs ht hlocal hp hpt hf hx).continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hs]
    have hFD := fun x hx => hasFDerivWithinAt_integral_partialFDeriv (μ := μ)
      hs ht hlocal hp hpt hf (x := x) hx
    refine ⟨fun x hx => (hFD x hx).differentiableWithinAt, by simp, ?_⟩
    have hD := ih (f := partialFDeriv s t f) (contDiffOn_partialFDeriv hs ht hf)
    exact hD.congr fun x hx => (hFD x hx).fderivWithin (hs x hx)

open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchInduced Selberg.Induction.ArchIndGK
open Selberg.Induction.ArchKFinite Selberg.Induction.ArchModel
open scoped ComplexConjugate

private theorem locallyConvex_prod_open {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {U : Set H} {C : Set J}
    (hU : IsOpen U) (hC : Convex ℝ C) (x : H × J) (hx : x ∈ U ×ˢ C) :
    ∃ r > 0, Convex ℝ ((U ×ˢ C) ∩ Metric.ball x r) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage continuous_fst).mem_nhds hx.1)
  refine ⟨r, hr, ?_⟩
  have heq : (U ×ˢ C) ∩ Metric.ball x r = (Set.univ ×ˢ C) ∩ Metric.ball x r := by
    ext p
    exact ⟨fun hp => ⟨⟨Set.mem_univ _, hp.1.2⟩, hp.2⟩,
      fun hp => ⟨⟨hball hp.2, hp.1.2⟩, hp.2⟩⟩
  rw [heq]
  exact (convex_univ.prod hC).inter (convex_ball _ _)

section InducedConvolution

variable {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}

private abbrev Aux (n : ℕ) := MatFun n × ℂ

private abbrev auxSet (n : ℕ) : Set (Aux n) := unitSet n ×ˢ Set.univ

private abbrev indSet (n : ℕ) (A : List WeilBlock) : Set (MatFun n × PolyVar A) :=
  unitSet n ×ˢ Metric.closedBall 0 1

private def auxMap (Φ : Ksub n → ℂ) (k : Ksub n) : Aux n :=
  (toMat (k.1 : MatG n), Φ k)

private theorem continuous_auxMap {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) :
    Continuous (auxMap Φ) :=
  (continuous_pi fun i => continuous_pi fun j => (continuous_entry i j).comp continuous_subtype_val)
    |>.prodMk hΦ

private theorem auxMap_mem (Φ : Ksub n → ℂ) (k : Ksub n) :
    auxMap Φ k ∈ auxSet n := ⟨toMat_mem k.1, Set.mem_univ _⟩

private def indIntegrand (f : IndSmooth n A hdim) (s : SignChoice A)
    (q : (MatFun n × PolyVar A) × Aux n) : ℂ :=
  q.2.2 * extInd A f s (toMat (Matrix.of q.1.1 * Matrix.of q.2.1), q.1.2)

private theorem contDiffOn_indIntegrand (f : IndSmooth n A hdim) (s : SignChoice A) :
    ContDiffOn ℝ ∞ (indIntegrand f s) (indSet n A ×ˢ auxSet n) := by
  let T : (MatFun n × PolyVar A) × Aux n → MatFun n × PolyVar A :=
    fun q => (toMat (Matrix.of q.1.1 * Matrix.of q.2.1), q.1.2)
  have h₁ : ∀ i j : Fin n, ContDiff ℝ ∞ (fun q : (MatFun n × PolyVar A) × Aux n => q.1.1 i j) :=
    fun i j => (contDiff_apply_apply ℝ (E := ℝ) i j).comp
      (contDiff_fst.comp contDiff_fst)
  have h₂ : ∀ i j : Fin n, ContDiff ℝ ∞ (fun q : (MatFun n × PolyVar A) × Aux n => q.2.1 i j) :=
    fun i j => (contDiff_apply_apply ℝ (E := ℝ) i j).comp
      (contDiff_fst.comp contDiff_snd)
  have hT : ContDiff ℝ ∞ T := by
    apply ContDiff.prodMk _ (contDiff_snd.comp contDiff_fst)
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro j
    change ContDiff ℝ ∞ (fun q : (MatFun n × PolyVar A) × Aux n =>
      ∑ k : Fin n, q.1.1 i k * q.2.1 k j)
    exact ContDiff.sum fun k _ => (h₁ i k).mul (h₂ k j)
  have hmap : MapsTo T (indSet n A ×ˢ auxSet n) (indSet n A) := by
    intro q hq
    exact ⟨(show IsUnit (Matrix.of q.1.1) from hq.1.1).mul
      (show IsUnit (Matrix.of q.2.1) from hq.2.1), hq.1.2⟩
  exact (contDiff_snd.comp contDiff_snd).contDiffOn.mul
    ((f.smooth s).comp hT.contDiffOn hmap)

private theorem indIntegrand_auxMap (f : IndSmooth n A hdim) (s : SignChoice A)
    (Φ : Ksub n → ℂ) (g : GL (Fin n) ℝ) (w : PolyVar A) (k : Ksub n) :
    indIntegrand f s ((toMat (g : MatG n), w), auxMap Φ k) = Φ k * (f (g * k.1)).toFun s w := by
  change Φ k * extInd A f s (toMat ((g * k.1 : GL (Fin n) ℝ) : MatG n), w) = _
  rw [extInd_toMat]

private theorem contDiffOn_indAverage (f : IndSmooth n A hdim) (s : SignChoice A)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) :
    ContDiffOn ℝ ∞ (fun q : MatFun n × PolyVar A =>
      ∫ k : Ksub n, indIntegrand f s (q, auxMap Φ k) ∂haarK n) (indSet n A) :=
  contDiffOn_integral_compact (uniqueDiffOn_unitSet_prod_closedBall n A)
    ((isOpen_unitSet (n := n)).uniqueDiffOn.prod uniqueDiffOn_univ)
    (locallyConvex_prod_open isOpen_unitSet (convex_closedBall _ _))
    (continuous_auxMap hΦ) (auxMap_mem Φ) (contDiffOn_indIntegrand f s)

private theorem differentiableOn_indAverage (f : IndSmooth n A hdim) (s : SignChoice A)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) (g : GL (Fin n) ℝ) :
    DifferentiableOn ℂ (fun w : PolyVar A =>
      ∫ k : Ksub n, Φ k * (f (g * k.1)).toFun s w ∂haarK n) (Metric.ball 0 1) := by
  let B := Metric.ball (0 : PolyVar A) 1
  let F : PolyVar A × Aux n → ℂ := fun q => indIntegrand f s ((toMat (g : MatG n), q.1), q.2)
  have hF : ContDiffOn ℝ ∞ F (B ×ˢ auxSet n) :=
    (contDiffOn_indIntegrand f s).comp
      (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun _ hq => ⟨⟨toMat_mem g, Metric.ball_subset_closedBall hq.1⟩, hq.2⟩)
  intro w hw
  have hwB : w ∈ B := hw
  have hFD := hasFDerivWithinAt_integral_partialFDeriv (μ := haarK n)
    Metric.isOpen_ball.uniqueDiffOn ((isOpen_unitSet (n := n)).uniqueDiffOn.prod uniqueDiffOn_univ)
    (fun x _ => ⟨1, zero_lt_one, (convex_ball _ _).inter (convex_ball x 1)⟩)
    (continuous_auxMap hΦ) (auxMap_mem Φ) hF hwB
  have hReal := hFD.hasFDerivAt (Metric.isOpen_ball.mem_nhds hwB)
  have hInt : Integrable (fun k => partialFDeriv B (auxSet n) F (w, auxMap Φ k)) (haarK n) := by
    apply integrable_compact_section (s := B) (x := w) _ hwB
    exact (contDiffOn_partialFDeriv Metric.isOpen_ball.uniqueDiffOn
      ((isOpen_unitSet (n := n)).uniqueDiffOn.prod uniqueDiffOn_univ) hF).continuousOn.comp
      ((continuous_fst.prodMk ((continuous_auxMap hΦ).comp continuous_snd)).continuousOn)
      (fun _ hq => ⟨hq.1, auxMap_mem Φ _⟩)
  have hComplex : DifferentiableAt ℂ (fun y => ∫ k : Ksub n, F (y, auxMap Φ k) ∂haarK n) w := by
    apply differentiableAt_complex_of_real_linear hReal
    intro v
    have happ (b : PolyVar A) :
        (∫ k : Ksub n, partialFDeriv B (auxSet n) F (w, auxMap Φ k) ∂haarK n) b =
          ∫ k : Ksub n, partialFDeriv B (auxSet n) F (w, auxMap Φ k) b ∂haarK n :=
      ((ContinuousLinearMap.apply ℝ ℂ b).integral_comp_comm hInt).symm
    rw [happ, happ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have heq : (fun y => F (y, auxMap Φ k)) = fun y => Φ k * (f (g * k.1)).toFun s y :=
      funext fun y => indIntegrand_auxMap f s Φ g y k
    have hhol : DifferentiableAt ℂ (fun y => F (y, auxMap Φ k)) w := by
      rw [heq]
      exact ((f (g * k.1)).holo s w hwB).differentiableAt
        (Metric.isOpen_ball.mem_nhds hwB) |>.const_mul _
    have he := ((hasFDerivWithinAt_partialFDeriv hF hwB (auxMap_mem Φ k)).hasFDerivAt
      (Metric.isOpen_ball.mem_nhds hwB)).unique (hhol.hasFDerivAt.restrictScalars ℝ)
    change partialFDeriv B (auxSet n) F (w, auxMap Φ k) (Complex.I • v) =
      Complex.I * partialFDeriv B (auxSet n) F (w, auxMap Φ k) v
    rw [he]
    exact (fderiv ℂ (fun y => F (y, auxMap Φ k)) w).map_smul Complex.I v
  have heq : (fun y => ∫ k : Ksub n, F (y, auxMap Φ k) ∂haarK n) =
      fun y => ∫ k : Ksub n, Φ k * (f (g * k.1)).toFun s y ∂haarK n := by
    funext y
    exact integral_congr_ae (Eventually.of_forall fun k => indIntegrand_auxMap f s Φ g y k)
  rw [heq] at hComplex
  exact hComplex.differentiableWithinAt

def averageLevi (f : IndSmooth n A hdim) {Φ : Ksub n → ℂ} (hΦ : Continuous Φ)
    (g : GL (Fin n) ℝ) : SmoothLevi A where
  toFun s w := ∫ k : Ksub n, Φ k * (f (g * k.1)).toFun s w ∂haarK n
  holo s := by exact differentiableOn_indAverage f s hΦ g
  smooth s := by
    refine ((contDiffOn_indAverage f s hΦ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hw => ⟨toMat_mem g, hw⟩)).congr ?_
    intro w _
    exact (integral_congr_ae (Eventually.of_forall fun k => indIntegrand_auxMap f s Φ g w k)).symm
  zero_out s w hw := by
    simp only [(f _).zero_out s w hw, mul_zero, integral_zero]

private theorem continuous_ind_eval (f : IndSmooth n A hdim) (s : SignChoice A)
    (g : GL (Fin n) ℝ) {w : PolyVar A} (hw : w ∈ Metric.closedBall (0 : PolyVar A) 1) :
    Continuous (fun k : Ksub n => (f (g * k.1)).toFun s w) := by
  have hc : Continuous (fun k : Ksub n => (toMat ((g * k.1 : GL (Fin n) ℝ) : MatG n), w)) :=
    ((continuous_pi fun i => continuous_pi fun j => continuous_entry i j).comp
      (continuous_const.mul continuous_subtype_val)).prodMk continuous_const
  refine ((f.smooth s).continuousOn.comp_continuous hc
    (fun k => ⟨toMat_mem (g * k.1), hw⟩)).congr ?_
  exact fun k => extInd_toMat A f s (g * k.1) w

def average (f : IndSmooth n A hdim) {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) :
    IndSmooth n A hdim where
  toFun := averageLevi f hΦ
  smooth s := by
    refine (contDiffOn_indAverage f s hΦ).congr ?_
    intro q hq
    have hU : IsUnit (Matrix.of q.1) := hq.1
    simp only [extInd, hU, ↓reduceDIte]
    apply integral_congr_ae
    exact Eventually.of_forall fun k => (indIntegrand_auxMap f s Φ hU.unit q.2 k).symm
  equiv p g := by
    apply SmoothLevi.ext
    intro s w hw
    have hwc := Metric.ball_subset_closedBall hw
    have hwle : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwc
    let M := leviProj (sum_blockDim hdim) p
    let w' : PolyVar A := fun i => diskMobB (s i) (posify2 (leviTwo M i)) (w i)
    let s' : SignChoice A := fun i => flip2 (leviTwo M i) (s i)
    let c : ℂ := (Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) * (oneChar A M *
      (∏ i : TwoIdx A, ((|matDet (leviTwo M i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
        epsSign2 (twoWeight A i) (leviTwo M i) *
        ((diskDenB (s i) (posify2 (leviTwo M i)) (w i)) ^ (twoWeight A i))⁻¹))
    have hMapply (v : SmoothLevi A) :
        (((Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) • sigmaM A M v) : SmoothLevi A).toFun s w = c * v.toFun s' w' := by
      change (Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) *
        (sigmaM A M v).toFun s w = _
      simp only [sigmaM, hwle, ↓reduceIte, c, s', w', mul_assoc]
    change (∫ k : Ksub n, Φ k * (f ((p.1 * g) * k.1)).toFun s w ∂haarK n) =
      (((Real.sqrt (modCharP (sum_blockDim hdim) p) : ℂ) •
        sigmaM A M (averageLevi f hΦ g)) : SmoothLevi A).toFun s w
    rw [hMapply]
    change (∫ k : Ksub n, Φ k * (f ((p.1 * g) * k.1)).toFun s w ∂haarK n) =
      c * ∫ k : Ksub n, Φ k * (f (g * k.1)).toFun s' w' ∂haarK n
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change Φ k * (f ((p.1 * g) * k.1)).toFun s w =
      c * (Φ k * (f (g * k.1)).toFun s' w')
    rw [mul_assoc p.1 g k.1, f.equiv p (g * k.1), hMapply]
    ring

theorem average_apply (f : IndSmooth n A hdim) {Φ : Ksub n → ℂ} (hΦ : Continuous Φ)
    (g : GL (Fin n) ℝ) (s : SignChoice A) (w : PolyVar A) :
    ((average f hΦ) g).toFun s w =
      ∫ k : Ksub n, Φ k * (f (g * k.1)).toFun s w ∂haarK n := rfl

theorem embedPS_average (f : IndSmooth n A hdim) {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) :
    embedPS A hdim (average f hΦ) = convG (embedPS A hdim f) Φ := by
  funext g
  simp only [embedPS_apply, evalOne, average_apply, convG, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  intro s _
  have hball : (fun _ : TwoIdx A => (1 : ℂ)) ∈ Metric.closedBall (0 : PolyVar A) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
  exact (hΦ.mul (continuous_ind_eval f s g hball)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem tendsto_cmNorm_embedPS_average_phiKernel (f : IndSmooth n A hdim) (m : ℕ) :
    Tendsto (fun N : ℕ => cmNorm m
      (fun k : Ksub n => embedPS A hdim (average f (continuous_phiKernelC n N)) k.1 -
        embedPS A hdim f k.1)) atTop (𝓝 0) := by
  have hs : ArchKFinite.SmoothVec (embedPS A hdim f) := embedPS_smooth A hdim f
  have hf := hs.isCK_restrict m
  refine (tendsto_cmNorm_convK_phiKernel hf).congr' (Eventually.of_forall fun N => ?_)
  congr 1
  funext k
  rw [Pi.sub_apply, embedPS_average]
  rfl

theorem R_inf_average (f : IndSmooth n A hdim) {Φ : Ksub n → ℂ} (hΦ : Continuous Φ)
    (h : Ksub n) :
    R_inf h.1 (average f hΦ) =
      average f (hΦ.comp (continuous_const.mul continuous_id) :
        Continuous (fun k : Ksub n => Φ (h⁻¹ * k))) := by
  apply IndSmooth.ext
  intro g
  apply SmoothLevi.ext
  intro s w _
  change (∫ k : Ksub n, Φ k * (f ((g * h.1) * k.1)).toFun s w ∂haarK n) =
    ∫ k : Ksub n, Φ (h⁻¹ * k) * (f (g * k.1)).toFun s w ∂haarK n
  rw [← integral_mul_left_eq_self (μ := haarK n)
    (fun k : Ksub n => Φ (h⁻¹ * k) * (f (g * k.1)).toFun s w) h]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp [mul_assoc]

private def averagePoly (f : IndSmooth n A hdim) (N : ℕ) :
    polySpace n N →ₗ[ℂ] IndSmooth n A hdim where
  toFun Ψ := average f (continuous_of_mem_polySpace Ψ.2)
  map_add' Ψ Θ := by
    apply IndSmooth.ext
    intro g
    apply SmoothLevi.ext
    intro s w hw
    change (∫ k : Ksub n, (Ψ.1 k + Θ.1 k) * (f (g * k.1)).toFun s w ∂haarK n) =
      (∫ k : Ksub n, Ψ.1 k * (f (g * k.1)).toFun s w ∂haarK n) +
        ∫ k : Ksub n, Θ.1 k * (f (g * k.1)).toFun s w ∂haarK n
    simp only [add_mul]
    have hc := continuous_ind_eval f s g (Metric.ball_subset_closedBall hw)
    exact integral_add
      (((continuous_of_mem_polySpace Ψ.2).mul hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_of_mem_polySpace Θ.2).mul hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c Ψ := by
    apply IndSmooth.ext
    intro g
    apply SmoothLevi.ext
    intro s w _
    change (∫ k : Ksub n, (c * Ψ.1 k) * (f (g * k.1)).toFun s w ∂haarK n) =
      c * ∫ k : Ksub n, Ψ.1 k * (f (g * k.1)).toFun s w ∂haarK n
    simp only [mul_assoc, integral_const_mul]

variable {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

theorem average_mem_IndKFin (f : IndSmooth n A hdim) {Φ : Ksub n → ℂ} {N : ℕ}
    (hΦ : Φ ∈ polySpace n N) :
    (⟨average f (continuous_of_mem_polySpace hΦ)⟩ : IndHilbert n A hdim hwt) ∈
      IndKFin n A hdim hwt := by
  have : FiniteDimensional ℂ (polySpace n N) := finiteDimensional_polySpace n N
  let T : polySpace n N →ₗ[ℂ] IndHilbert n A hdim hwt :=
    IndHilbert.toLin.comp (averagePoly f N)
  change FiniteDimensional ℂ (ArchIndGK.kOrbitSpan
    (⟨average f (continuous_of_mem_polySpace hΦ)⟩ : IndHilbert n A hdim hwt))
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T) ?_
  rw [ArchIndGK.kOrbitSpan, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  let ψ : polySpace n N :=
    ⟨fun k => Φ (h⁻¹ * k), polySpace_left_inv n N hΦ h⁻¹⟩
  refine ⟨ψ, ?_⟩
  exact indHilbert_ext (R_inf_average f (continuous_of_mem_polySpace hΦ) h).symm

private theorem uniform_approx_average_of_sign (f : IndSmooth n A hdim) (s : SignChoice A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (k : Ksub n) (w : PolyVar A),
      w ∈ Metric.closedBall (0 : PolyVar A) 1 →
        ‖((average f (continuous_phiKernelC n N)) k.1).toFun s w -
          (f k.1).toFun s w‖ < ε := by
  let D := Metric.closedBall (0 : PolyVar A) 1
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let W := Ksub n × D
  let F : C(Ksub n × W, ℂ) := ⟨fun q => (f (q.2.1.1 * q.1.1)).toFun s q.2.2.1,
    (IndHilbert.continuous_eval_prod f s).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)⟩
  let G : Ksub n → C(W, ℂ) := ContinuousMap.curry F
  have hG : Continuous G := (ContinuousMap.curry F).continuous
  obtain ⟨N₀, hN₀⟩ := tendsto_lieKw_convK_phiKernel (m := 0) (f := G)
    (show IsCK 0 G from hG) (w := []) (by simp) ε hε
  refine ⟨N₀, fun N hN k w hw => ?_⟩
  have hh : ‖ArchKFinite.convK G (phiKernelC n N) 1 - G 1‖ < ε := by
    simpa only [lieKw_nil] using hN₀ N hN 1
  let z : W := (k, ⟨w, hw⟩)
  have hc : Continuous (fun u : Ksub n => phiKernelC n N u • G u) :=
    (continuous_phiKernelC n N).smul hG
  have hint : Integrable (fun u : Ksub n => phiKernelC n N u • G u) (haarK n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (ArchKFinite.convK G (phiKernelC n N) 1) z =
      ∫ u : Ksub n, phiKernelC n N u * (f (k.1 * u.1)).toFun s w ∂haarK n := by
    unfold ArchKFinite.convK
    simp only [one_mul]
    exact ((ContinuousMap.evalCLM ℂ z).integral_comp_comm hint).symm
  calc
    ‖((average f (continuous_phiKernelC n N)) k.1).toFun s w - (f k.1).toFun s w‖ =
        ‖(ArchKFinite.convK G (phiKernelC n N) 1 - G 1) z‖ := by
      rw [ContinuousMap.sub_apply, he, average_apply]
      change _ = ‖_ - (f (k.1 * (1 : Ksub n).1)).toFun s w‖
      simp
    _ ≤ ‖ArchKFinite.convK G (phiKernelC n N) 1 - G 1‖ :=
      ContinuousMap.norm_coe_le_norm _ _
    _ < ε := hh

theorem tendsto_average_phiKernel (u : IndHilbert n A hdim hwt) :
    Tendsto (fun N : ℕ =>
      (⟨average u.val (continuous_phiKernelC n N)⟩ : IndHilbert n A hdim hwt))
      atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C := Real.sqrt (constLevi A)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  choose N₀ hN₀ using fun s : SignChoice A => uniform_approx_average_of_sign u.val s hδ
  refine ⟨Finset.univ.sup N₀, fun N hN => ?_⟩
  let uN : IndHilbert n A hdim hwt := ⟨average u.val (continuous_phiKernelC n N)⟩
  change dist uN u < ε
  rw [dist_eq_norm]
  have hnorm : ‖uN - u‖ ≤ C * δ :=
    IndHilbert.norm_le_sqrt_constLevi (uN - u) hδ.le fun k =>
      supNormLevi_le _ fun s w hw => (hN₀ s N
        ((Finset.le_sup (Finset.mem_univ s)).trans hN) k w hw).le
  have hmul : (C + 1) * δ = ε := by
    change (C + 1) * (ε / (C + 1)) = ε
    field_simp
  exact hnorm.trans_lt (by linarith)

theorem dense_IndKFin (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    Dense (IndKFin n A hdim hwt : Set (IndHilbert n A hdim hwt)) := by
  rw [Metric.dense_iff]
  intro u r hr
  have ht := tendsto_average_phiKernel u
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht r hr
  exact ⟨⟨average u.val (continuous_phiKernelC n N)⟩, hN N le_rfl,
    average_mem_IndKFin u.val (phiKernelC_mem_polySpace n N)⟩

theorem denseRange_IndKFin_completion (n : ℕ) (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    DenseRange (fun u : IndKFin n A hdim hwt =>
      (u.1 : UniformSpace.Completion (IndHilbert n A hdim hwt))) :=
  UniformSpace.Completion.denseRange_coe.comp (dense_IndKFin n A hdim hwt).denseRange_val
    (UniformSpace.Completion.continuous_coe _)

theorem exists_IndKFin_functional_ne_zero {m : ℕ}
    (W : IndSmooth n A hdim →ₗ[ℂ] ℂ) (hW : W ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f, ‖W f‖ ≤ C * cmNorm m (fun k : Ksub n => embedPS A hdim f k.1)) :
    ∃ v : IndKFin n A hdim hwt, W v.1.val ≠ 0 := by
  have hex : ∃ f, W f ≠ 0 := by
    by_contra h
    push Not at h
    exact hW (LinearMap.ext h)
  obtain ⟨f, hf⟩ := hex
  let δ := ‖W f‖ / (C + 1)
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr hf) (by linarith)
  have hlim := tendsto_cmNorm_embedPS_average_phiKernel f m
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim δ hδ
  let fN := average f (continuous_phiKernelC n N)
  refine ⟨⟨⟨fN⟩, average_mem_IndKFin f (phiKernelC_mem_polySpace n N)⟩, ?_⟩
  change W fN ≠ 0
  intro hzero
  have hNorm : ‖W (fN - f)‖ = ‖W f‖ := by rw [map_sub, hzero, zero_sub, norm_neg]
  have hDiff : (fun k : Ksub n => embedPS A hdim (fN - f) k.1) =
      fun k => embedPS A hdim fN k.1 - embedPS A hdim f k.1 := by
    rw [map_sub]
    rfl
  have hboundN := hbound (fN - f)
  rw [hNorm, hDiff] at hboundN
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cmNorm_nonneg m _)] at hN'
  have hmul : (C + 1) * δ = ‖W f‖ := by
    change (C + 1) * (‖W f‖ / (C + 1)) = ‖W f‖
    field_simp
  exact (not_lt_of_ge hboundN)
    ((mul_le_mul_of_nonneg_left (show cmNorm m (fun k : Ksub n =>
      embedPS A hdim fN k.1 - embedPS A hdim f k.1) ≤ δ from hN'.le) hC).trans_lt
      (by linarith))

end InducedConvolution

end Selberg.Induction.ArchIndKFiniteDensity
