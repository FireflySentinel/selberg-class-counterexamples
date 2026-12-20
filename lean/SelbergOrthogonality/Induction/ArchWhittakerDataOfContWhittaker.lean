module

public import SelbergOrthogonality.Induction.ArchIndGK
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff
open Selberg.Automorphic Selberg.Automorphic.Arch
open Selberg.Automorphic.Measure (Ksub)

namespace Selberg.Induction

private theorem hasFDerivAt_continuousMap_family {X E K : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [CompactSpace K]
    {s : Set X} (hs : IsOpen s) {F : X → C(K, E)} {D : X → K → X →L[ℝ] E}
    (hD : ContinuousOn (Function.uncurry D) (s ×ˢ (Set.univ : Set K)))
    (hF : ∀ x ∈ s, ∀ k, HasFDerivAt (fun y => F y k) (D x k) x)
    {x : X} (hx : x ∈ s) :
    ∃ L : X →L[ℝ] C(K, E), HasFDerivAt F L x ∧ ∀ v k, L v k = D x k v := by
  have hc : Continuous (D x) := hD.comp_continuous (continuous_const.prodMk continuous_id)
    fun k => ⟨hx, mem_univ k⟩
  let C : C(K, X →L[ℝ] E) := ⟨D x, hc⟩
  let L₀ : X →ₗ[ℝ] C(K, E) :=
    { toFun := fun v => ⟨fun k => D x k v, hc.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun k => map_add (D x k) v w
      map_smul' := fun r v => ContinuousMap.ext fun k => map_smul (D x k) r v }
  have hL₀ : ∀ v, ‖L₀ v‖ ≤ ‖C‖ * ‖v‖ := fun v =>
    (ContinuousMap.norm_le (L₀ v) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun k =>
      (D x k).le_of_opNorm_le (ContinuousMap.norm_coe_le_norm C k) v
  let L : X →L[ℝ] C(K, E) := L₀.mkContinuous ‖C‖ hL₀
  refine ⟨L, ?_, fun v k => rfl⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let V : Set (X × K) := {p | ‖D p.1 p.2 - D x p.2‖ < ε}
  have hV : IsOpen (V ∩ (s ×ˢ (Set.univ : Set K))) := by
    have hcont : ContinuousOn (fun p : X × K => ‖D p.1 p.2 - D x p.2‖)
        (s ×ˢ (Set.univ : Set K)) :=
      (hD.sub (hc.comp continuous_snd).continuousOn).norm
    simpa only [inter_comm, V, preimage, mem_Iio] using hcont.isOpen_inter_preimage
      (hs.prod isOpen_univ) (isOpen_Iio (a := ε))
  have hsub : ({x} : Set X) ×ˢ (Set.univ : Set K) ⊆ V ∩ (s ×ˢ (Set.univ : Set K)) := by
    rintro ⟨y, k⟩ ⟨hy, hk⟩
    have hyx : y = x := hy
    subst y
    exact ⟨by simpa [V] using hε, hx, hk⟩
  obtain ⟨U, W, hU, _, hxU, hKW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hV hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x (hxU (mem_singleton x))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun k => ?_
  have hp (z : X) (hz : z ∈ Metric.ball x δ) : (z, k) ∈ V ∩ (s ×ˢ (Set.univ : Set K)) :=
    hUW ⟨hball hz, hKW (mem_univ k)⟩
  have hd (z : X) (hz : z ∈ Metric.ball x δ) :
      HasFDerivWithinAt (fun z => F z k - D x k z) (D z k - D x k) (Metric.ball x δ) z :=
    ((hF z (hp z hz).2.1 k).sub (D x k).hasFDerivAt).hasFDerivWithinAt
  have hb (z : X) (hz : z ∈ Metric.ball x δ) : ‖D z k - D x k‖ ≤ ε :=
    (show ‖D z k - D x k‖ < ε from (hp z hz).1).le
  have hmv := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (Metric.mem_ball_self hδ) hy
  change ‖F y k - F x k - D x k (y - x)‖ ≤ ε * ‖y - x‖
  rw [map_sub]
  convert hmv using 2
  abel

private theorem hasFDerivAt_continuousMap_comp_family {X Y E K : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K] [CompactSpace K]
    {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t)
    (q : K → Y) (hq : Continuous q) (hqt : ∀ k, q k ∈ t)
    (Φ : X × Y → E) (hΦ : ContDiffOn ℝ ∞ Φ (s ×ˢ t))
    (F : X → C(K, E)) (hF : ∀ x ∈ s, ∀ k, F x k = Φ (x, q k))
    {x : X} (hx : x ∈ s) :
    ∃ L : X →L[ℝ] C(K, E), HasFDerivAt F L x ∧
      ∀ v k, L v k = fderiv ℝ Φ (x, q k) (v, 0) := by
  let P : X →L[ℝ] X × Y := ContinuousLinearMap.inl ℝ X Y
  let D (x : X) (k : K) := (fderiv ℝ Φ (x, q k)).comp P
  have hdΦ := hΦ.continuousOn_fderiv_of_isOpen (hs.prod ht) (by simp)
  have hD : ContinuousOn (Function.uncurry D) (s ×ˢ (Set.univ : Set K)) :=
    ((ContinuousLinearMap.compL ℝ X (X × Y) E).flip P).continuous.comp_continuousOn
      (hdΦ.comp (continuous_fst.prodMk (hq.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hqt p.2⟩)
  have hD' (z : X) (hz : z ∈ s) (k : K) :
      HasFDerivAt (fun y => F y k) (D z k) z := by
    have hmem : (z, q k) ∈ s ×ˢ t := ⟨hz, hqt k⟩
    have hp := (hΦ.contDiffAt ((hs.prod ht).mem_nhds hmem)).differentiableAt (by simp)
    have hbase : HasFDerivAt (fun y : X => (y, q k)) P z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (q k) z)
    apply (hp.hasFDerivAt.comp z hbase).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hz] with y hy
    exact hF y hy k
  exact hasFDerivAt_continuousMap_family hs hD hD' hx

private theorem contDiffOn_continuousMap_family {X Y E K : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K] [CompactSpace K]
    {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t)
    (q : K → Y) (hq : Continuous q) (hqt : ∀ k, q k ∈ t)
    (Φ : X × Y → E) (hΦ : ContDiffOn ℝ ∞ Φ (s ×ˢ t))
    (F : X → C(K, E)) (hF : ∀ x ∈ s, ∀ k, F x k = Φ (x, q k)) :
    ContDiffOn ℝ ∞ F s := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing Φ F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    refine (hΦ.continuousOn.comp (continuous_fst.prodMk (hq.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, hqt p.2⟩).congr ?_
    exact fun p hp => hF p.1 hp.1 p.2
  | succ m ih =>
    have hdΦ := hΦ.fderiv_of_isOpen (m := ∞) (hs.prod ht) (by simp)
    have hdiff {x : X} (hx : x ∈ s) :=
      hasFDerivAt_continuousMap_comp_family hs ht q hq hqt Φ hΦ F hF hx
    simp only [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (n := (m : ℕ∞ω))
      (fun x hx => ?_) (by simp) fun v => ?_
    · obtain ⟨L, hL, _⟩ := hdiff hx
      exact hL.differentiableAt.differentiableWithinAt
    · apply ih (fun p => fderiv ℝ Φ p (v, 0)) (hdΦ.clm_apply contDiffOn_const)
      intro x hx k
      obtain ⟨L, hL, hLv⟩ := hdiff hx
      rw [fderivWithin_of_isOpen hs hx, hL.fderiv, hLv]

namespace ArchBruhat

open ArchKFinite

variable {n r : ℕ} {blk : Fin n → Fin r} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {σ : SmoothFiberRep blk E}

def indLieRshift (X : Matrix (Fin n) (Fin n) ℝ) (f : IndSmooth blk σ) : IndSmooth blk σ :=
  ⟨lieRVec X f.1, f.2.1.lieRVec_smooth X, fun p g => by
    have hd := f.2.1.hasDerivAt_lieRVec X g
    rw [← f.2.1.lieRVec_eq X g] at hd
    have hcomp := ((σ.act p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have heq : (fun t : ℝ => f.1 (p.1 * g * expGL (t • X))) =
        ((σ.act p).restrictScalars ℝ) ∘ fun t : ℝ => f.1 (g * expGL (t • X)) := by
      funext t
      rw [mul_assoc, f.2.2 p]
      rfl
    change deriv (fun t : ℝ => f.1 (p.1 * g * expGL (t • X))) 0 = σ.act p (lieRVec X f.1 g)
    rw [heq]
    exact hcomp.deriv⟩

private def translatedJet (f : GL (Fin n) ℝ → E) :
    List (Matrix (Fin n) (Fin n) ℝ) → (Mat n × Mat n) → E
  | [], p => extVec f (toMat (Matrix.of p.2 * Matrix.of p.1))
  | X :: w, p => fderiv ℝ (translatedJet f w) p (0, toMat (Matrix.of p.2 * X))

omit [CompleteSpace E] in
private theorem translatedJet_smooth {f : GL (Fin n) ℝ → E} (hf : SmoothVec f) :
    ∀ w, ContDiffOn ℝ ∞ (translatedJet f w) (unitSet n ×ˢ unitSet n)
  | [] => by
    apply hf.comp
    · have hm : ContDiff ℝ ∞ (fun p : Mat n × Mat n =>
          toMat (Matrix.of p.2 * Matrix.of p.1)) := by
        unfold toMat
        simp only [Matrix.mul_apply, Matrix.of_apply]
        fun_prop
      exact hm.contDiffOn
    · exact fun _ hp => hp.2.mul hp.1
  | X :: w => by
    exact ((translatedJet_smooth hf w).fderiv_of_isOpen
      (isOpen_unitSet.prod isOpen_unitSet) (by simp)).clm_apply
        (contDiffOn_const.prodMk ((contDiff_mulRight X).comp contDiff_snd).contDiffOn)

private theorem translatedJet_val (f : IndSmooth blk σ) (g : GL (Fin n) ℝ) :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (k : GL (Fin n) ℝ),
      translatedJet f.1 w (toMat g.1, toMat k.1) =
        lieRVecWord w (indRshift g f).1 k
  | [], k => extVec_toMat f.1 (k * g)
  | X :: w, k => by
    have hx : (toMat g.1, toMat k.1) ∈ unitSet n ×ˢ unitSet n :=
      ⟨toMat_mem g, toMat_mem k⟩
    have hΦ := ((translatedJet_smooth f.2.1 w).contDiffAt
      ((isOpen_unitSet.prod isOpen_unitSet).mem_nhds hx)).differentiableAt (by simp)
    let γ := fun t : ℝ => (toMat g.1, toMat (k * expGL (t • X)).1)
    have hγ : HasDerivAt γ (0, toMat (k.1 * X)) 0 :=
      (hasDerivAt_const 0 (toMat g.1)).prodMk (hasDerivAt_curve k X)
    have hγ₀ : γ 0 = (toMat g.1, toMat k.1) := by
      simp [γ, expGL_zero]
    have hd := hΦ.hasFDerivAt
    rw [← hγ₀] at hd
    have hcomp := hd.comp_hasDerivAt 0 hγ
    rw [hγ₀] at hcomp
    have hfun : translatedJet f.1 w ∘ γ =
        fun t => lieRVecWord w (indRshift g f).1 (k * expGL (t • X)) :=
      funext fun t => translatedJet_val f g w (k * expGL (t • X))
    rw [hfun] at hcomp
    exact hcomp.deriv.symm

private theorem translatedJet_deriv (f : IndSmooth blk σ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (p : Mat n × Mat n),
      p ∈ unitSet n ×ˢ unitSet n →
      fderiv ℝ (translatedJet f.1 w) p (toMat (Matrix.of p.1 * X), 0) =
        translatedJet (indLieRshift X f).1 w p := by
  intro w
  induction w with
  | nil =>
    intro p hp
    have hg : IsUnit (Matrix.of p.1) := hp.1
    have hk : IsUnit (Matrix.of p.2) := hp.2
    let γ := fun t : ℝ => (toMat (hg.unit * expGL (t • X)).1, p.2)
    have hγ : HasDerivAt γ (toMat (Matrix.of p.1 * X), 0) 0 :=
      (hasDerivAt_curve hg.unit X).prodMk (hasDerivAt_const 0 p.2)
    have hγ₀ : γ 0 = p := by
      rw [show γ 0 = (toMat (hg.unit * expGL ((0 : ℝ) • X)).1, p.2) from rfl,
        zero_smul, expGL_zero, mul_one]
      rfl
    have hd := ((translatedJet_smooth f.2.1 []).contDiffAt
      ((isOpen_unitSet.prod isOpen_unitSet).mem_nhds hp)).differentiableAt (by simp)
    have hd' := hd.hasFDerivAt
    rw [← hγ₀] at hd'
    have hcomp := hd'.comp_hasDerivAt 0 hγ
    rw [hγ₀] at hcomp
    have heq : translatedJet f.1 [] ∘ γ = fun t : ℝ => f.1 ((hk.unit * hg.unit) * expGL (t • X)) := by
      funext t
      change translatedJet f.1 [] (toMat (hg.unit * expGL (t • X)).1, p.2) = _
      rw [mul_assoc]
      exact extVec_toMat f.1 (hk.unit * (hg.unit * expGL (t • X)))
    rw [heq] at hcomp
    rw [← hcomp.deriv]
    exact (extVec_toMat (indLieRshift X f).1 (hk.unit * hg.unit)).symm
  | cons Z w ih =>
    intro p hp
    let s := unitSet n ×ˢ unitSet n
    have hs : IsOpen s := isOpen_unitSet.prod isOpen_unitSet
    let H := translatedJet f.1 w
    let A := fun q : Mat n × Mat n => (toMat (Matrix.of q.1 * X), (0 : Mat n))
    let B := fun q : Mat n × Mat n => ((0 : Mat n), toMat (Matrix.of q.2 * Z))
    have hD := ((translatedJet_smooth f.2.1 w).fderiv_of_isOpen (m := ∞) hs (by simp)).contDiffAt
      (hs.mem_nhds hp)
    have hd : DifferentiableAt ℝ (fderiv ℝ H) p := hD.differentiableAt (by simp)
    have ha : ContDiff ℝ ∞ (fun v : Mat n => (toMat (Matrix.of v * X), (0 : Mat n))) :=
      (contDiff_mulRight X).prodMk contDiff_const
    have hb : ContDiff ℝ ∞ (fun v : Mat n => ((0 : Mat n), toMat (Matrix.of v * Z))) :=
      contDiff_const.prodMk (contDiff_mulRight Z)
    have hA := (ha.differentiable (by simp) p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ (Mat n) (Mat n)).hasFDerivAt
    have hB := (hb.differentiable (by simp) p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ (Mat n) (Mat n)).hasFDerivAt
    change HasFDerivAt A _ p at hA
    change HasFDerivAt B _ p at hB
    have hA0 : fderiv ℝ A p (B p) = 0 := by rw [hA.fderiv]; simp [B]
    have hB0 : fderiv ℝ B p (A p) = 0 := by rw [hB.fderiv]; simp [A]
    have heq : (fun q => fderiv ℝ H q (A q)) =ᶠ[𝓝 p] translatedJet (indLieRshift X f).1 w := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact ih q hq
    change fderiv ℝ (fun q => fderiv ℝ H q (B q)) p (A p) =
      fderiv ℝ (translatedJet (indLieRshift X f).1 w) p (B p)
    rw [← heq.fderiv_eq, fderiv_clm_apply hd hB.differentiableAt,
      fderiv_clm_apply hd hA.differentiableAt]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hA0, hB0, map_zero, zero_add]
    exact ((translatedJet_smooth f.2.1 w).contDiffAt (hs.mem_nhds hp)).isSymmSndFDerivAt
      (by simp) (A p) (B p)

private abbrev JetIndex (n m : ℕ) := Σ d : Fin (m + 1), Fin d.val → SkewIdx n

private theorem jetWord_length {m : ℕ} (i : JetIndex n m) : (basisWord i.2).length ≤ m := by
  simpa [basisWord] using Nat.le_of_lt_succ i.1.isLt

private def compactJet (m : ℕ) : IndSmooth blk σ →ₗ[ℂ] (JetIndex n m → C(Ksub n, E)) where
  toFun f i :=
    ⟨lieKw (basisWord i.2) (fun k : Ksub n => f.1 k.1),
      (isCK_lieKw (f.2.1.isCK_restrict m) (jetWord_length i)).continuous⟩
  map_add' f h := by
    funext i
    ext k
    exact congrFun (lieKw_add_fun (f.2.1.isCK_restrict m) (h.2.1.isCK_restrict m)
      (jetWord_length i)) k
  map_smul' c f := by
    funext i
    ext k
    exact congrFun (lieKw_smul_fun c (fun k : Ksub n => f.1 k.1) (basisWord i.2)) k

private theorem cmNorm_le_compactJet (m : ℕ) (f : IndSmooth blk σ) :
    cmNorm m (fun k : Ksub n => f.1 k.1) ≤
      (Fintype.card (JetIndex n m) : ℝ) * ‖compactJet m f‖ := by
  let S (i : JetIndex n m) := ⨆ k : Ksub n, ‖compactJet m f i k‖
  have hS : cmNorm m (fun k : Ksub n => f.1 k.1) = ∑ i, S i := by
    unfold cmNorm
    rw [Finset.sum_range, Fintype.sum_sigma]
    rfl
  rw [hS]
  calc
    ∑ i, S i ≤ ∑ _i : JetIndex n m, ‖compactJet m f‖ := by
      refine Finset.sum_le_sum fun i _ => ciSup_le fun k => ?_
      exact (ContinuousMap.norm_coe_le_norm (compactJet m f i) k).trans
        (norm_le_pi_norm (compactJet m f) i)
    _ = (Fintype.card (JetIndex n m) : ℝ) * ‖compactJet m f‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem smooth_whittaker_orbit (Λ : IndSmooth blk σ →ₗ[ℂ] ℂ) (m : ℕ)
    (hΛ : ∃ C ≥ 0, ∀ f : IndSmooth blk σ,
      ‖Λ f‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1)) (f : IndSmooth blk σ) :
    Smooth (fun g => Λ (indRshift g f)) ∧
      ∀ (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ),
        HasDerivAt (fun t : ℝ => Λ (indRshift (g * expGL (t • X)) f))
          (Λ (indRshift g (indLieRshift X f))) 0 := by
  obtain ⟨C, hC, hCbd⟩ := hΛ
  let J : IndSmooth blk σ →ₗ[ℂ] (JetIndex n m → C(Ksub n, E)) := compactJet m
  have hJ : ∃ B : ℝ, ∀ h, ‖Λ h‖ ≤ B * ‖J h‖ :=
    ⟨C * Fintype.card (JetIndex n m), fun h => (hCbd h).trans <|
      (mul_le_mul_of_nonneg_left (cmNorm_le_compactJet m h) hC).trans_eq (mul_assoc _ _ _).symm⟩
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq (LinearMap.range J) (Λ.compLeftInverse J)
  have hLJ (h : IndSmooth blk σ) : L (J h) = Λ h :=
    (hL ⟨J h, LinearMap.mem_range_self J h⟩).trans
      (LinearMap.compLeftInverse_apply_of_bdd Λ J hJ h (J h) rfl)
  let q : Ksub n → Mat n := fun k => toMat k.1.1
  have hq : Continuous q := continuous_pi fun i => continuous_pi fun j =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  let F : Mat n → JetIndex n m → C(Ksub n, E) := fun M => J (indRshift (asGL M) f)
  let w (i : JetIndex n m) := (basisWord i.2).map Subtype.val
  have hΦ (i : JetIndex n m) := translatedJet_smooth f.2.1 (w i)
  have hFeq (i : JetIndex n m) (M : Mat n) (hM : M ∈ unitSet n) (k : Ksub n) :
      F M i k = translatedJet f.1 (w i) (M, q k) := by
    have h : IsUnit (Matrix.of M) := hM
    have hG : asGL M = h.unit := by simp [asGL, h]
    change lieKw (basisWord i.2) (fun v : Ksub n => (indRshift (asGL M) f).1 v.1) k = _
    rw [lieKw_eq_lieRVecWord, ← translatedJet_val, hG]
    rfl
  constructor
  · have hF : ContDiffOn ℝ ∞ F (unitSet n) := by
      exact contDiffOn_pi.mpr fun i => contDiffOn_continuousMap_family
        isOpen_unitSet isOpen_unitSet q hq (fun k => toMat_mem k.1)
        (translatedJet f.1 (w i)) (hΦ i) (fun M => F M i) (hFeq i)
    apply (L.restrictScalars ℝ).contDiff.comp_contDiffOn hF |>.congr
    intro M hM
    have h : IsUnit (Matrix.of M) := hM
    simp [F, asGL, Arch.ext, h, hLJ]
  · intro X g
    let γ := fun t : ℝ => toMat (g * expGL (t • X)).1
    have hγ : HasDerivAt γ (toMat (g.1 * X)) 0 := hasDerivAt_curve g X
    have hγ₀ : γ 0 = toMat g.1 := by simp [γ, expGL_zero]
    have hd (i : JetIndex n m) :
        HasDerivAt (fun t : ℝ => F (γ t) i) (J (indRshift g (indLieRshift X f)) i) 0 := by
      obtain ⟨L', hL', hL'v⟩ := hasFDerivAt_continuousMap_comp_family
        isOpen_unitSet isOpen_unitSet q hq (fun k => toMat_mem k.1)
        (translatedJet f.1 (w i)) (hΦ i) (fun M => F M i) (hFeq i) (toMat_mem g)
      rw [← hγ₀] at hL'
      have hc := hL'.comp_hasDerivAt 0 hγ
      change HasDerivAt (fun t : ℝ => F (γ t) i) (L' (toMat (g.1 * X))) 0 at hc
      convert hc using 1
      ext k
      rw [hL'v]
      change lieKw (basisWord i.2) (fun v : Ksub n => (indRshift g (indLieRshift X f)).1 v.1) k =
        fderiv ℝ (translatedJet f.1 (w i)) (toMat g.1, q k) (toMat (g.1 * X), 0)
      rw [lieKw_eq_lieRVecWord, ← translatedJet_val]
      exact (translatedJet_deriv f X (w i) _ ⟨toMat_mem g, toMat_mem k.1⟩).symm
    have hcurve := hasDerivAt_pi.mpr hd
    have hcomp := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hcurve
    have heq : (L.restrictScalars ℝ) ∘ (fun t : ℝ => F (γ t)) =
        fun t : ℝ => Λ (indRshift (g * expGL (t • X)) f) := by
      funext t
      change L (J (indRshift (asGL (γ t)) f)) = _
      rw [hLJ, show γ t = toMat (g * expGL (t • X)).1 from rfl, asGL_toMat]
    rw [heq] at hcomp
    change HasDerivAt (fun t : ℝ => Λ (indRshift (g * expGL (t • X)) f))
      (L (J (indRshift g (indLieRshift X f)))) 0 at hcomp
    rwa [hLJ] at hcomp


def ContWhittakerNeg.orbit (W : ContWhittakerNeg blk σ) :
    IndSmooth blk σ →ₗ[ℂ] (GL (Fin n) ℝ → ℂ) where
  toFun f g := W.toLinearMap (indRshift g f)
  map_add' f h := funext fun g => map_add (W.toLinearMap.comp (indRshiftLM σ g)) f h
  map_smul' c f := funext fun g => map_smul (W.toLinearMap.comp (indRshiftLM σ g)) c f

theorem ContWhittakerNeg.orbit_smooth (W : ContWhittakerNeg blk σ) (f : IndSmooth blk σ) :
    Smooth (W.orbit f) :=
  (smooth_whittaker_orbit W.toLinearMap W.order W.bound f).1

@[simp]
theorem ContWhittakerNeg.orbit_one (W : ContWhittakerNeg blk σ) (f : IndSmooth blk σ) :
    W.orbit f 1 = W.toLinearMap f := by
  change W.toLinearMap (indRshift 1 f) = _
  rw [indRshift_one]

theorem ContWhittakerNeg.orbit_shift (W : ContWhittakerNeg blk σ)
    (k g : GL (Fin n) ℝ) (f : IndSmooth blk σ) :
    W.orbit (indRshift k f) g = W.orbit f (g * k) :=
  congrArg W.toLinearMap (indRshift_mul g k f)

theorem ContWhittakerNeg.orbit_whittaker (W : ContWhittakerNeg blk σ) (f : IndSmooth blk σ) :
    Selberg.IsArchWhittakerFn Selberg.archWhitChar (W.orbit f) := by
  intro u g hu
  let uN : Nsub n := ⟨u, hu.2, hu.1⟩
  change W.toLinearMap (indRshift (uN.1 * g) f) = _
  rw [← indRshift_mul, W.equiv, psiInfNeg_eq_doubleSum]
  rfl

end ArchBruhat

open ArchBruhat

theorem ArchBruhat.ContWhittakerNeg.orbit_lie {n r : ℕ} {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {σ : SmoothFiberRep blk E}
    (W : ContWhittakerNeg blk σ) (X : Matrix (Fin n) (Fin n) ℝ)
    (f : IndSmooth blk σ) (g : GL (Fin n) ℝ) :
    W.orbit (indLieRshift X f) g = R X (W.orbit f) g :=
  ((smooth_whittaker_orbit W.toLinearMap W.order W.bound f).2 X g).deriv.symm

def ArchWhittakerData.ofContWhittakerNeg {n : ℕ} {σ : SmoothFiberRep (borelBlk n) ℂ}
    {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)} {hMstab : ArchModStable M₀}
    (e : M₀ →ₗ[ℂ] IndSmooth (borelBlk n) σ) (he : ∀ f, (e f).1 = f.1)
    (W : ContWhittakerNeg (borelBlk n) σ) (hW : ∃ f, W.toLinearMap (e f) ≠ 0) :
    ArchWhittakerData M₀ hMstab where
  Winf := W.orbit.comp e
  ne_zero_one := by
    change ∃ f, W.orbit (e f) 1 ≠ 0
    simpa using hW
  smooth f := W.orbit_smooth (e f)
  whittaker f := W.orbit_whittaker (e f)
  equiv_K k hk f g := by
    change W.orbit (e ⟨rTr k f.1, hMstab.1 f.1 f.2 k hk⟩) g = W.orbit (e f) (g * k)
    rw [← W.orbit_shift]
    apply congrArg (fun h => W.orbit h g)
    apply Subtype.ext
    rw [he]
    exact congrArg (rTr k) (he f).symm
  equiv_lie X f g := by
    change W.orbit (e ⟨R X f.1, hMstab.2 f.1 f.2 X⟩) g = R X (W.orbit (e f)) g
    rw [← W.orbit_lie]
    apply congrArg (fun h => W.orbit h g)
    apply Subtype.ext
    rw [he]
    exact congrArg (R X) (he f).symm

namespace ArchIndGK

open ArchInduced

def archWhittakerDataOfSub {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (W : ContWhittakerNeg (borelBlk n) (borelFiberPos A hdim))
    (hW : ∃ u : U, W.toLinearMap (toBorelInd A hdim hexp hwt u.1.1) ≠ 0) :
    ArchWhittakerData (subFnImage U) (subFnImage_modStable hU) :=
  ArchWhittakerData.ofContWhittakerNeg
    ((toBorelInd A hdim hexp hwt).comp (subFnImageToHilbert U))
    (embedPS_subFnImageToHilbert U) W (by
      obtain ⟨u, hu⟩ := hW
      refine ⟨subFnImageEquiv U u, ?_⟩
      change W.toLinearMap (toBorelInd A hdim hexp hwt
        ((subFnImageEquiv U).symm (subFnImageEquiv U u)).1.1) ≠ 0
      rwa [LinearEquiv.symm_apply_apply])

end ArchIndGK

end Selberg.Induction
