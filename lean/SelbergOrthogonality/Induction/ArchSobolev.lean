module

public import SelbergOrthogonality.Induction.ArchKFinite
public import SelbergOrthogonality.Induction.ArchDiscrete
public import SelbergOrthogonality.Induction.ArchIwasawa
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

noncomputable section

open MeasureTheory Measure Filter Topology Finset Matrix Set
open scoped ContDiff ENNReal NNReal
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchKFinite Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchSobolev

section LeftLieAndIBP

variable {n : ℕ}

def leftLieK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : SkewMat n) (f : Ksub n → E) (k : Ksub n) : E :=
  deriv (fun t : ℝ => f (expK (t • Y) * k)) 0

def leftLieKw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : List (SkewMat n)) (f : Ksub n → E) : Ksub n → E :=
  w.foldr leftLieK f

theorem leftLieKw_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : SkewMat n) (w : List (SkewMat n)) (f : Ksub n → E) :
    leftLieKw (Y :: w) f = leftLieK Y (leftLieKw w f) := rfl

theorem expK_mul_eq_mul_expK_AdK (k : Ksub n) (Y : SkewMat n) (t : ℝ) :
    expK (t • Y) * k = k * expK (t • AdK k Y) := by
  rw [expK_AdK]
  group

theorem leftLieK_eq_lieK_AdK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : SkewMat n) (f : Ksub n → E) (k : Ksub n) :
    leftLieK Y f k = lieK (AdK k Y) f k := by
  unfold leftLieK lieK
  congr 1
  funext t
  rw [expK_mul_eq_mul_expK_AdK]

theorem hasDerivAt_left_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f) (Y : SkewMat n) (k : Ksub n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (expK (s • Y) * k)) (leftLieK Y f (expK (t • Y) * k)) t := by
  have h0 : HasDerivAt (fun s : ℝ => f (expK (s • Y) * (expK (t • Y) * k)))
      (leftLieK Y f (expK (t • Y) * k)) 0 := by
    rw [leftLieK_eq_lieK_AdK]
    have hc := hf.2.1 (AdK (expK (t • Y) * k) Y) (expK (t • Y) * k)
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact congrArg f (expK_mul_eq_mul_expK_AdK (expK (t • Y) * k) Y s)
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.scomp t (by simpa [sub_self] using h0) hshift
  simp only [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, ← mul_assoc, ← expK_add_smul, sub_add_cancel]

theorem isCK_smul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {m : ℕ} {a : Ksub n → ℂ} {f : Ksub n → E},
      IsCK m a → IsCK m f → IsCK m (fun k => a k • f k)
  | 0, _, _, ha, hf => ha.continuous.smul hf.continuous
  | m + 1, a, f, ha, hf => by
    have hderiv : ∀ (X : SkewMat n) (k : Ksub n),
        HasDerivAt (fun t : ℝ => a (k * expK (t • X)) • f (k * expK (t • X)))
          (lieK X a k • f k + a k • lieK X f k) 0 := fun X k => by
      have h1 := ha.2.1 X k
      have h2 := hf.2.1 X k
      have h3 := h1.smul h2
      rw [zero_smul, expK_zero, mul_one, add_comm] at h3
      exact h3
    have hlie : ∀ (X : SkewMat n) (k : Ksub n),
        lieK X (fun u => a u • f u) k = lieK X a k • f k + a k • lieK X f k := fun X k =>
      (hderiv X k).deriv
    refine ⟨ha.continuous.smul hf.continuous, ?_, ?_, ?_, ?_⟩
    · intro X k
      rw [hlie X k]
      exact hderiv X k
    · intro k X Y
      rw [hlie (X + Y) k, hlie X k, hlie Y k, ha.2.2.1 k X Y, hf.2.2.1 k X Y, add_smul, smul_add]
      abel
    · intro k c X
      rw [hlie (c • X) k, hlie X k, ha.2.2.2.1 k c X, hf.2.2.2.1 k c X, smul_add, smul_assoc,
        smul_comm c (a k)]
    · intro X
      have heq : lieK X (fun u => a u • f u) =
          (fun u => lieK X a u • f u) + (fun u => a u • lieK X f u) := by
        funext u
        exact hlie X u
      rw [heq]
      exact isCK_add (isCK_smul_fun (ha.2.2.2.2 X) (hf.mono (Nat.le_succ m)))
        (isCK_smul_fun (ha.mono (Nat.le_succ m)) (hf.2.2.2.2 X))

theorem lieK_smul_fun_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {a : Ksub n → ℂ} {f : Ksub n → E} (ha : IsCK (m + 1) a) (hf : IsCK (m + 1) f)
    (X : SkewMat n) (k : Ksub n) :
    lieK X (fun u => a u • f u) k = lieK X a k • f k + a k • lieK X f k := by
  have h := (ha.2.1 X k).smul (hf.2.1 X k)
  rw [zero_smul, expK_zero, mul_one, add_comm] at h
  exact h.deriv

theorem isCK_AdK_entry (Y : SkewMat n) (i j : Fin n) (m : ℕ) :
    IsCK m (fun k : Ksub n => ((AdK k Y).1 i j : ℂ)) := by
  let V : GL (Fin n) ℝ → ℂ := fun g =>
    ((∑ a : Fin n, ∑ b : Fin n,
      (g : Matrix (Fin n) (Fin n) ℝ) a i * Y.1 a b *
        (g : Matrix (Fin n) (Fin n) ℝ) b j : ℝ) : ℂ)
  have hV : ArchKFinite.SmoothVec V := by
    have hcd : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
        ((∑ a : Fin n, ∑ b : Fin n, M a i * Y.1 a b * M b j : ℝ) : ℂ))
        (unitSet n) := by
      refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
      change ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
        ∑ a : Fin n, ∑ b : Fin n, M a i * Y.1 a b * M b j) _
      apply ContDiff.contDiffOn
      apply ContDiff.sum
      intro a _
      have hb : ∀ b : Fin n, ContDiff ℝ ∞ fun M : Selberg.Automorphic.Arch.Mat n =>
          M a i * Y.1 a b * M b j := fun b => by
        have h1 : ContDiff ℝ ∞ fun M : Selberg.Automorphic.Arch.Mat n => M a i :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) a).contDiff
        have h2 : ContDiff ℝ ∞ fun M : Selberg.Automorphic.Arch.Mat n => M b j :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) b).contDiff
        exact (h1.mul contDiff_const).mul h2
      exact ContDiff.sum fun b _ => hb b
    refine hcd.congr fun M hM => ?_
    have hU : IsUnit (Matrix.of M) := hM
    simp only [extVec, hU, ↓reduceDIte, V]
    rfl
  have hres := hV.isCK_restrict m
  have heq : (fun k : Ksub n => V k.1) = fun k : Ksub n => ((AdK k Y).1 i j : ℂ) := by
    funext k
    simp only [V]
    congr 1
    have hk : ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ := ksub_inv_val k
    simp only [AdK, Ad, hk, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rwa [heq] at hres

theorem leftLieK_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f) (Y : SkewMat n) (k : Ksub n) :
    leftLieK Y f k =
      ∑ p : SkewIdx n, ((AdK k Y).1 p.1.1 p.1.2 : ℂ) • lieK (skewBasis n p) f k := by
  rw [leftLieK_eq_lieK_AdK, hf.lieK_expand]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (ofReal_smul_eq _ _).symm

theorem isCK_leftLieK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f) (Y : SkewMat n) :
    IsCK m (leftLieK Y f) := by
  have heq : leftLieK Y f =
      ∑ p : SkewIdx n, (fun k => ((AdK k Y).1 p.1.1 p.1.2 : ℂ) • lieK (skewBasis n p) f k) := by
    funext k
    rw [Finset.sum_apply]
    exact leftLieK_expand hf Y k
  rw [heq]
  exact isCK_sum Finset.univ fun p _ =>
    isCK_smul_fun (isCK_AdK_entry Y p.1.1 p.1.2 m) (hf.2.2.2.2 (skewBasis n p))

theorem isCK_leftLieKw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : Ksub n → E} :
    ∀ (w : List (SkewMat n)), IsCK (m + w.length) f → IsCK m (leftLieKw w f)
  | [], hf => hf
  | Y :: w, hf => by
    rw [leftLieKw_cons]
    have hlen : m + 1 + w.length = m + (Y :: w).length := by simp; omega
    exact isCK_leftLieK (isCK_leftLieKw w (hlen ▸ hf)) Y

theorem hasDerivAt_star_left_curve {m : ℕ} {φ : Ksub n → ℂ} (hφ : IsCK (m + 1) φ)
    (Y : SkewMat n) (k : Ksub n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => star (φ (expK (s • Y) * k)))
      (star (leftLieK Y φ (expK (t • Y) * k))) t := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_left_curve hφ Y k t)
  exact h

theorem integral_leftLieK_mul_star (Y : SkewMat n) {f φ : Ksub n → ℂ}
    (hf : IsCK 1 f) (hφ : IsCK 1 φ) :
    ∫ k : Ksub n, leftLieK Y f k * star (φ k) ∂haarK n =
      -∫ k : Ksub n, f k * star (leftLieK Y φ k) ∂haarK n := by
  let F : ℝ → Ksub n → ℂ := fun t k => f (expK (t • Y) * k) * star (φ (expK (t • Y) * k))
  let F' : ℝ → Ksub n → ℂ := fun t k =>
    leftLieK Y f (expK (t • Y) * k) * star (φ (expK (t • Y) * k)) +
      f (expK (t • Y) * k) * star (leftLieK Y φ (expK (t • Y) * k))
  have hF_cont : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    have hmul : Continuous fun p : ℝ × Ksub n => expK (p.1 • Y) * p.2 :=
      ((continuous_expK_smul Y).comp continuous_fst).mul continuous_snd
    exact (hf.continuous.comp hmul).mul (Complex.continuous_conj.comp (hφ.continuous.comp hmul))
  have hF'_cont : Continuous (Function.uncurry F') := by
    unfold Function.uncurry F'
    have hmul : Continuous fun p : ℝ × Ksub n => expK (p.1 • Y) * p.2 :=
      ((continuous_expK_smul Y).comp continuous_fst).mul continuous_snd
    have hlf : Continuous (leftLieK Y f) := (isCK_leftLieK hf Y).continuous
    have hlφ : Continuous (leftLieK Y φ) := (isCK_leftLieK hφ Y).continuous
    exact ((hlf.comp hmul).mul (Complex.continuous_conj.comp (hφ.continuous.comp hmul))).add
      ((hf.continuous.comp hmul).mul (Complex.continuous_conj.comp (hlφ.comp hmul)))
  have hKcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ (Set.univ : Set (Ksub n))) :=
    (isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ
  obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hderiv_at : HasDerivAt (fun t : ℝ => ∫ k : Ksub n, F t k ∂haarK n)
      (∫ k : Ksub n, F' 0 k ∂haarK n) 0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := haarK n) (F := F) (F' := F') (bound := fun _ : Ksub n => max M 0)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun t =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun k t ht =>
        (hM (t, k) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ k⟩).trans (le_max_left M 0))
      (integrable_const _)
      (Eventually.of_forall fun k t _ => by
        exact (hasDerivAt_left_curve hf Y k t).mul (hasDerivAt_star_left_curve hφ Y k t))
    exact h.2
  have hconst : (fun t : ℝ => ∫ k : Ksub n, F t k ∂haarK n) =
      fun _ => ∫ k : Ksub n, F 0 k ∂haarK n := by
    funext t
    have hshift : (fun k : Ksub n => F t k) = fun k => F 0 (expK (t • Y) * k) := by
      funext k
      simp only [F, zero_smul, expK_zero, one_mul]
    rw [hshift]
    exact integral_mul_left_eq_self (F 0) (expK (t • Y))
  have h0 : HasDerivAt (fun t : ℝ => ∫ k : Ksub n, F t k ∂haarK n) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 _
  have heq : ∫ k : Ksub n, F' 0 k ∂haarK n = 0 := hderiv_at.unique h0
  have hint1 : Integrable (fun k : Ksub n => leftLieK Y f k * star (φ k)) (haarK n) :=
    (((isCK_leftLieK hf Y).continuous).mul
      (Complex.continuous_conj.comp hφ.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun k : Ksub n => f k * star (leftLieK Y φ k)) (haarK n) :=
    (hf.continuous.mul
      (Complex.continuous_conj.comp (isCK_leftLieK hφ Y).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'0 : (fun k : Ksub n => F' 0 k) =
      fun k => leftLieK Y f k * star (φ k) + f k * star (leftLieK Y φ k) := by
    funext k
    simp only [F', zero_smul, expK_zero, one_mul]
  rw [hF'0, integral_add hint1 hint2] at heq
  exact eq_neg_of_add_eq_zero_left heq

theorem norm_lieKw_le_cmNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m d : ℕ} (hd : d ≤ m) {f : Ksub n → E} (hf : IsCK m f)
    (w : Fin d → SkewIdx n) (k : Ksub n) :
    ‖lieKw (basisWord w) f k‖ ≤ cmNorm m f := by
  have hw : (basisWord w).length ≤ m := by
    simp only [basisWord, List.length_ofFn]; exact hd
  have hb : BddAbove (Set.range fun u : Ksub n => ‖lieKw (basisWord w) f u‖) :=
    (isCompact_univ.image (isCK_lieKw hf hw).continuous.norm).bddAbove.mono
      (by rintro _ ⟨u, rfl⟩; exact ⟨u, Set.mem_univ u, rfl⟩)
  have h1 : ‖lieKw (basisWord w) f k‖ ≤ ⨆ u : Ksub n, ‖lieKw (basisWord w) f u‖ :=
    le_ciSup hb k
  have h2 : (⨆ u : Ksub n, ‖lieKw (basisWord w) f u‖) ≤
      ∑ w' : Fin d → SkewIdx n, ⨆ u : Ksub n, ‖lieKw (basisWord w') f u‖ :=
    Finset.single_le_sum (f := fun w' : Fin d → SkewIdx n => ⨆ u : Ksub n, ‖lieKw (basisWord w') f u‖)
      (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _) (Finset.mem_univ w)
  have h3 : (∑ w' : Fin d → SkewIdx n, ⨆ u : Ksub n, ‖lieKw (basisWord w') f u‖) ≤ cmNorm m f :=
    Finset.single_le_sum
      (f := fun d' => ∑ w' : Fin d' → SkewIdx n, ⨆ u : Ksub n, ‖lieKw (basisWord w') f u‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  exact h1.trans (h2.trans h3)

theorem cmNorm_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : Ksub n → E) :
    cmNorm m₁ f ≤ cmNorm m₂ f := by
  unfold cmNorm
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h)) ?_
  intro _ _ _
  exact Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

theorem cmNorm_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {m : ℕ} {f : ι → Ksub n → E} (hf : ∀ i ∈ s, IsCK m (f i)) :
    cmNorm m (fun k => ∑ i ∈ s, f i k) ≤ ∑ i ∈ s, cmNorm m (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    change cmNorm m (0 : Ksub n → E) ≤ 0
    exact le_of_eq (cmNorm_zero m)
  | @insert a t ha ih =>
    have hfa : IsCK m (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, IsCK m (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun k => ∑ i ∈ t, f i k) = ∑ i ∈ t, f i := by
      funext k; simp
    have heq : (fun k => ∑ i ∈ insert a t, f i k) = f a + fun k => ∑ i ∈ t, f i k := by
      funext k; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (cmNorm_add_le hfa (hsum_eq.symm ▸ isCK_sum t hft)).trans (add_le_add le_rfl (ih hft))

theorem cmNorm_lieK_basis_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : Ksub n → E} (_hf : IsCK (m + 1) f) (p : SkewIdx n) :
    cmNorm m (lieK (skewBasis n p) f) ≤ cmNorm (m + 1) f := by
  unfold cmNorm
  calc ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
          ⨆ k : Ksub n, ‖lieKw (basisWord w) (lieK (skewBasis n p) f) k‖
      ≤ ∑ d ∈ Finset.range (m + 1), ∑ w : Fin (d + 1) → SkewIdx n,
          ⨆ k : Ksub n, ‖lieKw (basisWord w) f k‖ := by
        refine Finset.sum_le_sum fun d _ => ?_
        let emb : (Fin d → SkewIdx n) ↪ (Fin (d + 1) → SkewIdx n) :=
          ⟨fun w => Fin.snoc w p, fun w₁ w₂ h => by
            funext i
            have := congrFun h i.castSucc
            simpa only [Fin.snoc_castSucc] using this⟩
        have heq : ∀ w : Fin d → SkewIdx n,
            lieKw (basisWord w) (lieK (skewBasis n p) f) = lieKw (basisWord (emb w)) f := fun w => by
          have hlist : basisWord (emb w) = basisWord w ++ [skewBasis n p] := by
            unfold basisWord
            rw [List.ofFn_succ_last]
            let w' : Fin (d + 1) → SkewIdx n := Fin.snoc w p
            change (List.ofFn fun i : Fin d => skewBasis n (w' i.castSucc)) ++
              [skewBasis n (w' (Fin.last d))] = _
            simp only [w', Fin.snoc_castSucc, Fin.snoc_last]
          rw [hlist]
          unfold lieKw
          rw [List.foldr_append]
          rfl
        simp_rw [heq]
        rw [← Finset.sum_map Finset.univ emb (fun w => ⨆ k : Ksub n, ‖lieKw (basisWord w) f k‖)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    _ ≤ ∑ d ∈ Finset.range (m + 2), ∑ w : Fin d → SkewIdx n,
          ⨆ k : Ksub n, ‖lieKw (basisWord w) f k‖ := by
        conv_rhs => rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          Real.iSup_nonneg fun _ => norm_nonneg _)

theorem norm_lieKw_smul_fun_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {d : ℕ} (w : Fin d → SkewIdx n) {a : Ksub n → ℂ} {f : Ksub n → E},
      IsCK d a → IsCK d f → ∀ k : Ksub n,
        ‖lieKw (basisWord w) (fun u => a u • f u) k‖ ≤
          (2 : ℝ) ^ d * cmNorm d a * cmNorm d f
  | 0, w, a, f, ha, hf, k => by
    have hbw : basisWord w = [] := by simp [basisWord]
    rw [hbw, lieKw_nil, pow_zero, one_mul, norm_smul]
    have ha0 : ‖a k‖ ≤ cmNorm 0 a := by
      have := norm_lieKw_le_cmNorm (m := 0) (d := 0) le_rfl ha Fin.elim0 k
      simpa [basisWord, lieKw_nil] using this
    have hf0 : ‖f k‖ ≤ cmNorm 0 f := by
      have := norm_lieKw_le_cmNorm (m := 0) (d := 0) le_rfl hf Fin.elim0 k
      simpa [basisWord, lieKw_nil] using this
    exact mul_le_mul ha0 hf0 (norm_nonneg _) (cmNorm_nonneg 0 a)
  | d + 1, w, a, f, ha, hf, k => by
    let p : SkewIdx n := w (Fin.last d)
    let w' : Fin d → SkewIdx n := fun i => w i.castSucc
    have hlist : basisWord w = basisWord w' ++ [skewBasis n p] := by
      unfold basisWord w' p
      rw [List.ofFn_succ_last]
    have hfold : lieKw (basisWord w) (fun u => a u • f u) =
        lieKw (basisWord w') (lieK (skewBasis n p) (fun u => a u • f u)) := by
      rw [hlist]
      unfold lieKw
      rw [List.foldr_append]
      rfl
    have hsplit : lieK (skewBasis n p) (fun u => a u • f u) =
        (fun u => lieK (skewBasis n p) a u • f u) + (fun u => a u • lieK (skewBasis n p) f u) := by
      funext u
      exact lieK_smul_fun_pointwise ha hf (skewBasis n p) u
    have h1 : IsCK d (fun u => lieK (skewBasis n p) a u • f u) :=
      isCK_smul_fun (ha.2.2.2.2 (skewBasis n p)) (hf.mono (Nat.le_succ d))
    have h2 : IsCK d (fun u => a u • lieK (skewBasis n p) f u) :=
      isCK_smul_fun (ha.mono (Nat.le_succ d)) (hf.2.2.2.2 (skewBasis n p))
    have hw' : (basisWord w').length ≤ d := by simp [basisWord]
    rw [hfold, hsplit, lieKw_add_fun h1 h2 hw', Pi.add_apply]
    have hb1 := norm_lieKw_smul_fun_le w' (ha.2.2.2.2 (skewBasis n p)) (hf.mono (Nat.le_succ d)) k
    have hb2 := norm_lieKw_smul_fun_le w' (ha.mono (Nat.le_succ d)) (hf.2.2.2.2 (skewBasis n p)) k
    have hca1 : cmNorm d (lieK (skewBasis n p) a) ≤ cmNorm (d + 1) a := cmNorm_lieK_basis_le ha p
    have hca2 : cmNorm d a ≤ cmNorm (d + 1) a := cmNorm_mono (Nat.le_succ d) a
    have hcf1 : cmNorm d f ≤ cmNorm (d + 1) f := cmNorm_mono (Nat.le_succ d) f
    have hcf2 : cmNorm d (lieK (skewBasis n p) f) ≤ cmNorm (d + 1) f := cmNorm_lieK_basis_le hf p
    have hnn_a : 0 ≤ cmNorm (d + 1) a := cmNorm_nonneg _ _
    have hnn_f : 0 ≤ cmNorm (d + 1) f := cmNorm_nonneg _ _
    have hnn_a' : 0 ≤ cmNorm d (lieK (skewBasis n p) a) := cmNorm_nonneg _ _
    have hnn_f' : 0 ≤ cmNorm d (lieK (skewBasis n p) f) := cmNorm_nonneg _ _
    calc ‖lieKw (basisWord w') (fun u => lieK (skewBasis n p) a u • f u) k +
            lieKw (basisWord w') (fun u => a u • lieK (skewBasis n p) f u) k‖
        ≤ ‖lieKw (basisWord w') (fun u => lieK (skewBasis n p) a u • f u) k‖ +
            ‖lieKw (basisWord w') (fun u => a u • lieK (skewBasis n p) f u) k‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ d * cmNorm d (lieK (skewBasis n p) a) * cmNorm d f +
            (2 : ℝ) ^ d * cmNorm d a * cmNorm d (lieK (skewBasis n p) f) := add_le_add hb1 hb2
      _ ≤ (2 : ℝ) ^ d * cmNorm (d + 1) a * cmNorm (d + 1) f +
            (2 : ℝ) ^ d * cmNorm (d + 1) a * cmNorm (d + 1) f := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hca1 (by positivity)) hcf1
              (cmNorm_nonneg _ _) (by positivity)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hca2 (by positivity)) hcf2
              hnn_f' (by positivity)
      _ = (2 : ℝ) ^ (d + 1) * cmNorm (d + 1) a * cmNorm (d + 1) f := by rw [pow_succ]; ring

theorem cmNorm_smul_fun_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {a : Ksub n → ℂ} {f : Ksub n → E} (ha : IsCK m a) (hf : IsCK m f) :
    cmNorm m (fun u => a u • f u) ≤
      (∑ d ∈ Finset.range (m + 1), (Fintype.card (Fin d → SkewIdx n) : ℝ) * (2 : ℝ) ^ d) *
        cmNorm m a * cmNorm m f := by
  have hsum : (∑ d ∈ Finset.range (m + 1), (Fintype.card (Fin d → SkewIdx n) : ℝ) * (2 : ℝ) ^ d) *
        cmNorm m a * cmNorm m f =
      ∑ d ∈ Finset.range (m + 1), ∑ _w : Fin d → SkewIdx n,
        (2 : ℝ) ^ d * cmNorm m a * cmNorm m f := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  unfold cmNorm
  refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun w _ => ?_
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  refine ciSup_le fun k => ?_
  have h1 := norm_lieKw_smul_fun_le w (ha.mono hdm) (hf.mono hdm) k
  exact h1.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (cmNorm_mono hdm a) (by positivity))
    (cmNorm_mono hdm f) (cmNorm_nonneg d f) (mul_nonneg (by positivity) (cmNorm_nonneg m a)))

theorem exists_cmNorm_leftLieK_le (m : ℕ) (Y : SkewMat n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (f : Ksub n → E), IsCK (m + 1) f → cmNorm m (leftLieK Y f) ≤ C * cmNorm (m + 1) f := by
  let K : ℝ := ∑ d ∈ Finset.range (m + 1), (Fintype.card (Fin d → SkewIdx n) : ℝ) * (2 : ℝ) ^ d
  let C : ℝ := ∑ p : SkewIdx n, K * cmNorm m (fun k : Ksub n => ((AdK k Y).1 p.1.1 p.1.2 : ℂ))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C, Finset.sum_nonneg fun p _ => mul_nonneg hK0 (cmNorm_nonneg _ _), ?_⟩
  intro E _ _ f hf
  have heq : leftLieK Y f = fun k =>
      ∑ p : SkewIdx n, ((AdK k Y).1 p.1.1 p.1.2 : ℂ) • lieK (skewBasis n p) f k :=
    funext fun k => leftLieK_expand hf Y k
  rw [heq]
  calc cmNorm m (fun k => ∑ p : SkewIdx n, ((AdK k Y).1 p.1.1 p.1.2 : ℂ) • lieK (skewBasis n p) f k)
      ≤ ∑ p : SkewIdx n, cmNorm m (fun k => ((AdK k Y).1 p.1.1 p.1.2 : ℂ) • lieK (skewBasis n p) f k) :=
        cmNorm_sum_le Finset.univ fun p _ =>
          isCK_smul_fun (isCK_AdK_entry Y p.1.1 p.1.2 m) (hf.2.2.2.2 (skewBasis n p))
    _ ≤ ∑ p : SkewIdx n, K * cmNorm m (fun k : Ksub n => ((AdK k Y).1 p.1.1 p.1.2 : ℂ)) *
          cmNorm (m + 1) f := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 := cmNorm_smul_fun_le (isCK_AdK_entry Y p.1.1 p.1.2 m) (hf.2.2.2.2 (skewBasis n p))
        exact h1.trans (mul_le_mul_of_nonneg_left (cmNorm_lieK_basis_le hf p)
          (mul_nonneg hK0 (cmNorm_nonneg _ _)))
    _ = C * cmNorm (m + 1) f := by rw [Finset.sum_mul]

theorem exists_cmNorm_leftLieKw_le (w : List (SkewMat n)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (f : Ksub n → E), IsCK (m + w.length) f → cmNorm m (leftLieKw w f) ≤ C * cmNorm (m + w.length) f := by
  induction w with
  | nil =>
    intro m
    exact ⟨1, zero_le_one, fun f _ => by simp [leftLieKw]⟩
  | cons Y w ih =>
    intro m
    obtain ⟨C₁, hC₁, h1⟩ := exists_cmNorm_leftLieK_le m Y
    obtain ⟨C₂, hC₂, h2⟩ := ih (m + 1)
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
    intro E _ _ f hf
    have hlen : m + 1 + w.length = m + (Y :: w).length := by simp; omega
    have hf' : IsCK (m + 1 + w.length) f := hlen ▸ hf
    rw [leftLieKw_cons]
    calc cmNorm m (leftLieK Y (leftLieKw w f))
        ≤ C₁ * cmNorm (m + 1) (leftLieKw w f) := h1 (leftLieKw w f) (isCK_leftLieKw w hf')
      _ ≤ C₁ * (C₂ * cmNorm (m + 1 + w.length) f) := mul_le_mul_of_nonneg_left (h2 f hf') hC₁
      _ = (C₁ * C₂) * cmNorm (m + (Y :: w).length) f := by rw [hlen, mul_assoc]

theorem exists_norm_leftLieKw_le_cmNorm (w : List (SkewMat n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (f : Ksub n → E), IsCK w.length f → ∀ k : Ksub n,
        ‖leftLieKw w f k‖ ≤ C * cmNorm w.length f := by
  obtain ⟨C, hC, h⟩ := exists_cmNorm_leftLieKw_le w 0
  refine ⟨C, hC, ?_⟩
  intro E _ _ f hf k
  have hf' : IsCK (0 + w.length) f := by simpa only [zero_add] using hf
  have h0 : ‖leftLieKw w f k‖ ≤ cmNorm 0 (leftLieKw w f) := by
    have := norm_lieKw_le_cmNorm (m := 0) (d := 0) le_rfl (isCK_leftLieKw w hf') Fin.elim0 k
    simpa [basisWord, lieKw_nil] using this
  have h1 := h f hf'
  simp only [zero_add] at h1
  exact h0.trans h1

end LeftLieAndIBP

section CompactLieSobolev

variable {n : ℕ}

def dimSO (n : ℕ) : ℕ := Fintype.card (SkewIdx n)

def skewEnum (n : ℕ) : Fin (dimSO n) ≃ SkewIdx n :=
  (Fintype.equivFin (SkewIdx n)).symm

def skewVec (n : ℕ) (i : Fin (dimSO n)) : SkewMat n :=
  skewBasis n (skewEnum n i)

def prodExp : ∀ {m : ℕ}, (Fin m → SkewMat n) → (Fin m → ℝ) → Ksub n
  | 0, _, _ => 1
  | _ + 1, X, t => expK (t 0 • X 0) * prodExp (fun i => X i.succ) (fun i => t i.succ)

def prodExpMat : ∀ {m : ℕ}, (Fin m → SkewMat n) → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, _, _ => 1
  | _ + 1, X, t =>
      NormedSpace.exp (t 0 • (X 0).1) * prodExpMat (fun i => X i.succ) (fun i => t i.succ)

theorem prodExp_val : ∀ {m : ℕ} (X : Fin m → SkewMat n) (t : Fin m → ℝ),
    ((prodExp X t : Ksub n) : GL (Fin n) ℝ).val = prodExpMat X t
  | 0, _, _ => rfl
  | _ + 1, X, t => by
    change ((expK (t 0 • X 0) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        ((prodExp (fun i => X i.succ) (fun i => t i.succ) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t 0 • (X 0).1) * prodExpMat (fun i => X i.succ) (fun i => t i.succ)
    rw [prodExp_val]
    rfl

theorem prodExp_zero : ∀ {m : ℕ} (X : Fin m → SkewMat n), prodExp X 0 = 1
  | 0, _ => rfl
  | _ + 1, X => by
    simp only [prodExp, Pi.zero_apply, zero_smul, expK_zero, one_mul]
    exact prodExp_zero (fun i => X i.succ)

theorem prodExpMat_zero {m : ℕ} (X : Fin m → SkewMat n) : prodExpMat X 0 = 1 := by
  rw [← prodExp_val, prodExp_zero]
  rfl

theorem continuous_prodExp : ∀ {m : ℕ} (X : Fin m → SkewMat n), Continuous (prodExp X)
  | 0, _ => continuous_const
  | _ + 1, X =>
    ((continuous_expK_smul (X 0)).comp (continuous_apply 0)).mul
      ((continuous_prodExp (fun i => X i.succ)).comp (continuous_pi fun i => continuous_apply i.succ))

theorem norm_le_inv_mul_integral_add_integral_lieK
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f) (Y : SkewMat n)
    {r : ℝ} (hr : 0 < r) (k : Ksub n) :
    ‖f k‖ ≤ r⁻¹ * (∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖) +
      ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖ := by
  have hfc : Continuous fun s : ℝ => f (k * expK (s • Y)) :=
    hf.continuous.comp (continuous_const.mul (continuous_expK_smul Y))
  have hlfc : Continuous fun s : ℝ => lieK Y f (k * expK (s • Y)) :=
    (hf.2.2.2.2 Y).continuous.comp (continuous_const.mul (continuous_expK_smul Y))
  have hint_f : IntegrableOn (fun s : ℝ => ‖f (k * expK (s • Y))‖) (Icc 0 r) volume :=
    hfc.norm.integrableOn_Icc
  have hint_lf : IntegrableOn (fun s : ℝ => ‖lieK Y f (k * expK (s • Y))‖) (Icc 0 r) volume :=
    hlfc.norm.integrableOn_Icc
  have hpt : ∀ a ∈ Icc (0 : ℝ) r,
      ‖f k‖ ≤ ‖f (k * expK (a • Y))‖ + ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖ := by
    intro a ha
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => f (k * expK (s • Y)))
      (f' := fun s : ℝ => lieK Y f (k * expK (s • Y)))
      (a := (0 : ℝ)) (b := a)
      (fun s _ => hf.hasDerivAt_curve Y k s)
      (hlfc.intervalIntegrable 0 a)
    have hf0 : f (k * expK ((0 : ℝ) • Y)) = f k := by simp [expK_zero]
    have hsub : f k = f (k * expK (a • Y)) -
        ∫ s in (0 : ℝ)..a, lieK Y f (k * expK (s • Y)) := by
      rw [hftc, hf0]
      abel
    have hnorm_int : ‖∫ s in (0 : ℝ)..a, lieK Y f (k * expK (s • Y))‖ ≤
        ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖ := by
      calc ‖∫ s in (0 : ℝ)..a, lieK Y f (k * expK (s • Y))‖
          ≤ ∫ s in (0 : ℝ)..a, ‖lieK Y f (k * expK (s • Y))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ha.1
        _ = ∫ s in Ioc (0 : ℝ) a, ‖lieK Y f (k * expK (s • Y))‖ :=
            intervalIntegral.integral_of_le ha.1
        _ ≤ ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖ :=
            setIntegral_mono_set hint_lf
              (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun s hs => ⟨hs.1.le, hs.2.trans ha.2⟩)
    calc ‖f k‖ = ‖f (k * expK (a • Y)) - ∫ s in (0 : ℝ)..a, lieK Y f (k * expK (s • Y))‖ := by
          rw [hsub]
      _ ≤ ‖f (k * expK (a • Y))‖ + ‖∫ s in (0 : ℝ)..a, lieK Y f (k * expK (s • Y))‖ :=
          norm_sub_le _ _
      _ ≤ ‖f (k * expK (a • Y))‖ + ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖ :=
          add_le_add le_rfl hnorm_int
  have havg : r * ‖f k‖ ≤ (∫ a in Icc (0 : ℝ) r, ‖f (k * expK (a • Y))‖) +
      r * (∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖) := by
    have hvol : (volume (Icc (0 : ℝ) r)).toReal = r := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.le), sub_zero]
    calc r * ‖f k‖
        = ∫ _a in Icc (0 : ℝ) r, ‖f k‖ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ ≤ ∫ a in Icc (0 : ℝ) r,
            (‖f (k * expK (a • Y))‖ + ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (hint_f.add (integrableOn_const (hs := measure_Icc_lt_top.ne)))
            measurableSet_Icc hpt
      _ = (∫ a in Icc (0 : ℝ) r, ‖f (k * expK (a • Y))‖) +
            r * (∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖) := by
          rw [integral_add hint_f (integrableOn_const (hs := measure_Icc_lt_top.ne)),
            setIntegral_const, smul_eq_mul, Measure.real, hvol]
  have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hr.le)
  rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne',
    one_mul] at hmul
  exact hmul

def cubeSet (m : ℕ) (r : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ : Fin m => Icc (0 : ℝ) r

theorem measurableSet_cubeSet (m : ℕ) (r : ℝ) : MeasurableSet (cubeSet m r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem isCompact_cubeSet (m : ℕ) (r : ℝ) : IsCompact (cubeSet m r) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem norm_le_sum_integral_prodExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) :
    ∀ {m : ℕ} (idx : Fin m → SkewIdx n) {f : Ksub n → E},
      IsCK m f → ∀ k : Ksub n,
        ‖f k‖ ≤ (2 * max r⁻¹ 1) ^ m *
          ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
            ∫ t in cubeSet m r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖
  | 0, idx, f, _, k => by
    rw [pow_zero, one_mul, Finset.range_one, Finset.sum_singleton]
    have hvol : volume (cubeSet 0 r) = 1 := by
      unfold cubeSet
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) (Set.univ.pi _) = 1
      rw [Measure.pi_pi]
      simp
    have hsum : (∑ w : Fin 0 → SkewIdx n,
        ∫ t in cubeSet 0 r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖) =
        ‖f k‖ := by
      have huniq : Unique (Fin 0 → SkewIdx n) := inferInstance
      rw [Fintype.sum_unique]
      have hbw : basisWord (default : Fin 0 → SkewIdx n) = [] := by simp [basisWord]
      simp_rw [hbw, lieKw_nil, prodExp, mul_one]
      rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_one, one_smul]
    rw [hsum]
  | m + 1, idx, f, hf, k => by
    let Y : SkewMat n := skewBasis n (idx 0)
    let idx' : Fin m → SkewIdx n := fun i => idx i.succ
    let c₀ : ℝ := max r⁻¹ 1
    let c : ℝ := 2 * c₀
    have hc₀1 : 1 ≤ c₀ := le_max_right _ _
    have hc₀r : r⁻¹ ≤ c₀ := le_max_left _ _
    have hc₀0 : 0 ≤ c₀ := by linarith
    have hc0 : 0 ≤ c := by linarith
    have hstep := norm_le_inv_mul_integral_add_integral_lieK hf Y hr k
    have hih_f : ∀ s : ℝ,
        ‖f (k * expK (s • Y))‖ ≤ c ^ m *
          ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
            ∫ t' in cubeSet m r,
              ‖lieKw (basisWord w) f ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ :=
      fun s => norm_le_sum_integral_prodExp hr idx' (hf.mono (Nat.le_succ m)) (k * expK (s • Y))
    have hih_lf : ∀ s : ℝ,
        ‖lieK Y f (k * expK (s • Y))‖ ≤ c ^ m *
          ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
            ∫ t' in cubeSet m r,
              ‖lieKw (basisWord w) (lieK Y f) ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ :=
      fun s => norm_le_sum_integral_prodExp hr idx' (hf.2.2.2.2 Y) (k * expK (s • Y))
    have hcont_term : ∀ (g : Ksub n → E), Continuous g →
        Continuous fun p : ℝ × (Fin m → ℝ) =>
          ‖g (k * (expK (p.1 • Y) * prodExp (fun i => skewBasis n (idx' i)) p.2))‖ := fun g hg =>
      (hg.comp (continuous_const.mul
        (((continuous_expK_smul Y).comp continuous_fst).mul
          ((continuous_prodExp _).comp continuous_snd)))).norm
    have hfub : ∀ (g : Ksub n → E), Continuous g →
        (∫ s in Icc (0 : ℝ) r, ∫ t' in cubeSet m r,
          ‖g ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖) =
        ∫ t in cubeSet (m + 1) r,
          ‖g (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
      intro g hg
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ⁻¹'
          (Icc (0 : ℝ) r ×ˢ cubeSet m r) = cubeSet (m + 1) r := by
        ext t
        simp only [Set.mem_preimage, Set.mem_prod, cubeSet, Set.mem_pi, Set.mem_univ,
          forall_true_left, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
        constructor
        · rintro ⟨h0, htail⟩ i
          refine Fin.cases h0 (fun j => htail j) i
        · intro h
          exact ⟨h 0, fun j => h j.succ⟩
      have hint_prod : IntegrableOn
          (fun p : ℝ × (Fin m → ℝ) =>
            ‖g (k * (expK (p.1 • Y) * prodExp (fun i => skewBasis n (idx' i)) p.2))‖)
          (Icc (0 : ℝ) r ×ˢ cubeSet m r) (volume.prod volume) :=
        (hcont_term g hg).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_cubeSet m r))
      have hprod_eq : (∫ s in Icc (0 : ℝ) r, ∫ t' in cubeSet m r,
            ‖g ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖) =
          ∫ p in Icc (0 : ℝ) r ×ˢ cubeSet m r,
            ‖g (k * (expK (p.1 • Y) * prodExp (fun i => skewBasis n (idx' i)) p.2))‖
            ∂(volume.prod volume) := by
        simp_rw [mul_assoc]
        exact (MeasureTheory.setIntegral_prod _ hint_prod).symm
      rw [hprod_eq, ← Measure.volume_eq_prod, ← hmp.setIntegral_preimage_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurableEmbedding, hpre]
      refine setIntegral_congr_fun (measurableSet_cubeSet (m + 1) r) fun t _ => ?_
      rfl
    have hI1 : (∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖) ≤
        c ^ m * ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
          ∫ t in cubeSet (m + 1) r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
      have hint_lhs : IntegrableOn (fun s : ℝ => ‖f (k * expK (s • Y))‖) (Icc 0 r) volume :=
        (hf.continuous.comp (continuous_const.mul (continuous_expK_smul Y))).norm.integrableOn_Icc
      have hint_each : ∀ (d : ℕ) (hd : d ∈ Finset.range (m + 1)) (w : Fin d → SkewIdx n),
          IntegrableOn (fun s : ℝ => ∫ t' in cubeSet m r,
            ‖lieKw (basisWord w) f ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖)
            (Icc 0 r) volume := fun d hd w => by
        have hw : (basisWord w).length ≤ m + 1 := by
          simp only [basisWord, List.length_ofFn]
          exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans (Nat.le_succ m)
        have hcont : Continuous fun s : ℝ => ∫ t' in cubeSet m r,
            ‖lieKw (basisWord w) f ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ := by
          simp_rw [mul_assoc]
          exact continuous_parametric_integral_of_continuous
            (hcont_term _ (isCK_lieKw hf hw).continuous) (isCompact_cubeSet m r)
        exact hcont.integrableOn_Icc
      calc ∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖
          ≤ ∫ s in Icc (0 : ℝ) r, c ^ m *
              ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
                ∫ t' in cubeSet m r,
                  ‖lieKw (basisWord w) f ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ :=
            setIntegral_mono_on hint_lhs
              ((integrable_finsetSum _ fun d hd => integrable_finsetSum _ fun w _ =>
                hint_each d hd w).const_mul _)
              measurableSet_Icc fun s _ => hih_f s
        _ = c ^ m * ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
              ∫ s in Icc (0 : ℝ) r, ∫ t' in cubeSet m r,
                ‖lieKw (basisWord w) f ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ := by
            rw [integral_const_mul, integral_finsetSum _ fun d hd =>
              integrable_finsetSum _ fun w _ => hint_each d hd w]
            congr 1
            refine Finset.sum_congr rfl fun d hd => ?_
            exact integral_finsetSum _ fun w _ => hint_each d hd w
        _ = c ^ m * ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
              ∫ t in cubeSet (m + 1) r,
                ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
            congr 1
            refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun w _ => ?_
            have hw : (basisWord w).length ≤ m + 1 := by
              simp only [basisWord, List.length_ofFn]
              exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans (Nat.le_succ m)
            exact hfub _ (isCK_lieKw hf hw).continuous
    have hI2 : (∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖) ≤
        c ^ m * ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
          ∫ t in cubeSet (m + 1) r,
            ‖lieKw (basisWord w) (lieK Y f) (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
      have hint_lhs : IntegrableOn (fun s : ℝ => ‖lieK Y f (k * expK (s • Y))‖) (Icc 0 r) volume :=
        ((hf.2.2.2.2 Y).continuous.comp (continuous_const.mul (continuous_expK_smul Y))).norm.integrableOn_Icc
      have hint_each : ∀ (d : ℕ) (hd : d ∈ Finset.range (m + 1)) (w : Fin d → SkewIdx n),
          IntegrableOn (fun s : ℝ => ∫ t' in cubeSet m r,
            ‖lieKw (basisWord w) (lieK Y f) ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖)
            (Icc 0 r) volume := fun d hd w => by
        have hw : (basisWord w).length ≤ m := by
          simp only [basisWord, List.length_ofFn]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hcont : Continuous fun s : ℝ => ∫ t' in cubeSet m r,
            ‖lieKw (basisWord w) (lieK Y f) ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ := by
          simp_rw [mul_assoc]
          exact continuous_parametric_integral_of_continuous
            (hcont_term _ (isCK_lieKw (hf.2.2.2.2 Y) hw).continuous) (isCompact_cubeSet m r)
        exact hcont.integrableOn_Icc
      calc ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖
          ≤ ∫ s in Icc (0 : ℝ) r, c ^ m *
              ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
                ∫ t' in cubeSet m r,
                  ‖lieKw (basisWord w) (lieK Y f) ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ :=
            setIntegral_mono_on hint_lhs
              ((integrable_finsetSum _ fun d hd => integrable_finsetSum _ fun w _ =>
                hint_each d hd w).const_mul _)
              measurableSet_Icc fun s _ => hih_lf s
        _ = c ^ m * ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
              ∫ s in Icc (0 : ℝ) r, ∫ t' in cubeSet m r,
                ‖lieKw (basisWord w) (lieK Y f) ((k * expK (s • Y)) * prodExp (fun i => skewBasis n (idx' i)) t')‖ := by
            rw [integral_const_mul, integral_finsetSum _ fun d hd =>
              integrable_finsetSum _ fun w _ => hint_each d hd w]
            congr 1
            refine Finset.sum_congr rfl fun d hd => ?_
            exact integral_finsetSum _ fun w _ => hint_each d hd w
        _ = c ^ m * ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
              ∫ t in cubeSet (m + 1) r,
                ‖lieKw (basisWord w) (lieK Y f) (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
            congr 1
            refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun w _ => ?_
            have hw : (basisWord w).length ≤ m := by
              simp only [basisWord, List.length_ofFn]
              exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            exact hfub _ (isCK_lieKw (hf.2.2.2.2 Y) hw).continuous
    have hsum1 : (∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
          ∫ t in cubeSet (m + 1) r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖) ≤
        ∑ d ∈ Finset.range (m + 2), ∑ w : Fin d → SkewIdx n,
          ∫ t in cubeSet (m + 1) r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (m + 1)))
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => setIntegral_nonneg (measurableSet_cubeSet _ _)
          fun _ _ => norm_nonneg _)
    have hsum2 : (∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
          ∫ t in cubeSet (m + 1) r,
            ‖lieKw (basisWord w) (lieK Y f) (k * prodExp (fun i => skewBasis n (idx i)) t)‖) ≤
        ∑ d ∈ Finset.range (m + 2), ∑ w : Fin d → SkewIdx n,
          ∫ t in cubeSet (m + 1) r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
      calc ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
              ∫ t in cubeSet (m + 1) r,
                ‖lieKw (basisWord w) (lieK Y f) (k * prodExp (fun i => skewBasis n (idx i)) t)‖
          ≤ ∑ d ∈ Finset.range (m + 1), ∑ w : Fin (d + 1) → SkewIdx n,
              ∫ t in cubeSet (m + 1) r,
                ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
            refine Finset.sum_le_sum fun d _ => ?_
            let emb : (Fin d → SkewIdx n) ↪ (Fin (d + 1) → SkewIdx n) :=
              ⟨fun w => Fin.snoc w (idx 0), fun w₁ w₂ h => by
                funext i
                have := congrFun h i.castSucc
                simpa only [Fin.snoc_castSucc] using this⟩
            have heq : ∀ w : Fin d → SkewIdx n,
                lieKw (basisWord w) (lieK Y f) = lieKw (basisWord (emb w)) f := fun w => by
              have hlist : basisWord (emb w) = basisWord w ++ [Y] := by
                unfold basisWord Y
                rw [List.ofFn_succ_last]
                let w' : Fin (d + 1) → SkewIdx n := Fin.snoc w (idx 0)
                change (List.ofFn fun i : Fin d => skewBasis n (w' i.castSucc)) ++
                  [skewBasis n (w' (Fin.last d))] = _
                simp only [w', Fin.snoc_castSucc, Fin.snoc_last]
              rw [hlist]
              unfold lieKw
              rw [List.foldr_append]
              rfl
            simp_rw [heq]
            rw [← Finset.sum_map Finset.univ emb (fun w =>
              ∫ t in cubeSet (m + 1) r,
                ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => setIntegral_nonneg (measurableSet_cubeSet _ _) fun _ _ => norm_nonneg _)
        _ ≤ ∑ d ∈ Finset.range (m + 2), ∑ w : Fin d → SkewIdx n,
              ∫ t in cubeSet (m + 1) r,
                ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖ := by
            conv_rhs => rw [Finset.sum_range_succ']
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
              setIntegral_nonneg (measurableSet_cubeSet _ _) fun _ _ => norm_nonneg _)
    set S : ℝ := ∑ d ∈ Finset.range (m + 2), ∑ w : Fin d → SkewIdx n,
      ∫ t in cubeSet (m + 1) r, ‖lieKw (basisWord w) f (k * prodExp (fun i => skewBasis n (idx i)) t)‖
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg (measurableSet_cubeSet _ _) fun _ _ => norm_nonneg _
    have hstep1 : r⁻¹ * (∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖) ≤ c₀ * (c ^ m * S) := by
      calc r⁻¹ * (∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖)
          ≤ c₀ * (∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖) :=
            mul_le_mul_of_nonneg_right hc₀r (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
        _ ≤ c₀ * (c ^ m * S) :=
            mul_le_mul_of_nonneg_left (hI1.trans (mul_le_mul_of_nonneg_left hsum1 (pow_nonneg hc0 m))) hc₀0
    have hstep2 : (∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖) ≤ c ^ m * S :=
      hI2.trans (mul_le_mul_of_nonneg_left hsum2 (pow_nonneg hc0 m))
    calc ‖f k‖
        ≤ r⁻¹ * (∫ s in Icc (0 : ℝ) r, ‖f (k * expK (s • Y))‖) +
            ∫ s in Icc (0 : ℝ) r, ‖lieK Y f (k * expK (s • Y))‖ := hstep
      _ ≤ c₀ * (c ^ m * S) + c ^ m * S := add_le_add hstep1 hstep2
      _ ≤ c₀ * (c ^ m * S) + c₀ * (c ^ m * S) := by
          refine add_le_add le_rfl ?_
          have := mul_le_mul_of_nonneg_right hc₀1 (mul_nonneg (pow_nonneg hc0 m) hS0)
          simpa only [one_mul] using this
      _ = c ^ (m + 1) * S := by rw [pow_succ']; dsimp only [c]; ring

def eSplit (n : ℕ) : (TC n × (Fin (dimSO n) → ℝ)) ≃ₗ[ℝ] E n where
  toFun p i j :=
    if h : i ≤ j then p.1 (TIdx.mk i j h) else p.2 ((skewEnum n).symm ⟨(j, i), not_le.mp h⟩)
  invFun M := (fun p => M p.row p.col, fun a => M (skewEnum n a).1.2 (skewEnum n a).1.1)
  map_add' p q := by
    funext i j
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> rfl
  map_smul' c p := by
    funext i j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
    split_ifs <;> rfl
  left_inv p := by
    refine Prod.ext (funext fun q => ?_) (funext fun a => ?_)
    · dsimp only
      rw [dite_eq_left q.row_le, TIdx.mk_row_col]
    · dsimp only
      have hlt : (skewEnum n a).1.1 < (skewEnum n a).1.2 := (skewEnum n a).2
      rw [dite_eq_right (not_le.mpr hlt)]
      have heq : (⟨((skewEnum n a).1.1, (skewEnum n a).1.2), hlt⟩ : SkewIdx n) = skewEnum n a := by
        apply Subtype.ext; rfl
      rw [heq, Equiv.symm_apply_apply]
  right_inv M := by
    funext i j
    dsimp only
    split_ifs with h
    · rfl
    · rw [Equiv.apply_symm_apply]

theorem contDiff_exp_smul_entry (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ ∞ fun t : ℝ => (NormedSpace.exp (t • X) : Matrix (Fin n) (Fin n) ℝ) i j := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have hexp : ContDiff ℝ ∞ fun t : ℝ => (NormedSpace.exp (t • X) : Matrix (Fin n) (Fin n) ℝ) :=
    (contDiff_iff_contDiffAt.mpr fun M => (NormedSpace.exp_analytic M).contDiffAt).comp
      (contDiff_id.smul contDiff_const)
  exact L.contDiff.comp hexp

theorem contDiff_prodExpMat_entry : ∀ {m : ℕ} (X : Fin m → SkewMat n) (i j : Fin n),
    ContDiff ℝ ∞ fun t : Fin m → ℝ => prodExpMat X t i j
  | 0, _, _, _ => contDiff_const
  | m + 1, X, i, j => by
    simp only [prodExpMat, Matrix.mul_apply]
    refine ContDiff.sum fun l _ => ?_
    exact ((contDiff_exp_smul_entry (X 0).1 i l).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0).contDiff).mul
      ((contDiff_prodExpMat_entry (fun a => X a.succ) l j).comp
        (contDiff_pi.mpr fun a =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) a.succ).contDiff))

theorem hasFDerivAt_eq_of_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L₁ x) (heq : ∀ v, L₁ v = L₂ v) : HasFDerivAt f L₂ x := by
  have : L₁ = L₂ := ContinuousLinearMap.ext heq
  exact this ▸ h

theorem hasFDerivAt_prodExpMat_entry : ∀ {m : ℕ} (X : Fin m → SkewMat n) (i j : Fin n),
    HasFDerivAt (fun t : Fin m → ℝ => prodExpMat X t i j)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Fin m → ℝ => ∑ a : Fin m, v a * (X a).1 i j
           map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] } : (Fin m → ℝ) →ₗ[ℝ] ℝ)) 0
  | 0, X, i, j => by
    have h0 : (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Fin 0 → ℝ => ∑ a : Fin 0, v a * (X a).1 i j
           map_add' := fun u v => by simp
           map_smul' := fun c v => by simp } : (Fin 0 → ℝ) →ₗ[ℝ] ℝ)) = 0 := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [h0]
    exact hasFDerivAt_const _ _
  | m + 1, X, i, j => by
    let p0 : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0
    let pTail : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ContinuousLinearMap.pi fun a : Fin m => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a.succ
    have hterm : ∀ l : Fin n,
        HasFDerivAt (fun t : Fin (m + 1) → ℝ =>
            (NormedSpace.exp (t 0 • (X 0).1) : Matrix (Fin n) (Fin n) ℝ) i l *
              prodExpMat (fun a => X a.succ) (fun a => t a.succ) l j)
          (((1 : Matrix (Fin n) (Fin n) ℝ) i l) •
              ((LinearMap.toContinuousLinearMap
                ({ toFun := fun v : Fin m → ℝ => ∑ a : Fin m, v a * (X a.succ).1 l j
                   map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
                   map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] } : (Fin m → ℝ) →ₗ[ℝ] ℝ)).comp pTail) +
            ((1 : Matrix (Fin n) (Fin n) ℝ) l j) • ((X 0).1 i l • p0)) 0 := fun l => by
      have h1 : HasFDerivAt (fun t : Fin (m + 1) → ℝ =>
          (NormedSpace.exp (t 0 • (X 0).1) : Matrix (Fin n) (Fin n) ℝ) i l)
          ((X 0).1 i l • p0) 0 := by
        have hd := (hasDerivAt_exp_entry (X 0).1 i l).hasFDerivAt.comp (0 : Fin (m + 1) → ℝ) p0.hasFDerivAt
        refine hasFDerivAt_eq_of_eq hd fun v => ?_
        simp [mul_comm]
      have h2 : HasFDerivAt (fun t : Fin (m + 1) → ℝ =>
          prodExpMat (fun a => X a.succ) (fun a => t a.succ) l j)
          ((LinearMap.toContinuousLinearMap
            ({ toFun := fun v : Fin m → ℝ => ∑ a : Fin m, v a * (X a.succ).1 l j
               map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
               map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] } : (Fin m → ℝ) →ₗ[ℝ] ℝ)).comp pTail) 0 := by
        change HasFDerivAt ((fun t' : Fin m → ℝ => prodExpMat (fun a => X a.succ) t' l j) ∘ pTail) _ 0
        exact (hasFDerivAt_prodExpMat_entry (fun a => X a.succ) l j).comp (0 : Fin (m + 1) → ℝ)
          pTail.hasFDerivAt
      have hmul := h1.mul h2
      have hv1 : (NormedSpace.exp ((0 : ℝ) • (X 0).1) : Matrix (Fin n) (Fin n) ℝ) i l =
          (1 : Matrix (Fin n) (Fin n) ℝ) i l := by simp [NormedSpace.exp_zero]
      have hv2 : prodExpMat (fun a => X a.succ) (fun _ : Fin m => (0 : ℝ)) l j =
          (1 : Matrix (Fin n) (Fin n) ℝ) l j := by
        change prodExpMat (fun a => X a.succ) 0 l j = _
        rw [prodExpMat_zero]
      change HasFDerivAt (fun t : Fin (m + 1) → ℝ =>
          (NormedSpace.exp (t 0 • (X 0).1) : Matrix (Fin n) (Fin n) ℝ) i l *
            prodExpMat (fun a => X a.succ) (fun a => t a.succ) l j) _ 0 at hmul
      refine hasFDerivAt_eq_of_eq hmul fun v => ?_
      simp only [Pi.zero_apply, hv1, hv2]
    have hsum := HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => hterm l
    refine hasFDerivAt_eq_of_eq hsum fun v => ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul,
      Matrix.one_apply, p0, pTail]
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ]
    have hA : (∑ l : Fin n, (if i = l then (1 : ℝ) else 0) *
        ∑ a : Fin m, v a.succ * (X a.succ).1 l j) = ∑ a : Fin m, v a.succ * (X a.succ).1 i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hB : (∑ l : Fin n, (if l = j then (1 : ℝ) else 0) * ((X 0).1 i l * v 0)) =
        v 0 * (X 0).1 i j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hA, hB, add_comm]

theorem exists_prodExp_lintegral_le_haarK (n : ℕ) :
    ∃ (r : ℝ) (C : ℝ≥0∞), 0 < r ∧ C ≠ ⊤ ∧
      ∀ (g : Ksub n → ℝ≥0∞), Measurable g →
        ∫⁻ t in cubeSet (dimSO n) r, g (prodExp (skewVec n) t) ∂volume ≤
          C * ∫⁻ k : Ksub n, g k ∂haarK n := by
  classical
  let Ψ : TC n × (Fin (dimSO n) → ℝ) → E n := fun p i j =>
    (triL n p.1 * prodExpMat (skewVec n) p.2) i j
  let Ψ' : E n → E n := fun M => Ψ (eSplit n |>.symm M)
  let M₀ : E n := eSplit n (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0)
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [Ψ, Matrix.mul_apply]
    refine ContDiff.sum fun l _ => ?_
    have htri_l : ContDiff ℝ ∞ fun p : TC n × (Fin (dimSO n) → ℝ) => triL n p.1 i l := by
      have hlin : ContDiff ℝ ∞ fun X : TC n => triL n X i l :=
        ((Matrix.entryLinearMap ℝ ℝ i l).comp (triL n)).toContinuousLinearMap.contDiff
      exact hlin.comp contDiff_fst
    exact htri_l.mul ((contDiff_prodExpMat_entry (skewVec n) l j).comp contDiff_snd)
  have hΨ'_cd : ContDiff ℝ ∞ Ψ' :=
    hΨ_cd.comp (eSplit n).symm.toLinearMap.toContinuousLinearMap.contDiff
  let dΨ₀ : TC n × (Fin (dimSO n) → ℝ) →ₗ[ℝ] E n :=
    { toFun := fun p i j => triL n p.1 i j + ∑ a : Fin (dimSO n), p.2 a * (skewVec n a).1 i j
      map_add' := fun p q => by
        funext i j
        simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.add_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c p => by
        funext i j
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum, mul_add] }
  have hdΨ₀ : HasFDerivAt Ψ dΨ₀.toContinuousLinearMap (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) := by
    have hentry : ∀ i j : Fin n,
        HasFDerivAt (fun p : TC n × (Fin (dimSO n) → ℝ) => Ψ p i j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
              dΨ₀.toContinuousLinearMap))
          (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) := by
      intro i j
      simp only [Ψ, Matrix.mul_apply]
      have hterm : ∀ l : Fin n,
          HasFDerivAt (fun p : TC n × (Fin (dimSO n) → ℝ) =>
              triL n p.1 i l * prodExpMat (skewVec n) p.2 l j)
            (((1 : Matrix (Fin n) (Fin n) ℝ) i l) •
                ((LinearMap.toContinuousLinearMap
                  ({ toFun := fun v : Fin (dimSO n) → ℝ => ∑ a : Fin (dimSO n), v a * (skewVec n a).1 l j
                     map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
                     map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] } :
                     (Fin (dimSO n) → ℝ) →ₗ[ℝ] ℝ)).comp
                  (ContinuousLinearMap.snd ℝ (TC n) (Fin (dimSO n) → ℝ))) +
              ((1 : Matrix (Fin n) (Fin n) ℝ) l j) •
                (((Matrix.entryLinearMap ℝ ℝ i l).comp (triL n)).toContinuousLinearMap.comp
                  (ContinuousLinearMap.fst ℝ (TC n) (Fin (dimSO n) → ℝ))))
            (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) := fun l => by
        have h1 : HasFDerivAt (fun p : TC n × (Fin (dimSO n) → ℝ) => triL n p.1 i l)
            (((Matrix.entryLinearMap ℝ ℝ i l).comp (triL n)).toContinuousLinearMap.comp
              (ContinuousLinearMap.fst ℝ (TC n) (Fin (dimSO n) → ℝ)))
            (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) :=
          (((Matrix.entryLinearMap ℝ ℝ i l).comp (triL n)).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (TC n) (Fin (dimSO n) → ℝ))).hasFDerivAt
        have h2 : HasFDerivAt (fun p : TC n × (Fin (dimSO n) → ℝ) =>
            prodExpMat (skewVec n) p.2 l j)
            ((LinearMap.toContinuousLinearMap
              ({ toFun := fun v : Fin (dimSO n) → ℝ => ∑ a : Fin (dimSO n), v a * (skewVec n a).1 l j
                 map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
                 map_smul' := fun c v => by simp [mul_assoc, Finset.mul_sum] } :
                 (Fin (dimSO n) → ℝ) →ₗ[ℝ] ℝ)).comp
              (ContinuousLinearMap.snd ℝ (TC n) (Fin (dimSO n) → ℝ)))
            (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) := by
          change HasFDerivAt ((fun t : Fin (dimSO n) → ℝ => prodExpMat (skewVec n) t l j) ∘
            (ContinuousLinearMap.snd ℝ (TC n) (Fin (dimSO n) → ℝ))) _ _
          exact (hasFDerivAt_prodExpMat_entry (skewVec n) l j).comp
            (tco (1 : Matrix (Fin n) (Fin n) ℝ), (0 : Fin (dimSO n) → ℝ))
            (ContinuousLinearMap.snd ℝ (TC n) (Fin (dimSO n) → ℝ)).hasFDerivAt
        have hmul := h1.mul h2
        have hv1 : triL n (tco (1 : Matrix (Fin n) (Fin n) ℝ)) i l =
            (1 : Matrix (Fin n) (Fin n) ℝ) i l := by
          change Selberg.Automorphic.Measure.tri (tco (1 : Matrix (Fin n) (Fin n) ℝ)) i l = _
          rw [tri_tco (M := (1 : Matrix (Fin n) (Fin n) ℝ)) (fun a b hab => Matrix.one_apply_ne (ne_of_gt hab))]
        have hv2 : prodExpMat (skewVec n) 0 l j = (1 : Matrix (Fin n) (Fin n) ℝ) l j := by
          rw [prodExpMat_zero]
        change HasFDerivAt (fun p : TC n × (Fin (dimSO n) → ℝ) =>
            triL n p.1 i l * prodExpMat (skewVec n) p.2 l j) _ _ at hmul
        refine hasFDerivAt_eq_of_eq hmul fun p => ?_
        simp only [hv1, hv2]
      have hsum := HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => hterm l
      refine hasFDerivAt_eq_of_eq hsum fun p => ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, Matrix.entryLinearMap_apply, smul_eq_mul, Matrix.one_apply, dΨ₀]
      rw [Finset.sum_add_distrib]
      have hA : (∑ l : Fin n, (if i = l then (1 : ℝ) else 0) *
          ∑ a : Fin (dimSO n), p.2 a * (skewVec n a).1 l j) =
          ∑ a : Fin (dimSO n), p.2 a * (skewVec n a).1 i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hB : (∑ l : Fin n, (if l = j then (1 : ℝ) else 0) * triL n p.1 i l) =
          triL n p.1 i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hA, hB, add_comm]
    have hpi : HasFDerivAt Ψ
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
              dΨ₀.toContinuousLinearMap))
        (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) :=
      hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => hentry i j
    refine (show _ = dΨ₀.toContinuousLinearMap from ?_) ▸ hpi
    apply ContinuousLinearMap.ext
    intro p
    funext i j
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  have hdΨ₀_inj : Function.Injective dΨ₀ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨H, v⟩ h0
    let S : SkewMat n := ∑ a : Fin (dimSO n), v a • skewVec n a
    have hUS : ∀ i j : Fin n, triL n H i j + S.1 i j = 0 := fun i j => by
      have hij := congrFun (congrFun h0 i) j
      simpa only [dΨ₀, LinearMap.coe_mk, AddHom.coe_mk, S, AddSubmonoidClass.coe_finsetSum,
        Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] using hij
    have hS0 : S = 0 := by
      apply Subtype.ext
      ext i j
      change S.1 i j = 0
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hgt := hUS j i
        have hut : triL n H j i = 0 := by
          change (if h : j ≤ i then H (TIdx.mk j i h) else 0) = 0
          exact dite_eq_right (not_le.mpr hij)
        rw [hut, zero_add] at hgt
        have hskew := congrFun (congrFun (show S.1ᵀ = -S.1 from S.2) i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hskew
        linarith
      · exact skew_diag_zero S i
      · have hgt := hUS i j
        have hut : triL n H i j = 0 := by
          change (if h : i ≤ j then H (TIdx.mk i j h) else 0) = 0
          exact dite_eq_right (not_le.mpr hji)
        rw [hut, zero_add] at hgt
        exact hgt
    have hv0 : v = 0 := by
      funext a
      have hex := skew_expand S
      rw [hS0] at hex
      have hcoord : S.1 (skewEnum n a).1.1 (skewEnum n a).1.2 = v a := by
        simp only [S, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, SetLike.val_smul,
          Matrix.smul_apply, smul_eq_mul, skewVec, skewBasis, Matrix.sub_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · have hne : (skewEnum n a).1.1 ≠ (skewEnum n a).1.2 := (skewEnum n a).2.ne
          simp [hne, Ne.symm hne]
        · intro b _ hba
          have hne1 : ¬ ((skewEnum n b).1.1 = (skewEnum n a).1.1 ∧
              (skewEnum n b).1.2 = (skewEnum n a).1.2) := fun h =>
            hba ((skewEnum n).injective (Subtype.ext (Prod.ext h.1 h.2)))
          have hne2 : ¬ ((skewEnum n b).1.2 = (skewEnum n a).1.1 ∧
              (skewEnum n b).1.1 = (skewEnum n a).1.2) := fun h => by
            have h1 := (skewEnum n b).2
            have h2 := (skewEnum n a).2
            rw [h.1, h.2] at h1
            exact lt_asymm h1 h2
          simp [hne1, hne2]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [← hcoord, hS0]
      rfl
    have hH0 : H = 0 := by
      funext q
      have h1 := hUS q.row q.col
      rw [hS0] at h1
      simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, add_zero] at h1
      have h2 : tco (Selberg.Automorphic.Measure.tri H) = H := tco_tri H
      rw [← h2]
      exact h1
    exact Prod.ext hH0 hv0
  let dΨ'₀ : E n →ₗ[ℝ] E n := dΨ₀.comp (eSplit n).symm.toLinearMap
  have hdΨ'₀_inj : Function.Injective dΨ'₀ :=
    hdΨ₀_inj.comp (eSplit n).symm.injective
  have hdΨ'₀_bij : Function.Bijective dΨ'₀ :=
    ⟨hdΨ'₀_inj, (LinearMap.injective_iff_surjective (f := dΨ'₀)).mp hdΨ'₀_inj⟩
  let L₀ : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofBijective dΨ'₀ hdΨ'₀_bij).toContinuousLinearEquiv
  have hfd₀ : HasFDerivAt Ψ' (L₀ : E n →L[ℝ] E n) M₀ := by
    have hdΨ₀' : HasFDerivAt Ψ dΨ₀.toContinuousLinearMap ((eSplit n).symm M₀) := by
      have hsym : (eSplit n).symm M₀ = (tco (1 : Matrix (Fin n) (Fin n) ℝ), 0) :=
        (eSplit n).symm_apply_apply _
      rw [hsym]
      exact hdΨ₀
    exact hdΨ₀'.comp M₀ (eSplit n).symm.toLinearMap.toContinuousLinearMap.hasFDerivAt
  have hstrict : HasStrictFDerivAt Ψ' (L₀ : E n →L[ℝ] E n) M₀ :=
    (hΨ'_cd.contDiffAt.hasStrictFDerivAt' hfd₀ (by simp))
  let hph := hstrict.toOpenPartialHomeomorph Ψ'
  have hM₀_src : M₀ ∈ hph.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hdet_pos : 0 < |(L₀ : E n →L[ℝ] E n).det| := by
    rw [abs_pos]
    change LinearMap.det dΨ'₀ ≠ 0
    have hmul : LinearMap.det dΨ'₀ * LinearMap.det L₀.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hc : dΨ'₀.comp L₀.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro x; exact L₀.apply_symm_apply x
      rw [hc, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  have hdet_cont : Continuous fun M : E n => |(fderiv ℝ Ψ' M).det| := by
    have hfd_cont : Continuous fun M : E n => fderiv ℝ Ψ' M :=
      hΨ'_cd.continuous_fderiv (by simp)
    let eCur : E n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) :=
      { toFun := fun M p => M p.1 p.2
        invFun := fun v i j => v (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hdet_clm : Continuous fun A : E n →L[ℝ] E n => A.det := by
      have hmat : Continuous fun A : E n →L[ℝ] E n =>
          LinearMap.toMatrix' (eCur.toLinearMap.comp (A.toLinearMap.comp eCur.symm.toLinearMap)) := by
        refine continuous_pi fun p => continuous_pi fun q => ?_
        have heq : (fun A : E n →L[ℝ] E n =>
              LinearMap.toMatrix' (eCur.toLinearMap.comp (A.toLinearMap.comp eCur.symm.toLinearMap)) p q) =
            fun A => A (eCur.symm (Pi.single q 1)) p.1 p.2 := by
          funext A
          rw [LinearMap.toMatrix'_apply]
          rfl
        rw [heq]
        exact ((continuous_apply p.2).comp (continuous_apply p.1)).comp
          (ContinuousLinearMap.apply ℝ (E n) (eCur.symm (Pi.single q 1))).continuous
      have hdet_eq : (fun A : E n →L[ℝ] E n => A.det) =
          fun A => (LinearMap.toMatrix' (eCur.toLinearMap.comp (A.toLinearMap.comp eCur.symm.toLinearMap))).det := by
        funext A
        change LinearMap.det A.toLinearMap = _
        rw [LinearMap.det_toMatrix', LinearMap.det_conj]
      rw [hdet_eq]
      exact hmat.matrix_det
    exact (hdet_clm.comp hfd_cont).abs
  have hdet_M₀ : |(fderiv ℝ Ψ' M₀).det| = |(L₀ : E n →L[ℝ] E n).det| := by
    rw [hfd₀.fderiv]
  set δ₀ : ℝ := |(L₀ : E n →L[ℝ] E n).det| / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hdet_pos
  have hU_open : IsOpen (hph.source ∩ {M : E n | δ₀ < |(fderiv ℝ Ψ' M).det|}) :=
    hph.open_source.inter (isOpen_lt continuous_const hdet_cont)
  have hM₀_U : M₀ ∈ hph.source ∩ {M : E n | δ₀ < |(fderiv ℝ Ψ' M).det|} :=
    ⟨hM₀_src, by change δ₀ < |(fderiv ℝ Ψ' M₀).det|; rw [hdet_M₀]; exact half_lt_self hdet_pos⟩
  have hpre_open : IsOpen ((eSplit n) ⁻¹' (hph.source ∩ {M : E n | δ₀ < |(fderiv ℝ Ψ' M).det|})) :=
    hU_open.preimage (eSplit n).toLinearMap.continuous_of_finiteDimensional
  have hpre_mem : (tco (1 : Matrix (Fin n) (Fin n) ℝ), (0 : Fin (dimSO n) → ℝ)) ∈
      (eSplit n) ⁻¹' (hph.source ∩ {M : E n | δ₀ < |(fderiv ℝ Ψ' M).det|}) := hM₀_U
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hpre_open _ hpre_mem
  set R : ℝ := min (r₁ / 2) (1 / 2)
  have hR_pos : 0 < R := lt_min (half_pos hr₁_pos) (by norm_num)
  set r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  set Bx : Set (TC n) := Metric.ball (tco (1 : Matrix (Fin n) (Fin n) ℝ)) R
  set Bt : Set (Fin (dimSO n) → ℝ) := Metric.ball (0 : Fin (dimSO n) → ℝ) R
  set S : Set (E n) := (eSplit n) '' (Bx ×ˢ Bt)
  have hS_open : IsOpen S := by
    have heq : S = (eSplit n).symm ⁻¹' (Bx ×ˢ Bt) := by
      ext M; simp only [S, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro h; exact ⟨(eSplit n).symm M, h, (eSplit n).apply_symm_apply M⟩
    rw [heq]
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (eSplit n).symm.toLinearMap.continuous_of_finiteDimensional
  have hS_sub : S ⊆ hph.source ∩ {M : E n | δ₀ < |(fderiv ℝ Ψ' M).det|} := by
    rintro _ ⟨⟨X, t⟩, ⟨hX, ht⟩, rfl⟩
    refine hr₁_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hX) ((min_le_left _ _).trans (by linarith)),
      lt_of_lt_of_le (Metric.mem_ball.mp ht) ((min_le_left _ _).trans (by linarith))⟩
  have hS_inj : Set.InjOn Ψ' S := by
    intro M₁ hM₁ M₂ hM₂ heq
    have h1 := (hS_sub hM₁).1
    have h2 := (hS_sub hM₂).1
    exact hph.injOn h1 h2 (by simpa only [hph, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using heq)
  set UB : Set (Bsub n) := cB ⁻¹' Metric.ball (tco (1 : Matrix (Fin n) (Fin n) ℝ)) (1 / 2)
  have hUB_open : IsOpen UB := Metric.isOpen_ball.preimage continuous_cB
  have hUB_meas : MeasurableSet UB := hUB_open.measurableSet
  have hUB_pos : haarB n UB ≠ 0 :=
    (hUB_open.measure_pos (haarB n) ⟨1, by
      change cB (1 : Bsub n) ∈ Metric.ball (tco (1 : Matrix (Fin n) (Fin n) ℝ)) (1 / 2)
      have hc1 : cB (1 : Bsub n) = tco (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
      rw [hc1]
      exact Metric.mem_ball_self (by norm_num)⟩).ne'
  have hUB_lt : haarB n UB < ⊤ := by
    have hK : IsCompact (cB ⁻¹' Metric.closedBall (tco (1 : Matrix (Fin n) (Fin n) ℝ)) (1 / 2)) := by
      rw [isInducing_cB.isCompact_preimage_iff (range_cB.symm ▸ closedBall_subset_OB)]
      exact isCompact_closedBall _ _
    exact lt_of_le_of_lt (measure_mono (preimage_mono Metric.ball_subset_closedBall)) hK.measure_lt_top
  have hBx_sub_half : Bx ⊆ Metric.ball (tco (1 : Matrix (Fin n) (Fin n) ℝ)) (1 / 2) :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hBx_sub_OB : Bx ⊆ OB n :=
    hBx_sub_half.trans (Metric.ball_subset_closedBall.trans closedBall_subset_OB)
  have hBx_vol_pos : (volume : Measure (TC n)) Bx ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume ⟨tco 1, Metric.mem_ball_self hR_pos⟩).ne'
  let μSplit : Measure (E n) := (volume.prod volume).map (eSplit n)
  have heSplit_cont : Continuous (eSplit n) :=
    (eSplit n).toLinearMap.continuous_of_finiteDimensional
  have heSplit_meas : Measurable (eSplit n) := heSplit_cont.measurable
  have hAdd_inv : IsAddLeftInvariant μSplit := by
    refine ⟨fun y => ?_⟩
    unfold μSplit
    rw [Measure.map_map (measurable_const_add y) heSplit_meas]
    have hcomp : ((y + ·) ∘ (eSplit n)) = (eSplit n) ∘ (((eSplit n).symm y) + ·) := by
      funext p
      simp only [Function.comp_apply, map_add, LinearEquiv.apply_symm_apply]
    rw [hcomp, ← Measure.map_map heSplit_meas (measurable_const_add _), map_add_left_eq_self]
  have hFin_split : IsFiniteMeasureOnCompacts μSplit := by
    refine ⟨fun K hK => ?_⟩
    unfold μSplit
    rw [Measure.map_apply heSplit_meas hK.isClosed.measurableSet]
    have hcomp : IsCompact ((eSplit n) ⁻¹' K) :=
      (eSplit n).toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr hK
    exact hcomp.measure_lt_top
  have hOpen_split : IsOpenPosMeasure μSplit := by
    refine ⟨fun U hU hne => ?_⟩
    unfold μSplit
    rw [Measure.map_apply heSplit_meas hU.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact ((hU.preimage heSplit_cont).measure_pos
      (volume.prod volume) ⟨(eSplit n).symm y, by simpa using hy⟩).ne'
  have : IsAddHaarMeasure μSplit := {}
  have hsmul_split := isAddLeftInvariant_eq_smul (volume : Measure (E n)) μSplit
  set cSplit : ℝ≥0∞ := (addHaarScalarFactor (volume : Measure (E n)) μSplit : ℝ≥0∞)
  have hcSplit_ne : cSplit ≠ 0 := by
    intro h0
    have hzero : (volume : Measure (E n)) = 0 := by
      rw [hsmul_split]
      ext s _
      simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      change cSplit * μSplit s = 0
      rw [h0, zero_mul]
    have hpos : (0 : ℝ≥0∞) < (volume : Measure (E n)) (Metric.ball 0 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  set cWt : ℝ := ((3 / 2 : ℝ) ^ (n * n))⁻¹
  have hcWt_pos : 0 < cWt := by positivity
  set denom : ℝ≥0∞ := cSplit * ENNReal.ofReal δ₀ * ENNReal.ofReal cWt * (volume : Measure (TC n)) Bx
  have hdenom_ne : denom ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hcSplit_ne ?_) ?_) hBx_vol_pos
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hδ₀_pos
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hcWt_pos
  set C : ℝ≥0∞ := (iwC (haarB n) : ℝ≥0∞) * haarB n UB * denom⁻¹
  have hC_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hUB_lt.ne)
      (ENNReal.inv_ne_top.mpr hdenom_ne)
  refine ⟨r, C, hr_pos, hC_top, fun g hg => ?_⟩
  let F : GL (Fin n) ℝ → ℝ≥0∞ := fun x =>
    (if (⟨tri x, tri_mem x⟩ : Bsub n) ∈ UB then (1 : ℝ≥0∞) else 0) * g ⟨ort x, ort_mem x⟩
  have hF_meas : Measurable F := by
    have htri_sub : Measurable fun x : GL (Fin n) ℝ => (⟨tri x, tri_mem x⟩ : Bsub n) :=
      (continuous_tri.subtype_mk tri_mem).measurable
    have hort_sub : Measurable fun x : GL (Fin n) ℝ => (⟨ort x, ort_mem x⟩ : Ksub n) :=
      (continuous_ort.subtype_mk ort_mem).measurable
    exact (Measurable.ite (hUB_meas.preimage htri_sub) measurable_const measurable_const).mul
      (hg.comp hort_sub)
  have hiw : ∫⁻ x, F x ∂haarR n = (iwC (haarB n) : ℝ≥0∞) * haarB n UB * ∫⁻ k : Ksub n, g k ∂haarK n := by
    rw [lintegral_iwasawa (haarB n) hF_meas]
    have hinner : ∀ b : Bsub n,
        ∫⁻ k : Ksub n, F (b.1 * k.1) ∂haarK n =
          (if b ∈ UB then (1 : ℝ≥0∞) else 0) * ∫⁻ k : Ksub n, g k ∂haarK n := fun b => by
      have heq : (fun k : Ksub n => F (b.1 * k.1)) =
          fun k => (if b ∈ UB then (1 : ℝ≥0∞) else 0) * g k := by
        funext k
        simp only [F]
        have h1 : (⟨tri (b.1 * k.1), tri_mem _⟩ : Bsub n) = b := by
          apply Subtype.ext
          change tri (b.1 * k.1) = b.1
          rw [tri_mul_B b.2 k.1, tri_K k.2, mul_one]
        have h2 : (⟨ort (b.1 * k.1), ort_mem _⟩ : Ksub n) = k := by
          apply Subtype.ext
          change ort (b.1 * k.1) = k.1
          rw [ort_mul_B b.2 k.1, ort_K k.2]
        rw [h1, h2]
      rw [heq, lintegral_const_mul _ hg]
    simp_rw [hinner]
    have hmeas : Measurable (fun b : Bsub n => if b ∈ UB then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite hUB_meas measurable_const measurable_const
    rw [lintegral_mul_const _ hmeas]
    have hind : (fun b : Bsub n => if b ∈ UB then (1 : ℝ≥0∞) else 0) = UB.indicator 1 := by
      funext b; by_cases h : b ∈ UB <;> simp [h]
    rw [hind, lintegral_indicator_one hUB_meas, mul_assoc]
  have hge_image : ∫⁻ x, F x ∂haarR n ≥
      ∫⁻ Y in Ψ' '' S, wt Y * g ⟨ort (asGL Y), ort_mem _⟩ ∂volume := by
    have himg_sub : Ψ' '' S ⊆ Set.range (ev (n := n)) := by
      rintro _ ⟨M, hM, rfl⟩
      obtain ⟨⟨X, t⟩, ⟨hX, _⟩, rfl⟩ := hM
      have hX_rng : X ∈ Set.range (cB (n := n)) := range_cB.symm ▸ hBx_sub_OB hX
      obtain ⟨b, hb⟩ := hX_rng
      refine ⟨b.1 * (prodExp (skewVec n) t).1, ?_⟩
      change ev (b.1 * (prodExp (skewVec n) t).1) = Ψ ((eSplit n).symm (eSplit n (X, t)))
      rw [(eSplit n).symm_apply_apply]
      funext i j
      simp only [ev, Units.val_mul, Ψ, prodExp_val]
      have htri_b : triL n X = (b.1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← hb]
        exact tri_cB b
      rw [htri_b]
    have hhaar_eq : ∫⁻ x, F x ∂haarR n =
        ∫⁻ Y in Set.range (ev (n := n)), wt Y * F (asGL Y) ∂volume := by
      have hF' : (fun x : GL (Fin n) ℝ => F x) = fun x => F (asGL (ev x)) :=
        funext fun x => by rw [asGL_ev]
      rw [hF', ← measurableEmbedding_ev.lintegral_map (μ := haarR n) (f := fun Y => F (asGL Y)),
        haarR, measurableEmbedding_ev.map_comap, matHaar,
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ measurable_wt _
          isOpenEmbedding_ev.isOpen_range.measurableSet
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      rfl
    rw [hhaar_eq]
    calc ∫⁻ Y in Ψ' '' S, wt Y * g ⟨ort (asGL Y), ort_mem _⟩ ∂volume
        = ∫⁻ Y in Ψ' '' S, wt Y * F (asGL Y) ∂volume := by
          refine setLIntegral_congr_fun
            (hS_open.measurableSet.image_of_continuousOn_injOn
              hΨ'_cd.continuous.continuousOn hS_inj) fun Y hY => ?_
          obtain ⟨M, hM, rfl⟩ := hY
          obtain ⟨⟨X, t⟩, ⟨hX, _⟩, rfl⟩ := hM
          have hX_rng : X ∈ Set.range (cB (n := n)) := range_cB.symm ▸ hBx_sub_OB hX
          obtain ⟨b, hb⟩ := hX_rng
          have hΨ_ev : Ψ' (eSplit n (X, t)) = ev (b.1 * (prodExp (skewVec n) t).1) := by
            change Ψ ((eSplit n).symm (eSplit n (X, t))) = _
            rw [(eSplit n).symm_apply_apply]
            funext i j
            simp only [ev, Units.val_mul, Ψ, prodExp_val]
            have htri_b : triL n X = (b.1 : Matrix (Fin n) (Fin n) ℝ) := by
              rw [← hb]
              exact tri_cB b
            rw [htri_b]
          rw [hΨ_ev, asGL_ev]
          have htri_mem : (⟨tri (b.1 * (prodExp (skewVec n) t).1), tri_mem _⟩ : Bsub n) ∈ UB := by
            have h1 : (⟨tri (b.1 * (prodExp (skewVec n) t).1), tri_mem _⟩ : Bsub n) = b := by
              apply Subtype.ext
              change tri (b.1 * (prodExp (skewVec n) t).1) = b.1
              rw [tri_mul_B b.2 _, tri_K (prodExp (skewVec n) t).2, mul_one]
            rw [h1]
            change cB b ∈ Metric.ball (tco (1 : Matrix (Fin n) (Fin n) ℝ)) (1 / 2)
            rw [hb]
            exact hBx_sub_half hX
          simp only [F, ite_eq_left htri_mem, one_mul]
      _ ≤ ∫⁻ Y in Set.range (ev (n := n)), wt Y * F (asGL Y) ∂volume :=
          lintegral_mono_set himg_sub
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (E n))) hS_open.measurableSet
    (fun M _ => (hΨ'_cd.differentiable (by simp) M).hasFDerivAt.hasFDerivWithinAt)
    hS_inj (fun Y => wt Y * g ⟨ort (asGL Y), ort_mem _⟩)
  have hlower : denom * ∫⁻ t in Bt, g (prodExp (skewVec n) t) ∂volume ≤
      ∫⁻ M in S, ENNReal.ofReal |(fderiv ℝ Ψ' M).det| *
        (wt (Ψ' M) * g ⟨ort (asGL (Ψ' M)), ort_mem _⟩) ∂volume := by
    have hpt : ∀ M ∈ S,
        ENNReal.ofReal δ₀ * ENNReal.ofReal cWt * g (prodExp (skewVec n) ((eSplit n).symm M).2) ≤
          ENNReal.ofReal |(fderiv ℝ Ψ' M).det| * (wt (Ψ' M) * g ⟨ort (asGL (Ψ' M)), ort_mem _⟩) := by
      intro M hM
      obtain ⟨⟨X, t⟩, ⟨hX, ht⟩, rfl⟩ := hM
      have hdet_ge : ENNReal.ofReal δ₀ ≤ ENNReal.ofReal |(fderiv ℝ Ψ' (eSplit n (X, t))).det| :=
        ENNReal.ofReal_le_ofReal (hS_sub ⟨(X, t), ⟨hX, ht⟩, rfl⟩).2.le
      have hX_rng : X ∈ Set.range (cB (n := n)) := range_cB.symm ▸ hBx_sub_OB hX
      obtain ⟨b, hb⟩ := hX_rng
      have hΨ_ev : Ψ' (eSplit n (X, t)) = ev (b.1 * (prodExp (skewVec n) t).1) := by
        change Ψ ((eSplit n).symm (eSplit n (X, t))) = _
        rw [(eSplit n).symm_apply_apply]
        funext i j
        simp only [ev, Units.val_mul, Ψ, prodExp_val]
        have htri_b : triL n X = (b.1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [← hb]
          exact tri_cB b
        rw [htri_b]
      have hort_eq : (⟨ort (asGL (Ψ' (eSplit n (X, t)))), ort_mem _⟩ : Ksub n) =
          prodExp (skewVec n) ((eSplit n).symm (eSplit n (X, t))).2 := by
        rw [hΨ_ev, asGL_ev, (eSplit n).symm_apply_apply]
        apply Subtype.ext
        change ort (b.1 * (prodExp (skewVec n) t).1) = (prodExp (skewVec n) t).1
        rw [ort_mul_B b.2 _, ort_K (prodExp (skewVec n) t).2]
      have hwt_ge : ENNReal.ofReal cWt ≤ wt (Ψ' (eSplit n (X, t))) := by
        rw [hΨ_ev]
        unfold wt
        refine ENNReal.ofReal_le_ofReal ?_
        have hdet_eq : |(Matrix.of (ev (b.1 * (prodExp (skewVec n) t).1))).det| =
            ∏ i : Fin n, X (TIdx.dg i) := by
          change |((b.1 * (prodExp (skewVec n) t).1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = _
          rw [Units.val_mul, Matrix.det_mul, abs_mul]
          have hkdet : |((prodExp (skewVec n) t).1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
            have h1 := congrArg Matrix.det (prodExp (skewVec n) t).2
            rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
            have := sq_abs ((prodExp (skewVec n) t).1 : Matrix (Fin n) (Fin n) ℝ).det
            nlinarith [abs_nonneg ((prodExp (skewVec n) t).1 : Matrix (Fin n) (Fin n) ℝ).det]
          rw [hkdet, mul_one, Matrix.det_of_isUpperTriangular (upper_B b)]
          have hdiag : ∀ i : Fin n, (b.1 : Matrix (Fin n) (Fin n) ℝ) i i = X (TIdx.dg i) := fun i => by
            rw [← hb]; rfl
          simp_rw [hdiag]
          exact abs_of_pos (Finset.prod_pos fun i _ => hBx_sub_OB hX i)
        rw [hdet_eq]
        have hprod_pos : 0 < ∏ i : Fin n, X (TIdx.dg i) :=
          Finset.prod_pos fun i _ => hBx_sub_OB hX i
        have hprod_le : ∏ i : Fin n, X (TIdx.dg i) ≤ (3 / 2 : ℝ) ^ n := by
          calc ∏ i : Fin n, X (TIdx.dg i)
              ≤ ∏ _i : Fin n, (3 / 2 : ℝ) := by
                refine Finset.prod_le_prod₀ (fun i _ => (hBx_sub_OB hX i).le) fun i _ => ?_
                have hd : dist (X (TIdx.dg i)) ((tco (1 : Matrix (Fin n) (Fin n) ℝ)) (TIdx.dg i)) < 1 / 2 :=
                  lt_of_le_of_lt (dist_le_pi_dist X (tco 1) (TIdx.dg i)) (Metric.mem_ball.mp (hBx_sub_half hX))
                have h1 : (tco (1 : Matrix (Fin n) (Fin n) ℝ)) (TIdx.dg i) = 1 := by
                  change (1 : Matrix (Fin n) (Fin n) ℝ) i i = 1
                  simp
                rw [h1, Real.dist_eq, abs_lt] at hd
                linarith
            _ = (3 / 2 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_fin]
        have hpow_le : (∏ i : Fin n, X (TIdx.dg i)) ^ n ≤ (3 / 2 : ℝ) ^ (n * n) := by
          calc (∏ i : Fin n, X (TIdx.dg i)) ^ n
              ≤ ((3 / 2 : ℝ) ^ n) ^ n := pow_le_pow_left₀ hprod_pos.le hprod_le n
            _ = (3 / 2 : ℝ) ^ (n * n) := (pow_mul _ n n).symm
        exact inv_anti₀ (pow_pos hprod_pos n) hpow_le
      rw [hort_eq, mul_assoc]
      exact mul_le_mul' hdet_ge (mul_le_mul_left hwt_ge _)
    have heval_S : ∫⁻ M in S, g (prodExp (skewVec n) ((eSplit n).symm M).2) ∂volume =
        cSplit * (volume : Measure (TC n)) Bx * ∫⁻ t in Bt, g (prodExp (skewVec n) t) ∂volume := by
      have hmeas_g' : Measurable fun M : E n =>
          S.indicator (fun M => g (prodExp (skewVec n) ((eSplit n).symm M).2)) M :=
        (hg.comp ((continuous_prodExp _).measurable.comp
          (continuous_snd.comp (eSplit n).symm.toLinearMap.continuous_of_finiteDimensional).measurable)).indicator
          hS_open.measurableSet
      rw [← lintegral_indicator hS_open.measurableSet]
      conv_lhs => rw [hsmul_split]
      rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      change cSplit * ∫⁻ M, S.indicator (fun M => g (prodExp (skewVec n) ((eSplit n).symm M).2)) M
          ∂((volume.prod volume).map (eSplit n)) = _
      rw [lintegral_map hmeas_g' heSplit_meas, mul_assoc]
      congr 1
      have hind : ∀ p : TC n × (Fin (dimSO n) → ℝ),
          S.indicator (fun M => g (prodExp (skewVec n) ((eSplit n).symm M).2)) (eSplit n p) =
            Bx.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
              Bt.indicator (fun t => g (prodExp (skewVec n) t)) p.2 := by
        rintro ⟨X, t⟩
        have hmem : eSplit n (X, t) ∈ S ↔ X ∈ Bx ∧ t ∈ Bt := by
          simp only [S, Set.mem_image, Set.mem_prod]
          constructor
          · rintro ⟨⟨X', t'⟩, hp, heq⟩
            rcases Prod.mk.inj ((eSplit n).injective heq) with ⟨rfl, rfl⟩
            exact hp
          · intro hp; exact ⟨(X, t), hp, rfl⟩
        by_cases h : X ∈ Bx ∧ t ∈ Bt
        · rw [Set.indicator_of_mem (hmem.mpr h), (eSplit n).symm_apply_apply,
            Set.indicator_of_mem h.1, Set.indicator_of_mem h.2, one_mul]
        · rw [Set.indicator_of_notMem (mt hmem.mp h)]
          by_cases h1 : X ∈ Bx
          · have h2 : t ∉ Bt := fun ht => h ⟨h1, ht⟩
            rw [Set.indicator_of_notMem h2, mul_zero]
          · rw [Set.indicator_of_notMem h1, zero_mul]
      simp_rw [hind]
      have hBx : MeasurableSet Bx := Metric.isOpen_ball.measurableSet
      have hBt : MeasurableSet Bt := Metric.isOpen_ball.measurableSet
      rw [lintegral_prod_mul (f := Bx.indicator (fun _ => (1 : ℝ≥0∞)))
        (g := Bt.indicator (fun t => g (prodExp (skewVec n) t))) (measurable_const.indicator hBx).aemeasurable
        ((hg.comp (continuous_prodExp _).measurable).indicator hBt).aemeasurable,
        lintegral_indicator_const hBx, one_mul, lintegral_indicator hBt]
    have hconst_pull : ∫⁻ M in S,
        ENNReal.ofReal δ₀ * ENNReal.ofReal cWt * g (prodExp (skewVec n) ((eSplit n).symm M).2) ∂volume =
        ENNReal.ofReal δ₀ * ENNReal.ofReal cWt *
          ∫⁻ M in S, g (prodExp (skewVec n) ((eSplit n).symm M).2) ∂volume :=
      lintegral_const_mul _ (hg.comp ((continuous_prodExp _).measurable.comp
        (continuous_snd.comp (eSplit n).symm.toLinearMap.continuous_of_finiteDimensional).measurable))
    have hmono := setLIntegral_mono_ae' (μ := (volume : Measure (E n))) hS_open.measurableSet
      (Eventually.of_forall hpt)
    rw [hconst_pull, heval_S] at hmono
    calc denom * ∫⁻ t in Bt, g (prodExp (skewVec n) t) ∂volume
        = ENNReal.ofReal δ₀ * ENNReal.ofReal cWt *
            (cSplit * (volume : Measure (TC n)) Bx * ∫⁻ t in Bt, g (prodExp (skewVec n) t) ∂volume) := by
          dsimp only [denom]; ring
      _ ≤ ∫⁻ M in S, ENNReal.ofReal |(fderiv ℝ Ψ' M).det| *
            (wt (Ψ' M) * g ⟨ort (asGL (Ψ' M)), ort_mem _⟩) ∂volume := hmono
  have hcube_sub : cubeSet (dimSO n) r ⊆ Bt := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hr_pos.le).mpr (fun i => ?_) |>.trans_lt (half_lt_self hR_pos)
    have hi := ht i (Set.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
    exact hi.2
  have hmain : denom * ∫⁻ t in cubeSet (dimSO n) r, g (prodExp (skewVec n) t) ∂volume ≤
      (iwC (haarB n) : ℝ≥0∞) * haarB n UB * ∫⁻ k : Ksub n, g k ∂haarK n := by
    calc denom * ∫⁻ t in cubeSet (dimSO n) r, g (prodExp (skewVec n) t) ∂volume
        ≤ denom * ∫⁻ t in Bt, g (prodExp (skewVec n) t) ∂volume :=
          mul_le_mul_right (lintegral_mono_set hcube_sub) denom
      _ ≤ ∫⁻ M in S, ENNReal.ofReal |(fderiv ℝ Ψ' M).det| *
            (wt (Ψ' M) * g ⟨ort (asGL (Ψ' M)), ort_mem _⟩) ∂volume := hlower
      _ = ∫⁻ Y in Ψ' '' S, wt Y * g ⟨ort (asGL Y), ort_mem _⟩ ∂volume := hjac.symm
      _ ≤ ∫⁻ x, F x ∂haarR n := hge_image
      _ = (iwC (haarB n) : ℝ≥0∞) * haarB n UB * ∫⁻ k : Ksub n, g k ∂haarK n := hiw
  have hdenom_top : denom ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (measure_ball_lt_top.ne)
  calc ∫⁻ t in cubeSet (dimSO n) r, g (prodExp (skewVec n) t) ∂volume
      = denom⁻¹ * (denom * ∫⁻ t in cubeSet (dimSO n) r, g (prodExp (skewVec n) t) ∂volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hdenom_ne hdenom_top, one_mul]
    _ ≤ denom⁻¹ * ((iwC (haarB n) : ℝ≥0∞) * haarB n UB * ∫⁻ k : Ksub n, g k ∂haarK n) :=
        mul_le_mul_right hmain denom⁻¹
    _ = C * ∫⁻ k : Ksub n, g k ∂haarK n := by dsimp only [C]; ring

theorem integral_norm_le_L2_haarK {E : Type*} [NormedAddCommGroup E]
    {g : Ksub n → E} (hg : Continuous g) :
    ∫ k : Ksub n, ‖g k‖ ∂haarK n ≤ (∫ k : Ksub n, ‖g k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
  have h1 : Integrable (fun k : Ksub n => ‖g k‖) (haarK n) :=
    hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun k : Ksub n => ‖g k‖ ^ 2) (haarK n) :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : (∫ k : Ksub n, ‖g k‖ ∂haarK n) ^ 2 ≤ ∫ k : Ksub n, ‖g k‖ ^ 2 ∂haarK n := by
    set μ : ℝ := ∫ k : Ksub n, ‖g k‖ ∂haarK n
    have hnn : 0 ≤ ∫ k : Ksub n, (‖g k‖ - μ) ^ 2 ∂haarK n :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun k : Ksub n => (‖g k‖ - μ) ^ 2) =
        fun k => (‖g k‖ ^ 2 - (2 * μ) * ‖g k‖) + μ ^ 2 := by
      funext k; ring
    have hsub_int : Integrable (fun k : Ksub n => ‖g k‖ ^ 2 - 2 * μ * ‖g k‖) (haarK n) :=
      h2.sub (h1.const_mul (2 * μ))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub h2 (h1.const_mul (2 * μ)), integral_const_mul, integral_const] at hnn
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnn
    nlinarith
  have hnn_int : 0 ≤ ∫ k : Ksub n, ‖g k‖ ∂haarK n := integral_nonneg fun _ => norm_nonneg _
  calc ∫ k : Ksub n, ‖g k‖ ∂haarK n
      = ((∫ k : Ksub n, ‖g k‖ ∂haarK n) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_int]; norm_num
    _ ≤ (∫ k : Ksub n, ‖g k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)

theorem exists_norm_le_L2_lieK (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (f : Ksub n → E), IsCK (dimSO n) f → ∀ k₀ : Ksub n,
        ‖f k₀‖ ≤ C * ∑ d ∈ Finset.range (dimSO n + 1), ∑ w : Fin d → SkewIdx n,
          (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
  obtain ⟨r, C₂, hr, hC₂_top, hpush⟩ := exists_prodExp_lintegral_le_haarK n
  refine ⟨(2 * max r⁻¹ 1) ^ (dimSO n) * C₂.toReal, mul_nonneg (by positivity) ENNReal.toReal_nonneg, ?_⟩
  intro E _ _ _ f hf k₀
  have h1 := norm_le_sum_integral_prodExp hr (skewEnum n) hf k₀
  have hterm : ∀ d ∈ Finset.range (dimSO n + 1), ∀ w : Fin d → SkewIdx n,
      ∫ t in cubeSet (dimSO n) r, ‖lieKw (basisWord w) f (k₀ * prodExp (skewVec n) t)‖ ≤
        C₂.toReal * (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
    intro d hd w
    have hw : (basisWord w).length ≤ dimSO n := by
      simp only [basisWord, List.length_ofFn]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hgc : Continuous (lieKw (basisWord w) f) := (isCK_lieKw hf hw).continuous
    have hint_cube : IntegrableOn
        (fun t : Fin (dimSO n) → ℝ => ‖lieKw (basisWord w) f (k₀ * prodExp (skewVec n) t)‖)
        (cubeSet (dimSO n) r) volume :=
      (hgc.comp (continuous_const.mul (continuous_prodExp (skewVec n)))).norm.continuousOn.integrableOn_compact
        (isCompact_cubeSet _ _)
    have hint_K : Integrable (fun k : Ksub n => ‖lieKw (basisWord w) f k‖) (haarK n) :=
      hgc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle_lint := hpush (fun k => ENNReal.ofReal ‖lieKw (basisWord w) f (k₀ * k)‖)
      (ENNReal.measurable_ofReal.comp (hgc.comp (continuous_const.mul continuous_id)).norm.measurable)
    have hK_shift : ∫⁻ k : Ksub n, ENNReal.ofReal ‖lieKw (basisWord w) f (k₀ * k)‖ ∂haarK n =
        ∫⁻ k : Ksub n, ENNReal.ofReal ‖lieKw (basisWord w) f k‖ ∂haarK n :=
      lintegral_mul_left_eq_self (fun k => ENNReal.ofReal ‖lieKw (basisWord w) f k‖) k₀
    rw [hK_shift] at hle_lint
    have hL_eq : (∫ t in cubeSet (dimSO n) r, ‖lieKw (basisWord w) f (k₀ * prodExp (skewVec n) t)‖) =
        (∫⁻ t in cubeSet (dimSO n) r, ENNReal.ofReal ‖lieKw (basisWord w) f (k₀ * prodExp (skewVec n) t)‖ ∂volume).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
        hint_cube.aestronglyMeasurable
    have hR_eq : (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ∂haarK n) =
        (∫⁻ k : Ksub n, ENNReal.ofReal ‖lieKw (basisWord w) f k‖ ∂haarK n).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
        hint_K.aestronglyMeasurable
    have hfin_K : ∫⁻ k : Ksub n, ENNReal.ofReal ‖lieKw (basisWord w) f k‖ ∂haarK n ≠ ⊤ := by
      have := hint_K.2
      have heq : (fun k : Ksub n => ‖‖lieKw (basisWord w) f k‖‖ₑ) =
          fun k => ENNReal.ofReal ‖lieKw (basisWord w) f k‖ := by
        funext k; exact Real.enorm_eq_ofReal (norm_nonneg _)
      rw [HasFiniteIntegral, heq] at this
      exact this.ne
    have hL1 : ∫ t in cubeSet (dimSO n) r, ‖lieKw (basisWord w) f (k₀ * prodExp (skewVec n) t)‖ ≤
        C₂.toReal * ∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ∂haarK n := by
      rw [hL_eq, hR_eq, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC₂_top hfin_K) hle_lint
    exact hL1.trans (mul_le_mul_of_nonneg_left (integral_norm_le_L2_haarK hgc) ENNReal.toReal_nonneg)
  calc ‖f k₀‖
      ≤ (2 * max r⁻¹ 1) ^ (dimSO n) *
          ∑ d ∈ Finset.range (dimSO n + 1), ∑ w : Fin d → SkewIdx n,
            ∫ t in cubeSet (dimSO n) r, ‖lieKw (basisWord w) f (k₀ * prodExp (skewVec n) t)‖ := h1
    _ ≤ (2 * max r⁻¹ 1) ^ (dimSO n) *
          ∑ d ∈ Finset.range (dimSO n + 1), ∑ w : Fin d → SkewIdx n,
            C₂.toReal * (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun w _ => hterm d hd w) (by positivity)
    _ = ((2 * max r⁻¹ 1) ^ (dimSO n) * C₂.toReal) *
          ∑ d ∈ Finset.range (dimSO n + 1), ∑ w : Fin d → SkewIdx n,
            (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
        simp_rw [← Finset.mul_sum]; ring

theorem exists_cmNorm_le_L2_lieK_vec (n m : ℕ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ M = m + dimSO n ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (f : Ksub n → E), IsCK M f →
          cmNorm m f ≤ C * ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
            (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_le_L2_lieK n
  let M : ℕ := m + dimSO n
  let T : ℕ := ∑ a ∈ Finset.range (m + 1), Fintype.card (Fin a → SkewIdx n)
  refine ⟨M, (T : ℝ) * C₀, mul_nonneg (Nat.cast_nonneg T) hC₀, rfl, ?_⟩
  intro E _ _ _ f hf
  have hsingle : ∀ a ∈ Finset.range (m + 1), ∀ u : Fin a → SkewIdx n,
      (⨆ k : Ksub n, ‖lieKw (basisWord u) f k‖) ≤
        C₀ * ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
          (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
    intro a ha u
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hck_u : IsCK (dimSO n) (lieKw (basisWord u) f) := by
      have hlen : (basisWord u).length + dimSO n ≤ M := by
        simp only [basisWord, List.length_ofFn, M]; omega
      have hf' : IsCK ((basisWord u).length + dimSO n) f := hf.mono hlen
      have hrec : ∀ (L : List (SkewMat n)) {g : Ksub n → E},
          IsCK (L.length + dimSO n) g → IsCK (dimSO n) (lieKw L g) := by
        intro L
        induction L with
        | nil => intro g hg; simpa [lieKw_nil] using hg
        | cons X L ih =>
          intro g hg
          rw [lieKw_cons]
          have h1 : IsCK (L.length + (dimSO n + 1)) g := by
            have : L.length + (dimSO n + 1) = (X :: L).length + dimSO n := by simp; omega
            exact this ▸ hg
          have hstep : ∀ (L' : List (SkewMat n)) {r : ℕ} {g' : Ksub n → E},
              IsCK (L'.length + r) g' → IsCK r (lieKw L' g') := by
            intro L'
            induction L' with
            | nil => intro r g' hg'; simpa [lieKw_nil] using hg'
            | cons X' L' ih' =>
              intro r g' hg'
              rw [lieKw_cons]
              have heq' : L'.length + (r + 1) = (X' :: L').length + r := by simp; omega
              have hih' : IsCK (r + 1) (lieKw L' g') := ih' (heq' ▸ hg')
              exact hih'.2.2.2.2 X'
          exact (hstep L h1).2.2.2.2 X
      exact hrec (basisWord u) hf'
    refine ciSup_le fun k₀ => ?_
    have hpt := h0 (lieKw (basisWord u) f) hck_u k₀
    have hsum_le : (∑ d ∈ Finset.range (dimSO n + 1), ∑ v : Fin d → SkewIdx n,
          (∫ k : Ksub n, ‖lieKw (basisWord v) (lieKw (basisWord u) f) k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ)) ≤
        ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
          (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
      let embD : ℕ ↪ ℕ := ⟨fun d => d + a, fun _ _ h => Nat.add_right_cancel h⟩
      have hsubD : (Finset.range (dimSO n + 1)).map embD ⊆ Finset.range (M + 1) := by
        intro j hj
        rw [Finset.mem_map] at hj
        obtain ⟨d, hd, rfl⟩ := hj
        rw [Finset.mem_range] at hd ⊢
        change d + a < m + dimSO n + 1
        omega
      calc ∑ d ∈ Finset.range (dimSO n + 1), ∑ v : Fin d → SkewIdx n,
              (∫ k : Ksub n, ‖lieKw (basisWord v) (lieKw (basisWord u) f) k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ)
          ≤ ∑ d ∈ Finset.range (dimSO n + 1), ∑ w : Fin (d + a) → SkewIdx n,
              (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            let embW : (Fin d → SkewIdx n) ↪ (Fin (d + a) → SkewIdx n) :=
              ⟨fun v => Fin.append v u, fun v₁ v₂ heq => by
                funext i
                have h := congrFun heq (Fin.castAdd a i)
                simpa only [Fin.append_left] using h⟩
            have heq_w : ∀ v : Fin d → SkewIdx n,
                lieKw (basisWord v) (lieKw (basisWord u) f) = lieKw (basisWord (embW v)) f := fun v => by
              have hlist : basisWord (embW v) = basisWord v ++ basisWord u := by
                unfold basisWord
                rw [← List.ofFn_fin_append]
                congr 1
                funext q
                refine Fin.addCases
                  (fun i => by
                    change skewBasis n (Fin.append v u (Fin.castAdd a i)) = _
                    simp only [Fin.append_left])
                  (fun j => by
                    change skewBasis n (Fin.append v u (Fin.natAdd d j)) = _
                    simp only [Fin.append_right]) q
              rw [hlist]
              unfold lieKw
              rw [List.foldr_append]
            simp_rw [heq_w]
            rw [← Finset.sum_map Finset.univ embW (fun w =>
              (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ))]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
        _ = ∑ j ∈ (Finset.range (dimSO n + 1)).map embD, ∑ w : Fin j → SkewIdx n,
              (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
            rw [Finset.sum_map]
            rfl
        _ ≤ ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
              (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubD
              (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
                Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
    exact hpt.trans (mul_le_mul_of_nonneg_left hsum_le hC₀)
  set RHS : ℝ := C₀ * ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
    (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ)
  have hT_eq : (T : ℝ) * RHS =
      ∑ a ∈ Finset.range (m + 1), ∑ _u : Fin a → SkewIdx n, RHS := by
    simp [T, Finset.sum_mul, Nat.cast_sum]
  calc cmNorm m f
      ≤ ∑ a ∈ Finset.range (m + 1), ∑ _u : Fin a → SkewIdx n, RHS :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun u _ => hsingle a ha u
    _ = (T : ℝ) * RHS := hT_eq.symm
    _ = ((T : ℝ) * C₀) * ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
          (∫ k : Ksub n, ‖lieKw (basisWord w) f k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
        dsimp only [RHS]; ring

theorem exists_cmNorm_le_L2_lieK (n m : ℕ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (h : Ksub n → ℂ), IsCK M h →
        cmNorm m h ≤ C * ∑ j ∈ Finset.range (M + 1), ∑ w : Fin j → SkewIdx n,
          (∫ k : Ksub n, ‖lieKw (basisWord w) h k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) := by
  obtain ⟨M, C, hC, _, h⟩ := exists_cmNorm_le_L2_lieK_vec n m
  exact ⟨M, C, hC, fun f hf => h f hf⟩

end CompactLieSobolev

end Selberg.Induction.ArchSobolev
