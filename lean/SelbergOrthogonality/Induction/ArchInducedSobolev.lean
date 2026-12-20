module

public import SelbergOrthogonality.Induction.ArchWhittakerBounds
public import SelbergOrthogonality.Induction.ArchRadialLie
public import SelbergOrthogonality.Induction.ArchRadialEstimate
public import SelbergOrthogonality.Induction.ArchBergmanEvaluation

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory Set Filter
open scoped ContDiff
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchInduced
open Selberg.Induction.ArchKFinite
open Selberg.Induction.ArchIndGK
open Selberg.Induction.ArchSobolev

namespace Selberg.Induction.ArchWhittakerProjection

variable {n : ℕ} {A : List WeilBlock}

def InducedSobolevBound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) : Prop :=
  ∀ m : ℕ, ∃ (S : Finset (List (MatG n))) (C : ℝ), 0 ≤ C ∧
    ∀ v : IndHilbert n A hdim hwt,
    cmNorm m (fun k : Ksub n => embedPS A hdim v.val k.1) ≤
      C * ∑ w ∈ S, ‖indHilbertWord w v‖

variable {hdim : (A.map WeilBlock.dim).sum = n}
  {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}

private theorem radialPoint_mem_closedBall (A : List WeilBlock) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (fun _ : TwoIdx A => (r : ℂ)) ∈ Metric.closedBall (0 : PolyVar A) 1 := by
  rw [mem_closedBall_polyVar_iff]
  intro i
  simpa only [Complex.norm_real, Real.norm_of_nonneg hr₀] using hr₁

private theorem lieK_radialValue (Y : SkewMat n) (v : IndHilbert n A hdim hwt)
    (s : SignChoice A) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    lieK Y (radialValue v.val s r) = radialValue (lieInfHilbert Y.1 v).val s r := by
  funext k
  change R Y.1 (fun g => (v.val g).toFun s (fun _ => (r : ℂ))) k.1 =
    (lieInf Y.1 v.val k.1).toFun s (fun _ => (r : ℂ))
  exact (lieInf_toFun_eq_R Y.1 v.val k.1 s (radialPoint_mem_closedBall A hr₀ hr₁)).symm

private theorem lieKw_radialValue (L : List (SkewMat n)) (v : IndHilbert n A hdim hwt)
    (s : SignChoice A) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    lieKw L (radialValue v.val s r) =
      radialValue (indHilbertWord (L.map Subtype.val) v).val s r := by
  induction L with
  | nil => rfl
  | cons Y L ih =>
    rw [lieKw_cons, ih, List.map_cons, indHilbertWord, LinearMap.comp_apply, lieK_radialValue Y _ s hr₀ hr₁]

private theorem lieKw_embedPS (L : List (SkewMat n)) (v : IndHilbert n A hdim hwt) :
    lieKw L (fun k : Ksub n => embedPS A hdim v.val k.1) =
      fun k : Ksub n => embedPS A hdim (indHilbertWord (L.map Subtype.val) v).val k.1 := by
  induction L with
  | nil => rfl
  | cons Y L ih =>
    rw [lieKw_cons, ih, List.map_cons, indHilbertWord, LinearMap.comp_apply]
    funext k
    change R Y.1 (embedPS A hdim (indHilbertWord (L.map Subtype.val) v).val) k.1 =
      embedPS A hdim (lieInf Y.1 (indHilbertWord (L.map Subtype.val) v).val) k.1
    rw [embedPS_lieInf]

private theorem isCK_radialValue (v : IndHilbert n A hdim hwt) (s : SignChoice A)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) : IsCK m (radialValue v.val s r) :=
  (show SmoothVec (fun g => (v.val g).toFun s (fun _ => (r : ℂ))) from
    smooth_eval_ind v.val s (radialPoint_mem_closedBall A hr₀ hr₁)).isCK_restrict m

private theorem radialValue_l2_le (p : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (F : SmoothLevi A) (s : SignChoice A) (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
      ‖F.toFun s (fun _ => (r : ℂ))‖ ≤ C * Real.sqrt (innerM A F F).re / (1 - r) ^ p)
    (v : IndHilbert n A hdim hwt) (s : SignChoice A) {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
    (∫ k : Ksub n, ‖radialValue v.val s r k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) ≤
      (C / (1 - r) ^ p) * ‖v‖ := by
  let d := C / (1 - r) ^ p
  have hd : 0 ≤ d := div_nonneg hC (pow_nonneg (sub_nonneg.mpr hr.2.le) _)
  have hn : ∀ k : Ksub n, ‖radialValue v.val s r k‖ ^ 2 ≤ d ^ 2 * (innerM A (v.val k) (v.val k)).re := by
    intro k
    have h0 := hB (v.val k) s r hr
    have h1 : ‖radialValue v.val s r k‖ ≤ d * Real.sqrt (innerM A (v.val k) (v.val k)).re := by
      calc ‖radialValue v.val s r k‖ ≤ C * Real.sqrt (innerM A (v.val k) (v.val k)).re / (1 - r) ^ p := h0
        _ = _ := by dsimp [d]; ring
    rw [← Real.sq_sqrt (innerM_self_nonneg hwt (v.val k)), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 _
  have hcont : Continuous (fun k : Ksub n => innerM A (v.val k) (v.val k)) :=
    (continuous_innerM_ind hwt v.val v.val).comp continuous_subtype_val
  have hc : Continuous (radialValue v.val s r) :=
    (isCK_radialValue v s (by linarith [hr.1]) hr.2.le 0).continuous
  have hI := integral_mono (μ := haarK n)
    ((hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (Complex.continuous_re.comp hcont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hn
  change (∫ k : Ksub n, ‖radialValue v.val s r k‖ ^ 2 ∂haarK n) ≤
    ∫ k : Ksub n, d ^ 2 * (innerM A (v.val k) (v.val k)).re ∂haarK n at hI
  rw [integral_const_mul] at hI
  have hinner : (∫ k : Ksub n, (innerM A (v.val k) (v.val k)).re ∂haarK n) = ‖v‖ ^ 2 := by
    rw [IndHilbert.norm_sq_eq]
    exact integral_re (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hinner] at hI
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hI).trans_eq (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hd (norm_nonneg v))])

private def basisMatWord {j : ℕ} (w : Fin j → SkewIdx n) : List (MatG n) :=
  (basisWord w).map Subtype.val

private def basisMatWords (n D : ℕ) : Finset (List (MatG n)) := by
  classical
  exact (Finset.range (D + 1)).biUnion fun j => Finset.univ.image (basisMatWord (n := n) (j := j))

private theorem basisMatWord_mem {D j : ℕ} (hj : j ≤ D) (w : Fin j → SkewIdx n) :
    basisMatWord w ∈ basisMatWords n D := by
  classical
  unfold basisMatWords
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_image_of_mem _ (mem_univ w)⟩

private theorem exists_cmNorm_radialValue_le (p m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (F : SmoothLevi A) (s : SignChoice A) (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
      ‖F.toFun s (fun _ => (r : ℂ))‖ ≤ C * Real.sqrt (innerM A F F).re / (1 - r) ^ p) :
    ∃ (S : Finset (List (MatG n))) (K : ℝ), 0 ≤ K ∧
      ∀ (v : IndHilbert n A hdim hwt) (s : SignChoice A) (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
        cmNorm m (radialValue v.val s r) ≤ (K * ∑ w ∈ S, ‖indHilbertWord w v‖) / (1 - r) ^ p := by
  obtain ⟨D, C₀, hC₀, hSob⟩ := exists_cmNorm_le_L2_lieK n m
  let T : ℕ := ∑ j ∈ Finset.range (D + 1), Fintype.card (Fin j → SkewIdx n)
  let S := basisMatWords n D
  refine ⟨S, C₀ * T * C, by positivity, ?_⟩
  intro v s r hr
  have hr₀ : 0 ≤ r := by linarith [hr.1]
  let N := ∑ w ∈ S, ‖indHilbertWord w v‖
  let d := C / (1 - r) ^ p
  have hd : 0 ≤ d := div_nonneg hC (pow_nonneg (sub_nonneg.mpr hr.2.le) _)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (D + 1)) (w : Fin j → SkewIdx n) :
      (∫ k : Ksub n, ‖lieKw (basisWord w) (radialValue v.val s r) k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) ≤ d * N := by
    rw [lieKw_radialValue _ v s hr₀ hr.2.le]
    refine (radialValue_l2_le p hC hB (indHilbertWord (basisMatWord w) v) s hr).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun W => ‖indHilbertWord W v‖)
      (fun _ _ => norm_nonneg _)
      (basisMatWord_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) w)) hd
  calc cmNorm m (radialValue v.val s r)
      ≤ C₀ * ∑ j ∈ Finset.range (D + 1), ∑ w : Fin j → SkewIdx n,
        (∫ k : Ksub n, ‖lieKw (basisWord w) (radialValue v.val s r) k‖ ^ 2 ∂haarK n) ^ (1 / 2 : ℝ) :=
        hSob _ (isCK_radialValue v s hr₀ hr.2.le D)
    _ ≤ C₀ * ∑ j ∈ Finset.range (D + 1), ∑ _w : Fin j → SkewIdx n, d * N :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => hterm j hj w) hC₀
    _ = (C₀ * T * C * N) / (1 - r) ^ p := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum]
      dsimp [T, d]
      ring

private theorem exists_norm_adjoint_word_le (Y : SkewMat n) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Ksub n → ℂ), IsCK m f →
      ∀ (j : ℕ), j ≤ m → ∀ k : Ksub n,
        ‖lieKw (List.replicate j (AdK k Y)) f k‖ ≤ K * cmNorm m f := by
  let A₀ (p : SkewIdx n) : Ksub n → ℂ := fun k => ((AdK k Y).1 p.1.1 p.1.2 : ℂ)
  let L : ℝ := 1 + ∑ p : SkewIdx n, cmNorm 0 (A₀ p)
  have hL : 1 ≤ L := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => cmNorm_nonneg 0 (A₀ p))
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let T : ℕ := ∑ j ∈ Finset.range (m + 1), Fintype.card (Fin j → SkewIdx n)
  refine ⟨(T : ℝ) * L ^ m, by positivity, ?_⟩
  intro f hf j hj k
  let X : Fin j → SkewMat n := fun _ => AdK k Y
  have hX : List.ofFn X = List.replicate j (AdK k Y) := List.ofFn_const _ _
  rw [← hX, lieKw_expand (hf.mono hj) X]
  have hcoeff (p : SkewIdx n) : |(AdK k Y).1 p.1.1 p.1.2| ≤ L := by
    have h := norm_lieKw_le_cmNorm (m := 0) (d := 0) le_rfl
      (isCK_AdK_entry Y p.1.1 p.1.2 0) Fin.elim0 k
    have h' : |(AdK k Y).1 p.1.1 p.1.2| ≤ cmNorm 0 (A₀ p) := by
      simpa [basisWord, lieKw_nil, A₀, Complex.norm_real, Real.norm_eq_abs] using h
    exact h'.trans ((Finset.single_le_sum (f := fun p => cmNorm 0 (A₀ p))
      (fun p _ => cmNorm_nonneg _ (A₀ p)) (Finset.mem_univ p)).trans (by dsimp [L]; linarith))
  have hcard : Fintype.card (Fin j → SkewIdx n) ≤ T :=
    Finset.single_le_sum (f := fun i => Fintype.card (Fin i → SkewIdx n))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ w : Fin j → SkewIdx n, ‖(∏ q : Fin j, (X q).1 (w q).1.1 (w q).1.2) •
        lieKw (List.ofFn fun q => skewBasis n (w q)) f k‖
      ≤ ∑ _w : Fin j → SkewIdx n, L ^ m * cmNorm m f := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        refine mul_le_mul ?_ (norm_lieKw_le_cmNorm hj hf w k) (norm_nonneg _) (pow_nonneg hL₀ _)
        calc ∏ q : Fin j, |(X q).1 (w q).1.1 (w q).1.2| ≤ ∏ _q : Fin j, L :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun q _ => hcoeff (w q))
          _ = L ^ j := by simp
          _ ≤ L ^ m := pow_le_pow_right₀ hL hj
    _ ≤ (T : ℝ) * L ^ m * cmNorm m f := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (pow_nonneg hL₀ _) (cmNorm_nonneg _ _))

private theorem continuousOn_radialValue (v : IndHilbert n A hdim hwt) (s : SignChoice A) (k : Ksub n) :
    ContinuousOn (fun r : ℝ => radialValue v.val s r k) (Icc (1 / 2 : ℝ) 1) := by
  have hc : Continuous (fun r : ℝ => fun _ : TwoIdx A => (r : ℂ)) :=
    continuous_pi fun _ => Complex.continuous_ofReal
  exact ((v.val k.1).smooth s).continuousOn.comp hc.continuousOn
    (fun r hr => radialPoint_mem_closedBall A (by linarith [hr.1]) hr.2)

private theorem exists_norm_embedPS_le (hBerg : RadialBergmanBound A)
    (hLie : RadialLieIdentity A hdim) :
    ∃ (S : Finset (List (MatG n))) (C : ℝ), 0 ≤ C ∧
      ∀ (v : IndHilbert n A hdim hwt) (k : Ksub n),
        ‖embedPS A hdim v.val k.1‖ ≤ C * ∑ w ∈ S, ‖indHilbertWord w v‖ := by
  obtain ⟨p, C₀, hC₀, hB⟩ := hBerg
  obtain ⟨S, D, hD, hSob⟩ := exists_cmNorm_radialValue_le (hdim := hdim) (hwt := hwt) p (p + 1) hC₀.le hB
  have hsign : ∀ s : SignChoice A, ∃ C ≥ 0, ∀ (v : IndHilbert n A hdim hwt) (k : Ksub n),
      ‖radialValue v.val s 1 k‖ ≤ C * ∑ w ∈ S, ‖indHilbertWord w v‖ := by
    intro s
    obtain ⟨Y, a, b, hY⟩ := hLie s
    obtain ⟨K, hK, hword⟩ := exists_norm_adjoint_word_le Y (p + 1)
    obtain ⟨C₁, hC₁, hest⟩ := radialBoundaryEstimate p a b
    refine ⟨C₁ * K * D, by positivity, ?_⟩
    intro v k
    let Z := AdK k Y
    let vj (j : ℕ) := indHilbertWord (List.replicate j Z.1) v
    let F (j : ℕ) (r : ℝ) := radialValue (vj j).val s r k
    let N := ∑ w ∈ S, ‖indHilbertWord w v‖
    let M := K * D * N
    have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK hD) hN
    have hF₀ : F 0 = fun r => radialValue v.val s r k := rfl
    have hder (j : ℕ) (_ : j ≤ p) (r : ℝ) (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
        HasDerivAt (F j) ((a * F j r + b * F (j + 1) r) / (r : ℂ)) r := by
      have hr₀ : 0 ≤ r := by linarith [hr.1]
      have heq : leftLieK Y (radialValue (vj j).val s r) k = F (j + 1) r := by
        rw [leftLieK_eq_lieK_AdK, lieK_radialValue Z _ s hr₀ hr.2.le]
        simp only [F, vj, List.replicate_succ, indHilbertWord, LinearMap.comp_apply]
      simpa only [heq] using hY (vj j).val k r hr
    have hgrowth (j : ℕ) (hj : j ≤ p + 1) (r : ℝ) (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
        ‖F j r‖ ≤ M / (1 - r) ^ p := by
      have hr₀ : 0 ≤ r := by linarith [hr.1]
      have hjval : lieKw (List.replicate j Z) (radialValue v.val s r) k = F j r := by
        rw [lieKw_radialValue _ v s hr₀ hr.2.le, List.map_replicate]
      rw [← hjval]
      calc ‖lieKw (List.replicate j Z) (radialValue v.val s r) k‖
          ≤ K * cmNorm (p + 1) (radialValue v.val s r) :=
            hword _ (isCK_radialValue v s hr₀ hr.2.le (p + 1)) j hj k
        _ ≤ K * ((D * N) / (1 - r) ^ p) := mul_le_mul_of_nonneg_left (hSob v s r hr) hK
        _ = M / (1 - r) ^ p := by dsimp [M]; ring
    have hlim := hest F M hM (hF₀.symm ▸ continuousOn_radialValue v s k) hder hgrowth
    exact hlim.trans_eq (by dsimp [M]; ring)
  choose C hC hval using hsign
  refine ⟨S, ∑ s : SignChoice A, C s, Finset.sum_nonneg fun s _ => hC s, ?_⟩
  intro v k
  rw [embedPS_apply, evalOne]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => hval s v k)).trans_eq (Finset.sum_mul _ _ _).symm)

private theorem indHilbertWord_append (L W : List (MatG n)) (v : IndHilbert n A hdim hwt) :
    indHilbertWord L (indHilbertWord W v) = indHilbertWord (L ++ W) v := by
  induction L with
  | nil => rfl
  | cons X L ih => simp only [List.cons_append, indHilbertWord, LinearMap.comp_apply, ih]

theorem inducedSobolevBound (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) : InducedSobolevBound hdim hwt := by
  classical
  obtain ⟨S, C, hC, hv⟩ := exists_norm_embedPS_le (hwt := hwt) (radialBergmanBound hwt) (radialLieIdentity A hdim)
  intro m
  let U := S.biUnion fun L => (basisMatWords n m).image fun W => L ++ W
  let T : ℕ := ∑ j ∈ Finset.range (m + 1), Fintype.card (Fin j → SkewIdx n)
  refine ⟨U, T * (C * S.card), by positivity, ?_⟩
  intro v
  let N := ∑ L ∈ U, ‖indHilbertWord L v‖
  have hpoint : ∀ (j : ℕ), j ∈ Finset.range (m + 1) → ∀ (w : Fin j → SkewIdx n),
      (⨆ k : Ksub n, ‖lieKw (basisWord w) (fun x => embedPS A hdim v.val x.1) k‖) ≤ (C * S.card) * N := by
    intro j hj w
    refine ciSup_le fun k => ?_
    rw [lieKw_embedPS]
    refine (hv (indHilbertWord (basisMatWord w) v) k).trans ?_
    calc C * ∑ L ∈ S, ‖indHilbertWord L (indHilbertWord (basisMatWord w) v)‖
        ≤ C * ∑ _L ∈ S, N := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun L hL => ?_) hC
          rw [indHilbertWord_append]
          refine Finset.single_le_sum (f := fun W => ‖indHilbertWord W v‖) (fun _ _ => norm_nonneg _) ?_
          exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_image_of_mem _
            (basisMatWord_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) w)⟩
      _ = (C * S.card) * N := by simp [mul_assoc, nsmul_eq_mul]
  unfold ArchKFinite.cmNorm
  calc ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → SkewIdx n,
      ⨆ k : Ksub n, ‖lieKw (basisWord w) (fun x => embedPS A hdim v.val x.1) k‖
      ≤ ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → SkewIdx n, (C * S.card) * N :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => hpoint j hj w
    _ = (T * (C * S.card)) * N := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum]
      dsimp [T]
      ring

end Selberg.Induction.ArchWhittakerProjection
