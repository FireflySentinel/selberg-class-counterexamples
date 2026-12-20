module

public import SelbergOrthogonality.Induction.ArchInduced
public import SelbergOrthogonality.Induction.ArchSobolev

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix Filter Topology
open scoped ContDiff
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchKFinite Selberg.Induction.ArchSobolev
open Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchInduced

variable {n : ℕ} {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}

def radialValue (v : IndSmooth n A hdim) (s : SignChoice A) (r : ℝ) (k : Ksub n) : ℂ :=
  (v k.1).toFun s (fun _ => (r : ℂ))

def RadialLieIdentity (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) : Prop :=
  ∀ (s : SignChoice A), ∃ (Y : SkewMat n) (a b : ℂ),
    ∀ (v : IndSmooth n A hdim) (k : Ksub n) (r : ℝ), r ∈ Ico (1 / 2 : ℝ) 1 →
    HasDerivAt (fun t : ℝ => radialValue v s t k)
      ((a * radialValue v s r k + b * leftLieK Y (radialValue v s r) k) / (r : ℂ)) r

private def radialSign (b : Bool) : ℝ := if b then 1 else -1

private def radialLevi (s : SignChoice A) (t : ℝ) : LeviG (blockDim A) :=
  fun i => if hi : blockDim A i = 2 then
    castGL hi.symm (discRot2 (radialSign (s ⟨i, hi⟩) * t))
  else 1

private theorem castGL_symm_cancel {a b : ℕ} (h : a = b) (g : GL (Fin b) ℝ) :
    castGL h (castGL h.symm g) = g := by
  subst h
  rfl

private theorem castGL_preserves_Ksub {a b : ℕ} (h : a = b) {g : GL (Fin a) ℝ}
    (hg : g ∈ Ksub a) : castGL h g ∈ Ksub b := by
  subst h
  exact hg

private theorem radialLevi_mem_K (s : SignChoice A) (t : ℝ) (i : Fin A.length) :
    radialLevi s t i ∈ Ksub (blockDim A i) := by
  unfold radialLevi
  split_ifs with hi
  · exact castGL_preserves_Ksub _ (rot2_mem_Ksub _)
  · exact (Ksub (blockDim A i)).one_mem

private theorem radialLevi_two (s : SignChoice A) (t : ℝ) (i : TwoIdx A) :
    leviTwo (radialLevi s t) i = discRot2 (radialSign (s i) * t) := by
  rw [leviTwo, radialLevi, dite_eq_left i.2, castGL_symm_cancel]

private theorem radialLevi_oneChar (s : SignChoice A) (t : ℝ) : oneChar A (radialLevi s t) = 1 := by
  unfold oneChar
  refine Finset.prod_eq_one fun i _ => ?_
  have hi : blockDim A i.1 ≠ 2 := by have := i.2; omega
  have hval : leviOne (radialLevi s t) i = 1 := by
    unfold leviOne radialLevi
    rw [dite_eq_right hi, map_one]
    simp
  rw [hval, sgnR_one, Complex.ofReal_one, one_pow]

private theorem conj_exp_I_mul (t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * t)) = Complex.exp (-(Complex.I * t)) := by
  rw [← Complex.exp_conj]
  simp

private theorem radial_diskDen (b : Bool) (t : ℝ) (w : ℂ) :
    diskDenB b (discRot2 (radialSign b * t)) w = Complex.exp (-(Complex.I * t)) := by
  cases b <;> simp [radialSign, diskDenB, diskDenM, diskDenP, alphaG_rot2, betaG_rot2, conj_exp_I_mul]

private theorem radial_diskMob (b : Bool) (t : ℝ) (w : ℂ) :
    diskMobB b (discRot2 (radialSign b * t)) w = Complex.exp (2 * Complex.I * t) * w := by
  have hm : diskMobB b (discRot2 (radialSign b * t)) w =
      (Complex.exp (Complex.I * t) * w) / diskDenB b (discRot2 (radialSign b * t)) w := by
    have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * t))) = Complex.exp (Complex.I * t) := by
      simpa using conj_exp_I_mul (-t)
    cases b
    · simp [radialSign, diskMobB, diskDenB, diskMobM, alphaG_rot2, betaG_rot2, hconj]
    · simp [radialSign, diskMobB, diskDenB, diskMobP, alphaG_rot2, betaG_rot2]
  rw [hm, radial_diskDen, Complex.exp_neg, div_inv_eq_mul, mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

private def radialWeight (A : List WeilBlock) : ℂ := ∑ i : TwoIdx A, (twoWeight A i : ℂ)

private theorem sigmaM_radial (s : SignChoice A) (t : ℝ) (F : SmoothLevi A) (w : PolyVar A)
    (hw : ‖w‖ ≤ 1) :
    (sigmaM A (radialLevi s t) F).toFun s w =
      Complex.exp (Complex.I * radialWeight A * t) *
        F.toFun s (fun i => Complex.exp (2 * Complex.I * t) * w i) := by
  have hdet (i : TwoIdx A) : matDet (leviTwo (radialLevi s t) i) = 1 := by
    rw [radialLevi_two, matDet_rot2]
  have harg (i : TwoIdx A) : posify2 (leviTwo (radialLevi s t) i) =
      discRot2 (radialSign (s i) * t) := by
    rw [posify2, ite_eq_left (by rw [hdet]; exact zero_lt_one), radialLevi_two]
  have hflip : (fun i => flip2 (leviTwo (radialLevi s t) i) (s i)) = s := by
    funext i
    simp [flip2, hdet]
  have hfac (i : TwoIdx A) :
      ((|matDet (leviTwo (radialLevi s t) i)| ^ ((twoWeight A i : ℝ) / 2) : ℝ) : ℂ) *
          epsSign2 (twoWeight A i) (leviTwo (radialLevi s t) i) *
          (diskDenB (s i) (posify2 (leviTwo (radialLevi s t) i)) (w i) ^ twoWeight A i)⁻¹ =
        Complex.exp (Complex.I * (twoWeight A i : ℂ) * t) := by
    rw [harg, radial_diskDen, epsSign2, hdet,
      ite_eq_left zero_lt_one, abs_one, Real.one_rpow, Complex.ofReal_one, one_mul, one_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    ring
  simp only [sigmaM, ite_eq_left hw, radialLevi_oneChar, one_mul, hflip, hfac]
  simp only [harg, radial_diskMob]
  rw [← Complex.exp_sum]
  congr 2
  simp only [radialWeight, Finset.mul_sum, Finset.sum_mul]

private def radialJ : MatG 2 := !![0, -1; 1, 0]

private theorem radialJ_skew : radialJᵀ = -radialJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [radialJ]

private def radialBlock (s : SignChoice A) (i : Fin A.length) : MatG (blockDim A i) :=
  if hi : blockDim A i = 2 then
    Matrix.of (fun a b => radialSign (s ⟨i, hi⟩) * radialJ (Fin.cast hi a) (Fin.cast hi b))
  else 0

private theorem radialBlock_skew (s : SignChoice A) (i : Fin A.length) :
    (radialBlock s i)ᵀ = -radialBlock s i := by
  unfold radialBlock
  split_ifs with hi
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    have h := congrFun (congrFun radialJ_skew (Fin.cast hi a)) (Fin.cast hi b)
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [h, mul_neg]
  · simp

private def radialGenerator (s : SignChoice A) (hdim : (A.map WeilBlock.dim).sum = n) : SkewMat n :=
  ⟨blockDiagMat (sum_blockDim hdim) (radialBlock s), by
    change (blockDiagMat (sum_blockDim hdim) (radialBlock s))ᵀ =
      -(blockDiagMat (sum_blockDim hdim) (radialBlock s))
    rw [blockDiagMat_transpose]
    apply Matrix.ext
    intro a b
    let hd := sum_blockDim hdim
    obtain ⟨⟨i, a⟩, rfl⟩ := (blockEquiv (blockDim A) hd).surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockEquiv (blockDim A) hd).surjective b
    by_cases hij : i = j
    · subst j
      rw [Matrix.neg_apply, blockDiagMat_apply_same, blockDiagMat_apply_same, radialBlock_skew]
      rfl
    · rw [Matrix.neg_apply, blockDiagMat_apply_ne hd _ hij, blockDiagMat_apply_ne hd _ hij, neg_zero]⟩

private theorem discRot2_hasDerivAt_entry (c : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (discRot2 (c * t) : MatG 2) i j) (c * radialJ i j) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hsin := (Real.hasDerivAt_sin (c * 0)).comp 0 hlin
  have hcos := (Real.hasDerivAt_cos (c * 0)).comp 0 hlin
  fin_cases i <;> fin_cases j
  · simpa [discRot2, discRot2Mat, radialJ, Function.comp_def] using hcos
  · have hneg := hsin.neg
    have he : (-(Real.sin ∘ fun t : ℝ => c * t)) = fun t : ℝ => -Real.sin (c * t) := rfl
    rw [he] at hneg
    simpa [discRot2, discRot2Mat, radialJ] using hneg
  · simpa [discRot2, discRot2Mat, radialJ, Function.comp_def] using hsin
  · simpa [discRot2, discRot2Mat, radialJ, Function.comp_def] using hcos

private theorem radialLevi_hasDerivAt_entry (s : SignChoice A) (i : Fin A.length)
    (a b : Fin (blockDim A i)) :
    HasDerivAt (fun t : ℝ => (radialLevi s t i : MatG (blockDim A i)) a b)
      (radialBlock s i a b) 0 := by
  by_cases hi : blockDim A i = 2
  · simpa only [radialLevi, radialBlock, dite_eq_left hi, castGL_entry, Matrix.of_apply]
      using discRot2_hasDerivAt_entry (radialSign (s ⟨i, hi⟩)) (Fin.cast hi a) (Fin.cast hi b)
  · simpa only [radialLevi, radialBlock, dite_eq_right hi, Matrix.zero_apply, Units.val_one] using
      hasDerivAt_const (0 : ℝ) ((1 : MatG (blockDim A i)) a b)

private theorem radialLevi_zero (s : SignChoice A) : radialLevi s 0 = 1 := by
  funext i
  unfold radialLevi
  split_ifs with hi
  · rw [mul_zero, show discRot2 0 = 1 by
      apply Units.ext
      ext a b
      fin_cases a <;> fin_cases b <;> simp [discRot2, discRot2Mat], map_one]
    rfl
  · rfl

private def radialCurve (s : SignChoice A) (hdim : (A.map WeilBlock.dim).sum = n)
    (t : ℝ) : GL (Fin n) ℝ := blockDiagGL (sum_blockDim hdim) (radialLevi s t)

private theorem radialCurve_zero (s : SignChoice A) (hdim : (A.map WeilBlock.dim).sum = n) :
    radialCurve s hdim 0 = 1 := by
  rw [radialCurve, radialLevi_zero, map_one]

private theorem radialCurve_hasDerivAt_entry (s : SignChoice A) (hdim : (A.map WeilBlock.dim).sum = n)
    (a b : Fin n) : HasDerivAt (fun t : ℝ => (radialCurve s hdim t : MatG n) a b)
      ((radialGenerator s hdim).1 a b) 0 := by
  let hd := sum_blockDim hdim
  have hcurve (t : ℝ) (u v : Fin n) : (radialCurve s hdim t : MatG n) u v =
      blockDiagMat hd (fun l => (radialLevi s t l : MatG _)) u v := rfl
  have hgen (u v : Fin n) : (radialGenerator s hdim).1 u v =
      blockDiagMat hd (radialBlock s) u v := rfl
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockEquiv (blockDim A) hd).surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := (blockEquiv (blockDim A) hd).surjective b
  simp_rw [hcurve, hgen]
  by_cases hij : i = j
  · subst j
    simp_rw [blockDiagMat_apply_same]
    exact radialLevi_hasDerivAt_entry s i a b
  · simp_rw [blockDiagMat_apply_ne hd _ hij]
    exact hasDerivAt_const 0 0

private theorem radialCurve_mul_hasDerivAt (s : SignChoice A) (hdim : (A.map WeilBlock.dim).sum = n)
    (k : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => toMat (radialCurve s hdim t * k).1)
      (toMat ((radialGenerator s hdim).1 * k.1)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  simp only [toMat, Units.val_mul, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (radialCurve_hasDerivAt_entry s hdim i l).mul_const (k.1 l j)

private theorem expK_mul_hasDerivAt (Y : SkewMat n) (k : Ksub n) :
    HasDerivAt (fun t : ℝ => toMat (expK (t • Y) * k).1.1) (toMat (Y.1 * k.1.1)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  simp only [toMat, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (hasDerivAt_exp_entry Y.1 i l).mul_const (k.1.1 l j)

private theorem radialCurve_action (v : IndSmooth n A hdim) (s : SignChoice A) (t : ℝ)
    (k : Ksub n) (w : PolyVar A) (hw : ‖w‖ ≤ 1) :
    (v (radialCurve s hdim t * k.1)).toFun s w =
      Complex.exp (Complex.I * radialWeight A * t) *
        (v k.1).toFun s (fun i => Complex.exp (2 * Complex.I * t) * w i) := by
  let p : Psub (blockDim A) (sum_blockDim hdim) :=
    ⟨radialCurve s hdim t, blockDiagGL_mem_Psub _ _⟩
  have hp : (p : GL (Fin n) ℝ) ∈ Ksub n := blockDiagGL_mem_Ksub _ (radialLevi_mem_K s t)
  have hproj : leviProj (sum_blockDim hdim) p = radialLevi s t := leviProj_blockDiagGL _ _
  have he := v.equiv p k.1
  rw [modCharP_eq_one_of_mem_Ksub _ hp, Real.sqrt_one, Complex.ofReal_one, one_smul, hproj] at he
  change v (radialCurve s hdim t * k.1) = _ at he
  rw [he]
  exact sigmaM_radial s t (v k.1) w hw

private theorem radialCurve_deriv_eq_leftLieK (v : IndSmooth n A hdim) (s : SignChoice A)
    (k : Ksub n) (r : ℝ) (hw : (fun _ : TwoIdx A => (r : ℂ)) ∈ Metric.ball 0 1) :
    deriv (fun t : ℝ => (v (radialCurve s hdim t * k.1)).toFun s (fun _ => (r : ℂ))) 0 =
      leftLieK (radialGenerator s hdim) (radialValue v s r) k := by
  let w : PolyVar A := fun _ => (r : ℂ)
  let Y := radialGenerator s hdim
  let γ (t : ℝ) := toMat (radialCurve s hdim t * k.1).1
  let η (t : ℝ) := toMat (expK (t • Y) * k).1.1
  have hγ₀ : γ 0 = toMat k.1.1 := by simp [γ, radialCurve_zero]
  have hη₀ : η 0 = toMat k.1.1 := by simp [η, expK_zero]
  have hpt : (toMat k.1.1, w) ∈ unitSet n ×ˢ Metric.ball (0 : PolyVar A) 1 :=
    ⟨toMat_mem k.1, hw⟩
  have hv : ContDiffAt ℝ ∞ (extInd A v s) (toMat k.1.1, w) :=
    ((v.smooth s).mono (Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall)).contDiffAt
      ((isOpen_unitSet.prod Metric.isOpen_ball).mem_nhds hpt)
  have hmap : ContDiffAt ℝ ∞ (fun M : MatFun n => (M, w)) (toMat k.1.1) :=
    contDiffAt_id.prodMk contDiffAt_const
  have hF : DifferentiableAt ℝ (fun M : MatFun n => extInd A v s (M, w)) (toMat k.1.1) := by
    simpa only [Function.comp_def] using
      (hv.comp (toMat k.1.1) hmap).differentiableAt (by simp)
  have hγ := radialCurve_mul_hasDerivAt s hdim k.1
  have hη := expK_mul_hasDerivAt Y k
  change HasDerivAt γ (toMat (Y.1 * k.1.1)) 0 at hγ
  change HasDerivAt η (toMat (Y.1 * k.1.1)) 0 at hη
  have hFγ := hF.hasFDerivAt
  have hFη := hF.hasFDerivAt
  rw [← hγ₀] at hFγ
  rw [← hη₀] at hFη
  have hcγ := hFγ.comp_hasDerivAt 0 hγ
  have hcη := hFη.comp_hasDerivAt 0 hη
  have heγ : ((fun M : MatFun n => extInd A v s (M, w)) ∘ γ) =
      fun t : ℝ => (v (radialCurve s hdim t * k.1)).toFun s (fun _ => (r : ℂ)) :=
    funext fun t => extInd_toMat A v s (radialCurve s hdim t * k.1) w
  have heη : ((fun M : MatFun n => extInd A v s (M, w)) ∘ η) =
      fun t : ℝ => radialValue v s r (expK (t • Y) * k) :=
    funext fun t => extInd_toMat A v s (expK (t • Y) * k).1 w
  rw [heγ, hγ₀] at hcγ
  rw [heη, hη₀] at hcη
  exact hcγ.deriv.trans hcη.deriv.symm

private theorem hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private theorem hasDerivAt_exp_mul_ofReal_zero (c : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * t)) c 0 := by
  simpa using ((hasDerivAt_ofReal_id 0).const_mul c).cexp

theorem radialLieIdentity (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) :
    RadialLieIdentity A hdim := by
  intro s
  refine ⟨radialGenerator s hdim, -radialWeight A / 2, (2 * Complex.I)⁻¹, ?_⟩
  intro v k r hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  let w : PolyVar A := fun _ => (r : ℂ)
  have hw : w ∈ Metric.ball 0 1 := mem_ball_polyVar_iff.mpr fun i => by
    simpa [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr.2
  let F := (v k.1).toFun s
  have hF : DifferentiableAt ℂ F w := ((v k.1).holo s).differentiableAt
    (Metric.isOpen_ball.mem_nhds hw)
  let D := fderiv ℂ F w
  let e : PolyVar A := fun _ => 1
  let d := D e
  have hFr : HasDerivAt (fun t : ℝ => radialValue v s t k) d r := by
    have hd : HasDerivAt (fun t : ℝ => fun _ : TwoIdx A => (t : ℂ)) e r :=
      hasDerivAt_pi.mpr fun _ => hasDerivAt_ofReal_id r
    exact (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hd
  let c : ℂ := 2 * Complex.I * r
  have hθ : HasDerivAt (fun t : ℝ => fun i : TwoIdx A => Complex.exp (2 * Complex.I * t) * w i)
      (c • e) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa [w, c, e] using (hasDerivAt_exp_mul_ofReal_zero (2 * Complex.I)).mul_const (r : ℂ)
  have hθ0 : (fun i : TwoIdx A => Complex.exp (2 * Complex.I * (0 : ℝ)) * w i) = w := by simp
  have hFθ := hF.hasFDerivAt.restrictScalars ℝ
  rw [← hθ0] at hFθ
  have hrot := hFθ.comp_hasDerivAt 0 hθ
  rw [hθ0] at hrot
  change HasDerivAt (fun t : ℝ => F (fun i => Complex.exp (2 * Complex.I * t) * w i))
    (D (c • e)) 0 at hrot
  rw [map_smul] at hrot
  have hp := (hasDerivAt_exp_mul_ofReal_zero (Complex.I * radialWeight A)).mul hrot
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, smul_eq_mul] at hp
  have hwle : ‖w‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hc := hp.congr_of_eventuallyEq (Eventually.of_forall fun t => radialCurve_action v s t k w hwle)
  have hLie := (radialCurve_deriv_eq_leftLieK v s k r hw).symm.trans hc.deriv
  convert hFr using 1
  rw [hLie]
  change (-radialWeight A / 2 * F w + (2 * Complex.I)⁻¹ *
    (Complex.I * radialWeight A * F w + c * d)) / (r : ℂ) = d
  dsimp only [c]
  field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hr0.ne']
  ring

end Selberg.Induction.ArchInduced
