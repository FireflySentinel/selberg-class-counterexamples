module

public import SelbergOrthogonality.Induction.ArchGL2Fourier
public import SelbergOrthogonality.Induction.ArchIndGK
public import SelbergOrthogonality.Induction.ArchJacquetWhittaker
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Complex Matrix MeasureTheory Set
open scoped ContDiff
open Selberg.Automorphic.Measure Selberg.Induction.ArchModel

namespace Selberg.Induction.ArchInduced

variable {n m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)

abbrev LeviNIdx := {p : OffIdx n // blockIdx (hdRev hd) p.1.1 = blockIdx (hdRev hd) p.1.2}

abbrev IsCrossBlock (p : OffIdx n) :=
  blockIdx (hdRev hd) p.1.1 < blockIdx (hdRev hd) p.1.2

theorem notCrossBlock_iff (p : OffIdx n) :
    ¬ IsCrossBlock hd p ↔ blockIdx (hdRev hd) p.1.1 = blockIdx (hdRev hd) p.1.2 := by
  constructor
  · intro h
    exact le_antisymm
      (le_of_not_gt fun h' => p.2.not_gt (lt_of_blockIdx_lt (hdRev hd) h'))
      (le_of_not_gt h)
  · exact fun h => h.not_lt

def crossBlockEquiv : {p : OffIdx n // IsCrossBlock hd p} ≃ OpenNIdx d hd where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, lt_of_blockIdx_lt (hdRev hd) p.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def withinBlockEquiv : {p : OffIdx n // ¬ IsCrossBlock hd p} ≃ LeviNIdx hd where
  toFun p := ⟨p.1, (notCrossBlock_iff hd p.1).mp p.2⟩
  invFun p := ⟨p.1, (notCrossBlock_iff hd p.1).mpr p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def openLeviNCoord :
    (OffIdx n → ℝ) ≃ᵐ (OpenNIdx d hd → ℝ) × (LeviNIdx hd → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OffIdx n => ℝ) (IsCrossBlock hd)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (crossBlockEquiv hd)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (withinBlockEquiv hd)))

theorem measurePreserving_openLeviNCoord :
    MeasurePreserving (openLeviNCoord hd) volume (volume.prod volume) :=
  ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (crossBlockEquiv hd)).prod
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (withinBlockEquiv hd))).comp
      (volume_preserving_piEquivPiSubtypeProd (fun _ : OffIdx n => ℝ) (IsCrossBlock hd))

theorem openLeviNCoord_fst_apply (u : OffIdx n → ℝ) (p : OpenNIdx d hd) :
    (openLeviNCoord hd u).1 p = u ⟨p.1, lt_of_blockIdx_lt (hdRev hd) p.2⟩ := rfl

theorem openLeviNCoord_snd_apply (u : OffIdx n → ℝ) (p : LeviNIdx hd) :
    (openLeviNCoord hd u).2 p = u p.1 := rfl

def leviNGL (y : LeviNIdx hd → ℝ) : NMOpen d hd :=
  ⟨unipGL (fun p => if h : blockIdx (hdRev hd) p.1.1 = blockIdx (hdRev hd) p.1.2
    then y ⟨p, h⟩ else 0),
    isUnipGL_unipGL _, fun i j hij => by
      rw [coe_unipGL]
      by_cases h : i < j
      · simp [unipMat, h, hij]
      · have hne : i ≠ j := fun e => hij (congrArg _ e)
        simp [unipMat, h, hne]⟩

theorem leviNGL_entry (y : LeviNIdx hd → ℝ) (i j : Fin n) :
    ((leviNGL hd y : NMOpen d hd).1 : MatG n) i j =
      if hij : i < j then
        if h : blockIdx (hdRev hd) i = blockIdx (hdRev hd) j then y ⟨⟨(i, j), hij⟩, h⟩ else 0
      else if i = j then 1 else 0 := rfl

theorem continuous_leviNGL_val :
    Continuous (fun y : LeviNIdx hd → ℝ => (leviNGL hd y).1) := by
  refine continuous_unipGL.comp (continuous_pi fun p => ?_)
  by_cases h : blockIdx (hdRev hd) p.1.1 = blockIdx (hdRev hd) p.1.2
  · simpa only [h, ↓reduceDIte] using
      (continuous_apply (⟨p, h⟩ : LeviNIdx hd))
  · simpa only [h, ↓reduceDIte] using (continuous_const : Continuous fun _ : LeviNIdx hd → ℝ => (0 : ℝ))

private def openLeviAction (y : LeviNIdx hd → ℝ) :
    Matrix (OpenNIdx d hd) (OpenNIdx d hd) ℝ :=
  fun p q => if q.1.2 = p.1.2 then ((leviNGL hd y).1 : MatG n) p.1.1 q.1.1 else 0

private theorem det_openLeviAction (y : LeviNIdx hd → ℝ) :
    (openLeviAction hd y).det = 1 := by
  refine det_eq_one_of_blockUnitriangular (fun p : OpenNIdx d hd => p.1.1) _ ?_ ?_
  · intro p q hpq
    dsimp only [openLeviAction]
    split_ifs
    · exact (leviNGL hd y).2.1.1 hpq
    · rfl
  · intro p q hpq
    change p.1.1 = q.1.1 at hpq
    by_cases hcol : q.1.2 = p.1.2
    · have heq : p = q := Subtype.ext (Prod.ext hpq hcol.symm)
      subst q
      simp [openLeviAction, (leviNGL hd y).2.1.2]
    · have hne : p ≠ q := fun hp => hcol (congrArg (fun a => a.1.2) hp.symm)
      simp [openLeviAction, hcol, hne]

private theorem measurePreserving_openLeviAction (y : LeviNIdx hd → ℝ) :
    MeasurePreserving (fun x => openLeviAction hd y *ᵥ x) volume volume := by
  have hdet := det_openLeviAction hd y
  let S := openLeviAction hd y
  refine ⟨(LinearMap.continuous_on_pi (Matrix.toLin' S)).measurable, ?_⟩
  change Measure.map (Matrix.toLin' S) volume = volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (show S.det ≠ 0 by rw [show S.det = 1 from hdet]; exact one_ne_zero),
    show S.det = 1 from hdet]
  simp

private theorem measurePreserving_openLeviAction_prod :
    MeasurePreserving
      (fun q : (OpenNIdx d hd → ℝ) × (LeviNIdx hd → ℝ) =>
        (openLeviAction hd q.2 *ᵥ q.1, q.2))
      (volume.prod volume) (volume.prod volume) := by
  let F := fun q : (OpenNIdx d hd → ℝ) × (LeviNIdx hd → ℝ) =>
    (openLeviAction hd q.2 *ᵥ q.1, q.2)
  have hentry : ∀ p q, Continuous (fun y : LeviNIdx hd → ℝ => openLeviAction hd y p q) := by
    intro p q
    by_cases h : q.1.2 = p.1.2
    · simp only [openLeviAction, h, ↓reduceIte]
      exact (continuous_entry p.1.1 q.1.1).comp (continuous_leviNGL_val hd)
    · simp [openLeviAction, h, continuous_const]
  have hm : Measurable F := by
    refine (Continuous.prodMk ?_ continuous_snd).measurable
    refine continuous_pi fun p => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun q _ =>
      ((hentry p q).comp continuous_snd).mul ((continuous_apply q).comp continuous_fst)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm hs, Measure.prod_apply_symm (hm hs)]
  refine lintegral_congr fun y => ?_
  have hslice : MeasurableSet ((fun x => (x, y)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  change volume ((fun x => openLeviAction hd y *ᵥ x) ⁻¹' ((fun x => (x, y)) ⁻¹' s)) =
    volume ((fun x => (x, y)) ⁻¹' s)
  have h := measurePreserving_openLeviAction hd y
  rw [← Measure.map_apply h.measurable hslice, h.map_eq]

private theorem openLeviAction_apply (x : OpenNIdx d hd → ℝ) (y : LeviNIdx hd → ℝ)
    (p : OpenNIdx d hd) :
    (openLeviAction hd y *ᵥ x) p =
      ((leviNGL hd y).1 * (openNGL hd x).1 : GL (Fin n) ℝ).val p.1.1 p.1.2 := by
  classical
  let i := p.1.1
  let j := p.1.2
  let D := ((leviNGL hd y).1 : MatG n)
  let P := fun k : Fin n => blockIdx (hdRev hd) k < blockIdx (hdRev hd) j
  let s := Finset.univ.filter P
  let t := Finset.univ.filter (fun q : OpenNIdx d hd => q.1.2 = j)
  have hp : P i := p.2
  have hsum :
      (∑ q ∈ t, D i q.1.1 * x q) =
        ∑ k ∈ s, D i k * (openNMat hd x) k j := by
    refine Finset.sum_bij (fun q _ => q.1.1) ?_ ?_ ?_ ?_
    · intro q hq
      have hcol : q.1.2 = j := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [P, ← hcol] using q.2⟩
    · intro q hq r hr heq
      have hqj := (Finset.mem_filter.mp hq).2
      have hrj := (Finset.mem_filter.mp hr).2
      exact Subtype.ext (Prod.ext heq (hqj.trans hrj.symm))
    · intro k hk
      have hkj : P k := (Finset.mem_filter.mp hk).2
      exact ⟨⟨(k, j), hkj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro q hq
      have hcol : q.1.2 = j := (Finset.mem_filter.mp hq).2
      have hqj : P q.1.1 := by simpa only [P, ← hcol] using q.2
      have heq : (⟨(q.1.1, j), hqj⟩ : OpenNIdx d hd) = q :=
        Subtype.ext (Prod.ext rfl hcol.symm)
      simp [openNMat, P, hqj, heq]
  calc
    (openLeviAction hd y *ᵥ x) p = ∑ q ∈ t, D i q.1.1 * x q := by
      simp [Matrix.mulVec, dotProduct, openLeviAction, D, i, j, t, Finset.sum_filter, ite_mul]
    _ = ∑ k ∈ s, D i k * (openNMat hd x) k j := hsum
    _ = ((leviNGL hd y).1 * (openNGL hd x).1 : GL (Fin n) ℝ).val i j := by
      change (∑ k ∈ s, D i k * (openNMat hd x) k j) = (D * openNMat hd x) i j
      rw [Matrix.mul_apply]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hnot : ¬ P k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : blockIdx (hdRev hd) i ≠ blockIdx (hdRev hd) k := fun h => hnot (by simpa only [P, ← h] using hp)
      change ((leviNGL hd y).1 : MatG n) i k * (openNMat hd x) k j = 0
      rw [(leviNGL hd y).2.2 i k hne, zero_mul]

private theorem withinBlock_mul_apply (x : OpenNIdx d hd → ℝ) (y : LeviNIdx hd → ℝ)
    (p : LeviNIdx hd) :
    ((leviNGL hd y).1 * (openNGL hd x).1 : GL (Fin n) ℝ).val p.1.1.1 p.1.1.2 = y p := by
  classical
  let i := p.1.1.1
  let j := p.1.1.2
  let D := ((leviNGL hd y).1 : MatG n)
  change (D * openNMat hd x) i j = y p
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [openNMat_diag hd x j j rfl, ite_eq_left rfl, mul_one]
    change ((leviNGL hd y).1 : MatG n) i j = y p
    rw [leviNGL_entry, dite_eq_left p.1.2, dite_eq_left p.2]
  · intro k _ hkj
    by_cases hb : blockIdx (hdRev hd) i = blockIdx (hdRev hd) k
    · rw [openNMat_diag hd x k j (hb.symm.trans p.2), ite_eq_right hkj, mul_zero]
    · change ((leviNGL hd y).1 : MatG n) i k * (openNMat hd x) k j = 0
      rw [(leviNGL hd y).2.2 i k hb, zero_mul]
  · simp

theorem measurePreserving_openLeviMul :
    MeasurePreserving
      (fun q : (OpenNIdx d hd → ℝ) × (LeviNIdx hd → ℝ) =>
        ofUnipGL ((leviNGL hd q.2).1 * (openNGL hd q.1).1))
      (volume.prod volume) volume := by
  have hcomp := (measurePreserving_openLeviNCoord hd).symm.comp
    (measurePreserving_openLeviAction_prod hd)
  convert hcomp using 1
  funext q
  apply (openLeviNCoord hd).injective
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext p
    rw [openLeviNCoord_fst_apply]
    exact (openLeviAction_apply hd q.1 q.2 p).symm
  · funext p
    rw [openLeviNCoord_snd_apply]
    exact withinBlock_mul_apply hd q.1 q.2 p

end Selberg.Induction.ArchInduced

namespace Selberg.Induction.ArchInduced

variable {n : ℕ}

abbrev blockSum {A : List WeilBlock} (h : (A.map WeilBlock.dim).sum = n) := sum_blockDim h

def leviTwoRow {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n)
    (r : TwoIdx A) (j : Fin 2) : Fin n :=
  blockEquiv (dRev (blockDim A)) (hdRev (blockSum hdim))
    ⟨r.1.rev, Fin.cast (by simpa [dRev] using r.2.symm) j⟩

theorem leviTwoRow_block {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n)
    (r : TwoIdx A) (j : Fin 2) :
    blockIdx (hdRev (blockSum hdim)) (leviTwoRow hdim r j) = r.1.rev := by
  unfold leviTwoRow
  rw [blockIdx_apply]

theorem leviTwoRow_succ {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n)
    (r : TwoIdx A) :
    (leviTwoRow hdim r 1).val = (leviTwoRow hdim r 0).val + 1 := by
  simp only [leviTwoRow, blockEquiv_val, Fin.val_cast, Fin.val_zero, Fin.val_one, add_zero]

def leviTwoIndex {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n)
    (r : TwoIdx A) : LeviNIdx (blockSum hdim) :=
  ⟨⟨(leviTwoRow hdim r 0, leviTwoRow hdim r 1), by
      change (leviTwoRow hdim r 0).val < (leviTwoRow hdim r 1).val
      rw [leviTwoRow_succ]
      omega⟩,
    (leviTwoRow_block hdim r 0).trans (leviTwoRow_block hdim r 1).symm⟩

theorem leviTwoIndex_bijective {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n) : Function.Bijective (leviTwoIndex hdim) := by
  constructor
  · intro r s h
    apply Subtype.ext
    apply Fin.rev_injective
    have heq := congrArg (fun p : LeviNIdx (blockSum hdim) =>
      blockIdx (hdRev (blockSum hdim)) p.1.1.1) h
    simpa only [leviTwoIndex, leviTwoRow_block] using heq
  · rintro ⟨⟨⟨i, j⟩, hij⟩, hblock⟩
    let E := blockEquiv (dRev (blockDim A)) (hdRev (blockSum hdim))
    obtain ⟨⟨r, a⟩, rfl⟩ := E.surjective i
    obtain ⟨⟨s, b⟩, rfl⟩ := E.surjective j
    change blockIdx (hdRev (blockSum hdim)) (E ⟨r, a⟩) =
      blockIdx (hdRev (blockSum hdim)) (E ⟨s, b⟩) at hblock
    rw [show blockIdx (hdRev (blockSum hdim)) (E ⟨r, a⟩) = r from blockIdx_apply _ _ _,
      show blockIdx (hdRev (blockSum hdim)) (E ⟨s, b⟩) = s from blockIdx_apply _ _ _] at hblock
    subst s
    have hab : a.val < b.val := by
      change (blockEquiv _ _ ⟨r, a⟩).val < (blockEquiv _ _ ⟨r, b⟩).val at hij
      rw [blockEquiv_val, blockEquiv_val] at hij
      omega
    have hsize : blockDim A r.rev = 2 := by
      rcases blockDim_eq_one_or_two A r.rev with h | h
      · have hlt : b.val < blockDim A r.rev := b.isLt
        omega
      · exact h
    let q : TwoIdx A := ⟨r.rev, hsize⟩
    have ha : a.val = 0 := by
      have hlt : b.val < blockDim A r.rev := b.isLt
      omega
    have hb : b.val = 1 := by
      have hlt : b.val < blockDim A r.rev := b.isLt
      omega
    refine ⟨q, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
    · apply Fin.ext
      change (leviTwoRow hdim q 0).val = (E ⟨r, a⟩).val
      simp [leviTwoRow, E, q, blockEquiv_val, ha]
    · apply Fin.ext
      change (leviTwoRow hdim q 1).val = (E ⟨r, b⟩).val
      simp [leviTwoRow, E, q, blockEquiv_val, hb]

def leviTwoCoord {A : List WeilBlock} (hdim : (A.map WeilBlock.dim).sum = n) :
    (LeviNIdx (blockSum hdim) → ℝ) ≃ᵐ (TwoIdx A → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) ((Equiv.ofBijective _ (leviTwoIndex_bijective hdim)).symm)

theorem measurePreserving_leviTwoCoord {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n) :
    MeasurePreserving (leviTwoCoord hdim) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) _

private theorem leviTwoCoord_apply {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n) (y : LeviNIdx (blockSum hdim) → ℝ) (r : TwoIdx A) :
    leviTwoCoord hdim y r = y (leviTwoIndex hdim r) := by
  let E := Equiv.ofBijective _ (leviTwoIndex_bijective hdim)
  have h := MeasurableEquiv.piCongrLeft_apply_apply E.symm (β := fun _ => ℝ) y (E r)
  rw [E.symm_apply_apply] at h
  exact h

private theorem psiInf_leviTwo {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n) (y : LeviNIdx (blockSum hdim) → ℝ) :
    starRingEnd ℂ (psiInf n (ofUnipGL (leviNGL (blockSum hdim) y).1)) =
      ∏ r : TwoIdx A, Complex.exp (-(2 * Real.pi * Complex.I * (leviTwoCoord hdim y r : ℂ))) := by
  classical
  rw [star_psiInf, ← Complex.exp_sum]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  apply congrArg (fun z : ℂ => Complex.exp (-(2 * Real.pi * Complex.I * z)))
  let P := fun j : Fin (n - 1) =>
    blockIdx (hdRev (blockSum hdim)) (j0 j) = blockIdx (hdRev (blockSum hdim)) (j1 j)
  let s := Finset.univ.filter P
  have hsplit :
      (∑ j : Fin (n - 1), (ofUnipGL (leviNGL (blockSum hdim) y).1
        ⟨(j0 j, j1 j), j0_lt_j1 j⟩ : ℂ)) =
        ∑ j ∈ s, (if h : P j then (y ⟨⟨(j0 j, j1 j), j0_lt_j1 j⟩, h⟩ : ℂ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (((leviNGL (blockSum hdim) y).1 : MatG n) (j0 j) (j1 j) : ℂ) = _
    rw [leviNGL_entry, dite_eq_left (j0_lt_j1 j)]
    by_cases h : P j <;> simp [h, P] at *
  rw [hsplit]
  symm
  let k (r : TwoIdx A) : Fin (n - 1) :=
    ⟨(leviTwoRow hdim r 0).val, by
      have hlt := (leviTwoRow hdim r 1).isLt
      rw [leviTwoRow_succ] at hlt
      omega⟩
  have hj0 r : j0 (k r) = leviTwoRow hdim r 0 := rfl
  have hj1 r : j1 (k r) = leviTwoRow hdim r 1 :=
    Fin.ext (leviTwoRow_succ hdim r).symm
  have hk r : P (k r) := by
    dsimp only [P]
    rw [hj0, hj1, leviTwoRow_block, leviTwoRow_block]
  refine Finset.sum_bij (fun r _ => k r) (fun r _ => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hk r⟩) ?_ ?_ ?_
  · intro r _ t _ h
    apply Subtype.ext
    apply Fin.rev_injective
    have heq := congrArg (fun j => blockIdx (hdRev (blockSum hdim)) (j0 j)) h
    simpa only [hj0, leviTwoRow_block] using heq
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    obtain ⟨r, hr⟩ := (leviTwoIndex_bijective hdim).2
      ⟨⟨(j0 j, j1 j), j0_lt_j1 j⟩, hj'⟩
    refine ⟨r, Finset.mem_univ _, Fin.ext ?_⟩
    exact congrArg (fun p : LeviNIdx (blockSum hdim) => p.1.1.1.val) hr
  · intro r _
    rw [dite_eq_left (hk r), leviTwoCoord_apply]
    congr 2
    exact Subtype.ext (Subtype.ext (Prod.ext (hj0 r).symm (hj1 r).symm))

end Selberg.Induction.ArchInduced

namespace Selberg.Induction.ArchInduced

variable {n : ℕ}

private theorem leviTwo_of_openLevi {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n) (y : LeviNIdx (blockSum hdim) → ℝ)
    {M : LeviG (blockDim A)}
    (hM : wP (blockDim A) (blockSum hdim) * (leviNGL (blockSum hdim) y).1 *
        (wP (blockDim A) (blockSum hdim))⁻¹ = blockDiagGL (blockSum hdim) M)
    (hMu : ∀ r, M r ∈ UnipN (blockDim A r)) (r : TwoIdx A) :
    leviTwo M r = unip2 (leviTwoCoord hdim y r) := by
  let E := blockEquiv (blockDim A) (blockSum hdim)
  have hupper : ((leviTwo M r : RealG 2) : MatG 2) 0 1 = leviTwoCoord hdim y r := by
    let a : Fin (blockDim A r.1) := Fin.cast r.2.symm (0 : Fin 2)
    let b : Fin (blockDim A r.1) := Fin.cast r.2.symm (1 : Fin 2)
    have h := congrArg (fun g : GL (Fin n) ℝ => (g : MatG n) (E ⟨r.1, a⟩) (E ⟨r.1, b⟩)) hM
    change (permMat (wPPerm (blockDim A) (blockSum hdim)) *
      ((leviNGL (blockSum hdim) y).1 : MatG n) *
      permMat (wPPerm (blockDim A) (blockSum hdim))⁻¹ : MatG n) (E ⟨r.1, a⟩) (E ⟨r.1, b⟩) =
        blockDiagMat (blockSum hdim) (fun j => (M j : MatG (blockDim A j)))
        (E ⟨r.1, a⟩) (E ⟨r.1, b⟩) at h
    rw [permMat_conj_apply] at h
    dsimp only [E] at h
    rw [wPPerm_inv_blockEquiv, wPPerm_inv_blockEquiv, blockDiagMat,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    simp only [blockDiagEntry, a, b, Fin.cast_cast] at h
    change ((leviNGL (blockSum hdim) y).1 : MatG n)
      (leviTwoRow hdim r 0) (leviTwoRow hdim r 1) = (M r.1 : MatG _) a b at h
    have hlt : leviTwoRow hdim r 0 < leviTwoRow hdim r 1 := (leviTwoIndex hdim r).1.2
    have hblk : blockIdx (hdRev (blockSum hdim)) (leviTwoRow hdim r 0) =
        blockIdx (hdRev (blockSum hdim)) (leviTwoRow hdim r 1) := (leviTwoIndex hdim r).2
    rw [leviTwo, castGL_entry, ← h, leviNGL_entry, dite_eq_left hlt, dite_eq_left hblk,
      leviTwoCoord_apply]
    rfl
  have hdiag (i : Fin 2) : ((leviTwo M r : RealG 2) : MatG 2) i i = 1 := by
    rw [leviTwo, castGL_entry]
    exact (hMu r.1).2 _
  have hdown : ((leviTwo M r : RealG 2) : MatG 2) 1 0 = 0 := by
    rw [leviTwo, castGL_entry]
    exact (hMu r.1).1 (Fin.lt_def.mpr (by decide : (0 : ℕ) < 1))
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unip2, unip2Mat, hupper, hdiag, hdown]

private theorem w0GL_eq (n : ℕ) : w0GL n = (w0 n : RealG n) := by
  apply Units.ext
  ext i j
  change (if i = (Fin.revPerm : Equiv.Perm (Fin n)) j then (1 : ℝ) else 0) =
    if i = w0Perm n j then 1 else 0
  rfl

theorem rawJacquet_bruhatSection_eq {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (φ : (OpenNIdx (blockDim A) (blockSum hdim) → ℝ) → ℂ)
    (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ u : OffIdx n → ℝ, embedPS A hdim
      (bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A)))
      ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)) =
      (∫ x : OpenNIdx (blockDim A) (blockSum hdim) → ℝ,
        φ x * starRingEnd ℂ (psiInf n (ofUnipGL (openNGL (blockSum hdim) x).1))) *
      ∏ r : TwoIdx A, ∫ t : ℝ,
        psiEmbed (twoWeight A r) (blockTwoVal (fourierBlocks A) r)
          (permGL (Fin.revPerm (n := 2)) * unip2 t) *
            Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ))) := by
  let f := bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A))
  let F := fun u : OffIdx n → ℝ => embedPS A hdim f
      ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)
  let H := fun x : OpenNIdx (blockDim A) (blockSum hdim) → ℝ =>
    φ x * starRingEnd ℂ (psiInf n (ofUnipGL (openNGL (blockSum hdim) x).1))
  let L := fun (r : TwoIdx A) (t : ℝ) =>
    psiEmbed (twoWeight A r) (blockTwoVal (fourierBlocks A) r)
      (permGL (Fin.revPerm (n := 2)) * unip2 t) *
        Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))
  let G := fun z : TwoIdx A → ℝ => ∏ r : TwoIdx A, L r (z r)
  have hmeas : Continuous F := by
    refine ((continuous_of_archSmooth (embedPS_smooth A hdim f)).comp
      (continuous_const.mul continuous_unipGL)).mul (Complex.continuous_conj.comp continuous_psiInf)
  let s := fun q : (OpenNIdx (blockDim A) (blockSum hdim) → ℝ) × (LeviNIdx (blockSum hdim) → ℝ) =>
    ofUnipGL ((leviNGL (blockSum hdim) q.2).1 * (openNGL (blockSum hdim) q.1).1)
  have hs : MeasurePreserving s (volume.prod volume) volume :=
    measurePreserving_openLeviMul (blockSum hdim)
  have hF : ∀ q, F (s q) = H q.1 * G (leviTwoCoord hdim q.2) := by
    intro ⟨x, y⟩
    let uM := leviNGL (blockSum hdim) y
    let uU := openNGL (blockSum hdim) x
    have huM : IsUnipGL uM.1 := uM.2.1
    have huU : IsUnipGL uU.1 := NOpen_le_UnipN _ _ uU.2
    obtain ⟨M, hM, hMu, hvalue⟩ :=
      embedPS_bruhatSection_w0_mul_with_levi A hdim φ hφs hφc (fourierBlocks A) uM uU
    change embedPS A hdim f ((w0 n : RealG n) * unipGL (ofUnipGL (uM.1 * uU.1))) *
      starRingEnd ℂ (psiInf n (ofUnipGL (uM.1 * uU.1))) = H x * G (leviTwoCoord hdim y)
    rw [unipGL_ofUnipGL (isUnipGL_mul huM huU), ← mul_assoc, ← w0GL_eq,
      hvalue, psiInf_mul huM huU, map_mul]
    dsimp only [H, G, L]
    rw [show openNCoord (blockSum hdim) uU = x from openNCoord_openNGL _ _,
      Finset.prod_congr rfl (fun r _ => blockOneVal_fourierBlocks A r), Finset.prod_const_one, one_mul,
      psiInf_leviTwo hdim y, Finset.prod_mul_distrib]
    simp_rw [leviTwo_of_openLevi hdim y hM hMu]
    change (φ x * _) * (_ * starRingEnd ℂ (psiInf n (ofUnipGL uU.1))) =
      (φ x * starRingEnd ℂ (psiInf n (ofUnipGL uU.1))) * (_ * _)
    ring
  change (∫ u, F u) = (∫ x, H x) * ∏ r : TwoIdx A, ∫ t, L r t
  rw [← hs.map_eq, integral_map hs.measurable.aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [hF]
  rw [integral_prod_mul H (fun y => G (leviTwoCoord hdim y)),
    (measurePreserving_leviTwoCoord hdim).integral_comp' G, integral_fintype_prod_volume_eq_prod L]

theorem exists_bruhatSection_rawJacquet_ne_zero {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    ∃ (φ : (OpenNIdx (blockDim A) (blockSum hdim) → ℝ) → ℂ)
      (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ),
      (∫ u : OffIdx n → ℝ, embedPS A hdim
        (bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A)))
        ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)) ≠ 0 := by
  let X := OpenNIdx (blockDim A) (blockSum hdim) → ℝ
  let b : ContDiffBump (0 : X) := ⟨1, 2, by norm_num, by norm_num⟩
  let e := fun x : X => psiInf n (ofUnipGL (openNGL (blockSum hdim) x).1)
  let φ := fun x : X => (b x : ℂ) * e x
  have he : ContDiff ℝ ∞ e := by
    unfold e psiInf
    refine Complex.contDiff_exp.comp ?_
    refine contDiff_const.mul (ContDiff.sum fun j _ => ?_)
    refine Complex.ofRealCLM.contDiff.comp ?_
    change ContDiff ℝ ∞ (fun x : X => openNMat (blockSum hdim) x (j0 j) (j1 j))
    by_cases h : blockIdx (hdRev (blockSum hdim)) (j0 j) <
        blockIdx (hdRev (blockSum hdim)) (j1 j)
    · let p : OpenNIdx (blockDim A) (blockSum hdim) := ⟨(j0 j, j1 j), h⟩
      have hp : (fun x : X => openNMat (blockSum hdim) x (j0 j) (j1 j)) =
          fun x => x p := by
        funext x
        simp only [openNMat, Matrix.of_apply, h, ↓reduceDIte]
        rfl
      rw [hp]
      exact contDiff_apply ℝ (fun _ : OpenNIdx (blockDim A) (blockSum hdim) => ℝ) p
    · simpa only [openNMat, Matrix.of_apply, h, ↓reduceDIte] using
        (contDiff_const : ContDiff ℝ ∞ fun _ : X => if j0 j = j1 j then (1 : ℝ) else 0)
  have hφs : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul he
  have hb : HasCompactSupport (fun x : X => b x) := b.hasCompactSupport
  have hφc : HasCompactSupport φ := (hb.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  have hφe (x : X) : φ x * starRingEnd ℂ (e x) = (b x : ℂ) := by
    change (b x : ℂ) * e x * starRingEnd ℂ (e x) = _
    dsimp only [e]
    rw [mul_assoc, star_psiInf_eq_inv]
    have hne : psiInf n (ofUnipGL (openNGL (blockSum hdim) x).1) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [mul_inv_cancel₀ hne, mul_one]
  have hbpos : 0 < ∫ x : X, b x :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : X)) b.continuous
      (b.continuous.integrable_of_hasCompactSupport hb) (fun _ => b.nonneg) (by
        rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        exact one_ne_zero)
  refine ⟨φ, hφs, hφc, ?_⟩
  rw [rawJacquet_bruhatSection_eq hdim φ hφs hφc]
  change (∫ x : X, φ x * starRingEnd ℂ (e x)) * _ ≠ 0
  simp_rw [hφe]
  rw [integral_complex_ofReal]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hbpos.ne') (Finset.prod_ne_zero_iff.mpr
    fun r _ => blockTwoVal_fourier_ne_zero hwt r)

end Selberg.Induction.ArchInduced

namespace Selberg.Induction.ArchInduced

open Filter Topology

variable {n m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)

def blockLog (c : Fin m → ℝ) (g : GL (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, c (blockIdx hd i) * Real.log ((tri g : MatG n) i i)

private theorem continuous_blockLog (c : Fin m → ℝ) : Continuous (blockLog hd c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    (((continuous_entry i i).comp continuous_tri).log fun g => ((tri_mem g).2 i).ne')

private theorem blockLog_mul_diag (c : Fin m → ℝ) (B : LeviG d)
    (hB : ∀ r, B r ∈ Bsub (d r))
    (hdet : ∀ r, (B r : MatG (d r)).det = 1) (g : GL (Fin n) ℝ) :
    blockLog hd c (blockDiagGL hd B * g) = blockLog hd c g := by
  have hb := blockDiagGL_mem_Bsub hd hB
  unfold blockLog
  rw [tri_mul_B hb]
  simp_rw [Units.val_mul, upper_mul_diag hb.1 (tri_mem g).1,
    fun i => Real.log_mul (hb.2 i).ne' ((tri_mem g).2 i).ne', mul_add, Finset.sum_add_distrib]
  suffices hzero : (∑ i : Fin n, c (blockIdx hd i) *
      Real.log ((blockDiagGL hd B : MatG n) i i)) = 0 by rw [hzero, zero_add]
  rw [← (blockEquiv d hd).sum_comp]
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hentry (i : Fin (d r)) :
      (blockDiagGL hd B : MatG n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, i⟩) =
        (B r : MatG (d r)) i i := by
    change blockDiagMat hd (fun k => (B k : MatG (d k))) _ _ = _
    rw [blockDiagMat_apply_same]
  simp only [blockIdx_apply, hentry]
  rw [← Finset.mul_sum, ← Real.log_prod]
  · rw [← Matrix.det_of_isUpperTriangular (hB r).1, hdet, Real.log_one, mul_zero]
  · exact fun i _ => ((hB r).2 i).ne'

private theorem det_tri_eq_one_of_abs_det {k : ℕ} {g : GL (Fin k) ℝ}
    (hg : |(g : MatG k).det| = 1) : (tri g : MatG k).det = 1 := by
  have hk : ((ort g : MatG k)ᵀ * (ort g : MatG k)) = 1 := ort_mem g
  have hsq := congrArg Matrix.det hk
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hsq
  have hKo : |(ort g : MatG k).det| = 1 := by
    have := sq_abs (ort g : MatG k).det
    nlinarith [abs_nonneg (ort g : MatG k).det]
  have hab : |(tri g : MatG k).det| = 1 := by
    conv_lhs at hg => rw [split_real g, Units.val_mul, Matrix.det_mul, abs_mul, hKo, mul_one]
    exact hg
  have hpos : 0 ≤ (tri g : MatG k).det := by
    rw [Matrix.det_of_isUpperTriangular (tri_mem g).1]
    exact Finset.prod_nonneg fun i _ => ((tri_mem g).2 i).le
  simpa [abs_of_nonneg hpos] using hab

private theorem w0GL_mul_NMOpen_eq {u : NMOpen d hd}
    {M : LeviG d}
    (h : wP d hd * u.1 * (wP d hd)⁻¹ = blockDiagGL hd M) :
    w0GL n * u.1 =
      blockDiagGL hd (fun r => permGL (Fin.revPerm (n := d r)) * M r) * wP d hd := by
  have hw : w0GL n = blockDiagGL hd (fun r => permGL (Fin.revPerm (n := d r))) * wP d hd := by
    rw [← w0_mul_wP_inv_eq_blockDiag d hd]
    group
  have hu : wP d hd * u.1 = blockDiagGL hd M * wP d hd := by
    rw [← h]
    group
  rw [hw, mul_assoc, hu, ← mul_assoc, ← map_mul]
  rfl

private theorem blockLog_w0GL_mul {u : NMOpen d hd} (v : NOpen d hd) (c : Fin m → ℝ) :
    ∃ k : Ksub n, blockLog hd c (w0GL n * u.1 * v.1) =
      blockLog hd c (k.1 * wP d hd * v.1) := by
  obtain ⟨M, hM, hMu⟩ := conj_wP_NMOpen_eq_blockDiag d hd u
  let P : LeviG d := fun r => permGL (Fin.revPerm (n := d r)) * M r
  let B : LeviG d := fun r => tri (P r)
  let K : LeviG d := fun r => ort (P r)
  have hp : P = B * K := funext fun r => split_real (P r)
  have hb : ∀ r, (B r : MatG (d r)).det = 1 := by
    intro r
    apply det_tri_eq_one_of_abs_det
    have hMu_det : (M r : MatG (d r)).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (hMu r).1]
      exact Finset.prod_eq_one fun i _ => (hMu r).2 i
    have hW := permGL_mem_Ksub (Fin.revPerm (n := d r))
    have hsq := congrArg Matrix.det hW
    change ((permGL (Fin.revPerm (n := d r)) : MatG (d r))ᵀ *
      (permGL (Fin.revPerm (n := d r)) : MatG (d r))).det = (1 : MatG (d r)).det at hsq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hsq
    change |((permGL (Fin.revPerm (n := d r)) : MatG (d r)) * (M r : MatG (d r))).det| = 1
    rw [Matrix.det_mul, hMu_det, mul_one]
    have := sq_abs (permGL (Fin.revPerm (n := d r)) : MatG (d r)).det
    nlinarith [abs_nonneg (permGL (Fin.revPerm (n := d r)) : MatG (d r)).det]
  refine ⟨⟨blockDiagGL hd K, blockDiagGL_mem_Ksub hd (fun r => ort_mem (P r))⟩, ?_⟩
  rw [w0GL_mul_NMOpen_eq hd hM]
  change blockLog hd c (blockDiagGL hd P * wP d hd * v.1) =
    blockLog hd c (blockDiagGL hd K * wP d hd * v.1)
  rw [hp, map_mul, mul_assoc, mul_assoc, blockLog_mul_diag hd c B (fun r => tri_mem (P r)) hb, mul_assoc]

theorem norm_blockLog_le_of_mem_openCell_coords {φ : (OpenNIdx d hd → ℝ) → ℂ}
    (hφ : HasCompactSupport φ) (c : Fin m → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : NMOpen d hd) (v : NOpen d hd),
      openNCoord hd v ∈ tsupport φ → ‖blockLog hd c (w0GL n * u.1 * v.1)‖ ≤ C := by
  let H := fun q : Ksub n × (OpenNIdx d hd → ℝ) =>
    blockLog hd c (q.1.1 * wP d hd * (openNGL hd q.2).1)
  have hH : Continuous H := (continuous_blockLog hd c).comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      ((continuous_openNGL_val hd).comp continuous_snd))
  have hcompact := (isCompact_univ : IsCompact (Set.univ : Set (Ksub n))).prod hφ
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u v hv => ?_⟩
  obtain ⟨k, hk⟩ := blockLog_w0GL_mul hd v c (u := u)
  rw [hk]
  have h := hC (k, openNCoord hd v) ⟨Set.mem_univ _, hv⟩
  change ‖blockLog hd c (k.1 * wP d hd * (openNGL hd (openNCoord hd v)).1)‖ ≤ C at h
  rw [openNGL_openNCoord] at h
  exact h.trans (le_max_left _ _)

end Selberg.Induction.ArchInduced

namespace Selberg.Induction.ArchInduced

open Filter Topology

variable {n m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)

private def blockShift (ν : Fin n → ℂ) (c : Fin m → ℝ) (z : ℂ) : Fin n → ℂ :=
  fun i => ν i + z * (c (blockIdx hd i) : ℂ)

private theorem differentiable_blockShift (ν : Fin n → ℂ) (c : Fin m → ℝ) :
    Differentiable ℂ (blockShift hd ν c) :=
  differentiable_pi.mpr fun i => by
    unfold blockShift
    fun_prop

private theorem indExt_blockShift {ε : Fin n → Bool} (ν : Fin n → ℂ) (c : Fin m → ℝ)
    (z : ℂ) (f : IndSpace n ε) (g : GL (Fin n) ℝ) :
    indExt (blockShift hd ν c z) f.toFun g =
      Complex.exp (z * (blockLog hd c g : ℂ)) * indExt ν f.toFun g := by
  unfold indExt borelChar
  rw [← mul_assoc]
  congr 1
  unfold blockShift blockLog
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem nuPaired_gt_within_block {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    {i j : Fin n} (hij : i < j)
    (hb : blockIdx (blockSum hdim) i = blockIdx (blockSum hdim) j) :
    0 < (nuPaired A hdim i - nuPaired A hdim j).re := by
  let E := blockEquiv (blockDim A) (blockSum hdim)
  obtain ⟨⟨r, a⟩, rfl⟩ := E.surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := E.surjective j
  change blockIdx (blockSum hdim) (E ⟨r, a⟩) = blockIdx (blockSum hdim) (E ⟨s, b⟩) at hb
  change blockIdx (blockSum hdim) (blockEquiv _ _ ⟨r, a⟩) =
    blockIdx (blockSum hdim) (blockEquiv _ _ ⟨s, b⟩) at hb
  rw [blockIdx_apply, blockIdx_apply] at hb
  subst s
  have hab : a.val < b.val := by
    change (blockEquiv _ _ ⟨r, a⟩).val < (blockEquiv _ _ ⟨r, b⟩).val at hij
    rw [blockEquiv_val, blockEquiv_val] at hij
    omega
  change 0 < (nuPaired A hdim (blockEquiv _ _ ⟨r, a⟩) -
    nuPaired A hdim (blockEquiv _ _ ⟨r, b⟩)).re
  rw [nuPaired_blockEquiv, nuPaired_blockEquiv]
  have hlt : b.val < (A.get r).dim := b.isLt
  cases hr : A.get r with
  | one t e =>
    simp only [hr, WeilBlock.dim] at hlt
    omega
  | two k t =>
    have hk : 2 ≤ k := hwt k t (hr ▸ List.get_mem A r)
    simp only [hr, WeilBlock.dim] at hlt
    have ha : a.val = 0 := by omega
    have hb : b.val ≠ 0 := by omega
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [ha, hb, ite_true, ite_false]
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.natCast_re, Complex.one_re]
    linarith

private theorem exists_blockShift_mem_domCone {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    ∃ z : ℂ, blockShift (blockSum hdim) (nuPaired A hdim) (fun r => -(r.val : ℝ)) z ∈ domCone n := by
  let ν := nuPaired A hdim
  let T := 2 * ‖ν‖ + 1
  refine ⟨(T : ℂ), fun i j hij => ?_⟩
  let ri := blockIdx (blockSum hdim) i
  let rj := blockIdx (blockSum hdim) j
  have hle : ri ≤ rj := le_of_not_gt fun h => hij.not_gt (lt_of_blockIdx_lt (blockSum hdim) h)
  simp only [blockShift, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  change 0 < (ν i).re + T * -(ri.val : ℝ) - ((ν j).re + T * -(rj.val : ℝ))
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hgap : 1 ≤ (rj.val : ℝ) - (ri.val : ℝ) := by
      have hgap_nat : ri.val + 1 ≤ rj.val := hlt
      have hgap_real : (ri.val : ℝ) + 1 ≤ (rj.val : ℝ) := by exact_mod_cast hgap_nat
      linarith
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hmul := mul_le_mul_of_nonneg_left hgap hT
    have hi := (abs_le.mp ((Complex.abs_re_le_norm (ν i)).trans (norm_le_pi_norm ν i))).1
    have hj := (abs_le.mp ((Complex.abs_re_le_norm (ν j)).trans (norm_le_pi_norm ν j))).2
    dsimp [T] at hi hj hmul ⊢
    linarith
  · rw [heq]
    have h := nuPaired_gt_within_block hdim hwt hij heq
    rw [Complex.sub_re] at h
    change 0 < (ν i).re - (ν j).re at h
    linarith

theorem jacquetEntire_bruhatSection_eq_raw {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (φ : (OpenNIdx (blockDim A) (blockSum hdim) → ℝ) → ℂ)
    (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {ε : Fin n → Bool} (fK : IndSpace n ε)
    (hK : ∀ g, indExt (nuPaired A hdim) fK.toFun g =
      embedPS A hdim (bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A))) g)
    (hraw : Integrable (fun u : OffIdx n → ℝ =>
      embedPS A hdim (bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A)))
        ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u)) volume) :
    jacquetEntire (nuPaired A hdim) fK =
      ∫ u : OffIdx n → ℝ, embedPS A hdim
        (bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A)))
        ((w0 n : RealG n) * unipGL u) * starRingEnd ℂ (psiInf n u) := by
  let ν := nuPaired A hdim
  let c := fun r : Fin A.length => -(r.val : ℝ)
  let γ := blockShift (blockSum hdim) ν c
  let f := bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A))
  let g := fun u : OffIdx n → ℝ => (w0 n : RealG n) * unipGL u
  let F₀ := fun u : OffIdx n → ℝ => embedPS A hdim f (g u) * starRingEnd ℂ (psiInf n u)
  let F := fun (z : ℂ) u => Complex.exp (z * (blockLog (blockSum hdim) c (g u) : ℂ)) * F₀ u
  have hF₀c : Continuous F₀ :=
    ((continuous_of_archSmooth (embedPS_smooth A hdim f)).comp
      (continuous_const.mul continuous_unipGL)).mul (Complex.continuous_conj.comp continuous_psiInf)
  obtain ⟨C, hC, hbound⟩ := norm_blockLog_le_of_mem_openCell_coords (blockSum hdim) hφc c
  have hdom : ∀ u, F₀ u ≠ 0 → ‖blockLog (blockSum hdim) c (g u)‖ ≤ C := by
    intro u hu
    obtain ⟨uM, uU, hsplit⟩ := unipN_factor_NMOpen_NOpen (blockDim A) (blockSum hdim)
      ⟨unipGL u, isUnipGL_unipGL u⟩
    change unipGL u = uM.1 * uU.1 at hsplit
    have hg : g u = w0GL n * uM.1 * uU.1 := by
      dsimp [g]
      rw [← w0GL_eq, hsplit, mul_assoc]
    obtain ⟨M, _, hval⟩ := embedPS_bruhatSection_w0_mul A hdim φ hφs hφc (fourierBlocks A) uM uU
    have hmem : openNCoord (blockSum hdim) uU ∈ tsupport φ := by
      apply subset_tsupport
      intro hzero
      apply hu
      change embedPS A hdim f (g u) * starRingEnd ℂ (psiInf n u) = 0
      rw [hg, hval, hzero, zero_mul, zero_mul]
    rw [hg]
    exact hbound uM uU hmem
  have hFd : Differentiable ℂ (fun z => ∫ u, F z u) := by
    intro z
    refine differentiableAt_integral_of_dominated_holo (r := 1) zero_lt_one
      (B := fun u => Real.exp ((‖z‖ + 1) * C) * ‖F₀ u‖)
      (hraw.norm.const_mul _) ?_ ?_ ?_
    · intro w _
      exact (((continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_blockLog (blockSum hdim) c).comp (continuous_const.mul continuous_unipGL)))).cexp).mul
          hF₀c).aestronglyMeasurable
    · intro u
      exact ((differentiable_id.mul_const _).cexp.mul_const (F₀ u)).differentiableOn
    · intro u w hw
      by_cases hu : F₀ u = 0
      · simp [F, hu]
      · simp only [F, norm_mul, Complex.norm_exp]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
          have h := norm_add_le z (w - z)
          rw [add_comm, sub_add_cancel] at h
          exact h.trans (add_le_add_right (by simpa [Metric.mem_ball, dist_eq_norm] using
            (show dist w z < 1 from hw).le) _)
        calc
          (w * (blockLog (blockSum hdim) c (g u) : ℂ)).re ≤
              ‖w * (blockLog (blockSum hdim) c (g u) : ℂ)‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ ≤ (‖z‖ + 1) * C := by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul hw' (hdom u hu) (norm_nonneg _) (by positivity)
  have hJd : Differentiable ℂ (fun z => jacquetEntire (γ z) fK) :=
    (differentiable_jacquetEntire fK).comp (differentiable_blockShift (blockSum hdim) ν c)
  obtain ⟨z₀, hz₀⟩ := exists_blockShift_mem_domCone hdim hwt
  have hnear : ∀ᶠ z in 𝓝 z₀, γ z ∈ domCone n :=
    ((isOpen_domCone n).preimage (differentiable_blockShift (blockSum hdim) ν c).continuous).mem_nhds hz₀
  have heq : (fun z => jacquetEntire (γ z) fK) = fun z => ∫ u, F z u :=
    AnalyticOnNhd.eq_of_eventuallyEq (hJd.differentiableOn.analyticOnNhd isOpen_univ)
      (hFd.differentiableOn.analyticOnNhd isOpen_univ) (hnear.mono fun z hz => by
        change jacquetEntire (γ z) fK = ∫ u, F z u
        rw [jacquetEntire_eq_int hz, jacquetInt]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        change indExt (γ z) fK.toFun (g u) * starRingEnd ℂ (psiInf n u) = F z u
        rw [indExt_blockShift, hK, mul_assoc])
  have hz := congrFun heq (0 : ℂ)
  have hγ : γ 0 = ν := by
    funext i
    simp [γ, blockShift]
  change jacquetEntire (γ 0) fK = ∫ u, F 0 u at hz
  rw [hγ] at hz
  simpa [F, ν, F₀, f, g] using hz

end Selberg.Induction.ArchInduced

namespace Selberg.Induction.ArchInduced

open ArchIndGK

variable {n : ℕ}

def compactArchInd {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    IndHilbert n A hdim hwt →ₗ[ℂ] IndSpace n (fun i => borelSignExp A i % 2 == 1) :=
  (ArchBruhat.compactBorelInd (fun i => (nuPaired A hdim i).re) (borelSignExp A)).comp
    (toBorelInd A hdim hexp hwt)

theorem indExt_compactArchInd {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f : IndHilbert n A hdim hwt) (g : GL (Fin n) ℝ) :
    indExt (nuPaired A hdim) (compactArchInd hdim hexp hwt f).toFun g =
      embedPS A hdim f.val g := by
  have hν : (fun i => (((nuPaired A hdim i).re : ℝ) : ℂ)) = nuPaired A hdim :=
    funext fun i => (nuPaired_eq_ofReal hexp i).symm
  rw [← hν]
  exact ArchBruhat.indExt_compactBorelInd (toBorelInd A hdim hexp hwt f) g

theorem exists_jacquetEntire_compactArchInd_ne_zero {A : List WeilBlock}
    (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    ∃ f : IndHilbert n A hdim hwt,
      jacquetEntire (nuPaired A hdim) (compactArchInd hdim hexp hwt f) ≠ 0 := by
  obtain ⟨φ, hφs, hφc, hne⟩ := exists_bruhatSection_rawJacquet_ne_zero hdim hwt
  let f : IndHilbert n A hdim hwt :=
    ⟨bruhatSection A hdim φ hφs hφc (pureTensor A (fourierBlocks A))⟩
  refine ⟨f, ?_⟩
  rw [jacquetEntire_bruhatSection_eq_raw hdim hwt φ hφs hφc _
    (indExt_compactArchInd hdim hexp hwt f)]
  · exact hne
  · exact not_not.mp fun h => hne (integral_undef h)

end Selberg.Induction.ArchInduced
