module

public import SelbergDefinitions.Induction.ArchTempered
public import SelbergOrthogonality.Induction.ArchIwasawa
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set Finset Filter
open scoped NNReal
open Selberg.Automorphic.Measure hiding tri

namespace Selberg.Induction.ArchModel

variable {n : ℕ}

theorem continuous_sqrt_modCharR_tri :
    Continuous fun g : GL (Fin n) ℝ => Real.sqrt (modCharR n (tri g)) :=
  Real.continuous_sqrt.comp continuous_modCharR_tri

theorem continuous_XiR : Continuous (XiR n) := by
  have hc : Continuous (Function.uncurry fun (g : GL (Fin n) ℝ) (k : Ksub n) =>
      Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * g)))) :=
    continuous_sqrt_modCharR_tri.comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)
  change Continuous fun g : GL (Fin n) ℝ =>
    ∫ k : Ksub n, Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * g))) ∂haarK n
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := haarK n) hc isCompact_univ

theorem XiR_pos (g : GL (Fin n) ℝ) : 0 < XiR n g := by
  let f : Ksub n → ℝ := fun k => Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * g)))
  have hfc : Continuous f :=
    continuous_sqrt_modCharR_tri.comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMinOn ⟨1, mem_univ _⟩ hfc.continuousOn
  have hpos : 0 < f k₀ := Real.sqrt_pos.mpr (modCharR_pos (tri_mem _))
  have hint : Integrable f (haarK n) :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : f k₀ ≤ XiR n g := by
    calc f k₀ = ∫ _k : Ksub n, f k₀ ∂haarK n := by simp
      _ ≤ ∫ k : Ksub n, f k ∂haarK n :=
        integral_mono (integrable_const _) hint fun k => hk₀ (mem_univ k)
  exact lt_of_lt_of_le hpos hle

theorem XiR_one : XiR n 1 = 1 := by
  unfold XiR
  have h : (fun k : Ksub n => Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * 1)))) =
      fun _ => (1 : ℝ) := by
    funext k
    rw [mul_one, tri_K k.2, modCharR_one, Real.sqrt_one]
  rw [h]
  simp

theorem XiR_mul_left_K {k₀ : GL (Fin n) ℝ} (hk₀ : k₀ ∈ Ksub n) (g : GL (Fin n) ℝ) :
    XiR n (k₀ * g) = XiR n g := by
  unfold XiR
  have h : (fun k : Ksub n => Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * (k₀ * g))))) =
      fun k : Ksub n =>
        (fun j : Ksub n => Real.sqrt (modCharR n (tri ((j : GL (Fin n) ℝ) * g))))
          (k * ⟨k₀, hk₀⟩) := by
    funext k
    simp only [Subgroup.coe_mul, mul_assoc]
  rw [h]
  exact integral_mul_right_eq_self
    (fun j : Ksub n => Real.sqrt (modCharR n (tri ((j : GL (Fin n) ℝ) * g)))) ⟨k₀, hk₀⟩

theorem XiR_mul_right_K (g : GL (Fin n) ℝ) {k₀ : GL (Fin n) ℝ} (hk₀ : k₀ ∈ Ksub n) :
    XiR n (g * k₀) = XiR n g := by
  unfold XiR
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← mul_assoc, tri_mul_K _ hk₀]

theorem neg_one_mem_Ksub : (-1 : GL (Fin n) ℝ) ∈ Ksub n := by
  change ((-1 : GL (Fin n) ℝ) : Mat n)ᵀ * ((-1 : GL (Fin n) ℝ) : Mat n) = 1
  simp

theorem scal_pos_mem_Bsub {a : ℝ} (ha : 0 < a) {z : GL (Fin n) ℝ} (hz : (z : Mat n) = a • 1) :
    z ∈ Bsub n := by
  refine ⟨?_, fun i => ?_⟩
  · intro i j hij
    have hlt : j < i := hij
    rw [hz, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_gt hlt), smul_zero]
  · rw [hz, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact ha

theorem scal_comm {a : ℝ} {z : GL (Fin n) ℝ} (hz : (z : Mat n) = a • 1) (g : GL (Fin n) ℝ) :
    z * g = g * z := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

theorem XiR_mul_left_scal {a : ℝ} (ha : a ≠ 0) {z : GL (Fin n) ℝ} (hz : (z : Mat n) = a • 1)
    (g : GL (Fin n) ℝ) : XiR n (z * g) = XiR n g := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · set z' : GL (Fin n) ℝ := z * (-1)
    have hz' : (z' : Mat n) = (-a) • 1 := by
      simp [z', hz]
    have hneg : 0 < -a := neg_pos.mpr hlt
    have hz_eq : z = (-1 : GL (Fin n) ℝ) * z' := by
      apply Units.ext
      simp [z']
    rw [hz_eq, mul_assoc, XiR_mul_left_K neg_one_mem_Ksub]
    unfold XiR
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← mul_assoc, ← scal_comm hz' (k : GL (Fin n) ℝ), mul_assoc,
      tri_mul_B (scal_pos_mem_Bsub hneg hz'), modCharR_mul (scal_pos_mem_Bsub hneg hz') (tri_mem _),
      modCharR_scal hneg hz', one_mul]
  · unfold XiR
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← mul_assoc, ← scal_comm hz (k : GL (Fin n) ℝ), mul_assoc,
      tri_mul_B (scal_pos_mem_Bsub hgt hz), modCharR_mul (scal_pos_mem_Bsub hgt hz) (tri_mem _),
      modCharR_scal hgt hz, one_mul]

theorem XiR_mul_right_scal {a : ℝ} (ha : a ≠ 0) {z : GL (Fin n) ℝ} (hz : (z : Mat n) = a • 1)
    (g : GL (Fin n) ℝ) : XiR n (g * z) = XiR n g := by
  rw [← scal_comm hz g]
  exact XiR_mul_left_scal ha hz g

theorem XiR_le_one (g : GL (Fin n) ℝ) : XiR n g ≤ 1 := by
  let f : Ksub n → ℝ := fun k => Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * g)))
  have hfc : Continuous f :=
    continuous_sqrt_modCharR_tri.comp (continuous_subtype_val.mul continuous_const)
  have h1 : ∀ k : Ksub n, f k ≤ (1 + modCharR n (tri ((k : GL (Fin n) ℝ) * g))) / 2 := by
    intro k
    have hnn : 0 ≤ f k := Real.sqrt_nonneg _
    have hsq : f k ^ 2 = modCharR n (tri ((k : GL (Fin n) ℝ) * g)) :=
      Real.sq_sqrt (modCharR_pos (tri_mem _)).le
    nlinarith [sq_nonneg (f k - 1)]
  have hint_f : Integrable f (haarK n) :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_m : Integrable (fun k : Ksub n => modCharR n (tri ((k : GL (Fin n) ℝ) * g)))
      (haarK n) :=
    (continuous_modCharR_tri.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm_eq : ∫ k : Ksub n, modCharR n (tri ((k : GL (Fin n) ℝ) * g)) ∂haarK n = 1 := by
    have hinv := integral_iwasawa_inv_real continuous_modCharR_tri
      (fun b hb x => by rw [tri_mul_B hb, modCharR_mul hb (tri_mem _)]) g
    rw [hinv]
    have hconst : (fun k : Ksub n => modCharR n (tri k)) = fun _ => (1 : ℝ) := by
      funext k
      rw [tri_K k.2, modCharR_one]
    rw [hconst]
    simp
  have hle : XiR n g ≤
      ∫ k : Ksub n, (1 + modCharR n (tri ((k : GL (Fin n) ℝ) * g))) / 2 ∂haarK n :=
    integral_mono hint_f (((integrable_const (1 : ℝ)).add hint_m).div_const 2) h1
  have hrhs : ∫ k : Ksub n, (1 + modCharR n (tri ((k : GL (Fin n) ℝ) * g))) / 2 ∂haarK n = 1 := by
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint_m, hm_eq]
    simp
  exact hle.trans_eq hrhs

theorem blockEquiv_val {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (r : Fin m) (i : Fin (d r)) :
    (blockEquiv d hd ⟨r, i⟩ : ℕ) = blockOffset d r + i.val := by
  simp only [blockEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
    blockOffset]
  congr 1
  let e : Fin r.val ≃ {q : Fin m // q ∈ Finset.Iio r} :=
    { toFun := fun k => ⟨Fin.castLE r.isLt.le k, Finset.mem_Iio.mpr k.isLt⟩
      invFun := fun q => ⟨q.1.val, Fin.lt_def.mp (Finset.mem_Iio.mp q.2)⟩
      left_inv := fun k => rfl
      right_inv := fun q => Subtype.ext (Fin.ext rfl) }
  rw [← Finset.sum_attach (Finset.Iio r) d]
  exact Fintype.sum_equiv e (fun k : Fin r.val => d (Fin.castLE r.isLt.le k))
    (fun q : {q : Fin m // q ∈ Finset.Iio r} => d q.1) fun _ => rfl

theorem blockOffset_add_le {m : ℕ} (d : Fin m → ℕ) {r₁ r₂ : Fin m} (h : r₁ < r₂) :
    blockOffset d r₁ + d r₁ ≤ blockOffset d r₂ := by
  unfold blockOffset
  have hsub : insert r₁ (Finset.Iio r₁) ⊆ Finset.Iio r₂ := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Finset.mem_Iio.mpr h
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hq').trans h)
  have hnot : r₁ ∉ Finset.Iio r₁ := by simp
  calc ∑ q ∈ Finset.Iio r₁, d q + d r₁
      = ∑ q ∈ insert r₁ (Finset.Iio r₁), d q := by rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ q ∈ Finset.Iio r₂, d q := Finset.sum_le_sum_of_subset hsub

theorem blockEquiv_lt_of_fst_lt {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {r₁ r₂ : Fin m} (hr : r₁ < r₂) (i₁ : Fin (d r₁)) (i₂ : Fin (d r₂)) :
    blockEquiv d hd ⟨r₁, i₁⟩ < blockEquiv d hd ⟨r₂, i₂⟩ := by
  rw [Fin.lt_def, blockEquiv_val, blockEquiv_val]
  have h1 := blockOffset_add_le d hr
  have h2 := i₁.isLt
  omega

theorem blockEquiv_lt_of_snd_lt {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (r : Fin m) {i₁ i₂ : Fin (d r)} (hi : i₁ < i₂) :
    blockEquiv d hd ⟨r, i₁⟩ < blockEquiv d hd ⟨r, i₂⟩ := by
  rw [Fin.lt_def, blockEquiv_val, blockEquiv_val]
  have h1 : i₁.val < i₂.val := hi
  omega

theorem blockIdx_apply {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (r : Fin m) (i : Fin (d r)) : blockIdx hd (blockEquiv d hd ⟨r, i⟩) = r := by
  simp [blockIdx]

theorem lt_of_blockIdx_lt {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {a b : Fin n} (h : blockIdx hd a < blockIdx hd b) : a < b := by
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
  rw [blockIdx_apply, blockIdx_apply] at h
  exact blockEquiv_lt_of_fst_lt hd h i₁ i₂

def blockDiagEntry {m : ℕ} {d : Fin m → ℕ} (A : ∀ r : Fin m, Mat (d r))
    (p q : (r : Fin m) × Fin (d r)) : ℝ :=
  if h : p.1 = q.1 then A p.1 p.2 (h ▸ q.2) else 0

def blockDiagMat {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (A : ∀ r : Fin m, Mat (d r)) : Mat n :=
  fun a b => blockDiagEntry A ((blockEquiv d hd).symm a) ((blockEquiv d hd).symm b)

theorem blockDiagMat_apply_same {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (A : ∀ r : Fin m, Mat (d r)) (r : Fin m) (i j : Fin (d r)) :
    blockDiagMat hd A (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, j⟩) = A r i j := by
  unfold blockDiagMat
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [blockDiagEntry]

theorem blockDiagMat_apply_ne {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (A : ∀ r : Fin m, Mat (d r)) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂)
    (i₁ : Fin (d r₁)) (i₂ : Fin (d r₂)) :
    blockDiagMat hd A (blockEquiv d hd ⟨r₁, i₁⟩) (blockEquiv d hd ⟨r₂, i₂⟩) = 0 := by
  simp only [blockDiagMat, Equiv.symm_apply_apply, blockDiagEntry, hr, dite_false]

theorem blockDiagMat_one {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    blockDiagMat hd (fun r => (1 : Mat (d r))) = 1 := by
  ext a b
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
  by_cases hr : r₁ = r₂
  · subst hr
    rw [blockDiagMat_apply_same, Matrix.one_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · have hne : blockEquiv d hd ⟨r₁, i₁⟩ ≠ blockEquiv d hd ⟨r₁, i₂⟩ := fun h =>
        hi (by simpa using (blockEquiv d hd).injective h)
      simp [hi, hne]
  · rw [blockDiagMat_apply_ne hd _ hr, Matrix.one_apply_ne]
    intro h
    have := congrArg Sigma.fst ((blockEquiv d hd).injective h)
    exact hr this

theorem blockDiagMat_mul {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (A B : ∀ r : Fin m, Mat (d r)) :
    blockDiagMat hd A * blockDiagMat hd B = blockDiagMat hd (fun r => A r * B r) := by
  ext a b
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
  rw [Matrix.mul_apply, ← (blockEquiv d hd).sum_comp]
  rw [Fintype.sum_sigma]
  by_cases hr : r₁ = r₂
  · subst hr
    rw [blockDiagMat_apply_same, Matrix.mul_apply, Finset.sum_eq_single r₁]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [blockDiagMat_apply_same, blockDiagMat_apply_same]
    · intro r _ hne
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [blockDiagMat_apply_ne hd _ hne.symm, zero_mul]
    · simp
  · rw [blockDiagMat_apply_ne hd _ hr]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : r₁ = r
    · subst h1
      rw [blockDiagMat_apply_ne hd _ hr, mul_zero]
    · rw [blockDiagMat_apply_ne hd _ h1, zero_mul]

theorem blockDiagMat_transpose {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (A : ∀ r : Fin m, Mat (d r)) :
    (blockDiagMat hd A)ᵀ = blockDiagMat hd (fun r => (A r)ᵀ) := by
  ext a b
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
  by_cases hr : r₁ = r₂
  · subst hr
    simp [Matrix.transpose_apply, blockDiagMat_apply_same]
  · simp [Matrix.transpose_apply, blockDiagMat_apply_ne hd _ hr,
      blockDiagMat_apply_ne hd _ (Ne.symm hr)]

def blockDiagGL {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    LeviG d →* GL (Fin n) ℝ where
  toFun M :=
    { val := blockDiagMat hd fun r => (M r : Mat (d r))
      inv := blockDiagMat hd fun r => ((M r)⁻¹ : Mat (d r))
      val_inv := by
        rw [blockDiagMat_mul]
        simpa using blockDiagMat_one hd
      inv_val := by
        rw [blockDiagMat_mul]
        simpa using blockDiagMat_one hd }
  map_one' := Units.ext (blockDiagMat_one hd)
  map_mul' M₁ M₂ := Units.ext (by
    change blockDiagMat hd (fun r => ((M₁ r * M₂ r : GL (Fin (d r)) ℝ) : Mat (d r))) =
      blockDiagMat hd (fun r => (M₁ r : Mat (d r))) *
        blockDiagMat hd (fun r => (M₂ r : Mat (d r)))
    rw [blockDiagMat_mul]
    rfl)

theorem blockDiagGL_mem_Ksub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {M : LeviG d} (hM : ∀ r, M r ∈ Ksub (d r)) :
    blockDiagGL hd M ∈ Ksub n := by
  change (blockDiagMat hd fun r => (M r : Mat (d r)))ᵀ *
      blockDiagMat hd (fun r => (M r : Mat (d r))) = 1
  rw [blockDiagMat_transpose, blockDiagMat_mul]
  have h : (fun r => (M r : Mat (d r))ᵀ * (M r : Mat (d r))) = fun r => (1 : Mat (d r)) :=
    funext fun r => hM r
  rw [h, blockDiagMat_one]

theorem blockDiagGL_mem_Bsub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {M : LeviG d} (hM : ∀ r, M r ∈ Bsub (d r)) :
    blockDiagGL hd M ∈ Bsub n := by
  refine ⟨?_, fun a => ?_⟩
  · intro a b hba
    obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
    obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
    change blockDiagMat hd (fun r => (M r : Mat (d r))) _ _ = 0
    by_cases hr : r₁ = r₂
    · subst hr
      rw [blockDiagMat_apply_same]
      have hlt : i₂ < i₁ := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact (lt_irrefl _ hba)
        · exact (lt_asymm hba (blockEquiv_lt_of_snd_lt hd r₁ hlt'))
      exact (hM r₁).1 hlt
    · exact blockDiagMat_apply_ne hd _ hr i₁ i₂
  · obtain ⟨⟨r, i⟩, rfl⟩ := (blockEquiv d hd).surjective a
    change 0 < blockDiagMat hd (fun r => (M r : Mat (d r))) _ _
    rw [blockDiagMat_apply_same]
    exact (hM r).2 i

theorem Bsub_le_Psub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    Bsub n ≤ Psub d hd := fun _ hb _ _ hac => hb.1 (lt_of_blockIdx_lt hd hac)

theorem blockDiagGL_mem_Psub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (M : LeviG d) :
    blockDiagGL hd M ∈ Psub d hd := by
  intro a c hac
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective c
  rw [blockIdx_apply, blockIdx_apply] at hac
  change blockDiagMat hd (fun r => (M r : Mat (d r))) _ _ = 0
  exact blockDiagMat_apply_ne hd _ (ne_of_gt hac) i₁ i₂

theorem leviProj_blockDiagGL {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (M : LeviG d) :
    leviProj hd ⟨blockDiagGL hd M, blockDiagGL_mem_Psub hd M⟩ = M := by
  funext r
  apply Units.ext
  ext i j
  exact blockDiagMat_apply_same hd (fun r => (M r : Mat (d r))) r i j

theorem leviProj_mem_Bsub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) (r : Fin m) :
    leviProj hd ⟨b, Bsub_le_Psub hd hb⟩ r ∈ Bsub (d r) := by
  refine ⟨?_, fun i => ?_⟩
  · intro i j hij
    exact hb.1 (blockEquiv_lt_of_snd_lt hd r hij)
  · exact hb.2 (blockEquiv d hd ⟨r, i⟩)

theorem modCharP_pos {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (p : Psub d hd) :
    0 < modCharP hd p :=
  Finset.prod_pos fun r _ =>
    Real.rpow_pos_of_pos (abs_pos.mpr (Matrix.isUnits_det_units (leviProj hd p r)).ne_zero) _

theorem modCharP_mul {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (p q : Psub d hd) :
    modCharP hd (p * q) = modCharP hd p * modCharP hd q := by
  unfold modCharP
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [map_mul, Pi.mul_apply, Units.val_mul, Matrix.det_mul, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem modCharR_eq_modCharP_mul {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    modCharR n b = modCharP hd ⟨b, Bsub_le_Psub hd hb⟩ *
      ∏ r : Fin m, modCharR (d r) (leviProj hd ⟨b, Bsub_le_Psub hd hb⟩ r) := by
  unfold modCharR modCharP
  rw [← (blockEquiv d hd).prod_comp, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hbr : leviProj hd ⟨b, Bsub_le_Psub hd hb⟩ r ∈ Bsub (d r) := leviProj_mem_Bsub hd hb r
  have hdet : |((leviProj hd ⟨b, Bsub_le_Psub hd hb⟩ r : GL (Fin (d r)) ℝ) : Mat (d r)).det| =
      ∏ i : Fin (d r), (b : Mat n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, i⟩) := by
    rw [Matrix.det_of_isUpperTriangular hbr.1, abs_of_pos (Finset.prod_pos fun i _ => hbr.2 i)]
    rfl
  rw [hdet, ← Real.finsetProd_rpow _ _ (fun i _ => (hb.2 _).le), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < (b : Mat n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, i⟩) := hb.2 _
  change _ = _ * ((b : Mat n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, i⟩)) ^
    ((d r : ℝ) - 1 - 2 * (i.val : ℝ))
  rw [← Real.rpow_add hpos, blockEquiv_val]
  congr 1
  unfold blockExp
  rw [Nat.cast_add]
  ring

abbrev KM {m : ℕ} (d : Fin m → ℕ) := ∀ r : Fin m, Ksub (d r)

def haarKM {m : ℕ} (d : Fin m → ℕ) : Measure (KM d) := Measure.pi fun r => haarK (d r)

instance isProbabilityMeasure_haarKM {m : ℕ} (d : Fin m → ℕ) :
    IsProbabilityMeasure (haarKM d) := by
  unfold haarKM
  infer_instance

def embKM {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) : KM d →* Ksub n where
  toFun u := ⟨blockDiagGL hd (fun r => (u r : GL (Fin (d r)) ℝ)),
    blockDiagGL_mem_Ksub hd fun r => (u r).2⟩
  map_one' := Subtype.ext (map_one (blockDiagGL hd))
  map_mul' _ _ := Subtype.ext (map_mul (blockDiagGL hd) _ _)

theorem continuous_embKM {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    Continuous (embKM hd) := by
  refine Continuous.subtype_mk ?_ _
  rw [(isOpenEmbedding_val_GL n).isInducing.continuous_iff]
  refine continuous_matrix fun a b => ?_
  obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
  obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective b
  change Continuous fun u : KM d =>
    blockDiagMat hd (fun r => ((u r : GL (Fin (d r)) ℝ) : Mat (d r)))
      (blockEquiv d hd ⟨r₁, i₁⟩) (blockEquiv d hd ⟨r₂, i₂⟩)
  by_cases hr : r₁ = r₂
  · subst hr
    simp_rw [blockDiagMat_apply_same]
    exact (continuous_entry i₁ i₂).comp (continuous_subtype_val.comp (continuous_apply r₁))
  · simp_rw [blockDiagMat_apply_ne hd _ hr]
    exact continuous_const

theorem unipotent_conj_mem_Bsub {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    {p : Psub d hd} (hp : leviProj hd p = 1) (M : LeviG d) :
    blockDiagGL hd M * p.1 * (blockDiagGL hd M)⁻¹ ∈ Bsub n := by
  set u := blockDiagGL hd M * p.1 * (blockDiagGL hd M)⁻¹
  have huP : u ∈ Psub d hd :=
    (Psub d hd).mul_mem ((Psub d hd).mul_mem (blockDiagGL_mem_Psub hd M) p.2)
      ((Psub d hd).inv_mem (blockDiagGL_mem_Psub hd M))
  have hlevi : leviProj hd ⟨u, huP⟩ = 1 := by
    have h1 : (⟨u, huP⟩ : Psub d hd) =
        ⟨blockDiagGL hd M, blockDiagGL_mem_Psub hd M⟩ * p *
          ⟨blockDiagGL hd M, blockDiagGL_mem_Psub hd M⟩⁻¹ := by
      ext1; rfl
    rw [h1, map_mul, map_mul, map_inv, hp, mul_one, mul_inv_cancel]
  refine ⟨?_, fun a => ?_⟩
  · intro a c hca
    obtain ⟨⟨r₁, i₁⟩, rfl⟩ := (blockEquiv d hd).surjective a
    obtain ⟨⟨r₂, i₂⟩, rfl⟩ := (blockEquiv d hd).surjective c
    rcases lt_trichotomy r₂ r₁ with hlt | rfl | hgt
    · exact huP (by simpa [blockIdx_apply] using hlt)
    · have hne : i₁ ≠ i₂ := fun he => by subst he; exact lt_irrefl _ hca
      have hdiag : leviBlock hd (u : Mat n) r₂ = 1 :=
        congrArg (fun g : GL (Fin (d r₂)) ℝ => (g : Mat (d r₂))) (congrFun hlevi r₂)
      have hent := congrFun (congrFun hdiag i₁) i₂
      simpa [leviBlock, Matrix.one_apply_ne hne] using hent
    · exact absurd (blockEquiv_lt_of_fst_lt hd hgt i₁ i₂) (lt_asymm hca)
  · obtain ⟨⟨r, i⟩, rfl⟩ := (blockEquiv d hd).surjective a
    have hdiag : leviBlock hd (u : Mat n) r = 1 :=
      congrArg (fun g : GL (Fin (d r)) ℝ => (g : Mat (d r))) (congrFun hlevi r)
    have hent : (u : Mat n) (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, i⟩) = 1 := by
      simpa [leviBlock] using congrFun (congrFun hdiag i) i
    rw [hent]
    exact zero_lt_one

theorem modCharR_tri_embKM_mul {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
    (u : KM d) (g : GL (Fin n) ℝ) :
    modCharP hd ⟨tri g, Bsub_le_Psub hd (tri_mem g)⟩ *
        ∏ r : Fin m, modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) *
          leviProj hd ⟨tri g, Bsub_le_Psub hd (tri_mem g)⟩ r)) =
      modCharR n (tri ((embKM hd u : GL (Fin n) ℝ) * g)) := by
  set b : GL (Fin n) ℝ := tri g
  have hb : b ∈ Bsub n := tri_mem g
  set bP : Psub d hd := ⟨b, Bsub_le_Psub hd hb⟩
  set bM : LeviG d := leviProj hd bP
  set uM : LeviG d := fun r => (u r : GL (Fin (d r)) ℝ)
  set nP : GL (Fin n) ℝ := b * (blockDiagGL hd bM)⁻¹
  have hnP_mem : nP ∈ Psub d hd :=
    (Psub d hd).mul_mem bP.2 ((Psub d hd).inv_mem (blockDiagGL_mem_Psub hd bM))
  have hnP_levi : leviProj hd ⟨nP, hnP_mem⟩ = 1 := by
    have h1 : (⟨nP, hnP_mem⟩ : Psub d hd) =
        bP * ⟨blockDiagGL hd bM, blockDiagGL_mem_Psub hd bM⟩⁻¹ := by
      ext1; rfl
    rw [h1, map_mul, map_inv, leviProj_blockDiagGL, mul_inv_cancel]
  set bTilde : LeviG d := fun r => tri (uM r * bM r)
  set kTilde : LeviG d := fun r => ort (uM r * bM r)
  have hbTilde_B : ∀ r, bTilde r ∈ Bsub (d r) := fun r => tri_mem _
  have hkTilde_K : ∀ r, kTilde r ∈ Ksub (d r) := fun r => ort_mem _
  set v : GL (Fin n) ℝ := blockDiagGL hd uM * nP * (blockDiagGL hd uM)⁻¹
  have hvB : v ∈ Bsub n := unipotent_conj_mem_Bsub hd hnP_levi uM
  set bNew : GL (Fin n) ℝ := v * blockDiagGL hd bTilde
  have hbNewB : bNew ∈ Bsub n := (Bsub n).mul_mem hvB (blockDiagGL_mem_Bsub hd hbTilde_B)
  set kNew : GL (Fin n) ℝ := blockDiagGL hd kTilde * ort g
  have hkNewK : kNew ∈ Ksub n := (Ksub n).mul_mem (blockDiagGL_mem_Ksub hd hkTilde_K) (ort_mem g)
  have hsplit : (embKM hd u : GL (Fin n) ℝ) * g = bNew * kNew := by
    have hprod : uM * bM = bTilde * kTilde := funext fun r => split_real (uM r * bM r)
    have h1 : blockDiagGL hd uM * blockDiagGL hd bM =
        blockDiagGL hd bTilde * blockDiagGL hd kTilde := by
      rw [← map_mul, ← map_mul, hprod]
    calc (embKM hd u : GL (Fin n) ℝ) * g
        = blockDiagGL hd uM * (b * ort g) := by rw [← split_real g]; rfl
      _ = blockDiagGL hd uM * (nP * blockDiagGL hd bM * ort g) := by
            congr 1; simp only [nP]; group
      _ = v * (blockDiagGL hd uM * blockDiagGL hd bM) * ort g := by
            simp only [v]; group
      _ = bNew * kNew := by
            rw [h1]; simp only [bNew, kNew]; group
  have htri_eq : tri ((embKM hd u : GL (Fin n) ℝ) * g) = bNew :=
    (split_eq hbNewB hkNewK hsplit).1
  rw [htri_eq, modCharR_eq_modCharP_mul hd hbNewB]
  have hvP : v ∈ Psub d hd := Bsub_le_Psub hd hvB
  have hv_levi : leviProj hd ⟨v, hvP⟩ = 1 := by
    have h1 : (⟨v, hvP⟩ : Psub d hd) =
        ⟨blockDiagGL hd uM, blockDiagGL_mem_Psub hd uM⟩ * ⟨nP, hnP_mem⟩ *
          ⟨blockDiagGL hd uM, blockDiagGL_mem_Psub hd uM⟩⁻¹ := by
      ext1; rfl
    rw [h1, map_mul, map_mul, map_inv, hnP_levi, mul_one, mul_inv_cancel]
  have hbNew_levi : leviProj hd ⟨bNew, Bsub_le_Psub hd hbNewB⟩ = bTilde := by
    have h1 : (⟨bNew, Bsub_le_Psub hd hbNewB⟩ : Psub d hd) =
        ⟨v, hvP⟩ * ⟨blockDiagGL hd bTilde, blockDiagGL_mem_Psub hd bTilde⟩ := by
      ext1; rfl
    rw [h1, map_mul, hv_levi, one_mul, leviProj_blockDiagGL]
  have hdet_eq : ∀ r : Fin m,
      |((bTilde r : GL (Fin (d r)) ℝ) : Mat (d r)).det| =
        |((bM r : GL (Fin (d r)) ℝ) : Mat (d r)).det| := by
    intro r
    have hk_det : ∀ {k : GL (Fin (d r)) ℝ}, k ∈ Ksub (d r) → |(k : Mat (d r)).det| = 1 := by
      intro k hk
      have h1 : ((k : Mat (d r))ᵀ * (k : Mat (d r))).det = 1 := by rw [hk, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      have hsq : |(k : Mat (d r)).det| ^ 2 = 1 := by rw [sq_abs, sq, h1]
      nlinarith [abs_nonneg (k : Mat (d r)).det]
    have hs := congrArg (fun x : GL (Fin (d r)) ℝ => |(x : Mat (d r)).det|)
      (split_real (uM r * bM r))
    change |(uM r * bM r : GL (Fin (d r)) ℝ).val.det| =
        |(bTilde r * kTilde r : GL (Fin (d r)) ℝ).val.det| at hs
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul,
      hk_det (u r).2, hk_det (hkTilde_K r), one_mul, mul_one] at hs
    exact hs.symm
  rw [hbNew_levi]
  congr 1
  unfold modCharP
  rw [hbNew_levi]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hdet_eq r]

theorem parabolic_matrix_coeff_bound {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : LeviG d → H → H)
    (f₁ f₂ : GL (Fin n) ℝ → H)
    (hf₁ : ∀ (p : Psub d hd) (x : GL (Fin n) ℝ),
      f₁ ((p : GL (Fin n) ℝ) * x) =
        (Real.sqrt (modCharP hd p) : ℂ) • σ (leviProj hd p) (f₁ x))
    {C : ℝ}
    (hbound : ∀ (M : LeviG d) (k₁ k₂ : Ksub n),
      ‖@inner ℂ H _ (σ M (f₁ k₁)) (f₂ k₂)‖ ≤ C * ∏ r : Fin m, XiR (d r) (M r))
    (g : GL (Fin n) ℝ) :
    ‖∫ k : Ksub n, @inner ℂ H _ (f₁ ((k : GL (Fin n) ℝ) * g)) (f₂ k) ∂haarK n‖ ≤
      C * XiR n g := by
  let ψ : Ksub n → KM d → ℝ := fun k u =>
    Real.sqrt (modCharR n (tri ((embKM hd u : GL (Fin n) ℝ) * ((k : GL (Fin n) ℝ) * g))))
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    unfold Function.uncurry ψ
    exact continuous_sqrt_modCharR_tri.comp
      ((continuous_subtype_val.comp ((continuous_embKM hd).comp continuous_snd)).mul
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  let dom : Ksub n → ℝ := fun k => C * ∫ u : KM d, ψ k u ∂haarKM d
  have hdom_cont : Continuous dom := by
    refine continuous_const.mul ?_
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := haarKM d) hψ_cont isCompact_univ
  have hdom_int : Integrable dom (haarK n) :=
    hdom_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ k : Ksub n,
      ‖@inner ℂ H _ (f₁ ((k : GL (Fin n) ℝ) * g)) (f₂ k)‖ ≤ dom k := by
    intro k
    set kg := (k : GL (Fin n) ℝ) * g
    set bP : Psub d hd := ⟨tri kg, Bsub_le_Psub hd (tri_mem kg)⟩
    set k' : Ksub n := ⟨ort kg, ort_mem kg⟩
    have hf1_eq : f₁ kg = (Real.sqrt (modCharP hd bP) : ℂ) • σ (leviProj hd bP) (f₁ k') := by
      conv_lhs => rw [split_real kg]
      exact hf₁ bP k'
    rw [hf1_eq, inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_left (hbound (leviProj hd bP) k' k)
      (Real.sqrt_nonneg (modCharP hd bP))
    have hprod_eq : ∏ r : Fin m, XiR (d r) (leviProj hd bP r) =
        ∫ u : KM d, ∏ r : Fin m,
          Real.sqrt (modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) * leviProj hd bP r)))
          ∂haarKM d := by
      unfold XiR haarKM
      exact (integral_fintype_prod_eq_prod (μ := fun r => haarK (d r))
        (fun r (ur : Ksub (d r)) =>
          Real.sqrt (modCharR (d r) (tri ((ur : GL (Fin (d r)) ℝ) * leviProj hd bP r))))).symm
    have hpsi_eq : ∀ u : KM d,
        Real.sqrt (modCharP hd bP) *
          ∏ r : Fin m, Real.sqrt (modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) * leviProj hd bP r))) =
        ψ k u := by
      intro u
      have hnn : ∀ r : Fin m, 0 ≤ modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) * leviProj hd bP r)) :=
        fun r => (modCharR_pos (tri_mem _)).le
      rw [← Real.sqrt_prod _ (fun r _ => hnn r), ← Real.sqrt_mul (modCharP_pos hd bP).le]
      exact congrArg Real.sqrt (modCharR_tri_embKM_mul hd u kg)
    calc Real.sqrt (modCharP hd bP) * ‖@inner ℂ H _ (σ (leviProj hd bP) (f₁ k')) (f₂ k)‖
        ≤ Real.sqrt (modCharP hd bP) * (C * ∏ r : Fin m, XiR (d r) (leviProj hd bP r)) := h1
      _ = C * (Real.sqrt (modCharP hd bP) * ∏ r : Fin m, XiR (d r) (leviProj hd bP r)) := by ring
      _ = C * ∫ u : KM d, Real.sqrt (modCharP hd bP) *
            ∏ r : Fin m, Real.sqrt (modCharR (d r) (tri ((u r : GL (Fin (d r)) ℝ) * leviProj hd bP r)))
            ∂haarKM d := by rw [hprod_eq, integral_const_mul]
      _ = dom k := by
          unfold dom
          congr 1
          exact integral_congr_ae (Eventually.of_forall hpsi_eq)
  have hle : ‖∫ k : Ksub n, @inner ℂ H _ (f₁ ((k : GL (Fin n) ℝ) * g)) (f₂ k) ∂haarK n‖ ≤
      ∫ k : Ksub n, dom k ∂haarK n :=
    norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt)
  have heval : ∫ k : Ksub n, dom k ∂haarK n = C * XiR n g := by
    unfold dom
    rw [integral_const_mul]
    congr 1
    have hint_prod : Integrable (Function.uncurry ψ) ((haarK n).prod (haarKM d)) :=
      hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_integral_swap hint_prod]
    have hinner : ∀ u : KM d, ∫ k : Ksub n, ψ k u ∂haarK n = XiR n g := by
      intro u
      have h : (fun k : Ksub n => ψ k u) =
          fun k : Ksub n =>
            (fun j : Ksub n => Real.sqrt (modCharR n (tri ((j : GL (Fin n) ℝ) * g))))
              (embKM hd u * k) := by
        funext k
        simp only [ψ, Subgroup.coe_mul, mul_assoc]
      rw [h]
      exact integral_mul_left_eq_self
        (fun j : Ksub n => Real.sqrt (modCharR n (tri ((j : GL (Fin n) ℝ) * g)))) (embKM hd u)
    simp_rw [hinner]
    simp
  exact hle.trans_eq heval

abbrev LIdx (n : ℕ) := {p : Fin n ×ₗ Fin n // (ofLex p).2 < (ofLex p).1}

namespace LIdx

def row (p : LIdx n) : Fin n := (ofLex p.1).1

def col (p : LIdx n) : Fin n := (ofLex p.1).2

theorem col_lt_row (p : LIdx n) : p.col < p.row := p.2

def mk (i j : Fin n) (h : j < i) : LIdx n := ⟨toLex (i, j), h⟩

theorem lt_iff {p q : LIdx n} : q < p ↔ q.row < p.row ∨ q.row = p.row ∧ q.col < p.col :=
  Prod.Lex.lt_iff

end LIdx

abbrev LC (n : ℕ) := LIdx n → ℝ

def lmat (X : LC n) : Mat n := fun i j =>
  if h : j < i then X (LIdx.mk i j h) else if i = j then 1 else 0

theorem lmat_lower (X : LC n) {i j : Fin n} (h : i < j) : lmat X i j = 0 := by
  simp [lmat, not_lt.mpr h.le, h.ne]

theorem lmat_diag (X : LC n) (i : Fin n) : lmat X i i = 1 := by
  simp [lmat]

theorem lmat_sub (X : LC n) {i j : Fin n} (h : j < i) : lmat X i j = X (LIdx.mk i j h) := by
  simp [lmat, h]

theorem lmat_transpose_upper (X : LC n) : (lmat X)ᵀ.IsUpperTriangular := fun i j h => by
  rw [transpose_apply]
  exact lmat_lower X h

theorem det_lmat (X : LC n) : (lmat X).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular (lmat_transpose_upper X)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [transpose_apply, lmat_diag]

def lGL (X : LC n) : GL (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (lmat X) (by rw [det_lmat]; exact one_ne_zero)

theorem lGL_val (X : LC n) : ((lGL X : GL (Fin n) ℝ) : Mat n) = lmat X := rfl

theorem continuous_lmat : Continuous (lmat (n := n)) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : j < i
  · simp only [lmat, h, dite_true]
    exact continuous_apply _
  · simp only [lmat, h, dite_false]
    exact continuous_const

theorem continuous_lGL : Continuous (lGL (n := n)) := by
  rw [(isOpenEmbedding_val_GL n).isInducing.continuous_iff]
  exact continuous_lmat

def Nbar (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : Mat n)ᵀ.IsUpperTriangular ∧ ∀ i, (u : Mat n) i i = 1}
  one_mem' := ⟨by rw [Units.val_one, transpose_one]; exact blockTriangular_one, fun i => by simp⟩
  mul_mem' {u v} hu hv := by
    refine ⟨?_, fun i => ?_⟩
    · rw [Units.val_mul, transpose_mul]
      exact hv.1.mul hu.1
    · have h1 := upper_mul_diag hv.1 hu.1 i
      rw [← transpose_mul, ← Units.val_mul, transpose_apply, transpose_apply, transpose_apply,
        hu.2 i, hv.2 i, mul_one] at h1
      exact h1
  inv_mem' {u} hu := by
    have htr : ((u⁻¹ : GL (Fin n) ℝ) : Mat n)ᵀ.IsUpperTriangular := by
      let _ := Units.invertible u
      rw [Matrix.coe_units_inv, Matrix.transpose_nonsing_inv]
      exact blockTriangular_inv_of_blockTriangular hu.1
    refine ⟨htr, fun i => ?_⟩
    have h1 := upper_mul_diag hu.1 htr i
    rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one,
      Matrix.one_apply_eq, transpose_apply, transpose_apply, hu.2 i, one_mul] at h1
    exact h1.symm

theorem isClosed_Nbar : IsClosed (Nbar n : Set (GL (Fin n) ℝ)) := by
  have e : (Nbar n : Set (GL (Fin n) ℝ)) =
      {u : GL (Fin n) ℝ | ∀ i j, i < j → (u : Mat n) i j = 0} ∩
        {u : GL (Fin n) ℝ | ∀ i, (u : Mat n) i i = 1} := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j h => by simpa [transpose_apply] using h1 h, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j h => by simpa [transpose_apply] using h1 j i h, h2⟩
  rw [e]
  refine IsClosed.inter ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_entry i j) continuous_const
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_entry i i) continuous_const

instance polishSpace_Nbar : PolishSpace (Nbar n) := isClosed_Nbar.polishSpace

instance locallyCompactSpace_Nbar : LocallyCompactSpace (Nbar n) :=
  isClosed_Nbar.isClosedEmbedding_subtypeVal.locallyCompactSpace

def cNbar (u : Nbar n) : LC n := fun p => ((u : GL (Fin n) ℝ) : Mat n) p.row p.col

theorem continuous_cNbar : Continuous (cNbar (n := n)) :=
  continuous_pi fun p => (continuous_entry p.row p.col).comp continuous_subtype_val

theorem lmat_cNbar (u : Nbar n) : lmat (cNbar u) = ((u : GL (Fin n) ℝ) : Mat n) := by
  ext i j
  simp only [lmat, cNbar]
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, LIdx.mk, LIdx.row, LIdx.col]
  · simp [u.2.2 j]
  · simp only [not_lt.mpr h.le, dite_false, h.ne, ite_false]
    have h0 : ((u : GL (Fin n) ℝ) : Mat n)ᵀ j i = 0 := u.2.1 h
    exact h0.symm

theorem lGL_mem_Nbar (X : LC n) : lGL X ∈ Nbar n := ⟨lmat_transpose_upper X, lmat_diag X⟩

def lNbar (X : LC n) : Nbar n := ⟨lGL X, lGL_mem_Nbar X⟩

theorem cNbar_lNbar (X : LC n) : cNbar (lNbar X) = X := by
  funext p
  simp only [cNbar, lNbar, lGL_val]
  exact lmat_sub X p.col_lt_row

theorem lNbar_cNbar (u : Nbar n) : lNbar (cNbar u) = u :=
  Subtype.ext (Units.ext (lmat_cNbar u))

theorem continuous_lNbar : Continuous (lNbar (n := n)) :=
  Continuous.subtype_mk continuous_lGL _

def homeoNbar (n : ℕ) : Nbar n ≃ₜ LC n where
  toFun := cNbar
  invFun := lNbar
  left_inv := lNbar_cNbar
  right_inv := cNbar_lNbar
  continuous_toFun := continuous_cNbar
  continuous_invFun := continuous_lNbar

def haarNbar (n : ℕ) : Measure (Nbar n) := volume.comap cNbar

def lmulLC (u0 : Nbar n) : LC n →ₗ[ℝ] LC n where
  toFun X p := X p + ∑ k : Fin n, if h1 : p.col < k then
    if h2 : k < p.row then ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * X (LIdx.mk k p.col h1) else 0
    else 0
  map_add' X Y := by
    funext p
    simp only [Pi.add_apply]
    have h : ∀ k : Fin n,
        (if h1 : p.col < k then
          if h2 : k < p.row then
            ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * (X (LIdx.mk k p.col h1) + Y (LIdx.mk k p.col h1))
          else 0
        else 0) =
        (if h1 : p.col < k then
          if h2 : k < p.row then
            ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * X (LIdx.mk k p.col h1)
          else 0
        else 0) +
        (if h1 : p.col < k then
          if h2 : k < p.row then
            ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * Y (LIdx.mk k p.col h1)
          else 0
        else 0) := fun k => by split_ifs <;> ring
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

theorem cNbar_mul_left (u0 u : Nbar n) :
    cNbar (u0 * u) = lmulLC u0 (cNbar u) + cNbar u0 := by
  funext p
  simp only [Pi.add_apply, lmulLC, LinearMap.coe_mk, AddHom.coe_mk, cNbar, Subgroup.coe_mul,
    Units.val_mul, Matrix.mul_apply]
  have hzero : ∀ k : Fin n, k < p.col ∨ p.row < k →
      ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * ((u : GL (Fin n) ℝ) : Mat n) k p.col = 0 := by
    intro k hk
    rcases hk with h1 | h2
    · have hu : ((u : GL (Fin n) ℝ) : Mat n) k p.col = 0 := u.2.1 h1
      rw [hu, mul_zero]
    · have hu0 : ((u0 : GL (Fin n) ℝ) : Mat n) p.row k = 0 := u0.2.1 h2
      rw [hu0, zero_mul]
  have hsum : ∑ k : Fin n, ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * ((u : GL (Fin n) ℝ) : Mat n) k p.col =
      ((u0 : GL (Fin n) ℝ) : Mat n) p.row p.row * ((u : GL (Fin n) ℝ) : Mat n) p.row p.col +
      ((u0 : GL (Fin n) ℝ) : Mat n) p.row p.col * ((u : GL (Fin n) ℝ) : Mat n) p.col p.col +
      ∑ k : Fin n, if h1 : p.col < k then
        if h2 : k < p.row then
          ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * ((u : GL (Fin n) ℝ) : Mat n) k p.col
        else 0
      else 0 := by
    have hsplit : ∀ k : Fin n,
        ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * ((u : GL (Fin n) ℝ) : Mat n) k p.col =
        (if k = p.row then ((u0 : GL (Fin n) ℝ) : Mat n) p.row p.row * ((u : GL (Fin n) ℝ) : Mat n) p.row p.col else 0) +
        (if k = p.col then ((u0 : GL (Fin n) ℝ) : Mat n) p.row p.col * ((u : GL (Fin n) ℝ) : Mat n) p.col p.col else 0) +
        (if h1 : p.col < k then
          if h2 : k < p.row then
            ((u0 : GL (Fin n) ℝ) : Mat n) p.row k * ((u : GL (Fin n) ℝ) : Mat n) k p.col
          else 0
        else 0) := by
      intro k
      rcases lt_trichotomy k p.col with h1 | rfl | h1
      · have hne : k ≠ p.row := (h1.trans p.col_lt_row).ne
        simp [h1.ne, hne, not_lt.mpr h1.le, hzero k (Or.inl h1)]
      · simp only [p.col_lt_row.ne, lt_irrefl, dite_false, ite_true, ite_false, zero_add, add_zero]
      · rcases lt_trichotomy k p.row with h2 | rfl | h2
        · simp only [h1, h2, h1.ne', h2.ne, dite_true, ite_false, zero_add]
        · simp only [p.col_lt_row.ne', p.col_lt_row, lt_irrefl, dite_true, dite_false, ite_true,
            ite_false, add_zero]
        · rw [ite_eq_right h2.ne', ite_eq_right h1.ne', dite_eq_left h1,
            dite_eq_right (not_lt.mpr h2.le), add_zero, zero_add, hzero k (Or.inr h2)]
    rw [Finset.sum_congr rfl fun k _ => hsplit k]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  rw [hsum, u0.2.2 p.row, u.2.2 p.col, one_mul, mul_one]
  simp only [LIdx.row, LIdx.col, LIdx.mk, ofLex_toLex]
  ring

theorem det_lmulLC (u0 : Nbar n) : LinearMap.det (lmulLC u0) = 1 := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun p _ => ?_
    rw [transpose_apply, LinearMap.toMatrix'_apply]
    simp only [lmulLC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    have hz : ∑ k : Fin n, (if h1 : p.col < k then
        if h2 : k < p.row then
          ((u0 : GL (Fin n) ℝ) : Mat n) p.row k *
            Pi.single (M := fun _ => ℝ) p (1 : ℝ) (LIdx.mk k p.col h1)
        else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · have hne : LIdx.mk k p.col h1 ≠ p := fun he => h2.ne (congrArg LIdx.row he)
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rfl
      · rfl
    rw [hz, add_zero]
  · intro p q hqp
    change q < p at hqp
    rw [transpose_apply, LinearMap.toMatrix'_apply]
    simp only [lmulLC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne (ne_of_lt hqp), zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2
    · have hne : LIdx.mk k q.col h1 ≠ p := by
        intro he
        have hr : k = p.row := congrArg LIdx.row he
        have hc : q.col = p.col := by
          have h := congrArg LIdx.col he
          exact h
        rcases LIdx.lt_iff.mp hqp with hlt | ⟨_, hclt⟩
        · exact absurd (hr ▸ h2) (not_lt.mpr hlt.le)
        · exact hclt.ne hc
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · rfl
    · rfl

def rmulLC (u0 : Nbar n) : LC n →ₗ[ℝ] LC n where
  toFun X p := X p + ∑ k : Fin n, if h1 : p.col < k then
    if h2 : k < p.row then X (LIdx.mk p.row k h2) * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col else 0
    else 0
  map_add' X Y := by
    funext p
    simp only [Pi.add_apply]
    have h : ∀ k : Fin n,
        (if h1 : p.col < k then
          if h2 : k < p.row then
            (X (LIdx.mk p.row k h2) + Y (LIdx.mk p.row k h2)) * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col
          else 0
        else 0) =
        (if h1 : p.col < k then
          if h2 : k < p.row then
            X (LIdx.mk p.row k h2) * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col
          else 0
        else 0) +
        (if h1 : p.col < k then
          if h2 : k < p.row then
            Y (LIdx.mk p.row k h2) * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col
          else 0
        else 0) := fun k => by split_ifs <;> ring
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

theorem cNbar_mul_right (u u0 : Nbar n) :
    cNbar (u * u0) = rmulLC u0 (cNbar u) + cNbar u0 := by
  funext p
  simp only [Pi.add_apply, rmulLC, LinearMap.coe_mk, AddHom.coe_mk, cNbar, Subgroup.coe_mul,
    Units.val_mul, Matrix.mul_apply]
  have hzero : ∀ k : Fin n, k < p.col ∨ p.row < k →
      ((u : GL (Fin n) ℝ) : Mat n) p.row k * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col = 0 := by
    intro k hk
    rcases hk with h1 | h2
    · have hu0 : ((u0 : GL (Fin n) ℝ) : Mat n) k p.col = 0 := u0.2.1 h1
      rw [hu0, mul_zero]
    · have hu : ((u : GL (Fin n) ℝ) : Mat n) p.row k = 0 := u.2.1 h2
      rw [hu, zero_mul]
  have hsum : ∑ k : Fin n, ((u : GL (Fin n) ℝ) : Mat n) p.row k * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col =
      ((u : GL (Fin n) ℝ) : Mat n) p.row p.row * ((u0 : GL (Fin n) ℝ) : Mat n) p.row p.col +
      ((u : GL (Fin n) ℝ) : Mat n) p.row p.col * ((u0 : GL (Fin n) ℝ) : Mat n) p.col p.col +
      ∑ k : Fin n, if h1 : p.col < k then
        if h2 : k < p.row then
          ((u : GL (Fin n) ℝ) : Mat n) p.row k * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col
        else 0
      else 0 := by
    have hsplit : ∀ k : Fin n,
        ((u : GL (Fin n) ℝ) : Mat n) p.row k * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col =
        (if k = p.row then ((u : GL (Fin n) ℝ) : Mat n) p.row p.row * ((u0 : GL (Fin n) ℝ) : Mat n) p.row p.col else 0) +
        (if k = p.col then ((u : GL (Fin n) ℝ) : Mat n) p.row p.col * ((u0 : GL (Fin n) ℝ) : Mat n) p.col p.col else 0) +
        (if h1 : p.col < k then
          if h2 : k < p.row then
            ((u : GL (Fin n) ℝ) : Mat n) p.row k * ((u0 : GL (Fin n) ℝ) : Mat n) k p.col
          else 0
        else 0) := by
      intro k
      rcases lt_trichotomy k p.col with h1 | rfl | h1
      · have hne : k ≠ p.row := (h1.trans p.col_lt_row).ne
        simp [h1.ne, hne, not_lt.mpr h1.le, hzero k (Or.inl h1)]
      · simp only [p.col_lt_row.ne, lt_irrefl, dite_false, ite_true, ite_false, zero_add, add_zero]
      · rcases lt_trichotomy k p.row with h2 | rfl | h2
        · simp only [h1, h2, h1.ne', h2.ne, dite_true, ite_false, zero_add]
        · simp only [p.col_lt_row.ne', p.col_lt_row, lt_irrefl, dite_true, dite_false, ite_true,
            ite_false, add_zero]
        · rw [ite_eq_right h2.ne', ite_eq_right h1.ne', dite_eq_left h1,
            dite_eq_right (not_lt.mpr h2.le), add_zero, zero_add, hzero k (Or.inr h2)]
    rw [Finset.sum_congr rfl fun k _ => hsplit k]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  rw [hsum, u.2.2 p.row, u0.2.2 p.col, one_mul, mul_one]
  simp only [LIdx.row, LIdx.col, LIdx.mk, ofLex_toLex]
  ring

theorem det_rmulLC (u0 : Nbar n) : LinearMap.det (rmulLC u0) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun p _ => ?_
    rw [LinearMap.toMatrix'_apply]
    simp only [rmulLC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    have hz : ∑ k : Fin n, (if h1 : p.col < k then
        if h2 : k < p.row then
          Pi.single (M := fun _ => ℝ) p (1 : ℝ) (LIdx.mk p.row k h2) *
            ((u0 : GL (Fin n) ℝ) : Mat n) k p.col
        else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · have hne : LIdx.mk p.row k h2 ≠ p := fun he => h1.ne' (congrArg LIdx.col he)
        rw [Pi.single_eq_of_ne hne, zero_mul]
      · rfl
      · rfl
    rw [hz, add_zero]
  · intro p q hqp
    change q < p at hqp
    rw [LinearMap.toMatrix'_apply]
    simp only [rmulLC, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne (ne_of_gt hqp), zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2
    · have hne : LIdx.mk p.row k h2 ≠ q := by
        intro he
        have hr : p.row = q.row := by
          have h := congrArg LIdx.row he
          exact h
        have hc : k = q.col := congrArg LIdx.col he
        rcases LIdx.lt_iff.mp hqp with hlt | ⟨_, hclt⟩
        · exact hlt.ne' hr
        · exact absurd (hc ▸ h1) (not_lt.mpr hclt.le)
      rw [Pi.single_eq_of_ne hne, zero_mul]
    · rfl
    · rfl

theorem volume_preimage_affine_det_one (L : LC n →ₗ[ℝ] LC n) (hdet : LinearMap.det L = 1)
    (c : LC n) {S : Set (LC n)} (hS : MeasurableSet S) :
    volume ((fun X => L X + c) ⁻¹' S) = volume S := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hpre : (fun X => L X + c) ⁻¹' S = L ⁻¹' ((· + c) ⁻¹' S) := rfl
  rw [hpre, ← Measure.map_apply hLc.measurable (hS.preimage (measurable_add_const c)),
    map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
    hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul,
    ← Measure.map_apply (measurable_add_const c) hS, map_add_right_eq_self]

instance isMulLeftInvariant_haarNbar : IsMulLeftInvariant (haarNbar n) := by
  refine ⟨fun u0 => ?_⟩
  ext E hE
  have hme : MeasurableEmbedding (cNbar (n := n)) :=
    (homeoNbar n).toMeasurableEquiv.measurableEmbedding
  rw [Measure.map_apply (measurable_const_mul u0) hE, haarNbar, hme.comap_apply, hme.comap_apply]
  have e : cNbar '' ((fun u => u0 * u) ⁻¹' E) =
      (fun X => lmulLC u0 X + cNbar u0) ⁻¹' (cNbar '' E) := by
    ext X
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u0 * u, hu, cNbar_mul_left u0 u⟩
    · rintro ⟨v, hv, hX⟩
      refine ⟨lNbar X, ?_, cNbar_lNbar X⟩
      show u0 * lNbar X ∈ E
      have heq : cNbar (u0 * lNbar X) = cNbar v := by
        rw [cNbar_mul_left, cNbar_lNbar, hX]
      have hinj : u0 * lNbar X = v := (homeoNbar n).injective (show homeoNbar n (u0 * lNbar X) = homeoNbar n v from heq)
      rwa [hinj]
  rw [e]
  exact volume_preimage_affine_det_one (lmulLC u0) (det_lmulLC u0) (cNbar u0)
    (hme.measurableSet_image' hE)

instance isMulRightInvariant_haarNbar : IsMulRightInvariant (haarNbar n) := by
  refine ⟨fun u0 => ?_⟩
  ext E hE
  have hme : MeasurableEmbedding (cNbar (n := n)) :=
    (homeoNbar n).toMeasurableEquiv.measurableEmbedding
  rw [Measure.map_apply (measurable_mul_const u0) hE, haarNbar, hme.comap_apply, hme.comap_apply]
  have e : cNbar '' ((fun u => u * u0) ⁻¹' E) =
      (fun X => rmulLC u0 X + cNbar u0) ⁻¹' (cNbar '' E) := by
    ext X
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * u0, hu, cNbar_mul_right u u0⟩
    · rintro ⟨v, hv, hX⟩
      refine ⟨lNbar X, ?_, cNbar_lNbar X⟩
      show lNbar X * u0 ∈ E
      have heq : cNbar (lNbar X * u0) = cNbar v := by
        rw [cNbar_mul_right, cNbar_lNbar, hX]
      have hinj : lNbar X * u0 = v := (homeoNbar n).injective (show homeoNbar n (lNbar X * u0) = homeoNbar n v from heq)
      rwa [hinj]
  rw [e]
  exact volume_preimage_affine_det_one (rmulLC u0) (det_rmulLC u0) (cNbar u0)
    (hme.measurableSet_image' hE)

theorem measurableEmbedding_cNbar : MeasurableEmbedding (cNbar (n := n)) :=
  (homeoNbar n).toMeasurableEquiv.measurableEmbedding

instance isFiniteMeasureOnCompacts_haarNbar : IsFiniteMeasureOnCompacts (haarNbar n) := by
  refine ⟨fun C hC => ?_⟩
  rw [haarNbar, measurableEmbedding_cNbar.comap_apply]
  exact (hC.image continuous_cNbar).measure_lt_top

instance isOpenPosMeasure_haarNbar : IsOpenPosMeasure (haarNbar n) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [haarNbar, measurableEmbedding_cNbar.comap_apply]
  exact (((homeoNbar n).isOpenMap U hU).measure_pos volume (hne.image _)).ne'

instance isHaarMeasure_haarNbar : IsHaarMeasure (haarNbar n) where

theorem lintegral_haarNbar (F : Nbar n → ℝ≥0∞) :
    ∫⁻ u, F u ∂haarNbar n = ∫⁻ X : LC n, F (lNbar X) ∂volume := by
  have h1 : F = fun u => (fun X => F (lNbar X)) (cNbar u) :=
    funext fun u => by simp [lNbar_cNbar]
  have hrg : Set.range (cNbar (n := n)) = Set.univ := (homeoNbar n).surjective.range_eq
  conv_lhs => rw [h1]
  rw [← measurableEmbedding_cNbar.lintegral_map (μ := haarNbar n) (fun X => F (lNbar X)), haarNbar,
    measurableEmbedding_cNbar.map_comap, hrg, restrict_univ]

abbrev SignDiag (n : ℕ) := Fin n → Bool

def signVal (b : Bool) : ℝ := if b then 1 else -1

theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

def signGL (s : SignDiag n) : GL (Fin n) ℝ where
  val := diagonal fun i => signVal (s i)
  inv := diagonal fun i => signVal (s i)
  val_inv := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one
    exact signVal_mul_self (s _)
  inv_val := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one
    exact signVal_mul_self (s _)

theorem signGL_val (s : SignDiag n) :
    ((signGL s : GL (Fin n) ℝ) : Mat n) = diagonal fun i => signVal (s i) := rfl

theorem signGL_inv (s : SignDiag n) : (signGL s)⁻¹ = signGL s := Units.ext rfl

theorem signGL_mul_self (s : SignDiag n) : signGL s * signGL s = 1 := by
  conv_rhs => rw [← mul_inv_cancel (signGL s)]
  rw [signGL_inv]

theorem signGL_mem_Ksub (s : SignDiag n) : signGL s ∈ Ksub n := by
  change (diagonal fun i => signVal (s i))ᵀ * diagonal (fun i => signVal (s i)) = 1
  rw [diagonal_transpose, diagonal_mul_diagonal]
  convert diagonal_one
  exact signVal_mul_self (s _)

theorem signGL_conj_Bsub (s : SignDiag n) {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    signGL s * b * signGL s ∈ Bsub n := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Units.val_mul, Units.val_mul, signGL_val]
    exact ((blockTriangular_diagonal _).mul hb.1).mul (blockTriangular_diagonal _)
  · rw [Units.val_mul, Units.val_mul, signGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
      mul_right_comm, signVal_mul_self, one_mul]
    exact hb.2 i

theorem signGL_conj_diag (s : SignDiag n) (g : GL (Fin n) ℝ) (i : Fin n) :
    ((signGL s * g * signGL s : GL (Fin n) ℝ) : Mat n) i i = (g : Mat n) i i := by
  rw [Units.val_mul, Units.val_mul, signGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_right_comm, signVal_mul_self, one_mul]

theorem tri_signGL_mul (s : SignDiag n) (g : GL (Fin n) ℝ) :
    tri (signGL s * g) = signGL s * tri g * signGL s := by
  have he : signGL s * g = (signGL s * tri g * signGL s) * (signGL s * ort g) := by
    conv_lhs => rw [split_real g]
    calc signGL s * (tri g * ort g)
        = signGL s * tri g * (signGL s * signGL s) * ort g := by
            rw [signGL_mul_self, mul_one, mul_assoc]
      _ = (signGL s * tri g * signGL s) * (signGL s * ort g) := by group
  exact (split_eq (signGL_conj_Bsub s (tri_mem g))
    ((Ksub n).mul_mem (signGL_mem_Ksub s) (ort_mem g)) he).1

theorem modCharR_tri_signGL (s : SignDiag n) (g : GL (Fin n) ℝ) :
    modCharR n (tri (signGL s * g)) = modCharR n (tri g) := by
  rw [tri_signGL_mul]
  unfold modCharR
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [signGL_conj_diag]

def tailIdx (n r : ℕ) (hr : r ≤ n) (i : Fin r) : Fin n := ⟨n - r + i.val, by omega⟩

def tailSub (r : ℕ) (hr : r ≤ n) (M : Mat n) : Mat r :=
  fun i j => M (tailIdx n r hr i) (tailIdx n r hr j)

def GoodLU (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {g | ∀ (r : ℕ) (hr : r ≤ n), (tailSub r hr (g : Mat n)).det ≠ 0}

theorem exists_udl : ∀ (n : ℕ) (M : Mat n),
    (∀ (r : ℕ) (hr : r ≤ n), (tailSub r hr M).det ≠ 0) →
    ∃ (s : SignDiag n) (b : GL (Fin n) ℝ) (u : GL (Fin n) ℝ),
      b ∈ Bsub n ∧ u ∈ Nbar n ∧ ((signGL s * b * u : GL (Fin n) ℝ) : Mat n) = M
  | 0, M, _ =>
    ⟨fun i => i.elim0, 1, 1, (Bsub 0).one_mem, (Nbar 0).one_mem, by ext i; exact i.elim0⟩
  | n + 1, M, hM => by
    set d : ℝ := M (Fin.last n) (Fin.last n) with hd_def
    have hd_ne : d ≠ 0 := by
      have h1 := hM 1 (Nat.succ_le_succ (Nat.zero_le n))
      have heq : (tailSub 1 (Nat.succ_le_succ (Nat.zero_le n)) M).det = d := by
        rw [Matrix.det_fin_one]
        simp only [tailSub, tailIdx, Fin.val_zero, add_zero]
        rfl
      rwa [heq] at h1
    let col : Fin n → ℝ := fun i => M i.castSucc (Fin.last n) / d
    let row : Fin n → ℝ := fun j => M (Fin.last n) j.castSucc / d
    let S : Mat n := fun i j => M i.castSucc j.castSucc - d * col i * row j
    have hS_det : ∀ (r : ℕ) (hr : r ≤ n), (tailSub r hr S).det ≠ 0 := by
      intro r hr
      have hM_r := hM (r + 1) (Nat.succ_le_succ hr)
      let Ur : Mat (r + 1) := fun i j =>
        Fin.lastCases (if j = Fin.last r then 1 else 0)
          (fun i' => Fin.lastCases (col (tailIdx n r hr i'))
            (fun j' => if i' = j' then 1 else 0) j) i
      let Lr : Mat (r + 1) := fun i j =>
        Fin.lastCases (Fin.lastCases 1 (fun j' => row (tailIdx n r hr j')) j)
          (fun i' => Fin.lastCases 0 (fun j' => if i' = j' then 1 else 0) j) i
      let Dr : Mat (r + 1) := fun i j =>
        Fin.lastCases (Fin.lastCases d (fun _ => 0) j)
          (fun i' => Fin.lastCases 0 (fun j' => tailSub r hr S i' j') j) i
      have hprod : tailSub (r + 1) (Nat.succ_le_succ hr) M = Ur * Dr * Lr := by
        ext i j
        have hcast : ∀ i' : Fin r, tailIdx (n + 1) (r + 1) (Nat.succ_le_succ hr) i'.castSucc =
            (tailIdx n r hr i').castSucc := fun i' => by
          apply Fin.ext
          simp only [tailIdx, Fin.val_castSucc, Nat.succ_sub_succ]
        have hlast : tailIdx (n + 1) (r + 1) (Nat.succ_le_succ hr) (Fin.last r) = Fin.last n := by
          apply Fin.ext
          simp only [tailIdx, Fin.val_last, Nat.succ_sub_succ]
          omega
        have hUD : ∀ a b : Fin (r + 1), (Ur * Dr) a b =
            Fin.lastCases (Fin.lastCases d (fun _ => 0) b)
              (fun a' => Fin.lastCases (d * col (tailIdx n r hr a'))
                (fun b' => tailSub r hr S a' b') b) a := by
          intro a b
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          induction a using Fin.lastCases with
          | last =>
            induction b using Fin.lastCases with
            | last =>
              simp [Ur, Dr, Fin.castSucc_ne_last]
            | cast b' =>
              simp [Ur, Dr, Fin.castSucc_ne_last]
          | cast a' =>
            induction b using Fin.lastCases with
            | last =>
              simp [Ur, Dr, mul_comm]
            | cast b' =>
              simp only [Ur, Dr, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
              rw [Finset.sum_eq_single a']
              · simp
              · intro k _ hka
                simp [Ne.symm hka]
              · simp
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp_rw [hUD]
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last =>
            simp only [tailSub, hlast, Fin.lastCases_last, Lr, mul_one]
            simp [hd_def]
          | cast j' =>
            simp only [tailSub, hlast, hcast, Fin.lastCases_last, Fin.lastCases_castSucc, Lr,
              zero_mul, Finset.sum_const_zero, zero_add]
            simp only [row]
            field_simp
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            simp only [tailSub, hcast, hlast, Fin.lastCases_castSucc, Fin.lastCases_last, Lr,
              mul_zero, Finset.sum_const_zero, zero_add, mul_one]
            simp only [col]
            field_simp
          | cast j' =>
            simp only [tailSub, hcast, Fin.lastCases_castSucc, Fin.lastCases_last, Lr]
            rw [Finset.sum_eq_single j']
            · simp only [ite_true, mul_one, S]
              ring
            · intro k _ hkj
              simp [hkj]
            · simp
      have hUr_det : Ur.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular]
        · refine Finset.prod_eq_one fun i _ => ?_
          induction i using Fin.lastCases with
          | last => simp [Ur]
          | cast i' => simp [Ur]
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact absurd hij (lt_irrefl _)
            | cast j' => simp [Ur, Fin.castSucc_ne_last]
          | cast i' =>
            induction j using Fin.lastCases with
            | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last i').le)
            | cast j' =>
              have hlt : j' < i' := Fin.castSucc_lt_castSucc_iff.mp hij
              simp [Ur, hlt.ne']
      have hLr_det : Lr.det = 1 := by
        rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
        · refine Finset.prod_eq_one fun i _ => ?_
          rw [transpose_apply]
          induction i using Fin.lastCases with
          | last => simp [Lr]
          | cast i' => simp [Lr]
        · intro i j hij
          rw [transpose_apply]
          induction j using Fin.lastCases with
          | last => exact absurd hij (not_lt.mpr (Fin.le_last i))
          | cast j' =>
            induction i using Fin.lastCases with
            | last => simp [Lr]
            | cast i' =>
              have hlt : j' < i' := Fin.castSucc_lt_castSucc_iff.mp hij
              simp [Lr, hlt.ne]
      have hDr_det : Dr.det = (tailSub r hr S).det * d := by
        rw [Matrix.det_succ_row Dr (Fin.last r)]
        rw [Fin.sum_univ_castSucc]
        have hz : ∑ i : Fin r, (-1) ^ ((Fin.last r : ℕ) + (i.castSucc : ℕ)) *
            Dr (Fin.last r) i.castSucc * (Dr.submatrix (Fin.last r).succAbove i.castSucc.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [Dr]
        rw [hz, zero_add]
        have hsign : (-1 : ℝ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [hsign, one_mul]
        have hDr_last : Dr (Fin.last r) (Fin.last r) = d := by simp [Dr]
        have hsub : Dr.submatrix (Fin.last r).succAbove (Fin.last r).succAbove = tailSub r hr S := by
          ext i j
          rw [Matrix.submatrix_apply, Fin.succAbove_last]
          simp [Dr]
        rw [hDr_last, hsub, mul_comm]
      rw [hprod, Matrix.det_mul, Matrix.det_mul, hUr_det, hLr_det, hDr_det, one_mul, mul_one] at hM_r
      exact left_ne_zero_of_mul hM_r
    obtain ⟨s', b', u', hb', hu', hSeq⟩ := exists_udl n S hS_det
    let sLast : Bool := decide (0 < d)
    have hsign_d : signVal sLast * |d| = d := by
      unfold signVal sLast
      by_cases hpos : 0 < d
      · simp [hpos, abs_of_pos hpos]
      · have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd_ne
        simp [hpos, abs_of_neg hneg]
    let s : SignDiag (n + 1) := Fin.lastCases sLast s'
    let col' : Fin n → ℝ := fun i => signVal (s' i) * signVal sLast * |d| * col i
    let bMat : Mat (n + 1) := fun i j =>
      Fin.lastCases (Fin.lastCases |d| (fun _ => 0) j)
        (fun i' => Fin.lastCases (col' i') (fun j' => (b' : Mat n) i' j') j) i
    let uMat : Mat (n + 1) := fun i j =>
      Fin.lastCases (Fin.lastCases 1 (fun j' => row j') j)
        (fun i' => Fin.lastCases 0 (fun j' => (u' : Mat n) i' j') j) i
    have hbMat_upper : bMat.IsUpperTriangular := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j' => simp [bMat]
      | cast i' =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last i').le)
        | cast j' =>
          simp only [bMat, Fin.lastCases_castSucc]
          exact hb'.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
    have hbMat_diag : ∀ i : Fin (n + 1), 0 < bMat i i := by
      intro i
      induction i using Fin.lastCases with
      | last => simp [bMat, abs_pos.mpr hd_ne]
      | cast i' => simp [bMat, hb'.2 i']
    have hbMat_det : bMat.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hbMat_upper]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hbMat_diag i).ne'
    let b : GL (Fin (n + 1)) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero bMat hbMat_det
    have huMat_tr : uMatᵀ.IsUpperTriangular := by
      intro i j hij
      rw [transpose_apply]
      induction j using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last i))
      | cast j' =>
        induction i using Fin.lastCases with
        | last => simp [uMat]
        | cast i' =>
          simp only [uMat, Fin.lastCases_castSucc]
          exact hu'.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
    have huMat_diag : ∀ i : Fin (n + 1), uMat i i = 1 := by
      intro i
      induction i using Fin.lastCases with
      | last => simp [uMat]
      | cast i' => simp [uMat, hu'.2 i']
    have huMat_det : uMat.det ≠ 0 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular huMat_tr]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [transpose_apply, huMat_diag i]
      exact one_ne_zero
    let u : GL (Fin (n + 1)) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero uMat huMat_det
    refine ⟨s, b, u, ⟨hbMat_upper, hbMat_diag⟩, ⟨huMat_tr, huMat_diag⟩, ?_⟩
    rw [Units.val_mul, Units.val_mul, signGL_val, Matrix.mul_assoc]
    ext i j
    rw [Matrix.diagonal_mul]
    change signVal (s i) * (bMat * uMat) i j = M i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [s, bMat, uMat, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul,
          Finset.sum_const_zero, zero_add, mul_one]
        exact hsign_d
      | cast j' =>
        simp only [s, bMat, uMat, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul,
          Finset.sum_const_zero, zero_add]
        rw [← mul_assoc, hsign_d]
        simp only [row]
        field_simp
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [s, bMat, uMat, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero,
          Finset.sum_const_zero, zero_add, mul_one, col']
        have h1 : signVal (s' i') * (signVal (s' i') * signVal sLast * |d| * col i') =
            d * col i' := by
          calc signVal (s' i') * (signVal (s' i') * signVal sLast * |d| * col i')
              = (signVal (s' i') * signVal (s' i')) * (signVal sLast * |d|) * col i' := by ring
            _ = d * col i' := by rw [signVal_mul_self, hsign_d, one_mul]
        rw [h1]
        simp only [col]
        field_simp
      | cast j' =>
        simp only [s, bMat, uMat, Fin.lastCases_castSucc, Fin.lastCases_last, col']
        have hS_ij : signVal (s' i') * ∑ k : Fin n, (b' : Mat n) i' k * (u' : Mat n) k j' =
            S i' j' := by
          have h := hSeq
          rw [Units.val_mul, Units.val_mul, signGL_val, Matrix.mul_assoc] at h
          have hij := congrFun (congrFun h i') j'
          rw [Matrix.diagonal_mul, Matrix.mul_apply] at hij
          exact hij
        rw [mul_add, hS_ij]
        have h2 : signVal (s' i') * (signVal (s' i') * signVal sLast * |d| * col i' * row j') =
            d * col i' * row j' := by
          calc signVal (s' i') * (signVal (s' i') * signVal sLast * |d| * col i' * row j')
              = (signVal (s' i') * signVal (s' i')) * (signVal sLast * |d|) * col i' * row j' := by
                ring
            _ = d * col i' * row j' := by rw [signVal_mul_self, hsign_d, one_mul]
        rw [h2]
        simp only [S]
        ring

theorem udl_unique {s₁ s₂ : SignDiag n} {b₁ b₂ u₁ u₂ : GL (Fin n) ℝ}
    (hb₁ : b₁ ∈ Bsub n) (hb₂ : b₂ ∈ Bsub n) (hu₁ : u₁ ∈ Nbar n) (hu₂ : u₂ ∈ Nbar n)
    (he : signGL s₁ * b₁ * u₁ = signGL s₂ * b₂ * u₂) :
    s₁ = s₂ ∧ b₁ = b₂ ∧ u₁ = u₂ := by
  set x : GL (Fin n) ℝ := (signGL s₂ * b₂)⁻¹ * (signGL s₁ * b₁)
  have hx_eq : x = u₂ * u₁⁻¹ := by
    calc x = (signGL s₂ * b₂)⁻¹ * (signGL s₁ * b₁) := rfl
      _ = (signGL s₂ * b₂)⁻¹ * (signGL s₁ * b₁ * u₁) * u₁⁻¹ := by group
      _ = (signGL s₂ * b₂)⁻¹ * (signGL s₂ * b₂ * u₂) * u₁⁻¹ := by rw [he]
      _ = u₂ * u₁⁻¹ := by group
  have hxN : x ∈ Nbar n := hx_eq ▸ (Nbar n).mul_mem hu₂ ((Nbar n).inv_mem hu₁)
  have hxU : (x : Mat n).IsUpperTriangular := by
    have h1 : x = b₂⁻¹ * signGL s₂ * signGL s₁ * b₁ := by
      calc x = (signGL s₂ * b₂)⁻¹ * (signGL s₁ * b₁) := rfl
        _ = b₂⁻¹ * (signGL s₂)⁻¹ * signGL s₁ * b₁ := by rw [_root_.mul_inv_rev]; group
        _ = b₂⁻¹ * signGL s₂ * signGL s₁ * b₁ := by rw [signGL_inv]
    rw [h1, Units.val_mul, Units.val_mul, Units.val_mul, signGL_val, signGL_val]
    exact ((((Bsub n).inv_mem hb₂).1.mul (blockTriangular_diagonal _)).mul
      (blockTriangular_diagonal _)).mul hb₁.1
  have hx1 : x = 1 := by
    apply Units.ext
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Units.val_one, Matrix.one_apply_ne h.ne]
      exact hxN.1 h
    · rw [Units.val_one, Matrix.one_apply_eq]
      exact hxN.2 i
    · rw [Units.val_one, Matrix.one_apply_ne h.ne']
      exact hxU h
  have hu : u₁ = u₂ := by
    rw [hx1] at hx_eq
    exact (mul_inv_eq_one.mp hx_eq.symm).symm
  have hsb : signGL s₁ * b₁ = signGL s₂ * b₂ := by
    rw [inv_mul_eq_one] at hx1
    exact hx1.symm
  have hs : s₁ = s₂ := by
    funext i
    have hdiag := congrFun (congrFun (congrArg (fun g : GL (Fin n) ℝ => (g : Mat n)) hsb) i) i
    rw [Units.val_mul, Units.val_mul, signGL_val, signGL_val, Matrix.diagonal_mul,
      Matrix.diagonal_mul] at hdiag
    by_cases h1 : s₁ i = s₂ i
    · exact h1
    · exfalso
      cases h1' : s₁ i <;> cases h2' : s₂ i
      · exact h1 (h1'.trans h2'.symm)
      · rw [h1', h2'] at hdiag
        simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hdiag
        linarith [hb₁.2 i, hb₂.2 i]
      · rw [h1', h2'] at hdiag
        simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hdiag
        linarith [hb₁.2 i, hb₂.2 i]
      · exact h1 (h1'.trans h2'.symm)
  subst hs
  exact ⟨rfl, mul_left_cancel hsb, hu⟩

theorem measurePreserving_curry_vol (a b : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℝ) volume volume := by
  suffices h : MeasurePreserving (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm volume volume from
    h.symm
  let e : (Fin a → Fin b → ℝ) ≃L[ℝ] (Fin a × Fin b → ℝ) :=
    { toFun := fun g p => g p.1 p.2
      invFun := fun f i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j) }
  have he : (e : (Fin a → Fin b → ℝ) → (Fin a × Fin b → ℝ)) =
      (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm := rfl
  refine ⟨(MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm.measurable, ?_⟩
  let μ : Measure (Fin a × Fin b → ℝ) :=
    Measure.map (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm volume
  have hvol_add : (volume : Measure (Fin a → Fin b → ℝ)).IsAddLeftInvariant := by
    refine ⟨fun c => ?_⟩
    have h1 : (fun x : Fin a → Fin b → ℝ => c + x) = fun x i => c i + x i := rfl
    change Measure.map (fun x : Fin a → Fin b → ℝ => c + x)
      (Measure.pi fun _ : Fin a => (volume : Measure (Fin b → ℝ))) =
      Measure.pi fun _ : Fin a => (volume : Measure (Fin b → ℝ))
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (measurable_const_add c) (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin a → Fin b → ℝ => c + x) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => (c i + ·) ⁻¹' s i := by
      ext x; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Measure.map_apply (measurable_const_add (c i)) (hs i), map_add_left_eq_self]
  have hμ_add : μ.IsAddLeftInvariant := by
    refine ⟨fun c => ?_⟩
    show Measure.map (c + ·) (Measure.map e volume) = Measure.map e volume
    rw [Measure.map_map (measurable_const_add c) e.continuous.measurable]
    have hcomp : (fun x => c + x) ∘ (e : (Fin a → Fin b → ℝ) → (Fin a × Fin b → ℝ)) =
        (e : (Fin a → Fin b → ℝ) → (Fin a × Fin b → ℝ)) ∘ (fun y => e.symm c + y) := by
      funext y; simp [map_add]
    rw [hcomp, ← Measure.map_map e.continuous.measurable (measurable_const_add (e.symm c)),
      map_add_left_eq_self]
  have hμ_fin : IsFiniteMeasureOnCompacts μ := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm.measurable hK.measurableSet]
    obtain ⟨M, hM⟩ := (hK.image e.symm.continuous).isBounded.subset_closedBall 0
    have hsub : (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm ⁻¹' K ⊆
        Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin b => Metric.closedBall (0 : ℝ) M := by
      intro x hx i _ j _
      have h1 : e.symm (e x) ∈ Metric.closedBall (0 : Fin a → Fin b → ℝ) M :=
        hM ⟨e x, hx, rfl⟩
      rw [e.symm_apply_apply, Metric.mem_closedBall, dist_zero_right] at h1
      have h2 := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
      have h3 := (pi_norm_le_iff_of_nonneg (norm_nonneg (x i))).mp le_rfl j
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h3.trans (h2.trans h1)
    calc (volume : Measure (Fin a → Fin b → ℝ)) ((MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm ⁻¹' K)
        ≤ (volume : Measure (Fin a → Fin b → ℝ))
            (Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin b => Metric.closedBall (0 : ℝ) M) :=
          measure_mono hsub
      _ < ⊤ := by
          show (Measure.pi fun _ : Fin a => (Measure.pi fun _ : Fin b => (volume : Measure ℝ)))
            (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℝ) M) < ⊤
          rw [Measure.pi_pi]
          exact ENNReal.prod_lt_top fun _ _ => by
            rw [Measure.pi_pi]
            exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top
  have hsmul := isAddLeftInvariant_eq_smul μ volume
  set Q : Set (Fin a × Fin b → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQ_vol : (volume : Measure (Fin a × Fin b → ℝ)) Q = 1 := by
    show (Measure.pi fun _ : Fin a × Fin b => (volume : Measure ℝ)) Q = 1
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    simp [Real.volume_Icc]
  have hQ_μ : μ Q = 1 := by
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm.measurable hQ_meas]
    have hpre : (MeasurableEquiv.curry (Fin a) (Fin b) ℝ).symm ⁻¹' Q =
        Set.univ.pi fun _ : Fin a => Set.univ.pi fun _ : Fin b => Icc (0 : ℝ) 1 := by
      ext f
      simp only [Q, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        MeasurableEquiv.curry_symm_apply, Function.uncurry_apply_pair, Prod.forall]
    rw [hpre]
    show (Measure.pi fun _ : Fin a => (Measure.pi fun _ : Fin b => (volume : Measure ℝ)))
      (Set.univ.pi fun _ => Set.univ.pi fun _ => Icc (0 : ℝ) 1) = 1
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    simp [Real.volume_Icc]
  have hsf : addHaarScalarFactor μ volume = 1 := by
    have h := congrArg (fun ν : Measure (Fin a × Fin b → ℝ) => ν Q) hsmul
    simp only [Measure.smul_apply, hQ_μ, hQ_vol, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  change μ = volume
  rw [hsmul, hsf, one_smul]

theorem volume_det_eq_zero : ∀ (r : ℕ), volume {X : E r | (Matrix.of X).det = 0} = 0
  | 0 => by
    have h : {X : E 0 | (Matrix.of X).det = 0} = ∅ := by
      ext X
      simp [Matrix.det_isEmpty]
    rw [h, measure_empty]
  | r + 1 => by
    let eIdx : (Fin (r + 1) × Fin (r + 1)) ≃ (Unit ⊕ {p : Fin (r + 1) × Fin (r + 1) // p ≠ (0, 0)}) :=
      { toFun := fun p => if h : p = (0, 0) then Sum.inl () else Sum.inr ⟨p, h⟩
        invFun := fun s => match s with
          | Sum.inl () => (0, 0)
          | Sum.inr q => q.1
        left_inv := fun p => by by_cases h : p = (0, 0) <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨⟩ | ⟨q, hq⟩
          · simp
          · simp [hq] }
    let eFlat : E (r + 1) ≃ᵐ (Fin (r + 1) × Fin (r + 1) → ℝ) :=
      (MeasurableEquiv.curry (Fin (r + 1)) (Fin (r + 1)) ℝ).symm
    have hmp_flat : MeasurePreserving eFlat volume volume :=
      (measurePreserving_curry_vol (r + 1) (r + 1)).symm
    let eSplit : (Fin (r + 1) × Fin (r + 1) → ℝ) ≃ᵐ
        (ℝ × ({p : Fin (r + 1) × Fin (r + 1) // p ≠ (0, 0)} → ℝ)) :=
      ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))).trans
        ((MeasurableEquiv.funUnique Unit ℝ).prodCongr (MeasurableEquiv.refl _))
    have hmp_split : MeasurePreserving eSplit volume (volume.prod volume) := by
      refine ((measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eIdx).trans
        (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ)))).trans ?_
      exact MeasurePreserving.prod (measurePreserving_funUnique (volume : Measure ℝ) Unit)
        (MeasurePreserving.id _)
    let eTotal := eFlat.trans eSplit
    have hmp_total : MeasurePreserving eTotal volume (volume.prod volume) :=
      hmp_split.comp hmp_flat
    let subMap : E (r + 1) → E r := fun X i j => X i.succ j.succ
    have hsub_zero : volume {X : E (r + 1) | (Matrix.of (subMap X)).det = 0} = 0 := by
      let eSub : (Fin (r + 1) × Fin (r + 1)) ≃
          ((Fin r × Fin r) ⊕ {p : Fin (r + 1) × Fin (r + 1) // ¬ (0 < p.1.val ∧ 0 < p.2.val)}) :=
        { toFun := fun p =>
            if h : 0 < p.1.val ∧ 0 < p.2.val then
              Sum.inl (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
            else Sum.inr ⟨p, h⟩
          invFun := fun s => match s with
            | Sum.inl (i, j) => (i.succ, j.succ)
            | Sum.inr q => q.1
          left_inv := fun p => by
            dsimp only
            by_cases h : 0 < p.1.val ∧ 0 < p.2.val
            · rw [dite_eq_left h]
              ext <;> simp <;> omega
            · rw [dite_eq_right h]
          right_inv := fun s => by
            rcases s with ⟨i, j⟩ | ⟨q, hq⟩
            · dsimp only
              have h1 : 0 < i.succ.val ∧ 0 < j.succ.val := ⟨Nat.succ_pos _, Nat.succ_pos _⟩
              rw [dite_eq_left h1]
              simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
            · dsimp only
              rw [dite_eq_right hq] }
      let eSubM : (Fin (r + 1) × Fin (r + 1) → ℝ) ≃ᵐ
          ((Fin r × Fin r → ℝ) × ({p : Fin (r + 1) × Fin (r + 1) // ¬ (0 < p.1.val ∧ 0 < p.2.val)} → ℝ)) :=
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eSub).trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))
      let eFull : E (r + 1) ≃ᵐ
          (E r × ({p : Fin (r + 1) × Fin (r + 1) // ¬ (0 < p.1.val ∧ 0 < p.2.val)} → ℝ)) :=
        (eFlat.trans eSubM).trans
          ((MeasurableEquiv.curry (Fin r) (Fin r) ℝ).prodCongr (MeasurableEquiv.refl _))
      have hmp_full : MeasurePreserving eFull volume (volume.prod volume) := by
        have h1 : MeasurePreserving eSubM volume (volume.prod volume) :=
          (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))).comp
            (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eSub)
        have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin r) (Fin r) ℝ) volume volume :=
          measurePreserving_curry_vol r r
        exact (MeasurePreserving.prod h2 (MeasurePreserving.id _)).comp (h1.comp hmp_flat)
      have heq_set : {X : E (r + 1) | (Matrix.of (subMap X)).det = 0} =
          eFull ⁻¹' ({Y : E r | (Matrix.of Y).det = 0} ×ˢ Set.univ) := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
        have hfst : (eFull X).1 = subMap X := by
          funext i j
          change X (eSub.symm (Sum.inl (i, j))).1 (eSub.symm (Sum.inl (i, j))).2 = X i.succ j.succ
          rfl
        rw [hfst]
      rw [heq_set, hmp_full.measure_preimage
        ((isClosed_eq continuous_det_E continuous_const).measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, volume_det_eq_zero r, zero_mul]
    have hsplit_det : ∀ X : E (r + 1),
        (Matrix.of X).det = X 0 0 * (Matrix.of (subMap X)).det +
          ∑ j : Fin r, (-1 : ℝ) ^ (j.val + 1) * X 0 j.succ *
            ((Matrix.of X).submatrix Fin.succ j.succ.succAbove).det := by
      intro X
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ]
      rfl
    have hrest_zero : volume {X : E (r + 1) | (Matrix.of X).det = 0 ∧ (Matrix.of (subMap X)).det ≠ 0} = 0 := by
      set S0 : Set (ℝ × ({p : Fin (r + 1) × Fin (r + 1) // p ≠ (0, 0)} → ℝ)) :=
        eTotal.symm ⁻¹' {X : E (r + 1) | (Matrix.of X).det = 0 ∧ (Matrix.of (subMap X)).det ≠ 0}
      have hS0_meas : MeasurableSet S0 := by
        have h1 : MeasurableSet {X : E (r + 1) | (Matrix.of X).det = 0} :=
          (isClosed_eq continuous_det_E continuous_const).measurableSet
        have h2 : MeasurableSet {X : E (r + 1) | (Matrix.of (subMap X)).det ≠ 0} :=
          (isOpen_ne_fun (continuous_det_E.comp (continuous_pi fun i => continuous_pi fun j =>
            (continuous_apply j.succ).comp (continuous_apply i.succ))) continuous_const).measurableSet
        exact (h1.inter h2).preimage eTotal.symm.measurable
      have hpre : {X : E (r + 1) | (Matrix.of X).det = 0 ∧ (Matrix.of (subMap X)).det ≠ 0} =
          eTotal ⁻¹' S0 := by
        ext X; simp [S0]
      rw [hpre, hmp_total.measure_preimage hS0_meas.nullMeasurableSet]
      rw [Measure.prod_apply_symm hS0_meas]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hS0_meas) |>.mpr ?_
      refine Eventually.of_forall fun rest => ?_
      set X0 : E (r + 1) := eTotal.symm (0, rest)
      have hX_val : ∀ (t : ℝ) (i j : Fin (r + 1)),
          eTotal.symm (t, rest) i j = if (i, j) = (0, 0) then t else X0 i j := by
        intro t i j
        have heval : ∀ (u : ℝ), eTotal.symm (u, rest) i j =
            if h : (i, j) = (0, 0) then u else rest ⟨(i, j), h⟩ := by
          intro u
          change (Sum.elim (fun _ : Unit => u) rest) (eIdx (i, j)) = _
          dsimp only [eIdx]
          split_ifs with h <;> simp [h]
        rw [heval t]
        by_cases h : (i, j) = (0, 0)
        · simp [h]
        · simp [h, X0, heval 0]
      have hsub_eq : ∀ t : ℝ, subMap (eTotal.symm (t, rest)) = subMap X0 := fun t => by
        funext i j
        have hne : (i.succ, j.succ) ≠ (0, 0) := fun h => Fin.succ_ne_zero i (congrArg Prod.fst h)
        exact (hX_val t i.succ j.succ).trans (by simp [hne]; rfl)
      have hrem_eq : ∀ t : ℝ,
          ∑ j : Fin r, (-1 : ℝ) ^ (j.val + 1) * eTotal.symm (t, rest) 0 j.succ *
            ((Matrix.of (eTotal.symm (t, rest))).submatrix Fin.succ j.succ.succAbove).det =
          ∑ j : Fin r, (-1 : ℝ) ^ (j.val + 1) * X0 0 j.succ *
            ((Matrix.of X0).submatrix Fin.succ j.succ.succAbove).det := by
        intro t
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne1 : ((0 : Fin (r + 1)), j.succ) ≠ (0, 0) := fun h =>
          Fin.succ_ne_zero j (congrArg Prod.snd h)
        have hmat : (Matrix.of (eTotal.symm (t, rest))).submatrix Fin.succ j.succ.succAbove =
            (Matrix.of X0).submatrix Fin.succ j.succ.succAbove := by
          ext a b
          have hne2 : (a.succ, j.succ.succAbove b) ≠ (0, 0) := fun h =>
            Fin.succ_ne_zero a (congrArg Prod.fst h)
          exact (hX_val t a.succ (j.succ.succAbove b)).trans (by simp [hne2])
        rw [hX_val t 0 j.succ, ite_eq_right hne1, hmat]
      set c : ℝ := (Matrix.of (subMap X0)).det
      set R : ℝ := ∑ j : Fin r, (-1 : ℝ) ^ (j.val + 1) * X0 0 j.succ *
        ((Matrix.of X0).submatrix Fin.succ j.succ.succAbove).det
      by_cases hc : c = 0
      · have hempty : (Prod.mk · rest) ⁻¹' S0 = ∅ := by
          ext t
          simp only [Set.mem_preimage, S0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_not]
          intro _
          rw [hsub_eq t]
          exact hc
        dsimp only
        rw [hempty, measure_empty]
        rfl
      · have hsub_sing : (Prod.mk · rest) ⁻¹' S0 ⊆ {-(R / c)} := by
          intro t ht
          have ht1 : (Matrix.of (eTotal.symm (t, rest))).det = 0 := ht.1
          have hdet := hsplit_det (eTotal.symm (t, rest))
          rw [ht1, hX_val t 0 0, ite_eq_left rfl, hsub_eq t, hrem_eq t] at hdet
          rw [Set.mem_singleton_iff]
          have : t * c = -R := by linarith
          field_simp
          linarith
        exact measure_mono_null hsub_sing (Real.volume_singleton)
    have hcov : {X : E (r + 1) | (Matrix.of X).det = 0} ⊆
        {X : E (r + 1) | (Matrix.of (subMap X)).det = 0} ∪
        {X : E (r + 1) | (Matrix.of X).det = 0 ∧ (Matrix.of (subMap X)).det ≠ 0} := by
      intro X hX
      by_cases h : (Matrix.of (subMap X)).det = 0
      · exact Or.inl h
      · exact Or.inr ⟨hX, h⟩
    exact measure_mono_null hcov (measure_union_null hsub_zero hrest_zero)

theorem volume_tailSub_det_eq_zero (r : ℕ) (hr : r ≤ n) :
    volume {X : E n | (tailSub r hr (Matrix.of X)).det = 0} = 0 := by
  let eIdx : (Fin n × Fin n) ≃
      ((Fin r × Fin r) ⊕ {p : Fin n × Fin n // ¬ (n - r ≤ p.1.val ∧ n - r ≤ p.2.val)}) :=
    { toFun := fun p =>
        if h : n - r ≤ p.1.val ∧ n - r ≤ p.2.val then
          Sum.inl (⟨p.1.val - (n - r), by omega⟩, ⟨p.2.val - (n - r), by omega⟩)
        else Sum.inr ⟨p, h⟩
      invFun := fun s => match s with
        | Sum.inl (i, j) => (tailIdx n r hr i, tailIdx n r hr j)
        | Sum.inr q => q.1
      left_inv := fun p => by
        dsimp only
        by_cases h : n - r ≤ p.1.val ∧ n - r ≤ p.2.val
        · rw [dite_eq_left h]
          ext <;> simp only [tailIdx] <;> omega
        · rw [dite_eq_right h]
      right_inv := fun s => by
        rcases s with ⟨i, j⟩ | ⟨q, hq⟩
        · dsimp only
          have h1 : n - r ≤ (tailIdx n r hr i).val ∧ n - r ≤ (tailIdx n r hr j).val := by
            simp only [tailIdx]; omega
          rw [dite_eq_left h1]
          simp only [tailIdx, Nat.add_sub_cancel_left, Fin.eta]
        · dsimp only
          rw [dite_eq_right hq] }
  let eFlat : E n ≃ᵐ (Fin n × Fin n → ℝ) := (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm
  let eSplit : (Fin n × Fin n → ℝ) ≃ᵐ
      ((Fin r × Fin r → ℝ) × ({p : Fin n × Fin n // ¬ (n - r ≤ p.1.val ∧ n - r ≤ p.2.val)} → ℝ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))
  let eFull : E n ≃ᵐ
      (E r × ({p : Fin n × Fin n // ¬ (n - r ≤ p.1.val ∧ n - r ≤ p.2.val)} → ℝ)) :=
    (eFlat.trans eSplit).trans
      ((MeasurableEquiv.curry (Fin r) (Fin r) ℝ).prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving eFull volume (volume.prod volume) := by
    have h1 : MeasurePreserving eFlat volume volume :=
      (measurePreserving_curry_vol n n).symm
    have h2 : MeasurePreserving eSplit volume (volume.prod volume) :=
      (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))).comp
        (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eIdx)
    have h3 : MeasurePreserving (MeasurableEquiv.curry (Fin r) (Fin r) ℝ) volume volume :=
      measurePreserving_curry_vol r r
    exact (MeasurePreserving.prod h3 (MeasurePreserving.id _)).comp (h2.comp h1)
  have heq : {X : E n | (tailSub r hr (Matrix.of X)).det = 0} =
      eFull ⁻¹' ({Y : E r | (Matrix.of Y).det = 0} ×ˢ Set.univ) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    have hfst : (eFull X).1 = fun i j => X (tailIdx n r hr i) (tailIdx n r hr j) := by
      funext i j
      change ((Equiv.piCongrLeft (fun _ => ℝ) eIdx) (Function.uncurry X)) (Sum.inl (i, j)) = _
      rw [Equiv.piCongrLeft_apply_eq_cast]
      rfl
    rw [hfst]; rfl
  rw [heq, hmp.measure_preimage
    ((isClosed_eq continuous_det_E continuous_const).measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, volume_det_eq_zero r, zero_mul]

theorem haarR_compl_GoodLU_eq_zero : haarR n (GoodLU n)ᶜ = 0 := by
  have hcov : (GoodLU n)ᶜ = ⋃ r : Fin (n + 1),
      {g : GL (Fin n) ℝ | (tailSub r.val (Nat.lt_succ_iff.mp r.isLt) (g : Mat n)).det = 0} := by
    ext g
    simp only [mem_compl_iff, GoodLU, mem_ofPred_eq, not_forall, not_not, mem_iUnion]
    constructor
    · rintro ⟨r, hr, h0⟩
      exact ⟨⟨r, Nat.lt_succ_of_le hr⟩, h0⟩
    · rintro ⟨r, h0⟩
      exact ⟨r.val, Nat.lt_succ_iff.mp r.isLt, h0⟩
  rw [hcov]
  refine measure_iUnion_null fun r => ?_
  rw [haarR_apply]
  have hsub : ev '' {g : GL (Fin n) ℝ | (tailSub r.val (Nat.lt_succ_iff.mp r.isLt) (g : Mat n)).det = 0} ⊆
      {X : E n | (tailSub r.val (Nat.lt_succ_iff.mp r.isLt) (Matrix.of X)).det = 0} := by
    rintro X ⟨g, hg, rfl⟩
    exact hg
  have hnull : matHaar n {X : E n | (tailSub r.val (Nat.lt_succ_iff.mp r.isLt) (Matrix.of X)).det = 0} = 0 := by
    unfold matHaar
    exact withDensity_absolutelyContinuous volume wt
      (volume_tailSub_det_eq_zero r.val (Nat.lt_succ_iff.mp r.isLt))
  exact measure_mono_null hsub hnull

def udlMap (s : SignDiag n) : Bsub n × Nbar n → GL (Fin n) ℝ :=
  fun p => signGL s * (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)⁻¹

theorem continuous_udlMap (s : SignDiag n) : Continuous (udlMap s) :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd).inv

theorem udlMap_injective (s : SignDiag n) : Function.Injective (udlMap s) := by
  rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h
  obtain ⟨_, hb, hu⟩ := udl_unique b₁.2 b₂.2 ((Nbar n).inv_mem u₁.2) ((Nbar n).inv_mem u₂.2) h
  exact Prod.ext (Subtype.ext hb) (Subtype.ext (inv_injective hu))

theorem measurableEmbedding_udlMap (s : SignDiag n) : MeasurableEmbedding (udlMap s) :=
  (continuous_udlMap s).measurableEmbedding (udlMap_injective s)

theorem lintegral_haarR_eq_udl :
    ∃ c : NNReal, c ≠ 0 ∧ ∀ (h : GL (Fin n) ℝ → ℝ≥0∞), Measurable h →
      ∫⁻ g, h g ∂haarR n = (c : ℝ≥0∞) *
        ∑ s : SignDiag n, ∫⁻ b : Bsub n, ∫⁻ u : Nbar n,
          h (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) ∂haarNbar n ∂haarB n := by
  let s0 : SignDiag n := fun _ => true
  have hs0 : signGL s0 = 1 := Units.ext (by
    rw [signGL_val]
    convert diagonal_one
    rfl)
  let ν : Measure (Bsub n × Nbar n) := (haarR n).comap (udlMap s0)
  have hν_inv : IsMulLeftInvariant ν := by
    refine ⟨fun p => ?_⟩
    ext E hE
    rw [Measure.map_apply (measurable_const_mul p) hE,
      (measurableEmbedding_udlMap s0).comap_apply, (measurableEmbedding_udlMap s0).comap_apply]
    have e : udlMap s0 '' ((fun q => p * q) ⁻¹' E) =
        (fun g => (p.1 : GL (Fin n) ℝ) * (g * (p.2 : GL (Fin n) ℝ)⁻¹)) ⁻¹' (udlMap s0 '' E) := by
      ext g
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨p * q, hq, ?_⟩
        simp only [udlMap, hs0, one_mul, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        group
      · rintro ⟨q', hq', hg⟩
        have hq'e : udlMap s0 q' = (p.1 : GL (Fin n) ℝ) * (g * (p.2 : GL (Fin n) ℝ)⁻¹) := hg
        have hg_eq : g = udlMap s0 (p⁻¹ * q') := by
          simp only [udlMap, hs0, one_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
            Subgroup.coe_mul, Subgroup.coe_inv]
          calc g = (p.1 : GL (Fin n) ℝ)⁻¹ * ((p.1 : GL (Fin n) ℝ) * (g * (p.2 : GL (Fin n) ℝ)⁻¹)) * (p.2 : GL (Fin n) ℝ) := by group
            _ = (p.1 : GL (Fin n) ℝ)⁻¹ * udlMap s0 q' * (p.2 : GL (Fin n) ℝ) := by rw [← hq'e]
            _ = (p.1 : GL (Fin n) ℝ)⁻¹ * (q'.1 : GL (Fin n) ℝ) * ((q'.2 : GL (Fin n) ℝ)⁻¹ * (p.2 : GL (Fin n) ℝ)) := by
                  simp only [udlMap, hs0, one_mul]; group
            _ = _ := by group
        refine ⟨p⁻¹ * q', ?_, hg_eq.symm⟩
        show p * (p⁻¹ * q') ∈ E
        simpa using hq'
    rw [e]
    exact (measure_preimage_mul_right (haarR n) (p.2 : GL (Fin n) ℝ)⁻¹
      ((fun g => (p.1 : GL (Fin n) ℝ) * g) ⁻¹' (udlMap s0 '' E))).trans
      (measure_preimage_mul (haarR n) _ _)
  have hν_fin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun C hC => ?_⟩
    rw [(measurableEmbedding_udlMap s0).comap_apply]
    exact (hC.image (continuous_udlMap s0)).measure_lt_top
  set c : NNReal := haarScalarFactor ν ((haarB n).prod (haarNbar n))
  have hν_eq : ν = c • (haarB n).prod (haarNbar n) := isMulLeftInvariant_eq_smul _ _
  have hmap_s : ∀ s : SignDiag n,
      (haarR n).restrict (range (udlMap s)) =
        c • ((haarB n).prod (haarNbar n)).map (fun p => signGL s * (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)) := by
    intro s
    have hinvN : (haarNbar n).map (fun u : Nbar n => u⁻¹) = haarNbar n := by
      have : (haarNbar n).IsInvInvariant := by
        refine ⟨?_⟩
        have h1 := isMulLeftInvariant_eq_smul (haarNbar n).inv (haarNbar n)
        have hinv_smul : ∀ (a : NNReal) (μ : Measure (Nbar n)), (a • μ).inv = a • μ.inv := by
          intro a μ; ext E _; simp [Measure.inv_apply]
        have hsf : haarScalarFactor (haarNbar n).inv (haarNbar n) = 1 := by
          set sf := haarScalarFactor (haarNbar n).inv (haarNbar n)
          have hsq : haarNbar n = (sf * sf) • haarNbar n := by
            calc haarNbar n = (haarNbar n).inv.inv := (Measure.inv_inv _).symm
              _ = (sf • haarNbar n).inv := by rw [← h1]
              _ = sf • (haarNbar n).inv := hinv_smul sf (haarNbar n)
              _ = sf • (sf • haarNbar n) := by rw [h1]
              _ = (sf * sf) • haarNbar n := smul_smul sf sf _
          have hK_pos : haarNbar n (cNbar ⁻¹' Metric.ball 0 1) ≠ 0 :=
            ((Metric.isOpen_ball.preimage continuous_cNbar).measure_pos (haarNbar n)
              ⟨1, by
                have h1' : cNbar (1 : Nbar n) = 0 := by
                  funext p
                  simp [cNbar, Matrix.one_apply_ne (ne_of_gt p.col_lt_row)]
                change cNbar (1 : Nbar n) ∈ Metric.ball 0 1
                rw [h1']
                exact Metric.mem_ball_self zero_lt_one⟩).ne'
          have hK_lt : haarNbar n (cNbar ⁻¹' Metric.ball 0 1) < ⊤ := by
            have hC : IsCompact (cNbar ⁻¹' Metric.closedBall 0 1) :=
              (homeoNbar n).isCompact_preimage.mpr (isCompact_closedBall 0 1)
            exact lt_of_le_of_lt (measure_mono (preimage_mono Metric.ball_subset_closedBall))
              hC.measure_lt_top
          have he := congrArg (fun μ : Measure (Nbar n) => μ (cNbar ⁻¹' Metric.ball 0 1)) hsq
          simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at he
          have hmul : sf * sf = 1 := by
            have := (ENNReal.mul_left_inj hK_pos hK_lt.ne).mp (he.symm.trans (one_mul _).symm)
            exact_mod_cast this
          have hsf_real : (sf : ℝ) = 1 := by
            have hmul_r : (sf : ℝ) * (sf : ℝ) = 1 := by exact_mod_cast hmul
            nlinarith [NNReal.coe_nonneg sf]
          exact_mod_cast hsf_real
        rw [hsf, one_smul] at h1
        exact h1
      exact Measure.inv_eq_self (haarNbar n)
    have hprod_inv : ((haarB n).prod (haarNbar n)).map (Prod.map id (fun u : Nbar n => u⁻¹)) =
        (haarB n).prod (haarNbar n) := by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_inv, Measure.map_id, hinvN]
    have hcomp : udlMap s = (fun p : Bsub n × Nbar n =>
        signGL s * (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)) ∘
        Prod.map id (fun u : Nbar n => u⁻¹) := by
      funext p; simp [udlMap]
    have hnu_s : (haarR n).comap (udlMap s) = ν := by
      ext E hE
      rw [(measurableEmbedding_udlMap s).comap_apply, (measurableEmbedding_udlMap s0).comap_apply]
      have him : udlMap s '' E = (fun g => signGL s * g) '' (udlMap s0 '' E) := by
        ext g
        simp only [Set.mem_image, udlMap, hs0, one_mul]
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)⁻¹, ⟨p, hp, rfl⟩, by group⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨p, hp, by group⟩
      rw [him]
      have hpre : (fun g => signGL s * g) '' (udlMap s0 '' E) =
          (fun g => (signGL s)⁻¹ * g) ⁻¹' (udlMap s0 '' E) := by
        ext g
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, he⟩ => by simpa [← he] using hx,
          fun hg => ⟨(signGL s)⁻¹ * g, hg, by group⟩⟩
      rw [hpre]
      exact measure_preimage_mul (haarR n) _ _
    rw [← (measurableEmbedding_udlMap s).map_comap, hnu_s, hν_eq, Measure.map_smul, hcomp,
      ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_inv), hprod_inv]
    exact (continuous_udlMap s).measurable.aemeasurable
  have hdisj : Pairwise (Function.onFun Disjoint fun s : SignDiag n => range (udlMap s)) := by
    intro s₁ s₂ hne
    show Disjoint _ _
    rw [Set.disjoint_left]
    rintro g ⟨⟨b₁, u₁⟩, rfl⟩ ⟨⟨b₂, u₂⟩, he⟩
    exact hne (udl_unique b₁.2 b₂.2 ((Nbar n).inv_mem u₁.2) ((Nbar n).inv_mem u₂.2) he.symm).1
  have hgood_sub : GoodLU n ⊆ ⋃ s : SignDiag n, range (udlMap s) := by
    intro g hg
    obtain ⟨s, b, u, hb, hu, heq⟩ := exists_udl n (g : Mat n) hg
    refine mem_iUnion.mpr ⟨s, (⟨b, hb⟩, ⟨u⁻¹, (Nbar n).inv_mem hu⟩), ?_⟩
    simp only [udlMap, inv_inv]
    exact Units.ext heq
  have hcompl_zero : haarR n (⋃ s : SignDiag n, range (udlMap s))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hgood_sub) haarR_compl_GoodLU_eq_zero
  have hmeas_range : ∀ s : SignDiag n, MeasurableSet (range (udlMap s)) :=
    fun s => (measurableEmbedding_udlMap s).measurableSet_range
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hzero : haarR n univ = 0 := by
      have h1 : haarR n (⋃ s : SignDiag n, range (udlMap s)) = 0 := by
        rw [measure_iUnion hdisj hmeas_range]
        refine ENNReal.tsum_eq_zero.mpr fun s => ?_
        have hs := congrArg (fun μ : Measure (GL (Fin n) ℝ) => μ univ) (hmap_s s)
        rw [Measure.restrict_apply_univ, hc0, zero_smul] at hs
        exact hs
      have hu : (univ : Set (GL (Fin n) ℝ)) =
          (⋃ s : SignDiag n, range (udlMap s)) ∪ (⋃ s : SignDiag n, range (udlMap s))ᶜ :=
        (union_compl_self _).symm
      rw [hu, measure_union_null h1 hcompl_zero]
    exact (isOpen_univ.measure_pos (haarR n) univ_nonempty).ne' hzero
  refine ⟨c, hc_ne, fun h hh => ?_⟩
  have hae : (⋃ s : SignDiag n, range (udlMap s)) =ᵐ[haarR n] univ := by
    rw [ae_eq_univ]
    exact hcompl_zero
  calc ∫⁻ g, h g ∂haarR n
      = ∫⁻ g in ⋃ s : SignDiag n, range (udlMap s), h g ∂haarR n := by
          rw [setLIntegral_congr hae, setLIntegral_univ]
    _ = ∑' s : SignDiag n, ∫⁻ g in range (udlMap s), h g ∂haarR n :=
          lintegral_iUnion hmeas_range hdisj h
    _ = ∑ s : SignDiag n, ∫⁻ g in range (udlMap s), h g ∂haarR n := tsum_fintype _
    _ = ∑ s : SignDiag n, (c : ℝ≥0∞) * ∫⁻ b : Bsub n, ∫⁻ u : Nbar n,
          h (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) ∂haarNbar n ∂haarB n := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hmap_s s, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
          congr 1
          have hm : Measurable (fun p : Bsub n × Nbar n =>
              signGL s * (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)) := by fun_prop
          rw [lintegral_map hh hm,
            lintegral_prod (fun p : Bsub n × Nbar n =>
              h (signGL s * (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)))
              (hh.comp hm).aemeasurable]
    _ = (c : ℝ≥0∞) * ∑ s : SignDiag n, ∫⁻ b : Bsub n, ∫⁻ u : Nbar n,
          h (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) ∂haarNbar n ∂haarB n :=
          (Finset.mul_sum _ _ _).symm

theorem exists_lintegral_K_eq_mul_Nbar (n : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ (f : GL (Fin n) ℝ → ℝ≥0∞), Measurable f →
      (∀ b ∈ Bsub n, ∀ x, f (b * x) = ENNReal.ofReal (modCharR n b) * f x) →
      (∀ s : SignDiag n, ∀ x, f (signGL s * x) = f x) →
      ∫⁻ k : Ksub n, f k ∂haarK n = c * ∫⁻ X : LC n, f (lGL X) ∂volume := by
  obtain ⟨c0, hc0_ne, hudl⟩ := lintegral_haarR_eq_udl (n := n)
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
  have hU_sign : ∀ (s : SignDiag n) (b : Bsub n),
      (⟨signGL s * (b : GL (Fin n) ℝ) * signGL s, signGL_conj_Bsub s b.2⟩ : Bsub n) ∈ U ↔ b ∈ U := by
    intro s b
    simp only [U, Set.mem_preimage, Metric.mem_closedBall,
      dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine forall_congr' fun p => ?_
    simp only [cB, tco, Real.dist_eq, Units.val_mul, signGL_val, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    by_cases hrc : p.row = p.col
    · rw [hrc, mul_right_comm, signVal_mul_self, one_mul]
    · simp only [Matrix.one_apply_ne hrc, sub_zero, abs_mul]
      have hs1 : |signVal (s p.row)| = 1 := by cases s p.row <;> simp [signVal]
      have hs2 : |signVal (s p.col)| = 1 := by cases s p.col <;> simp [signVal]
      rw [hs1, hs2, one_mul, mul_one]
  set c : ℝ≥0∞ := (c0 : ℝ≥0∞) * (Fintype.card (SignDiag n) : ℝ≥0∞) / (iwC (haarB n) : ℝ≥0∞)
  have hcw_ne : (iwC (haarB n) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (iwC_ne_zero (haarB n))
  have hcard_ne : (Fintype.card (SignDiag n) : ℝ≥0∞) ≠ 0 := by
    simp
  have hcard_top : (Fintype.card (SignDiag n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc_ne : c ≠ 0 := by
    unfold c
    rw [div_eq_mul_inv]
    exact mul_ne_zero (mul_ne_zero (ENNReal.coe_ne_zero.mpr hc0_ne) hcard_ne)
      (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  have hc_top : c ≠ ⊤ := by
    unfold c
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hcard_top)
      (ENNReal.inv_ne_top.mpr hcw_ne)
  refine ⟨c, hc_ne, hc_top, fun f hf hfb hfs => ?_⟩
  let triB : GL (Fin n) ℝ → Bsub n := fun x => ⟨tri x, tri_mem x⟩
  have htriB_meas : Measurable triB := (continuous_tri.subtype_mk (fun x => tri_mem x)).measurable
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
        have htb : triB ((b : GL (Fin n) ℝ) * (k : GL (Fin n) ℝ)) = b := Subtype.ext (by
          change tri ((b : GL (Fin n) ℝ) * (k : GL (Fin n) ℝ)) = (b : GL (Fin n) ℝ)
          rw [tri_mul_B b.2, tri_K k.2, mul_one])
        simp only [H, htb, ort_mul_B b.2, ort_K k.2]
      rw [heq, lintegral_const_mul (f := fun k : Ksub n => f k) _
        (hf.comp continuous_subtype_val.measurable)]
    simp_rw [hinner]
    rw [lintegral_mul_const (f := U.indicator (1 : Bsub n → ℝ≥0∞)) _
        (measurable_const.indicator hU_meas),
      lintegral_indicator_one hU_meas]
  have hRHS : ∫⁻ x, H x ∂haarR n =
      (c0 : ℝ≥0∞) * (Fintype.card (SignDiag n) : ℝ≥0∞) *
        (haarB n U * ∫⁻ X : LC n, f (lGL X) ∂volume) := by
    rw [hudl H hH_meas]
    have hterm : ∀ s : SignDiag n,
        ∫⁻ b : Bsub n, ∫⁻ u : Nbar n,
            H (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) ∂haarNbar n ∂haarB n =
          haarB n U * ∫⁻ X : LC n, f (lGL X) ∂volume := by
      intro s
      have hpair : Measurable fun p : Bsub n × Nbar n =>
          H (signGL s * (p.1 : GL (Fin n) ℝ) * (p.2 : GL (Fin n) ℝ)) := by
        refine hH_meas.comp ?_
        fun_prop
      rw [lintegral_lintegral_swap hpair.aemeasurable]
      have hinner : ∀ u : Nbar n,
          ∫⁻ b : Bsub n, H (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) ∂haarB n =
            haarB n U * f u := by
        intro u
        set b0 : Bsub n := triB (u : GL (Fin n) ℝ)
        have hmod_pos : 0 < modCharR n b0 := modCharR_pos b0.2
        have hfu : f (ort (u : GL (Fin n) ℝ)) =
            ENNReal.ofReal (modCharR n b0)⁻¹ * f u := by
          have h1 : f (u : GL (Fin n) ℝ) =
              ENNReal.ofReal (modCharR n b0) * f (ort (u : GL (Fin n) ℝ)) := by
            conv_lhs => rw [split_real (u : GL (Fin n) ℝ)]
            exact hfb _ b0.2 _
          rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmod_pos.le),
            inv_mul_cancel₀ hmod_pos.ne', ENNReal.ofReal_one, one_mul]
        have heq : (fun b : Bsub n =>
              H (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ))) =
            fun b : Bsub n => U.indicator 1 (b * b0) *
              (ENNReal.ofReal (modCharR n b0)⁻¹ * f u) := by
          funext b
          simp only [H]
          have hsplit : signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ) =
              (signGL s * ((b : GL (Fin n) ℝ) * (b0 : GL (Fin n) ℝ)) * signGL s) *
                (signGL s * ort (u : GL (Fin n) ℝ)) := by
            calc signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)
                = signGL s * (b : GL (Fin n) ℝ) * ((b0 : GL (Fin n) ℝ) * ort (u : GL (Fin n) ℝ)) := by
                    conv_lhs => rw [split_real (u : GL (Fin n) ℝ)]
              _ = signGL s * ((b : GL (Fin n) ℝ) * (b0 : GL (Fin n) ℝ)) * (signGL s * signGL s) *
                    ort (u : GL (Fin n) ℝ) := by rw [signGL_mul_self, mul_one]; group
              _ = _ := by group
          obtain ⟨htri_e, hort_e⟩ := split_eq
            (signGL_conj_Bsub s ((Bsub n).mul_mem b.2 b0.2))
            ((Ksub n).mul_mem (signGL_mem_Ksub s) (ort_mem _)) hsplit
          have hind_eq : U.indicator (1 : Bsub n → ℝ≥0∞)
              (triB (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ))) =
              U.indicator 1 (b * b0) := by
            have hmem : triB (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) ∈ U ↔
                b * b0 ∈ U := by
              have htb : triB (signGL s * (b : GL (Fin n) ℝ) * (u : GL (Fin n) ℝ)) =
                  ⟨signGL s * ((b * b0 : Bsub n) : GL (Fin n) ℝ) * signGL s,
                    signGL_conj_Bsub s (b * b0).2⟩ := Subtype.ext htri_e
              rw [htb]
              exact hU_sign s (b * b0)
            by_cases hm : b * b0 ∈ U
            · rw [indicator_of_mem (hmem.mpr hm), indicator_of_mem hm]; rfl
            · rw [indicator_of_notMem (mt hmem.mp hm), indicator_of_notMem hm]
          rw [hind_eq, hort_e, hfs s, hfu]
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
        rw [hind, mul_comm (ENNReal.ofReal (modCharR n b0)), mul_assoc,
          ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hmod_pos.le,
          mul_inv_cancel₀ hmod_pos.ne', ENNReal.ofReal_one, one_mul]
      simp_rw [hinner]
      rw [lintegral_const_mul (f := fun u : Nbar n => f u) _
        (hf.comp continuous_subtype_val.measurable), lintegral_haarNbar]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have heq_tot := hLHS.symm.trans hRHS
  rw [← mul_assoc] at heq_tot
  have h1 : (iwC (haarB n) : ℝ≥0∞) * ∫⁻ k : Ksub n, f k ∂haarK n =
      (c0 : ℝ≥0∞) * (Fintype.card (SignDiag n) : ℝ≥0∞) * ∫⁻ X : LC n, f (lGL X) ∂volume := by
    have h2 : haarB n U * ((iwC (haarB n) : ℝ≥0∞) * ∫⁻ k : Ksub n, f k ∂haarK n) =
        haarB n U * ((c0 : ℝ≥0∞) * (Fintype.card (SignDiag n) : ℝ≥0∞) *
          ∫⁻ X : LC n, f (lGL X) ∂volume) := by
      calc haarB n U * ((iwC (haarB n) : ℝ≥0∞) * ∫⁻ k : Ksub n, f k ∂haarK n)
          = (iwC (haarB n) : ℝ≥0∞) * haarB n U * ∫⁻ k : Ksub n, f k ∂haarK n := by ring
        _ = (c0 : ℝ≥0∞) * (Fintype.card (SignDiag n) : ℝ≥0∞) *
              (haarB n U * ∫⁻ X : LC n, f (lGL X) ∂volume) := heq_tot
        _ = haarB n U * ((c0 : ℝ≥0∞) * (Fintype.card (SignDiag n) : ℝ≥0∞) *
              ∫⁻ X : LC n, f (lGL X) ∂volume) := by ring
    exact (ENNReal.mul_right_inj hU_pos hU_lt.ne).mp h2
  unfold c
  rw [div_eq_mul_inv, mul_right_comm, ← h1, mul_comm (iwC (haarB n) : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel hcw_ne ENNReal.coe_ne_top, mul_one]

def conjL (a : Fin n → ℝ) : LC n →ₗ[ℝ] LC n where
  toFun X p := (a p.row / a p.col) * X p
  map_add' X Y := by funext p; simp [mul_add]
  map_smul' c X := by funext p; simp; ring

theorem det_conjL {a : Fin n → ℝ} (_ha : ∀ i, 0 < a i) :
    LinearMap.det (conjL a) = (deltaB a)⁻¹ := by
  rw [← LinearMap.det_toMatrix']
  have hdiag : LinearMap.toMatrix' (conjL a) = diagonal fun p : LIdx n => a p.row / a p.col := by
    ext p q
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  rw [hdiag, Matrix.det_diagonal]
  let e : LIdx n ≃ {p : TIdx n // p.row < p.col} :=
    { toFun := fun p => ⟨TIdx.mk p.col p.row p.col_lt_row.le, p.col_lt_row⟩
      invFun := fun q => LIdx.mk q.1.col q.1.row q.2
      left_inv := fun p => rfl
      right_inv := fun q => by
        rcases q with ⟨⟨⟨c, r⟩, h⟩, hlt⟩
        rfl }
  have h1 : deltaB a = ∏ q : {p : TIdx n // p.row < p.col}, a q.1.row / a q.1.col := by
    unfold deltaB
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : TIdx n => p.row < p.col)]
    have h2 : ∏ p ∈ Finset.univ.filter (fun p : TIdx n => ¬ p.row < p.col),
        (if p.row < p.col then a p.row / a p.col else 1) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    rw [h2, mul_one]
    have h3 : ∏ p ∈ Finset.univ.filter (fun p : TIdx n => p.row < p.col),
        (if p.row < p.col then a p.row / a p.col else 1) =
        ∏ p ∈ Finset.univ.filter (fun p : TIdx n => p.row < p.col), (a p.row / a p.col) :=
      Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    rw [h3, ← Finset.prod_attach]
    let e' : {p : TIdx n // p ∈ Finset.univ.filter (fun p : TIdx n => p.row < p.col)} ≃
        {p : TIdx n // p.row < p.col} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.prod_equiv e' _ _ fun _ => rfl
  rw [h1, ← Finset.prod_inv_distrib]
  refine Fintype.prod_equiv e (fun p => a p.row / a p.col)
    (fun q => (a q.1.row / a q.1.col)⁻¹) fun p => ?_
  change a p.row / a p.col = (a (TIdx.mk p.col p.row p.col_lt_row.le).row /
    a (TIdx.mk p.col p.row p.col_lt_row.le).col)⁻¹
  rw [TIdx.row_mk, TIdx.col_mk, inv_div]

theorem lGL_conjL {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (X : LC n) :
    lGL (conjL a X) = aGL a * lGL X * (aGL a)⁻¹ := by
  have ha0 : ∀ i, a i ≠ 0 := fun i => (ha i).ne'
  have hinv : (((aGL a)⁻¹ : GL (Fin n) ℝ) : Mat n) = diagonal fun i => (a i)⁻¹ := by
    rw [Matrix.coe_units_inv, aGL_val ha0]
    exact Matrix.inv_eq_right_inv (by
      rw [diagonal_mul_diagonal]
      convert diagonal_one
      exact mul_inv_cancel₀ (ha0 _))
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, lGL_val, lGL_val, aGL_val ha0, hinv]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [lmat, conjL, LinearMap.coe_mk, AddHom.coe_mk]
  rcases lt_trichotomy j i with h | rfl | h
  · simp only [h, ↓reduceDIte, LIdx.row, LIdx.col, LIdx.mk, ofLex_toLex, div_eq_mul_inv]
    ring
  · simp [mul_inv_cancel₀ (ha0 j)]
  · simp [not_lt.mpr h.le, h.ne]

theorem aGL_mem_Bsub {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) : aGL a ∈ Bsub n := by
  have ha0 : ∀ i, a i ≠ 0 := fun i => (ha i).ne'
  refine ⟨?_, fun i => ?_⟩
  · rw [aGL_val ha0]
    exact blockTriangular_diagonal a
  · rw [aGL_val ha0, diagonal_apply_eq]
    exact ha i

theorem modCharR_aGL {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    modCharR n (aGL a) = deltaB a := by
  rw [modCharR_eq_deltaB (aGL_mem_Bsub ha)]
  congr 1
  funext i
  rw [aGL_val (fun j => (ha j).ne'), diagonal_apply_eq]

theorem deltaB_pos {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) : 0 < deltaB a := by
  rw [← modCharR_aGL ha]
  exact modCharR_pos (aGL_mem_Bsub ha)

theorem det_gramTail_eq (r : ℕ) (hr : r ≤ n) (g : GL (Fin n) ℝ) :
    (tailSub r hr ((g : Mat n) * (g : Mat n)ᵀ)).det =
      ∏ i : Fin r, ((tri g : Mat n) (tailIdx n r hr i) (tailIdx n r hr i)) ^ 2 := by
  have hgg : (g : Mat n) * (g : Mat n)ᵀ = (tri g : Mat n) * (tri g : Mat n)ᵀ := by
    have he : (g : Mat n) = (tri g : Mat n) * (ort g : Mat n) :=
      congrArg (fun x : GL (Fin n) ℝ => (x : Mat n)) (split_real g)
    rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ort g : Mat n),
      mul_eq_one_comm.mp (ort_mem g), Matrix.one_mul]
  have hsub : tailSub r hr ((tri g : Mat n) * (tri g : Mat n)ᵀ) =
      tailSub r hr (tri g : Mat n) * (tailSub r hr (tri g : Mat n))ᵀ := by
    ext i j
    simp only [tailSub, Matrix.mul_apply, Matrix.transpose_apply]
    have hsplit : ∑ k : Fin n, (tri g : Mat n) (tailIdx n r hr i) k *
        (tri g : Mat n) (tailIdx n r hr j) k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => n - r ≤ k.val),
          (tri g : Mat n) (tailIdx n r hr i) k * (tri g : Mat n) (tailIdx n r hr j) k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hlt : k < tailIdx n r hr i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
        simp only [Fin.lt_def, tailIdx]
        omega
      have h0 : (tri g : Mat n) (tailIdx n r hr i) k = 0 := (tri_mem g).1 hlt
      rw [h0, zero_mul]
    rw [hsplit]
    let e : Fin r ≃ {k : Fin n // k ∈ Finset.univ.filter (fun k : Fin n => n - r ≤ k.val)} :=
      { toFun := fun k => ⟨tailIdx n r hr k, by simp [tailIdx]; omega⟩
        invFun := fun k => ⟨k.1.val - (n - r), by
          have := (Finset.mem_filter.mp k.2).2
          have := k.1.isLt
          omega⟩
        left_inv := fun k => by ext; simp [tailIdx]
        right_inv := fun k => by
          ext
          have := (Finset.mem_filter.mp k.2).2
          simp only [tailIdx]
          omega }
    rw [← Finset.sum_attach]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hgg, hsub, Matrix.det_mul, Matrix.det_transpose, ← sq]
  have hup : (tailSub r hr (tri g : Mat n)).IsUpperTriangular := by
    intro i j hij
    have hlt : tailIdx n r hr j < tailIdx n r hr i := by
      simp only [Fin.lt_def, tailIdx]
      have : j.val < i.val := hij
      omega
    exact (tri_mem g).1 hlt
  rw [Matrix.det_of_isUpperTriangular hup, Finset.prod_pow]
  rfl

theorem modCharR_tri_eq_div_prod_gramTail (g : GL (Fin n) ℝ) :
    modCharR n (tri g) =
      |(g : Mat n).det| ^ (n - 1 : ℕ) /
        ∏ r : Fin n, (tailSub r.val r.isLt.le ((g : Mat n) * (g : Mat n)ᵀ)).det := by
  have hdet_g : |(g : Mat n).det| = ∏ i : Fin n, (tri g : Mat n) i i := by
    have hk_det : |(ort g : Mat n).det| = 1 := by
      have h1 : ((ort g : Mat n)ᵀ * (ort g : Mat n)).det = 1 := by
        rw [ort_mem g, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      have hsq : |(ort g : Mat n).det| ^ 2 = 1 := by rw [sq_abs, sq, h1]
      nlinarith [abs_nonneg (ort g : Mat n).det]
    have he : (g : Mat n) = (tri g : Mat n) * (ort g : Mat n) :=
      congrArg (fun x : GL (Fin n) ℝ => (x : Mat n)) (split_real g)
    rw [he, Matrix.det_mul, abs_mul, hk_det, mul_one,
      Matrix.det_of_isUpperTriangular (tri_mem g).1,
      abs_of_pos (Finset.prod_pos fun i _ => (tri_mem g).2 i)]
  have hprod : ∏ r : Fin n, (tailSub r.val r.isLt.le ((g : Mat n) * (g : Mat n)ᵀ)).det =
      ∏ i : Fin n, ((tri g : Mat n) i i) ^ (2 * i.val) := by
    have h1 : ∀ r : Fin n,
        (tailSub r.val r.isLt.le ((g : Mat n) * (g : Mat n)ᵀ)).det =
        ∏ i : Fin n, if n - r.val ≤ i.val then ((tri g : Mat n) i i) ^ 2 else 1 := by
      intro r
      rw [det_gramTail_eq r.val r.isLt.le g]
      rw [← Finset.prod_filter]
      let e : Fin r.val ≃ {i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n => n - r.val ≤ i.val)} :=
        { toFun := fun k => ⟨tailIdx n r.val r.isLt.le k, by simp [tailIdx]; omega⟩
          invFun := fun k => ⟨k.1.val - (n - r.val), by
            have := (Finset.mem_filter.mp k.2).2
            have := k.1.isLt
            omega⟩
          left_inv := fun k => by ext; simp [tailIdx]
          right_inv := fun k => by
            ext
            have := (Finset.mem_filter.mp k.2).2
            simp only [tailIdx]
            omega }
      rw [← Finset.prod_attach (Finset.univ.filter fun i : Fin n => n - r.val ≤ i.val)]
      exact Fintype.prod_equiv e (fun k => ((tri g : Mat n) (tailIdx n r.val r.isLt.le k)
        (tailIdx n r.val r.isLt.le k)) ^ 2)
        (fun i => ((tri g : Mat n) i.1 i.1) ^ 2) fun _ => rfl
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter fun r : Fin n => n - r.val ≤ i.val).card = i.val := by
      let e : Fin i.val ≃ {r : Fin n // r ∈ Finset.univ.filter (fun r : Fin n => n - r.val ≤ i.val)} :=
        { toFun := fun k => ⟨⟨n - i.val + k.val, by omega⟩, by simp; omega⟩
          invFun := fun r => ⟨r.1.val - (n - i.val), by
            have := (Finset.mem_filter.mp r.2).2
            have := r.1.isLt
            omega⟩
          left_inv := fun k => by ext; simp
          right_inv := fun r => by
            ext
            have := (Finset.mem_filter.mp r.2).2
            have := r.1.isLt
            simp only []
            omega }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    rw [hcard, ← pow_mul]
  rw [hdet_g, hprod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  unfold modCharR
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < (tri g : Mat n) i i := (tri_mem g).2 i
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hpos]
  congr 1
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
  rw [Nat.cast_sub hn1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]

theorem one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := (Finset.prod_const_one).symm
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

theorem single_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i)
    {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    one_le_prod_real (s.erase a) fun i hi => hf i (Finset.mem_of_mem_erase hi)
  have h2 : 0 ≤ f a := zero_le_one.trans (hf a ha)
  nlinarith

theorem posDef_mul_transpose_of_det_ne_zero {r : ℕ} {M : Mat r} (hM : M.det ≠ 0) :
    (M * Mᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_mul_conjTranspose_self M)
    fun v hv => ?_
  have hne : Mᵀ *ᵥ v ≠ 0 := by
    intro h0
    have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdetT h0)
  have hpos : 0 < (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
    obtain ⟨i, hi⟩ : ∃ i, (Mᵀ *ᵥ v) i ≠ 0 := Function.ne_iff.mp hne
    have h1 : 0 < (Mᵀ *ᵥ v) i * (Mᵀ *ᵥ v) i := mul_self_pos.mpr hi
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j => (Mᵀ *ᵥ v) j * (Mᵀ *ᵥ v) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  have heq : star v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
    calc star v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := by
          rw [star_trivial, Matrix.mulVec_mulVec]
      _ = (v ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ v) := by rw [dotProduct_mulVec]
      _ = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by rw [← Matrix.mulVec_transpose]
  rwa [heq]

theorem det_posDef_mono {r : ℕ} {P Q : Mat r} (hQ : Q.PosDef) (hP : P.IsHermitian)
    (hsub : (P - Q).PosSemidef) : Q.det ≤ P.det := by
  have hPDQ : Selberg.Automorphic.Reduce.PD Q := by
    refine ⟨hQ.1, fun v hv => ?_⟩
    have hpos := hQ.dotProduct_mulVec_pos hv
    have hq : Selberg.Automorphic.Reduce.quad Q v = star v ⬝ᵥ (Q *ᵥ v) := by
      unfold Selberg.Automorphic.Reduce.quad
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hq]
    exact hpos
  obtain ⟨U, d, hU1, hU0, hd, hQeq⟩ := exists_udu_of_pd r Q hPDQ
  set A : Mat r := U * diagonal fun i => Real.sqrt (d i)
  have hUu : U.IsUpperTriangular := fun i j hij => hU0 i j hij
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hUu]
    simp [hU1]
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_mul, hdetU, Matrix.det_diagonal, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.mpr (hd i)).ne'
  have hAA : A * Aᵀ = Q := by
    rw [hQeq, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 3
    funext i
    exact Real.mul_self_sqrt (hd i).le
  set M : Mat r := A⁻¹ * P * (A⁻¹)ᵀ
  have hMh : M.IsHermitian := by
    show Mᵀ = M
    simp only [M, transpose_mul, transpose_transpose, show Pᵀ = P from hP, Matrix.mul_assoc]
  have hMsub : (M - 1).PosSemidef := by
    have heq : M - 1 = A⁻¹ * (P - Q) * (A⁻¹)ᵀ := by
      have h1 : A⁻¹ * Q * (A⁻¹)ᵀ = 1 := by
        rw [← hAA, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAdet),
          Matrix.one_mul, Matrix.transpose_nonsing_inv,
          Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hAdet)]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1]
    rw [heq]
    have htr : (A⁻¹)ᵀ = (A⁻¹)ᴴ := rfl
    rw [htr]
    exact hsub.mul_mul_conjTranspose_same A⁻¹
  have heig : ∀ i : Fin r, 1 ≤ hMh.eigenvalues i := by
    intro i
    rw [hMh.eigenvalues_eq i]
    set v : Fin r → ℝ := ⇑(hMh.eigenvectorBasis i)
    have hvnorm : v ⬝ᵥ v = 1 := by
      have h := hMh.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h
      have hsq : ∑ j, ‖v j‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h
        simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using this
      simpa [dotProduct, sq] using hsq
    have hnn : 0 ≤ v ⬝ᵥ ((M - 1) *ᵥ v) := by
      simpa using hMsub.dotProduct_mulVec_nonneg v
    have hlin : v ⬝ᵥ ((M - 1) *ᵥ v) = v ⬝ᵥ (M *ᵥ v) - v ⬝ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    simp only [RCLike.re_to_real, star_trivial]
    linarith
  have hMdet : 1 ≤ M.det := by
    rw [hMh.det_eq_prod_eigenvalues]
    exact one_le_prod_real _ fun i _ => heig i
  have hMdet_eq : M.det = P.det / Q.det := by
    have hQdet : Q.det = A.det ^ 2 := by
      rw [← hAA, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', hQdet]
    field_simp
  rw [hMdet_eq, one_le_div hQ.det_pos] at hMdet
  exact hMdet

theorem det_gramTail_lGL_ge_one (r : ℕ) (hr : r ≤ n) (X : LC n) :
    1 ≤ (tailSub r hr ((lGL X : Mat n) * (lGL X : Mat n)ᵀ)).det := by
  set M₀ : Mat r := tailSub r hr (lmat X)
  have hM0_tr : M₀ᵀ.IsUpperTriangular := by
    intro i j hij
    rw [transpose_apply]
    have hlt : tailIdx n r hr j < tailIdx n r hr i := by
      simp only [Fin.lt_def, tailIdx]; have : j.val < i.val := hij; omega
    exact lmat_lower X hlt
  have hM0_det : M₀.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hM0_tr]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [transpose_apply]
    exact lmat_diag X _
  set Q : Mat r := M₀ * M₀ᵀ
  have hQ_pos : Q.PosDef := posDef_mul_transpose_of_det_ne_zero (by rw [hM0_det]; exact one_ne_zero)
  have hQ_det : Q.det = 1 := by rw [Matrix.det_mul, Matrix.det_transpose, hM0_det, one_mul]
  set P : Mat r := tailSub r hr ((lmat X) * (lmat X)ᵀ)
  have hP_herm : P.IsHermitian := by
    show Pᵀ = P
    ext i j
    simp [P, tailSub, Matrix.mul_apply, mul_comm]
  set L : Matrix (Fin r) (Fin (n - r)) ℝ := fun i k =>
    lmat X (tailIdx n r hr i) ⟨k.val, by omega⟩
  have hsub_eq : P - Q = L * Lᵀ := by
    ext i j
    simp only [P, Q, M₀, Matrix.sub_apply, tailSub, Matrix.mul_apply, Matrix.transpose_apply]
    have hsplit : ∑ k : Fin n, lmat X (tailIdx n r hr i) k * lmat X (tailIdx n r hr j) k =
        (∑ k : Fin (n - r), lmat X (tailIdx n r hr i) ⟨k.val, by omega⟩ *
          lmat X (tailIdx n r hr j) ⟨k.val, by omega⟩) +
        (∑ k : Fin r, lmat X (tailIdx n r hr i) (tailIdx n r hr k) *
          lmat X (tailIdx n r hr j) (tailIdx n r hr k)) := by
      let e : Fin (n - r) ⊕ Fin r ≃ Fin n :=
        { toFun := fun s => match s with
            | Sum.inl k => ⟨k.val, by omega⟩
            | Sum.inr k => tailIdx n r hr k
          invFun := fun k =>
            if h : k.val < n - r then Sum.inl ⟨k.val, h⟩
            else Sum.inr ⟨k.val - (n - r), by omega⟩
          left_inv := fun s => by
            rcases s with k | k
            · simp [k.isLt]
            · simp only [tailIdx, not_lt.mpr (Nat.le_add_right (n - r) k.val), ↓reduceDIte,
                Nat.add_sub_cancel_left, Fin.eta]
          right_inv := fun k => by
            by_cases h : k.val < n - r
            · simp [h]
            · simp only [h, ↓reduceDIte, tailIdx]
              ext; simp only []; omega }
      rw [← e.sum_comp, Fintype.sum_sum_type]
      rfl
    rw [hsplit]
    change _ - _ = ∑ k : Fin (n - r), L i k * L j k
    simp only [L]
    ring
  have hsub_psd : (P - Q).PosSemidef := by
    rw [hsub_eq]
    exact Matrix.posSemidef_self_mul_conjTranspose L
  simpa only [lGL_val, hQ_det] using det_posDef_mono hQ_pos hP_herm hsub_psd

theorem modCharR_tri_lGL_le_one (X : LC n) : modCharR n (tri (lGL X)) ≤ 1 := by
  rw [modCharR_tri_eq_div_prod_gramTail, lGL_val, det_lmat, abs_one, one_pow]
  have hprod : 1 ≤ ∏ r : Fin n, (tailSub r.val r.isLt.le ((lGL X : Mat n) * (lGL X : Mat n)ᵀ)).det :=
    one_le_prod_real _ fun r _ => det_gramTail_lGL_ge_one r.val r.isLt.le X
  exact div_le_one_of_le₀ hprod (zero_le_one.trans hprod)

theorem deltaB_ge_one_of_antitone {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hant : Antitone a) :
    1 ≤ deltaB a := by
  unfold deltaB
  refine one_le_prod_real _ fun p _ => ?_
  split_ifs with h
  · exact (one_le_div (ha p.col)).mpr (hant h.le)
  · exact le_rfl

theorem ratio_le_deltaB {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hant : Antitone a)
    (i j : Fin n) (hij : i < j) : a i / a j ≤ deltaB a := by
  unfold deltaB
  have hterm : ∀ p ∈ (Finset.univ : Finset (TIdx n)),
      1 ≤ (if p.row < p.col then a p.row / a p.col else 1) := by
    intro p _
    split_ifs with h
    · exact (one_le_div (ha p.col)).mpr (hant h.le)
    · exact le_rfl
  have hle := single_le_prod_real Finset.univ hterm (Finset.mem_univ (TIdx.mk i j hij.le))
  simpa [hij] using hle

theorem modCharR_tri_conjL_le {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hant : Antitone a) (X : LC n) :
    modCharR n (tri (lGL (conjL a X))) ≤ (deltaB a) ^ (n * n) * modCharR n (tri (lGL X)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : deltaB a = 1 := by
      unfold deltaB
      refine Finset.prod_eq_one fun p _ => ?_
      have : ¬ p.row < p.col := by omega
      simp [this]
    have h2 : conjL a X = X := by
      funext p
      have : False := by have := p.col_lt_row; omega
      exact this.elim
    rw [h1, h2, one_pow, one_mul]
  · have hn0 : 0 < n := by omega
    set a0 : ℝ := a ⟨0, hn0⟩
    set alast : ℝ := a ⟨n - 1, by omega⟩
    have ha0 : 0 < a0 := ha _
    have halast : 0 < alast := ha _
    have hratio : a0 / alast ≤ deltaB a :=
      ratio_le_deltaB ha hant ⟨0, hn0⟩ ⟨n - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
    have hdet_cmp : ∀ r : Fin n,
        (alast / a0) ^ (2 * r.val) *
            (tailSub r.val r.isLt.le ((lGL X : Mat n) * (lGL X : Mat n)ᵀ)).det ≤
          (tailSub r.val r.isLt.le ((lGL (conjL a X) : Mat n) * (lGL (conjL a X) : Mat n)ᵀ)).det := by
      intro r
      set Dr : Mat r.val := diagonal fun i : Fin r.val => a (tailIdx n r.val r.isLt.le i)
      set P1 : Mat r.val := tailSub r.val r.isLt.le
        (lmat X * diagonal (fun j => (a j)⁻¹ ^ 2) * (lmat X)ᵀ)
      set Q1 : Mat r.val := (a0⁻¹ ^ 2) • tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ)
      have hfactor : tailSub r.val r.isLt.le
          ((lGL (conjL a X) : Mat n) * (lGL (conjL a X) : Mat n)ᵀ) = Dr * P1 * Dr := by
        have hconj : (lGL (conjL a X) : Mat n) =
            diagonal a * lmat X * diagonal (fun j => (a j)⁻¹) := by
          have h := congrArg (fun g : GL (Fin n) ℝ => (g : Mat n)) (lGL_conjL ha X)
          have hinv : (((aGL a)⁻¹ : GL (Fin n) ℝ) : Mat n) = diagonal fun j => (a j)⁻¹ := by
            rw [Matrix.coe_units_inv, aGL_val (fun j => (ha j).ne')]
            exact Matrix.inv_eq_right_inv (by
              rw [diagonal_mul_diagonal]
              convert diagonal_one
              exact mul_inv_cancel₀ (ha _).ne')
          rw [Units.val_mul, Units.val_mul, aGL_val (fun j => (ha j).ne'), hinv, lGL_val] at h
          exact h
        have hgg : (lGL (conjL a X) : Mat n) * (lGL (conjL a X) : Mat n)ᵀ =
            diagonal a * (lmat X * diagonal (fun j => (a j)⁻¹ ^ 2) * (lmat X)ᵀ) * diagonal a := by
          rw [hconj, transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose]
          have hsq : diagonal (fun j => (a j)⁻¹) * diagonal (fun j => (a j)⁻¹) =
              diagonal (fun j => (a j)⁻¹ ^ 2) := by
            rw [diagonal_mul_diagonal]
            congr 1; funext j; ring
          calc diagonal a * lmat X * diagonal (fun j => (a j)⁻¹) *
                (diagonal (fun j => (a j)⁻¹) * ((lmat X)ᵀ * diagonal a))
              = diagonal a * (lmat X * (diagonal (fun j => (a j)⁻¹) * diagonal (fun j => (a j)⁻¹)) *
                  (lmat X)ᵀ) * diagonal a := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hsq]
        rw [hgg]
        ext i j
        simp only [tailSub, Dr, P1, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hP1_herm : P1.IsHermitian := by
        show P1ᵀ = P1
        ext i j
        simp only [P1, transpose_apply, tailSub]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal, Matrix.mul_diagonal, transpose_apply, transpose_apply]
        ring
      have hQ1_pos : Q1.PosDef := by
        have hpd : (tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ)).PosDef := by
          have h1 : tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ) =
              tailSub r.val r.isLt.le (tri (lGL X) : Mat n) *
                (tailSub r.val r.isLt.le (tri (lGL X) : Mat n))ᵀ := by
            have hgg : lmat X * (lmat X)ᵀ = (tri (lGL X) : Mat n) * (tri (lGL X) : Mat n)ᵀ := by
              have he : lmat X = (tri (lGL X) : Mat n) * (ort (lGL X) : Mat n) :=
                congrArg (fun g : GL (Fin n) ℝ => (g : Mat n)) (split_real (lGL X))
              rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ort (lGL X) : Mat n),
                mul_eq_one_comm.mp (ort_mem _), Matrix.one_mul]
            rw [hgg]
            ext i j
            simp only [tailSub, Matrix.mul_apply, Matrix.transpose_apply]
            have hsplit : ∑ k : Fin n, (tri (lGL X) : Mat n) (tailIdx n r.val r.isLt.le i) k *
                (tri (lGL X) : Mat n) (tailIdx n r.val r.isLt.le j) k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => n - r.val ≤ k.val),
                  (tri (lGL X) : Mat n) (tailIdx n r.val r.isLt.le i) k *
                    (tri (lGL X) : Mat n) (tailIdx n r.val r.isLt.le j) k := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
              have hlt : k < tailIdx n r.val r.isLt.le i := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
                simp only [Fin.lt_def, tailIdx]
                omega
              have h0 : (tri (lGL X) : Mat n) (tailIdx n r.val r.isLt.le i) k = 0 :=
                (tri_mem (lGL X)).1 hlt
              rw [h0, zero_mul]
            rw [hsplit]
            let e : Fin r.val ≃ {k : Fin n // k ∈ Finset.univ.filter (fun k : Fin n => n - r.val ≤ k.val)} :=
              { toFun := fun k => ⟨tailIdx n r.val r.isLt.le k, by simp [tailIdx]; omega⟩
                invFun := fun k => ⟨k.1.val - (n - r.val), by
                  have := (Finset.mem_filter.mp k.2).2
                  have := k.1.isLt
                  omega⟩
                left_inv := fun k => by ext; simp [tailIdx]
                right_inv := fun k => by
                  ext
                  have := (Finset.mem_filter.mp k.2).2
                  simp only [tailIdx]
                  omega }
            rw [← Finset.sum_attach]
            exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
          rw [h1]
          have hdet_ne : (tailSub r.val r.isLt.le (tri (lGL X) : Mat n)).det ≠ 0 := by
            have hup : (tailSub r.val r.isLt.le (tri (lGL X) : Mat n)).IsUpperTriangular := by
              intro i j hij
              have hlt : tailIdx n r.val r.isLt.le j < tailIdx n r.val r.isLt.le i := by
                simp only [Fin.lt_def, tailIdx]; have : j.val < i.val := hij; omega
              exact (tri_mem (lGL X)).1 hlt
            rw [Matrix.det_of_isUpperTriangular hup]
            exact Finset.prod_ne_zero_iff.mpr fun i _ => ((tri_mem (lGL X)).2 _).ne'
          exact posDef_mul_transpose_of_det_ne_zero hdet_ne
        exact hpd.smul (pow_pos (inv_pos.mpr ha0) 2)
      have hsub_psd : (P1 - Q1).PosSemidef := by
        let Ddiff : Matrix (Fin r.val) (Fin n) ℝ := fun i j =>
          lmat X (tailIdx n r.val r.isLt.le i) j * Real.sqrt ((a j)⁻¹ ^ 2 - a0⁻¹ ^ 2)
        have hge : ∀ j : Fin n, 0 ≤ (a j)⁻¹ ^ 2 - a0⁻¹ ^ 2 := fun j => by
          have hle : a j ≤ a0 := hant (Nat.zero_le j.val)
          have hinv : a0⁻¹ ≤ (a j)⁻¹ := inv_anti₀ (ha j) hle
          nlinarith [inv_pos.mpr ha0, inv_pos.mpr (ha j)]
        have heq : P1 - Q1 = Ddiff * Ddiffᵀ := by
          ext i j
          simp only [P1, Q1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tailSub]
          rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_diagonal, transpose_apply, transpose_apply]
          have hsq : Real.sqrt ((a k)⁻¹ ^ 2 - a0⁻¹ ^ 2) * Real.sqrt ((a k)⁻¹ ^ 2 - a0⁻¹ ^ 2) =
              (a k)⁻¹ ^ 2 - a0⁻¹ ^ 2 := Real.mul_self_sqrt (hge k)
          simp only [Ddiff]
          calc lmat X (tailIdx n r.val r.isLt.le i) k * (a k)⁻¹ ^ 2 *
                  lmat X (tailIdx n r.val r.isLt.le j) k -
                a0⁻¹ ^ 2 * (lmat X (tailIdx n r.val r.isLt.le i) k *
                  lmat X (tailIdx n r.val r.isLt.le j) k)
              = lmat X (tailIdx n r.val r.isLt.le i) k * lmat X (tailIdx n r.val r.isLt.le j) k *
                  ((a k)⁻¹ ^ 2 - a0⁻¹ ^ 2) := by ring
            _ = lmat X (tailIdx n r.val r.isLt.le i) k * lmat X (tailIdx n r.val r.isLt.le j) k *
                  (Real.sqrt ((a k)⁻¹ ^ 2 - a0⁻¹ ^ 2) * Real.sqrt ((a k)⁻¹ ^ 2 - a0⁻¹ ^ 2)) := by
                  rw [hsq]
            _ = _ := by ring
        rw [heq]
        exact Matrix.posSemidef_self_mul_conjTranspose Ddiff
      have hdetP1 := det_posDef_mono hQ1_pos hP1_herm hsub_psd
      rw [hfactor, Matrix.det_mul, Matrix.det_mul]
      have hDr_det : Dr.det = ∏ i : Fin r.val, a (tailIdx n r.val r.isLt.le i) :=
        Matrix.det_diagonal
      have hQ1_det : Q1.det = (a0⁻¹ ^ 2) ^ r.val *
          (tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ)).det := by
        simp [Q1]
      have hDr_ge : alast ^ r.val ≤ Dr.det := by
        rw [hDr_det]
        calc alast ^ r.val = ∏ _i : Fin r.val, alast := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ i : Fin r.val, a (tailIdx n r.val r.isLt.le i) :=
              Finset.prod_le_prod₀ (fun _ _ => halast.le) (fun i _ =>
                hant (show (tailIdx n r.val r.isLt.le i).val ≤ n - 1 by simp [tailIdx]; omega))
      have hDr_nn : 0 ≤ Dr.det := (pow_pos halast r.val).le.trans hDr_ge
      have hpow_eq : (alast / a0) ^ (2 * r.val) = alast ^ r.val * alast ^ r.val * (a0⁻¹ ^ 2) ^ r.val := by
        rw [div_eq_mul_inv, mul_pow, pow_mul, pow_mul, sq, sq, mul_pow]
      calc (alast / a0) ^ (2 * r.val) *
            (tailSub r.val r.isLt.le ((lGL X : Mat n) * (lGL X : Mat n)ᵀ)).det
          = (alast ^ r.val * alast ^ r.val) * Q1.det := by
              rw [hQ1_det, hpow_eq, lGL_val]; ring
        _ ≤ (Dr.det * Dr.det) * P1.det := by
              have h1 : alast ^ r.val * alast ^ r.val ≤ Dr.det * Dr.det :=
                mul_le_mul hDr_ge hDr_ge (pow_nonneg halast.le _) hDr_nn
              exact mul_le_mul h1 hdetP1 hQ1_pos.det_pos.le (mul_nonneg hDr_nn hDr_nn)
        _ = Dr.det * P1.det * Dr.det := by ring
    have hprod_le : (alast / a0) ^ (∑ r : Fin n, 2 * r.val) *
        (∏ r : Fin n, (tailSub r.val r.isLt.le ((lGL X : Mat n) * (lGL X : Mat n)ᵀ)).det) ≤
        ∏ r : Fin n, (tailSub r.val r.isLt.le
          ((lGL (conjL a X) : Mat n) * (lGL (conjL a X) : Mat n)ᵀ)).det := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => hdet_cmp r)
      exact mul_nonneg (pow_nonneg (div_pos halast ha0).le _)
        (zero_le_one.trans (det_gramTail_lGL_ge_one r.val r.isLt.le X))
    have hsum_le : ∑ r : Fin n, 2 * r.val ≤ n * n := by
      have h2 : 2 * ∑ r : Fin n, r.val = n * (n - 1) := by
        have := Finset.sum_range_id_mul_two n
        rw [← Fin.sum_univ_eq_sum_range] at this
        linarith
      have h3 : ∑ r : Fin n, 2 * r.val = 2 * ∑ r : Fin n, r.val := (Finset.mul_sum _ _ _).symm
      rw [h3, h2]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hP_pos : 0 < ∏ r : Fin n,
        (tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ)).det :=
      Finset.prod_pos fun r _ => zero_lt_one.trans_le (det_gramTail_lGL_ge_one r.val r.isLt.le X)
    have hQ_pos : 0 < ∏ r : Fin n,
        (tailSub r.val r.isLt.le (lmat (conjL a X) * (lmat (conjL a X))ᵀ)).det :=
      Finset.prod_pos fun r _ => zero_lt_one.trans_le (det_gramTail_lGL_ge_one r.val r.isLt.le _)
    simp only [lGL_val] at hprod_le
    rw [modCharR_tri_eq_div_prod_gramTail, modCharR_tri_eq_div_prod_gramTail, lGL_val, lGL_val,
      det_lmat, det_lmat, abs_one, one_pow]
    have hpow_ge : (a0 / alast) ^ (∑ r : Fin n, 2 * r.val) ≤ (deltaB a) ^ (n * n) := by
      have hge1 : 1 ≤ deltaB a := deltaB_ge_one_of_antitone ha hant
      calc (a0 / alast) ^ (∑ r : Fin n, 2 * r.val)
          ≤ (deltaB a) ^ (∑ r : Fin n, 2 * r.val) :=
            pow_le_pow_left₀ (div_pos ha0 halast).le hratio _
        _ ≤ (deltaB a) ^ (n * n) := pow_le_pow_right₀ hge1 hsum_le
    have hinv_pow : ((alast / a0) ^ (∑ r : Fin n, 2 * r.val))⁻¹ =
        (a0 / alast) ^ (∑ r : Fin n, 2 * r.val) := by
      rw [← inv_pow, inv_div]
    rw [div_le_iff₀ hQ_pos, mul_assoc, div_mul_eq_mul_div, one_mul, mul_div_assoc',
      le_div_iff₀ hP_pos]
    have hmul : (∏ r : Fin n, (tailSub r.val r.isLt.le
          (lmat X * (lmat X)ᵀ)).det) ≤
        (a0 / alast) ^ (∑ r : Fin n, 2 * r.val) *
          (∏ r : Fin n, (tailSub r.val r.isLt.le
            (lmat (conjL a X) * (lmat (conjL a X))ᵀ)).det) := by
      rw [← hinv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos (div_pos halast ha0) _)]
      rwa [mul_comm]
    calc 1 * ∏ r : Fin n, (tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ)).det
        = ∏ r : Fin n, (tailSub r.val r.isLt.le (lmat X * (lmat X)ᵀ)).det := one_mul _
      _ ≤ (a0 / alast) ^ (∑ r : Fin n, 2 * r.val) *
            ∏ r : Fin n, (tailSub r.val r.isLt.le
              (lmat (conjL a X) * (lmat (conjL a X))ᵀ)).det := hmul
      _ ≤ (deltaB a) ^ (n * n) *
            ∏ r : Fin n, (tailSub r.val r.isLt.le
              (lmat (conjL a X) * (lmat (conjL a X))ᵀ)).det :=
            mul_le_mul_of_nonneg_right hpow_ge hQ_pos.le

theorem det_one_add_vecMulVec {r : ℕ} (x : Fin r → ℝ) :
    (1 + vecMulVec x x).det = 1 + ∑ i : Fin r, x i ^ 2 := by
  let A : Matrix (Fin r) Unit ℝ := Matrix.replicateCol Unit x
  let B : Matrix Unit (Fin r) ℝ := Matrix.replicateRow Unit x
  have hAB : A * B = vecMulVec x x := by
    ext i j
    simp [A, B, Matrix.mul_apply, vecMulVec_apply]
  have hBA : (1 + B * A).det = 1 + ∑ i : Fin r, x i ^ 2 := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, B, A,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, ← sq]
  rw [← hAB, Matrix.det_one_add_mul_comm, hBA]

theorem lintegral_modCharR_tri_lGL_rpow_lt_top :
    ∀ (n : ℕ) {s : ℝ}, (1 / 2 : ℝ) < s →
      ∫⁻ X : LC n, ENNReal.ofReal ((modCharR n (tri (lGL X))) ^ s) ∂volume < ⊤
  | 0, s, _ => by
    have h : ∀ X : LC 0, modCharR 0 (tri (lGL X)) = 1 := fun _ => by simp [modCharR]
    simp_rw [h, Real.one_rpow, ENNReal.ofReal_one]
    rw [lintegral_const]
    have hv : (volume : Measure (LC 0)) Set.univ = 1 := by
      have : IsEmpty (LIdx 0) := ⟨fun p => Fin.elim0 p.row⟩
      change (Measure.pi fun _ : LIdx 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [hv, one_mul]
    exact ENNReal.one_lt_top
  | n + 1, s, hs => by
    let eIdx : Fin n ⊕ LIdx n ≃ LIdx (n + 1) :=
      { toFun := fun t => match t with
          | Sum.inl i => LIdx.mk i.succ 0 (Fin.succ_pos i)
          | Sum.inr p => LIdx.mk p.row.succ p.col.succ (Fin.succ_lt_succ_iff.mpr p.col_lt_row)
        invFun := fun p =>
          if h : p.col = 0 then
            Sum.inl (p.row.pred (by intro hr; have := p.col_lt_row; rw [hr, h] at this; exact lt_irrefl _ this))
          else
            Sum.inr (LIdx.mk (p.row.pred (by intro hr; have := p.col_lt_row; rw [hr] at this; exact Fin.not_lt_zero _ this))
              (p.col.pred h) (by
                have h1 := p.col_lt_row
                simp only [Fin.lt_def, Fin.val_pred]
                have h2 : 0 < p.col.val := Fin.pos_of_ne_zero h
                omega))
        left_inv := fun t => by
          rcases t with i | p
          · simp only [LIdx.row, LIdx.col, LIdx.mk, ofLex_toLex, ↓reduceDIte, Fin.pred_succ]
          · simp only [LIdx.row, LIdx.col, LIdx.mk, ofLex_toLex, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, Prod.mk.eta, toLex_ofLex, Subtype.coe_eta]
        right_inv := fun p => by
          dsimp only
          have hrow : p.row ≠ 0 := by
            intro hr
            have := p.col_lt_row
            rw [hr] at this
            exact Fin.not_lt_zero _ this
          by_cases h : p.col = 0
          · rw [dite_eq_left h]
            apply Subtype.ext
            apply ofLex.injective
            exact Prod.ext (Fin.succ_pred _ hrow) h.symm
          · rw [dite_eq_right h]
            apply Subtype.ext
            apply ofLex.injective
            exact Prod.ext (Fin.succ_pred _ hrow) (Fin.succ_pred _ h) }
    let eSplit : LC (n + 1) ≃ᵐ ((Fin n → ℝ) × LC n) :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))
    have hmp : MeasurePreserving eSplit volume (volume.prod volume) :=
      (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))).comp
        (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eIdx).symm
    have hF_meas : Measurable fun X : LC (n + 1) =>
        ENNReal.ofReal ((modCharR (n + 1) (tri (lGL X))) ^ s) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_modCharR_tri.comp continuous_lGL).measurable.pow_const s)
    rw [← hmp.symm.lintegral_comp hF_meas]
    rw [lintegral_prod_symm (fun p : (Fin n → ℝ) × LC n =>
        ENNReal.ofReal ((modCharR (n + 1) (tri (lGL (eSplit.symm p)))) ^ s))
      (hF_meas.comp eSplit.symm.measurable).aemeasurable]
    have hinner : ∀ Y : LC n,
        ∫⁻ v : Fin n → ℝ,
            ENNReal.ofReal ((modCharR (n + 1) (tri (lGL (eSplit.symm (v, Y))))) ^ s) ∂volume ≤
          ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) *
            (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-s)) ∂volume) ^ n := by
      intro Y
      set b' : GL (Fin n) ℝ := tri (lGL Y)
      set k' : GL (Fin n) ℝ := ort (lGL Y)
      have hdet_b' : (b' : Mat n).det = 1 := by
        have hk_det : |(k' : Mat n).det| = 1 := by
          have h1 : ((k' : Mat n)ᵀ * (k' : Mat n)).det = 1 := by rw [ort_mem _, Matrix.det_one]
          rw [Matrix.det_mul, Matrix.det_transpose] at h1
          have hsq : |(k' : Mat n).det| ^ 2 = 1 := by rw [sq_abs, sq, h1]
          nlinarith [abs_nonneg (k' : Mat n).det]
        have he : (lGL Y : Mat n) = (b' : Mat n) * (k' : Mat n) :=
          congrArg (fun g : GL (Fin n) ℝ => (g : Mat n)) (split_real (lGL Y))
        have h1 := congrArg (fun M : Mat n => |M.det|) he
        rw [lGL_val, det_lmat, abs_one, Matrix.det_mul, abs_mul, hk_det, mul_one,
          Matrix.det_of_isUpperTriangular (tri_mem _).1,
          abs_of_pos (Finset.prod_pos fun i _ => (tri_mem _).2 i)] at h1
        rw [Matrix.det_of_isUpperTriangular (tri_mem _).1]
        exact h1.symm
      set Mv : Mat n := (b' : Mat n)
      have hM_eq : (lmat Y) * (k' : Mat n)ᵀ = Mv := by
        have he : lmat Y = Mv * (k' : Mat n) :=
          congrArg (fun g : GL (Fin n) ℝ => (g : Mat n)) (split_real (lGL Y))
        rw [he, Matrix.mul_assoc, mul_eq_one_comm.mp (ort_mem _), Matrix.mul_one]
      let Llin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' Mv
      have hLdet : LinearMap.det Llin = 1 := by
        rw [LinearMap.det_toLin', hdet_b']
      have hmpL : MeasurePreserving Llin volume volume := by
        refine ⟨Llin.continuous_of_finiteDimensional.measurable, ?_⟩
        rw [map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hLdet]; exact one_ne_zero),
          hLdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
      rw [← hmpL.lintegral_comp
        (f := fun v : Fin n → ℝ =>
          ENNReal.ofReal ((modCharR (n + 1) (tri (lGL (eSplit.symm (v, Y))))) ^ s))
        (hF_meas.comp (eSplit.symm.measurable.comp (measurable_id.prodMk measurable_const)))]
      have hbound : ∀ u : Fin n → ℝ,
          (modCharR (n + 1) (tri (lGL (eSplit.symm (Llin u, Y))))) ^ s ≤
            (modCharR n b') ^ s * ∏ i : Fin n, (1 + u i ^ 2) ^ (-s) := by
        intro u
        let blk1 : GL (Fin n) ℝ → GL (Fin (n + 1)) ℝ := fun g =>
          { val := Matrix.of fun i j =>
              Fin.cases (Fin.cases 1 (fun _ => 0) j)
                (fun i' => Fin.cases 0 (fun j' => (g : Mat n) i' j') j) i
            inv := Matrix.of fun i j =>
              Fin.cases (Fin.cases 1 (fun _ => 0) j)
                (fun i' => Fin.cases 0 (fun j' => ((g⁻¹ : GL (Fin n) ℝ) : Mat n) i' j') j) i
            val_inv := by
              ext i j
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              induction i using Fin.cases with
              | zero =>
                induction j using Fin.cases with
                | zero => simp
                | succ j' => simp [(Fin.succ_ne_zero j').symm]
              | succ i' =>
                induction j using Fin.cases with
                | zero => simp [Fin.succ_ne_zero i']
                | succ j' =>
                  simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add,
                    Matrix.one_apply, Fin.succ_inj]
                  have := congrFun (congrFun (show (g : Mat n) * ((g⁻¹ : GL (Fin n) ℝ) : Mat n) = 1 from by
                    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) i') j'
                  simpa [Matrix.mul_apply, Matrix.one_apply] using this
            inv_val := by
              ext i j
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              induction i using Fin.cases with
              | zero =>
                induction j using Fin.cases with
                | zero => simp
                | succ j' => simp [(Fin.succ_ne_zero j').symm]
              | succ i' =>
                induction j using Fin.cases with
                | zero => simp [Fin.succ_ne_zero i']
                | succ j' =>
                  simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add,
                    Matrix.one_apply, Fin.succ_inj]
                  have := congrFun (congrFun (show ((g⁻¹ : GL (Fin n) ℝ) : Mat n) * (g : Mat n) = 1 from by
                    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i') j'
                  simpa [Matrix.mul_apply, Matrix.one_apply] using this }
        let col1 : GL (Fin (n + 1)) ℝ :=
          lGL (eSplit.symm (u, 0))
        have hblk_b : blk1 b' ∈ Bsub (n + 1) := by
          refine ⟨?_, fun i => ?_⟩
          · intro i j hij
            induction i using Fin.cases with
            | zero => exact absurd hij (Fin.not_lt_zero _)
            | succ i' =>
              induction j using Fin.cases with
              | zero => simp [blk1]
              | succ j' =>
                simp only [blk1, Matrix.of_apply, Fin.cases_succ]
                exact (tri_mem _).1 (Fin.succ_lt_succ_iff.mp hij)
          · induction i using Fin.cases with
            | zero => simp [blk1]
            | succ i' =>
              simp only [blk1, Matrix.of_apply, Fin.cases_succ]
              exact (tri_mem _).2 i'
        have hblk_k : blk1 k' ∈ Ksub (n + 1) := by
          show ((blk1 k' : GL (Fin (n + 1)) ℝ) : Mat (n + 1))ᵀ *
              ((blk1 k' : GL (Fin (n + 1)) ℝ) : Mat (n + 1)) = 1
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => simp [blk1]
            | succ j' => simp [blk1, (Fin.succ_ne_zero j').symm]
          | succ i' =>
            induction j using Fin.cases with
            | zero => simp [blk1, Fin.succ_ne_zero i']
            | succ j' =>
              simp only [blk1, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ,
                Fin.cases_zero, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj]
              have := congrFun (congrFun (ort_mem (lGL Y)) i') j'
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
        have hcol1_val : ∀ i j : Fin (n + 1), (col1 : Mat (n + 1)) i j =
            Fin.cases (Fin.cases 1 (fun _ => 0) j)
              (fun i' => Fin.cases (u i') (fun j' => if i' = j' then 1 else 0) j) i := by
          intro i j
          change lmat (eSplit.symm (u, 0)) i j = _
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => simp [lmat]
            | succ j' => simp [lmat, (Fin.succ_ne_zero j').symm]
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              rw [lmat_sub _ (Fin.succ_pos i')]
              have h : LIdx.mk i'.succ 0 (Fin.succ_pos i') = eIdx (Sum.inl i') := rfl
              rw [h]
              change ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm (u, 0))
                (eIdx.symm (eIdx (Sum.inl i'))) = u i'
              rw [eIdx.symm_apply_apply]
              rfl
            | succ j' =>
              rcases lt_trichotomy j' i' with hlt | rfl | hgt
              · rw [lmat_sub _ (Fin.succ_lt_succ_iff.mpr hlt)]
                have h : LIdx.mk i'.succ j'.succ (Fin.succ_lt_succ_iff.mpr hlt) =
                    eIdx (Sum.inr (LIdx.mk i' j' hlt)) := rfl
                rw [h]
                simp only [Fin.cases_succ, hlt.ne', ite_false]
                change ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm (u, 0))
                  (eIdx.symm (eIdx (Sum.inr (LIdx.mk i' j' hlt)))) = 0
                rw [eIdx.symm_apply_apply]
                rfl
              · simp [lmat]
              · rw [lmat_lower _ (Fin.succ_lt_succ_iff.mpr hgt)]
                simp [hgt.ne]
        have hfac : lGL (eSplit.symm (Llin u, Y)) = blk1 b' * col1 * blk1 k' := by
          apply Units.ext
          ext i j
          rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
          have hbc : ∀ a c : Fin (n + 1), ((blk1 b' : Mat (n + 1)) * (col1 : Mat (n + 1))) a c =
              Fin.cases (Fin.cases 1 (fun _ => 0) c)
                (fun a' => Fin.cases (Llin u a') (fun c' => (b' : Mat n) a' c') c) a := by
            intro a c
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            induction a using Fin.cases with
            | zero =>
              induction c using Fin.cases with
              | zero => simp [blk1, hcol1_val]
              | succ c' => simp [blk1, hcol1_val]
            | succ a' =>
              induction c using Fin.cases with
              | zero =>
                simp only [blk1, hcol1_val, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
                  zero_mul, zero_add]
                rfl
              | succ c' =>
                simp only [blk1, hcol1_val, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
                  zero_mul, zero_add]
                rw [Finset.sum_eq_single c']
                · simp
                · intro m _ hm; simp [hm]
                · simp
          simp_rw [hbc]
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => simp [lGL_val, lmat, blk1]
            | succ j' => simp [lGL_val, lmat, blk1, (Fin.succ_ne_zero j').symm]
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              simp only [lGL_val, blk1, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_one,
                mul_zero, Finset.sum_const_zero, add_zero]
              rw [lmat_sub _ (Fin.succ_pos i')]
              have h : LIdx.mk i'.succ 0 (Fin.succ_pos i') = eIdx (Sum.inl i') := rfl
              rw [h]
              change ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm (Llin u, Y))
                (eIdx.symm (eIdx (Sum.inl i'))) = Llin u i'
              rw [eIdx.symm_apply_apply]
              rfl
            | succ j' =>
              simp only [lGL_val, blk1, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero,
                zero_add]
              have hY_ij : ∑ x : Fin n, (b' : Mat n) i' x * (k' : Mat n) x j' = lmat Y i' j' := by
                have he : lmat Y = (b' : Mat n) * (k' : Mat n) :=
                  congrArg (fun g : GL (Fin n) ℝ => (g : Mat n)) (split_real (lGL Y))
                exact (congrFun (congrFun he i') j').symm
              rw [hY_ij]
              rcases lt_trichotomy j' i' with hlt | rfl | hgt
              · rw [lmat_sub _ (Fin.succ_lt_succ_iff.mpr hlt), lmat_sub _ hlt]
                have h : LIdx.mk i'.succ j'.succ (Fin.succ_lt_succ_iff.mpr hlt) =
                    eIdx (Sum.inr (LIdx.mk i' j' hlt)) := rfl
                rw [h]
                change ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm (Llin u, Y))
                  (eIdx.symm (eIdx (Sum.inr (LIdx.mk i' j' hlt)))) = Y (LIdx.mk i' j' hlt)
                rw [eIdx.symm_apply_apply]
                rfl
              · simp [lmat]
              · rw [lmat_lower _ (Fin.succ_lt_succ_iff.mpr hgt), lmat_lower _ hgt]
        have hmod_blk : modCharR (n + 1) (blk1 b') = modCharR n b' := by
          unfold modCharR
          rw [Fin.prod_univ_succ]
          simp only [blk1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
            Nat.cast_zero, mul_zero, sub_zero, Real.one_rpow, one_mul]
          have hb'_pos : ∀ i : Fin n, 0 < (b' : Mat n) i i := (tri_mem _).2
          have hdet_rpow : ∏ i : Fin n, ((b' : Mat n) i i) ^ (-1 : ℝ) = 1 := by
            rw [Real.finsetProd_rpow Finset.univ (fun i => (b' : Mat n) i i)
              (fun i _ => (hb'_pos i).le)]
            have hp : ∏ i : Fin n, (b' : Mat n) i i = 1 := by
              rw [← Matrix.det_of_isUpperTriangular (tri_mem _).1]
              exact hdet_b'
            rw [hp, Real.one_rpow]
          have hmul : ∏ i : Fin n, ((b' : Mat n) i i) ^ (((n + 1 : ℕ) : ℝ) - 1 - 2 * ((i.succ : ℕ) : ℝ)) =
              (∏ i : Fin n, ((b' : Mat n) i i) ^ ((n : ℝ) - 1 - 2 * (i.val : ℝ))) *
                ∏ i : Fin n, ((b' : Mat n) i i) ^ (-1 : ℝ) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Real.rpow_add (hb'_pos i)]
            congr 1
            simp only [Nat.cast_add, Nat.cast_one, Fin.val_succ]
            ring
          rw [hmul, hdet_rpow, mul_one]
        have hmod_col : modCharR (n + 1) (tri col1) ≤ ∏ i : Fin n, (1 + u i ^ 2)⁻¹ := by
          rw [modCharR_tri_eq_div_prod_gramTail, lGL_val, det_lmat, abs_one, one_pow,
            Fin.prod_univ_succ]
          have h0 : (tailSub (0 : Fin (n + 1)).val (0 : Fin (n + 1)).isLt.le
              (lmat (eSplit.symm (u, 0)) * (lmat (eSplit.symm (u, 0)))ᵀ)).det = 1 := by
            have : IsEmpty (Fin (0 : Fin (n + 1)).val) :=
              ⟨fun i => Nat.not_lt_zero i.val (by simpa using i.isLt)⟩
            exact Matrix.det_isEmpty
          rw [h0, one_mul, one_div, ← Finset.prod_inv_distrib]
          have hterm : ∀ r : Fin n,
              (tailSub (r.val + 1) (Nat.succ_le_succ r.isLt.le)
                ((col1 : Mat (n + 1)) * (col1 : Mat (n + 1))ᵀ)).det =
              1 + ∑ i : Fin (r.val + 1), (u ⟨n - (r.val + 1) + i.val, by omega⟩) ^ 2 := by
            intro r
            let x : Fin (r.val + 1) → ℝ := fun i => u ⟨n - (r.val + 1) + i.val, by omega⟩
            have hmat : tailSub (r.val + 1) (Nat.succ_le_succ r.isLt.le)
                ((col1 : Mat (n + 1)) * (col1 : Mat (n + 1))ᵀ) = 1 + vecMulVec x x := by
              ext i j
              simp only [tailSub, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
                Matrix.one_apply, vecMulVec_apply, x]
              rw [Fin.sum_univ_succ]
              have hidx : ∀ k : Fin (r.val + 1),
                  tailIdx (n + 1) (r.val + 1) (Nat.succ_le_succ r.isLt.le) k =
                  (⟨n - (r.val + 1) + k.val, by omega⟩ : Fin n).succ := fun k => by
                apply Fin.ext
                simp only [tailIdx, Fin.val_succ, Nat.succ_sub_succ]
                omega
              rw [hidx i, hidx j, hcol1_val _ 0, hcol1_val _ 0]
              simp only [Fin.cases_succ, Fin.cases_zero]
              have hsum : ∑ k : Fin n, (col1 : Mat (n + 1)) (⟨n - (r.val + 1) + i.val, by omega⟩ : Fin n).succ k.succ *
                  (col1 : Mat (n + 1)) (⟨n - (r.val + 1) + j.val, by omega⟩ : Fin n).succ k.succ =
                  if i = j then 1 else 0 := by
                simp_rw [hcol1_val]
                simp only [Fin.cases_succ]
                rw [Finset.sum_eq_single (⟨n - (r.val + 1) + i.val, by omega⟩ : Fin n)]
                · simp only [ite_true, one_mul]
                  by_cases hij : i = j
                  · subst hij; simp
                  · have hne : (⟨n - (r.val + 1) + j.val, by omega⟩ : Fin n) ≠
                        ⟨n - (r.val + 1) + i.val, by omega⟩ := fun he => by
                      apply hij
                      ext
                      have := congrArg Fin.val he
                      dsimp at this
                      omega
                    simp [hij, hne]
                · intro k _ hk
                  simp [Ne.symm hk]
                · simp
              rw [hsum, add_comm]
            rw [hmat, det_one_add_vecMulVec]
          have hge : ∀ r : Fin n, 1 + (u ⟨n - (r.val + 1), by omega⟩) ^ 2 ≤
              (tailSub (r.val + 1) (Nat.succ_le_succ r.isLt.le)
                ((col1 : Mat (n + 1)) * (col1 : Mat (n + 1))ᵀ)).det := by
            intro r
            rw [hterm r]
            have hsingle := Finset.single_le_sum
              (f := fun i : Fin (r.val + 1) => (u ⟨n - (r.val + 1) + i.val, by omega⟩) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (r.val + 1)))
            simpa using hsingle
          let eRev : Fin n ≃ Fin n := Fin.revPerm
          rw [← eRev.prod_comp]
          refine Finset.prod_le_prod₀ (fun r _ => ?_) (fun r _ => ?_)
          · exact inv_nonneg.mpr (by
              have := hge (eRev r)
              change 1 + u ⟨n - ((eRev r).val + 1), _⟩ ^ 2 ≤
                (tailSub (eRev r).succ.val _ (lmat (eSplit.symm (u, 0)) * (lmat (eSplit.symm (u, 0)))ᵀ)).det at this
              nlinarith [sq_nonneg (u ⟨n - ((eRev r).val + 1), by omega⟩)])
          · have hEq : (⟨n - ((eRev r).val + 1), by omega⟩ : Fin n) = r := by
              ext
              simp only [eRev, Fin.revPerm_apply, Fin.val_rev]
              omega
            have hle := hge (eRev r)
            rw [hEq] at hle
            exact inv_anti₀ (by positivity) hle
        have htri_fac : modCharR (n + 1) (tri (lGL (eSplit.symm (Llin u, Y)))) =
            modCharR n b' * modCharR (n + 1) (tri col1) := by
          rw [hfac, tri_mul_K _ hblk_k, tri_mul_B hblk_b, modCharR_mul hblk_b (tri_mem _), hmod_blk]
        rw [htri_fac, Real.mul_rpow (modCharR_pos (tri_mem _)).le (modCharR_pos (tri_mem _)).le]
        have hs_pos : 0 < s := by linarith
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (modCharR_pos (tri_mem _)).le _)
        calc (modCharR (n + 1) (tri col1)) ^ s
            ≤ (∏ i : Fin n, (1 + u i ^ 2)⁻¹) ^ s :=
              Real.rpow_le_rpow (modCharR_pos (tri_mem _)).le hmod_col hs_pos.le
          _ = ∏ i : Fin n, ((1 + u i ^ 2)⁻¹) ^ s :=
              (Real.finsetProd_rpow Finset.univ (fun i => (1 + u i ^ 2)⁻¹)
                (fun i _ => inv_nonneg.mpr (by positivity)) s).symm
          _ = ∏ i : Fin n, (1 + u i ^ 2) ^ (-s) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      calc ∫⁻ u : Fin n → ℝ,
              ENNReal.ofReal ((modCharR (n + 1) (tri (lGL (eSplit.symm (Llin u, Y))))) ^ s) ∂volume
          ≤ ∫⁻ u : Fin n → ℝ,
              ENNReal.ofReal ((modCharR n b') ^ s * ∏ i : Fin n, (1 + u i ^ 2) ^ (-s)) ∂volume :=
            lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hbound u)
        _ = ENNReal.ofReal ((modCharR n b') ^ s) *
              ∫⁻ u : Fin n → ℝ, ∏ i : Fin n, ENNReal.ofReal ((1 + u i ^ 2) ^ (-s)) ∂volume := by
            have h1 : ∀ u : Fin n → ℝ,
                ENNReal.ofReal ((modCharR n b') ^ s * ∏ i : Fin n, (1 + u i ^ 2) ^ (-s)) =
                ENNReal.ofReal ((modCharR n b') ^ s) *
                  ∏ i : Fin n, ENNReal.ofReal ((1 + u i ^ 2) ^ (-s)) := fun u => by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (modCharR_pos (tri_mem _)).le _),
                ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (by positivity) _]
            simp_rw [h1]
            rw [lintegral_const_mul]
            exact Finset.measurable_prod _ fun i _ =>
              ENNReal.measurable_ofReal.comp ((measurable_const.add
                ((measurable_pi_apply i).pow_const 2)).pow_const (-s))
        _ = ENNReal.ofReal ((modCharR n b') ^ s) *
              (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-s)) ∂volume) ^ n := by
            congr 1
            have hprod_lint : ∀ (m : ℕ) (f : ℝ → ℝ≥0∞), Measurable f →
                ∫⁻ u : Fin m → ℝ, (∏ i : Fin m, f (u i)) ∂volume = (∫⁻ x : ℝ, f x ∂volume) ^ m := by
              intro m f hf
              induction m with
              | zero =>
                simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, lintegral_const,
                  one_mul]
                change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
                rw [Measure.pi_univ]
                simp
              | succ m ihm =>
                have hmp0 : MeasurePreserving
                    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
                    volume (volume.prod volume) :=
                  measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
                rw [← hmp0.symm.lintegral_comp
                  (f := fun u : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), f (u i))
                  (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i))]
                have heq : (fun p : ℝ × (Fin m → ℝ) =>
                    ∏ i : Fin (m + 1), f ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p i)) =
                    fun p : ℝ × (Fin m → ℝ) => f p.1 * ∏ i : Fin m, f (p.2 i) := by
                  funext p
                  rw [Fin.prod_univ_succ]
                  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
                rw [heq, lintegral_prod_mul (f := f)
                  (g := fun v : Fin m → ℝ => ∏ i : Fin m, f (v i)) hf.aemeasurable
                  (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).aemeasurable,
                  ihm, pow_succ']
            exact hprod_lint n (fun x => ENNReal.ofReal ((1 + x ^ 2) ^ (-s)))
              (ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_id.pow_const 2)).pow_const (-s)))
    have h1D : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-s)) ∂volume < ⊤ := by
      have hint := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * s)
        (by simp; linarith)
      have heq : (fun x : ℝ => ENNReal.ofReal ((1 + x ^ 2) ^ (-s))) =
          fun x : ℝ => ‖((1 : ℝ) + ‖x‖ ^ 2) ^ (-(2 * s) / 2)‖ₑ := by
        funext x
        have hsq : ‖x‖ ^ 2 = x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        have hexp : -(2 * s) / 2 = -s := by ring
        rw [hsq, hexp, Real.enorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
      rw [heq]
      exact hint.2
    have hih := lintegral_modCharR_tri_lGL_rpow_lt_top n hs
    calc ∫⁻ Y : LC n, ∫⁻ v : Fin n → ℝ,
            ENNReal.ofReal ((modCharR (n + 1) (tri (lGL (eSplit.symm (v, Y))))) ^ s) ∂volume ∂volume
        ≤ ∫⁻ Y : LC n, ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) *
            (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-s)) ∂volume) ^ n ∂volume :=
          lintegral_mono hinner
      _ = (∫⁻ Y : LC n, ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) ∂volume) *
            (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-s)) ∂volume) ^ n :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
            ((continuous_modCharR_tri.comp continuous_lGL).measurable.pow_const s))
      _ < ⊤ := ENNReal.mul_lt_top hih (ENNReal.pow_lt_top h1D)

theorem XiR_le_deltaB_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin n → ℝ), (∀ i, 0 < a i) → Antitone a →
      XiR n (aGL a) ≤ C * (deltaB a) ^ (-(1 - η) / 2) := by
  obtain ⟨c, hc_ne, hc_top, hKN⟩ := exists_lintegral_K_eq_mul_Nbar n
  set θ : ℝ := min (1 / 2) (η / ((max 1 (n * n) : ℕ) : ℝ))
  have hθ_pos : 0 < θ := by
    have hden : (0 : ℝ) < ((max 1 (n * n) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (n * n))
    exact lt_min (by norm_num) (div_pos hη hden)
  have hθ_le_one : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hθ_mul : θ * ((n * n : ℕ) : ℝ) ≤ η := by
    have h1 : θ ≤ η / ((max 1 (n * n) : ℕ) : ℝ) := min_le_right _ _
    have hden : (0 : ℝ) < ((max 1 (n * n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (n * n))
    have h2 : ((n * n : ℕ) : ℝ) ≤ ((max 1 (n * n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_right 1 (n * n)
    calc θ * ((n * n : ℕ) : ℝ)
        ≤ (η / ((max 1 (n * n) : ℕ) : ℝ)) * ((max 1 (n * n) : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (div_pos hη hden).le
      _ = η := div_mul_cancel₀ η hden.ne'
  set s : ℝ := (1 + θ) / 2
  have hs : (1 / 2 : ℝ) < s := by unfold s; linarith
  have hI_lt : ∫⁻ X : LC n, ENNReal.ofReal ((modCharR n (tri (lGL X))) ^ s) ∂volume < ⊤ :=
    lintegral_modCharR_tri_lGL_rpow_lt_top n hs
  set C_enn : ℝ≥0∞ := c * ∫⁻ X : LC n, ENNReal.ofReal ((modCharR n (tri (lGL X))) ^ s) ∂volume
  have hC_lt : C_enn < ⊤ := ENNReal.mul_lt_top hc_top.lt_top hI_lt
  set C : ℝ := C_enn.toReal + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun a ha hant => ?_⟩
  let f : GL (Fin n) ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.sqrt (modCharR n (tri (x * aGL a))) * Real.sqrt (modCharR n (tri x)))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp
      ((continuous_sqrt_modCharR_tri.comp (continuous_id.mul continuous_const)).mul
        continuous_sqrt_modCharR_tri).measurable
  have hfb : ∀ b ∈ Bsub n, ∀ x, f (b * x) = ENNReal.ofReal (modCharR n b) * f x := by
    intro b hb x
    simp only [f]
    rw [mul_assoc, tri_mul_B hb, tri_mul_B hb, modCharR_mul hb (tri_mem _),
      modCharR_mul hb (tri_mem _), Real.sqrt_mul (modCharR_pos hb).le,
      Real.sqrt_mul (modCharR_pos hb).le]
    have hsq : Real.sqrt (modCharR n b) * Real.sqrt (modCharR n b) = modCharR n b :=
      Real.mul_self_sqrt (modCharR_pos hb).le
    rw [show Real.sqrt (modCharR n b) * Real.sqrt (modCharR n (tri (x * aGL a))) *
          (Real.sqrt (modCharR n b) * Real.sqrt (modCharR n (tri x))) =
        modCharR n b * (Real.sqrt (modCharR n (tri (x * aGL a))) * Real.sqrt (modCharR n (tri x))) by
          calc _ = (Real.sqrt (modCharR n b) * Real.sqrt (modCharR n b)) *
                (Real.sqrt (modCharR n (tri (x * aGL a))) * Real.sqrt (modCharR n (tri x))) := by ring
            _ = _ := by rw [hsq],
      ENNReal.ofReal_mul (modCharR_pos hb).le]
  have hfs : ∀ sd : SignDiag n, ∀ x, f (signGL sd * x) = f x := by
    intro sd x
    simp only [f, mul_assoc, modCharR_tri_signGL]
  have hXi_enn : ENNReal.ofReal (XiR n (aGL a)) =
      ∫⁻ k : Ksub n, ENNReal.ofReal (Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * aGL a)))) ∂haarK n := by
    have hint : Integrable (fun k : Ksub n =>
        Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * aGL a)))) (haarK n) :=
      (continuous_sqrt_modCharR_tri.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [XiR, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
  have hXi_K : ∫⁻ k : Ksub n, f k ∂haarK n =
      ∫⁻ k : Ksub n, ENNReal.ofReal (Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * aGL a)))) ∂haarK n := by
    refine lintegral_congr fun k => ?_
    simp only [f, tri_K k.2, modCharR_one, Real.sqrt_one, mul_one]
  have hXi_eq : ENNReal.ofReal (XiR n (aGL a)) = c * ∫⁻ X : LC n, f (lGL X) ∂volume := by
    rw [hXi_enn, ← hXi_K]
    exact hKN f hf_meas hfb hfs
  have hdet_conj : LinearMap.det (conjL a) ≠ 0 := by
    rw [det_conjL ha]
    exact inv_ne_zero (deltaB_pos ha).ne'
  have hchg : ∫⁻ X : LC n, f (lGL X) ∂volume =
      ENNReal.ofReal ((deltaB a)⁻¹) * ∫⁻ Y : LC n, f (lGL (conjL a Y)) ∂volume := by
    have hmap := map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (LC n)) hdet_conj
    have hl := lintegral_map (hf_meas.comp continuous_lGL.measurable)
      (conjL a).continuous_of_finiteDimensional.measurable (μ := (volume : Measure (LC n)))
    rw [hmap, lintegral_smul_measure, smul_eq_mul, det_conjL ha, inv_inv,
      abs_of_pos (deltaB_pos ha)] at hl
    have h1 := congrArg (ENNReal.ofReal (deltaB a)⁻¹ * ·) hl.symm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (deltaB_pos ha).le),
      inv_mul_cancel₀ (deltaB_pos ha).ne', ENNReal.ofReal_one, one_mul] at h1
    exact h1.symm
  have hpt : ∀ Y : LC n,
      f (lGL (conjL a Y)) ≤
        ENNReal.ofReal ((deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2)) *
          ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) := by
    intro Y
    simp only [f]
    have hmul_a : lGL (conjL a Y) * aGL a = aGL a * lGL Y := by
      rw [lGL_conjL ha Y]
      group
    rw [hmul_a, tri_mul_B (aGL_mem_Bsub ha), modCharR_mul (aGL_mem_Bsub ha) (tri_mem _),
      modCharR_aGL ha, Real.sqrt_mul (deltaB_pos ha).le]
    have hb1 : modCharR n (tri (lGL (conjL a Y))) ≤ 1 := modCharR_tri_lGL_le_one _
    have hb2 : modCharR n (tri (lGL (conjL a Y))) ≤
        (deltaB a) ^ (n * n) * modCharR n (tri (lGL Y)) := modCharR_tri_conjL_le ha hant Y
    have hpos_m : 0 < modCharR n (tri (lGL (conjL a Y))) := modCharR_pos (tri_mem _)
    have hpos_y : 0 < modCharR n (tri (lGL Y)) := modCharR_pos (tri_mem _)
    have hpos_d : 0 < deltaB a := deltaB_pos ha
    have hinterp : modCharR n (tri (lGL (conjL a Y))) ≤
        ((deltaB a) ^ (n * n) * modCharR n (tri (lGL Y))) ^ θ := by
      calc modCharR n (tri (lGL (conjL a Y)))
          = (modCharR n (tri (lGL (conjL a Y)))) ^ (1 - θ) *
              (modCharR n (tri (lGL (conjL a Y)))) ^ θ := by
            rw [← Real.rpow_add hpos_m, sub_add_cancel, Real.rpow_one]
        _ ≤ 1 ^ (1 - θ) * ((deltaB a) ^ (n * n) * modCharR n (tri (lGL Y))) ^ θ := by
            refine mul_le_mul (Real.rpow_le_rpow hpos_m.le hb1 (by linarith))
              (Real.rpow_le_rpow hpos_m.le hb2 hθ_pos.le) (Real.rpow_nonneg hpos_m.le _)
              (by simp)
        _ = ((deltaB a) ^ (n * n) * modCharR n (tri (lGL Y))) ^ θ := by
            rw [Real.one_rpow, one_mul]
    have hsqrt_le : Real.sqrt (modCharR n (tri (lGL (conjL a Y)))) ≤
        (deltaB a) ^ (θ * ((n * n : ℕ) : ℝ) / 2) * (modCharR n (tri (lGL Y))) ^ (θ / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc (modCharR n (tri (lGL (conjL a Y)))) ^ (1 / 2 : ℝ)
          ≤ (((deltaB a) ^ (n * n) * modCharR n (tri (lGL Y))) ^ θ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hpos_m.le hinterp (by norm_num)
        _ = ((deltaB a) ^ (n * n)) ^ (θ / 2) * (modCharR n (tri (lGL Y))) ^ (θ / 2) := by
            rw [← Real.rpow_mul (mul_nonneg (pow_nonneg hpos_d.le _) hpos_y.le),
              Real.mul_rpow (pow_nonneg hpos_d.le _) hpos_y.le, mul_one_div]
        _ = (deltaB a) ^ (θ * ((n * n : ℕ) : ℝ) / 2) * (modCharR n (tri (lGL Y))) ^ (θ / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_d.le]
            congr 2; ring
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos_d.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt (deltaB a) * Real.sqrt (modCharR n (tri (lGL Y))) *
          Real.sqrt (modCharR n (tri (lGL (conjL a Y))))
        ≤ Real.sqrt (deltaB a) * Real.sqrt (modCharR n (tri (lGL Y))) *
          ((deltaB a) ^ (θ * ((n * n : ℕ) : ℝ) / 2) * (modCharR n (tri (lGL Y))) ^ (θ / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = ((deltaB a) ^ (1 / 2 : ℝ) * (deltaB a) ^ (θ * ((n * n : ℕ) : ℝ) / 2)) *
          ((modCharR n (tri (lGL Y))) ^ (1 / 2 : ℝ) * (modCharR n (tri (lGL Y))) ^ (θ / 2)) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
      _ = (deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2) * (modCharR n (tri (lGL Y))) ^ s := by
          rw [← Real.rpow_add hpos_d, ← Real.rpow_add hpos_y]
          congr 2 <;> [ring; (unfold s; ring)]
  have hXi_bound_enn : ENNReal.ofReal (XiR n (aGL a)) ≤
      C_enn * ENNReal.ofReal ((deltaB a) ^ (-(1 - η) / 2)) := by
    have h1 : ∫⁻ Y : LC n, f (lGL (conjL a Y)) ∂volume ≤
        ENNReal.ofReal ((deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2)) *
          ∫⁻ Y : LC n, ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) ∂volume := by
      calc ∫⁻ Y : LC n, f (lGL (conjL a Y)) ∂volume
          ≤ ∫⁻ Y : LC n, ENNReal.ofReal ((deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2)) *
              ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) ∂volume := lintegral_mono hpt
        _ = _ := lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              ((continuous_modCharR_tri.comp continuous_lGL).measurable.pow_const s))
    have hpow_comb : ENNReal.ofReal (deltaB a)⁻¹ *
        ENNReal.ofReal ((deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2)) ≤
        ENNReal.ofReal ((deltaB a) ^ (-(1 - η) / 2)) := by
      have hpos_d : 0 < deltaB a := deltaB_pos ha
      have hge1 : 1 ≤ deltaB a := deltaB_ge_one_of_antitone ha hant
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_d.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos_d]
      refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
      linarith
    calc ENNReal.ofReal (XiR n (aGL a))
        = c * (ENNReal.ofReal (deltaB a)⁻¹ * ∫⁻ Y : LC n, f (lGL (conjL a Y)) ∂volume) := by
            rw [hXi_eq, hchg]
      _ ≤ c * (ENNReal.ofReal (deltaB a)⁻¹ *
            (ENNReal.ofReal ((deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2)) *
              ∫⁻ Y : LC n, ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) ∂volume)) := by
            gcongr
      _ = (c * ∫⁻ Y : LC n, ENNReal.ofReal ((modCharR n (tri (lGL Y))) ^ s) ∂volume) *
            (ENNReal.ofReal (deltaB a)⁻¹ *
              ENNReal.ofReal ((deltaB a) ^ ((1 + θ * ((n * n : ℕ) : ℝ)) / 2))) := by ring
      _ ≤ C_enn * ENNReal.ofReal ((deltaB a) ^ (-(1 - η) / 2)) := by
            gcongr
  have hRHS_ne_top : C_enn * ENNReal.ofReal ((deltaB a) ^ (-(1 - η) / 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC_lt.ne ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hRHS_ne_top hXi_bound_enn
  rw [ENNReal.toReal_ofReal (XiR_pos _).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (deltaB_pos ha).le _)] at hreal
  calc XiR n (aGL a) ≤ C_enn.toReal * (deltaB a) ^ (-(1 - η) / 2) := hreal
    _ ≤ C * (deltaB a) ^ (-(1 - η) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (deltaB_pos ha).le _)
        linarith

theorem setLIntegral_image_le_lintegral_abs_det_fderiv_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → E} {f' : E → E →L[ℝ] E} {s : Set E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in f '' s, g y ∂μ ≤ ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ := by
  classical
  have hf_cont : ContinuousOn f s := fun x hx => (hf' x hx).continuousWithinAt
  set u : E → E := s.piecewise f 0
  have hu_meas : Measurable u := hf_cont.measurable_piecewise continuous_zero.continuousOn hs
  have hu_eq : EqOn u f s := s.piecewise_eqOn f 0
  have hu' : ∀ x ∈ s, HasFDerivWithinAt u (f' x) s x := fun x hx =>
    (hf' x hx).congr (fun y hy => hu_eq hy) (hu_eq hx)
  set ν : Measure E := (μ.restrict s).withDensity (fun x => ENNReal.ofReal |(f' x).det|)
  have hmeas_le : μ.restrict (u '' s) ≤ ν.map u := by
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.map_apply hu_meas hB]
    have hset : B ∩ u '' s = u '' (s ∩ u ⁻¹' B) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨hyB, x, hxs, rfl⟩
        exact ⟨x, ⟨hxs, hyB⟩, rfl⟩
      · rintro ⟨x, ⟨hxs, hxB⟩, rfl⟩
        exact ⟨hxB, x, hxs, rfl⟩
    rw [hset]
    have hle := addHaar_image_le_lintegral_abs_det_fderiv μ (hs.inter (hu_meas hB))
      (fun x hx => (hu' x hx.1).mono inter_subset_left)
    refine hle.trans_eq ?_
    rw [withDensity_apply _ (hu_meas hB), Measure.restrict_restrict (hu_meas hB), Set.inter_comm]
  calc ∫⁻ y in f '' s, g y ∂μ
      = ∫⁻ y in u '' s, g y ∂μ := by rw [hu_eq.image_eq]
    _ ≤ ∫⁻ y, g y ∂(ν.map u) := lintegral_mono' hmeas_le le_rfl
    _ = ∫⁻ x, g (u x) ∂ν := lintegral_map hg hu_meas
    _ = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (u x) ∂μ :=
        lintegral_withDensity_eq_lintegral_mul₀
          (aemeasurable_ofReal_abs_det_fderivWithin μ hs hu') (hg.comp hu_meas).aemeasurable
    _ = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ :=
        setLIntegral_congr_fun hs fun x hx => by rw [hu_eq hx]

def symMat (S : TC n) : Mat n := fun i j =>
  if h : i ≤ j then S (TIdx.mk i j h) else S (TIdx.mk j i (le_of_not_ge h))

theorem symMat_transpose (S : TC n) : (symMat S)ᵀ = symMat S := by
  ext i j
  simp only [Matrix.transpose_apply, symMat]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_right (not_le.mpr h), dite_eq_left h.le]
  · rw [dite_eq_left le_rfl]
  · rw [dite_eq_left h.le, dite_eq_right (not_le.mpr h)]

theorem symMat_isHermitian (S : TC n) : (symMat S).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symMat_transpose S

theorem tco_symMat (S : TC n) : tco (symMat S) = S := by
  funext p
  simp only [tco, symMat, dite_eq_left p.row_le, TIdx.mk_row_col]

theorem symMat_tco {M : Mat n} (hM : Mᵀ = M) : symMat (tco M) = M := by
  ext i j
  simp only [symMat, tco]
  split_ifs with h
  · rfl
  · exact congrFun (congrFun hM i) j

theorem continuous_symMat : Continuous (symMat (n := n)) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i ≤ j
  · simp only [symMat, dite_eq_left h]
    exact continuous_apply _
  · simp only [symMat, dite_eq_right h]
    exact continuous_apply _

def symMatL (n : ℕ) : TC n →ₗ[ℝ] Mat n where
  toFun := symMat
  map_add' S₁ S₂ := by
    ext i j
    simp only [symMat, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c S := by
    ext i j
    simp only [symMat, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

def PDSet (n : ℕ) : Set (TC n) := {S : TC n | (symMat S).PosDef}

theorem isOpen_PDSet : IsOpen (PDSet n) := by
  by_cases hn : n = 0
  · subst hn
    have h : PDSet 0 = Set.univ := by
      ext S
      simp only [PDSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (symMat_isHermitian S) fun v hv => ?_
      exact absurd (Subsingleton.elim v 0) hv
    rw [h]
    exact isOpen_univ
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [Metric.isOpen_iff]
    intro S₀ hS₀
    let sph : Set (Fin n → ℝ) := {v : Fin n → ℝ | ∑ i : Fin n, v i ^ 2 = 1}
    have hsph_closed : IsClosed sph :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    have hsph_sub : sph ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : v i ^ 2 ≤ 1 := by
        calc v i ^ 2 ≤ ∑ j : Fin n, v j ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          _ = 1 := hv
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (v i), abs_nonneg (v i)]
    have hsph_compact : IsCompact sph :=
      (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hsph_closed hsph_sub
    have hsph_ne : sph.Nonempty := by
      refine ⟨Pi.single ⟨0, hnpos⟩ (1 : ℝ), ?_⟩
      simp only [sph, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single ⟨0, hnpos⟩]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    let q0 : (Fin n → ℝ) → ℝ := fun v => star v ⬝ᵥ (symMat S₀ *ᵥ v)
    have hq0_cont : Continuous q0 := by
      unfold q0
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hsph_compact.exists_isMinOn hsph_ne hq0_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : ∑ i : Fin n, v₀ i ^ 2 = 1 := hv₀_mem
      rw [h0] at h1
      simp at h1
    have hm_pos : 0 < q0 v₀ := hS₀.dotProduct_mulVec_pos hv₀_ne
    set r : ℝ := q0 v₀ / (2 * ((n : ℝ) * (n : ℝ)))
    have hr_pos : 0 < r := div_pos hm_pos (by positivity)
    refine ⟨r, hr_pos, fun S hS => ?_⟩
    have hdist : ∀ i j : Fin n, |symMat S i j - symMat S₀ i j| < r := by
      intro i j
      rw [Metric.mem_ball, dist_eq_norm] at hS
      simp only [symMat]
      split_ifs with h
      · have hle := norm_le_pi_norm (S - S₀) (TIdx.mk i j h)
        rw [Pi.sub_apply, Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hS
      · have hle := norm_le_pi_norm (S - S₀) (TIdx.mk j i (le_of_not_ge h))
        rw [Pi.sub_apply, Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hS
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symMat_isHermitian S) fun v hv => ?_
    set norm2 : ℝ := ∑ i : Fin n, v i ^ 2
    have hnorm2_pos : 0 < norm2 := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    set c : ℝ := Real.sqrt norm2
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hnorm2_pos
    let w : Fin n → ℝ := fun i => v i / c
    have hw_mem : w ∈ sph := by
      simp only [sph, Set.mem_ofPred_eq, w, div_pow, ← Finset.sum_div]
      change norm2 / (Real.sqrt norm2) ^ 2 = 1
      rw [Real.sq_sqrt hnorm2_pos.le]
      exact div_self hnorm2_pos.ne'
    have hw_abs : ∀ i : Fin n, |w i| ≤ 1 := by
      intro i
      have h1 := hsph_sub hw_mem
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at h1
      simpa [Real.norm_eq_abs] using h1 i
    have hqw : 0 < star w ⬝ᵥ (symMat S *ᵥ w) := by
      have hdiff : |star w ⬝ᵥ (symMat S *ᵥ w) - q0 w| ≤ ((n : ℝ) * (n : ℝ)) * r := by
        have hsum : star w ⬝ᵥ (symMat S *ᵥ w) - q0 w =
            ∑ i : Fin n, ∑ j : Fin n, w i * (symMat S i j - symMat S₀ i j) * w j := by
          simp only [q0, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hsum]
        calc |∑ i : Fin n, ∑ j : Fin n, w i * (symMat S i j - symMat S₀ i j) * w j|
            ≤ ∑ i : Fin n, |∑ j : Fin n, w i * (symMat S i j - symMat S₀ i j) * w j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |w i * (symMat S i j - symMat S₀ i j) * w j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, r := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have h1 : |w i| * |symMat S i j - symMat S₀ i j| ≤ 1 * r :=
                mul_le_mul (hw_abs i) (hdist i j).le (abs_nonneg _) zero_le_one
              calc |w i| * |symMat S i j - symMat S₀ i j| * |w j|
                  ≤ (1 * r) * 1 := mul_le_mul h1 (hw_abs j) (abs_nonneg _) (by positivity)
                _ = r := by ring
          _ = ((n : ℝ) * (n : ℝ)) * r := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hmin_w : q0 v₀ ≤ q0 w := hv₀_min hw_mem
      have hhalf : ((n : ℝ) * (n : ℝ)) * r = q0 v₀ / 2 := by
        unfold r
        have hn_ne : ((n : ℝ) * (n : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [abs_le] at hdiff
      linarith
    have hscale : star v ⬝ᵥ (symMat S *ᵥ v) = c ^ 2 * (star w ⬝ᵥ (symMat S *ᵥ w)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [hscale]
    exact mul_pos (sq_pos_of_pos hc_pos) hqw

theorem measurableSet_PDSet : MeasurableSet (PDSet n) := isOpen_PDSet.measurableSet

def symCongL (M : Mat n) : TC n →ₗ[ℝ] TC n where
  toFun S := tco (M * symMat S * Mᵀ)
  map_add' S₁ S₂ := by
    funext p
    simp only [tco, Pi.add_apply, show symMat (S₁ + S₂) = symMat S₁ + symMat S₂ from
      (symMatL n).map_add S₁ S₂, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c S := by
    funext p
    simp only [tco, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      show symMat (c • S) = c • symMat S from (symMatL n).map_smul c S,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]

theorem symCongL_apply (M : Mat n) (S : TC n) : symCongL M S = tco (M * symMat S * Mᵀ) := rfl

theorem symCongL_mul (A B : Mat n) : symCongL (A * B) = (symCongL A).comp (symCongL B) := by
  apply LinearMap.ext
  intro S
  funext p
  simp only [LinearMap.comp_apply, symCongL_apply]
  have hsym : (B * symMat S * Bᵀ)ᵀ = B * symMat S * Bᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symMat_transpose,
      Matrix.mul_assoc]
  rw [symMat_tco hsym, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem symCongL_one : symCongL (1 : Mat n) = LinearMap.id := by
  apply LinearMap.ext
  intro S
  funext p
  simp only [LinearMap.id_apply, symCongL_apply, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, tco_symMat]

theorem symMat_single (q : TIdx n) (k l : Fin n) :
    symMat (Pi.single q (1 : ℝ)) k l =
      if (k = q.row ∧ l = q.col) ∨ (k = q.col ∧ l = q.row) then 1 else 0 := by
  simp only [symMat]
  by_cases hkl : k ≤ l
  · rw [dite_eq_left hkl, Pi.single_apply]
    by_cases heq : TIdx.mk k l hkl = q
    · have h1 : k = q.row ∧ l = q.col :=
        ⟨by simpa using congrArg TIdx.row heq, by simpa using congrArg TIdx.col heq⟩
      rw [ite_eq_left heq, ite_eq_left (Or.inl h1)]
    · rw [ite_eq_right heq, ite_eq_right]
      rintro (⟨rfl, rfl⟩ | ⟨hk, hl⟩)
      · exact heq (TIdx.mk_row_col q)
      · have hle : q.col ≤ q.row := hk ▸ hl ▸ hkl
        have hrc : q.row = q.col := le_antisymm q.row_le hle
        subst hk; subst hl
        apply heq
        apply Subtype.ext; apply ofLex.injective
        exact Prod.ext hrc hrc.symm
  · rw [dite_eq_right hkl, Pi.single_apply]
    have hlt : l < k := not_le.mp hkl
    by_cases heq : TIdx.mk l k hlt.le = q
    · have h1 : k = q.col ∧ l = q.row :=
        ⟨by simpa using congrArg TIdx.col heq, by simpa using congrArg TIdx.row heq⟩
      rw [ite_eq_left heq, ite_eq_left (Or.inr h1)]
    · rw [ite_eq_right heq, ite_eq_right]
      rintro (⟨hk, hl⟩ | ⟨rfl, rfl⟩)
      · have : q.row ≤ q.col := q.row_le
        rw [← hk, ← hl] at this
        exact hkl this
      · exact heq (TIdx.mk_row_col q)

theorem det_symCongL_upper {M : Mat n} (hM : M.IsUpperTriangular) :
    LinearMap.det (symCongL M) = M.det ^ (n + 1) := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular]
  · have hdiag : ∀ p : TIdx n,
        LinearMap.toMatrix' (symCongL M) p p = M p.row p.row * M p.col p.col := by
      intro p
      rw [LinearMap.toMatrix'_apply, symCongL_apply, tco]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, symMat_single]
      have hterm : ∀ k l : Fin n,
          M p.row k * (if (k = p.row ∧ l = p.col) ∨ (k = p.col ∧ l = p.row) then (1 : ℝ) else 0) * M p.col l =
          if k = p.row ∧ l = p.col then M p.row p.row * M p.col p.col else 0 := by
        intro k l
        by_cases h1 : k = p.row ∧ l = p.col
        · obtain ⟨rfl, rfl⟩ := h1
          simp
        · rw [ite_eq_right h1]
          by_cases h2 : k = p.col ∧ l = p.row
          · obtain ⟨rfl, rfl⟩ := h2
            have hne : p.row ≠ p.col := fun he => h1 ⟨he.symm, he⟩
            have hlt : p.row < p.col := lt_of_le_of_ne p.row_le hne
            have h0 : M p.col p.row = 0 := hM hlt
            rw [h0, mul_zero]
          · simp [h1, h2]
      calc ∑ l : Fin n, (∑ k : Fin n, M p.row k *
              (if (k = p.row ∧ l = p.col) ∨ (k = p.col ∧ l = p.row) then (1 : ℝ) else 0)) * M p.col l
          = ∑ l : Fin n, ∑ k : Fin n, M p.row k *
              (if (k = p.row ∧ l = p.col) ∨ (k = p.col ∧ l = p.row) then (1 : ℝ) else 0) * M p.col l := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ = ∑ l : Fin n, ∑ k : Fin n, if k = p.row ∧ l = p.col then M p.row p.row * M p.col p.col else 0 := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => hterm k l
        _ = M p.row p.row * M p.col p.col := by
            rw [Finset.sum_eq_single p.col]
            · rw [Finset.sum_eq_single p.row]
              · simp
              · intro k _ hk; simp [hk]
              · simp
            · intro l _ hl
              refine Finset.sum_eq_zero fun k _ => ?_
              simp [hl]
            · simp
    simp_rw [hdiag, Finset.prod_mul_distrib]
    rw [Matrix.det_of_isUpperTriangular hM, ← Finset.prod_pow]
    have hrow : ∏ p : TIdx n, M p.row p.row = ∏ i : Fin n, (M i i) ^ (n - i.val) := by
      have h1 : ∀ p : TIdx n, M p.row p.row = ∏ i : Fin n, if p.row = i then M i i else 1 := fun p => by
        rw [Finset.prod_ite_eq Finset.univ p.row (fun i => M i i), ite_eq_left (Finset.mem_univ _)]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      let e : Fin (n - i.val) ≃ {p : TIdx n // p ∈ Finset.univ.filter fun p : TIdx n => p.row = i} :=
        { toFun := fun k => ⟨TIdx.mk i ⟨i.val + k.val, by omega⟩ (by simp [Fin.le_def]), by simp⟩
          invFun := fun p => ⟨p.1.col.val - i.val, by
            have hc := p.1.col.isLt
            have hri : p.1.row.val = i.val := congrArg Fin.val (Finset.mem_filter.mp p.2).2
            have hle : p.1.row.val ≤ p.1.col.val := p.1.row_le
            omega⟩
          left_inv := fun k => by ext; simp
          right_inv := fun p => by
            apply Subtype.ext; apply Subtype.ext; apply ofLex.injective
            have hri := (Finset.mem_filter.mp p.2).2
            have hri_val : p.1.row.val = i.val := congrArg Fin.val hri
            have hle : p.1.row.val ≤ p.1.col.val := p.1.row_le
            exact Prod.ext (Fin.ext (by
              change i.val + (p.1.col.val - i.val) = p.1.col.val
              omega)) hri.symm }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    have hcol : ∏ p : TIdx n, M p.col p.col = ∏ i : Fin n, (M i i) ^ (i.val + 1) := by
      have h1 : ∀ p : TIdx n, M p.col p.col = ∏ i : Fin n, if p.col = i then M i i else 1 := fun p => by
        rw [Finset.prod_ite_eq Finset.univ p.col (fun i => M i i), ite_eq_left (Finset.mem_univ _)]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      let e : Fin (i.val + 1) ≃ {p : TIdx n // p ∈ Finset.univ.filter fun p : TIdx n => p.col = i} :=
        { toFun := fun k => ⟨TIdx.mk ⟨k.val, by omega⟩ i (by simp [Fin.le_def]; omega), by simp⟩
          invFun := fun p => ⟨p.1.row.val, by
            have hci : p.1.col.val = i.val := congrArg Fin.val (Finset.mem_filter.mp p.2).2
            have hle : p.1.row.val ≤ p.1.col.val := p.1.row_le
            omega⟩
          left_inv := fun k => by ext; simp
          right_inv := fun p => by
            apply Subtype.ext; apply Subtype.ext; apply ofLex.injective
            have hci := (Finset.mem_filter.mp p.2).2
            exact Prod.ext hci.symm (Fin.ext rfl) }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    rw [hrow, hcol, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    have := i.isLt
    omega
  · intro p q hqp
    change q < p at hqp
    rw [LinearMap.toMatrix'_apply, symCongL_apply, tco]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, symMat_single]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases TIdx.lt_iff.mp hqp with hclt | ⟨hceq, hrlt⟩
        · have h0 : M p.col q.col = 0 := hM hclt
          rw [h0, mul_zero]
        · have h0 : M p.row q.row = 0 := hM hrlt
          rw [h0, zero_mul, zero_mul]
      · rcases TIdx.lt_iff.mp hqp with hclt | ⟨hceq, hrlt⟩
        · have hlt : q.row < p.col := lt_of_le_of_lt q.row_le hclt
          have h0 : M p.col q.row = 0 := hM hlt
          rw [h0, mul_zero]
        · have hle : q.row < q.col := by rw [hceq]; exact lt_of_lt_of_le hrlt p.row_le
          have hlt : q.row < p.col := hceq ▸ hle
          have h0 : M p.col q.row = 0 := hM hlt
          rw [h0, mul_zero]
    · simp

theorem abs_det_symCongL_orth {Q : Mat n} (hQ : Qᵀ * Q = 1) :
    |LinearMap.det (symCongL Q)| = 1 := by
  let w : TIdx n → ℝ := fun p => if p.row = p.col then 1 else Real.sqrt 2
  have hw_pos : ∀ p : TIdx n, 0 < w p := fun p => by
    dsimp only [w]
    split_ifs
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (by norm_num)
  let W : TC n →ₗ[ℝ] TC n :=
    { toFun := fun S p => w p * S p
      map_add' := fun S₁ S₂ => by funext p; simp [mul_add]
      map_smul' := fun c S => by funext p; simp; ring }
  let Winv : TC n →ₗ[ℝ] TC n :=
    { toFun := fun S p => (w p)⁻¹ * S p
      map_add' := fun S₁ S₂ => by funext p; simp [mul_add]
      map_smul' := fun c S => by funext p; simp; ring }
  have hWW : W.comp Winv = LinearMap.id := by
    ext S p
    simp [W, Winv, ← mul_assoc, mul_inv_cancel₀ (hw_pos p).ne']
  have hW_dot : ∀ S₁ S₂ : TC n,
      (W S₁) ⬝ᵥ (W S₂) = (symMat S₁ * symMat S₂).trace := by
    intro S₁ S₂
    rw [Matrix.trace]
    simp only [dotProduct, W, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diag_apply, Matrix.mul_apply]
    have hsplit : ∀ i j : Fin n,
        symMat S₁ i j * symMat S₂ j i =
        (if h : i = j then S₁ (TIdx.dg i) * S₂ (TIdx.dg i) else 0) +
        (if h : i < j then S₁ (TIdx.mk i j h.le) * S₂ (TIdx.mk i j h.le) else 0) +
        (if h : j < i then S₁ (TIdx.mk j i h.le) * S₂ (TIdx.mk j i h.le) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp only [h, h.ne, not_lt.mpr h.le, dite_true, dite_false, zero_add, add_zero, symMat,
          dite_eq_left h.le, dite_eq_right (not_le.mpr h)]
      · simp only [lt_irrefl, dite_true, dite_false, add_zero, symMat, dite_eq_left le_rfl, TIdx.dg]
      · simp only [h, h.ne', not_lt.mpr h.le, dite_true, dite_false, zero_add, symMat,
          dite_eq_right (not_le.mpr h), dite_eq_left h.le]
    have hsum_mat : ∑ i : Fin n, ∑ j : Fin n, symMat S₁ i j * symMat S₂ j i =
        (∑ i : Fin n, S₁ (TIdx.dg i) * S₂ (TIdx.dg i)) +
        2 * ∑ p ∈ Finset.univ.filter (fun p : TIdx n => p.row < p.col), S₁ p * S₂ p := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, symMat S₁ i j * symMat S₂ j i =
          (∑ i : Fin n, ∑ j : Fin n, if h : i = j then S₁ (TIdx.dg i) * S₂ (TIdx.dg i) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if h : i < j then S₁ (TIdx.mk i j h.le) * S₂ (TIdx.mk i j h.le) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if h : j < i then S₁ (TIdx.mk j i h.le) * S₂ (TIdx.mk j i h.le) else 0) := by
        calc ∑ i : Fin n, ∑ j : Fin n, symMat S₁ i j * symMat S₂ j i
            = ∑ i : Fin n, ∑ j : Fin n,
                ((if h : i = j then S₁ (TIdx.dg i) * S₂ (TIdx.dg i) else 0) +
                (if h : i < j then S₁ (TIdx.mk i j h.le) * S₂ (TIdx.mk i j h.le) else 0) +
                (if h : j < i then S₁ (TIdx.mk j i h.le) * S₂ (TIdx.mk j i h.le) else 0)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
          _ = _ := by
              simp_rw [Finset.sum_add_distrib]
      rw [h1]
      have hd : ∑ i : Fin n, ∑ j : Fin n, (if h : i = j then S₁ (TIdx.dg i) * S₂ (TIdx.dg i) else 0) =
          ∑ i : Fin n, S₁ (TIdx.dg i) * S₂ (TIdx.dg i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      have hlt_eq : ∑ i : Fin n, ∑ j : Fin n,
            (if h : i < j then S₁ (TIdx.mk i j h.le) * S₂ (TIdx.mk i j h.le) else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : TIdx n => p.row < p.col), S₁ p * S₂ p := by
        rw [← Finset.sum_product', Finset.univ_product_univ]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
          (fun x => x.1 < x.2)]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => ¬ x.1 < x.2),
            (if h : x.1 < x.2 then S₁ (TIdx.mk x.1 x.2 h.le) * S₂ (TIdx.mk x.1 x.2 h.le) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        rw [hz, add_zero]
        rw [← Finset.sum_attach (Finset.univ.filter (fun x : Fin n × Fin n => x.1 < x.2)),
          ← Finset.sum_attach (Finset.univ.filter (fun p : TIdx n => p.row < p.col))]
        let e : {x : Fin n × Fin n // x ∈ Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2} ≃
            {p : TIdx n // p ∈ Finset.univ.filter fun p : TIdx n => p.row < p.col} :=
          { toFun := fun x => ⟨TIdx.mk x.1.1 x.1.2 (Finset.mem_filter.mp x.2).2.le,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
            invFun := fun p => ⟨(p.1.row, p.1.col),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.2).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun x => by
          simp only [dite_eq_left (Finset.mem_filter.mp x.2).2]
          rfl
      have hgt_eq : ∑ i : Fin n, ∑ j : Fin n,
            (if h : j < i then S₁ (TIdx.mk j i h.le) * S₂ (TIdx.mk j i h.le) else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : TIdx n => p.row < p.col), S₁ p * S₂ p := by
        rw [Finset.sum_comm]
        exact hlt_eq
      rw [hd, hlt_eq, hgt_eq]
      ring
    rw [hsum_mat]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (TIdx n))
      (fun p => p.row = p.col)]
    congr 1
    · rw [← Finset.sum_attach]
      let e : {p : TIdx n // p ∈ Finset.univ.filter fun p : TIdx n => p.row = p.col} ≃ Fin n :=
        { toFun := fun p => p.1.row
          invFun := fun i => ⟨TIdx.dg i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun p => by
            apply Subtype.ext; apply Subtype.ext; apply ofLex.injective
            exact Prod.ext (Finset.mem_filter.mp p.2).2 rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ fun p => ?_
      have heq := (Finset.mem_filter.mp p.2).2
      have hdg : p.1 = TIdx.dg p.1.row := by
        apply Subtype.ext; apply ofLex.injective
        exact Prod.ext heq.symm rfl
      simp only [w, ite_eq_left heq, one_mul]
      change S₁ p.1 * S₂ p.1 = S₁ (TIdx.dg p.1.row) * S₂ (TIdx.dg p.1.row)
      rw [← hdg]
    · have hflt : Finset.univ.filter (fun p : TIdx n => ¬ p.row = p.col) =
          Finset.univ.filter (fun p : TIdx n => p.row < p.col) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => lt_of_le_of_ne p.row_le h, ne_of_lt⟩
      rw [hflt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [w, ite_eq_right hlt.ne]
      calc Real.sqrt 2 * S₁ p * (Real.sqrt 2 * S₂ p)
          = (Real.sqrt 2 * Real.sqrt 2) * (S₁ p * S₂ p) := by ring
        _ = 2 * (S₁ p * S₂ p) := by rw [Real.mul_self_sqrt (by norm_num)]
  let O : TC n →ₗ[ℝ] TC n := (W.comp (symCongL Q)).comp Winv
  have hO_orth : (LinearMap.toMatrix' O)ᵀ * LinearMap.toMatrix' O = 1 := by
    have hdot : ∀ u v : TC n, (O u) ⬝ᵥ (O v) = u ⬝ᵥ v := by
      intro u v
      simp only [O, LinearMap.comp_apply]
      rw [hW_dot, symCongL_apply, symCongL_apply]
      have hs1 : (Q * symMat (Winv u) * Qᵀ)ᵀ = Q * symMat (Winv u) * Qᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symMat_transpose,
          Matrix.mul_assoc]
      have hs2 : (Q * symMat (Winv v) * Qᵀ)ᵀ = Q * symMat (Winv v) * Qᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symMat_transpose,
          Matrix.mul_assoc]
      rw [symMat_tco hs1, symMat_tco hs2]
      have htr : ((Q * symMat (Winv u) * Qᵀ) * (Q * symMat (Winv v) * Qᵀ)).trace =
          (symMat (Winv u) * symMat (Winv v)).trace := by
        calc ((Q * symMat (Winv u) * Qᵀ) * (Q * symMat (Winv v) * Qᵀ)).trace
            = (Q * (symMat (Winv u) * (Qᵀ * Q) * symMat (Winv v)) * Qᵀ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Q * (symMat (Winv u) * symMat (Winv v)) * Qᵀ).trace := by
              rw [hQ, Matrix.mul_one]
          _ = (Qᵀ * (Q * (symMat (Winv u) * symMat (Winv v)))).trace := Matrix.trace_mul_comm _ _
          _ = ((Qᵀ * Q) * (symMat (Winv u) * symMat (Winv v))).trace := by
              rw [Matrix.mul_assoc]
          _ = (symMat (Winv u) * symMat (Winv v)).trace := by rw [hQ, Matrix.one_mul]
      rw [htr, ← hW_dot]
      have hu : W (Winv u) = u := LinearMap.congr_fun hWW u
      have hv : W (Winv v) = v := LinearMap.congr_fun hWW v
      rw [hu, hv]
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := hdot (Pi.single p (1 : ℝ)) (Pi.single q (1 : ℝ))
    have hO_apply : ∀ (r : TIdx n) (k : TIdx n), O (Pi.single r (1 : ℝ)) k =
        LinearMap.toMatrix' O k r := fun r k => by
      rw [LinearMap.toMatrix'_apply]
    simp only [dotProduct, hO_apply] at h1
    simp_rw [Matrix.transpose_apply]
    rw [h1]
    rw [Finset.sum_eq_single p]
    · simp [Pi.single_apply]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp
  have hdetO_sq : (LinearMap.det O) ^ 2 = 1 := by
    have h := congrArg Matrix.det hO_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq, LinearMap.det_toMatrix'] at h
    exact h
  have hdetO : LinearMap.det O = LinearMap.det (symCongL Q) := by
    simp only [O, LinearMap.det_comp]
    have h1 : LinearMap.det W * LinearMap.det Winv = 1 := by
      rw [← LinearMap.det_comp, hWW, LinearMap.det_id]
    calc LinearMap.det W * LinearMap.det (symCongL Q) * LinearMap.det Winv
        = (LinearMap.det W * LinearMap.det Winv) * LinearMap.det (symCongL Q) := by ring
      _ = LinearMap.det (symCongL Q) := by rw [h1, one_mul]
  rw [hdetO] at hdetO_sq
  have hsq : |LinearMap.det (symCongL Q)| ^ 2 = 1 := by rw [sq_abs, hdetO_sq]
  nlinarith [abs_nonneg (LinearMap.det (symCongL Q))]

def gramTC (g : GL (Fin n) ℝ) : TC n := tco ((g : Mat n) * (g : Mat n)ᵀ)

theorem symMat_gramTC (g : GL (Fin n) ℝ) : symMat (gramTC g) = (g : Mat n) * (g : Mat n)ᵀ :=
  symMat_tco (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])

theorem gramTC_mem_PDSet (g : GL (Fin n) ℝ) : gramTC g ∈ PDSet n := by
  rw [PDSet, Set.mem_ofPred_eq, symMat_gramTC]
  exact posDef_mul_transpose_of_det_ne_zero (Matrix.isUnits_det_units g).ne_zero

theorem gramTC_mul_K (g : GL (Fin n) ℝ) {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) :
    gramTC (g * k) = gramTC g := by
  unfold gramTC
  rw [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (k : Mat n),
    mul_eq_one_comm.mp hk, Matrix.one_mul]

theorem gramTC_mul_left (g₀ g : GL (Fin n) ℝ) :
    gramTC (g₀ * g) = symCongL (g₀ : Mat n) (gramTC g) := by
  rw [symCongL_apply, symMat_gramTC]
  unfold gramTC
  rw [Units.val_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem continuous_gramTC : Continuous (gramTC (n := n)) := by
  have hval : Continuous fun g : GL (Fin n) ℝ => ((g : Mat n) : Fin n → Fin n → ℝ) :=
    Units.continuous_val
  have hEntry : ∀ i j : Fin n, Continuous fun g : GL (Fin n) ℝ => (g : Mat n) i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hval)
  refine continuous_pi fun p => ?_
  simp only [gramTC, tco, Matrix.mul_apply, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun k _ => (hEntry p.row k).mul (hEntry p.col k)

def psiB (b : Bsub n) : TC n := gramTC (b : GL (Fin n) ℝ)

theorem continuous_psiB : Continuous (psiB (n := n)) :=
  continuous_gramTC.comp continuous_subtype_val

theorem psiB_mul (b₀ b : Bsub n) : psiB (b₀ * b) = symCongL ((b₀ : GL (Fin n) ℝ) : Mat n) (psiB b) :=
  gramTC_mul_left b₀.1 b.1

theorem psiB_injective : Function.Injective (psiB (n := n)) := by
  intro b₁ b₂ h
  have hmat : ((b₁ : GL (Fin n) ℝ) : Mat n) * ((b₁ : GL (Fin n) ℝ) : Mat n)ᵀ =
      ((b₂ : GL (Fin n) ℝ) : Mat n) * ((b₂ : GL (Fin n) ℝ) : Mat n)ᵀ := by
    rw [← symMat_gramTC, ← symMat_gramTC]
    exact congrArg symMat h
  set x : GL (Fin n) ℝ := (b₂ : GL (Fin n) ℝ)⁻¹ * (b₁ : GL (Fin n) ℝ)
  have hxB : x ∈ Bsub n := (Bsub n).mul_mem ((Bsub n).inv_mem b₂.2) b₁.2
  have hxKT : (x : Mat n) * (x : Mat n)ᵀ = 1 := by
    have hb2_inv : (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n) * ((b₂ : GL (Fin n) ℝ) : Mat n) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hb2_invT : ((b₂ : GL (Fin n) ℝ) : Mat n)ᵀ * (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hb2_inv, Matrix.transpose_one]
    calc (x : Mat n) * (x : Mat n)ᵀ
        = (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n) *
            (((b₁ : GL (Fin n) ℝ) : Mat n) * ((b₁ : GL (Fin n) ℝ) : Mat n)ᵀ) *
            (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n)ᵀ := by
          simp only [x, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n) *
            (((b₂ : GL (Fin n) ℝ) : Mat n) * ((b₂ : GL (Fin n) ℝ) : Mat n)ᵀ) *
            (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n)ᵀ := by rw [hmat]
      _ = ((((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n) * ((b₂ : GL (Fin n) ℝ) : Mat n)) *
            (((b₂ : GL (Fin n) ℝ) : Mat n)ᵀ * (((b₂ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Mat n)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hb2_inv, hb2_invT, Matrix.one_mul]
  have hxK : x ∈ Ksub n := mul_eq_one_comm.mp hxKT
  have hx1 : x = 1 := eq_one_of_mem_B_K hxB hxK
  apply Subtype.ext
  exact (inv_mul_eq_one.mp hx1).symm

theorem range_psiB : Set.range (psiB (n := n)) = PDSet n := by
  ext S
  constructor
  · rintro ⟨b, rfl⟩
    exact gramTC_mem_PDSet b.1
  · intro hS
    have hPD : Selberg.Automorphic.Reduce.PD (symMat S) := by
      refine ⟨symMat_transpose S, fun v hv => ?_⟩
      have hpos := hS.dotProduct_mulVec_pos hv
      have hq : Selberg.Automorphic.Reduce.quad (symMat S) v = star v ⬝ᵥ (symMat S *ᵥ v) := by
        unfold Selberg.Automorphic.Reduce.quad
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hq]
      exact hpos
    obtain ⟨U, d, hU1, hU0, hd, hSeq⟩ := exists_udu_of_pd n (symMat S) hPD
    set M : Mat n := U * diagonal fun i => Real.sqrt (d i)
    have hUu : U.IsUpperTriangular := fun i j hij => hU0 i j hij
    have hMu : M.IsUpperTriangular := hUu.mul (blockTriangular_diagonal _)
    have hMdiag : ∀ i : Fin n, M i i = Real.sqrt (d i) := fun i => by
      simp only [M, Matrix.mul_diagonal, hU1 i, one_mul]
    have hMpos : ∀ i : Fin n, 0 < M i i := fun i => by
      rw [hMdiag i]
      exact Real.sqrt_pos.mpr (hd i)
    have hMdet : M.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hMu]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hMpos i).ne'
    let b : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero M hMdet
    have hb : b ∈ Bsub n := ⟨hMu, hMpos⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    unfold psiB gramTC
    have hMM : (b : Mat n) * (b : Mat n)ᵀ = symMat S := by
      change M * Mᵀ = symMat S
      rw [hSeq]
      simp only [M, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul_diagonal]
      congr 1
      ext i j
      simp only [Matrix.diagonal_apply]
      split_ifs
      · exact Real.mul_self_sqrt (hd i).le
      · rfl
    rw [hMM, tco_symMat]

theorem isCompact_preimage_psiB {K : Set (TC n)} (hK : IsCompact K) (hK_sub : K ⊆ PDSet n) :
    IsCompact (psiB ⁻¹' K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have htr_cont : Continuous fun S : TC n => ∑ i : Fin n, symMat S i i :=
    continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp continuous_symMat)
  have hdet_cont : Continuous fun S : TC n => (symMat S).det :=
    continuous_symMat.matrix_det
  obtain ⟨Smax, -, hSmax⟩ := hK.exists_isMaxOn hKne htr_cont.continuousOn
  obtain ⟨Smin, hSmin_mem, hSmin⟩ := hK.exists_isMinOn hKne hdet_cont.continuousOn
  set M : ℝ := max 1 (∑ i : Fin n, symMat Smax i i)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hdet_min_pos : 0 < (symMat Smin).det := (hK_sub hSmin_mem).det_pos
  set m : ℝ := Real.sqrt (symMat Smin).det / (Real.sqrt M) ^ n
  have hm_pos : 0 < m := div_pos (Real.sqrt_pos.mpr hdet_min_pos) (pow_pos (Real.sqrt_pos.mpr hM_pos) _)
  set Bbox : Set (TC n) :=
    Set.univ.pi fun p : TIdx n =>
      if p.row = p.col then Icc m (Real.sqrt M) else Icc (-(Real.sqrt M)) (Real.sqrt M)
  have hBbox_compact : IsCompact Bbox := isCompact_univ_pi fun p => by split_ifs <;> exact isCompact_Icc
  have hBbox_sub : Bbox ⊆ OB n := by
    intro X hX i
    have hi := hX (TIdx.dg i) (Set.mem_univ _)
    simp only [TIdx.dg, TIdx.row_mk, TIdx.col_mk, ite_true, Set.mem_Icc] at hi
    exact lt_of_lt_of_le hm_pos hi.1
  have hpre_sub : cB '' (psiB ⁻¹' K) ⊆ Bbox := by
    rintro X ⟨b, hbK, rfl⟩ p _
    have htr_b : ∑ i : Fin n, ∑ j : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i j ^ 2 =
        ∑ i : Fin n, symMat (psiB b) i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [psiB, symMat_gramTC, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [sq]
    have htr_le : ∑ i : Fin n, ∑ j : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i j ^ 2 ≤ M := by
      rw [htr_b]
      exact (hSmax hbK).trans (le_max_right _ _)
    have hent_le : ∀ i j : Fin n, |((b : GL (Fin n) ℝ) : Mat n) i j| ≤ Real.sqrt M := by
      intro i j
      have hsq : ((b : GL (Fin n) ℝ) : Mat n) i j ^ 2 ≤ M := by
        calc ((b : GL (Fin n) ℝ) : Mat n) i j ^ 2
            ≤ ∑ k : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i k ^ 2 :=
              Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ l : Fin n, ∑ k : Fin n, ((b : GL (Fin n) ℝ) : Mat n) l k ^ 2 :=
              Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ M := htr_le
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    dsimp only
    split_ifs with heq
    · have hprod : ∏ i : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i i = Real.sqrt (symMat (psiB b)).det := by
        have hdet : (symMat (psiB b)).det = (∏ i : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i i) ^ 2 := by
          rw [psiB, symMat_gramTC, Matrix.det_mul, Matrix.det_transpose, ← sq,
            Matrix.det_of_isUpperTriangular b.2.1]
        rw [hdet, Real.sqrt_sq (Finset.prod_nonneg fun i _ => (b.2.2 i).le)]
      have hge_m : m ≤ ((b : GL (Fin n) ℝ) : Mat n) p.row p.row := by
        have hprod_le : ∏ i : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i i ≤
            ((b : GL (Fin n) ℝ) : Mat n) p.row p.row * (Real.sqrt M) ^ n := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.row)]
          refine mul_le_mul_of_nonneg_left ?_ (b.2.2 p.row).le
          have hcard : (Finset.univ.erase p.row).card ≤ n := by
            calc (Finset.univ.erase p.row).card ≤ (Finset.univ : Finset (Fin n)).card :=
                  Finset.card_le_card (Finset.erase_subset _ _)
              _ = n := Fintype.card_fin n
          calc ∏ i ∈ Finset.univ.erase p.row, ((b : GL (Fin n) ℝ) : Mat n) i i
              ≤ ∏ _i ∈ Finset.univ.erase p.row, Real.sqrt M := by
                refine Finset.prod_le_prod₀ (fun i _ => (b.2.2 i).le) fun i _ => ?_
                have h := hent_le i i
                rwa [abs_of_pos (b.2.2 i)] at h
            _ = (Real.sqrt M) ^ (Finset.univ.erase p.row).card := by rw [Finset.prod_const]
            _ ≤ (Real.sqrt M) ^ n :=
                pow_le_pow_right₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1) hcard
        have hsqrt_le : Real.sqrt (symMat Smin).det ≤ ∏ i : Fin n, ((b : GL (Fin n) ℝ) : Mat n) i i := by
          rw [hprod]
          exact Real.sqrt_le_sqrt (hSmin hbK)
        rw [show m = Real.sqrt (symMat Smin).det / (Real.sqrt M) ^ n from rfl,
          div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hM_pos) _)]
        exact hsqrt_le.trans hprod_le
      have hle_M : ((b : GL (Fin n) ℝ) : Mat n) p.row p.row ≤ Real.sqrt M := by
        have h := hent_le p.row p.row
        rwa [abs_of_pos (b.2.2 p.row)] at h
      have hcb : cB b p = ((b : GL (Fin n) ℝ) : Mat n) p.row p.row := by
        change ((b : GL (Fin n) ℝ) : Mat n) p.row p.col = _
        rw [heq]
      rw [hcb]
      exact ⟨hge_m, hle_M⟩
    · have h := hent_le p.row p.col
      rw [abs_le] at h
      exact h
  have hcomp_box : IsCompact (cB ⁻¹' Bbox) := by
    rw [isInducing_cB.isCompact_preimage_iff (range_cB.symm ▸ hBbox_sub)]
    exact hBbox_compact
  have hsub_pre : psiB ⁻¹' K ⊆ cB ⁻¹' Bbox := fun b hb => hpre_sub ⟨b, hb, rfl⟩
  exact hcomp_box.of_isClosed_subset (hK.isClosed.preimage continuous_psiB) hsub_pre

theorem isOpenEmbedding_psiB : IsOpenEmbedding (psiB (n := n)) := by
  have hopen_range : IsOpen (Set.range (psiB (n := n))) := by
    rw [range_psiB]
    exact isOpen_PDSet
  refine ⟨⟨?_, psiB_injective⟩, hopen_range⟩
  refine isInducing_iff_nhds.mpr fun b => le_antisymm ?_ ?_
  · exact continuous_psiB.continuousAt.tendsto.le_comap
  · intro U hU
    rw [Filter.mem_comap]
    by_contra hnot
    have hnot_ball : ∀ k : ℕ, ∃ b' : Bsub n,
        psiB b' ∈ Metric.ball (psiB b) (1 / ((k : ℝ) + 1)) ∧ b' ∉ U := by
      intro k
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨Metric.ball (psiB b) (1 / ((k : ℝ) + 1)),
        Metric.ball_mem_nhds _ (by positivity), fun b' hb' => hall b' hb'⟩
    choose seq hseq_ball hseq_notU using hnot_ball
    have hlim : Tendsto (fun k => psiB (seq k)) atTop (𝓝 (psiB b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk => ?_⟩
      have h1 : dist (psiB (seq k)) (psiB b) < 1 / ((k : ℝ) + 1) :=
        Metric.mem_ball.mp (hseq_ball k)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact lt_of_lt_of_le h1 (h2.trans hN.le)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_PDSet (psiB b) (gramTC_mem_PDSet b.1)
    have hcb_sub : Metric.closedBall (psiB b) (δ / 2) ⊆ PDSet n :=
      (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub
    have hcomp : IsCompact (psiB ⁻¹' Metric.closedBall (psiB b) (δ / 2)) :=
      isCompact_preimage_psiB (isCompact_closedBall _ _) hcb_sub
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (δ / 2) (half_pos hδ_pos)
    have hmem : ∀ k : ℕ, seq (k + N) ∈ psiB ⁻¹' Metric.closedBall (psiB b) (δ / 2) := fun k =>
      Metric.mem_closedBall.mpr (hN (k + N) (Nat.le_add_left N k)).le
    obtain ⟨b0, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
    have hpsi_lim : Tendsto (fun k => psiB (seq (φ k + N))) atTop (𝓝 (psiB b0)) :=
      continuous_psiB.continuousAt.tendsto.comp hφ_lim
    have hpsi_lim2 : Tendsto (fun k => psiB (seq (φ k + N))) atTop (𝓝 (psiB b)) :=
      hlim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    have hb0 : b0 = b := psiB_injective (tendsto_nhds_unique hpsi_lim hpsi_lim2)
    rw [hb0] at hφ_lim
    obtain ⟨k, hk⟩ := (hφ_lim.eventually hU).exists
    exact hseq_notU (φ k + N) hk

theorem measurableEmbedding_psiB : MeasurableEmbedding (psiB (n := n)) :=
  isOpenEmbedding_psiB.measurableEmbedding

def wSym (S : TC n) : ℝ≥0∞ :=
  ENNReal.ofReal (|(symMat S).det| ^ (-(n + 1 : ℝ) / 2))

theorem measurable_wSym : Measurable (wSym (n := n)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_symMat.matrix_det.abs.measurable).pow_const _)

theorem wSym_symCongL (M : Mat n) (S : TC n) :
    wSym (symCongL M S) =
      ENNReal.ofReal (|M.det| ^ (n + 1))⁻¹ * wSym S := by
  unfold wSym
  rw [symCongL_apply]
  have hsym : (M * symMat S * Mᵀ)ᵀ = M * symMat S * Mᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symMat_transpose,
      Matrix.mul_assoc]
  rw [symMat_tco hsym, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hexp_ne : -(n + 1 : ℝ) / 2 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith
  by_cases hM : M.det = 0
  · rw [hM, zero_mul, zero_mul, abs_zero, Real.zero_rpow hexp_ne, ENNReal.ofReal_zero]
    simp
  · by_cases hS : (symMat S).det = 0
    · rw [hS, mul_zero, zero_mul, abs_zero, Real.zero_rpow hexp_ne, ENNReal.ofReal_zero, mul_zero]
    · have hMpos : 0 < |M.det| := abs_pos.mpr hM
      have hSpos : 0 < |(symMat S).det| := abs_pos.mpr hS
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hMpos.le _))]
      congr 1
      have hdet_abs : |M.det * (symMat S).det * M.det| = |M.det| ^ 2 * |(symMat S).det| := by
        rw [abs_mul, abs_mul, sq]; ring
      rw [hdet_abs, Real.mul_rpow (pow_nonneg hMpos.le _) hSpos.le]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le,
        show ((2 : ℕ) : ℝ) * (-(n + 1 : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hMpos.le, Real.rpow_natCast]

def muSym (n : ℕ) : Measure (TC n) := (volume : Measure (TC n)).withDensity wSym

def nuB (n : ℕ) : Measure (Bsub n) := (muSym n).comap psiB

instance isMulLeftInvariant_nuB : IsMulLeftInvariant (nuB n) := by
  refine ⟨fun b0 => ?_⟩
  ext E hE
  rw [map_apply (measurable_const_mul b0) hE, nuB, measurableEmbedding_psiB.comap_apply,
    measurableEmbedding_psiB.comap_apply]
  have e : psiB '' ((fun b => b0 * b) ⁻¹' E) =
      symCongL ((b0 : GL (Fin n) ℝ) : Mat n) ⁻¹' (psiB '' E) := by
    ext S
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b0 * b, hb, psiB_mul b0 b⟩
    · rintro ⟨e, he, hS⟩
      have hSpd : S ∈ PDSet n := by
        have h1 : symCongL (((b0⁻¹ : Bsub n) : GL (Fin n) ℝ) : Mat n) (psiB e) = S := by
          rw [hS, ← LinearMap.comp_apply, ← symCongL_mul]
          have hmul : (((b0⁻¹ : Bsub n) : GL (Fin n) ℝ) : Mat n) * ((b0 : GL (Fin n) ℝ) : Mat n) = 1 := by
            rw [← Units.val_mul]
            change ((b0⁻¹ * b0 : Bsub n) : GL (Fin n) ℝ).val = 1
            rw [inv_mul_cancel, Subgroup.coe_one, Units.val_one]
          rw [hmul, symCongL_one, LinearMap.id_apply]
        rw [← h1, ← psiB_mul]
        exact gramTC_mem_PDSet _
      have hSr : S ∈ Set.range psiB := range_psiB.symm ▸ hSpd
      obtain ⟨b, rfl⟩ := hSr
      refine ⟨b, ?_, rfl⟩
      show b0 * b ∈ E
      have : psiB (b0 * b) = psiB e := by rw [psiB_mul, hS]
      rwa [psiB_injective this]
  rw [e]
  have hdet_ne : LinearMap.det (symCongL ((b0 : GL (Fin n) ℝ) : Mat n)) ≠ 0 := by
    rw [det_symCongL_upper b0.2.1]
    exact pow_ne_zero _ (Matrix.isUnits_det_units b0.1).ne_zero
  have hw : ∀ S : TC n, wSym (symCongL ((b0 : GL (Fin n) ℝ) : Mat n) S) =
      ENNReal.ofReal |LinearMap.det (symCongL ((b0 : GL (Fin n) ℝ) : Mat n))|⁻¹ * wSym S := fun S => by
    rw [wSym_symCongL, det_symCongL_upper b0.2.1, abs_pow]
  exact withDensity_preimage_linear measurable_wSym _ hdet_ne hw
    (measurableEmbedding_psiB.measurableSet_image' hE)

instance isFiniteMeasureOnCompacts_nuB : IsFiniteMeasureOnCompacts (nuB n) := by
  refine ⟨fun C hC => ?_⟩
  rw [nuB, measurableEmbedding_psiB.comap_apply]
  have hK : IsCompact (psiB '' C) := hC.image continuous_psiB
  rcases (psiB '' C).eq_empty_or_nonempty with he | hne
  · rw [he, measure_empty]
    exact ENNReal.zero_lt_top
  obtain ⟨S₀, hS₀, hmin⟩ := hK.exists_isMinOn hne continuous_symMat.matrix_det.continuousOn
  have hS₀_pd : S₀ ∈ PDSet n := by
    obtain ⟨b, -, rfl⟩ := hS₀
    exact gramTC_mem_PDSet b.1
  have hδ : 0 < (symMat S₀).det := hS₀_pd.det_pos
  calc muSym n (psiB '' C) = ∫⁻ S in psiB '' C, wSym S := withDensity_apply _ hK.measurableSet
    _ ≤ ∫⁻ _ in psiB '' C, ENNReal.ofReal ((symMat S₀).det ^ (-(n + 1 : ℝ) / 2)) := by
        refine setLIntegral_mono measurable_const fun S hS => ?_
        have hSpd : S ∈ PDSet n := by
          obtain ⟨b, -, rfl⟩ := hS
          exact gramTC_mem_PDSet b.1
        have hSpos : 0 < (symMat S).det := hSpd.det_pos
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_pos hSpos]
        exact Real.rpow_le_rpow_of_nonpos hδ (hmin hS) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

instance isOpenPosMeasure_nuB : IsOpenPosMeasure (nuB n) := by
  set S1 : TC n := tco (1 : Mat n)
  have hS1_pd : S1 ∈ PDSet n := by
    have h1 : S1 = psiB 1 := by
      unfold psiB gramTC
      simp [S1]
    rw [h1]
    exact gramTC_mem_PDSet 1
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_PDSet S1 hS1_pd
  have hcb_sub : Metric.closedBall S1 (r / 2) ⊆ PDSet n :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  refine isOpenPosMeasure_of_mulLeftInvariant_of_compact
    (psiB ⁻¹' Metric.closedBall S1 (r / 2))
    (isCompact_preimage_psiB (isCompact_closedBall _ _) hcb_sub) ?_
  rw [nuB, measurableEmbedding_psiB.comap_apply,
    image_preimage_eq_of_subset (range_psiB.symm ▸ hcb_sub)]
  obtain ⟨Smax, -, hSmax⟩ := (isCompact_closedBall S1 (r / 2)).exists_isMaxOn
    ⟨S1, Metric.mem_closedBall_self (half_pos hr_pos).le⟩
    continuous_symMat.matrix_det.abs.continuousOn
  set M : ℝ := max 1 |(symMat Smax).det|
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : ∀ S ∈ Metric.closedBall S1 (r / 2),
      ENNReal.ofReal (M ^ (-(n + 1 : ℝ) / 2)) ≤ wSym S := by
    intro S hS
    have hSpos : 0 < |(symMat S).det| := abs_pos.mpr (hcb_sub hS).det_pos.ne'
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow_of_nonpos hSpos ((hSmax hS).trans (le_max_right _ _))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ne_of_gt ?_
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (M ^ (-(n + 1 : ℝ) / 2)) *
          volume (Metric.closedBall S1 (r / 2)) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM_pos _)).ne'
          (Metric.measure_closedBall_pos volume S1 (half_pos hr_pos)).ne'
    _ = ∫⁻ _ in Metric.closedBall S1 (r / 2), ENNReal.ofReal (M ^ (-(n + 1 : ℝ) / 2)) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ S in Metric.closedBall S1 (r / 2), wSym S := setLIntegral_mono measurable_wSym hpos
    _ = muSym n (Metric.closedBall S1 (r / 2)) :=
        (withDensity_apply _ Metric.isClosed_closedBall.measurableSet).symm

instance isHaarMeasure_nuB : IsHaarMeasure (nuB n) where

theorem exists_lintegral_haarR_gramTC :
    ∃ cSym : ℝ≥0∞, cSym ≠ 0 ∧ cSym ≠ ⊤ ∧
      ∀ {F : TC n → ℝ≥0∞}, Measurable F →
        ∫⁻ g, F (gramTC g) ∂haarR n =
          cSym * ∫⁻ S in PDSet n, wSym S * F S ∂volume := by
  have hsmul := isMulLeftInvariant_eq_smul (haarB n) (nuB n)
  set cB : ℝ≥0∞ := (haarScalarFactor (haarB n) (nuB n) : ℝ≥0∞)
  have hcB_ne : cB ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (haarScalarFactor_pos_of_isHaarMeasure (haarB n) (nuB n)).ne'
  have hcB_top : cB ≠ ⊤ := ENNReal.coe_ne_top
  set cSym : ℝ≥0∞ := (iwC (haarB n) : ℝ≥0∞) * cB
  have hiwC_ne : (iwC (haarB n) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (iwC_ne_zero (haarB n))
  refine ⟨cSym, mul_ne_zero hiwC_ne hcB_ne, ENNReal.mul_ne_top ENNReal.coe_ne_top hcB_top, ?_⟩
  intro F hF
  rw [lintegral_iwasawa (haarB n) (f := fun g => F (gramTC g))
    (hF.comp continuous_gramTC.measurable)]
  have hinner : ∀ b : Bsub n,
      ∫⁻ k : Ksub n, F (gramTC ((b : GL (Fin n) ℝ) * (k : GL (Fin n) ℝ))) ∂haarK n =
        F (psiB b) := fun b => by
    have heq : (fun k : Ksub n => F (gramTC ((b : GL (Fin n) ℝ) * (k : GL (Fin n) ℝ)))) =
        fun _ => F (psiB b) := by
      funext k
      rw [gramTC_mul_K b.1 k.2]
      rfl
    rw [heq, lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  have hint_eq : ∫⁻ b : Bsub n, F (psiB b) ∂haarB n =
      cB * ∫⁻ b : Bsub n, F (psiB b) ∂nuB n := by
    rw [hsmul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  rw [hint_eq, ← mul_assoc]
  congr 1
  rw [← measurableEmbedding_psiB.lintegral_map (μ := nuB n) F, nuB,
    measurableEmbedding_psiB.map_comap, range_psiB, muSym,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ measurable_wSym _
      measurableSet_PDSet (Filter.Eventually.of_forall fun S => ENNReal.ofReal_lt_top)]
  rfl

open Classical in
def bOfPD (S : TC n) : GL (Fin n) ℝ :=
  if h : S ∈ PDSet n then (range_psiB.symm ▸ h : S ∈ Set.range (psiB (n := n))).choose.1 else 1

theorem bOfPD_psiB (b : Bsub n) : bOfPD (psiB b) = (b : GL (Fin n) ℝ) := by
  have hmem : psiB b ∈ PDSet n := gramTC_mem_PDSet b.1
  unfold bOfPD
  rw [dite_eq_left hmem]
  have hspec := (range_psiB.symm ▸ hmem : psiB b ∈ Set.range (psiB (n := n))).choose_spec
  exact congrArg Subtype.val (psiB_injective hspec)

theorem bOfPD_gramTC (g : GL (Fin n) ℝ) : bOfPD (gramTC g) = tri g := by
  have h1 : gramTC g = psiB ⟨tri g, tri_mem g⟩ := by
    conv_lhs => rw [split_real g, gramTC_mul_K _ (ort_mem g)]
    rfl
  rw [h1, bOfPD_psiB]

theorem continuousOn_bOfPD : ContinuousOn (bOfPD (n := n)) (PDSet n) := by
  have hcomp : ContinuousOn (bOfPD (n := n)) (Set.range (psiB (n := n))) := by
    intro S hS
    obtain ⟨b, rfl⟩ := hS
    rw [ContinuousWithinAt, bOfPD_psiB]
    have hnhds : 𝓝[Set.range (psiB (n := n))] (psiB b) = Filter.map psiB (𝓝 b) := by
      rw [nhdsWithin_eq_nhds.mpr (isOpenEmbedding_psiB.isOpen_range.mem_nhds ⟨b, rfl⟩),
        ← isOpenEmbedding_psiB.map_nhds_eq b]
    rw [hnhds, Filter.tendsto_map'_iff]
    have hEq : (bOfPD (n := n)) ∘ psiB = Subtype.val := by
      funext b'
      exact bOfPD_psiB b'
    rw [hEq]
    exact continuous_subtype_val.continuousAt
  rwa [range_psiB] at hcomp

def XiSym (n : ℕ) (S : TC n) : ℝ := XiR n (bOfPD S)

theorem XiSym_gramTC (g : GL (Fin n) ℝ) : XiSym n (gramTC g) = XiR n g := by
  unfold XiSym
  rw [bOfPD_gramTC]
  conv_rhs => rw [split_real g, XiR_mul_right_K _ (ort_mem g)]

theorem XiSym_symCongL_K {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) {S : TC n} (hS : S ∈ PDSet n) :
    XiSym n (symCongL (k : Mat n) S) = XiSym n S := by
  obtain ⟨b, rfl⟩ := range_psiB.symm ▸ hS
  have h1 : symCongL (k : Mat n) (psiB b) = gramTC (k * b.1) := (gramTC_mul_left k b.1).symm
  rw [h1, XiSym_gramTC, XiR_mul_left_K hk]
  exact (XiSym_gramTC b.1).symm

theorem measurable_XiSym : Measurable (XiSym n) := by
  classical
  have hcont : ContinuousOn (XiSym n) (PDSet n) :=
    continuous_XiR.comp_continuousOn continuousOn_bOfPD
  have hEq : XiSym n = (PDSet n).piecewise (XiSym n) (fun _ => XiR n 1) := by
    funext S
    by_cases hS : S ∈ PDSet n
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
      unfold XiSym bOfPD
      rw [dite_eq_right hS]
  rw [hEq]
  exact hcont.measurable_piecewise continuous_const.continuousOn measurableSet_PDSet

def skewMat (X : LC n) : Mat n := fun i j =>
  if h : j < i then X (LIdx.mk i j h)
  else if h' : i < j then -X (LIdx.mk j i h')
  else 0

theorem skewMat_transpose (X : LC n) : (skewMat X)ᵀ = -skewMat X := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewMat]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_left h, dite_eq_right (not_lt.mpr h.le), dite_eq_left h, neg_neg]
  · simp
  · rw [dite_eq_right (not_lt.mpr h.le), dite_eq_left h, dite_eq_left h]

def skewMatL (n : ℕ) : LC n →ₗ[ℝ] Mat n where
  toFun := skewMat
  map_add' X Y := by
    ext i j
    simp only [skewMat, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c X := by
    ext i j
    simp only [skewMat, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

def lco (M : Mat n) : LC n := fun p => M p.row p.col

def lcoL (n : ℕ) : Mat n →ₗ[ℝ] LC n where
  toFun := lco
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem skewMat_lco {M : Mat n} (hM : Mᵀ = -M) : skewMat (lco M) = M := by
  ext i j
  simp only [skewMat, lco]
  rcases lt_trichotomy j i with h | rfl | h
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]
    have hdiag := congrFun (congrFun hM j) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
    linarith
  · rw [dite_eq_right (not_lt.mpr h.le), dite_eq_left h]
    have hij := congrFun (congrFun hM i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    change -M j i = M i j
    linarith

def eCoord (n : ℕ) : (LC n × (Fin n → ℝ)) ≃ₗ[ℝ] TC n where
  toFun p q := if h : q.row < q.col then p.1 (LIdx.mk q.col q.row h) else p.2 q.row
  invFun Z := (fun p => Z (TIdx.mk p.col p.row p.col_lt_row.le), fun i => Z (TIdx.dg i))
  map_add' p₁ p₂ := by
    funext q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c p := by
    funext q
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl
  left_inv p := by
    ext q
    · dsimp only
      rw [dite_eq_left (show (TIdx.mk q.col q.row q.col_lt_row.le).row <
          (TIdx.mk q.col q.row q.col_lt_row.le).col from q.col_lt_row)]
      rfl
    · dsimp only
      rw [dite_eq_right (show ¬ (TIdx.dg q).row < (TIdx.dg q).col from lt_irrefl _)]
      rfl
  right_inv Z := by
    funext q
    dsimp only
    by_cases h : q.row < q.col
    · rw [dite_eq_left h]
      congr 1
    · rw [dite_eq_right h]
      have heq : q.row = q.col := le_antisymm q.row_le (not_lt.mp h)
      congr 1
      apply Subtype.ext; apply ofLex.injective
      exact Prod.ext heq rfl

theorem measurePreserving_eCoord :
    MeasurePreserving (eCoord n) (volume.prod volume) volume := by
  let eIdx : LIdx n ⊕ Fin n ≃ TIdx n :=
    { toFun := fun s => match s with
        | Sum.inl p => TIdx.mk p.col p.row p.col_lt_row.le
        | Sum.inr i => TIdx.dg i
      invFun := fun q => if h : q.row < q.col then Sum.inl (LIdx.mk q.col q.row h) else Sum.inr q.row
      left_inv := fun s => by
        rcases s with p | i
        · dsimp only
          rw [dite_eq_left (show (TIdx.mk p.col p.row p.col_lt_row.le).row <
              (TIdx.mk p.col p.row p.col_lt_row.le).col from p.col_lt_row)]
          rfl
        · dsimp only
          rw [dite_eq_right (show ¬ (TIdx.dg i).row < (TIdx.dg i).col from lt_irrefl _)]
          rfl
      right_inv := fun q => by
        dsimp only
        by_cases h : q.row < q.col
        · rw [dite_eq_left h]
          apply Subtype.ext; apply ofLex.injective
          exact Prod.ext rfl rfl
        · rw [dite_eq_right h]
          have heq : q.row = q.col := le_antisymm q.row_le (not_lt.mp h)
          apply Subtype.ext; apply ofLex.injective
          exact Prod.ext heq rfl }
  let eME : (LC n × (Fin n → ℝ)) ≃ᵐ TC n :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx)
  have hmp : MeasurePreserving eME (volume.prod volume) volume :=
    (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eIdx).comp
      (measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))).symm
  have heq : (eME : (LC n × (Fin n → ℝ)) → TC n) = eCoord n := by
    funext p q
    simp only [eME, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, eCoord, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases h : q.row < q.col
    · rw [dite_eq_left h]
      change ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p) (eIdx.symm q) = _
      have hq : eIdx.symm q = Sum.inl (LIdx.mk q.col q.row h) := by
        change (if h : q.row < q.col then Sum.inl (LIdx.mk q.col q.row h) else Sum.inr q.row) = _
        rw [dite_eq_left h]
      rw [hq]
      rfl
    · rw [dite_eq_right h]
      change ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p) (eIdx.symm q) = _
      have hq : eIdx.symm q = Sum.inr q.row := by
        change (if h : q.row < q.col then Sum.inl (LIdx.mk q.col q.row h) else Sum.inr q.row) = _
        rw [dite_eq_right h]
      rw [hq]
      rfl
  rwa [heq] at hmp

def diagScale (lam : Fin n → ℝ) : LC n →ₗ[ℝ] LC n where
  toFun Y p := (lam p.col - lam p.row) * Y p
  map_add' Y₁ Y₂ := by funext p; simp [mul_add]
  map_smul' c Y := by funext p; simp; ring

theorem det_diagScale (lam : Fin n → ℝ) :
    LinearMap.det (diagScale lam) = ∏ p : LIdx n, (lam p.col - lam p.row) := by
  rw [← LinearMap.det_toMatrix']
  have hdiag : LinearMap.toMatrix' (diagScale lam) =
      diagonal fun p : LIdx n => lam p.col - lam p.row := by
    ext p q
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    simp only [diagScale, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  rw [hdiag, Matrix.det_diagonal]

def rCay (n : ℕ) : ℝ := 1 / (2 * (max 1 n : ℝ))

theorem rCay_pos (n : ℕ) : 0 < rCay n := by
  unfold rCay
  have h1 : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

def cayley (X : LC n) : Mat n := (1 - skewMat X) * Ring.inverse (1 + skewMat X)

def omegaL (X : LC n) : LC n →ₗ[ℝ] LC n where
  toFun H := lco (-(2 : ℝ) • (Ring.inverse (1 - skewMat X) * skewMat H * Ring.inverse (1 + skewMat X)))
  map_add' H₁ H₂ := by
    funext p
    simp only [lco, Pi.add_apply, show skewMat (H₁ + H₂) = skewMat H₁ + skewMat H₂ from
      (skewMatL n).map_add H₁ H₂, Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.add_apply]
  map_smul' c H := by
    funext p
    simp only [lco, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      show skewMat (c • H) = c • skewMat H from (skewMatL n).map_smul c H,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
    ring

def phiCartan (Z : TC n) : TC n :=
  tco (cayley (eCoord n |>.symm Z).1 * diagonal (eCoord n |>.symm Z).2 *
    (cayley (eCoord n |>.symm Z).1)ᵀ)

def dPhiL (Z : TC n) : TC n →ₗ[ℝ] TC n :=
  let p := (eCoord n).symm Z
  (symCongL (cayley p.1)).comp
    ((eCoord n).toLinearMap.comp
      ((LinearMap.prodMap ((diagScale p.2).comp (omegaL p.1)) LinearMap.id).comp
        (eCoord n).symm.toLinearMap))

theorem det_dPhiL (Z : TC n) :
    LinearMap.det (dPhiL Z) =
      LinearMap.det (symCongL (cayley ((eCoord n).symm Z).1)) *
        (∏ p : LIdx n, (((eCoord n).symm Z).2 p.col - ((eCoord n).symm Z).2 p.row)) *
        LinearMap.det (omegaL ((eCoord n).symm Z).1) := by
  unfold dPhiL
  dsimp only
  rw [LinearMap.det_comp, LinearMap.det_conj _ (eCoord n), LinearMap.det_prodMap,
    LinearMap.det_id, mul_one, LinearMap.det_comp, det_diagScale]
  ring

section Cayley

open scoped Matrix.Norms.Operator

theorem norm_skewMat_le (X : LC n) : ‖skewMat X‖ ≤ (n : ℝ) * ‖X‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ((Finset.univ : Finset (Fin n)).sup fun i => ∑ j : Fin n, ‖skewMat X i j‖₊) ≤
      (n : ℝ≥0) * ‖X‖₊ := by
    refine Finset.sup_le fun i _ => ?_
    calc ∑ j : Fin n, ‖skewMat X i j‖₊
        ≤ ∑ _j : Fin n, ‖X‖₊ := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [skewMat]
          split_ifs with h1 h2
          · exact norm_le_pi_norm X _
          · rw [nnnorm_neg]; exact norm_le_pi_norm X _
          · simp
      _ = (n : ℝ≥0) * ‖X‖₊ := by simp [Finset.sum_const, nsmul_eq_mul]
  exact_mod_cast h1

theorem norm_skewMat_le_half {X : LC n} (hX : X ∈ Metric.closedBall (0 : LC n) (rCay n)) :
    ‖skewMat X‖ ≤ 1 / 2 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hX
  calc ‖skewMat X‖ ≤ (n : ℝ) * ‖X‖ := norm_skewMat_le X
    _ ≤ (n : ℝ) * rCay n := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg n)
    _ = (n : ℝ) / (2 * max 1 (n : ℝ)) := by unfold rCay; ring
    _ ≤ (max 1 (n : ℝ)) / (2 * max 1 (n : ℝ)) := by
        refine div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = 1 / 2 := by
        have hpos : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        field_simp

theorem isUnit_one_add_of_norm_lt_one {A : Mat n} (hA : ‖A‖ < 1) : IsUnit (1 + A) := by
  have h : 1 + A = 1 - (-A) := by abel
  rw [h]
  exact (Units.oneSub (-A) (by rwa [norm_neg])).isUnit

theorem isUnit_one_sub_of_norm_lt_one {A : Mat n} (hA : ‖A‖ < 1) : IsUnit (1 - A) :=
  (Units.oneSub A hA).isUnit

theorem transpose_ringInverse_one_add_skew {X : LC n} (hX : ‖skewMat X‖ < 1) :
    (Ring.inverse (1 + skewMat X))ᵀ = Ring.inverse (1 - skewMat X) := by
  have hP : IsUnit (1 + skewMat X) := isUnit_one_add_of_norm_lt_one hX
  have hM : IsUnit (1 - skewMat X) := isUnit_one_sub_of_norm_lt_one hX
  have h1 : (1 + skewMat X) * Ring.inverse (1 + skewMat X) = 1 := Ring.mul_inverse_cancel _ hP
  have h1T : (Ring.inverse (1 + skewMat X))ᵀ * (1 - skewMat X) = 1 := by
    have := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, skewMat_transpose,
      ← sub_eq_add_neg] at this
    exact this
  calc (Ring.inverse (1 + skewMat X))ᵀ
      = (Ring.inverse (1 + skewMat X))ᵀ * ((1 - skewMat X) * Ring.inverse (1 - skewMat X)) := by
        rw [Ring.mul_inverse_cancel _ hM, Matrix.mul_one]
    _ = ((Ring.inverse (1 + skewMat X))ᵀ * (1 - skewMat X)) * Ring.inverse (1 - skewMat X) := by
        rw [Matrix.mul_assoc]
    _ = Ring.inverse (1 - skewMat X) := by rw [h1T, Matrix.one_mul]

theorem cayley_orth {X : LC n} (hX : ‖skewMat X‖ < 1) :
    (cayley X)ᵀ * cayley X = 1 := by
  have hP : IsUnit (1 + skewMat X) := isUnit_one_add_of_norm_lt_one hX
  have hM : IsUnit (1 - skewMat X) := isUnit_one_sub_of_norm_lt_one hX
  have hcomm : (1 + skewMat X) * (1 - skewMat X) = (1 - skewMat X) * (1 + skewMat X) := by
    simp only [mul_sub, add_mul, sub_mul, mul_add, one_mul, mul_one]
    abel
  unfold cayley
  rw [Matrix.transpose_mul, transpose_ringInverse_one_add_skew hX, Matrix.transpose_sub,
    Matrix.transpose_one, skewMat_transpose, sub_neg_eq_add, Matrix.mul_assoc,
    ← Matrix.mul_assoc (1 + skewMat X), hcomm, Matrix.mul_assoc (1 - skewMat X),
    ← Matrix.mul_assoc (Ring.inverse (1 - skewMat X)), Ring.inverse_mul_cancel _ hM,
    Matrix.one_mul, Ring.mul_inverse_cancel _ hP]

theorem cayley_mul_transpose {X : LC n} (hX : ‖skewMat X‖ < 1) :
    cayley X * (cayley X)ᵀ = 1 := mul_eq_one_comm.mp (cayley_orth hX)

theorem norm_entry_le_linftyOp (A : Mat n) (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    calc ‖A i j‖₊ ≤ ∑ k : Fin n, ‖A i k‖₊ :=
          Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
      _ ≤ Finset.univ.sup fun r => ∑ k : Fin n, ‖A r k‖₊ :=
          Finset.le_sup (f := fun r => ∑ k : Fin n, ‖A r k‖₊) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h)

theorem exists_cayley_eq_of_norm_sub_one_lt {Q : Mat n} (hQ : Qᵀ * Q = 1)
    (hnear : ‖Q - 1‖ < min (1 / 2) (rCay n / 2)) :
    ∃ X ∈ Metric.closedBall (0 : LC n) (rCay n), cayley X = Q := by
  have hlt_half : ‖Q - 1‖ < 1 / 2 := lt_of_lt_of_le hnear (min_le_left _ _)
  have hlt_r : ‖Q - 1‖ < rCay n / 2 := lt_of_lt_of_le hnear (min_le_right _ _)
  set B : Mat n := -((1 / 2 : ℝ) • (Q - 1))
  have hB_norm : ‖B‖ < 1 / 4 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hB_lt1 : ‖B‖ < 1 := by linarith
  have h1Q : 1 + Q = (2 : ℝ) • (1 - B) := by
    simp only [B, sub_neg_eq_add, smul_add, smul_smul]
    norm_num
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  set uB : (Mat n)ˣ := Units.oneSub B hB_lt1
  have hu1Q_eq : 1 + Q = ((2 : ℝ) • (uB : Mat n)) := h1Q
  have h1Q_unit : IsUnit (1 + Q) := by
    have h2 : IsUnit ((2 : ℝ) • (1 : Mat n)) :=
      ⟨⟨(2 : ℝ) • (1 : Mat n), (1 / 2 : ℝ) • (1 : Mat n), by simp, by simp⟩, rfl⟩
    have hmul : (2 : ℝ) • (uB : Mat n) = ((2 : ℝ) • (1 : Mat n)) * (uB : Mat n) := by
      rw [smul_mul_assoc, one_mul]
    rw [hu1Q_eq, hmul]
    exact h2.mul uB.isUnit
  have hinv_eq : Ring.inverse (1 + Q) = (1 / 2 : ℝ) • ((uB⁻¹ : (Mat n)ˣ) : Mat n) := by
    have hmul : (1 + Q) * ((1 / 2 : ℝ) • ((uB⁻¹ : (Mat n)ˣ) : Mat n)) = 1 := by
      rw [hu1Q_eq, smul_mul_smul_comm, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      exact uB.mul_inv
    calc Ring.inverse (1 + Q)
        = Ring.inverse (1 + Q) * ((1 + Q) * ((1 / 2 : ℝ) • ((uB⁻¹ : (Mat n)ˣ) : Mat n))) := by
          rw [hmul, Matrix.mul_one]
      _ = (Ring.inverse (1 + Q) * (1 + Q)) * ((1 / 2 : ℝ) • ((uB⁻¹ : (Mat n)ˣ) : Mat n)) := by
          rw [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • ((uB⁻¹ : (Mat n)ˣ) : Mat n) := by
          rw [Ring.inverse_mul_cancel _ h1Q_unit, Matrix.one_mul]
  have hinv_norm : ‖Ring.inverse (1 + Q)‖ ≤ 2 / 3 := by
    rw [hinv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnorm1 : ‖(1 : Mat n)‖ ≤ 1 := by
      rw [show (1 : Mat n) = diagonal (fun _ : Fin n => (1 : ℝ)) from rfl,
        Matrix.linfty_opNorm_diagonal]
      exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ => by simp
    have huB_norm : ‖((uB⁻¹ : (Mat n)ˣ) : Mat n)‖ ≤ (1 - ‖B‖)⁻¹ := by
      have hgeom : ‖∑' k : ℕ, B ^ k‖ ≤ ‖(1 : Mat n)‖ - 1 + (1 - ‖B‖)⁻¹ :=
        tsum_geometric_le_of_norm_lt_one B hB_lt1
      change ‖∑' k : ℕ, B ^ k‖ ≤ (1 - ‖B‖)⁻¹
      linarith
    have hle : (1 - ‖B‖)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  set A : Mat n := (1 - Q) * Ring.inverse (1 + Q)
  have hA_norm : ‖A‖ ≤ rCay n := by
    have h1Q_sub : ‖1 - Q‖ = ‖Q - 1‖ := norm_sub_rev 1 Q
    calc ‖A‖ ≤ ‖1 - Q‖ * ‖Ring.inverse (1 + Q)‖ := norm_mul_le _ _
      _ = ‖Q - 1‖ * ‖Ring.inverse (1 + Q)‖ := by rw [h1Q_sub]
      _ ≤ (rCay n / 2) * (2 / 3) :=
          mul_le_mul hlt_r.le hinv_norm (norm_nonneg _) (by linarith [rCay_pos n])
      _ ≤ rCay n := by linarith [rCay_pos n]
  have hA_skew : Aᵀ = -A := by
    have hcomm : (1 + Q) * (1 - Q) = (1 - Q) * (1 + Q) := by
      simp only [mul_sub, add_mul, sub_mul, mul_add, one_mul, mul_one]; abel
    have hmulA : (1 + Q) * A = 1 - Q := by
      unfold A
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Ring.mul_inverse_cancel _ h1Q_unit,
        Matrix.mul_one]
    have hT := congrArg (fun M : Mat n => Mᵀ * Q) hmulA
    simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.mul_assoc, add_mul, sub_mul, one_mul, hQ] at hT
    have hT2 : Aᵀ * (1 + Q) = -(1 - Q) := by
      calc Aᵀ * (1 + Q) = Aᵀ * Q + Aᵀ * 1 := by rw [mul_add, add_comm]
        _ = Q - 1 := hT
        _ = -(1 - Q) := by abel
    calc Aᵀ = Aᵀ * ((1 + Q) * Ring.inverse (1 + Q)) := by
          rw [Ring.mul_inverse_cancel _ h1Q_unit, Matrix.mul_one]
      _ = (Aᵀ * (1 + Q)) * Ring.inverse (1 + Q) := by rw [Matrix.mul_assoc]
      _ = -(1 - Q) * Ring.inverse (1 + Q) := by rw [hT2]
      _ = -A := by rw [neg_mul]
  let X : LC n := lco A
  have hskew : skewMat X = A := skewMat_lco hA_skew
  have hX_mem : X ∈ Metric.closedBall (0 : LC n) (rCay n) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (rCay_pos n).le]
    intro p
    rw [Real.norm_eq_abs]
    exact (norm_entry_le_linftyOp A p.row p.col).trans hA_norm
  refine ⟨X, hX_mem, ?_⟩
  unfold cayley
  rw [hskew]
  have h1A_add : 1 + A = (2 : ℝ) • Ring.inverse (1 + Q) := by
    calc 1 + A = (1 + Q) * Ring.inverse (1 + Q) + (1 - Q) * Ring.inverse (1 + Q) := by
          rw [Ring.mul_inverse_cancel _ h1Q_unit]
      _ = ((1 + Q) + (1 - Q)) * Ring.inverse (1 + Q) := by rw [← add_mul]
      _ = ((2 : ℝ) • (1 : Mat n)) * Ring.inverse (1 + Q) := by
          congr 1; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          split_ifs <;> ring
      _ = (2 : ℝ) • Ring.inverse (1 + Q) := by rw [smul_mul_assoc, one_mul]
  have h1A_sub : 1 - A = (2 : ℝ) • (Q * Ring.inverse (1 + Q)) := by
    calc 1 - A = (1 + Q) * Ring.inverse (1 + Q) - (1 - Q) * Ring.inverse (1 + Q) := by
          rw [Ring.mul_inverse_cancel _ h1Q_unit]
      _ = ((1 + Q) - (1 - Q)) * Ring.inverse (1 + Q) := by rw [← sub_mul]
      _ = ((2 : ℝ) • Q) * Ring.inverse (1 + Q) := by
          congr 1; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          split_ifs <;> ring
      _ = (2 : ℝ) • (Q * Ring.inverse (1 + Q)) := by rw [smul_mul_assoc]
  have h1A_inv : Ring.inverse (1 + A) = (1 / 2 : ℝ) • (1 + Q) := by
    have hunit : IsUnit (1 + A) := isUnit_one_add_of_norm_lt_one (by
      rw [← hskew]
      exact lt_of_le_of_lt (norm_skewMat_le_half hX_mem) (by norm_num))
    have hmul : (1 + A) * ((1 / 2 : ℝ) • (1 + Q)) = 1 := by
      rw [h1A_add, smul_mul_smul_comm]
      norm_num
      exact Ring.inverse_mul_cancel _ h1Q_unit
    calc Ring.inverse (1 + A)
        = Ring.inverse (1 + A) * ((1 + A) * ((1 / 2 : ℝ) • (1 + Q))) := by
          rw [hmul, Matrix.mul_one]
      _ = (Ring.inverse (1 + A) * (1 + A)) * ((1 / 2 : ℝ) • (1 + Q)) := by rw [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (1 + Q) := by rw [Ring.inverse_mul_cancel _ hunit, Matrix.one_mul]
  rw [h1A_sub, h1A_inv, smul_mul_smul_comm]
  norm_num
  rw [Matrix.mul_assoc, Ring.inverse_mul_cancel _ h1Q_unit, Matrix.mul_one]

theorem hasFDerivAt_eq_of_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L₁ x) (heq : ∀ v, L₁ v = L₂ v) : HasFDerivAt f L₂ x := by
  have : L₁ = L₂ := ContinuousLinearMap.ext heq
  exact this ▸ h

theorem hasFDerivAt_cayley {X : LC n} (hX : ‖skewMat X‖ < 1) :
    HasFDerivAt (cayley (n := n))
      ((-(2 : ℝ) • (ContinuousLinearMap.mulLeftRight ℝ (Mat n)
        (Ring.inverse (1 + skewMat X)) (Ring.inverse (1 + skewMat X)))).comp
        (skewMatL n).toContinuousLinearMap) X := by
  have hP : IsUnit (1 + skewMat X) := isUnit_one_add_of_norm_lt_one hX
  obtain ⟨u, hu⟩ := hP
  have hinv_u : (u⁻¹ : (Mat n)ˣ).val = Ring.inverse (1 + skewMat X) := by
    rw [← hu, Ring.inverse_unit]
  have hadd : HasFDerivAt (fun Y : LC n => (1 : Mat n) + skewMat Y)
      (skewMatL n).toContinuousLinearMap X :=
    (skewMatL n).toContinuousLinearMap.hasFDerivAt.const_add (1 : Mat n)
  have hsub : HasFDerivAt (fun Y : LC n => (1 : Mat n) - skewMat Y)
      (-(skewMatL n).toContinuousLinearMap) X :=
    (skewMatL n).toContinuousLinearMap.hasFDerivAt.const_sub (1 : Mat n)
  have hinv_at : HasFDerivAt (fun Y : LC n => Ring.inverse (1 + skewMat Y))
      ((-ContinuousLinearMap.mulLeftRight ℝ (Mat n) (Ring.inverse (1 + skewMat X))
        (Ring.inverse (1 + skewMat X))).comp (skewMatL n).toContinuousLinearMap) X := by
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hinv_u] at h0
    rw [hu] at h0
    exact h0.comp X hadd
  refine hasFDerivAt_eq_of_eq (hsub.fun_mul' hinv_at) fun H => ?_
  simp only [_root_.smul_apply, _root_.add_apply, skewMatL]
  have h1 : (1 - skewMat X) * Ring.inverse (1 + skewMat X) + 1 =
      (2 : ℝ) • Ring.inverse (1 + skewMat X) := by
    calc (1 - skewMat X) * Ring.inverse (1 + skewMat X) + 1
        = (1 - skewMat X) * Ring.inverse (1 + skewMat X) +
            (1 + skewMat X) * Ring.inverse (1 + skewMat X) := by
          rw [Ring.mul_inverse_cancel _ ⟨u, hu⟩]
      _ = ((1 - skewMat X) + (1 + skewMat X)) * Ring.inverse (1 + skewMat X) := by rw [← add_mul]
      _ = ((2 : ℝ) • (1 : Mat n)) * Ring.inverse (1 + skewMat X) := by
          congr 1; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          split_ifs <;> ring
      _ = (2 : ℝ) • Ring.inverse (1 + skewMat X) := by rw [smul_mul_assoc, one_mul]
  symm
  calc -(2 : ℝ) • (Ring.inverse (1 + skewMat X) * skewMat H * Ring.inverse (1 + skewMat X))
      = -(((2 : ℝ) • Ring.inverse (1 + skewMat X)) * skewMat H * Ring.inverse (1 + skewMat X)) := by
        simp only [smul_mul_assoc, neg_smul]
    _ = -(((1 - skewMat X) * Ring.inverse (1 + skewMat X) + 1) * skewMat H *
          Ring.inverse (1 + skewMat X)) := by rw [h1]
    _ = (1 - skewMat X) * -(Ring.inverse (1 + skewMat X) * skewMat H * Ring.inverse (1 + skewMat X)) +
          -skewMat H * Ring.inverse (1 + skewMat X) := by
        simp only [add_mul, one_mul, mul_neg, neg_mul, neg_add, Matrix.mul_assoc]

theorem hasFDerivAt_phiCartan {Z : TC n} (hZ : ‖skewMat ((eCoord n).symm Z).1‖ < 1) :
    HasFDerivAt (phiCartan (n := n)) (dPhiL Z).toContinuousLinearMap Z := by
  set X : LC n := ((eCoord n).symm Z).1
  set lam : Fin n → ℝ := ((eCoord n).symm Z).2
  set Q : Mat n := cayley X
  have hQ_orth : Qᵀ * Q = 1 := cayley_orth hZ
  have hQ_orth' : Q * Qᵀ = 1 := cayley_mul_transpose hZ
  have hP : IsUnit (1 + skewMat X) := isUnit_one_add_of_norm_lt_one hZ
  have hM : IsUnit (1 - skewMat X) := isUnit_one_sub_of_norm_lt_one hZ
  let p1CL : TC n →L[ℝ] LC n :=
    (LinearMap.fst ℝ (LC n) (Fin n → ℝ)).comp (eCoord n).symm.toLinearMap |>.toContinuousLinearMap
  let p2CL : TC n →L[ℝ] (Fin n → ℝ) :=
    (LinearMap.snd ℝ (LC n) (Fin n → ℝ)).comp (eCoord n).symm.toLinearMap |>.toContinuousLinearMap
  let diagL : (Fin n → ℝ) →ₗ[ℝ] Mat n :=
    { toFun := Matrix.diagonal
      map_add' := fun x y => (Matrix.diagonal_add x y).symm
      map_smul' := fun c v => by ext i j; simp [Matrix.diagonal_apply] }
  let trL : Mat n →ₗ[ℝ] Mat n :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  have hfQ : HasFDerivAt (fun W : TC n => cayley ((eCoord n).symm W).1)
      (((-(2 : ℝ) • (ContinuousLinearMap.mulLeftRight ℝ (Mat n)
        (Ring.inverse (1 + skewMat X)) (Ring.inverse (1 + skewMat X)))).comp
        (skewMatL n).toContinuousLinearMap).comp p1CL) Z := by
    change HasFDerivAt (cayley ∘ p1CL) _ Z
    exact (hasFDerivAt_cayley hZ).comp Z p1CL.hasFDerivAt
  have hfD : HasFDerivAt (fun W : TC n => Matrix.diagonal ((eCoord n).symm W).2)
      (diagL.toContinuousLinearMap.comp p2CL) Z := by
    change HasFDerivAt (diagL.toContinuousLinearMap ∘ p2CL) _ Z
    exact diagL.toContinuousLinearMap.hasFDerivAt.comp Z p2CL.hasFDerivAt
  have hfQT : HasFDerivAt (fun W : TC n => (cayley ((eCoord n).symm W).1)ᵀ)
      (trL.toContinuousLinearMap.comp (((-(2 : ℝ) • (ContinuousLinearMap.mulLeftRight ℝ (Mat n)
        (Ring.inverse (1 + skewMat X)) (Ring.inverse (1 + skewMat X)))).comp
        (skewMatL n).toContinuousLinearMap).comp p1CL)) Z := by
    change HasFDerivAt (trL.toContinuousLinearMap ∘ fun W : TC n => cayley ((eCoord n).symm W).1) _ Z
    exact trL.toContinuousLinearMap.hasFDerivAt.comp Z hfQ
  have hfull :=
    (tcoL n).toContinuousLinearMap.hasFDerivAt.comp Z ((hfQ.fun_mul' hfD).fun_mul' hfQT)
  refine hasFDerivAt_eq_of_eq hfull fun W => ?_
  symm
  set H : LC n := ((eCoord n).symm W).1
  set v : Fin n → ℝ := ((eCoord n).symm W).2
  set dQ : Mat n := -(2 : ℝ) • (Ring.inverse (1 + skewMat X) * skewMat H * Ring.inverse (1 + skewMat X))
  have hOm_eq : Qᵀ * dQ =
      -(2 : ℝ) • (Ring.inverse (1 - skewMat X) * skewMat H * Ring.inverse (1 + skewMat X)) := by
    have hQT : Qᵀ = Ring.inverse (1 - skewMat X) * (1 + skewMat X) := by
      unfold Q cayley
      rw [Matrix.transpose_mul, transpose_ringInverse_one_add_skew hZ, Matrix.transpose_sub,
        Matrix.transpose_one, skewMat_transpose, sub_neg_eq_add]
    rw [hQT]
    simp only [dQ, Matrix.mul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (1 + skewMat X), Ring.mul_inverse_cancel _ hP, Matrix.one_mul]
  have hOm_skew : (Qᵀ * dQ)ᵀ = -(Qᵀ * dQ) := by
    rw [hOm_eq, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      transpose_ringInverse_one_add_skew hZ, skewMat_transpose]
    have hT_invM : (Ring.inverse (1 - skewMat X))ᵀ = Ring.inverse (1 + skewMat X) := by
      rw [← transpose_ringInverse_one_add_skew hZ, Matrix.transpose_transpose]
    rw [hT_invM, Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]
  have hskew_om : skewMat (omegaL X H) = Qᵀ * dQ := by
    have h1 : omegaL X H = lco (Qᵀ * dQ) := by
      rw [hOm_eq]; rfl
    rw [h1, skewMat_lco hOm_skew]
  have hdQ_eq : dQ = Q * (Qᵀ * dQ) := by
    rw [← Matrix.mul_assoc, hQ_orth', Matrix.one_mul]
  have hdQT_eq : dQᵀ = -(Qᵀ * dQ) * Qᵀ := by
    rw [← hOm_skew, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      hQ_orth', Matrix.mul_one]
  have hsym_eq : symMat ((eCoord n) (diagScale lam (omegaL X H), v)) =
      diagonal v + (Qᵀ * dQ) * diagonal lam - diagonal lam * (Qᵀ * dQ) := by
    ext i j
    simp only [symMat, eCoord, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, diagScale,
      Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [dite_eq_left hlt.le, ite_eq_right hlt.ne, zero_add]
      rw [dite_eq_left (show (TIdx.mk i j hlt.le).row < (TIdx.mk i j hlt.le).col from hlt)]
      have h1' : omegaL X H (LIdx.mk j i hlt) = (Qᵀ * dQ) j i := by
        rw [← hskew_om, skewMat, dite_eq_left hlt]
      have h2 : (Qᵀ * dQ) i j = -(Qᵀ * dQ) j i := by
        have := congrFun (congrFun hOm_skew j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        linarith
      change (lam i - lam j) * omegaL X H (LIdx.mk j i hlt) = (Qᵀ * dQ) i j * lam j - lam i * (Qᵀ * dQ) i j
      rw [h1', h2]
      ring
    · rw [dite_eq_left le_rfl, ite_eq_left rfl]
      rw [dite_eq_right (show ¬ (TIdx.mk i i le_rfl).row < (TIdx.mk i i le_rfl).col from lt_irrefl _)]
      change v i = v i + (Qᵀ * dQ) i i * lam i - lam i * (Qᵀ * dQ) i i
      ring
    · rw [dite_eq_right (not_le.mpr hgt), ite_eq_right hgt.ne', zero_add]
      rw [dite_eq_left (show (TIdx.mk j i hgt.le).row < (TIdx.mk j i hgt.le).col from hgt)]
      have h1' : omegaL X H (LIdx.mk i j hgt) = (Qᵀ * dQ) i j := by
        rw [← hskew_om, skewMat, dite_eq_left hgt]
      change (lam j - lam i) * omegaL X H (LIdx.mk i j hgt) = (Qᵀ * dQ) i j * lam j - lam i * (Qᵀ * dQ) i j
      rw [h1']
      ring
  have hmat_id : ∀ (M D V : Mat n),
      Q * (V + M * D - D * M) * Qᵀ =
        (Q * D) * (-M * Qᵀ) + (Q * V + (Q * M) * D) * Qᵀ := fun M D V => by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  change dPhiL Z W = tco ((Q * diagonal lam) * dQᵀ + (Q * diagonal v + dQ * diagonal lam) * Qᵀ)
  simp only [dPhiL, LinearMap.comp_apply, symCongL_apply, LinearEquiv.coe_coe,
    LinearMap.prodMap_apply, LinearMap.id_apply]
  change tco (Q * symMat ((eCoord n) (diagScale lam (omegaL X H), v)) * Qᵀ) =
    tco ((Q * diagonal lam) * dQᵀ + (Q * diagonal v + dQ * diagonal lam) * Qᵀ)
  rw [hsym_eq]
  congr 1
  calc Q * (diagonal v + (Qᵀ * dQ) * diagonal lam - diagonal lam * (Qᵀ * dQ)) * Qᵀ
      = (Q * diagonal lam) * (-(Qᵀ * dQ) * Qᵀ) +
          (Q * diagonal v + (Q * (Qᵀ * dQ)) * diagonal lam) * Qᵀ :=
        hmat_id (Qᵀ * dQ) (diagonal lam) (diagonal v)
    _ = (Q * diagonal lam) * dQᵀ + (Q * diagonal v + dQ * diagonal lam) * Qᵀ := by
        rw [← hdQT_eq, ← hdQ_eq]

theorem continuousOn_det_omegaL :
    ContinuousOn (fun X : LC n => |LinearMap.det (omegaL X)|)
      (Metric.closedBall (0 : LC n) (rCay n)) := by
  have hinv_add : ContinuousOn (fun X : LC n => Ring.inverse (1 + skewMat X))
      (Metric.closedBall (0 : LC n) (rCay n)) := by
    intro X hX
    have hnorm : ‖skewMat X‖ < 1 := lt_of_le_of_lt (norm_skewMat_le_half hX) (by norm_num)
    have hdiff : DifferentiableAt ℝ (fun Y : LC n => Ring.inverse (1 + skewMat Y)) X :=
      ((hasFDerivAt_const (1 : Mat n) X).add
        (skewMatL n).toContinuousLinearMap.hasFDerivAt).differentiableAt.inverse
        (isUnit_one_add_of_norm_lt_one hnorm)
    exact hdiff.continuousAt.continuousWithinAt
  have hinv_sub : ContinuousOn (fun X : LC n => Ring.inverse (1 - skewMat X))
      (Metric.closedBall (0 : LC n) (rCay n)) := by
    intro X hX
    have hnorm : ‖skewMat X‖ < 1 := lt_of_le_of_lt (norm_skewMat_le_half hX) (by norm_num)
    have hdiff : DifferentiableAt ℝ (fun Y : LC n => Ring.inverse (1 - skewMat Y)) X :=
      ((hasFDerivAt_const (1 : Mat n) X).sub
        (skewMatL n).toContinuousLinearMap.hasFDerivAt).differentiableAt.inverse
        (isUnit_one_sub_of_norm_lt_one hnorm)
    exact hdiff.continuousAt.continuousWithinAt
  have hmat : ContinuousOn (fun X : LC n => LinearMap.toMatrix' (omegaL X))
      (Metric.closedBall (0 : LC n) (rCay n)) := by
    have hpi : ∀ p q : LIdx n, ContinuousOn (fun X : LC n => LinearMap.toMatrix' (omegaL X) p q)
        (Metric.closedBall (0 : LC n) (rCay n)) := fun p q => by
      have heq : (fun X : LC n => LinearMap.toMatrix' (omegaL X) p q) =
          fun X => (-(2 : ℝ) • (Ring.inverse (1 - skewMat X) *
            skewMat (Pi.single q (1 : ℝ)) * Ring.inverse (1 + skewMat X))) p.row p.col := by
        funext X
        rw [LinearMap.toMatrix'_apply]
        rfl
      rw [heq]
      have hprod : ContinuousOn (fun X : LC n =>
          -(2 : ℝ) • (Ring.inverse (1 - skewMat X) *
            skewMat (Pi.single q (1 : ℝ)) * Ring.inverse (1 + skewMat X)))
          (Metric.closedBall (0 : LC n) (rCay n)) :=
        ((hinv_sub.mul continuousOn_const).mul hinv_add).const_smul (-(2 : ℝ))
      let evalL : Mat n →ₗ[ℝ] ℝ :=
        { toFun := fun M => M p.row p.col
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact evalL.toContinuousLinearMap.continuous.comp_continuousOn hprod
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun p q => (continuousOn_iff_continuous_domRestrict.mp (hpi p q))
  have hdet : ContinuousOn (fun X : LC n => (LinearMap.toMatrix' (omegaL X)).det)
      (Metric.closedBall (0 : LC n) (rCay n)) :=
    continuous_id.matrix_det.comp_continuousOn hmat
  have hdet' : ContinuousOn (fun X : LC n => LinearMap.det (omegaL X))
      (Metric.closedBall (0 : LC n) (rCay n)) := by
    simpa only [LinearMap.det_toMatrix'] using hdet
  exact continuous_abs.comp_continuousOn hdet'

theorem exists_bound_det_omegaL :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X ∈ Metric.closedBall (0 : LC n) (rCay n),
      |LinearMap.det (omegaL X)| ≤ M := by
  obtain ⟨Xmax, -, hmax⟩ := (isCompact_closedBall (0 : LC n) (rCay n)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (rCay_pos n).le⟩ continuousOn_det_omegaL
  exact ⟨|LinearMap.det (omegaL Xmax)|, abs_nonneg _, fun X hX => hmax hX⟩

theorem exists_finset_cover_Ksub :
    ∃ ks : Finset (Ksub n), ∀ j : Ksub n, ∃ k ∈ ks,
      ∃ X ∈ Metric.closedBall (0 : LC n) (rCay n),
        ((j : GL (Fin n) ℝ) : Mat n) = ((k : GL (Fin n) ℝ) : Mat n) * cayley X := by
  set δ : ℝ := min (1 / 2) (rCay n / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (rCay_pos n))
  let U : Set (Ksub n) := {k : Ksub n | ‖((k : GL (Fin n) ℝ) : Mat n) - 1‖ < δ}
  have hU_open : IsOpen U := by
    have hc : Continuous fun k : Ksub n => ‖((k : GL (Fin n) ℝ) : Mat n) - 1‖ :=
      ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).norm
    exact isOpen_lt hc continuous_const
  have h1_mem : (1 : Ksub n) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Subgroup.coe_one, Units.val_one, sub_self, norm_zero]
    exact hδ_pos
  have hcov : (Set.univ : Set (Ksub n)) ⊆ ⋃ k : Ksub n, (fun j : Ksub n => k⁻¹ * j) ⁻¹' U := by
    intro j _
    exact Set.mem_iUnion.mpr ⟨j, by simpa only [Set.mem_preimage, inv_mul_cancel] using h1_mem⟩
  obtain ⟨ks, hks⟩ := isCompact_univ.elim_finite_subcover
    (fun k : Ksub n => (fun j : Ksub n => k⁻¹ * j) ⁻¹' U)
    (fun k => hU_open.preimage (continuous_const.mul continuous_id)) hcov
  refine ⟨ks, fun j => ?_⟩
  have hj := hks (Set.mem_univ j)
  simp only [Set.mem_iUnion, Set.mem_preimage] at hj
  obtain ⟨k, hk_mem, hkj⟩ := hj
  obtain ⟨X, hX_mem, hX_eq⟩ := exists_cayley_eq_of_norm_sub_one_lt (k⁻¹ * j).2 hkj
  refine ⟨k, hk_mem, X, hX_mem, ?_⟩
  rw [hX_eq]
  change ((j : GL (Fin n) ℝ) : Mat n) = ((k : GL (Fin n) ℝ) : Mat n) * (((k⁻¹ * j : Ksub n) : GL (Fin n) ℝ) : Mat n)
  rw [← Units.val_mul]
  congr 1
  change (j : GL (Fin n) ℝ) = ((k * (k⁻¹ * j) : Ksub n) : GL (Fin n) ℝ)
  rw [mul_inv_cancel_left]

end Cayley

def bandR (n : ℕ) : Set (GL (Fin n) ℝ) :=
  if n = 0 then Set.univ else
    {g : GL (Fin n) ℝ | 1 ≤ |(g : Mat n).det| ∧ |(g : Mat n).det| < Real.exp n}

theorem measurableSet_bandR : MeasurableSet (bandR n) := by
  by_cases hn : n = 0
  · simp [bandR, hn]
  · simp only [bandR, ite_eq_right hn]
    exact (measurableSet_le measurable_const Units.continuous_val.matrix_det.abs.measurable).inter
      (measurableSet_lt Units.continuous_val.matrix_det.abs.measurable measurable_const)

def Dlam (n : ℕ) : Set (Fin n → ℝ) :=
  {lam : Fin n → ℝ | Antitone lam ∧ (∀ i, 0 < lam i) ∧ 1 ≤ ∏ i, lam i ∧ ∏ i, lam i < Real.exp (2 * n)}

theorem measurableSet_Dlam : MeasurableSet (Dlam n) := by
  have h1 : MeasurableSet {lam : Fin n → ℝ | Antitone lam} := by
    have heq : {lam : Fin n → ℝ | Antitone lam} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {lam : Fin n → ℝ | lam j ≤ lam i} := by
      ext lam
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Antitone]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have h2 : MeasurableSet {lam : Fin n → ℝ | ∀ i, 0 < lam i} := by
    have heq : {lam : Fin n → ℝ | ∀ i, 0 < lam i} = ⋂ i : Fin n, {lam : Fin n → ℝ | 0 < lam i} := by
      ext lam; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hprod_meas : Measurable fun lam : Fin n → ℝ => ∏ i : Fin n, lam i :=
    Finset.measurable_prod _ fun i _ => measurable_pi_apply i
  have h3 : MeasurableSet {lam : Fin n → ℝ | 1 ≤ ∏ i, lam i} :=
    measurableSet_le measurable_const hprod_meas
  have h4 : MeasurableSet {lam : Fin n → ℝ | ∏ i, lam i < Real.exp (2 * n)} :=
    measurableSet_lt hprod_meas measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem spectral_decomp_PD {S : TC n} (hS : S ∈ PDSet n) :
    ∃ (k : Ksub n) (lam : Fin n → ℝ),
      Antitone lam ∧ (∀ i, 0 < lam i) ∧
      symMat S = ((k : GL (Fin n) ℝ) : Mat n) * diagonal lam * ((k : GL (Fin n) ℝ) : Mat n)ᵀ ∧
      (symMat S).det = ∏ i, lam i := by
  have hH : (symMat S).IsHermitian := symMat_isHermitian S
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let lam : Fin n → ℝ := fun i => hH.eigenvalues₀ ⟨i.val, by simp⟩
  have hlam_anti : Antitone lam := fun i j hij =>
    hH.eigenvalues₀_antitone (show (⟨i.val, _⟩ : Fin (Fintype.card (Fin n))) ≤ ⟨j.val, _⟩ from hij)
  let U : Mat n := (hH.eigenvectorUnitary : Mat n)
  let eFin : Fin n ≃ Fin n :=
    { toFun := fun i => e.symm ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩
      invFun := fun i => ⟨(e i).val, Nat.lt_of_lt_of_eq (e i).isLt (Fintype.card_fin n)⟩
      left_inv := fun i => by
        dsimp only
        apply Fin.ext
        exact congrArg (Fin.val : Fin (Fintype.card (Fin n)) → ℕ)
          (e.apply_symm_apply ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩)
      right_inv := fun i => by
        dsimp only
        have h : (⟨(e i).val, (e i).isLt⟩ : Fin (Fintype.card (Fin n))) = e i := Fin.ext rfl
        rw [h, e.symm_apply_apply] }
  let Q : Mat n := fun i j => U i (eFin j)
  have hU_orth : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hQ_orth : Qᵀ * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hU_orth (eFin a)) (eFin b)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Matrix.transpose_apply, Equiv.apply_eq_iff_eq] at h1
    change ∑ x : Fin n, U x (eFin a) * U x (eFin b) = if a = b then 1 else 0
    exact h1
  have hQ_det_ne : Q.det ≠ 0 := by
    have h := congrArg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  let kQ : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det_ne
  have hkQ_mem : kQ ∈ Ksub n := hQ_orth
  have hS_eq : symMat S = Q * diagonal lam * Qᵀ := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hU_spec : symMat S = U * diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_def] using hspec
    rw [hU_spec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [Q]
    refine (Fintype.sum_equiv eFin
      (fun a => U i (eFin a) * lam a * U j (eFin a))
      (fun m => U i m * hH.eigenvalues m * U j m) fun a => ?_).symm
    have hlam_eq : lam a = hH.eigenvalues (eFin a) := by
      simp only [lam, Matrix.IsHermitian.eigenvalues]
      exact congrArg hH.eigenvalues₀
        (e.apply_symm_apply ⟨a.val, by rw [Fintype.card_fin]; exact a.isLt⟩).symm
    rw [hlam_eq]
  have hlam_pos : ∀ i : Fin n, 0 < lam i := by
    intro i
    let v : Fin n → ℝ := Q *ᵥ Pi.single i (1 : ℝ)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrArg (Qᵀ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have h2 := congrFun h1 i
      simp at h2
    have hpos := hS.dotProduct_mulVec_pos hv_ne
    have hqv : star v ⬝ᵥ (symMat S *ᵥ v) = lam i := by
      rw [hS_eq]
      have h1 : (Q * diagonal lam * Qᵀ) *ᵥ v = Q *ᵥ (diagonal lam *ᵥ Pi.single i (1 : ℝ)) := by
        simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hQ_orth, Matrix.mul_one]
      rw [h1, star_trivial]
      calc (Q *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (Q *ᵥ (diagonal lam *ᵥ Pi.single i (1 : ℝ)))
          = (Pi.single i (1 : ℝ) ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ (diagonal lam *ᵥ Pi.single i (1 : ℝ))) := by
            rw [Matrix.vecMul_transpose]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ (diagonal lam *ᵥ Pi.single i (1 : ℝ)))) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = Pi.single i (1 : ℝ) ⬝ᵥ (diagonal lam *ᵥ Pi.single i (1 : ℝ)) := by
            rw [Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
        _ = lam i := by
            rw [Matrix.diagonal_mulVec_single, mul_one, dotProduct_single, Pi.single_eq_same,
              one_mul]
    rwa [hqv] at hpos
  have hdet_eq : (symMat S).det = ∏ i, lam i := by
    rw [hS_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hq2 : Q.det * Q.det = 1 := by
      have h := congrArg Matrix.det hQ_orth
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    calc Q.det * (∏ i, lam i) * Q.det = (Q.det * Q.det) * ∏ i, lam i := by ring
      _ = ∏ i, lam i := by rw [hq2, one_mul]
  exact ⟨⟨kQ, hkQ_mem⟩, lam, hlam_anti, hlam_pos, hS_eq, hdet_eq⟩

theorem lintegral_fin_prod_eq_prod :
    ∀ (k : ℕ) (f : Fin k → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ u : Fin k → ℝ, (∏ i : Fin k, f i (u i)) ∂volume =
        ∏ i : Fin k, ∫⁻ x : ℝ, f i x ∂volume
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  | k + 1, f, hf => by
    have hmp0 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)
        volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) 0
    rw [← hmp0.symm.lintegral_comp
      (f := fun u : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (u i))
      (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i))]
    have heq : (fun p : ℝ × (Fin k → ℝ) =>
        ∏ i : Fin (k + 1), f i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p i)) =
        fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := by
      funext p
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    rw [heq, lintegral_prod_mul (f := f 0) (g := fun v : Fin k → ℝ => ∏ i : Fin k, f i.succ (v i))
      (hf 0).aemeasurable
      (Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
      lintegral_fin_prod_eq_prod k (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

theorem measurable_ringInverse_mat (n : ℕ) :
    Measurable (Ring.inverse : Mat n → Mat n) := by
  classical
  let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℝ)
  have hu_open : IsOpen {A : Mat n | IsUnit A} := Units.isOpen
  have hcont_on : ContinuousOn (Ring.inverse : Mat n → Mat n) {A : Mat n | IsUnit A} :=
    fun A hA => (differentiableAt_inverse (𝕜 := ℝ) hA).continuousAt.continuousWithinAt
  have heq : (Ring.inverse : Mat n → Mat n) =
      {A : Mat n | IsUnit A}.piecewise Ring.inverse 0 := by
    funext A
    by_cases hA : IsUnit A
    · exact (Set.piecewise_eq_of_mem {B : Mat n | IsUnit B} Ring.inverse 0 hA).symm
    · rw [Set.piecewise_eq_of_notMem {B : Mat n | IsUnit B} Ring.inverse 0 hA,
        Ring.inverse_non_unit _ hA]
      rfl
  rw [heq]
  exact hcont_on.measurable_piecewise continuous_zero.continuousOn hu_open.measurableSet

theorem measurable_phiCartan (n : ℕ) : Measurable (phiCartan (n := n)) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
  have hinv_meas := measurable_ringInverse_mat n
  have hX_meas : Measurable fun Z : TC n => skewMat ((eCoord n).symm Z).1 :=
    (skewMatL n).continuous_of_finiteDimensional.measurable.comp
      (measurable_fst.comp (eCoord n).symm.toLinearMap.continuous_of_finiteDimensional.measurable)
  have hC_meas : Measurable fun Z : TC n => cayley ((eCoord n).symm Z).1 :=
    (measurable_const.sub hX_meas).mul (hinv_meas.comp (measurable_const.add hX_meas))
  have hD_meas : Measurable fun Z : TC n => diagonal ((eCoord n).symm Z).2 := by
    rw [Matrix.measurable_iff]; intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact (measurable_pi_apply i).comp
        (measurable_snd.comp (eCoord n).symm.toLinearMap.continuous_of_finiteDimensional.measurable)
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact measurable_const
  have hCT_meas : Measurable fun Z : TC n => (cayley ((eCoord n).symm Z).1)ᵀ := by
    rw [Matrix.measurable_iff]; intro i j
    exact (Matrix.measurable_apply (i := j) (j := i)).comp hC_meas
  exact (tcoL n).continuous_of_finiteDimensional.measurable.comp ((hC_meas.mul hD_meas).mul hCT_meas)

theorem measurable_det_dPhiL (n : ℕ) :
    Measurable fun Z : TC n => ENNReal.ofReal |(dPhiL Z).det| := by
  have hinv_meas := measurable_ringInverse_mat n
  have hX_meas : Measurable fun Z : TC n => skewMat ((eCoord n).symm Z).1 :=
    (skewMatL n).continuous_of_finiteDimensional.measurable.comp
      (measurable_fst.comp (eCoord n).symm.toLinearMap.continuous_of_finiteDimensional.measurable)
  have hinv_sub_meas : Measurable fun Z : TC n => Ring.inverse (1 - skewMat ((eCoord n).symm Z).1) :=
    hinv_meas.comp (measurable_const.sub hX_meas)
  have hinv_add_meas : Measurable fun Z : TC n => Ring.inverse (1 + skewMat ((eCoord n).symm Z).1) :=
    hinv_meas.comp (measurable_const.add hX_meas)
  have hcont_c : Measurable fun Z : TC n => cayley ((eCoord n).symm Z).1 := by
    let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
    exact (measurable_const.sub hX_meas).mul hinv_add_meas
  have hlam_meas : Measurable fun Z : TC n => ((eCoord n).symm Z).2 :=
    measurable_snd.comp (eCoord n).symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have htr_c : Measurable fun Z : TC n => (cayley ((eCoord n).symm Z).1)ᵀ := by
    rw [Matrix.measurable_iff]
    intro i j
    exact (Matrix.measurable_apply (i := j) (j := i)).comp hcont_c
  have hmat_meas : Measurable fun Z : TC n => LinearMap.toMatrix' (dPhiL Z) := by
    rw [Matrix.measurable_iff]
    intro p q
    have h1 : ∀ Z : TC n, LinearMap.toMatrix' (dPhiL Z) p q =
        dPhiL Z (Pi.single q (1 : ℝ)) p := fun Z => by rw [LinearMap.toMatrix'_apply]
    simp_rw [h1]
    have hom_meas : Measurable fun Z : TC n =>
        omegaL ((eCoord n).symm Z).1 ((eCoord n).symm (Pi.single q (1 : ℝ))).1 := by
      let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℝ)
      exact (lcoL n).continuous_of_finiteDimensional.measurable.comp
        (((hinv_sub_meas.mul measurable_const).mul hinv_add_meas).const_smul (-(2 : ℝ)))
    have hds_meas : Measurable fun Z : TC n =>
        diagScale ((eCoord n).symm Z).2
          (omegaL ((eCoord n).symm Z).1 ((eCoord n).symm (Pi.single q (1 : ℝ))).1) := by
      rw [measurable_pi_iff]
      intro r
      exact (((measurable_pi_apply r.col).comp hlam_meas).sub
        ((measurable_pi_apply r.row).comp hlam_meas)).mul
        ((measurable_pi_apply r).comp hom_meas)
    have hs_meas : Measurable fun Z : TC n =>
        symMat ((eCoord n) (diagScale ((eCoord n).symm Z).2
          (omegaL ((eCoord n).symm Z).1 ((eCoord n).symm (Pi.single q (1 : ℝ))).1),
          ((eCoord n).symm (Pi.single q (1 : ℝ))).2)) :=
      continuous_symMat.measurable.comp
        ((eCoord n).toLinearMap.continuous_of_finiteDimensional.measurable.comp
          (hds_meas.prodMk measurable_const))
    have hprod_meas : Measurable fun Z : TC n =>
        cayley ((eCoord n).symm Z).1 *
          symMat ((eCoord n) (diagScale ((eCoord n).symm Z).2
            (omegaL ((eCoord n).symm Z).1 ((eCoord n).symm (Pi.single q (1 : ℝ))).1),
            ((eCoord n).symm (Pi.single q (1 : ℝ))).2)) *
          (cayley ((eCoord n).symm Z).1)ᵀ := by
      let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
      exact (hcont_c.mul hs_meas).mul htr_c
    exact (Matrix.measurable_apply (i := p.row) (j := p.col)).comp hprod_meas
  have hdet_eq : (fun Z : TC n => ENNReal.ofReal |(dPhiL Z).det|) =
      fun Z => ENNReal.ofReal |(LinearMap.toMatrix' (dPhiL Z)).det| := by
    funext Z; rw [LinearMap.det_toMatrix']
  rw [hdet_eq]
  exact ENNReal.measurable_ofReal.comp
    (continuous_id.matrix_det.abs.measurable.comp hmat_meas)

def HlamFn (m : ℕ) (ε : ℝ) (lam : Fin (m + 1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i : Fin (m + 1), lam i) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
    (∏ p : LIdx (m + 1), (lam p.col - lam p.row)) *
    (XiR (m + 1) (aGL fun i => Real.sqrt (lam i))) ^ (2 + ε))

theorem measurable_HlamFn (m : ℕ) (ε : ℝ) : Measurable (HlamFn m ε) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have h1 : Measurable fun lam : Fin (m + 1) → ℝ =>
      (∏ i : Fin (m + 1), lam i) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) :=
    (Finset.measurable_prod _ fun i _ => measurable_pi_apply i).pow_const _
  have h2 : Measurable fun lam : Fin (m + 1) → ℝ =>
      ∏ p : LIdx (m + 1), (lam p.col - lam p.row) :=
    Finset.measurable_prod _ fun p _ =>
      (measurable_pi_apply p.col).sub (measurable_pi_apply p.row)
  have ha_meas : Measurable fun lam : Fin (m + 1) → ℝ => aGL fun i => Real.sqrt (lam i) := by
    rw [← measurableEmbedding_ev.measurable_comp_iff]
    have heq : (ev ∘ fun lam : Fin (m + 1) → ℝ => aGL fun i => Real.sqrt (lam i)) =
        fun lam i j => if h : (∀ k, Real.sqrt (lam k) ≠ 0) then
          if i = j then Real.sqrt (lam i) else 0
        else if i = j then 1 else 0 := by
      funext lam i j
      simp only [Function.comp, ev, aGL]
      by_cases h : ∀ k, Real.sqrt (lam k) ≠ 0
      · rw [dite_eq_left h, dite_eq_left h]
        simp [Matrix.diagonal_apply]
      · rw [dite_eq_right h, dite_eq_right h]
        simp [Matrix.one_apply]
    rw [heq]
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · have hset : {lam : Fin (m + 1) → ℝ | ∀ k, Real.sqrt (lam k) ≠ 0} =
          ⋂ k : Fin (m + 1), {lam | Real.sqrt (lam k) ≠ 0} := by ext lam; simp
      rw [hset]
      exact MeasurableSet.iInter fun k =>
        (isClosed_eq (Real.continuous_sqrt.comp (continuous_apply k)) continuous_const).measurableSet.compl
    · by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        exact Real.continuous_sqrt.measurable.comp (measurable_pi_apply i)
      · simp only [ite_eq_right hij]
        exact measurable_const
  have h3 : Measurable fun lam : Fin (m + 1) → ℝ =>
      (XiR (m + 1) (aGL fun i => Real.sqrt (lam i))) ^ (2 + ε) :=
    (continuous_XiR.measurable.comp ha_meas).pow_const _
  exact (h1.mul h2).mul h3

theorem lintegral_Dt_deltaB_lt_top (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in {t : Fin (m + 1) → ℝ |
        Antitone t ∧ 0 ≤ ∑ i : Fin (m + 1), t i ∧ ∑ i : Fin (m + 1), t i < ((m + 1 : ℕ) : ℝ)},
      ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4))) ∂volume < ⊤ := by
  set Dt : Set (Fin (m + 1) → ℝ) :=
    {t | Antitone t ∧ 0 ≤ ∑ i : Fin (m + 1), t i ∧ ∑ i : Fin (m + 1), t i < ((m + 1 : ℕ) : ℝ)}
  have hDt_meas : MeasurableSet Dt := by
    have h1 : MeasurableSet {t : Fin (m + 1) → ℝ | Antitone t} := by
      have heq : {t : Fin (m + 1) → ℝ | Antitone t} =
          ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), ⋂ (_ : i ≤ j), {t | t j ≤ t i} := by
        ext t; simp [Antitone]
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
    have hsum_meas : Measurable fun t : Fin (m + 1) → ℝ => ∑ i : Fin (m + 1), t i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    exact h1.inter ((measurableSet_le measurable_const hsum_meas).inter
      (measurableSet_lt hsum_meas measurable_const))
  let Lroot : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun t k =>
        if h : k.val < m then
          t ⟨k.val, by omega⟩ - t ⟨k.val + 1, by omega⟩
        else
          ∑ i : Fin (m + 1), t i
      map_add' := fun t₁ t₂ => by
        funext k
        simp only [Pi.add_apply]
        split_ifs
        · ring
        · rw [Finset.sum_add_distrib]
      map_smul' := fun c t => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · ring
        · rw [Finset.mul_sum] }
  have hLroot_inj : Function.Injective Lroot := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hstep : ∀ k : ℕ, (hk : k ≤ m) → t ⟨k, by omega⟩ = t ⟨0, Nat.succ_pos m⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk1 : k < m := by omega
        have h0 := congrFun ht ⟨k, by omega⟩
        simp only [Lroot, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hk1, Pi.zero_apply] at h0
        have heq : t ⟨k + 1, by omega⟩ = t ⟨k, by omega⟩ := by linarith
        rw [heq, ih hk1.le]
    have hall : ∀ i : Fin (m + 1), t i = t 0 := fun i => hstep i.val (Nat.lt_succ_iff.mp i.isLt)
    have hsum0 := congrFun ht (Fin.last m)
    simp only [Lroot, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last, lt_irrefl, dite_false,
      Pi.zero_apply] at hsum0
    simp_rw [hall] at hsum0
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum0
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have ht0 : t 0 = 0 := (mul_eq_zero.mp hsum0).resolve_left hm_ne
    funext i
    rw [hall i, ht0]
    rfl
  have hLroot_det_ne : LinearMap.det Lroot ≠ 0 := by
    let eL : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      LinearEquiv.ofBijective Lroot
        ⟨hLroot_inj, (LinearMap.injective_iff_surjective (f := Lroot)).mp hLroot_inj⟩
    have hmul : LinearMap.det Lroot * LinearMap.det eL.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hc : Lroot.comp eL.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro x; exact eL.apply_symm_apply x
      rw [hc, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  have habel : ∀ t : Fin (m + 1) → ℝ,
      ∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℝ) - 1 - 2 * (i.val : ℝ)) * t i =
        ∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) *
          (t k.castSucc - t k.succ) := by
    intro t
    have hsplit : ∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) *
          (t k.castSucc - t k.succ) =
        (∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) * t k.castSucc) -
        (∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) * t k.succ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have hA : ∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) * t k.castSucc =
        ∑ i : Fin (m + 1),
          (if h : i.val < m then (((i.val : ℝ) + 1) * ((m : ℝ) - (i.val : ℝ))) * t i else 0) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, dite_true, Fin.val_last, lt_irrefl, dite_false,
        add_zero]
    have hB : ∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) * t k.succ =
        ∑ i : Fin (m + 1),
          (if h : 0 < i.val then ((i.val : ℝ) * ((m : ℝ) + 1 - (i.val : ℝ))) * t i else 0) := by
      rw [Fin.sum_univ_succ]
      split_ifs with h0
      · exact absurd h0 (by simp)
      · rw [zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.val_succ, Nat.succ_pos, dite_true]
        push_cast
        ring
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i.val < m <;> by_cases h2 : 0 < i.val
    · rw [dite_eq_left h1, dite_eq_left h2]; push_cast; ring
    · have hi0 : (i.val : ℝ) = 0 := by exact_mod_cast (show i.val = 0 by omega)
      rw [dite_eq_left h1, dite_eq_right h2, hi0]; push_cast; ring
    · have him : (i.val : ℝ) = (m : ℝ) := by
        exact_mod_cast (show i.val = m by have := i.isLt; omega)
      rw [dite_eq_right h1, dite_eq_left h2, him]; push_cast; ring
    · have hm0 : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by have := i.isLt; omega)
      have hi0 : (i.val : ℝ) = 0 := by exact_mod_cast (show i.val = 0 by omega)
      rw [dite_eq_right h1, dite_eq_right h2]
      push_cast
      rw [hm0, hi0]
      ring
  let gCoord : Fin (m + 1) → ℝ → ℝ≥0∞ := fun i x =>
    if i = Fin.last m then
      (Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x
    else
      (Ici (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-(ε / 4) * y))) x
  have hgCoord_meas : ∀ i : Fin (m + 1), Measurable (gCoord i) := fun i => by
    dsimp only [gCoord]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ico
    · exact (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).indicator
        measurableSet_Ici
  have hdt_bound : ∀ t : Fin (m + 1) → ℝ,
      Dt.indicator (fun t => ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4)))) t ≤
        ∏ i : Fin (m + 1), gCoord i (Lroot t i) := by
    intro t
    by_cases ht : t ∈ Dt
    · rw [Set.indicator_of_mem ht]
      have hL_ge : ∀ k : Fin m, 0 ≤ Lroot t k.castSucc := fun k => by
        simp only [Lroot, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, dite_eq_left k.isLt]
        exact sub_nonneg.mpr (ht.1 (show (⟨k.val, _⟩ : Fin (m + 1)) ≤ ⟨k.val + 1, _⟩ from
          by simp [Fin.le_def]))
      have hL_last : Lroot t (Fin.last m) ∈ Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ) := by
        simp only [Lroot, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last, lt_irrefl, dite_false]
        exact ⟨ht.2.1, ht.2.2⟩
      have hprod_eval : ∏ i : Fin (m + 1), gCoord i (Lroot t i) =
          ENNReal.ofReal (Real.exp (-(ε / 4) * ∑ k : Fin m, Lroot t k.castSucc)) := by
        rw [Fin.prod_univ_castSucc]
        have hlast : gCoord (Fin.last m) (Lroot t (Fin.last m)) = 1 := by
          simp only [gCoord, ite_true]
          exact Set.indicator_of_mem hL_last _
        rw [hlast, mul_one]
        have hcast : ∀ k : Fin m, gCoord k.castSucc (Lroot t k.castSucc) =
            ENNReal.ofReal (Real.exp (-(ε / 4) * Lroot t k.castSucc)) := fun k => by
          simp only [gCoord, ite_eq_right (Fin.castSucc_ne_last k)]
          exact Set.indicator_of_mem (Set.mem_Ici.mpr (hL_ge k)) _
        simp_rw [hcast]
        rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le,
          ← Real.exp_sum, Finset.mul_sum]
      rw [hprod_eval]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdelta_eq : deltaB (fun i => Real.exp (t i)) =
          Real.exp (∑ i : Fin (m + 1), (((m + 1 : ℕ) : ℝ) - 1 - 2 * (i.val : ℝ)) * t i) := by
        rw [← modCharR_aGL (fun i => Real.exp_pos (t i))]
        unfold modCharR
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [aGL_val (fun j => (Real.exp_pos (t j)).ne'), Matrix.diagonal_apply_eq,
          ← Real.exp_mul, mul_comm]
      rw [hdelta_eq, ← Real.exp_mul, habel t]
      refine Real.exp_le_exp.mpr ?_
      have hsum_ge : ∑ k : Fin m, Lroot t k.castSucc ≤
          ∑ k : Fin m, (((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ))) *
            (t k.castSucc - t k.succ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hcoeff : (1 : ℝ) ≤ ((k.val : ℝ) + 1) * ((m : ℝ) - (k.val : ℝ)) := by
          have h1 : (1 : ℝ) ≤ (k.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
          have h2 : (1 : ℝ) ≤ (m : ℝ) - (k.val : ℝ) := by
            have hk : k.val + 1 ≤ m := k.isLt
            have hk' : ((k.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hk
            linarith
          nlinarith
        have hdiff_eq : Lroot t k.castSucc = t k.castSucc - t k.succ := by
          simp only [Lroot, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc, dite_eq_left k.isLt]
          rfl
        rw [hdiff_eq]
        have hnn : 0 ≤ t k.castSucc - t k.succ := by rw [← hdiff_eq]; exact hL_ge k
        nlinarith
      nlinarith
    · rw [Set.indicator_of_notMem ht]
      exact bot_le
  have hprod_lt_top : ∫⁻ u : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), gCoord i (u i)) ∂volume < ⊤ := by
    rw [lintegral_fin_prod_eq_prod (m + 1) gCoord hgCoord_meas]
    refine ENNReal.prod_lt_top fun i _ => ?_
    dsimp only [gCoord]
    by_cases hi : i = Fin.last m
    · simp_rw [ite_eq_left hi]
      rw [lintegral_indicator_const measurableSet_Ico, one_mul, Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    · simp_rw [ite_eq_right hi]
      rw [lintegral_indicator measurableSet_Ici]
      have hIci_eq : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(ε / 4) * x)) ∂volume =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(ε / 4) * x)) ∂volume :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
      rw [hIci_eq]
      have hint := integrableOn_exp_mul_Ioi (a := -(ε / 4)) (by linarith) 0
      have heq : (fun x : ℝ => ENNReal.ofReal (Real.exp (-(ε / 4) * x))) =
          fun x : ℝ => ‖Real.exp (-(ε / 4) * x)‖ₑ := by
        funext x
        rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      rw [heq]
      exact hint.2
  rw [← lintegral_indicator hDt_meas]
  calc ∫⁻ t : Fin (m + 1) → ℝ,
          Dt.indicator (fun t => ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4)))) t ∂volume
      ≤ ∫⁻ t : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), gCoord i (Lroot t i)) ∂volume :=
        lintegral_mono hdt_bound
    _ = ENNReal.ofReal |LinearMap.det Lroot|⁻¹ *
          ∫⁻ u : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), gCoord i (u i)) ∂volume := by
        have hmeas_prod : Measurable fun u : Fin (m + 1) → ℝ =>
            ∏ i : Fin (m + 1), gCoord i (u i) :=
          Finset.measurable_prod Finset.univ fun i _ =>
            (hgCoord_meas i).comp (measurable_pi_apply i)
        have hmap := lintegral_map hmeas_prod
          Lroot.continuous_of_finiteDimensional.measurable (μ := (volume : Measure (Fin (m + 1) → ℝ)))
        rw [map_linearMap_addHaar_eq_smul_addHaar volume hLroot_det_ne,
          lintegral_smul_measure, smul_eq_mul, abs_inv] at hmap
        exact hmap.symm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprod_lt_top

theorem lintegral_Dlam_weight_eq (m : ℕ) (t : Fin (m + 1) → ℝ) :
    (∏ i : Fin (m + 1), Real.exp (2 * t i)) *
      (∏ i : Fin (m + 1), Real.exp (2 * t i)) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
      ∏ p : LIdx (m + 1), Real.exp (2 * t p.col) =
    deltaB (fun i => Real.exp (t i)) := by
  let a : Fin (m + 1) → ℝ := fun i => Real.exp (t i)
  have ha_pos : ∀ i, 0 < a i := fun i => Real.exp_pos (t i)
  have hprod_col : ∏ p : LIdx (m + 1), Real.exp (2 * t p.col) =
      ∏ i : Fin (m + 1), Real.exp (2 * ((m : ℝ) - i.val) * t i) := by
    have h1 : ∀ p : LIdx (m + 1), Real.exp (2 * t p.col) =
        ∏ i : Fin (m + 1), if p.col = i then Real.exp (2 * t i) else 1 := fun p => by
      rw [Finset.prod_ite_eq Finset.univ p.col (fun i => Real.exp (2 * t i)),
        ite_eq_left (Finset.mem_univ _)]
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : (Finset.univ.filter fun p : LIdx (m + 1) => p.col = i).card = m - i.val := by
      let e : Fin (m - i.val) ≃
          {p : LIdx (m + 1) // p ∈ Finset.univ.filter fun p : LIdx (m + 1) => p.col = i} :=
        { toFun := fun k => ⟨LIdx.mk ⟨i.val + 1 + k.val, by omega⟩ i
            (by simp [Fin.lt_def]; omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          invFun := fun p => ⟨p.1.row.val - (i.val + 1), by
            have hci_val : p.1.col.val = i.val := congrArg Fin.val (Finset.mem_filter.mp p.2).2
            have hlt : p.1.col.val < p.1.row.val := p.1.col_lt_row
            have hr := p.1.row.isLt
            omega⟩
          left_inv := fun k => by ext; simp [LIdx.row, LIdx.mk]
          right_inv := fun p => by
            apply Subtype.ext; apply Subtype.ext; apply ofLex.injective
            have hci := (Finset.mem_filter.mp p.2).2
            have hci_val : p.1.col.val = i.val := congrArg Fin.val hci
            have hlt : p.1.col.val < p.1.row.val := p.1.col_lt_row
            exact Prod.ext (Fin.ext (by
              change i.val + 1 + (p.1.row.val - (i.val + 1)) = p.1.row.val
              omega)) hci.symm }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    rw [hcard, ← Real.exp_nat_mul]
    congr 1
    have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    ring
  have hprod_pos : 0 < ∏ i : Fin (m + 1), Real.exp (2 * t i) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  have hpow1 : (∏ i : Fin (m + 1), Real.exp (2 * t i)) *
      (∏ i : Fin (m + 1), Real.exp (2 * t i)) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) =
      ∏ i : Fin (m + 1), Real.exp (-(m : ℝ) * t i) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (∏ i : Fin (m + 1), Real.exp (2 * t i))]
    rw [← Real.rpow_add hprod_pos,
      ← Real.finsetProd_rpow Finset.univ (fun i => Real.exp (2 * t i))
        (fun i _ => (Real.exp_pos _).le)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.exp_mul]
    congr 1
    push_cast
    ring
  rw [hpow1, hprod_col, ← Finset.prod_mul_distrib, ← modCharR_aGL ha_pos]
  unfold modCharR
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [aGL_val (fun j => (ha_pos j).ne'), Matrix.diagonal_apply_eq, ← Real.exp_add]
  simp only [a, ← Real.exp_mul]
  congr 1
  push_cast
  ring

theorem lintegral_Dlam_lt_top (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume < ⊤ := by
  set η : ℝ := ε / (2 * (2 + ε))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨Cxi, hCxi_pos, hXi_bound⟩ := XiR_le_deltaB_rpow (n := m + 1) hη_pos
  have hHlam_meas : Measurable (HlamFn m ε) := measurable_HlamFn m ε
  let exp2 : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun t i => Real.exp (2 * t i)
  set Dt : Set (Fin (m + 1) → ℝ) :=
    {t | Antitone t ∧ 0 ≤ ∑ i : Fin (m + 1), t i ∧ ∑ i : Fin (m + 1), t i < ((m + 1 : ℕ) : ℝ)}
  have hDt_meas : MeasurableSet Dt := by
    have h1 : MeasurableSet {t : Fin (m + 1) → ℝ | Antitone t} := by
      have heq : {t : Fin (m + 1) → ℝ | Antitone t} =
          ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), ⋂ (_ : i ≤ j), {t | t j ≤ t i} := by
        ext t; simp [Antitone]
      rw [heq]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
    have hsum_meas : Measurable fun t : Fin (m + 1) → ℝ => ∑ i : Fin (m + 1), t i :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    exact h1.inter ((measurableSet_le measurable_const hsum_meas).inter
      (measurableSet_lt hsum_meas measurable_const))
  have hexp2_img : Dlam (m + 1) ⊆ exp2 '' Dt := by
    intro lam hlam
    refine ⟨fun i => Real.log (lam i) / 2, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        exact div_le_div_of_nonneg_right (Real.log_le_log (hlam.2.1 j) (hlam.1 hij)) (by norm_num)
      · have hlog : ∑ i : Fin (m + 1), Real.log (lam i) = Real.log (∏ i : Fin (m + 1), lam i) :=
          (Real.log_prod fun i _ => (hlam.2.1 i).ne').symm
        rw [← Finset.sum_div, hlog]
        exact div_nonneg (Real.log_nonneg hlam.2.2.1) (by norm_num)
      · have hlog : ∑ i : Fin (m + 1), Real.log (lam i) = Real.log (∏ i : Fin (m + 1), lam i) :=
          (Real.log_prod fun i _ => (hlam.2.1 i).ne').symm
        rw [← Finset.sum_div, hlog, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hlt := Real.log_lt_log (Finset.prod_pos fun i _ => hlam.2.1 i) hlam.2.2.2
        rw [Real.log_exp] at hlt
        linarith
    · funext i
      simp only [exp2]
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (hlam.2.1 i)]
  let dExp2 : (Fin (m + 1) → ℝ) → ((Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) := fun t =>
    ContinuousLinearMap.pi fun i =>
      (2 * Real.exp (2 * t i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i
  have hexp2_fderiv : ∀ t : Fin (m + 1) → ℝ, HasFDerivAt exp2 (dExp2 t) t := fun t => by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have h0 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 (t i) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (t i)).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * t i)) (t i) := by
      have h := (Real.hasDerivAt_exp (2 * t i)).comp (t i) h0
      rw [mul_comm] at h
      exact h
    have h2 := h1.hasFDerivAt.comp t
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i).hasFDerivAt
    have hderiv_eq : (2 * Real.exp (2 * t i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i =
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.exp (2 * t i))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.proj_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [hderiv_eq]
    exact h2
  have hdet_dExp2 : ∀ t : Fin (m + 1) → ℝ,
      (dExp2 t).det = (2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), Real.exp (2 * t i) := fun t => by
    change LinearMap.det (dExp2 t).toLinearMap = _
    rw [← LinearMap.det_toMatrix']
    have hdiag : LinearMap.toMatrix' (dExp2 t).toLinearMap =
        diagonal fun i : Fin (m + 1) => 2 * Real.exp (2 * t i) := by
      ext i j
      rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
      simp only [dExp2, ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
        _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hstep_exp : ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume ≤
      ∫⁻ t in Dt, ENNReal.ofReal |(dExp2 t).det| * HlamFn m ε (exp2 t) ∂volume := by
    calc ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume
        ≤ ∫⁻ lam in exp2 '' Dt, HlamFn m ε lam ∂volume := lintegral_mono_set hexp2_img
      _ ≤ ∫⁻ t in Dt, ENNReal.ofReal |(dExp2 t).det| * HlamFn m ε (exp2 t) ∂volume :=
          setLIntegral_image_le_lintegral_abs_det_fderiv_mul volume hDt_meas
            (fun t _ => (hexp2_fderiv t).hasFDerivWithinAt) hHlam_meas
  have hpt_t : ∀ t ∈ Dt,
      ENNReal.ofReal |(dExp2 t).det| * HlamFn m ε (exp2 t) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * Cxi ^ (2 + ε)) *
          ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4))) := by
    intro t ht
    let a : Fin (m + 1) → ℝ := fun i => Real.exp (t i)
    have ha_pos : ∀ i, 0 < a i := fun i => Real.exp_pos (t i)
    have ha_anti : Antitone a := fun i j hij => Real.exp_le_exp.mpr (ht.1 hij)
    have hsqrt_eq : (fun i : Fin (m + 1) => Real.sqrt (exp2 t i)) = a := by
      funext i
      simp only [exp2, a]
      rw [show 2 * t i = t i + t i by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hdet_pos : 0 < (2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), Real.exp (2 * t i) :=
      mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun i _ => Real.exp_pos _)
    have hdiff_le : ∏ p : LIdx (m + 1), (Real.exp (2 * t p.col) - Real.exp (2 * t p.row)) ≤
        ∏ p : LIdx (m + 1), Real.exp (2 * t p.col) := by
      refine Finset.prod_le_prod₀ (fun p _ => sub_nonneg.mpr (Real.exp_le_exp.mpr (by
        linarith [ht.1 p.col_lt_row.le]))) (fun p _ => by linarith [Real.exp_pos (2 * t p.row)])
    have hweight_eq := lintegral_Dlam_weight_eq m t
    have hXi_le : (XiR (m + 1) (aGL a)) ^ (2 + ε) ≤
        Cxi ^ (2 + ε) * (deltaB a) ^ (-(1 - η) * (2 + ε) / 2) := by
      calc (XiR (m + 1) (aGL a)) ^ (2 + ε)
          ≤ (Cxi * (deltaB a) ^ (-(1 - η) / 2)) ^ (2 + ε) :=
            Real.rpow_le_rpow (XiR_pos _).le (hXi_bound a ha_pos ha_anti) (by linarith)
        _ = Cxi ^ (2 + ε) * ((deltaB a) ^ (-(1 - η) / 2)) ^ (2 + ε) :=
            Real.mul_rpow hCxi_pos.le (Real.rpow_nonneg (deltaB_pos ha_pos).le _)
        _ = Cxi ^ (2 + ε) * (deltaB a) ^ (-(1 - η) * (2 + ε) / 2) := by
            rw [← Real.rpow_mul (deltaB_pos ha_pos).le]
            congr 2; ring
    have hexp_comb : 1 + (-(1 - η) * (2 + ε) / 2) = -(ε / 4) := by
      have h2e : (2 : ℝ) + ε ≠ 0 := by linarith
      unfold η
      field_simp
      ring
    rw [hdet_dExp2, abs_of_pos hdet_pos]
    simp only [HlamFn, hsqrt_eq]
    rw [← ENNReal.ofReal_mul hdet_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_pos : 0 < ∏ i : Fin (m + 1), Real.exp (2 * t i) :=
      Finset.prod_pos fun i _ => Real.exp_pos _
    calc ((2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), Real.exp (2 * t i)) *
          ((∏ i : Fin (m + 1), Real.exp (2 * t i)) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
            (∏ p : LIdx (m + 1), (Real.exp (2 * t p.col) - Real.exp (2 * t p.row))) *
            XiR (m + 1) (aGL a) ^ (2 + ε))
        = (2 : ℝ) ^ (m + 1) *
            ((∏ i : Fin (m + 1), Real.exp (2 * t i)) *
              (∏ i : Fin (m + 1), Real.exp (2 * t i)) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
              ∏ p : LIdx (m + 1), (Real.exp (2 * t p.col) - Real.exp (2 * t p.row))) *
            XiR (m + 1) (aGL a) ^ (2 + ε) := by ring
      _ ≤ (2 : ℝ) ^ (m + 1) *
            ((∏ i : Fin (m + 1), Real.exp (2 * t i)) *
              (∏ i : Fin (m + 1), Real.exp (2 * t i)) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
              ∏ p : LIdx (m + 1), Real.exp (2 * t p.col)) *
            (Cxi ^ (2 + ε) * (deltaB a) ^ (-(1 - η) * (2 + ε) / 2)) := by
          refine mul_le_mul ?_ hXi_le (Real.rpow_nonneg (XiR_pos _).le _) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          exact mul_le_mul_of_nonneg_left hdiff_le
            (mul_nonneg hprod_pos.le (Real.rpow_nonneg hprod_pos.le _))
      _ = (2 : ℝ) ^ (m + 1) * Cxi ^ (2 + ε) *
            (deltaB a * (deltaB a) ^ (-(1 - η) * (2 + ε) / 2)) := by
          rw [hweight_eq]; ring
      _ = (2 : ℝ) ^ (m + 1) * Cxi ^ (2 + ε) * (deltaB a) ^ (-(ε / 4)) := by
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one (deltaB a)]
          rw [← Real.rpow_add (deltaB_pos ha_pos), hexp_comb]
  have hmeas_db : Measurable fun t : Fin (m + 1) → ℝ =>
      ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4))) := by
    simp_rw [deltaB_eq_prod fun i => Real.exp_pos _]
    exact ENNReal.measurable_ofReal.comp
      ((Finset.measurable_prod Finset.univ fun i _ =>
        (Real.continuous_exp.measurable.comp (measurable_pi_apply i)).pow_const _).pow_const _)
  calc ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume
      ≤ ∫⁻ t in Dt, ENNReal.ofReal |(dExp2 t).det| * HlamFn m ε (exp2 t) ∂volume := hstep_exp
    _ ≤ ∫⁻ t in Dt,
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * Cxi ^ (2 + ε)) *
            ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4))) ∂volume :=
        setLIntegral_mono_ae' hDt_meas (Eventually.of_forall hpt_t)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * Cxi ^ (2 + ε)) *
          ∫⁻ t in Dt, ENNReal.ofReal ((deltaB fun i => Real.exp (t i)) ^ (-(ε / 4))) ∂volume :=
        lintegral_const_mul _ hmeas_db
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Dt_deltaB_lt_top m hε)

theorem lintegral_bandR_XiR_rpow_lt_top {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ g in bandR n, ENNReal.ofReal ((XiR n g) ^ (2 + ε)) ∂haarR n < ⊤ := by
  by_cases hn : n = 0
  · subst hn
    have hle : ∫⁻ g in bandR 0, ENNReal.ofReal ((XiR 0 g) ^ (2 + ε)) ∂haarR 0 ≤
        haarR 0 Set.univ := by
      calc ∫⁻ g in bandR 0, ENNReal.ofReal ((XiR 0 g) ^ (2 + ε)) ∂haarR 0
          ≤ ∫⁻ g, ENNReal.ofReal ((XiR 0 g) ^ (2 + ε)) ∂haarR 0 :=
            setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ _g, 1 ∂haarR 0 := by
            refine lintegral_mono fun g => ?_
            have h1 : (XiR 0 g) ^ (2 + ε) ≤ 1 :=
              Real.rpow_le_one (XiR_pos g).le (XiR_le_one g) (by linarith)
            exact (ENNReal.ofReal_le_ofReal h1).trans (by rw [ENNReal.ofReal_one])
        _ = haarR 0 Set.univ := by rw [lintegral_const, one_mul]
    have hfin : haarR 0 Set.univ < ⊤ := by
      rw [haarR_apply, matHaar_apply (measurableEmbedding_ev.measurableSet_image' MeasurableSet.univ)]
      have hwt : ∀ X : E 0, wt X = 1 := fun X => by
        simp [wt, Matrix.det_isEmpty]
      simp_rw [hwt]
      rw [setLIntegral_const, one_mul]
      calc (volume : Measure (E 0)) (ev '' Set.univ) ≤ (volume : Measure (E 0)) Set.univ :=
            measure_mono (Set.subset_univ _)
        _ < ⊤ := by
            have h1 : (volume : Measure (E 0)) Set.univ = 1 := by
              change (Measure.pi fun _ : Fin 0 => (volume : Measure (Fin 0 → ℝ))) Set.univ = 1
              rw [Measure.pi_univ]
              simp
            rw [h1]
            exact ENNReal.one_lt_top
    exact lt_of_le_of_lt hle hfin
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨cSym, _, hcSym_top, hgram⟩ := exists_lintegral_haarR_gramTC (n := m + 1)
    set Sband : Set (TC (m + 1)) :=
      PDSet (m + 1) ∩ {S : TC (m + 1) | 1 ≤ (symMat S).det ∧ (symMat S).det < Real.exp (2 * (m + 1 : ℕ))}
    have hSband_meas : MeasurableSet Sband :=
      measurableSet_PDSet.inter
        ((measurableSet_le measurable_const continuous_symMat.matrix_det.measurable).inter
          (measurableSet_lt continuous_symMat.matrix_det.measurable measurable_const))
    let F : TC (m + 1) → ℝ≥0∞ :=
      Sband.indicator fun S => ENNReal.ofReal ((XiSym (m + 1) S) ^ (2 + ε))
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.comp (measurable_XiSym.pow_const _)).indicator hSband_meas
    have hband_eq : ∀ g : GL (Fin (m + 1)) ℝ,
        (bandR (m + 1)).indicator (fun x => ENNReal.ofReal ((XiR (m + 1) x) ^ (2 + ε))) g =
          F (gramTC g) := by
      intro g
      have hmem : g ∈ bandR (m + 1) ↔ gramTC g ∈ Sband := by
        simp only [bandR, Nat.succ_ne_zero, ↓reduceIte, Sband, Set.mem_inter_iff, Set.mem_ofPred_eq,
          symMat_gramTC, Matrix.det_mul, Matrix.det_transpose, ← sq]
        rw [← sq_abs]
        have hpd : gramTC g ∈ PDSet (m + 1) := gramTC_mem_PDSet g
        have hpos : 0 < |(g : Mat (m + 1)).det| := abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero
        have hexp2 : Real.exp (2 * ((m + 1 : ℕ) : ℝ)) = (Real.exp ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hexp2]
        refine ⟨fun ⟨h1, h2⟩ => ⟨hpd, ?_, ?_⟩, fun ⟨_, h1, h2⟩ => ⟨?_, ?_⟩⟩
        · nlinarith
        · nlinarith [Real.exp_pos ((m + 1 : ℕ) : ℝ)]
        · nlinarith
        · nlinarith [Real.exp_pos ((m + 1 : ℕ) : ℝ)]
      by_cases hg : g ∈ bandR (m + 1)
      · dsimp only [F]
        rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.mp hg), XiSym_gramTC]
      · dsimp only [F]
        rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hmem.mpr hg)]
    have hstep1 : ∫⁻ g in bandR (m + 1), ENNReal.ofReal ((XiR (m + 1) g) ^ (2 + ε)) ∂haarR (m + 1) =
        cSym * ∫⁻ S in Sband, wSym S * ENNReal.ofReal ((XiSym (m + 1) S) ^ (2 + ε)) ∂volume := by
      rw [← lintegral_indicator measurableSet_bandR]
      simp_rw [hband_eq]
      rw [hgram hF_meas]
      congr 1
      rw [← lintegral_indicator measurableSet_PDSet, ← lintegral_indicator hSband_meas]
      refine lintegral_congr fun S => ?_
      by_cases hS : S ∈ Sband
      · dsimp only [F]
        rw [Set.indicator_of_mem hS.1, Set.indicator_of_mem hS, Set.indicator_of_mem hS]
      · rw [Set.indicator_of_notMem hS]
        by_cases hpd : S ∈ PDSet (m + 1)
        · dsimp only [F]
          rw [Set.indicator_of_mem hpd, Set.indicator_of_notMem hS, mul_zero]
        · rw [Set.indicator_of_notMem hpd]
    rw [hstep1]
    refine ENNReal.mul_lt_top hcSym_top.lt_top ?_
    obtain ⟨ks, hks⟩ := exists_finset_cover_Ksub (n := m + 1)
    set B0 : Set (LC (m + 1)) := Metric.closedBall (0 : LC (m + 1)) (rCay (m + 1))
    set Zset : Set (TC (m + 1)) := (eCoord (m + 1)) '' (B0 ×ˢ Dlam (m + 1))
    have hZset_meas : MeasurableSet Zset := by
      have heq : Zset = (eCoord (m + 1)).symm ⁻¹' (B0 ×ˢ Dlam (m + 1)) := by
        ext Z
        simp only [Zset, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨p, hp, rfl⟩; simpa using hp
        · intro h; exact ⟨(eCoord (m + 1)).symm Z, h, (eCoord (m + 1)).apply_symm_apply Z⟩
      rw [heq]
      exact (Metric.isClosed_closedBall.measurableSet.prod measurableSet_Dlam).preimage
        (eCoord (m + 1)).symm.toLinearMap.continuous_of_finiteDimensional.measurable
    have hcov : Sband ⊆ ⋃ k ∈ ks, symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) ''
        (phiCartan '' Zset) := by
      intro S hS
      obtain ⟨kQ, lam, hanti, hpos, hSeq, hdet_eq⟩ := spectral_decomp_PD hS.1
      obtain ⟨k, hk_mem, X, hX_mem, hkQ_eq⟩ := hks kQ
      have hlam_mem : lam ∈ Dlam (m + 1) := by
        refine ⟨hanti, hpos, ?_, ?_⟩
        · rw [← hdet_eq]; exact hS.2.1
        · rw [← hdet_eq]; exact hS.2.2
      refine Set.mem_biUnion hk_mem ?_
      refine ⟨phiCartan ((eCoord (m + 1)) (X, lam)),
        ⟨(eCoord (m + 1)) (X, lam), ⟨(X, lam), ⟨hX_mem, hlam_mem⟩, rfl⟩, rfl⟩, ?_⟩
      have hsym_phi : symMat (phiCartan ((eCoord (m + 1)) (X, lam))) =
          cayley X * diagonal lam * (cayley X)ᵀ := by
        unfold phiCartan
        rw [(eCoord (m + 1)).symm_apply_apply]
        exact symMat_tco (by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc])
      rw [symCongL_apply, hsym_phi]
      have hmat : ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) * (cayley X * diagonal lam * (cayley X)ᵀ) *
          ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1))ᵀ = symMat S := by
        rw [hSeq, hkQ_eq, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hmat, tco_symMat]
    let G : TC (m + 1) → ℝ≥0∞ := fun S => wSym S * ENNReal.ofReal ((XiSym (m + 1) S) ^ (2 + ε))
    have hG_meas : Measurable G :=
      measurable_wSym.mul (ENNReal.measurable_ofReal.comp (measurable_XiSym.pow_const _))
    have hG_inv : ∀ (k : Ksub (m + 1)) (S : TC (m + 1)), S ∈ PDSet (m + 1) →
        G (symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) S) = G S := by
      intro k S hSpd
      simp only [G, wSym_symCongL, XiSym_symCongL_K k.2 hSpd]
      have hkdet : |((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)).det| = 1 := by
        have h := congrArg Matrix.det k.2
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        have hsq : |((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)).det| ^ 2 = 1 := by
          rw [sq_abs, sq, h]
        nlinarith [abs_nonneg ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)).det]
      rw [hkdet, one_pow, inv_one, ENNReal.ofReal_one, one_mul]
    have hstep2 : ∫⁻ S in Sband, G S ∂volume ≤
        (ks.card : ℝ≥0∞) *
          ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume := by
      have h1 : ∫⁻ S in Sband, G S ∂volume ≤
          ∑ k ∈ ks, ∫⁻ S in symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) '' (phiCartan '' Zset),
            G S ∂volume := by
        have hbi : ∀ t : Finset (Ksub (m + 1)),
            ∫⁻ S in ⋃ k ∈ t, symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) '' (phiCartan '' Zset),
              G S ∂volume ≤
            ∑ k ∈ t, ∫⁻ S in symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) '' (phiCartan '' Zset),
              G S ∂volume := by
          classical
          intro t
          induction t using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        exact (lintegral_mono_set hcov).trans (hbi ks)
      have hterm : ∀ k ∈ ks,
          ∫⁻ S in symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1)) '' (phiCartan '' Zset),
            G S ∂volume ≤
          ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume := by
        intro k _
        let L := symCongL ((k : GL (Fin (m + 1)) ℝ) : Mat (m + 1))
        let fk : TC (m + 1) → TC (m + 1) := L ∘ phiCartan
        have himg : L '' (phiCartan '' Zset) = fk '' Zset := (Set.image_comp L phiCartan Zset).symm
        rw [himg]
        have hfderiv : ∀ Z ∈ Zset,
            HasFDerivWithinAt fk (L.toContinuousLinearMap.comp (dPhiL Z).toContinuousLinearMap) Zset Z := by
          intro Z hZ
          obtain ⟨⟨X, lam⟩, ⟨hX, _⟩, rfl⟩ := hZ
          have hnorm : let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin (m + 1)) (n := Fin (m + 1)) (α := ℝ)
              ‖skewMat ((eCoord (m + 1)).symm ((eCoord (m + 1)) (X, lam))).1‖ < 1 := by
            let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin (m + 1)) (n := Fin (m + 1)) (α := ℝ)
            rw [(eCoord (m + 1)).symm_apply_apply]
            exact lt_of_le_of_lt (norm_skewMat_le_half hX) (by norm_num)
          have hphi : HasFDerivAt (phiCartan (n := m + 1))
              (dPhiL ((eCoord (m + 1)) (X, lam))).toContinuousLinearMap ((eCoord (m + 1)) (X, lam)) :=
            hasFDerivAt_phiCartan hnorm
          exact (L.toContinuousLinearMap.hasFDerivAt.comp _ hphi).hasFDerivWithinAt
        calc ∫⁻ S in fk '' Zset, G S ∂volume
            ≤ ∫⁻ Z in Zset,
                ENNReal.ofReal |(L.toContinuousLinearMap.comp (dPhiL Z).toContinuousLinearMap).det| *
                  G (fk Z) ∂volume :=
              setLIntegral_image_le_lintegral_abs_det_fderiv_mul volume hZset_meas hfderiv hG_meas
          _ = ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume := by
              refine setLIntegral_congr_fun hZset_meas fun Z hZ => ?_
              obtain ⟨⟨X, lam⟩, ⟨hX, hlam⟩, rfl⟩ := hZ
              have hdet_eq : |(L.toContinuousLinearMap.comp (dPhiL ((eCoord (m + 1)) (X, lam))).toContinuousLinearMap).det| =
                  |(dPhiL ((eCoord (m + 1)) (X, lam))).det| := by
                change |LinearMap.det (L.comp (dPhiL ((eCoord (m + 1)) (X, lam))))| = _
                rw [LinearMap.det_comp, abs_mul, abs_det_symCongL_orth k.2, one_mul]
              have hphi_pd : phiCartan ((eCoord (m + 1)) (X, lam)) ∈ PDSet (m + 1) := by
                have hX_lt : let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin (m + 1)) (n := Fin (m + 1)) (α := ℝ)
                    ‖skewMat X‖ < 1 := by
                  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin (m + 1)) (n := Fin (m + 1)) (α := ℝ)
                  exact lt_of_le_of_lt (norm_skewMat_le_half hX) (by norm_num)
                have hQ_orth : (cayley X)ᵀ * cayley X = 1 := cayley_orth hX_lt
                have hQ_det : (cayley X).det ≠ 0 := by
                  have h := congrArg Matrix.det hQ_orth
                  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
                  intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
                let kQ : GL (Fin (m + 1)) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (cayley X) hQ_det
                let a : Fin (m + 1) → ℝ := fun i => Real.sqrt (lam i)
                have ha_pos : ∀ i, 0 < a i := fun i => Real.sqrt_pos.mpr (hlam.2.1 i)
                have hgram_eq : gramTC (kQ * aGL a) = phiCartan ((eCoord (m + 1)) (X, lam)) := by
                  unfold gramTC phiCartan
                  rw [(eCoord (m + 1)).symm_apply_apply]
                  congr 1
                  rw [Units.val_mul, Matrix.transpose_mul, aGL_val (fun i => (ha_pos i).ne'),
                    Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal a),
                    Matrix.diagonal_mul_diagonal]
                  have hsq : diagonal (fun i => a i * a i) = diagonal lam := by
                    ext i j
                    simp only [Matrix.diagonal_apply, a]
                    split_ifs
                    · exact Real.mul_self_sqrt (hlam.2.1 i).le
                    · rfl
                  rw [hsq, ← Matrix.mul_assoc]
                  rfl
                rw [← hgram_eq]
                exact gramTC_mem_PDSet _
              rw [hdet_eq, show fk ((eCoord (m + 1)) (X, lam)) =
                  L (phiCartan ((eCoord (m + 1)) (X, lam))) from rfl, hG_inv k _ hphi_pd]
      calc ∫⁻ S in Sband, G S ∂volume
          ≤ ∑ k ∈ ks, ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume :=
            h1.trans (Finset.sum_le_sum hterm)
        _ = (ks.card : ℝ≥0∞) *
              ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume := by
            rw [Finset.sum_const, nsmul_eq_mul]
    obtain ⟨M, hM_nn, hM_bound⟩ := exists_bound_det_omegaL (n := m + 1)
    have hstep3 : ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume ≤
        ENNReal.ofReal M * volume B0 * ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume := by
      have hpt : ∀ X ∈ B0, ∀ lam ∈ Dlam (m + 1),
          ENNReal.ofReal |(dPhiL ((eCoord (m + 1)) (X, lam))).det| *
            G (phiCartan ((eCoord (m + 1)) (X, lam))) ≤
          ENNReal.ofReal M * HlamFn m ε lam := by
        intro X hX lam hlam
        have hX_lt : let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin (m + 1)) (n := Fin (m + 1)) (α := ℝ)
            ‖skewMat X‖ < 1 := by
          let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin (m + 1)) (n := Fin (m + 1)) (α := ℝ)
          exact lt_of_le_of_lt (norm_skewMat_le_half hX) (by norm_num)
        have hQ_orth : (cayley X)ᵀ * cayley X = 1 := cayley_orth hX_lt
        have hQ_det : (cayley X).det ≠ 0 := by
          have h := congrArg Matrix.det hQ_orth
          rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
          intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
        let kQ : GL (Fin (m + 1)) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (cayley X) hQ_det
        have hkQ_mem : kQ ∈ Ksub (m + 1) := hQ_orth
        let a : Fin (m + 1) → ℝ := fun i => Real.sqrt (lam i)
        have ha_pos : ∀ i, 0 < a i := fun i => Real.sqrt_pos.mpr (hlam.2.1 i)
        have hgram_eq : gramTC (kQ * aGL a) = phiCartan ((eCoord (m + 1)) (X, lam)) := by
          unfold gramTC phiCartan
          rw [(eCoord (m + 1)).symm_apply_apply]
          congr 1
          rw [Units.val_mul, Matrix.transpose_mul, aGL_val (fun i => (ha_pos i).ne'),
            Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal a),
            Matrix.diagonal_mul_diagonal]
          have hsq : diagonal (fun i => a i * a i) = diagonal lam := by
            ext i j
            simp only [Matrix.diagonal_apply, a]
            split_ifs
            · exact Real.mul_self_sqrt (hlam.2.1 i).le
            · rfl
          rw [hsq, ← Matrix.mul_assoc]
          rfl
        have hXi_eq : XiSym (m + 1) (phiCartan ((eCoord (m + 1)) (X, lam))) = XiR (m + 1) (aGL a) := by
          rw [← hgram_eq, XiSym_gramTC, XiR_mul_left_K hkQ_mem]
        have hdet_phi : |(symMat (phiCartan ((eCoord (m + 1)) (X, lam)))).det| =
            ∏ i : Fin (m + 1), lam i := by
          rw [← hgram_eq, symMat_gramTC, Matrix.det_mul, Matrix.det_transpose, ← sq, abs_pow,
            Units.val_mul, Matrix.det_mul, abs_mul]
          have hkdet : |(kQ : Mat (m + 1)).det| = 1 := by
            change |(cayley X).det| = 1
            have h := congrArg Matrix.det hQ_orth
            rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
            have hsq : |(cayley X).det| ^ 2 = 1 := by rw [sq_abs, sq, h]
            nlinarith [abs_nonneg (cayley X).det]
          rw [hkdet, one_mul, aGL_val (fun i => (ha_pos i).ne'), Matrix.det_diagonal,
            abs_of_pos (Finset.prod_pos fun i _ => ha_pos i), ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hlam.2.1 i).le
        have hdet_dphi : |(dPhiL ((eCoord (m + 1)) (X, lam))).det| ≤
            M * ∏ p : LIdx (m + 1), (lam p.col - lam p.row) := by
          rw [det_dPhiL, (eCoord (m + 1)).symm_apply_apply, abs_mul, abs_mul,
            abs_det_symCongL_orth hQ_orth, one_mul]
          have hprod_nn : 0 ≤ ∏ p : LIdx (m + 1), (lam p.col - lam p.row) :=
            Finset.prod_nonneg fun p _ => sub_nonneg.mpr (hlam.1 p.col_lt_row.le)
          rw [abs_of_nonneg hprod_nn, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM_bound X hX) hprod_nn
        have hprod_pos : 0 < ∏ i : Fin (m + 1), lam i := Finset.prod_pos fun i _ => hlam.2.1 i
        simp only [G, wSym, hdet_phi, hXi_eq, HlamFn]
        have hexp_eq : -((m + 1 : ℕ) + 1 : ℝ) / 2 = -(((m + 1 : ℕ) + 1 : ℝ) / 2) := by ring
        rw [hexp_eq, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |(dPhiL ((eCoord (m + 1)) (X, lam))).det| *
              (∏ i : Fin (m + 1), lam i) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
              XiR (m + 1) (aGL a) ^ (2 + ε)
            ≤ (M * ∏ p : LIdx (m + 1), (lam p.col - lam p.row)) *
              (∏ i : Fin (m + 1), lam i) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
              XiR (m + 1) (aGL a) ^ (2 + ε) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hdet_dphi (Real.rpow_nonneg hprod_pos.le _))
                (Real.rpow_nonneg (XiR_pos _).le _)
          _ = M * ((∏ i : Fin (m + 1), lam i) ^ (-(((m + 1 : ℕ) + 1 : ℝ) / 2)) *
              (∏ p : LIdx (m + 1), (lam p.col - lam p.row)) *
              XiR (m + 1) (aGL a) ^ (2 + ε)) := by ring
      have hmp := measurePreserving_eCoord (n := m + 1)
      rw [← lintegral_indicator hZset_meas, ← hmp.lintegral_comp
        (f := Zset.indicator fun Z => ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z))
        (((measurable_det_dPhiL (m + 1)).mul (hG_meas.comp (measurable_phiCartan (m + 1)))).indicator hZset_meas)]
      have hind_le : ∀ p : LC (m + 1) × (Fin (m + 1) → ℝ),
          Zset.indicator (fun Z => ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z))
            ((eCoord (m + 1)) p) ≤
          (B0.indicator (fun _ => ENNReal.ofReal M) p.1) *
            ((Dlam (m + 1)).indicator (HlamFn m ε) p.2) := by
        rintro ⟨X, lam⟩
        have hmem : (eCoord (m + 1)) (X, lam) ∈ Zset ↔ X ∈ B0 ∧ lam ∈ Dlam (m + 1) := by
          simp only [Zset, Set.mem_image, Set.mem_prod]
          constructor
          · rintro ⟨⟨X', lam'⟩, hp, heq⟩
            rcases Prod.mk.inj ((eCoord (m + 1)).injective heq) with ⟨rfl, rfl⟩
            exact hp
          · intro hp; exact ⟨(X, lam), hp, rfl⟩
        by_cases hp : X ∈ B0 ∧ lam ∈ Dlam (m + 1)
        · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem hp.1,
            Set.indicator_of_mem hp.2]
          exact hpt X hp.1 lam hp.2
        · rw [Set.indicator_of_notMem (mt hmem.mp hp)]
          exact bot_le
      calc ∫⁻ p : LC (m + 1) × (Fin (m + 1) → ℝ),
              Zset.indicator (fun Z => ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z))
                ((eCoord (m + 1)) p) ∂(volume.prod volume)
          ≤ ∫⁻ p : LC (m + 1) × (Fin (m + 1) → ℝ),
              (B0.indicator (fun _ => ENNReal.ofReal M) p.1) *
                ((Dlam (m + 1)).indicator (HlamFn m ε) p.2) ∂(volume.prod volume) :=
            lintegral_mono hind_le
        _ = (∫⁻ X : LC (m + 1), B0.indicator (fun _ => ENNReal.ofReal M) X ∂volume) *
              (∫⁻ lam : Fin (m + 1) → ℝ, (Dlam (m + 1)).indicator (HlamFn m ε) lam ∂volume) :=
            lintegral_prod_mul
              (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
              ((measurable_HlamFn m ε).indicator measurableSet_Dlam).aemeasurable
        _ = ENNReal.ofReal M * volume B0 * ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume := by
            rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
              lintegral_indicator measurableSet_Dlam]
    calc ∫⁻ S in Sband, G S ∂volume
        ≤ (ks.card : ℝ≥0∞) *
            ∫⁻ Z in Zset, ENNReal.ofReal |(dPhiL Z).det| * G (phiCartan Z) ∂volume := hstep2
      _ ≤ (ks.card : ℝ≥0∞) *
            (ENNReal.ofReal M * volume B0 * ∫⁻ lam in Dlam (m + 1), HlamFn m ε lam ∂volume) :=
          mul_le_mul_right hstep3 _
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top ?_
          refine ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top)
            (lintegral_Dlam_lt_top m hε)

theorem haarR_zero_univ_lt_top : haarR 0 Set.univ < ⊤ := by
  rw [haarR_apply, matHaar_apply (measurableEmbedding_ev.measurableSet_image' MeasurableSet.univ)]
  have hwt : ∀ X : E 0, wt X = 1 := fun X => by
    simp [wt, Matrix.det_isEmpty]
  simp_rw [hwt]
  rw [setLIntegral_const, one_mul]
  calc (volume : Measure (E 0)) (ev '' Set.univ) ≤ (volume : Measure (E 0)) Set.univ :=
        measure_mono (Set.subset_univ _)
    _ < ⊤ := by
        have h1 : (volume : Measure (E 0)) Set.univ = 1 := by
          change (Measure.pi fun _ : Fin 0 => (volume : Measure (Fin 0 → ℝ))) Set.univ = 1
          rw [Measure.pi_univ]
          simp
        rw [h1]
        exact ENNReal.one_lt_top

def scalGL (c : ℝ) (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  if hc : c = 0 then g else
    ⟨c • (g : Mat n), c⁻¹ • ((g⁻¹ : GL (Fin n) ℝ) : Mat n),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]⟩

theorem val_scalGL {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) :
    ((scalGL c g : GL (Fin n) ℝ) : Mat n) = c • (g : Mat n) := by
  simp [scalGL, hc]

theorem scalGL_one (g : GL (Fin n) ℝ) : scalGL 1 g = g := by
  ext1
  rw [val_scalGL one_ne_zero, one_smul]

theorem scalGL_mul_left (c : ℝ) (h g : GL (Fin n) ℝ) : scalGL c (h * g) = h * scalGL c g := by
  by_cases hc : c = 0
  · simp [scalGL, hc]
  · ext1
    rw [val_scalGL hc, Units.val_mul, Units.val_mul, val_scalGL hc, Matrix.mul_smul]

theorem scalGL_one_mul {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) : scalGL c 1 * g = scalGL c g := by
  ext1
  rw [Units.val_mul, val_scalGL hc, val_scalGL hc, Units.val_one, smul_mul_assoc, one_mul]

theorem scalGL_scalGL {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (g : GL (Fin n) ℝ) :
    scalGL a (scalGL b g) = scalGL (a * b) g := by
  ext1
  rw [val_scalGL ha, val_scalGL hb, val_scalGL (mul_ne_zero ha hb), smul_smul]

theorem det_scalGL {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) :
    ((scalGL c g : GL (Fin n) ℝ) : Mat n).det = c ^ n * (g : Mat n).det := by
  rw [val_scalGL hc, Matrix.det_smul, Fintype.card_fin]

theorem continuous_scalGL_of_ne_zero {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
    {g : α → GL (Fin n) ℝ} (hg : Continuous g) :
    Continuous fun x => scalGL (f x) (g x) := by
  rw [isOpenEmbedding_ev.isInducing.continuous_iff]
  have heq : (ev ∘ fun x => scalGL (f x) (g x)) = fun x => f x • ev (g x) := by
    funext x
    exact val_scalGL (hf0 x) (g x)
  rw [heq]
  exact hf.smul (isOpenEmbedding_ev.continuous.comp hg)

theorem XiR_scalGL {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) :
    XiR n (scalGL c g) = XiR n g := by
  rw [← scalGL_one_mul hc g]
  exact XiR_mul_left_scal hc (by rw [val_scalGL hc, Units.val_one]) g

def SLpm (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g : GL (Fin n) ℝ | |(g : Mat n).det| = 1}
  mul_mem' {a b} ha hb := by
    change |((a * b : GL (Fin n) ℝ) : Mat n).det| = 1
    rw [Units.val_mul, Matrix.det_mul, abs_mul, ha, hb, one_mul]
  one_mem' := by
    change |((1 : GL (Fin n) ℝ) : Mat n).det| = 1
    rw [Units.val_one, Matrix.det_one, abs_one]
  inv_mem' {g} hg := by
    change |((g⁻¹ : GL (Fin n) ℝ) : Mat n).det| = 1
    have h1 : |(g : Mat n).det| * |((g⁻¹ : GL (Fin n) ℝ) : Mat n).det| = 1 := by
      rw [← abs_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, abs_one]
    rw [hg, one_mul] at h1
    exact h1

theorem isClosed_SLpm : IsClosed (SLpm n : Set (GL (Fin n) ℝ)) :=
  isClosed_eq Units.continuous_val.matrix_det.abs continuous_const

instance polishSpace_SLpm : PolishSpace (SLpm n) := isClosed_SLpm.polishSpace

instance locallyCompactSpace_SLpm : LocallyCompactSpace (SLpm n) :=
  isClosed_SLpm.isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem neg_one_mem_SLpm : (-1 : GL (Fin n) ℝ) ∈ SLpm n := by
  change |((-1 : GL (Fin n) ℝ) : Mat n).det| = 1
  have hval : ((-1 : GL (Fin n) ℝ) : Mat n) = (-1 : ℝ) • (1 : Mat n) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> ring
  rw [hval, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_pow, abs_neg,
    abs_one, one_pow]

def negOneSLpm (n : ℕ) : SLpm n := ⟨(-1 : GL (Fin n) ℝ), neg_one_mem_SLpm⟩

theorem negOneSLpm_mul_self : negOneSLpm n * negOneSLpm n = 1 := by
  apply Subtype.ext
  change (-1 : GL (Fin n) ℝ) * (-1 : GL (Fin n) ℝ) = 1
  simp

def toSLpm (g : GL (Fin n) ℝ) : SLpm n :=
  if hn : n = 0 then
    ⟨g, by subst hn; change |(g : Mat 0).det| = 1; simp [Matrix.det_isEmpty]⟩
  else
    ⟨scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹)) g, by
      have hd : 0 < |(g : Mat n).det| := abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero
      have hc : 0 < |(g : Mat n).det| ^ (-(n : ℝ)⁻¹) := Real.rpow_pos_of_pos hd _
      change |((scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹)) g : GL (Fin n) ℝ) : Mat n).det| = 1
      rw [det_scalGL hc.ne', abs_mul, abs_of_pos (pow_pos hc n), ← Real.rpow_natCast,
        ← Real.rpow_mul hd.le, neg_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),
        Real.rpow_neg_one, inv_mul_cancel₀ hd.ne']⟩

theorem val_toSLpm_of_ne_zero (hn : n ≠ 0) (g : GL (Fin n) ℝ) :
    (toSLpm g).1 = scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹)) g := by
  simp [toSLpm, hn]

theorem toSLpm_of_mem (h : SLpm n) : toSLpm h.1 = h := by
  by_cases hn : n = 0
  · apply Subtype.ext
    simp [toSLpm, hn]
  · apply Subtype.ext
    rw [val_toSLpm_of_ne_zero hn, show |(h.1 : Mat n).det| = 1 from h.2, Real.one_rpow,
      scalGL_one]

theorem toSLpm_scalGL_pos {c : ℝ} (hc : 0 < c) (g : GL (Fin n) ℝ) :
    toSLpm (scalGL c g) = toSLpm g := by
  by_cases hn : n = 0
  · subst hn
    apply Subtype.ext
    ext i
    exact Fin.elim0 i
  · apply Subtype.ext
    rw [val_toSLpm_of_ne_zero hn, val_toSLpm_of_ne_zero hn]
    have hd : 0 < |(g : Mat n).det| := abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero
    have hdet : |((scalGL c g : GL (Fin n) ℝ) : Mat n).det| = c ^ n * |(g : Mat n).det| := by
      rw [det_scalGL hc.ne', abs_mul, abs_of_pos (pow_pos hc n)]
    have hpow : (c ^ n * |(g : Mat n).det|) ^ (-(n : ℝ)⁻¹) =
        c⁻¹ * |(g : Mat n).det| ^ (-(n : ℝ)⁻¹) := by
      rw [Real.mul_rpow (pow_nonneg hc.le n) hd.le, ← Real.rpow_natCast c n,
        ← Real.rpow_mul hc.le, mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
        Real.rpow_neg_one]
    rw [hdet, hpow, scalGL_scalGL (mul_ne_zero (inv_ne_zero hc.ne')
      (Real.rpow_pos_of_pos hd _).ne') hc.ne']
    congr 1
    rw [mul_assoc, mul_comm (|(g : Mat n).det| ^ _), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem toSLpm_mul_left (h : SLpm n) (g : GL (Fin n) ℝ) :
    toSLpm (h.1 * g) = h * toSLpm g := by
  by_cases hn : n = 0
  · apply Subtype.ext
    simp [toSLpm, hn]
  · apply Subtype.ext
    change (toSLpm (h.1 * g)).1 = h.1 * (toSLpm g).1
    rw [val_toSLpm_of_ne_zero hn, val_toSLpm_of_ne_zero hn, Units.val_mul, Matrix.det_mul,
      abs_mul, show |(h.1 : Mat n).det| = 1 from h.2, one_mul, scalGL_mul_left]

theorem continuous_toSLpm : Continuous (toSLpm (n := n)) := by
  rw [continuous_induced_rng]
  change Continuous fun g : GL (Fin n) ℝ => (toSLpm g).1
  by_cases hn : n = 0
  · have heq : (fun g : GL (Fin n) ℝ => (toSLpm g).1) = id := by
      funext g; simp [toSLpm, hn]
    rw [heq]
    exact continuous_id
  · have heq : (fun g : GL (Fin n) ℝ => (toSLpm g).1) =
        fun g : GL (Fin n) ℝ => scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹)) g := by
      funext g; exact val_toSLpm_of_ne_zero hn g
    rw [heq]
    refine continuous_scalGL_of_ne_zero ?_ (fun g =>
      (Real.rpow_pos_of_pos (abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero) _).ne') continuous_id
    exact Units.continuous_val.matrix_det.abs.rpow_const fun g =>
      Or.inl (abs_ne_zero.mpr (Matrix.isUnits_det_units g).ne_zero)

theorem measurable_toSLpm : Measurable (toSLpm (n := n)) := continuous_toSLpm.measurable

theorem XiR_toSLpm (g : GL (Fin n) ℝ) : XiR n (toSLpm g).1 = XiR n g := by
  by_cases hn : n = 0
  · simp [toSLpm, hn]
  · rw [val_toSLpm_of_ne_zero hn]
    exact XiR_scalGL
      (Real.rpow_pos_of_pos (abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero) _).ne' g

def haarSLpm (n : ℕ) : Measure (SLpm n) :=
  ((haarR n).restrict (bandR n)).map (toSLpm (n := n))

theorem preimage_mul_left_bandR (h : SLpm n) :
    (h.1 * ·) ⁻¹' bandR n = bandR n := by
  by_cases hn : n = 0
  · simp [bandR, hn]
  · ext g
    simp only [Set.mem_preimage, bandR, ite_eq_right hn, Set.mem_ofPred_eq, Units.val_mul,
      Matrix.det_mul, abs_mul, show |(h.1 : Mat n).det| = 1 from h.2, one_mul]

instance isMulLeftInvariant_haarSLpm : IsMulLeftInvariant (haarSLpm n) := by
  refine ⟨fun h => ?_⟩
  unfold haarSLpm
  rw [Measure.map_map (measurable_const_mul h) measurable_toSLpm]
  have hcomp : (h * ·) ∘ (toSLpm (n := n)) = toSLpm ∘ (h.1 * ·) := by
    funext g; exact (toSLpm_mul_left h g).symm
  rw [hcomp, ← Measure.map_map measurable_toSLpm (measurable_const_mul h.1)]
  congr 1
  ext s hs
  rw [Measure.map_apply (measurable_const_mul h.1) hs,
    Measure.restrict_apply (hs.preimage (measurable_const_mul h.1)),
    Measure.restrict_apply hs]
  have hpre : (h.1 * ·) ⁻¹' s ∩ bandR n = (h.1 * ·) ⁻¹' (s ∩ bandR n) := by
    rw [Set.preimage_inter, preimage_mul_left_bandR]
  rw [hpre, ← Measure.map_apply (measurable_const_mul h.1) (hs.inter measurableSet_bandR),
    map_mul_left_eq_self]

instance isFiniteMeasureOnCompacts_haarSLpm : IsFiniteMeasureOnCompacts (haarSLpm n) := by
  refine ⟨fun K hK => ?_⟩
  rw [haarSLpm, Measure.map_apply measurable_toSLpm hK.isClosed.measurableSet,
    Measure.restrict_apply (hK.isClosed.measurableSet.preimage measurable_toSLpm)]
  by_cases hn : n = 0
  · subst hn
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) haarR_zero_univ_lt_top
  · let ψ : ℝ × SLpm n → GL (Fin n) ℝ := fun p => scalGL (Real.exp p.1) p.2.1
    have hψ_cont : Continuous ψ :=
      continuous_scalGL_of_ne_zero (Real.continuous_exp.comp continuous_fst)
        (fun p => Real.exp_ne_zero p.1) (continuous_subtype_val.comp continuous_snd)
    have hsub : toSLpm ⁻¹' K ∩ bandR n ⊆ ψ '' (Icc (0 : ℝ) 1 ×ˢ K) := by
      rintro g ⟨hgK, hgB⟩
      simp only [bandR, ite_eq_right hn, Set.mem_ofPred_eq] at hgB
      have hd : 0 < |(g : Mat n).det| := abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      set u : ℝ := Real.log |(g : Mat n).det| / n
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Real.log_nonneg hgB.1) hn'.le, ?_⟩
        rw [div_le_one hn']
        have hlt := Real.log_lt_log hd hgB.2
        rw [Real.log_exp] at hlt
        exact hlt.le
      refine ⟨(u, toSLpm g), ⟨hu_mem, hgK⟩, ?_⟩
      change scalGL (Real.exp u) (toSLpm g).1 = g
      rw [val_toSLpm_of_ne_zero hn, scalGL_scalGL (Real.exp_ne_zero u)
        (Real.rpow_pos_of_pos hd _).ne']
      have h1 : Real.exp u * |(g : Mat n).det| ^ (-(n : ℝ)⁻¹) = 1 := by
        rw [Real.rpow_def_of_pos hd, ← Real.exp_add]
        have hsum : u + Real.log |(g : Mat n).det| * -(n : ℝ)⁻¹ = 0 := by
          dsimp only [u]; ring
        rw [hsum, Real.exp_zero]
      rw [h1, scalGL_one]
    have hcomp : IsCompact (ψ '' (Icc (0 : ℝ) 1 ×ˢ K)) :=
      (isCompact_Icc.prod hK).image hψ_cont
    exact lt_of_le_of_lt (measure_mono hsub) hcomp.measure_lt_top

instance isOpenPosMeasure_haarSLpm : IsOpenPosMeasure (haarSLpm n) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [haarSLpm, Measure.map_apply measurable_toSLpm hU.measurableSet,
    Measure.restrict_apply (hU.measurableSet.preimage measurable_toSLpm)]
  obtain ⟨h₀, hh₀⟩ := hne
  by_cases hn : n = 0
  · subst hn
    have hopen : IsOpen (toSLpm ⁻¹' U ∩ bandR 0) := by
      simp only [bandR, ↓reduceIte, Set.inter_univ]
      exact hU.preimage continuous_toSLpm
    have hne' : (toSLpm ⁻¹' U ∩ bandR 0).Nonempty := by
      refine ⟨h₀.1, ?_, by simp [bandR]⟩
      simp only [Set.mem_preimage, toSLpm_of_mem]
      exact hh₀
    exact (hopen.measure_pos (haarR 0) hne').ne'
  · set V : Set (GL (Fin n) ℝ) :=
      toSLpm ⁻¹' U ∩ {g : GL (Fin n) ℝ | 1 < |(g : Mat n).det| ∧ |(g : Mat n).det| < Real.exp n}
    have hV_open : IsOpen V :=
      (hU.preimage continuous_toSLpm).inter
        ((isOpen_lt continuous_const Units.continuous_val.matrix_det.abs).inter
          (isOpen_lt Units.continuous_val.matrix_det.abs continuous_const))
    have hV_sub : V ⊆ toSLpm ⁻¹' U ∩ bandR n := fun g ⟨h1, h2, h3⟩ => by
      refine ⟨h1, ?_⟩
      simp only [bandR, ite_eq_right hn, Set.mem_ofPred_eq]
      exact ⟨h2.le, h3⟩
    have hV_ne : V.Nonempty := by
      refine ⟨scalGL (Real.exp (1 / 2)) h₀.1, ?_, ?_, ?_⟩
      · simp only [Set.mem_preimage]
        rw [toSLpm_scalGL_pos (Real.exp_pos _) h₀.1, toSLpm_of_mem]
        exact hh₀
      · rw [det_scalGL (Real.exp_ne_zero _) h₀.1, abs_mul,
          abs_of_pos (pow_pos (Real.exp_pos _) n), show |(h₀.1 : Mat n).det| = 1 from h₀.2,
          mul_one, ← Real.exp_nat_mul]
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        exact Real.one_lt_exp_iff.mpr (by linarith)
      · rw [det_scalGL (Real.exp_ne_zero _) h₀.1, abs_mul,
          abs_of_pos (pow_pos (Real.exp_pos _) n), show |(h₀.1 : Mat n).det| = 1 from h₀.2,
          mul_one, ← Real.exp_nat_mul]
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        exact Real.exp_lt_exp.mpr (by linarith)
    exact (lt_of_lt_of_le (hV_open.measure_pos (haarR n) hV_ne) (measure_mono hV_sub)).ne'

instance isHaarMeasure_haarSLpm : IsHaarMeasure (haarSLpm n) where

theorem lintegral_XiR_rpow_SLpm_eq_bandR (ε : ℝ) :
    ∫⁻ h : SLpm n, ENNReal.ofReal ((XiR n h.1) ^ (2 + ε)) ∂haarSLpm n =
      ∫⁻ g in bandR n, ENNReal.ofReal ((XiR n g) ^ (2 + ε)) ∂haarR n := by
  have hf : Measurable fun h : SLpm n => ENNReal.ofReal ((XiR n h.1) ^ (2 + ε)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_XiR.comp continuous_subtype_val).measurable.pow_const _)
  rw [haarSLpm, lintegral_map hf measurable_toSLpm]
  refine setLIntegral_congr_fun measurableSet_bandR fun g _ => ?_
  rw [XiR_toSLpm]

theorem lintegral_XiR_rpow_SLpm_lt_top (μ : Measure (SLpm n)) [IsHaarMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ h : SLpm n, ENNReal.ofReal ((XiR n h.1) ^ (2 + ε)) ∂μ < ⊤ := by
  rw [isMulLeftInvariant_eq_smul μ (haarSLpm n), lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul, lintegral_XiR_rpow_SLpm_eq_bandR]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_bandR_XiR_rpow_lt_top hε)

theorem isClosed_centerGL : IsClosed (centerGL n : Set (GL (Fin n) ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    have huniv : (centerGL 0 : Set (GL (Fin 0) ℝ)) = Set.univ := by
      ext z
      refine ⟨fun _ => Set.mem_univ z, fun _ => ⟨1, one_ne_zero, ?_⟩⟩
      ext i; exact Fin.elim0 i
    rw [huniv]
    exact isClosed_univ
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hchar : (centerGL (m + 1) : Set (GL (Fin (m + 1)) ℝ)) =
        (⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), ⋂ (_ : i ≠ j),
          {z : GL (Fin (m + 1)) ℝ | (z : Mat (m + 1)) i j = 0}) ∩
        (⋂ i : Fin (m + 1),
          {z : GL (Fin (m + 1)) ℝ | (z : Mat (m + 1)) i i = (z : Mat (m + 1)) 0 0}) := by
      ext z
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, -, hza⟩
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · rw [hza, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
        · rw [hza, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rintro ⟨hoff, hdiag⟩
        set a : ℝ := (z : Mat (m + 1)) 0 0
        have hza : (z : Mat (m + 1)) = a • (1 : Mat (m + 1)) := by
          ext i j
          rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases h : i = j
          · subst h; rw [ite_eq_left rfl, mul_one]; exact hdiag i
          · rw [ite_eq_right h, mul_zero]; exact hoff i j h
        have ha : a ≠ 0 := by
          intro h0
          have hz0 : (z : Mat (m + 1)) = 0 := by rw [hza, h0, zero_smul]
          have hdet := (Matrix.isUnits_det_units z).ne_zero
          rw [hz0, Matrix.det_zero] at hdet
          exact hdet rfl
        exact ⟨a, ha, hza⟩
    rw [hchar]
    have hcont_entry : ∀ i j : Fin (m + 1), Continuous fun z : GL (Fin (m + 1)) ℝ =>
        (z : Mat (m + 1)) i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        (isOpenEmbedding_ev (n := m + 1)).continuous)
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (hcont_entry i j) continuous_const
    · exact isClosed_iInter fun i => isClosed_eq (hcont_entry i i) (hcont_entry 0 0)

instance t3Space_quotCenter : T3Space (GL (Fin n) ℝ ⧸ centerGL n) :=
  @QuotientGroup.instT3Space _ _ _ _ _ _ (isClosed_centerGL (n := n))

instance borelSpace_quotCenter : BorelSpace (GL (Fin n) ℝ ⧸ centerGL n) :=
  ⟨QuotientGroup.continuous_mk.map_eq_borel QuotientGroup.mk_surjective⟩

def XiRQuot (n : ℕ) : GL (Fin n) ℝ ⧸ centerGL n → ℝ :=
  Quotient.lift (XiR n) fun g₁ g₂ h => by
    have h' : g₁⁻¹ * g₂ ∈ centerGL n := QuotientGroup.leftRel_apply.mp h
    obtain ⟨a, ha, hz⟩ := h'
    have heq : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
    rw [heq, XiR_mul_right_scal ha hz]

theorem continuous_XiRQuot : Continuous (XiRQuot n) :=
  continuous_XiR.quotient_lift _

theorem XiRQuot_pos (x : GL (Fin n) ℝ ⧸ centerGL n) : 0 < XiRQuot n x := by
  induction x using QuotientGroup.induction_on with
  | H g => exact XiR_pos g

def piSLpm (n : ℕ) : SLpm n →* (GL (Fin n) ℝ ⧸ centerGL n) :=
  (QuotientGroup.mk' (centerGL n)).comp (SLpm n).subtype

theorem continuous_piSLpm : Continuous (piSLpm n) :=
  QuotientGroup.continuous_mk.comp continuous_subtype_val

theorem measurable_piSLpm : Measurable (piSLpm n) := continuous_piSLpm.measurable

theorem piSLpm_toSLpm (g : GL (Fin n) ℝ) :
    piSLpm n (toSLpm g) = QuotientGroup.mk g := by
  by_cases hn : n = 0
  · change QuotientGroup.mk (toSLpm g).1 = QuotientGroup.mk g
    simp [toSLpm, hn]
  · change QuotientGroup.mk (toSLpm g).1 = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    have hd : 0 < |(g : Mat n).det| := abs_pos.mpr (Matrix.isUnits_det_units g).ne_zero
    have hc : 0 < |(g : Mat n).det| ^ (-(n : ℝ)⁻¹) := Real.rpow_pos_of_pos hd _
    refine ⟨(|(g : Mat n).det| ^ (-(n : ℝ)⁻¹))⁻¹, inv_ne_zero hc.ne', ?_⟩
    have hinv : ((scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹)) (1 : GL (Fin n) ℝ))⁻¹ : GL (Fin n) ℝ) =
        scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹))⁻¹ 1 := by
      rw [inv_eq_iff_mul_eq_one, scalGL_one_mul hc.ne', scalGL_scalGL hc.ne' (inv_ne_zero hc.ne'),
        mul_inv_cancel₀ hc.ne', scalGL_one]
    have hcomm : scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹))⁻¹ (1 : GL (Fin n) ℝ) * g =
        g * scalGL (|(g : Mat n).det| ^ (-(n : ℝ)⁻¹))⁻¹ 1 :=
      scal_comm (by rw [val_scalGL (inv_ne_zero hc.ne'), Units.val_one]) g
    rw [val_toSLpm_of_ne_zero hn, ← scalGL_one_mul hc.ne' g, _root_.mul_inv_rev, mul_assoc,
      hinv, hcomm, inv_mul_cancel_left, val_scalGL (inv_ne_zero hc.ne'), Units.val_one]

theorem piSLpm_surjective : Function.Surjective (piSLpm n) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H g => exact ⟨toSLpm g, piSLpm_toSLpm g⟩

theorem isOpenMap_piSLpm : IsOpenMap (piSLpm n) := by
  intro U hU
  rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage]
  by_cases hn : n = 0
  · subst hn
    rcases U.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
    · simp
    · have huniv : QuotientGroup.mk ⁻¹' (piSLpm 0 '' U) = Set.univ := by
        ext g
        refine ⟨fun _ => Set.mem_univ g, fun _ => ?_⟩
        have hg : g = h₀.1 := by ext i; exact Fin.elim0 i
        exact ⟨h₀, hh₀, by rw [hg]; rfl⟩
      rw [huniv]
      exact isOpen_univ
  · have hpre : (QuotientGroup.mk : GL (Fin n) ℝ → GL (Fin n) ℝ ⧸ centerGL n) ⁻¹' (piSLpm n '' U) =
        toSLpm ⁻¹' (U ∪ (fun h : SLpm n => negOneSLpm n * h) ⁻¹' U) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
      constructor
      · rintro ⟨h, hhU, heq⟩
        have hrel : h.1⁻¹ * g ∈ centerGL n := QuotientGroup.eq.mp heq
        obtain ⟨a, ha, hza⟩ := hrel
        have hg_eq : g = scalGL a h.1 := by
          have h1 : h.1⁻¹ * g = scalGL a 1 := by
            ext1; rw [hza, val_scalGL ha, Units.val_one]
          calc g = h.1 * (h.1⁻¹ * g) := by group
            _ = h.1 * scalGL a 1 := by rw [h1]
            _ = scalGL a (h.1 * 1) := (scalGL_mul_left a h.1 1).symm
            _ = scalGL a h.1 := by rw [mul_one]
        rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
        · right
          have hg_neg : g = scalGL (-a) (negOneSLpm n * h).1 := by
            ext1
            rw [hg_eq, val_scalGL ha, val_scalGL (neg_ne_zero.mpr ha)]
            change a • (h.1 : Mat n) = (-a) • (((-1 : GL (Fin n) ℝ) * h.1 : GL (Fin n) ℝ) : Mat n)
            rw [Units.val_mul, neg_smul]
            have hneg1 : ((-1 : GL (Fin n) ℝ) : Mat n) = -(1 : Mat n) := by
              ext i j; simp [Matrix.one_apply]
            rw [hneg1, Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_neg]
          rw [hg_neg, toSLpm_scalGL_pos (neg_pos.mpr ha_neg), toSLpm_of_mem, ← mul_assoc,
            negOneSLpm_mul_self, one_mul]
          exact hhU
        · left
          rw [hg_eq, toSLpm_scalGL_pos ha_pos, toSLpm_of_mem]
          exact hhU
      · rintro (h1 | h2)
        · exact ⟨toSLpm g, h1, piSLpm_toSLpm g⟩
        · refine ⟨negOneSLpm n * toSLpm g, h2, ?_⟩
          rw [map_mul, piSLpm_toSLpm]
          have hneg : piSLpm n (negOneSLpm n) = 1 := by
            change QuotientGroup.mk (-1 : GL (Fin n) ℝ) = 1
            rw [QuotientGroup.eq_one_iff]
            refine ⟨-1, by norm_num, ?_⟩
            ext i j; simp [Matrix.one_apply]; split_ifs <;> ring
          rw [hneg, one_mul]
    rw [hpre]
    exact (hU.union (hU.preimage (continuous_const.mul continuous_id))).preimage continuous_toSLpm

def haarQuot (n : ℕ) : Measure (GL (Fin n) ℝ ⧸ centerGL n) :=
  (haarSLpm n).map (piSLpm n)

instance isMulLeftInvariant_haarQuot : IsMulLeftInvariant (haarQuot n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨h, rfl⟩ := piSLpm_surjective x
  unfold haarQuot
  rw [Measure.map_map (measurable_const_mul (piSLpm n h)) measurable_piSLpm]
  have hcomp : (piSLpm n h * ·) ∘ piSLpm n = piSLpm n ∘ (h * ·) := by
    funext k; exact (map_mul (piSLpm n) h k).symm
  rw [hcomp, ← Measure.map_map measurable_piSLpm (measurable_const_mul h), map_mul_left_eq_self]

instance isFiniteMeasureOnCompacts_haarQuot : IsFiniteMeasureOnCompacts (haarQuot n) := by
  refine ⟨fun K hK => ?_⟩
  rw [haarQuot, Measure.map_apply measurable_piSLpm hK.isClosed.measurableSet]
  by_cases hn : n = 0
  · subst hn
    rw [haarSLpm, Measure.map_apply measurable_toSLpm
      (hK.isClosed.measurableSet.preimage measurable_piSLpm),
      Measure.restrict_apply
        ((hK.isClosed.measurableSet.preimage measurable_piSLpm).preimage measurable_toSLpm)]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) haarR_zero_univ_lt_top
  · have hcov_ex : ∀ x : K, ∃ C : Set (SLpm n), IsCompact C ∧ x.1 ∈ piSLpm n '' interior C := by
      intro x
      obtain ⟨h, hh⟩ := piSLpm_surjective x.1
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds h
      exact ⟨C, hC_comp, ⟨h, mem_interior_iff_mem_nhds.mpr hC_nhds, hh⟩⟩
    choose C hC_comp hC_mem using hcov_ex
    have hcov : K ⊆ ⋃ x : K, piSLpm n '' interior (C x) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hC_mem ⟨y, hy⟩⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => piSLpm n '' interior (C x))
      (fun x => isOpenMap_piSLpm _ isOpen_interior) hcov
    set Ctot : Set (SLpm n) := ⋃ x ∈ t, C x
    have hCtot_comp : IsCompact Ctot := t.isCompact_biUnion fun x _ => hC_comp x
    have hK_sub : K ⊆ piSLpm n '' Ctot := by
      intro y hy
      have hy' := ht hy
      simp only [Set.mem_iUnion] at hy'
      obtain ⟨x, hx_mem, h, hh_int, rfl⟩ := hy'
      exact ⟨h, Set.mem_biUnion hx_mem (interior_subset hh_int), rfl⟩
    have hpre_sub : piSLpm n ⁻¹' K ⊆ Ctot ∪ (fun h : SLpm n => negOneSLpm n * h) '' Ctot := by
      intro h hh
      obtain ⟨c, hc_mem, hceq⟩ := hK_sub hh
      have hrel : c.1⁻¹ * h.1 ∈ centerGL n := QuotientGroup.eq.mp hceq
      obtain ⟨a, ha, hza⟩ := hrel
      have ha_pow : |a| ^ n = 1 := by
        have hdet := congrArg (fun M : Mat n => |M.det|) hza
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_pow,
          Units.val_mul, Matrix.det_mul, abs_mul] at hdet
        have hc_inv : |((c.1⁻¹ : GL (Fin n) ℝ) : Mat n).det| = 1 := (SLpm n).inv_mem c.2
        rw [hc_inv, show |(h.1 : Mat n).det| = 1 from h.2, one_mul] at hdet
        exact hdet.symm
      have habs_a : |a| = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := pow_lt_one₀ (abs_nonneg a) hlt hn
          linarith
        · have := one_lt_pow₀ hgt hn
          linarith
      rcases abs_eq (zero_le_one' ℝ) |>.mp habs_a with rfl | rfl
      · left
        have h1 : c.1⁻¹ * h.1 = 1 := by ext1; rw [hza, one_smul, Units.val_one]
        have hch : h = c := Subtype.ext (by calc h.1 = c.1 * (c.1⁻¹ * h.1) := by group
          _ = c.1 := by rw [h1, mul_one])
        rwa [hch]
      · right
        have hneg : c.1⁻¹ * h.1 = (-1 : GL (Fin n) ℝ) := by
          ext1
          rw [hza]
          ext i j
          simp [Matrix.one_apply]
          split_ifs <;> ring
        have hch : h = negOneSLpm n * c := Subtype.ext (by
          change h.1 = (-1 : GL (Fin n) ℝ) * c.1
          calc h.1 = c.1 * (c.1⁻¹ * h.1) := by group
            _ = c.1 * (-1 : GL (Fin n) ℝ) := by rw [hneg]
            _ = (-1 : GL (Fin n) ℝ) * c.1 := by simp)
        exact ⟨c, hc_mem, hch.symm⟩
    have hunion_comp : IsCompact (Ctot ∪ (fun h : SLpm n => negOneSLpm n * h) '' Ctot) :=
      hCtot_comp.union (hCtot_comp.image (continuous_const.mul continuous_id))
    exact lt_of_le_of_lt (measure_mono hpre_sub) hunion_comp.measure_lt_top

instance isOpenPosMeasure_haarQuot : IsOpenPosMeasure (haarQuot n) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [haarQuot, Measure.map_apply measurable_piSLpm hU.measurableSet]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨h, rfl⟩ := piSLpm_surjective x
  exact ((hU.preimage continuous_piSLpm).measure_pos (haarSLpm n) ⟨h, hx⟩).ne'

instance isHaarMeasure_haarQuot : IsHaarMeasure (haarQuot n) where

theorem lintegral_XiRQuot_rpow_eq_SLpm (ε : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((XiRQuot n x) ^ (2 + ε)) ∂haarQuot n =
      ∫⁻ h : SLpm n, ENNReal.ofReal ((XiR n h.1) ^ (2 + ε)) ∂haarSLpm n := by
  have hf : Measurable fun x : GL (Fin n) ℝ ⧸ centerGL n =>
      ENNReal.ofReal ((XiRQuot n x) ^ (2 + ε)) :=
    ENNReal.measurable_ofReal.comp (continuous_XiRQuot.measurable.pow_const _)
  rw [haarQuot, lintegral_map hf measurable_piSLpm]
  rfl

theorem lintegral_XiRQuot_rpow_lt_top (μ : Measure (GL (Fin n) ℝ ⧸ centerGL n)) [IsHaarMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x, ENNReal.ofReal ((XiRQuot n x) ^ (2 + ε)) ∂μ < ⊤ := by
  rw [isMulLeftInvariant_eq_smul μ (haarQuot n), lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul, lintegral_XiRQuot_rpow_eq_SLpm]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lintegral_XiR_rpow_SLpm_lt_top (haarSLpm n) hε)

theorem memLp_XiRQuot (μ : Measure (GL (Fin n) ℝ ⧸ centerGL n)) [IsHaarMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (XiRQuot n) (ENNReal.ofReal (2 + ε)) μ := by
  have hmeas : AEStronglyMeasurable (XiRQuot n) μ := continuous_XiRQuot.aestronglyMeasurable
  have hp0 : ENNReal.ofReal (2 + ε) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have hptop : ENNReal.ofReal (2 + ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop hmeas).mpr ?_
  rw [ENNReal.toReal_ofReal (by linarith)]
  have heq : (fun x : GL (Fin n) ℝ ⧸ centerGL n => ‖XiRQuot n x‖ₑ ^ (2 + ε)) =
      fun x => ENNReal.ofReal ((XiRQuot n x) ^ (2 + ε)) := by
    funext x
    rw [Real.enorm_eq_ofReal (XiRQuot_pos x).le, ENNReal.ofReal_rpow_of_pos (XiRQuot_pos x)]
  rw [heq]
  exact lintegral_XiRQuot_rpow_lt_top μ hε

end Selberg.Induction.ArchModel
