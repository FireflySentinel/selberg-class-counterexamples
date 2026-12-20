module

public import SelbergOrthogonality.Induction.ArchKFinite
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

open MeasureTheory Measure Filter Topology Finset Matrix Set
open scoped ContDiff InnerProductSpace ENNReal NNReal
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Automorphic.Reduce
open Selberg.Induction.ArchKFinite

namespace Selberg.Induction.ArchBruhat

section ParabolicGroups

variable {n r : ℕ}

def borelBlk (n : ℕ) : Fin n → Fin n := id

theorem monotone_borelBlk (n : ℕ) : Monotone (borelBlk n) := monotone_id

def Nsub (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular ∧
    ∀ i : Fin n, (u : Matrix (Fin n) (Fin n) ℝ) i i = 1}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one, fun i => by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨?_, fun i => ?_⟩
    · rw [Units.val_mul]
      exact ha.1.mul hb.1
    · rw [Units.val_mul, upper_mul_diag ha.1 hb.1, ha.2 i, hb.2 i, mul_one]
  inv_mem' {a} ha := by
    have hu : ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular := by
      let _ := Units.invertible a
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, fun i => ?_⟩
    have h1 := upper_mul_diag ha.1 hu i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, ha.2 i, one_mul] at h1
    exact h1.symm

def UpperGL (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {b | (b : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular}
  one_mem' := by
    change ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular
    rw [Units.val_one]
    exact blockTriangular_one
  mul_mem' {a b} ha hb := by
    change ((a * b : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular
    rw [Units.val_mul]
    exact ha.mul hb
  inv_mem' {a} ha := by
    change ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular
    let _ := Units.invertible a
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular ha

def Psub (blk : Fin n → Fin r) : Subgroup (GL (Fin n) ℝ) where
  carrier := {p | (p : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk}
  one_mem' := by
    change ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk
    rw [Units.val_one]
    exact blockTriangular_one
  mul_mem' {a b} ha hb := by
    change ((a * b : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk
    rw [Units.val_mul]
    exact ha.mul hb
  inv_mem' {a} ha := by
    change ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk
    let _ := Units.invertible a
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular ha

theorem upperGL_le_Psub {blk : Fin n → Fin r} (hblk : Monotone blk) : UpperGL n ≤ Psub blk := by
  intro b hb i j hij
  have hji : j < i := by
    by_contra h
    exact not_lt_of_ge (hblk (le_of_not_gt h)) hij
  exact hb hji

def Msub (blk : Fin n → Fin r) : Subgroup (GL (Fin n) ℝ) where
  carrier := {m | (m : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk ∧
    (m : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (OrderDual.toDual ∘ blk)}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one,
    by rw [Units.val_one]; exact blockTriangular_one⟩
  mul_mem' {a b} ha hb := ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1,
    by rw [Units.val_mul]; exact ha.2.mul hb.2⟩
  inv_mem' {a} ha := by
    let _ := Units.invertible a
    refine ⟨?_, ?_⟩
    · rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular ha.1
    · rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular ha.2

theorem mem_Msub_iff {blk : Fin n → Fin r} {m : GL (Fin n) ℝ} :
    m ∈ Msub blk ↔ ∀ i j : Fin n, blk i ≠ blk j → (m : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h2 (show OrderDual.toDual (blk j) < OrderDual.toDual (blk i) from hlt)
    · exact h1 hgt
  · intro h
    refine ⟨fun i j hij => h i j (ne_of_gt hij), fun i j hij => h i j (ne_of_lt hij)⟩

theorem Msub_le_Psub (blk : Fin n → Fin r) : Msub blk ≤ Psub blk := fun _ hm => hm.1

theorem block_mul_diag {α : Type*} [LinearOrder α] {blk : Fin n → α}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.BlockTriangular blk) (hB : B.BlockTriangular blk) {i j : Fin n}
    (hij : blk i = blk j) :
    (A * B) i j = ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk k = blk i), A i k * B k j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.filter_subset (fun k : Fin n => blk k = blk i) Finset.univ)]
  intro k _ hk
  have hne : blk k ≠ blk i := by simpa using hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hA hlt, zero_mul]
  · rw [hB (hij ▸ hgt), mul_zero]

def NPsub (blk : Fin n → Fin r) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk ∧
    ∀ i j : Fin n, blk i = blk j →
      (u : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 1 else 0}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one,
    fun i j _ => by simp [Matrix.one_apply]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1, fun i j hij => ?_⟩
    rw [Units.val_mul, block_mul_diag ha.1 hb.1 hij]
    rw [Finset.sum_eq_single i]
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul, hb.2 i j hij]
    · intro k hk hki
      have hbk : blk k = blk i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi
      exact absurd (by simp) hi
  inv_mem' {a} ha := by
    have hu : ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular blk := by
      let _ := Units.invertible a
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, fun i j hij => ?_⟩
    have h1 := block_mul_diag ha.1 hu hij
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul] at h1
      exact h1.symm
    · intro k hk hki
      have hbk : blk k = blk i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi
      exact absurd (by simp) hi

theorem NPsub_le_Psub (blk : Fin n → Fin r) : NPsub blk ≤ Psub blk := fun _ hu => hu.1

def NMsub (blk : Fin n → Fin r) : Subgroup (GL (Fin n) ℝ) := Nsub n ⊓ Msub blk

def oppNPsub (blk : Fin n → Fin r) : Subgroup (GL (Fin n) ℝ) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (OrderDual.toDual ∘ blk) ∧
    ∀ i j : Fin n, blk i = blk j →
      (u : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 1 else 0}
  one_mem' := ⟨by rw [Units.val_one]; exact blockTriangular_one,
    fun i j _ => by simp [Matrix.one_apply]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1, fun i j hij => ?_⟩
    have hij' : (OrderDual.toDual ∘ blk) i = (OrderDual.toDual ∘ blk) j := congrArg OrderDual.toDual hij
    rw [Units.val_mul, block_mul_diag ha.1 hb.1 hij']
    rw [Finset.sum_eq_single i]
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul, hb.2 i j hij]
    · intro k hk hki
      have hbk : blk k = blk i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi
      exact absurd (by simp) hi
  inv_mem' {a} ha := by
    have hu : ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (OrderDual.toDual ∘ blk) := by
      let _ := Units.invertible a
      rw [Matrix.coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hu, fun i j hij => ?_⟩
    have hij' : (OrderDual.toDual ∘ blk) i = (OrderDual.toDual ∘ blk) j := congrArg OrderDual.toDual hij
    have h1 := block_mul_diag ha.1 hu hij'
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · rw [ha.2 i i rfl, ite_eq_left rfl, one_mul] at h1
      exact h1.symm
    · intro k hk hki
      have hbk : blk k = blk i := (Finset.mem_filter.mp hk).2
      rw [ha.2 i k hbk.symm, ite_eq_right (Ne.symm hki), zero_mul]
    · intro hi
      exact absurd (by simp) hi

theorem single_mul_single_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) (s t : ℝ) :
    Matrix.single a b s * Matrix.single a b t = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Matrix.single_apply]
  split_ifs with h1 h2
  · exact absurd (h1.2.trans h2.1.symm) hab.symm
  · simp
  · simp
  · simp

def transvGL {n : ℕ} (a b : Fin n) (hab : a ≠ b) (t : ℝ) : GL (Fin n) ℝ where
  val := 1 + Matrix.single a b t
  inv := 1 + Matrix.single a b (-t)
  val_inv := by
    simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_zero hab, add_zero,
      add_assoc, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
  inv_val := by
    simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_zero hab, add_zero,
      add_assoc, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero]

def simpleRootGL (n : ℕ) (j : Fin (n - 1)) (t : ℝ) : GL (Fin n) ℝ :=
  transvGL ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp [Fin.ext_iff]) t

theorem simpleRootGL_mem_Nsub (n : ℕ) (j : Fin (n - 1)) (t : ℝ) :
    simpleRootGL n j t ∈ Nsub n := by
  let i₀ : Fin n := ⟨j.val, by omega⟩
  let i₁ : Fin n := ⟨j.val + 1, by omega⟩
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i₀ i₁ t) a b = 0
    have hlt : b < a := hab
    have hne : ¬ (i₀ = a ∧ i₁ = b) := by
      rintro ⟨rfl, rfl⟩
      have : i₁.val < i₀.val := hlt
      simp only [i₀, i₁] at this
      omega
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hlt), Matrix.single_apply,
      ite_eq_right hne, zero_add]
  · change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i₀ i₁ t) a a = 1
    have hne : ¬ (i₀ = a ∧ i₁ = a) := by
      rintro ⟨h1, h2⟩
      have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only [i₀, i₁] at h1' h2'
      omega
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, ite_eq_right hne, add_zero]

def simpleRoot (n : ℕ) (j : Fin (n - 1)) (t : ℝ) : Nsub n :=
  ⟨simpleRootGL n j t, simpleRootGL_mem_Nsub n j t⟩

def superDiagSum (u : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin (n - 1), u ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩

theorem superDiagSum_one : superDiagSum (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold superDiagSum
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.one_apply_ne]
  simp [Fin.ext_iff]

theorem superDiagSum_mul {a b : GL (Fin n) ℝ} (ha : a ∈ Nsub n) (hb : b ∈ Nsub n) :
    superDiagSum ((a * b : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      superDiagSum (a : Matrix (Fin n) (Fin n) ℝ) +
      superDiagSum (b : Matrix (Fin n) (Fin n) ℝ) := by
  unfold superDiagSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set i₀ : Fin n := ⟨j.val, by omega⟩
  set i₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  rw [Finset.sum_eq_single_of_mem i₁ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  · rw [ha.2 i₀, hb.2 i₁, one_mul, mul_one, add_comm]
  · intro k hk hki₁
    have hki₀ : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hki₀ with hlt | hgt
    · rw [ha.1 hlt, zero_mul]
    · have hgt1 : i₁ < k := by
        have h1 : i₀.val < k.val := hgt
        have h2 : k.val ≠ i₁.val := fun e => hki₁ (Fin.ext e)
        show i₁.val < k.val
        simp only [i₀, i₁] at h1 h2 ⊢
        omega
      rw [hb.1 hgt1, mul_zero]

def psiInf (n : ℕ) : Nsub n →* ℂ where
  toFun u := Complex.exp (2 * Real.pi * Complex.I * (superDiagSum (u.1 : Matrix (Fin n) (Fin n) ℝ) : ℂ))
  map_one' := by
    change Complex.exp (2 * Real.pi * Complex.I * (superDiagSum (1 : Matrix (Fin n) (Fin n) ℝ) : ℂ)) = 1
    rw [superDiagSum_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  map_mul' a b := by
    change Complex.exp (2 * Real.pi * Complex.I *
      (superDiagSum ((a.1 * b.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) : ℂ)) = _
    rw [superDiagSum_mul a.2 b.2, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem superDiagSum_simpleRoot (n : ℕ) (j : Fin (n - 1)) (t : ℝ) :
    superDiagSum ((simpleRoot n j t).1 : Matrix (Fin n) (Fin n) ℝ) = t := by
  let i₀ : Fin n := ⟨j.val, by omega⟩
  let i₁ : Fin n := ⟨j.val + 1, by omega⟩
  unfold superDiagSum
  rw [Finset.sum_eq_single j]
  · change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i₀ i₁ t) i₀ i₁ = t
    rw [Matrix.add_apply, Matrix.one_apply_ne (by simp [i₀, i₁, Fin.ext_iff]), Matrix.single_apply_same,
      zero_add]
  · intro k _ hkj
    let k₀ : Fin n := ⟨k.val, by omega⟩
    let k₁ : Fin n := ⟨k.val + 1, by omega⟩
    change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i₀ i₁ t) k₀ k₁ = 0
    have hne : ¬ (i₀ = k₀ ∧ i₁ = k₁) := by
      rintro ⟨h1, _⟩
      exact hkj (Fin.ext (congrArg Fin.val h1).symm)
    rw [Matrix.add_apply, Matrix.one_apply_ne (by simp [k₀, k₁, Fin.ext_iff]), Matrix.single_apply,
      ite_eq_right hne, zero_add]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem psiInf_simpleRoot_half (n : ℕ) (j : Fin (n - 1)) :
    psiInf n (simpleRoot n j (1 / 2)) = -1 := by
  change Complex.exp (2 * Real.pi * Complex.I *
    (superDiagSum ((simpleRoot n j (1 / 2)).1 : Matrix (Fin n) (Fin n) ℝ) : ℂ)) = -1
  rw [superDiagSum_simpleRoot]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

def psiM (blk : Fin n → Fin r) : NMsub blk →* ℂ where
  toFun m := psiInf n ⟨m.1, m.2.1⟩
  map_one' := (psiInf n).map_one
  map_mul' a b := (psiInf n).map_mul ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩

end ParabolicGroups

section BruhatGeometry

variable {n r : ℕ}

def permMat (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem permMat_one : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

theorem permMat_mul (σ τ : Equiv.Perm (Fin n)) : permMat σ * permMat τ = permMat (σ * τ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [permMat, h]
  · intro k _ hkj
    simp [permMat, hkj]
  · intro h
    exact absurd (Finset.mem_univ _) h

def permGL (σ : Equiv.Perm (Fin n)) : GL (Fin n) ℝ where
  val := permMat σ
  inv := permMat σ⁻¹
  val_inv := by rw [permMat_mul, mul_inv_cancel, permMat_one]
  inv_val := by rw [permMat_mul, inv_mul_cancel, permMat_one]

theorem permGL_mul (σ τ : Equiv.Perm (Fin n)) : permGL σ * permGL τ = permGL (σ * τ) :=
  Units.ext (permMat_mul σ τ)

theorem permGL_inv (σ : Equiv.Perm (Fin n)) : (permGL σ)⁻¹ = permGL σ⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [permGL_mul, mul_inv_cancel]; exact Units.ext permMat_one)

theorem permMat_mul_apply (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (permMat σ * A) i j = A (σ⁻¹ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · simp [permMat]
  · intro k _ hk
    have hne : i ≠ σ k := fun e => hk (by rw [e]; simp)
    simp [permMat, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_permMat_apply (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (A * permMat σ) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permMat]
  · intro k _ hk
    simp [permMat, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMat_conj_apply (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (permMat σ * A * permMat σ⁻¹) i j = A (σ⁻¹ i) (σ⁻¹ j) := by
  rw [mul_permMat_apply, permMat_mul_apply]

theorem permGL_conj_transv (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) (t : ℝ) :
    permGL σ * transvGL a b hab t * (permGL σ)⁻¹ =
      transvGL (σ a) (σ b) (σ.injective.ne hab) t := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, permGL_inv]
  change (permMat σ * (1 + Matrix.single a b t) * permMat σ⁻¹) i j =
    (1 + Matrix.single (σ a) (σ b) t) i j
  rw [permMat_conj_apply, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.single_apply]
  have h1 : (σ⁻¹ i = σ⁻¹ j) ↔ (i = j) := σ⁻¹.injective.eq_iff
  have h2 : (a = σ⁻¹ i ∧ b = σ⁻¹ j) ↔ (σ a = i ∧ σ b = j) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; simp, by rw [h2]; simp⟩
    · rintro ⟨rfl, rfl⟩; simp
  simp only [h1, h2]

theorem transvGL_mem_NPsub {blk : Fin n → Fin r} {a b : Fin n} (hab : blk a < blk b) (t : ℝ) :
    transvGL a b (fun e => (ne_of_lt hab) (congrArg blk e)) t ∈ NPsub blk := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single a b t) i j = 0
    have hne : i ≠ j := fun e => (ne_of_gt hij) (congrArg blk e)
    have hns : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.single_apply, ite_eq_right hns, zero_add]
  · change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single a b t) i j = if i = j then 1 else 0
    have hns : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact (ne_of_lt hab) hij
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ite_eq_right hns, add_zero]

abbrev CellType (blk : Fin n → Fin r) :=
  {c : Fin n → Fin r // ∃ σ : Equiv.Perm (Fin n), blk ∘ σ = c}

theorem cellType_card_eq (blk : Fin n → Fin r) (c : CellType blk) (a : Fin r) :
    (Finset.univ.filter fun i : Fin n => c.1 i = a).card =
      (Finset.univ.filter fun k : Fin n => blk k = a).card := by
  obtain ⟨σ, hσ⟩ := c.2
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [← hσ] using hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨σ⁻¹ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply σ k⟩
    rw [← hσ]
    simpa using hk

def blockIso (blk : Fin n → Fin r) (c : CellType blk) (a : Fin r) :
    {i : Fin n // c.1 i = a} ≃o {k : Fin n // blk k = a} :=
  let s₁ := Finset.univ.filter fun i : Fin n => c.1 i = a
  let s₂ := Finset.univ.filter fun k : Fin n => blk k = a
  let e₁ : {i : Fin n // c.1 i = a} ≃o s₁ :=
    { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let e₂ : s₂ ≃o {k : Fin n // blk k = a} :=
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  (e₁.trans ((s₁.orderIsoOfFin rfl).symm.trans
    ((Fin.castOrderIso (cellType_card_eq blk c a)).trans (s₂.orderIsoOfFin rfl)))).trans e₂

def repPerm (blk : Fin n → Fin r) (c : CellType blk) : Equiv.Perm (Fin n) where
  toFun i := (blockIso blk c (c.1 i) ⟨i, rfl⟩).1
  invFun k := ((blockIso blk c (blk k)).symm ⟨k, rfl⟩).1
  left_inv i := by
    dsimp only
    have hblk : blk (blockIso blk c (c.1 i) ⟨i, rfl⟩).1 = c.1 i :=
      (blockIso blk c (c.1 i) ⟨i, rfl⟩).2
    have hstep : ∀ (a : Fin r) (x : {k : Fin n // blk k = a}) (ha : a = c.1 i),
        ((blockIso blk c a).symm x).1 = ((blockIso blk c (c.1 i)).symm ⟨x.1, ha ▸ x.2⟩).1 := by
      rintro _ x rfl; rfl
    rw [hstep (blk (blockIso blk c (c.1 i) ⟨i, rfl⟩).1) _ hblk]
    simp
  right_inv k := by
    dsimp only
    have hc : c.1 ((blockIso blk c (blk k)).symm ⟨k, rfl⟩).1 = blk k :=
      ((blockIso blk c (blk k)).symm ⟨k, rfl⟩).2
    have hstep : ∀ (a : Fin r) (x : {i : Fin n // c.1 i = a}) (ha : a = blk k),
        (blockIso blk c a x).1 = (blockIso blk c (blk k) ⟨x.1, ha ▸ x.2⟩).1 := by
      rintro _ x rfl; rfl
    rw [hstep (c.1 ((blockIso blk c (blk k)).symm ⟨k, rfl⟩).1) _ hc]
    simp

theorem blk_comp_repPerm (blk : Fin n → Fin r) (c : CellType blk) :
    blk ∘ repPerm blk c = c.1 := by
  funext i
  exact (blockIso blk c (c.1 i) ⟨i, rfl⟩).2

theorem repPerm_mono_block (blk : Fin n → Fin r) (c : CellType blk) {i j : Fin n}
    (h : c.1 i = c.1 j) : repPerm blk c i < repPerm blk c j ↔ i < j := by
  have hstep : ∀ (a b : Fin r) (hab : a = b) (x : {t : Fin n // c.1 t = a}),
      (blockIso blk c a x).1 = (blockIso blk c b ⟨x.1, hab ▸ x.2⟩).1 := by
    rintro a _ rfl x; rfl
  have hj : repPerm blk c j = (blockIso blk c (c.1 i) ⟨j, h.symm⟩).1 :=
    hstep (c.1 j) (c.1 i) h.symm ⟨j, rfl⟩
  rw [hj]
  change (blockIso blk c (c.1 i) ⟨i, rfl⟩) < (blockIso blk c (c.1 i) ⟨j, h.symm⟩) ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

theorem repPerm_symm_mono_block (blk : Fin n → Fin r) (c : CellType blk) {a b : Fin n}
    (h : blk a = blk b) : (repPerm blk c)⁻¹ a < (repPerm blk c)⁻¹ b ↔ a < b := by
  have hc : c.1 ((repPerm blk c)⁻¹ a) = c.1 ((repPerm blk c)⁻¹ b) := by
    have ha := congrFun (blk_comp_repPerm blk c) ((repPerm blk c)⁻¹ a)
    have hb := congrFun (blk_comp_repPerm blk c) ((repPerm blk c)⁻¹ b)
    simp only [Function.comp_apply] at ha hb
    have ha' : (repPerm blk c) ((repPerm blk c)⁻¹ a) = a := by simp
    have hb' : (repPerm blk c) ((repPerm blk c)⁻¹ b) = b := by simp
    rw [ha'] at ha
    rw [hb'] at hb
    rw [← ha, ← hb, h]
  have h1 := (repPerm_mono_block blk c hc).symm
  have ha' : (repPerm blk c) ((repPerm blk c)⁻¹ a) = a := by simp
  have hb' : (repPerm blk c) ((repPerm blk c)⁻¹ b) = b := by simp
  rwa [ha', hb'] at h1

def repW (blk : Fin n → Fin r) (c : CellType blk) : GL (Fin n) ℝ :=
  permGL (repPerm blk c)

def openCell (blk : Fin n → Fin r) : CellType blk :=
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => OrderDual.toDual (blk i))
  ⟨blk ∘ σ, σ, rfl⟩

theorem antitone_openCell (blk : Fin n → Fin r) : Antitone (openCell blk).1 := by
  intro i j hij
  exact Tuple.monotone_sort (fun k : Fin n => OrderDual.toDual (blk k)) hij

theorem antitone_eq_of_card_eq {f g : Fin n → Fin r} (hf : Antitone f) (hg : Antitone g)
    (hcard : ∀ a : Fin r, (Finset.univ.filter fun i => f i = a).card =
      (Finset.univ.filter fun i => g i = a).card) : f = g := by
  have hge : ∀ a : Fin r, (Finset.univ.filter fun i => a ≤ f i).card =
      (Finset.univ.filter fun i => a ≤ g i).card := fun a => by
    have hs : ∀ h : Fin n → Fin r,
        (Finset.univ.filter fun i => a ≤ h i).card =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r => a ≤ b),
          (Finset.univ.filter fun i => h i = b).card := fun h => by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    rw [hs f, hs g]
    exact Finset.sum_congr rfl fun b _ => hcard b
  funext i
  by_contra hne
  have hlt_aux : ∀ (u v : Fin n → Fin r), Antitone u → Antitone v →
      (∀ a, (Finset.univ.filter fun j => a ≤ u j).card =
        (Finset.univ.filter fun j => a ≤ v j).card) →
      v i < u i → False := by
    intro u v hu hv hge' hlt
    have hsub : (Finset.univ.filter fun j => u i ≤ v j) ⊂
        (Finset.univ.filter fun j => u i ≤ u j) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, ?_⟩
        simp [not_le.mpr hlt]
      · intro j hj
        have hvj : u i ≤ v j := (Finset.mem_filter.mp hj).2
        have hji : j < i := by
          by_contra hij
          have hle : v j ≤ v i := hv (le_of_not_gt hij)
          exact not_lt_of_ge (hvj.trans hle) hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu hji.le⟩
    exact (Finset.card_lt_card hsub).ne (hge' (u i)).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_aux g f hg hf (fun a => (hge a).symm) hlt
  · exact hlt_aux f g hf hg hge hgt

theorem eq_openCell_iff_antitone (blk : Fin n → Fin r) (c : CellType blk) :
    c = openCell blk ↔ Antitone c.1 := by
  constructor
  · rintro rfl; exact antitone_openCell blk
  · intro hc
    apply Subtype.ext
    refine antitone_eq_of_card_eq hc (antitone_openCell blk) fun a => ?_
    rw [cellType_card_eq blk c a, cellType_card_eq blk (openCell blk) a]

def wP (blk : Fin n → Fin r) : GL (Fin n) ℝ := repW blk (openCell blk)

theorem borel_bruhat_decomp : ∀ (n : ℕ) (g : GL (Fin n) ℝ),
    ∃ (b : UpperGL n) (σ : Equiv.Perm (Fin n)) (u : Nsub n), g = b.1 * permGL σ * u.1
  | 0, g => by
    refine ⟨1, 1, 1, ?_⟩
    apply Units.ext
    ext i
    exact i.elim0
  | n + 1, g => by
    have hcol : ∃ i : Fin (n + 1), (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hdet : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (n + 1)) h0
      exact (Matrix.isUnits_det_units g).ne_zero hdet
    let s : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i => (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 ≠ 0
    have hsne : s.Nonempty := by
      obtain ⟨i, hi⟩ := hcol
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let p : Fin (n + 1) := s.max' hsne
    have hp_nz : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p 0 ≠ 0 :=
      (Finset.mem_filter.mp (Finset.max'_mem s hsne)).2
    have hp_below : ∀ i : Fin (n + 1), p < i →
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 = 0 := by
      intro i hi
      by_contra hne
      have hle : i ≤ p := Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact not_lt_of_ge hle hi
    let L₁M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        if i = p then (if j = p then ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p 0)⁻¹ else 0)
        else if i = j then 1
        else if j = p ∧ i < p then
          -((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0) *
            ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p 0)⁻¹
        else 0
    have hL₁_up : L₁M.IsUpperTriangular := by
      intro i j hij
      dsimp only [L₁M, Matrix.of_apply]
      split_ifs with h1 h2 h3 h4
      · subst h1; subst h2; exact absurd hij (lt_irrefl _)
      · rfl
      · subst h3; exact absurd hij (lt_irrefl _)
      · have hlt : j < i := hij
        rw [h4.1] at hlt
        exact absurd hlt (lt_asymm h4.2)
      · rfl
    have hL₁_det : IsUnit L₁M.det := by
      rw [Matrix.det_of_isUpperTriangular hL₁_up]
      refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_).isUnit
      dsimp only [L₁M, Matrix.of_apply]
      by_cases hi : i = p
      · simp [hi, hp_nz]
      · simp [hi]
    let L₁ : GL (Fin (n + 1)) ℝ := ((Matrix.isUnit_iff_isUnit_det L₁M).mpr hL₁_det).unit
    have hL₁_mem : L₁ ∈ UpperGL (n + 1) := hL₁_up
    have hL₁g_col0 : ∀ i : Fin (n + 1),
        ((L₁ * g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 =
          if i = p then 1 else 0 := by
      intro i
      rw [Units.val_mul, Matrix.mul_apply]
      change ∑ k : Fin (n + 1), L₁M i k * (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k 0 = _
      by_cases hip : i = p
      · subst hip
        rw [Finset.sum_eq_single p]
        · simp [L₁M, hp_nz]
        · intro k _ hki
          simp [L₁M, hki]
        · simp
      · rw [ite_eq_right hip]
        rcases lt_or_gt_of_ne hip with hlt | hgt
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Finset.sum_eq_single_of_mem p (Finset.mem_erase.mpr ⟨Ne.symm hip, Finset.mem_univ p⟩)]
          · simp only [L₁M, Matrix.of_apply, hip, ↓reduceIte, hlt, and_true]
            field_simp [hp_nz]
            ring
          · intro k hk hkp
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [L₁M, hip, Ne.symm hki, hkp]
        · refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hki : k = i
          · subst hki; rw [hp_below k hgt, mul_zero]
          · simp [L₁M, hip, Ne.symm hki, not_lt.mpr hgt.le]
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (L₁ * g : GL (Fin (n + 1)) ℝ)
    let R₁M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        if i = j then 1
        else if i = 0 ∧ 0 < j then -(A p j)
        else 0
    have hR₁_up : R₁M.IsUpperTriangular := by
      intro i j hij
      dsimp only [R₁M, Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1; exact absurd hij (lt_irrefl _)
      · rw [h2.1] at hij; exact absurd hij (not_lt.mpr (Fin.zero_le j))
      · rfl
    have hR₁_diag : ∀ i : Fin (n + 1), R₁M i i = 1 := fun i => by simp [R₁M]
    have hR₁_det : IsUnit R₁M.det := by
      rw [Matrix.det_of_isUpperTriangular hR₁_up]
      simp [hR₁_diag]
    let R₁ : GL (Fin (n + 1)) ℝ := ((Matrix.isUnit_iff_isUnit_det R₁M).mpr hR₁_det).unit
    have hR₁_mem : R₁ ∈ Nsub (n + 1) := ⟨hR₁_up, hR₁_diag⟩
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (L₁ * g * R₁ : GL (Fin (n + 1)) ℝ)
    have hB_col0 : ∀ i : Fin (n + 1), B i 0 = if i = p then 1 else 0 := by
      intro i
      change (A * R₁M) i 0 = _
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · rw [hR₁_diag 0, mul_one]
        exact hL₁g_col0 i
      · intro k _ hk0
        have : R₁M k 0 = 0 := by simp [R₁M, hk0]
        rw [this, mul_zero]
      · simp
    have hB_rowp : ∀ j : Fin (n + 1), B p j = if j = 0 then 1 else 0 := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0; simpa using hB_col0 p
      · rw [ite_eq_right hj0]
        have hjpos : (0 : Fin (n + 1)) < j := Fin.pos_of_ne_zero hj0
        change (A * R₁M) p j = 0
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
          Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)]
        · have hp0 : A p 0 = 1 := by
            change ((L₁ * g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p 0 = 1
            rw [hL₁g_col0 p, ite_eq_left rfl]
          simp [R₁M, Ne.symm hj0, hjpos, hp0]
        · intro k hk hkj
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [R₁M, hkj, hk0]
    let M' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B (p.succAbove i) j.succ
    have hB_det : B.det = (-1 : ℝ) ^ p.val * M'.det := by
      have hexp := Matrix.det_succ_column_zero B
      rw [Finset.sum_eq_single p] at hexp
      · rw [hB_col0 p, ite_eq_left rfl, mul_one] at hexp
        simpa [M', Matrix.submatrix] using hexp
      · intro i _ hip
        rw [hB_col0 i, ite_eq_right hip, mul_zero, zero_mul]
      · simp
    have hM'_det : IsUnit M'.det := by
      have hB_nz : B.det ≠ 0 := (Matrix.isUnits_det_units (L₁ * g * R₁)).ne_zero
      rw [hB_det] at hB_nz
      exact (right_ne_zero_of_mul hB_nz).isUnit
    let g' : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det M').mpr hM'_det).unit
    obtain ⟨b', σ', u', hg'⟩ := borel_bruhat_decomp n g'
    let rmP : (i : Fin (n + 1)) → i ≠ p → Fin n := fun i hi =>
      if h : i < p then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
    have hrmP_succ : ∀ (i : Fin (n + 1)) (hi : i ≠ p), p.succAbove (rmP i hi) = i := fun i hi => by
      dsimp only [rmP, Fin.succAbove]
      by_cases h1 : i < p
      · have hcast : (⟨i.val, by omega⟩ : Fin n).castSucc < p := h1
        simp only [h1, ↓reduceDIte, hcast, ↓reduceIte]
        rfl
      · have hne : i.val ≠ p.val := fun e => hi (Fin.ext e)
        have hlt : p.val < i.val := by
          have : ¬ i.val < p.val := h1
          omega
        have hncast : ¬ (⟨i.val - 1, by omega⟩ : Fin n).castSucc < p := by
          change ¬ (i.val - 1 < p.val)
          omega
        simp only [h1, ↓reduceDIte, hncast, ↓reduceIte]
        ext
        simp only [Fin.val_succ]
        omega
    have hrmP_cancel : ∀ k : Fin n, rmP (p.succAbove k) (Fin.succAbove_ne p k) = k := fun k => by
      apply Fin.succAbove_right_injective (p := p)
      exact hrmP_succ (p.succAbove k) (Fin.succAbove_ne p k)
    let E₁M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        if hi : i = p then (if j = p then 1 else 0)
        else if hj : j = p then 0
        else (b'.1 : Matrix (Fin n) (Fin n) ℝ) (rmP i hi) (rmP j hj)
    have hE₁_up : E₁M.IsUpperTriangular := by
      intro i j hij
      dsimp only [E₁M, Matrix.of_apply]
      split_ifs with hi hjp hj
      · subst hi; subst hjp; exact absurd hij (lt_irrefl _)
      · rfl
      · rfl
      · refine b'.2 ?_
        have hmono : rmP j hj < rmP i hi := by
          by_contra hle
          have hge := Fin.succAbove_le_succAbove_iff (p := p).mpr (le_of_not_gt hle)
          rw [hrmP_succ i hi, hrmP_succ j hj] at hge
          exact not_lt_of_ge hge hij
        exact hmono
    have hE₁_det : IsUnit E₁M.det := by
      rw [Matrix.det_of_isUpperTriangular hE₁_up]
      refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_).isUnit
      dsimp only [E₁M, Matrix.of_apply]
      by_cases hi : i = p
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hbd := (Matrix.isUnits_det_units b'.1).ne_zero
        rw [Matrix.det_of_isUpperTriangular b'.2] at hbd
        exact Finset.prod_ne_zero_iff.mp hbd _ (Finset.mem_univ _)
    let E₁ : GL (Fin (n + 1)) ℝ := ((Matrix.isUnit_iff_isUnit_det E₁M).mpr hE₁_det).unit
    have hE₁_mem : E₁ ∈ UpperGL (n + 1) := hE₁_up
    let E₂M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        if hi : i = 0 then (if j = 0 then 1 else 0)
        else if hj : j = 0 then 0
        else (u'.1 : Matrix (Fin n) (Fin n) ℝ) (i.pred hi) (j.pred hj)
    have hE₂_up : E₂M.IsUpperTriangular := by
      intro i j hij
      dsimp only [E₂M, Matrix.of_apply]
      split_ifs with hi hj0 hj
      · subst hi; subst hj0; exact absurd hij (lt_irrefl _)
      · rfl
      · rfl
      · refine u'.2.1 ?_
        exact Fin.pred_lt_pred_iff.mpr hij
    have hE₂_diag : ∀ i : Fin (n + 1), E₂M i i = 1 := fun i => by
      dsimp only [E₂M, Matrix.of_apply]
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, u'.2.2]
    have hE₂_det : IsUnit E₂M.det := by
      rw [Matrix.det_of_isUpperTriangular hE₂_up]
      simp [hE₂_diag]
    let E₂ : GL (Fin (n + 1)) ℝ := ((Matrix.isUnit_iff_isUnit_det E₂M).mpr hE₂_det).unit
    have hE₂_mem : E₂ ∈ Nsub (n + 1) := ⟨hE₂_up, hE₂_diag⟩
    let σ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun j => if hj : j = 0 then p else p.succAbove (σ' (j.pred hj))
        invFun := fun i => if hi : i = p then 0 else (σ'⁻¹ (rmP i hi)).succ
        left_inv := fun j => by
          by_cases hj : j = 0
          · simp [hj]
          · simp [hj, Fin.succAbove_ne, hrmP_cancel]
        right_inv := fun i => by
          by_cases hi : i = p
          · simp [hi]
          · simp [hi, Fin.succ_ne_zero, hrmP_succ] }
    have hB_eq : L₁ * g * R₁ = E₁ * permGL σ * E₂ := by
      apply Units.ext
      ext i j
      change B i j = (E₁M * permMat σ * E₂M) i j
      rw [Matrix.mul_apply]
      by_cases hi : i = p
      · subst hi
        rw [hB_rowp j]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · rw [mul_permMat_apply]
          have hσ0 : σ 0 = p := by simp [σ]
          rw [hσ0]
          simp [E₁M, E₂M]
        · intro k _ hk0
          rw [mul_permMat_apply]
          have hσk : σ k ≠ p := by simp [σ, hk0, Fin.succAbove_ne]
          simp [E₁M, hσk]
        · simp
      · by_cases hj : j = 0
        · subst hj
          rw [hB_col0 i, ite_eq_right hi]
          rw [Finset.sum_eq_single (0 : Fin (n + 1))]
          · rw [mul_permMat_apply]
            have hσ0 : σ 0 = p := by simp [σ]
            rw [hσ0]
            simp [E₁M, hi]
          · intro k _ hk0
            simp [E₂M, hk0]
          · simp
        · let i' : Fin n := rmP i hi
          let j' : Fin n := j.pred hj
          have hi_eq : p.succAbove i' = i := hrmP_succ i hi
          have hj_eq : j'.succ = j := Fin.succ_pred j hj
          have hBij : B i j = M' i' j' := by
            rw [← hi_eq, ← hj_eq]
            rfl
          rw [hBij]
          have hg'_ij := congrFun (congrFun (congrArg (fun x : GL (Fin n) ℝ =>
            (x : Matrix (Fin n) (Fin n) ℝ)) hg') i') j'
          change M' i' j' = ((b'.1 : Matrix (Fin n) (Fin n) ℝ) * permMat σ' *
            (u'.1 : Matrix (Fin n) (Fin n) ℝ)) i' j' at hg'_ij
          rw [hg'_ij, Matrix.mul_apply, Fin.sum_univ_succ]
          have hterm0 : (E₁M * permMat σ) i 0 * E₂M 0 j = 0 := by simp [E₂M, hj]
          rw [hterm0, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_permMat_apply, mul_permMat_apply]
          have hσk : σ k.succ = p.succAbove (σ' k) := by simp [σ, Fin.succ_ne_zero]
          rw [hσk]
          have h1 : E₁M i (p.succAbove (σ' k)) = (b'.1 : Matrix _ _ ℝ) i' (σ' k) := by
            simp [E₁M, hi, Fin.succAbove_ne, i', hrmP_cancel]
          have h2 : E₂M k.succ j = (u'.1 : Matrix _ _ ℝ) k j' := by
            simp [E₂M, Fin.succ_ne_zero, hj, j']
          rw [h1, h2]
    refine ⟨⟨L₁⁻¹ * E₁, (UpperGL (n + 1)).mul_mem ((UpperGL (n + 1)).inv_mem hL₁_mem) hE₁_mem⟩,
      σ, ⟨E₂ * R₁⁻¹, (Nsub (n + 1)).mul_mem hE₂_mem ((Nsub (n + 1)).inv_mem hR₁_mem)⟩, ?_⟩
    calc g = L₁⁻¹ * (L₁ * g * R₁) * R₁⁻¹ := by group
      _ = L₁⁻¹ * (E₁ * permGL σ * E₂) * R₁⁻¹ := by rw [hB_eq]
      _ = (L₁⁻¹ * E₁) * permGL σ * (E₂ * R₁⁻¹) := by group

theorem parabolic_bruhat_decomp {blk : Fin n → Fin r} (hblk : Monotone blk) (g : GL (Fin n) ℝ) :
    ∃ (c : CellType blk) (p : Psub blk) (u : Nsub n), g = p.1 * repW blk c * u.1 := by
  obtain ⟨b, σ, u, rfl⟩ := borel_bruhat_decomp n g
  let c : CellType blk := ⟨blk ∘ σ, σ, rfl⟩
  let m : GL (Fin n) ℝ := permGL (σ * (repPerm blk c)⁻¹)
  have hm : m ∈ Msub blk := by
    rw [mem_Msub_iff]
    intro i j hij
    change permMat (σ * (repPerm blk c)⁻¹) i j = 0
    simp only [permMat, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro heq
    apply hij
    rw [heq]
    have h1 : blk (σ ((repPerm blk c)⁻¹ j)) = c.1 ((repPerm blk c)⁻¹ j) := rfl
    have h2 := congrFun (blk_comp_repPerm blk c) ((repPerm blk c)⁻¹ j)
    simp only [Function.comp_apply] at h2
    have hinv : (repPerm blk c) ((repPerm blk c)⁻¹ j) = j := by simp
    rw [hinv] at h2
    exact h1.trans h2.symm
  have hp : b.1 * m ∈ Psub blk := (Psub blk).mul_mem (upperGL_le_Psub hblk b.2) (Msub_le_Psub blk hm)
  refine ⟨c, ⟨b.1 * m, hp⟩, u, ?_⟩
  simp only [m, repW, mul_assoc, permGL_mul, inv_mul_cancel, mul_one]

def cellSet (blk : Fin n → Fin r) (c : CellType blk) : Set (GL (Fin n) ℝ) :=
  {g | ∃ (p : Psub blk) (u : Nsub n), g = p.1 * repW blk c * u.1}

def blockSubmatrix (blk : Fin n → Fin r) (a : Fin r) (k : Fin (n + 1))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {i : Fin n // a ≤ blk i} {j : Fin n // j.val < k.val} ℝ :=
  M.submatrix Subtype.val Subtype.val

def blockRank (blk : Fin n → Fin r) (a : Fin r) (k : Fin (n + 1)) (g : GL (Fin n) ℝ) : ℕ :=
  (blockSubmatrix blk a k (g : Matrix (Fin n) (Fin n) ℝ)).rank

theorem blockSubmatrix_mul_left_P {blk : Fin n → Fin r} (a : Fin r) (k : Fin (n + 1))
    (p : Psub blk) (M : Matrix (Fin n) (Fin n) ℝ) :
    blockSubmatrix blk a k ((p.1 : Matrix (Fin n) (Fin n) ℝ) * M) =
      ((p.1 : Matrix (Fin n) (Fin n) ℝ).submatrix (fun i : {i : Fin n // a ≤ blk i} => i.1)
        (fun i : {i : Fin n // a ≤ blk i} => i.1)) * blockSubmatrix blk a k M := by
  let P : Matrix (Fin n) (Fin n) ℝ := p.1
  change blockSubmatrix blk a k (P * M) =
    (P.submatrix (fun i : {i : Fin n // a ≤ blk i} => i.1)
      (fun i : {i : Fin n // a ≤ blk i} => i.1)) * blockSubmatrix blk a k M
  ext i j
  simp only [blockSubmatrix, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun t : Fin n => a ≤ blk t) (fun _ => by simp)
    (fun t => P i.1 t * M t j.1)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun t _ ht => ?_
  have hlt : blk t < a := by simpa using ht
  have hp : P.BlockTriangular blk := p.2
  rw [hp (lt_of_lt_of_le hlt i.2), zero_mul]

theorem isUnit_P_tailBlock {blk : Fin n → Fin r} (a : Fin r) (p : Psub blk) :
    IsUnit (((p.1 : Matrix (Fin n) (Fin n) ℝ).submatrix (fun i : {i : Fin n // a ≤ blk i} => i.1)
      (fun i : {i : Fin n // a ≤ blk i} => i.1)).det) := by
  let P_a : Matrix {i : Fin n // a ≤ blk i} {i : Fin n // a ≤ blk i} ℝ :=
    (p.1 : Matrix _ _ ℝ).submatrix Subtype.val Subtype.val
  let Q_a : Matrix {i : Fin n // a ≤ blk i} {i : Fin n // a ≤ blk i} ℝ :=
    (((p⁻¹ : Psub blk).1 : GL (Fin n) ℝ) : Matrix _ _ ℝ).submatrix Subtype.val Subtype.val
  have hmul : P_a * Q_a = 1 := by
    ext i j
    have h1 := congrFun (congrFun (blockSubmatrix_mul_left_P a ⟨n, Nat.lt_succ_self n⟩ p
      (((p⁻¹ : Psub blk).1 : GL (Fin n) ℝ) : Matrix _ _ ℝ)) i) ⟨j.1, j.1.isLt⟩
    have hmul1 : (p.1 : Matrix (Fin n) (Fin n) ℝ) * (((p⁻¹ : Psub blk).1 : GL (Fin n) ℝ) : Matrix _ _ ℝ) = 1 := by
      rw [← Units.val_mul]
      change ((p * p⁻¹ : Psub blk).1 : Matrix (Fin n) (Fin n) ℝ) = 1
      rw [mul_inv_cancel]
      rfl
    rw [hmul1] at h1
    change (P_a * Q_a) i j = (1 : Matrix _ _ ℝ) i j
    have h1' : (1 : Matrix (Fin n) (Fin n) ℝ) i.1 j.1 = (P_a * Q_a) i j := h1
    rw [← h1', Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (left_ne_zero_of_mul_eq_one hdet).isUnit

theorem blockSubmatrix_mul_right_N {blk : Fin n → Fin r} (a : Fin r) (k : Fin (n + 1))
    (M : Matrix (Fin n) (Fin n) ℝ) (u : Nsub n) :
    blockSubmatrix blk a k (M * (u.1 : Matrix (Fin n) (Fin n) ℝ)) =
      blockSubmatrix blk a k M *
        ((u.1 : Matrix (Fin n) (Fin n) ℝ).submatrix (fun j : {j : Fin n // j.val < k.val} => j.1)
          (fun j : {j : Fin n // j.val < k.val} => j.1)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := u.1
  change blockSubmatrix blk a k (M * U) =
    blockSubmatrix blk a k M *
      (U.submatrix (fun j : {j : Fin n // j.val < k.val} => j.1)
        (fun j : {j : Fin n // j.val < k.val} => j.1))
  ext i j
  simp only [blockSubmatrix, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun t : Fin n => t.val < k.val) (fun _ => by simp)
    (fun t => M i.1 t * U t j.1)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun t _ ht => ?_
  have hlt : j.1 < t := by
    have : k.val ≤ t.val := by simpa using ht
    exact Fin.lt_def.mpr (lt_of_lt_of_le j.2 this)
  have hu : U.IsUpperTriangular := u.2.1
  rw [hu hlt, mul_zero]

theorem isUnit_N_headBlock (k : Fin (n + 1)) (u : Nsub n) :
    IsUnit (((u.1 : Matrix (Fin n) (Fin n) ℝ).submatrix (fun j : {j : Fin n // j.val < k.val} => j.1)
      (fun j : {j : Fin n // j.val < k.val} => j.1)).det) := by
  let U_k : Matrix {j : Fin n // j.val < k.val} {j : Fin n // j.val < k.val} ℝ :=
    (u.1 : Matrix _ _ ℝ).submatrix Subtype.val Subtype.val
  have hup : U_k.BlockTriangular (fun j : {j : Fin n // j.val < k.val} => j.1) := by
    intro i j hij
    exact u.2.1 hij
  have hdet : U_k.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (by
      intro i j hij
      exact u.2.1 hij)]
    exact Finset.prod_eq_one fun i _ => u.2.2 i.1
  rw [hdet]
  exact isUnit_one

theorem blockRank_mul_left_P {blk : Fin n → Fin r} (a : Fin r) (k : Fin (n + 1))
    (p : Psub blk) (g : GL (Fin n) ℝ) :
    blockRank blk a k (p.1 * g) = blockRank blk a k g := by
  unfold blockRank
  rw [Units.val_mul, blockSubmatrix_mul_left_P]
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_P_tailBlock a p)

theorem blockRank_mul_right_N {blk : Fin n → Fin r} (a : Fin r) (k : Fin (n + 1))
    (g : GL (Fin n) ℝ) (u : Nsub n) :
    blockRank blk a k (g * u.1) = blockRank blk a k g := by
  unfold blockRank
  rw [Units.val_mul, blockSubmatrix_mul_right_N]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_N_headBlock k u)

theorem blockRank_repW (blk : Fin n → Fin r) (a : Fin r) (k : Fin (n + 1)) (c : CellType blk) :
    blockRank blk a k (repW blk c) =
      (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ a ≤ c.1 j).card := by
  unfold blockRank blockSubmatrix repW
  let M := (permMat (repPerm blk c)).submatrix
    (fun i : {i : Fin n // a ≤ blk i} => i.1) (fun j : {j : Fin n // j.val < k.val} => j.1)
  let idx : {j : Fin n // j.val < k.val ∧ a ≤ c.1 j} ↪ {i : Fin n // a ≤ blk i} :=
    ⟨fun j => ⟨repPerm blk c j.1, by
        have h1 := congrFun (blk_comp_repPerm blk c) j.1
        change blk (repPerm blk c j.1) = c.1 j.1 at h1
        rw [h1]
        exact j.2.2⟩,
      fun j₁ j₂ h => Subtype.ext ((repPerm blk c).injective (congrArg Subtype.val h))⟩
  have hcols : LinearMap.range M.mulVecLin =
      Submodule.span ℝ (Set.range fun j : {j : Fin n // j.val < k.val ∧ a ≤ c.1 j} =>
        (Pi.single (idx j) (1 : ℝ) : {i : Fin n // a ≤ blk i} → ℝ)) := by
    rw [Matrix.range_mulVecLin]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : a ≤ c.1 j.1
      · refine Submodule.subset_span ⟨⟨j.1, j.2, hj⟩, ?_⟩
        ext i
        change (Pi.single (idx ⟨j.1, j.2, hj⟩) (1 : ℝ) : {i : Fin n // a ≤ blk i} → ℝ) i = M i j
        simp only [Pi.single_apply, M, Matrix.submatrix_apply, permMat, Matrix.of_apply]
        have hidx : (idx ⟨j.1, j.2, hj⟩).1 = repPerm blk c j.1 := rfl
        by_cases h : i.1 = repPerm blk c j.1 <;> simp [Subtype.ext_iff, hidx, h]
      · have hzero : M.transpose j = 0 := by
          ext i
          change M i j = 0
          simp only [M, Matrix.submatrix_apply, permMat, Matrix.of_apply, ite_eq_right_iff,
            one_ne_zero, imp_false]
          intro heq
          apply hj
          have h1 := congrFun (blk_comp_repPerm blk c) j.1
          change blk (repPerm blk c j.1) = c.1 j.1 at h1
          rw [← h1, ← heq]
          exact i.2
        change M.transpose j ∈ _
        rw [hzero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨⟨j.1, j.2.1⟩, ?_⟩
      ext i
      change M i ⟨j.1, j.2.1⟩ = (Pi.single (idx j) (1 : ℝ) : {i : Fin n // a ≤ blk i} → ℝ) i
      simp only [Pi.single_apply, M, Matrix.submatrix_apply, permMat, Matrix.of_apply]
      have hidx : (idx j).1 = repPerm blk c j.1 := rfl
      by_cases h : i.1 = repPerm blk c j.1 <;> simp [Subtype.ext_iff, hidx, h]
  change M.rank = _
  rw [Matrix.rank, hcols]
  have hlin : LinearIndependent ℝ (fun j : {j : Fin n // j.val < k.val ∧ a ≤ c.1 j} =>
      (Pi.single (idx j) (1 : ℝ) : {i : Fin n // a ≤ blk i} → ℝ)) :=
    (Pi.linearIndependent_single_one {i : Fin n // a ≤ blk i} ℝ).comp idx idx.injective
  rw [finrank_span_eq_card hlin]
  exact Fintype.card_subtype _

theorem cellType_eq_of_blockRank_eq {blk : Fin n → Fin r} {c₁ c₂ : CellType blk}
    (h : ∀ a k, blockRank blk a k (repW blk c₁) = blockRank blk a k (repW blk c₂)) : c₁ = c₂ := by
  apply Subtype.ext
  funext j
  have hge : ∀ a : Fin r, a ≤ c₁.1 j ↔ a ≤ c₂.1 j := fun a => by
    have h1 := h a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have h2 := h a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rw [blockRank_repW, blockRank_repW] at h1 h2
    have hstep : ∀ c : CellType blk,
        (Finset.univ.filter fun t : Fin n => t.val < j.val + 1 ∧ a ≤ c.1 t).card =
        (Finset.univ.filter fun t : Fin n => t.val < j.val ∧ a ≤ c.1 t).card +
          if a ≤ c.1 j then 1 else 0 := fun c => by
      by_cases ha : a ≤ c.1 j
      · rw [ite_eq_left ha]
        have hins : (Finset.univ.filter fun t : Fin n => t.val < j.val + 1 ∧ a ≤ c.1 t) =
            insert j (Finset.univ.filter fun t : Fin n => t.val < j.val ∧ a ≤ c.1 t) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨ht, hct⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
            · exact Or.inr ⟨hlt, hct⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hlt, hct⟩)
            · exact ⟨Nat.lt_succ_self _, ha⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hct⟩
        rw [hins, Finset.card_insert_of_notMem (by simp)]
      · rw [ite_eq_right ha, add_zero]
        congr 1
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ht, hct⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
          · exact ⟨hlt, hct⟩
          · exact absurd (Fin.ext heq ▸ hct) ha
        · rintro ⟨hlt, hct⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hct⟩
    rw [hstep c₁, hstep c₂, h2] at h1
    by_cases ha1 : a ≤ c₁.1 j <;> by_cases ha2 : a ≤ c₂.1 j <;> simp [ha1, ha2] at h1 ⊢
  exact le_antisymm ((hge (c₁.1 j)).mp le_rfl) ((hge (c₂.1 j)).mpr le_rfl)

theorem det_eq_one_of_blockUnitriangular {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (b : ι → α) (S : Matrix ι ι ℝ) (htri : S.BlockTriangular b)
    (hdiag : ∀ i j : ι, b i = b j → S i j = if i = j then 1 else 0) : S.det = 1 := by
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hsub : S.toSquareBlock b a = 1 := by
    ext i j
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    rw [hdiag i.1 j.1 (i.2.trans j.2.symm)]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun e => h (Subtype.ext e)
      simp [h, hne]
  rw [hsub, Matrix.det_one]

theorem card_le_rank_of_submatrix_isUnit_det {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [DecidableEq β] (A : Matrix α β ℝ) (embI : γ → α) (embJ : γ → β)
    (hdet : IsUnit (A.submatrix embI embJ).det) :
    Fintype.card γ ≤ A.rank := by
  let S : Matrix γ γ ℝ := A.submatrix embI embJ
  let ι : (γ → ℝ) →ₗ[ℝ] (β → ℝ) :=
    { toFun := fun w b => ∑ g ∈ Finset.univ.filter (fun g : γ => embJ g = b), w g
      map_add' := fun w₁ w₂ => by ext b; simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by ext b; simp [Finset.mul_sum] }
  let proj : (α → ℝ) →ₗ[ℝ] (γ → ℝ) :=
    { toFun := fun v g => v (embI g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : ∀ w : γ → ℝ, proj (A.mulVecLin (ι w)) = S.mulVecLin w := fun w => by
    ext g
    change ∑ b : β, A (embI g) b * (∑ g' ∈ Finset.univ.filter (fun g' : γ => embJ g' = b), w g') =
      ∑ g' : γ, A (embI g) (embJ g') * w g'
    simp_rw [Finset.mul_sum]
    have hcongr : ∀ b : β,
        ∑ g' ∈ Finset.univ.filter (fun g' : γ => embJ g' = b), A (embI g) b * w g' =
        ∑ g' ∈ Finset.univ.filter (fun g' : γ => embJ g' = b), A (embI g) (embJ g') * w g' :=
      fun b => Finset.sum_congr rfl fun g' hg' => by rw [(Finset.mem_filter.mp hg').2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hinj : Function.Injective (A.mulVecLin.comp ι) := by
    intro w₁ w₂ h
    have h1 : S *ᵥ w₁ = S *ᵥ w₂ := by
      have hp := congrArg proj h
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, hcomp, hcomp] at hp
    have h2 := congrArg (S⁻¹ *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hdet] using h2
  have hle_range : LinearMap.range (A.mulVecLin.comp ι) ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨ι w, rfl⟩
  calc Fintype.card γ
      = Module.finrank ℝ (γ → ℝ) := (Module.finrank_pi ℝ).symm
    _ = Module.finrank ℝ (LinearMap.range (A.mulVecLin.comp ι)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) := Submodule.finrank_mono hle_range
    _ = A.rank := rfl

theorem blockRank_oppNP_ge (blk : Fin n → Fin r) (a : Fin r) (k : Fin (n + 1))
    (c : CellType blk) (p : Psub blk) (y : oppNPsub blk) :
    blockRank blk a k (repW blk c) ≤ blockRank blk a k (p.1 * y.1 * repW blk c) := by
  rw [mul_assoc, blockRank_mul_left_P, blockRank_repW]
  unfold blockRank
  set A : Matrix {i : Fin n // a ≤ blk i} {j : Fin n // j.val < k.val} ℝ :=
    blockSubmatrix blk a k ((y.1 * repW blk c : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  let J₀ := {j : Fin n // j.val < k.val ∧ a ≤ c.1 j}
  let embI : J₀ → {i : Fin n // a ≤ blk i} := fun j =>
    ⟨repPerm blk c j.1, by
      have h1 : blk (repPerm blk c j.1) = c.1 j.1 := congrFun (blk_comp_repPerm blk c) j.1
      rw [h1]
      exact j.2.2⟩
  let embJ : J₀ → {j : Fin n // j.val < k.val} := fun j => ⟨j.1, j.2.1⟩
  have hS_eq : ∀ j₁ j₂ : J₀, (A.submatrix embI embJ) j₁ j₂ =
      (y.1 : Matrix (Fin n) (Fin n) ℝ) (embI j₁).1 (embI j₂).1 := fun j₁ j₂ => by
    simp only [A, blockSubmatrix, Matrix.submatrix_apply, Units.val_mul, repW]
    exact mul_permMat_apply (y.1 : Matrix (Fin n) (Fin n) ℝ) (repPerm blk c) (embI j₁).1 j₂.1
  have hS_det : (A.submatrix embI embJ).det = 1 :=
    det_eq_one_of_blockUnitriangular (fun j : J₀ => OrderDual.toDual (blk (embI j).1))
      (A.submatrix embI embJ)
      (fun j₁ j₂ hlt => by rw [hS_eq]; exact y.2.1 hlt)
      (fun j₁ j₂ hb => by
        rw [hS_eq, y.2.2 _ _ hb]
        by_cases h : j₁ = j₂
        · subst h; simp
        · have hne : (embI j₁).1 ≠ (embI j₂).1 := fun e =>
            h (Subtype.ext ((repPerm blk c).injective e))
          simp [h, hne])
  have hle : Fintype.card J₀ ≤ A.rank :=
    card_le_rank_of_submatrix_isUnit_det A embI embJ (by rw [hS_det]; exact isUnit_one)
  have hcard : (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ a ≤ c.1 j).card =
      Fintype.card J₀ := (Fintype.card_subtype _).symm
  rw [hcard]
  exact hle

def cellWeight (blk : Fin n → Fin r) (c : CellType blk) : ℕ :=
  ∑ a : Fin r, ∑ k : Fin (n + 1), blockRank blk a k (repW blk c)

theorem cellWeight_lt_of_ne_openCell (blk : Fin n → Fin r) {c : CellType blk}
    (hc : c ≠ openCell blk) : cellWeight blk c < cellWeight blk (openCell blk) := by
  have hle : ∀ a k, blockRank blk a k (repW blk c) ≤ blockRank blk a k (repW blk (openCell blk)) := by
    intro a k
    rw [blockRank_repW, blockRank_repW]
    let f := (openCell blk).1
    have hf : Antitone f := antitone_openCell blk
    have htot : (Finset.univ.filter fun j : Fin n => a ≤ c.1 j).card =
        (Finset.univ.filter fun j : Fin n => a ≤ f j).card := by
      have hs : ∀ u : CellType blk,
          (Finset.univ.filter fun j : Fin n => a ≤ u.1 j).card =
          ∑ b ∈ Finset.univ.filter (fun b : Fin r => a ≤ b),
            (Finset.univ.filter fun j : Fin n => u.1 j = b).card := fun u => by
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp
        · intro b₁ _ b₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      rw [hs c, hs (openCell blk)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [cellType_card_eq blk c b, cellType_card_eq blk (openCell blk) b]
    by_cases hcase : ∃ j : Fin n, j.val < k.val ∧ ¬ (a ≤ f j)
    · obtain ⟨j₀, hj₀k, hj₀a⟩ := hcase
      have hsub : (Finset.univ.filter fun j : Fin n => a ≤ f j) ⊆
          (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ a ≤ f j) := by
        intro j hj
        have hfj : a ≤ f j := (Finset.mem_filter.mp hj).2
        have hlt : j < j₀ := by
          by_contra hge
          exact hj₀a (hfj.trans (hf (le_of_not_gt hge)))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_trans hlt hj₀k, hfj⟩
      calc (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ a ≤ c.1 j).card
          ≤ (Finset.univ.filter fun j : Fin n => a ≤ c.1 j).card :=
            Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
        _ = (Finset.univ.filter fun j : Fin n => a ≤ f j).card := htot
        _ ≤ (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ a ≤ f j).card := Finset.card_le_card hsub
    · push Not at hcase
      have heq : (Finset.univ.filter fun j : Fin n => j.val < k.val ∧ a ≤ f j) =
          (Finset.univ.filter fun j : Fin n => j.val < k.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact hcase j
      rw [heq]
      exact Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hne : ∃ a k, blockRank blk a k (repW blk c) < blockRank blk a k (repW blk (openCell blk)) := by
    by_contra hall
    push Not at hall
    apply hc
    exact cellType_eq_of_blockRank_eq fun a k => le_antisymm (hle a k) (hall a k)
  obtain ⟨a₀, k₀, hlt⟩ := hne
  unfold cellWeight
  refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun k _ => hle a k)
    ⟨a₀, Finset.mem_univ a₀, Finset.sum_lt_sum (fun k _ => hle a₀ k) ⟨k₀, Finset.mem_univ k₀, hlt⟩⟩

end BruhatGeometry

section BruhatCharts

variable {n r : ℕ}

abbrev OppIdx (blk : Fin n → Fin r) := {p : Fin n × Fin n // blk p.2 < blk p.1}

def oppMat (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if h : blk j < blk i then z ⟨(i, j), h⟩ else 0

theorem oppMat_tri (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) :
    (oppMat blk z).BlockTriangular (OrderDual.toDual ∘ blk) := by
  intro i j hij
  have hlt : blk i < blk j := hij
  have hne : i ≠ j := fun e => (ne_of_lt hlt) (congrArg blk e)
  have hnot : ¬ blk j < blk i := not_lt_of_gt hlt
  simp [oppMat, hne, hnot]

theorem oppMat_diag (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) {i j : Fin n} (hij : blk i = blk j) :
    oppMat blk z i j = if i = j then 1 else 0 := by
  have hnot : ¬ blk j < blk i := by rw [hij]; exact lt_irrefl _
  by_cases h : i = j <;> simp [oppMat, h, hnot]

theorem oppMat_det (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) : (oppMat blk z).det = 1 :=
  det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ blk) (oppMat blk z)
    (oppMat_tri blk z) (fun _ _ h => oppMat_diag blk z h)

def oppGL (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) : oppNPsub blk :=
  ⟨((Matrix.isUnit_iff_isUnit_det (oppMat blk z)).mpr (by rw [oppMat_det]; exact isUnit_one)).unit,
    oppMat_tri blk z, fun _ _ h => oppMat_diag blk z h⟩

def oppCoord (blk : Fin n → Fin r) (y : oppNPsub blk) : OppIdx blk → ℝ :=
  fun p => (y.1 : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2

theorem oppCoord_oppGL (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) :
    oppCoord blk (oppGL blk z) = z := by
  funext p
  change oppMat blk z p.1.1 p.1.2 = z p
  have hne : p.1.1 ≠ p.1.2 := fun e => (ne_of_gt p.2) (congrArg blk e)
  simp [oppMat, hne, p.2]

theorem oppGL_oppCoord (blk : Fin n → Fin r) (y : oppNPsub blk) :
    oppGL blk (oppCoord blk y) = y := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change oppMat blk (oppCoord blk y) i j = (y.1 : Matrix (Fin n) (Fin n) ℝ) i j
  rcases lt_trichotomy (blk i) (blk j) with hlt | heq | hgt
  · have hne : i ≠ j := fun e => (ne_of_lt hlt) (congrArg blk e)
    have hnot : ¬ blk j < blk i := not_lt_of_gt hlt
    rw [oppMat, Matrix.of_apply, ite_eq_right hne, dite_eq_right hnot]
    exact (y.2.1 (show OrderDual.toDual (blk j) < OrderDual.toDual (blk i) from hlt)).symm
  · rw [oppMat_diag blk _ heq, y.2.2 i j heq]
  · have hne : i ≠ j := fun e => (ne_of_gt hgt) (congrArg blk e)
    simp [oppMat, oppCoord, hne, hgt]

theorem oppGL_zero (blk : Fin n → Fin r) : oppGL blk 0 = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change oppMat blk 0 i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  by_cases h : i = j <;> simp [oppMat, Matrix.one_apply, h]

theorem oppMat_mul_apply (blk : Fin n → Fin r) (z₁ z₂ : OppIdx blk → ℝ) (p : OppIdx blk) :
    (oppMat blk z₁ * oppMat blk z₂) p.1.1 p.1.2 =
      z₁ p + z₂ p +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
          oppMat blk z₁ p.1.1 k * oppMat blk z₂ k p.1.2 := by
  have hne : p.1.1 ≠ p.1.2 := fun e => (ne_of_gt p.2) (congrArg blk e)
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.1.2⟩)]
  have h1 : oppMat blk z₁ p.1.1 p.1.1 * oppMat blk z₂ p.1.1 p.1.2 = z₂ p := by
    simp [oppMat, hne, p.2]
  have h2 : oppMat blk z₁ p.1.1 p.1.2 * oppMat blk z₂ p.1.2 p.1.2 = z₁ p := by
    simp [oppMat, hne, p.2]
  rw [h1, h2]
  have hsub : Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1) ⊆
      (Finset.univ.erase p.1.1).erase p.1.2 := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    refine Finset.mem_erase.mpr ⟨fun e => (ne_of_gt hk'.1) (congrArg blk e),
      Finset.mem_erase.mpr ⟨fun e => (ne_of_lt hk'.2) (congrArg blk e), Finset.mem_univ k⟩⟩
  have hsum : ∑ k ∈ (Finset.univ.erase p.1.1).erase p.1.2,
      oppMat blk z₁ p.1.1 k * oppMat blk z₂ k p.1.2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        oppMat blk z₁ p.1.1 k * oppMat blk z₂ k p.1.2 := by
    symm
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    have hk2 : k ≠ p.1.2 := (Finset.mem_erase.mp hk).1
    have hk1 : k ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hnot' : ¬ (blk p.1.2 < blk k ∧ blk k < blk p.1.1) := by simpa using hnot
    by_cases h1k : blk p.1.2 < blk k
    · have hge : blk p.1.1 ≤ blk k := not_lt.mp fun hlt => hnot' ⟨h1k, hlt⟩
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [oppMat_diag blk z₁ heq, ite_eq_right hk1.symm, zero_mul]
      · rw [oppMat_tri blk z₁ (show OrderDual.toDual (blk k) < OrderDual.toDual (blk p.1.1) from hgt), zero_mul]
    · have hle : blk k ≤ blk p.1.2 := not_lt.mp h1k
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [oppMat_diag blk z₂ heq, ite_eq_right hk2, mul_zero]
      · rw [oppMat_tri blk z₂ (show OrderDual.toDual (blk p.1.2) < OrderDual.toDual (blk k) from hlt), mul_zero]
  rw [hsum]
  ring

def tanPred (blk : Fin n → Fin r) (c : CellType blk) (p : OppIdx blk) : Prop :=
  (repPerm blk c)⁻¹ p.1.1 < (repPerm blk c)⁻¹ p.1.2

def normPred (blk : Fin n → Fin r) (c : CellType blk) (p : OppIdx blk) : Prop :=
  (repPerm blk c)⁻¹ p.1.2 < (repPerm blk c)⁻¹ p.1.1

instance instDecidablePredTanPred (blk : Fin n → Fin r) (c : CellType blk) :
    DecidablePred (tanPred blk c) := fun _ => inferInstanceAs (Decidable (_ < _))

instance instDecidablePredNormPred (blk : Fin n → Fin r) (c : CellType blk) :
    DecidablePred (normPred blk c) := fun _ => inferInstanceAs (Decidable (_ < _))

theorem not_tanPred_iff_normPred (blk : Fin n → Fin r) (c : CellType blk) (p : OppIdx blk) :
    ¬ tanPred blk c p ↔ normPred blk c p := by
  unfold tanPred normPred
  have hne : (repPerm blk c)⁻¹ p.1.1 ≠ (repPerm blk c)⁻¹ p.1.2 := fun e =>
    (ne_of_gt p.2) (congrArg blk ((repPerm blk c)⁻¹.injective e))
  constructor
  · intro h
    exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  · intro h
    exact not_lt_of_gt h

abbrev TanIdx (blk : Fin n → Fin r) (c : CellType blk) := {p : OppIdx blk // tanPred blk c p}

abbrev NormIdx (blk : Fin n → Fin r) (c : CellType blk) := {p : OppIdx blk // normPred blk c p}

def oppNPTan (blk : Fin n → Fin r) (c : CellType blk) : Subgroup (GL (Fin n) ℝ) where
  carrier := {x | x ∈ oppNPsub blk ∧ (repW blk c)⁻¹ * x * repW blk c ∈ Nsub n}
  one_mem' := ⟨(oppNPsub blk).one_mem, by simp [(Nsub n).one_mem]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(oppNPsub blk).mul_mem ha.1 hb.1, ?_⟩
    have hmul : (repW blk c)⁻¹ * (a * b) * repW blk c =
        ((repW blk c)⁻¹ * a * repW blk c) * ((repW blk c)⁻¹ * b * repW blk c) := by group
    rw [hmul]
    exact (Nsub n).mul_mem ha.2 hb.2
  inv_mem' {a} ha := by
    refine ⟨(oppNPsub blk).inv_mem ha.1, ?_⟩
    have hinv : (repW blk c)⁻¹ * a⁻¹ * repW blk c = ((repW blk c)⁻¹ * a * repW blk c)⁻¹ := by group
    rw [hinv]
    exact (Nsub n).inv_mem ha.2

def oppNPNorm (blk : Fin n → Fin r) (c : CellType blk) : Subgroup (GL (Fin n) ℝ) where
  carrier := {y | y ∈ oppNPsub blk ∧ (repW blk c)⁻¹ * y * repW blk c ∈ oppNPsub (borelBlk n)}
  one_mem' := ⟨(oppNPsub blk).one_mem, by simp [(oppNPsub (borelBlk n)).one_mem]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(oppNPsub blk).mul_mem ha.1 hb.1, ?_⟩
    have hmul : (repW blk c)⁻¹ * (a * b) * repW blk c =
        ((repW blk c)⁻¹ * a * repW blk c) * ((repW blk c)⁻¹ * b * repW blk c) := by group
    rw [hmul]
    exact (oppNPsub (borelBlk n)).mul_mem ha.2 hb.2
  inv_mem' {a} ha := by
    refine ⟨(oppNPsub blk).inv_mem ha.1, ?_⟩
    have hinv : (repW blk c)⁻¹ * a⁻¹ * repW blk c = ((repW blk c)⁻¹ * a * repW blk c)⁻¹ := by group
    rw [hinv]
    exact (oppNPsub (borelBlk n)).inv_mem ha.2

theorem conj_repW_inv_apply (blk : Fin n → Fin r) (c : CellType blk) (g : GL (Fin n) ℝ)
    (a b : Fin n) :
    (((repW blk c)⁻¹ * g * repW blk c : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b =
      (g : Matrix (Fin n) (Fin n) ℝ) (repPerm blk c a) (repPerm blk c b) := by
  rw [Units.val_mul, Units.val_mul, repW, permGL_inv]
  change (permMat (repPerm blk c)⁻¹ * (g : Matrix (Fin n) (Fin n) ℝ) * permMat (repPerm blk c)) a b = _
  rw [mul_permMat_apply, permMat_mul_apply, inv_inv]

theorem mem_oppNPTan_iff (blk : Fin n → Fin r) (c : CellType blk) {x : GL (Fin n) ℝ}
    (hx : x ∈ oppNPsub blk) :
    x ∈ oppNPTan blk c ↔ ∀ p : OppIdx blk, normPred blk c p →
      (x : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2 = 0 := by
  constructor
  · intro ht p hp
    have h1 := ht.2.1 (i := (repPerm blk c)⁻¹ p.1.1) (j := (repPerm blk c)⁻¹ p.1.2) hp
    rw [conj_repW_inv_apply] at h1
    simpa using h1
  · intro h
    refine ⟨hx, fun a b hab => ?_, fun a => ?_⟩
    · rw [conj_repW_inv_apply]
      rcases lt_trichotomy (blk (repPerm blk c a)) (blk (repPerm blk c b)) with hlt | heq | hgt
      · exact hx.1 (show OrderDual.toDual (blk (repPerm blk c b)) <
          OrderDual.toDual (blk (repPerm blk c a)) from hlt)
      · have hba : b < a := hab
        rw [hx.2 _ _ heq, ite_eq_right ((repPerm blk c).injective.ne (ne_of_gt hba))]
      · refine h ⟨(repPerm blk c a, repPerm blk c b), hgt⟩ ?_
        unfold normPred
        simpa using hab
    · rw [conj_repW_inv_apply, hx.2 _ _ rfl, ite_eq_left rfl]

theorem mem_oppNPNorm_iff (blk : Fin n → Fin r) (c : CellType blk) {y : GL (Fin n) ℝ}
    (hy : y ∈ oppNPsub blk) :
    y ∈ oppNPNorm blk c ↔ ∀ p : OppIdx blk, tanPred blk c p →
      (y : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2 = 0 := by
  constructor
  · intro hn p hp
    have h1 := hn.2.1 (i := (repPerm blk c)⁻¹ p.1.1) (j := (repPerm blk c)⁻¹ p.1.2)
      (show OrderDual.toDual ((repPerm blk c)⁻¹ p.1.2) < OrderDual.toDual ((repPerm blk c)⁻¹ p.1.1) from hp)
    rw [conj_repW_inv_apply] at h1
    simpa using h1
  · intro h
    refine ⟨hy, fun a b hab => ?_, fun a b hab => ?_⟩
    · have hlt_ab : a < b := hab
      rw [conj_repW_inv_apply]
      rcases lt_trichotomy (blk (repPerm blk c a)) (blk (repPerm blk c b)) with hlt | heq | hgt
      · exact hy.1 (show OrderDual.toDual (blk (repPerm blk c b)) <
          OrderDual.toDual (blk (repPerm blk c a)) from hlt)
      · rw [hy.2 _ _ heq, ite_eq_right ((repPerm blk c).injective.ne (ne_of_lt hlt_ab))]
      · refine h ⟨(repPerm blk c a, repPerm blk c b), hgt⟩ ?_
        unfold tanPred
        simpa using hlt_ab
    · rw [conj_repW_inv_apply, show a = b from hab, hy.2 _ _ rfl, ite_eq_left rfl, ite_eq_left rfl]

def tanEmbed (blk : Fin n → Fin r) (c : CellType blk) (x : TanIdx blk c → ℝ) : OppIdx blk → ℝ :=
  fun p => if h : tanPred blk c p then x ⟨p, h⟩ else 0

def normEmbed (blk : Fin n → Fin r) (c : CellType blk) (y : NormIdx blk c → ℝ) : OppIdx blk → ℝ :=
  fun p => if h : normPred blk c p then y ⟨p, h⟩ else 0

def oppNPTanGL (blk : Fin n → Fin r) (c : CellType blk) (x : TanIdx blk c → ℝ) : oppNPTan blk c :=
  ⟨(oppGL blk (tanEmbed blk c x)).1, (mem_oppNPTan_iff blk c (oppGL blk _).2).mpr fun p hp => by
    have h : (oppGL blk (tanEmbed blk c x)).1.1 p.1.1 p.1.2 = tanEmbed blk c x p :=
      congrFun (oppCoord_oppGL blk (tanEmbed blk c x)) p
    rw [h, tanEmbed, dite_eq_right ((not_tanPred_iff_normPred blk c p).mpr hp)]⟩

def oppNPNormGL (blk : Fin n → Fin r) (c : CellType blk) (y : NormIdx blk c → ℝ) : oppNPNorm blk c :=
  ⟨(oppGL blk (normEmbed blk c y)).1, (mem_oppNPNorm_iff blk c (oppGL blk _).2).mpr fun p hp => by
    have h : (oppGL blk (normEmbed blk c y)).1.1 p.1.1 p.1.2 = normEmbed blk c y p :=
      congrFun (oppCoord_oppGL blk (normEmbed blk c y)) p
    have hnn : ¬ normPred blk c p := fun hn => not_lt_of_gt hp hn
    rw [h, normEmbed, dite_eq_right hnn]⟩

def sliceFwd (blk : Fin n → Fin r) (c : CellType blk)
    (q : (NormIdx blk c → ℝ) × (TanIdx blk c → ℝ)) : OppIdx blk → ℝ :=
  oppCoord blk (oppGL blk (normEmbed blk c q.1) * oppGL blk (tanEmbed blk c q.2))

def sliceStep (blk : Fin n → Fin r) (c : CellType blk) (z : OppIdx blk → ℝ) :
    ℕ → OppIdx blk → ℝ × ℝ
  | 0, _ => (0, 0)
  | d + 1, p =>
    let s := ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
      (if h1 : blk k < blk p.1.1 then (sliceStep blk c z d ⟨(p.1.1, k), h1⟩).1 else 0) *
      (if h2 : blk p.1.2 < blk k then (sliceStep blk c z d ⟨(k, p.1.2), h2⟩).2 else 0)
    let v := z p - s
    if tanPred blk c p then (0, v) else (v, 0)

theorem sliceStep_stab (blk : Fin n → Fin r) (c : CellType blk) (z : OppIdx blk → ℝ) :
    ∀ (d : ℕ) (p : OppIdx blk), (blk p.1.1).val - (blk p.1.2).val ≤ d →
      sliceStep blk c z d p = sliceStep blk c z ((blk p.1.1).val - (blk p.1.2).val) p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp
    rcases eq_or_lt_of_le hp with heq | hlt
    · rw [heq]
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hpos : 1 ≤ (blk p.1.1).val - (blk p.1.2).val := by
        have : (blk p.1.2).val < (blk p.1.1).val := p.2
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (blk p.1.1).val - (blk p.1.2).val ≠ 0)
      have hmd : m ≤ d' := by omega
      have hsub : ∀ q : OppIdx blk, (blk q.1.1).val - (blk q.1.2).val ≤ m →
          sliceStep blk c z d' q = sliceStep blk c z m q := fun q hq => by
        rw [ih d' (Nat.lt_succ_self d') q (hq.trans hmd),
          ih m (Nat.lt_succ_of_le hmd) q hq]
      rw [hm]
      unfold sliceStep
      have hsum :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            (if h1 : blk k < blk p.1.1 then (sliceStep blk c z d' ⟨(p.1.1, k), h1⟩).1 else 0) *
            (if h2 : blk p.1.2 < blk k then (sliceStep blk c z d' ⟨(k, p.1.2), h2⟩).2 else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            (if h1 : blk k < blk p.1.1 then (sliceStep blk c z m ⟨(p.1.1, k), h1⟩).1 else 0) *
            (if h2 : blk p.1.2 < blk k then (sliceStep blk c z m ⟨(k, p.1.2), h2⟩).2 else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := (Finset.mem_filter.mp hk).2
        have hk1 : (blk p.1.1).val - (blk k).val ≤ m := by
          have : (blk p.1.2).val < (blk k).val := hk'.1
          have : (blk k).val < (blk p.1.1).val := hk'.2
          omega
        have hk2 : (blk k).val - (blk p.1.2).val ≤ m := by
          have : (blk p.1.2).val < (blk k).val := hk'.1
          have : (blk k).val < (blk p.1.1).val := hk'.2
          omega
        simp only [hk'.2, hk'.1, ↓reduceDIte]
        rw [hsub ⟨(p.1.1, k), hk'.2⟩ hk1, hsub ⟨(k, p.1.2), hk'.1⟩ hk2]
      rw [hsum]

def sliceInv (blk : Fin n → Fin r) (c : CellType blk) (z : OppIdx blk → ℝ) :
    (NormIdx blk c → ℝ) × (TanIdx blk c → ℝ) :=
  (fun p => (sliceStep blk c z r p.1).1, fun p => (sliceStep blk c z r p.1).2)

theorem sliceStep_tan_zero (blk : Fin n → Fin r) (c : CellType blk) (z : OppIdx blk → ℝ)
    (d : ℕ) (p : OppIdx blk) :
    (tanPred blk c p → (sliceStep blk c z d p).1 = 0) ∧
    (normPred blk c p → (sliceStep blk c z d p).2 = 0) := by
  cases d with
  | zero => simp [sliceStep]
  | succ d =>
    constructor
    · intro ht; simp [sliceStep, ht]
    · intro hn
      have hnt : ¬ tanPred blk c p := (not_tanPred_iff_normPred blk c p).mpr hn
      simp [sliceStep, hnt]

theorem sliceFwd_sliceInv (blk : Fin n → Fin r) (c : CellType blk) (z : OppIdx blk → ℝ) :
    sliceFwd blk c (sliceInv blk c z) = z := by
  funext p
  unfold sliceFwd oppCoord
  change (oppMat blk (normEmbed blk c (sliceInv blk c z).1) *
    oppMat blk (tanEmbed blk c (sliceInv blk c z).2)) p.1.1 p.1.2 = z p
  rw [oppMat_mul_apply]
  have hrpos : 0 < r := by
    have : (blk p.1.1).val < r := (blk p.1.1).isLt
    omega
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hrpos)
  have hstep : sliceStep blk c z r p = sliceStep blk c z (r' + 1) p :=
    congrArg (fun d => sliceStep blk c z d p) hr'
  set S : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
    (if h1 : blk k < blk p.1.1 then (sliceStep blk c z r' ⟨(p.1.1, k), h1⟩).1 else 0) *
    (if h2 : blk p.1.2 < blk k then (sliceStep blk c z r' ⟨(k, p.1.2), h2⟩).2 else 0)
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        oppMat blk (normEmbed blk c (sliceInv blk c z).1) p.1.1 k *
          oppMat blk (tanEmbed blk c (sliceInv blk c z).2) k p.1.2 = S := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    have hne1 : p.1.1 ≠ k := fun e => (ne_of_gt hk'.2) (congrArg blk e)
    have hne2 : k ≠ p.1.2 := fun e => (ne_of_gt hk'.1) (congrArg blk e)
    simp only [oppMat, Matrix.of_apply, hne1, hne2, hk'.2, hk'.1, ↓reduceIte, ↓reduceDIte]
    have hle1 : (blk p.1.1).val - (blk k).val ≤ r' := by
      have : (blk p.1.1).val < r' + 1 := hr' ▸ (blk p.1.1).isLt
      have : (blk p.1.2).val < (blk k).val := hk'.1
      omega
    have hle2 : (blk k).val - (blk p.1.2).val ≤ r' := by
      have : (blk k).val < (blk p.1.1).val := hk'.2
      have : (blk p.1.1).val < r' + 1 := hr' ▸ (blk p.1.1).isLt
      omega
    have hs1 : (sliceStep blk c z r ⟨(p.1.1, k), hk'.2⟩).1 =
        (sliceStep blk c z r' ⟨(p.1.1, k), hk'.2⟩).1 := by
      rw [sliceStep_stab blk c z r _ (by omega), sliceStep_stab blk c z r' _ hle1]
    have hs2 : (sliceStep blk c z r ⟨(k, p.1.2), hk'.1⟩).2 =
        (sliceStep blk c z r' ⟨(k, p.1.2), hk'.1⟩).2 := by
      rw [sliceStep_stab blk c z r _ (by omega), sliceStep_stab blk c z r' _ hle2]
    congr 1
    · unfold normEmbed sliceInv
      by_cases hn : normPred blk c ⟨(p.1.1, k), hk'.2⟩
      · simp [hn, hs1]
      · have ht : tanPred blk c ⟨(p.1.1, k), hk'.2⟩ :=
          by_contra fun h => hn ((not_tanPred_iff_normPred blk c _).mp h)
        simp [hn, (sliceStep_tan_zero blk c z r' _).1 ht]
    · unfold tanEmbed sliceInv
      by_cases ht : tanPred blk c ⟨(k, p.1.2), hk'.1⟩
      · simp [ht, hs2]
      · have hn : normPred blk c ⟨(k, p.1.2), hk'.1⟩ :=
          (not_tanPred_iff_normPred blk c _).mp ht
        simp [ht, (sliceStep_tan_zero blk c z r' _).2 hn]
  have hval : sliceStep blk c z (r' + 1) p =
      if tanPred blk c p then (0, z p - S) else (z p - S, 0) := rfl
  rw [hsum_eq]
  by_cases ht : tanPred blk c p
  · have hnn : ¬ normPred blk c p := fun hn => not_lt_of_gt ht hn
    simp only [normEmbed, tanEmbed, sliceInv, ht, hnn, ↓reduceDIte, zero_add]
    rw [hstep, hval, ite_eq_left ht]
    ring
  · have hn : normPred blk c p := (not_tanPred_iff_normPred blk c p).mp ht
    simp only [normEmbed, tanEmbed, sliceInv, ht, hn, ↓reduceDIte, add_zero]
    rw [hstep, hval, ite_eq_right ht]
    ring

theorem sliceInv_sliceFwd (blk : Fin n → Fin r) (c : CellType blk)
    (q : (NormIdx blk c → ℝ) × (TanIdx blk c → ℝ)) :
    sliceInv blk c (sliceFwd blk c q) = q := by
  have hmain : ∀ d : ℕ, ∀ p : OppIdx blk, (blk p.1.1).val - (blk p.1.2).val ≤ d →
      sliceStep blk c (sliceFwd blk c q) d p =
        (normEmbed blk c q.1 p, tanEmbed blk c q.2 p) := by
    intro d
    induction d with
    | zero =>
      intro p hp
      have : (blk p.1.2).val < (blk p.1.1).val := p.2
      omega
    | succ d ih =>
      intro p hp
      unfold sliceStep
      have hfwd : sliceFwd blk c q p =
          normEmbed blk c q.1 p + tanEmbed blk c q.2 p +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            oppMat blk (normEmbed blk c q.1) p.1.1 k *
              oppMat blk (tanEmbed blk c q.2) k p.1.2 := by
        unfold sliceFwd oppCoord
        exact oppMat_mul_apply blk (normEmbed blk c q.1) (tanEmbed blk c q.2) p
      have hsum :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            (if h1 : blk k < blk p.1.1 then
              (sliceStep blk c (sliceFwd blk c q) d ⟨(p.1.1, k), h1⟩).1 else 0) *
            (if h2 : blk p.1.2 < blk k then
              (sliceStep blk c (sliceFwd blk c q) d ⟨(k, p.1.2), h2⟩).2 else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            oppMat blk (normEmbed blk c q.1) p.1.1 k *
              oppMat blk (tanEmbed blk c q.2) k p.1.2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := (Finset.mem_filter.mp hk).2
        have hne1 : p.1.1 ≠ k := fun e => (ne_of_gt hk'.2) (congrArg blk e)
        have hne2 : k ≠ p.1.2 := fun e => (ne_of_gt hk'.1) (congrArg blk e)
        have hle1 : (blk p.1.1).val - (blk k).val ≤ d := by
          have : (blk p.1.2).val < (blk k).val := hk'.1
          have : (blk k).val < (blk p.1.1).val := hk'.2
          omega
        have hle2 : (blk k).val - (blk p.1.2).val ≤ d := by
          have : (blk p.1.2).val < (blk k).val := hk'.1
          have : (blk k).val < (blk p.1.1).val := hk'.2
          omega
        simp only [hk'.2, hk'.1, ↓reduceDIte, oppMat, Matrix.of_apply, hne1, hne2, ↓reduceIte]
        rw [ih ⟨(p.1.1, k), hk'.2⟩ hle1, ih ⟨(k, p.1.2), hk'.1⟩ hle2]
      have hdiff : normEmbed blk c q.1 p + tanEmbed blk c q.2 p +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            oppMat blk (normEmbed blk c q.1) p.1.1 k * oppMat blk (tanEmbed blk c q.2) k p.1.2) -
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            oppMat blk (normEmbed blk c q.1) p.1.1 k * oppMat blk (tanEmbed blk c q.2) k p.1.2) =
          normEmbed blk c q.1 p + tanEmbed blk c q.2 p := add_sub_cancel_right _ _
      dsimp only
      rw [hsum, hfwd, hdiff]
      by_cases ht : tanPred blk c p
      · have hnn : ¬ normPred blk c p := fun hn => not_lt_of_gt ht hn
        simp [ht, hnn, normEmbed, tanEmbed]
      · have hn : normPred blk c p := (not_tanPred_iff_normPred blk c p).mp ht
        simp [ht, hn, normEmbed, tanEmbed]
  ext p
  · change (sliceStep blk c (sliceFwd blk c q) r p.1).1 = q.1 p
    rw [hmain r p.1 (by omega)]
    simp [normEmbed, p.2]
  · change (sliceStep blk c (sliceFwd blk c q) r p.1).2 = q.2 p
    rw [hmain r p.1 (by omega)]
    simp [tanEmbed, p.2]

theorem contDiff_oppMat_entry (blk : Fin n → Fin r) (i j : Fin n) :
    ContDiff ℝ ∞ fun z : OppIdx blk → ℝ => oppMat blk z i j := by
  unfold oppMat
  by_cases hij : i = j
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    exact contDiff_const
  · by_cases hblk : blk j < blk i
    · simp only [Matrix.of_apply, hij, ↓reduceIte, hblk, ↓reduceDIte]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(i, j), hblk⟩).contDiff
    · simp only [Matrix.of_apply, hij, ↓reduceIte, hblk, ↓reduceDIte]
      exact contDiff_const

theorem contDiff_sliceFwd (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (sliceFwd blk c) := by
  refine contDiff_pi.mpr fun p => ?_
  have heq : (fun q : (NormIdx blk c → ℝ) × (TanIdx blk c → ℝ) => sliceFwd blk c q p) =
      fun q => ∑ k : Fin n, oppMat blk (normEmbed blk c q.1) p.1.1 k *
        oppMat blk (tanEmbed blk c q.2) k p.1.2 := by
    funext q
    change (oppMat blk (normEmbed blk c q.1) * oppMat blk (tanEmbed blk c q.2)) p.1.1 p.1.2 = _
    rw [Matrix.mul_apply]
  rw [heq]
  have hnorm : ContDiff ℝ ∞ (normEmbed blk c) := by
    refine contDiff_pi.mpr fun a => ?_
    unfold normEmbed
    by_cases h : normPred blk c a
    · simp only [h, ↓reduceDIte]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NormIdx blk c => ℝ) ⟨a, h⟩).contDiff
    · simp only [h, ↓reduceDIte]
      exact contDiff_const
  have htan : ContDiff ℝ ∞ (tanEmbed blk c) := by
    refine contDiff_pi.mpr fun a => ?_
    unfold tanEmbed
    by_cases h : tanPred blk c a
    · simp only [h, ↓reduceDIte]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨a, h⟩).contDiff
    · simp only [h, ↓reduceDIte]
      exact contDiff_const
  exact ContDiff.sum fun k _ =>
    ((contDiff_oppMat_entry blk p.1.1 k).comp (hnorm.comp contDiff_fst)).mul
      ((contDiff_oppMat_entry blk k p.1.2).comp (htan.comp contDiff_snd))

theorem contDiff_sliceStep (blk : Fin n → Fin r) (c : CellType blk) (d : ℕ) :
    ∀ p : OppIdx blk, ContDiff ℝ ∞ (fun z => sliceStep blk c z d p) := by
  induction d with
  | zero => intro _; exact contDiff_const
  | succ d ih =>
    intro p
    have hsum : ContDiff ℝ ∞ fun z : OppIdx blk → ℝ =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
          (if h1 : blk k < blk p.1.1 then (sliceStep blk c z d ⟨(p.1.1, k), h1⟩).1 else 0) *
          (if h2 : blk p.1.2 < blk k then (sliceStep blk c z d ⟨(k, p.1.2), h2⟩).2 else 0) := by
      refine ContDiff.sum fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      simp only [hk'.2, hk'.1, ↓reduceDIte]
      exact (contDiff_fst.comp (ih ⟨(p.1.1, k), hk'.2⟩)).mul
        (contDiff_snd.comp (ih ⟨(k, p.1.2), hk'.1⟩))
    have hv : ContDiff ℝ ∞ fun z : OppIdx blk → ℝ =>
        z p - ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
          (if h1 : blk k < blk p.1.1 then (sliceStep blk c z d ⟨(p.1.1, k), h1⟩).1 else 0) *
          (if h2 : blk p.1.2 < blk k then (sliceStep blk c z d ⟨(k, p.1.2), h2⟩).2 else 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p).contDiff.sub hsum
    by_cases ht : tanPred blk c p
    · have heq : (fun z => sliceStep blk c z (d + 1) p) = fun z => (0, z p -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            (if h1 : blk k < blk p.1.1 then (sliceStep blk c z d ⟨(p.1.1, k), h1⟩).1 else 0) *
            (if h2 : blk p.1.2 < blk k then (sliceStep blk c z d ⟨(k, p.1.2), h2⟩).2 else 0)) := by
        funext z; simp [sliceStep, ht]
      rw [heq]
      exact contDiff_const.prodMk hv
    · have heq : (fun z => sliceStep blk c z (d + 1) p) = fun z => (z p -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
            (if h1 : blk k < blk p.1.1 then (sliceStep blk c z d ⟨(p.1.1, k), h1⟩).1 else 0) *
            (if h2 : blk p.1.2 < blk k then (sliceStep blk c z d ⟨(k, p.1.2), h2⟩).2 else 0), 0) := by
        funext z; simp [sliceStep, ht]
      rw [heq]
      exact hv.prodMk contDiff_const

theorem contDiff_sliceInv (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (sliceInv blk c) :=
  (contDiff_pi.mpr fun p : NormIdx blk c => contDiff_fst.comp (contDiff_sliceStep blk c r p.1)).prodMk
    (contDiff_pi.mpr fun p : TanIdx blk c => contDiff_snd.comp (contDiff_sliceStep blk c r p.1))

theorem slice_cut_out {blk : Fin n → Fin r} (hblk : Monotone blk) (c : CellType blk)
    (p : Psub blk) (y : NormIdx blk c → ℝ) (x : TanIdx blk c → ℝ) :
    p.1 * (oppNPNormGL blk c y).1 * (oppNPTanGL blk c x).1 * repW blk c ∈ cellSet blk c ↔ y = 0 := by
  classical
  constructor
  · rintro ⟨p', u', heq⟩
    by_contra hy0
    let Y : oppNPNorm blk c := oppNPNormGL blk c y
    let P₀ : Psub blk := ⟨p'.1⁻¹ * p.1, (Psub blk).mul_mem ((Psub blk).inv_mem p'.2) p.2⟩
    let uX : Nsub n := ⟨(repW blk c)⁻¹ * (oppNPTanGL blk c x).1 * repW blk c, (oppNPTanGL blk c x).2.2⟩
    let v : Nsub n := u' * uX⁻¹
    have hPY : (P₀.1 : Matrix (Fin n) (Fin n) ℝ) * (Y.1 : Matrix (Fin n) (Fin n) ℝ) =
        ((repW blk c * v.1 * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← Units.val_mul]
      congr 1
      change p'.1⁻¹ * p.1 * Y.1 = repW blk c * (u'.1 * ((repW blk c)⁻¹ * (oppNPTanGL blk c x).1 * repW blk c)⁻¹) * (repW blk c)⁻¹
      have h1 : p.1 * Y.1 * (oppNPTanGL blk c x).1 * repW blk c = p'.1 * repW blk c * u'.1 := heq
      calc p'.1⁻¹ * p.1 * Y.1
          = p'.1⁻¹ * (p.1 * Y.1 * (oppNPTanGL blk c x).1 * repW blk c) * (repW blk c)⁻¹ *
              (oppNPTanGL blk c x).1⁻¹ := by group
        _ = p'.1⁻¹ * (p'.1 * repW blk c * u'.1) * (repW blk c)⁻¹ * (oppNPTanGL blk c x).1⁻¹ := by rw [h1]
        _ = repW blk c * (u'.1 * ((repW blk c)⁻¹ * (oppNPTanGL blk c x).1 * repW blk c)⁻¹) *
              (repW blk c)⁻¹ := by group
    have hV_apply : ∀ a b : Fin n,
        (((repW blk c * v.1 * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b) =
          (v.1 : Matrix (Fin n) (Fin n) ℝ) ((repPerm blk c)⁻¹ a) ((repPerm blk c)⁻¹ b) := fun a b => by
      rw [Units.val_mul, Units.val_mul, repW, permGL_inv]
      exact permMat_conj_apply (repPerm blk c) (v.1 : Matrix (Fin n) (Fin n) ℝ) a b
    have hex : ∃ q : NormIdx blk c, y q ≠ 0 := by
      by_contra h
      push Not at h
      exact hy0 (funext h)
    let S : Finset (Fin n) := Finset.univ.filter fun i =>
      ∃ j : Fin n, blk j < blk i ∧ (Y.1 : Matrix (Fin n) (Fin n) ℝ) i j ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨q, hq⟩ := hex
      refine ⟨q.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.1.2, q.1.2, ?_⟩⟩
      have hYq : (Y.1 : Matrix (Fin n) (Fin n) ℝ) q.1.1.1 q.1.1.2 = y q := by
        have h := congrFun (oppCoord_oppGL blk (normEmbed blk c y)) q.1
        simpa [Y, oppNPNormGL, oppCoord, normEmbed, q.2] using h
      rw [hYq]
      exact hq
    let i₀ : Fin n := S.max' hSne
    have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hSne
    obtain ⟨j₀, hj₀blk, hYij⟩ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_max : ∀ k : Fin n, i₀ < k → ∀ j : Fin n, blk j < blk k →
        (Y.1 : Matrix (Fin n) (Fin n) ℝ) k j = 0 := by
      intro k hk j hjk
      by_contra hne
      have hle : k ≤ i₀ := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, j, hjk, hne⟩)
      exact not_lt_of_ge hle hk
    have hP_diag : ∀ k : Fin n, blk k = blk i₀ →
        (P₀.1 : Matrix (Fin n) (Fin n) ℝ) i₀ k =
          (v.1 : Matrix (Fin n) (Fin n) ℝ) ((repPerm blk c)⁻¹ i₀) ((repPerm blk c)⁻¹ k) := by
      intro k hk
      have he := congrFun (congrFun hPY i₀) k
      rw [Matrix.mul_apply, hV_apply] at he
      rw [← he, Finset.sum_eq_single k]
      · rw [Y.2.1.2 k k rfl, ite_eq_left rfl, mul_one]
      · intro m _ hmk
        rcases lt_trichotomy (blk m) (blk i₀) with hlt | heqm | hgt
        · rw [P₀.2 hlt, zero_mul]
        · rw [Y.2.1.2 m k (heqm.trans hk.symm), ite_eq_right hmk, mul_zero]
        · have hmi₀ : i₀ < m := by
            by_contra hle
            exact not_lt_of_ge (hblk (le_of_not_gt hle)) hgt
          rw [hi₀_max m hmi₀ k (hk.symm ▸ hgt), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hV_ij : (v.1 : Matrix (Fin n) (Fin n) ℝ) ((repPerm blk c)⁻¹ i₀) ((repPerm blk c)⁻¹ j₀) =
        (Y.1 : Matrix (Fin n) (Fin n) ℝ) i₀ j₀ := by
      have he := congrFun (congrFun hPY i₀) j₀
      rw [Matrix.mul_apply, hV_apply] at he
      rw [← he, Finset.sum_eq_single i₀]
      · rw [hP_diag i₀ rfl, v.2.2, one_mul]
      · intro k _ hki
        rcases lt_trichotomy (blk k) (blk i₀) with hlt | heqk | hgt
        · rw [P₀.2 hlt, zero_mul]
        · rcases lt_or_gt_of_ne hki with hlt_k | hgt_k
          · rw [hP_diag k heqk, v.2.1 ((repPerm_symm_mono_block blk c heqk).mpr hlt_k), zero_mul]
          · rw [hi₀_max k hgt_k j₀ (heqk.symm ▸ hj₀blk), mul_zero]
        · have hki₀ : i₀ < k := by
            by_contra hle
            exact not_lt_of_ge (hblk (le_of_not_gt hle)) hgt
          rw [hi₀_max k hki₀ j₀ (lt_trans hj₀blk hgt), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hnorm : normPred blk c ⟨(i₀, j₀), hj₀blk⟩ := by
      by_contra hnn
      have ht : tanPred blk c ⟨(i₀, j₀), hj₀blk⟩ :=
        by_contra fun h => hnn ((not_tanPred_iff_normPred blk c _).mp h)
      exact hYij ((mem_oppNPNorm_iff blk c Y.2.1).mp Y.2 ⟨(i₀, j₀), hj₀blk⟩ ht)
    have hv0 : (v.1 : Matrix (Fin n) (Fin n) ℝ) ((repPerm blk c)⁻¹ i₀) ((repPerm blk c)⁻¹ j₀) = 0 :=
      v.2.1 hnorm
    exact hYij (hV_ij.symm.trans hv0)
  · rintro rfl
    have hy1 : (oppNPNormGL blk c 0).1 = 1 := by
      have h0 : normEmbed blk c (0 : NormIdx blk c → ℝ) = 0 := by
        funext q; unfold normEmbed; split_ifs <;> rfl
      change (oppGL blk (normEmbed blk c 0)).1 = 1
      rw [h0, oppGL_zero]
      rfl
    refine ⟨p, ⟨(repW blk c)⁻¹ * (oppNPTanGL blk c x).1 * repW blk c, (oppNPTanGL blk c x).2.2⟩, ?_⟩
    rw [hy1, mul_one]
    group

def tailSquare (blk : Fin n → Fin r) (a : Fin r) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix {i : Fin n // a ≤ blk i} {i : Fin n // a ≤ blk i} ℝ :=
  M.submatrix Subtype.val Subtype.val

def lduMatSet (blk : Fin n → Fin r) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∀ a : Fin r, IsUnit (tailSquare blk a M).det}

def lduSet (blk : Fin n → Fin r) : Set (GL (Fin n) ℝ) :=
  {g | (g : Matrix (Fin n) (Fin n) ℝ) ∈ lduMatSet blk}

theorem isOpen_lduMatSet (blk : Fin n → Fin r) : IsOpen (lduMatSet blk) := by
  have heq : lduMatSet blk = ⋂ a : Fin r, {M : Matrix (Fin n) (Fin n) ℝ | (tailSquare blk a M).det ≠ 0} := by
    ext M
    simp [lduMatSet, isUnit_iff_ne_zero]
  rw [heq]
  refine isOpen_iInter_of_finite fun a => ?_
  have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => (tailSquare blk a M).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.1).comp (continuous_apply i.1))
  exact isOpen_ne.preimage hc

theorem isOpen_lduSet (blk : Fin n → Fin r) : IsOpen (lduSet blk) :=
  (isOpen_lduMatSet blk).preimage Units.continuous_val

def lduQMat (blk : Fin n → Fin r) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k =>
    if h : blk i ≤ blk k then (tailSquare blk (blk i) M)⁻¹ ⟨i, le_rfl⟩ ⟨k, h⟩ else 0

def lduYMat (blk : Fin n → Fin r) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  lduQMat blk M * M

theorem lduQMat_tri (blk : Fin n → Fin r) (M : Matrix (Fin n) (Fin n) ℝ) :
    (lduQMat blk M).BlockTriangular blk := by
  intro i k hik
  simp [lduQMat, not_le_of_gt hik]

theorem lduYMat_mem_oppNP {blk : Fin n → Fin r} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ lduMatSet blk) :
    (lduYMat blk M).BlockTriangular (OrderDual.toDual ∘ blk) ∧
    ∀ i j : Fin n, blk i = blk j → lduYMat blk M i j = if i = j then 1 else 0 := by
  have hge : ∀ i j : Fin n, blk i ≤ blk j → lduYMat blk M i j = if i = j then 1 else 0 := by
    intro i j hij
    change ∑ k : Fin n, lduQMat blk M i k * M k j = _
    have hsub : ∑ k : Fin n, lduQMat blk M i k * M k j =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk i ≤ blk k), lduQMat blk M i k * M k j := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hlt : blk k < blk i := by simpa using hk
      rw [lduQMat_tri blk M hlt, zero_mul]
    rw [hsub, Finset.sum_subtype (p := fun k : Fin n => blk i ≤ blk k)
      (Finset.univ.filter fun k : Fin n => blk i ≤ blk k) (fun _ => by simp)
      (fun k => lduQMat blk M i k * M k j)]
    have hmul : ∑ k : {k : Fin n // blk i ≤ blk k}, lduQMat blk M i k.1 * M k.1 j =
        ((tailSquare blk (blk i) M)⁻¹ * tailSquare blk (blk i) M) ⟨i, le_rfl⟩ ⟨j, hij⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [lduQMat, k.2, tailSquare]
    rw [hmul, Matrix.nonsing_inv_mul _ (hM (blk i)), Matrix.one_apply]
    by_cases h : i = j <;> simp [Subtype.ext_iff, h]
  refine ⟨fun i j hij => ?_, fun i j hij => hge i j hij.le⟩
  have hlt : blk i < blk j := hij
  rw [hge i j hlt.le, ite_eq_right (fun e => (ne_of_lt hlt) (congrArg blk e))]

theorem lduYMat_det {blk : Fin n → Fin r} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ lduMatSet blk) : (lduYMat blk M).det = 1 :=
  det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ blk) (lduYMat blk M)
    (lduYMat_mem_oppNP hM).1 (lduYMat_mem_oppNP hM).2

theorem tailSquare_mul_left_P {blk : Fin n → Fin r} (a : Fin r) (p : Psub blk)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    tailSquare blk a ((p.1 : Matrix (Fin n) (Fin n) ℝ) * M) =
      tailSquare blk a (p.1 : Matrix (Fin n) (Fin n) ℝ) * tailSquare blk a M := by
  let P : Matrix (Fin n) (Fin n) ℝ := p.1
  change tailSquare blk a (P * M) = tailSquare blk a P * tailSquare blk a M
  ext i j
  simp only [tailSquare, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin n => a ≤ blk k) (fun _ => by simp)
    (fun k => P i.1 k * M k j.1)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have hlt : blk k < a := by simpa using hk
  have hp : P.BlockTriangular blk := p.2
  rw [hp (lt_of_lt_of_le hlt i.2), zero_mul]

theorem mem_lduSet_iff (blk : Fin n → Fin r) (g : GL (Fin n) ℝ) :
    g ∈ lduSet blk ↔ ∃ (p : Psub blk) (y : oppNPsub blk), g = p.1 * y.1 := by
  constructor
  · intro hg
    have hYdet : IsUnit (lduYMat blk (g : Matrix (Fin n) (Fin n) ℝ)).det := by
      rw [lduYMat_det hg]; exact isUnit_one
    let Ygl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det _).mpr hYdet).unit
    have hYmem : Ygl ∈ oppNPsub blk := lduYMat_mem_oppNP hg
    have hQdet : IsUnit (lduQMat blk (g : Matrix (Fin n) (Fin n) ℝ)).det := by
      have hmul : (lduQMat blk (g : Matrix (Fin n) (Fin n) ℝ)).det *
          (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
        rw [← Matrix.det_mul]
        exact lduYMat_det hg
      exact (left_ne_zero_of_mul_eq_one hmul).isUnit
    let Qgl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det _).mpr hQdet).unit
    have hQmem : Qgl ∈ Psub blk := lduQMat_tri blk _
    refine ⟨⟨Qgl⁻¹, (Psub blk).inv_mem hQmem⟩, ⟨Ygl, hYmem⟩, ?_⟩
    have hQG : Qgl * g = Ygl := Units.ext rfl
    calc g = Qgl⁻¹ * (Qgl * g) := by group
      _ = Qgl⁻¹ * Ygl := by rw [hQG]
  · rintro ⟨p, y, rfl⟩ a
    change IsUnit (tailSquare blk a ((p.1 : Matrix (Fin n) (Fin n) ℝ) * (y.1 : Matrix (Fin n) (Fin n) ℝ))).det
    rw [tailSquare_mul_left_P, Matrix.det_mul]
    have hy1 : (tailSquare blk a (y.1 : Matrix (Fin n) (Fin n) ℝ)).det = 1 :=
      det_eq_one_of_blockUnitriangular (fun i : {i : Fin n // a ≤ blk i} => OrderDual.toDual (blk i.1))
        (tailSquare blk a (y.1 : Matrix (Fin n) (Fin n) ℝ))
        (fun i j hij => y.2.1 hij)
        (fun i j hij => by
          change (y.1 : Matrix (Fin n) (Fin n) ℝ) i.1 j.1 = _
          rw [y.2.2 i.1 j.1 hij]
          by_cases h : i = j
          · subst h; simp
          · have hne : i.1 ≠ j.1 := fun e => h (Subtype.ext e)
            simp [h, hne])
    rw [hy1, mul_one]
    exact isUnit_P_tailBlock a p

theorem Psub_inter_oppNPsub_eq_one (blk : Fin n → Fin r) {g : GL (Fin n) ℝ}
    (hp : g ∈ Psub blk) (hy : g ∈ oppNPsub blk) : g = 1 := by
  apply Units.ext
  ext i j
  rw [Units.val_one]
  rcases lt_trichotomy (blk i) (blk j) with hlt | heq | hgt
  · rw [hy.1 (show OrderDual.toDual (blk j) < OrderDual.toDual (blk i) from hlt),
      Matrix.one_apply_ne (fun e => (ne_of_lt hlt) (congrArg blk e))]
  · rw [hy.2 i j heq, Matrix.one_apply]
  · rw [hp hgt, Matrix.one_apply_ne (fun e => (ne_of_gt hgt) (congrArg blk e))]

theorem ldu_unique (blk : Fin n → Fin r) {p₁ p₂ : Psub blk} {y₁ y₂ : oppNPsub blk}
    (h : p₁.1 * y₁.1 = p₂.1 * y₂.1) : p₁ = p₂ ∧ y₁ = y₂ := by
  have he : p₂.1⁻¹ * p₁.1 = y₂.1 * y₁.1⁻¹ := by
    calc p₂.1⁻¹ * p₁.1 = p₂.1⁻¹ * (p₁.1 * y₁.1) * y₁.1⁻¹ := by group
      _ = p₂.1⁻¹ * (p₂.1 * y₂.1) * y₁.1⁻¹ := by rw [h]
      _ = y₂.1 * y₁.1⁻¹ := by group
  have h1 : p₂.1⁻¹ * p₁.1 = 1 :=
    Psub_inter_oppNPsub_eq_one blk ((Psub blk).mul_mem ((Psub blk).inv_mem p₂.2) p₁.2)
      (he.symm ▸ (oppNPsub blk).mul_mem y₂.2 ((oppNPsub blk).inv_mem y₁.2))
  have hp : p₁ = p₂ := Subtype.ext (by
    calc p₁.1 = p₂.1 * (p₂.1⁻¹ * p₁.1) := by group
      _ = p₂.1 := by rw [h1, mul_one])
  have hy : y₁ = y₂ := Subtype.ext (by
    rw [hp] at h
    exact mul_left_cancel h)
  exact ⟨hp, hy⟩

def lduY (blk : Fin n → Fin r) {g : GL (Fin n) ℝ} (hg : g ∈ lduSet blk) : oppNPsub blk :=
  ⟨((Matrix.isUnit_iff_isUnit_det (lduYMat blk (g : Matrix (Fin n) (Fin n) ℝ))).mpr
      (by rw [lduYMat_det hg]; exact isUnit_one)).unit,
    lduYMat_mem_oppNP hg⟩

def lduP (blk : Fin n → Fin r) {g : GL (Fin n) ℝ} (hg : g ∈ lduSet blk) : Psub blk :=
  ⟨g * (lduY blk hg).1⁻¹, by
    have hQdet : IsUnit (lduQMat blk (g : Matrix (Fin n) (Fin n) ℝ)).det := by
      have hmul : (lduQMat blk (g : Matrix (Fin n) (Fin n) ℝ)).det *
          (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
        rw [← Matrix.det_mul]
        exact lduYMat_det hg
      exact (left_ne_zero_of_mul_eq_one hmul).isUnit
    let Qgl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det _).mpr hQdet).unit
    have hQmem : Qgl ∈ Psub blk := lduQMat_tri blk _
    have hQG : Qgl * g = (lduY blk hg).1 := Units.ext rfl
    have heq : g * (lduY blk hg).1⁻¹ = Qgl⁻¹ := by
      rw [← hQG]; group
    rw [heq]
    exact (Psub blk).inv_mem hQmem⟩

theorem lduP_mul_lduY (blk : Fin n → Fin r) {g : GL (Fin n) ℝ} (hg : g ∈ lduSet blk) :
    (lduP blk hg).1 * (lduY blk hg).1 = g := by
  change g * (lduY blk hg).1⁻¹ * (lduY blk hg).1 = g
  group

def lduFunSet (blk : Fin n → Fin r) : Set (Fin n → Fin n → ℝ) :=
  {M | Matrix.of M ∈ lduMatSet blk}

theorem isOpen_lduFunSet (blk : Fin n → Fin r) : IsOpen (lduFunSet blk) := by
  have heq : lduFunSet blk = ⋂ a : Fin r, {M : Fin n → Fin n → ℝ | (tailSquare blk a (Matrix.of M)).det ≠ 0} := by
    ext M
    simp [lduFunSet, lduMatSet, isUnit_iff_ne_zero]
  rw [heq]
  refine isOpen_iInter_of_finite fun a => ?_
  have hc : Continuous fun M : Fin n → Fin n → ℝ => (tailSquare blk a (Matrix.of M)).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.1).comp (continuous_apply i.1))
  exact isOpen_ne.preimage hc

theorem contDiff_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ (fun M : ι → ι → ℝ => (Matrix.of M).det) := by
  have h : (fun M : ι → ι → ℝ => (Matrix.of M).det) =
      fun M => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i := by
    funext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact ContDiff.sum fun σ _ =>
    contDiff_const.mul (contDiff_prod fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) (σ i))).contDiff)

theorem contDiffOn_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ContDiffOn ℝ ∞ (fun M : ι → ι → ℝ => (Matrix.of M)⁻¹ i j) {M | IsUnit (Matrix.of M).det} := by
  have hadj : ContDiff ℝ ∞ fun M : ι → ι → ℝ => (Matrix.of M).adjugate i j := by
    have h : (fun M : ι → ι → ℝ => (Matrix.of M).adjugate i j) =
        fun M => (Matrix.of fun a b => if a = j then (Pi.single i (1 : ℝ) : ι → ℝ) b else M a b).det := by
      funext M
      rw [Matrix.adjugate_apply]
      congr 1
      ext a b
      by_cases ha : a = j
      · subst ha; simp
      · simp [ha]
    rw [h]
    refine contDiff_matrix_det.comp (contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_)
    by_cases ha : a = j
    · simp only [ha, ↓reduceIte]
      exact contDiff_const
    · simp only [ha, ↓reduceIte]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) a)).contDiff
  have heq : Set.EqOn (fun M : ι → ι → ℝ => (Matrix.of M)⁻¹ i j)
      (fun M => ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate i j) {M | IsUnit (Matrix.of M).det} := by
    intro M _
    change (Matrix.of M)⁻¹ i j = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ((contDiff_matrix_det.contDiffOn.inv fun M hM => hM.ne_zero).mul
    hadj.contDiffOn).congr heq

theorem contDiffOn_lduQMat_entry (blk : Fin n → Fin r) (i k : Fin n) :
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => lduQMat blk (Matrix.of M) i k) (lduFunSet blk) := by
  unfold lduQMat
  by_cases h : blk i ≤ blk k
  · simp only [Matrix.of_apply, h, ↓reduceDIte]
    have htail : ContDiff ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
        fun (a b : {t : Fin n // blk i ≤ blk t}) => M a.1 b.1) :=
      contDiff_pi.mpr fun a => contDiff_pi.mpr fun b =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b.1).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) a.1)).contDiff
    exact (contDiffOn_matrix_inv_entry ⟨i, le_rfl⟩ ⟨k, h⟩).comp htail.contDiffOn
      fun M (hM : M ∈ lduFunSet blk) => hM (blk i)
  · simp only [Matrix.of_apply, h, ↓reduceDIte]
    exact contDiffOn_const

theorem contDiffOn_lduYMat_entry (blk : Fin n → Fin r) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => lduYMat blk (Matrix.of M) i j) (lduFunSet blk) := by
  have heq : (fun M : Fin n → Fin n → ℝ => lduYMat blk (Matrix.of M) i j) =
      fun M => ∑ k : Fin n, lduQMat blk (Matrix.of M) i k * M k j := by
    funext M
    exact Matrix.mul_apply
  rw [heq]
  exact ContDiffOn.sum fun k _ => (contDiffOn_lduQMat_entry blk i k).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) k)).contDiff.contDiffOn)

theorem contDiffOn_lduYCoord (blk : Fin n → Fin r) :
    ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => fun p : OppIdx blk =>
      lduYMat blk (Matrix.of M) p.1.1 p.1.2) (lduFunSet blk) :=
  contDiffOn_pi.mpr fun p : OppIdx blk => contDiffOn_lduYMat_entry blk p.1.1 p.1.2

def chartOpen (blk : Fin n → Fin r) (c : CellType blk) : Set (GL (Fin n) ℝ) :=
  {g | g * (repW blk c)⁻¹ ∈ lduSet blk}

theorem isOpen_chartOpen (blk : Fin n → Fin r) (c : CellType blk) :
    IsOpen (chartOpen blk c) :=
  (isOpen_lduSet blk).preimage (continuous_id.mul continuous_const)

theorem mem_chartOpen_iff (blk : Fin n → Fin r) (c : CellType blk) (g : GL (Fin n) ℝ) :
    g ∈ chartOpen blk c ↔ ∃ (p : Psub blk) (y : oppNPsub blk), g = p.1 * y.1 * repW blk c := by
  change g * (repW blk c)⁻¹ ∈ lduSet blk ↔ _
  rw [mem_lduSet_iff]
  constructor
  · rintro ⟨p, y, h⟩
    refine ⟨p, y, ?_⟩
    calc g = (g * (repW blk c)⁻¹) * repW blk c := by group
      _ = p.1 * y.1 * repW blk c := by rw [h]
  · rintro ⟨p, y, rfl⟩
    refine ⟨p, y, ?_⟩
    group

theorem chartOpen_mul_left_P (blk : Fin n → Fin r) (c : CellType blk) (p : Psub blk)
    {g : GL (Fin n) ℝ} (hg : g ∈ chartOpen blk c) : p.1 * g ∈ chartOpen blk c := by
  rw [mem_chartOpen_iff] at hg ⊢
  obtain ⟨p', y, rfl⟩ := hg
  exact ⟨p * p', y, by simp [mul_assoc]⟩

def bruhatOpen (blk : Fin n → Fin r) (m : ℕ) : Set (GL (Fin n) ℝ) :=
  ⋃ (c : CellType blk) (_ : m ≤ cellWeight blk c), cellSet blk c

theorem bruhatOpen_mul_left_P (blk : Fin n → Fin r) (m : ℕ) (p : Psub blk)
    {g : GL (Fin n) ℝ} (hg : g ∈ bruhatOpen blk m) : p.1 * g ∈ bruhatOpen blk m := by
  simp only [bruhatOpen, Set.mem_iUnion] at hg ⊢
  obtain ⟨c, hc, p', u, rfl⟩ := hg
  exact ⟨c, hc, p * p', u, by simp [mul_assoc]⟩

theorem chartOpen_right_subset_bruhatOpen {blk : Fin n → Fin r} (hblk : Monotone blk)
    (c : CellType blk) (u₀ : Nsub n) :
    (fun g => g * u₀.1) '' chartOpen blk c ⊆ bruhatOpen blk (cellWeight blk c) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_chartOpen_iff] at hg
  obtain ⟨p, y, rfl⟩ := hg
  obtain ⟨c', p', u', hdec⟩ := parabolic_bruhat_decomp hblk (p.1 * y.1 * repW blk c * u₀.1)
  simp only [bruhatOpen, Set.mem_iUnion]
  refine ⟨c', ?_, p', u', hdec⟩
  unfold cellWeight
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => ?_
  have h1 := blockRank_oppNP_ge blk a k c p y
  have h2 := blockRank_mul_right_N (blk := blk) a k (p.1 * y.1 * repW blk c) u₀
  have h3 := blockRank_mul_right_N (blk := blk) a k (p'.1 * repW blk c') u'
  have h4 := blockRank_mul_left_P (blk := blk) a k p' (repW blk c')
  rw [hdec] at h2
  omega

theorem chartOpen_diff_cellSet_subset_bruhatOpen_succ {blk : Fin n → Fin r} (hblk : Monotone blk)
    (c : CellType blk) {g : GL (Fin n) ℝ} (hg : g ∈ chartOpen blk c) (hnc : g ∉ cellSet blk c) :
    g ∈ bruhatOpen blk (cellWeight blk c + 1) := by
  rw [mem_chartOpen_iff] at hg
  obtain ⟨p, y, rfl⟩ := hg
  obtain ⟨c', p', u', hdec⟩ := parabolic_bruhat_decomp hblk (p.1 * y.1 * repW blk c)
  have hne : c' ≠ c := by
    rintro rfl
    exact hnc ⟨p', u', hdec⟩
  have hle : ∀ a k, blockRank blk a k (repW blk c) ≤ blockRank blk a k (repW blk c') := by
    intro a k
    have h1 := blockRank_oppNP_ge blk a k c p y
    have h3 := blockRank_mul_right_N (blk := blk) a k (p'.1 * repW blk c') u'
    have h4 := blockRank_mul_left_P (blk := blk) a k p' (repW blk c')
    rw [← hdec] at h3
    omega
  have hlt : cellWeight blk c < cellWeight blk c' := by
    have hex : ∃ a k, blockRank blk a k (repW blk c) < blockRank blk a k (repW blk c') := by
      by_contra hall
      push Not at hall
      exact hne (cellType_eq_of_blockRank_eq fun a k => le_antisymm (hall a k) (hle a k))
    obtain ⟨a₀, k₀, hlt0⟩ := hex
    unfold cellWeight
    refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun k _ => hle a k)
      ⟨a₀, Finset.mem_univ a₀, Finset.sum_lt_sum (fun k _ => hle a₀ k) ⟨k₀, Finset.mem_univ k₀, hlt0⟩⟩
  simp only [bruhatOpen, Set.mem_iUnion]
  exact ⟨c', hlt, p', u', hdec⟩

theorem isOpen_bruhatOpen {blk : Fin n → Fin r} (hblk : Monotone blk) (m : ℕ) :
    IsOpen (bruhatOpen blk m) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  simp only [bruhatOpen, Set.mem_iUnion] at hg
  obtain ⟨c, hcm, p, u, rfl⟩ := hg
  have hopen : IsOpen ((fun x : GL (Fin n) ℝ => x * u.1⁻¹) ⁻¹' chartOpen blk c) :=
    (isOpen_chartOpen blk c).preimage (continuous_id.mul continuous_const)
  have hmem : p.1 * repW blk c * u.1 ∈ (fun x : GL (Fin n) ℝ => x * u.1⁻¹) ⁻¹' chartOpen blk c := by
    change p.1 * repW blk c * u.1 * u.1⁻¹ ∈ chartOpen blk c
    rw [mem_chartOpen_iff]
    exact ⟨p, 1, by simp⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun x hx => ?_
  have him : x ∈ (fun y => y * u.1) '' chartOpen blk c := ⟨x * u.1⁻¹, hx, by group⟩
  have hsub := chartOpen_right_subset_bruhatOpen hblk c u him
  simp only [bruhatOpen, Set.mem_iUnion] at hsub ⊢
  obtain ⟨c', hc', hcell⟩ := hsub
  exact ⟨c', hcm.trans hc', hcell⟩

theorem openCell_eq_chartOpen (blk : Fin n → Fin r) :
    cellSet blk (openCell blk) = chartOpen blk (openCell blk) := by
  ext g
  rw [mem_chartOpen_iff]
  constructor
  · rintro ⟨p, u, rfl⟩
    let W : GL (Fin n) ℝ := wP blk * u.1 * (wP blk)⁻¹
    have hW_apply : ∀ i j : Fin n, (W : Matrix (Fin n) (Fin n) ℝ) i j =
        (u.1 : Matrix (Fin n) (Fin n) ℝ) ((repPerm blk (openCell blk))⁻¹ i)
          ((repPerm blk (openCell blk))⁻¹ j) := fun i j => by
      rw [Units.val_mul, Units.val_mul, wP, repW, permGL_inv]
      exact permMat_conj_apply (repPerm blk (openCell blk)) _ i j
    have hW_low : (W : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (OrderDual.toDual ∘ blk) := by
      intro i j hij
      have hlt : blk i < blk j := hij
      rw [hW_apply]
      have hc_lt : (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ i) <
          (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ j) := by
        have h1 : blk (repPerm blk (openCell blk) ((repPerm blk (openCell blk))⁻¹ i)) =
            (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ i) :=
          congrFun (blk_comp_repPerm blk (openCell blk)) _
        have h2 : blk (repPerm blk (openCell blk) ((repPerm blk (openCell blk))⁻¹ j)) =
            (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ j) :=
          congrFun (blk_comp_repPerm blk (openCell blk)) _
        have hi : (repPerm blk (openCell blk)) ((repPerm blk (openCell blk))⁻¹ i) = i := by simp
        have hj : (repPerm blk (openCell blk)) ((repPerm blk (openCell blk))⁻¹ j) = j := by simp
        rw [hi] at h1
        rw [hj] at h2
        rw [← h1, ← h2]
        exact hlt
      have hidx_gt : (repPerm blk (openCell blk))⁻¹ j < (repPerm blk (openCell blk))⁻¹ i := by
        by_contra hle
        exact not_lt_of_ge (antitone_openCell blk (le_of_not_gt hle)) hc_lt
      exact u.2.1 hidx_gt
    let MM : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => if blk i = blk j then (W : Matrix (Fin n) (Fin n) ℝ) i j else 0
    have hMM_up : MM.IsUpperTriangular := by
      intro i j hij
      dsimp only [MM, Matrix.of_apply]
      split_ifs with hb
      · rw [hW_apply]
        exact u.2.1 ((repPerm_symm_mono_block blk (openCell blk) hb.symm).mpr hij)
      · rfl
    have hMM_diag : ∀ i : Fin n, MM i i = 1 := fun i => by
      simp only [MM, Matrix.of_apply, ↓reduceIte, hW_apply, u.2.2]
    have hMM_det : IsUnit MM.det := by
      rw [Matrix.det_of_isUpperTriangular hMM_up]
      simp [hMM_diag]
    let mgl : GL (Fin n) ℝ := ((Matrix.isUnit_iff_isUnit_det MM).mpr hMM_det).unit
    have hm_mem : mgl ∈ NMsub blk :=
      ⟨⟨hMM_up, hMM_diag⟩, (mem_Msub_iff (blk := blk)).mpr fun i j hij => by simp [mgl, MM, hij]⟩
    have hy_mem : mgl⁻¹ * W ∈ oppNPsub blk := by
      have hm_low : ((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).BlockTriangular (OrderDual.toDual ∘ blk) :=
        ((Msub blk).inv_mem hm_mem.2).2
      refine ⟨by rw [Units.val_mul]; exact hm_low.mul hW_low, fun i j hij => ?_⟩
      have h1 := block_mul_diag hm_low hW_low (congrArg OrderDual.toDual hij)
      rw [Units.val_mul, h1]
      have hprod : ((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * MM = 1 := by
        change ((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (mgl : Matrix (Fin n) (Fin n) ℝ) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin n => (OrderDual.toDual ∘ blk) k = (OrderDual.toDual ∘ blk) i),
          ((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k * (W : Matrix (Fin n) (Fin n) ℝ) k j =
          (((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * MM) i j := by
        rw [Matrix.mul_apply]
        have hsub : ∑ k ∈ Finset.univ.filter (fun k : Fin n => (OrderDual.toDual ∘ blk) k = (OrderDual.toDual ∘ blk) i),
            ((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k * MM k j =
            ∑ k : Fin n, ((mgl⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k * MM k j := by
          refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hk => ?_
          have hne : blk k ≠ blk i := by simpa using hk
          rw [(mem_Msub_iff (blk := blk)).mp ((Msub blk).inv_mem hm_mem.2) i k hne.symm, zero_mul]
        rw [← hsub]
        refine Finset.sum_congr rfl fun k hk => ?_
        have heq : blk k = blk i := by simpa using hk
        simp [MM, heq.trans hij]
      rw [hcongr, hprod, Matrix.one_apply]
    refine ⟨⟨p.1 * mgl, (Psub blk).mul_mem p.2 (Msub_le_Psub blk hm_mem.2)⟩, ⟨mgl⁻¹ * W, hy_mem⟩, ?_⟩
    change p.1 * repW blk (openCell blk) * u.1 = (p.1 * mgl) * (mgl⁻¹ * (wP blk * u.1 * (wP blk)⁻¹)) * repW blk (openCell blk)
    unfold wP
    group
  · rintro ⟨p, y, rfl⟩
    have hy_tan : y.1 ∈ oppNPTan blk (openCell blk) := by
      rw [mem_oppNPTan_iff blk (openCell blk) y.2]
      intro q hq
      exfalso
      have h1 : blk (repPerm blk (openCell blk) ((repPerm blk (openCell blk))⁻¹ q.1.1)) =
          (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ q.1.1) :=
        congrFun (blk_comp_repPerm blk (openCell blk)) _
      have h2 : blk (repPerm blk (openCell blk) ((repPerm blk (openCell blk))⁻¹ q.1.2)) =
          (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ q.1.2) :=
        congrFun (blk_comp_repPerm blk (openCell blk)) _
      have hq1 : (repPerm blk (openCell blk)) ((repPerm blk (openCell blk))⁻¹ q.1.1) = q.1.1 := by simp
      have hq2 : (repPerm blk (openCell blk)) ((repPerm blk (openCell blk))⁻¹ q.1.2) = q.1.2 := by simp
      rw [hq1] at h1
      rw [hq2] at h2
      have hge := antitone_openCell blk (le_of_lt hq)
      rw [← h1, ← h2] at hge
      exact not_lt_of_ge hge q.2
    refine ⟨p, ⟨(repW blk (openCell blk))⁻¹ * y.1 * repW blk (openCell blk), hy_tan.2⟩, ?_⟩
    group

def conjProjOp (blk : Fin n → Fin r) (a₀ b₀ : Fin n) (hab : blk a₀ < blk b₀) (t : ℝ) :
    (OppIdx blk → ℝ) →ₗ[ℝ] (OppIdx blk → ℝ) where
  toFun z p :=
    z p +
      t * (if h1 : p.1.2 = b₀ then z ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ else 0) -
      t * (if h2 : p.1.1 = a₀ then z ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ else 0)
  map_add' z₁ z₂ := by
    ext p
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext p
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem conjProjOp_eq_mat (blk : Fin n → Fin r) (a₀ b₀ : Fin n) (hab : blk a₀ < blk b₀) (t : ℝ)
    (z : OppIdx blk → ℝ) (p : OppIdx blk) :
    conjProjOp blk a₀ b₀ hab t z p =
      ((((transvGL a₀ b₀ (fun e => (ne_of_lt hab) (congrArg blk e)) t)⁻¹ : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) *
        (oppMat blk z - 1) *
        ((transvGL a₀ b₀ (fun e => (ne_of_lt hab) (congrArg blk e)) t : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2 := by
  let Z : Matrix (Fin n) (Fin n) ℝ := oppMat blk z - 1
  have hZ : ∀ i j : Fin n, Z i j = if h : blk j < blk i then z ⟨(i, j), h⟩ else 0 := fun i j => by
    change oppMat blk z i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j = _
    by_cases hij : i = j
    · subst hij; simp [oppMat]
    · by_cases h : blk j < blk i <;> simp [oppMat, hij, h]
  have hvinv : (((transvGL a₀ b₀ (fun e => (ne_of_lt hab) (congrArg blk e)) t)⁻¹ : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1 + Matrix.single a₀ b₀ (-t) := rfl
  have hv : ((transvGL a₀ b₀ (fun e => (ne_of_lt hab) (congrArg blk e)) t : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1 + Matrix.single a₀ b₀ t := rfl
  rw [hvinv, hv]
  have hne_ab : ¬ (p.1.1 = a₀ ∧ p.1.2 = b₀) := by
    rintro ⟨h1, h2⟩
    have := p.2
    rw [h1, h2] at this
    exact lt_asymm hab this
  have hmul1 : (Z * Matrix.single a₀ b₀ t) p.1.1 p.1.2 =
      if h1 : p.1.2 = b₀ then t * z ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
    · by_cases h1 : p.1.2 = b₀
      · subst h1
        simp only [Matrix.single_apply, true_and, ↓reduceIte, ↓reduceDIte, hZ, lt_trans hab p.2]
        ring
      · simp [Ne.symm h1, h1]
    · intro k _ hka
      simp [Ne.symm hka]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul2 : (Matrix.single a₀ b₀ (-t) * Z) p.1.1 p.1.2 =
      if h2 : p.1.1 = a₀ then (-t) * z ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b₀]
    · by_cases h2 : p.1.1 = a₀
      · subst h2
        simp only [Matrix.single_apply, true_and, ↓reduceIte, ↓reduceDIte, hZ, lt_trans p.2 hab]
      · simp [Ne.symm h2, h2]
    · intro k _ hkb
      simp [Ne.symm hkb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul3 : (Matrix.single a₀ b₀ (-t) * Z * Matrix.single a₀ b₀ t) p.1.1 p.1.2 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply]
    split_ifs with h1
    · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun m _ => ?_) _
      split_ifs with h2
      · exact absurd ⟨h2.1.symm, h1.2.symm⟩ hne_ab
      · rw [zero_mul]
    · rw [mul_zero]
  have hexp : (1 + Matrix.single a₀ b₀ (-t)) * Z * (1 + Matrix.single a₀ b₀ t) =
      Z + Z * Matrix.single a₀ b₀ t + Matrix.single a₀ b₀ (-t) * Z +
      Matrix.single a₀ b₀ (-t) * Z * Matrix.single a₀ b₀ t := by
    noncomm_ring
  change conjProjOp blk a₀ b₀ hab t z p = ((1 + Matrix.single a₀ b₀ (-t)) * Z * (1 + Matrix.single a₀ b₀ t)) p.1.1 p.1.2
  rw [hexp, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, hmul1, hmul2, hmul3, add_zero, hZ,
    dite_eq_left p.2]
  unfold conjProjOp
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> ring

theorem conjProjOp_nilp_step (blk : Fin n → Fin r) (a₀ b₀ : Fin n) (hab : blk a₀ < blk b₀) (t : ℝ) :
    ∀ (k : ℕ) (z : OppIdx blk → ℝ) (p : OppIdx blk),
      (∀ q : OppIdx blk, (blk p.1.1).val - (blk p.1.2).val + k ≤ (blk q.1.1).val - (blk q.1.2).val → z q = 0) →
      ((((conjProjOp blk a₀ b₀ hab t - 1 : Module.End ℝ (OppIdx blk → ℝ)) ^ k) :
        Module.End ℝ (OppIdx blk → ℝ)) z) p = 0 := by
  intro k
  induction k with
  | zero =>
    intro z p hz
    simpa using hz p (by omega)
  | succ k ih =>
    intro z p hz
    rw [pow_succ', Module.End.mul_apply]
    change (conjProjOp blk a₀ b₀ hab t (((conjProjOp blk a₀ b₀ hab t - 1 : Module.End ℝ _) ^ k) z) p -
      (((conjProjOp blk a₀ b₀ hab t - 1 : Module.End ℝ _) ^ k) z) p) = 0
    have hdiff : ∀ w : OppIdx blk → ℝ,
        conjProjOp blk a₀ b₀ hab t w p - w p =
          t * (if h1 : p.1.2 = b₀ then w ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ else 0) -
          t * (if h2 : p.1.1 = a₀ then w ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ else 0) := fun w => by
      unfold conjProjOp
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [hdiff]
    have h1z : (if h1 : p.1.2 = b₀ then
        (((conjProjOp blk a₀ b₀ hab t - 1 : Module.End ℝ _) ^ k) z) ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ else 0) = 0 := by
      split_ifs with h1
      · refine ih z ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ fun q hq => hz q ?_
        dsimp only at hq
        have hlt1 : (blk a₀).val < (blk b₀).val := hab
        have hlt2 : (blk b₀).val < (blk p.1.1).val := h1 ▸ p.2
        rw [h1]
        omega
      · rfl
    have h2z : (if h2 : p.1.1 = a₀ then
        (((conjProjOp blk a₀ b₀ hab t - 1 : Module.End ℝ _) ^ k) z) ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ else 0) = 0 := by
      split_ifs with h2
      · refine ih z ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ fun q hq => hz q ?_
        dsimp only at hq
        have hlt1 : (blk a₀).val < (blk b₀).val := hab
        have hlt2 : (blk p.1.2).val < (blk a₀).val := h2 ▸ p.2
        rw [h2]
        omega
      · rfl
    rw [h1z, h2z, mul_zero, sub_self]

theorem conjProjOp_unipotent (blk : Fin n → Fin r) (a₀ b₀ : Fin n) (hab : blk a₀ < blk b₀) (t : ℝ) :
    (conjProjOp blk a₀ b₀ hab t - 1 : Module.End ℝ (OppIdx blk → ℝ)) ^ r = 0 := by
  apply LinearMap.ext
  intro z
  funext p
  refine conjProjOp_nilp_step blk a₀ b₀ hab t r z p fun q hq => ?_
  have h1 : (blk q.1.1).val < r := (blk q.1.1).isLt
  have h2 : (blk p.1.2).val < (blk p.1.1).val := p.2
  omega

theorem conjProjOp_preserves_tan {blk : Fin n → Fin r} {c : CellType blk} {j : Fin (n - 1)}
    (hab : blk (repPerm blk c ⟨j.val, by omega⟩) < blk (repPerm blk c ⟨j.val + 1, by omega⟩))
    (t : ℝ) {z : OppIdx blk → ℝ} (hz : ∀ q : OppIdx blk, normPred blk c q → z q = 0)
    (p : OppIdx blk) (hp : normPred blk c p) :
    conjProjOp blk (repPerm blk c ⟨j.val, by omega⟩) (repPerm blk c ⟨j.val + 1, by omega⟩) hab t z p = 0 := by
  set a₀ := repPerm blk c ⟨j.val, by omega⟩
  set b₀ := repPerm blk c ⟨j.val + 1, by omega⟩
  have ha₀ : (repPerm blk c)⁻¹ a₀ = ⟨j.val, by omega⟩ := by simp [a₀]
  have hb₀ : (repPerm blk c)⁻¹ b₀ = ⟨j.val + 1, by omega⟩ := by simp [b₀]
  unfold conjProjOp
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hz p hp, zero_add]
  have h1 : (if h1 : p.1.2 = b₀ then z ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ else 0) = 0 := by
    split_ifs with h1
    · refine hz ⟨(p.1.1, a₀), lt_trans hab (h1 ▸ p.2)⟩ ?_
      unfold normPred at hp ⊢
      rw [h1, hb₀] at hp
      rw [ha₀]
      have hlt : j.val + 1 < ((repPerm blk c)⁻¹ p.1.1).val := hp
      change j.val < ((repPerm blk c)⁻¹ p.1.1).val
      omega
    · rfl
  have h2 : (if h2 : p.1.1 = a₀ then z ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ else 0) = 0 := by
    split_ifs with h2
    · refine hz ⟨(b₀, p.1.2), lt_trans (h2 ▸ p.2) hab⟩ ?_
      unfold normPred at hp ⊢
      rw [h2, ha₀] at hp
      rw [hb₀]
      have hlt : ((repPerm blk c)⁻¹ p.1.2).val < j.val := hp
      change ((repPerm blk c)⁻¹ p.1.2).val < j.val + 1
      omega
    · rfl
  rw [h1, h2, mul_zero, sub_self]

def tanDiffOp {blk : Fin n → Fin r} {c : CellType blk} {j : Fin (n - 1)}
    (hab : blk (repPerm blk c ⟨j.val, by omega⟩) < blk (repPerm blk c ⟨j.val + 1, by omega⟩))
    (t : ℝ) : (TanIdx blk c → ℝ) →ₗ[ℝ] (TanIdx blk c → ℝ) where
  toFun x p := conjProjOp blk (repPerm blk c ⟨j.val, by omega⟩)
    (repPerm blk c ⟨j.val + 1, by omega⟩) hab t (tanEmbed blk c x) p.1
  map_add' x₁ x₂ := by
    have hemb : tanEmbed blk c (x₁ + x₂) = tanEmbed blk c x₁ + tanEmbed blk c x₂ := by
      funext q; unfold tanEmbed; by_cases h : tanPred blk c q <;> simp [h]
    ext p; simp [hemb, map_add]
  map_smul' s x := by
    have hemb : tanEmbed blk c (s • x) = s • tanEmbed blk c x := by
      funext q; unfold tanEmbed; by_cases h : tanPred blk c q <;> simp [h]
    ext p; simp [hemb, map_smul]

def normDiffOp {blk : Fin n → Fin r} {c : CellType blk} {j : Fin (n - 1)}
    (hab : blk (repPerm blk c ⟨j.val, by omega⟩) < blk (repPerm blk c ⟨j.val + 1, by omega⟩))
    (t : ℝ) : (NormIdx blk c → ℝ) →ₗ[ℝ] (NormIdx blk c → ℝ) where
  toFun y p := conjProjOp blk (repPerm blk c ⟨j.val, by omega⟩)
    (repPerm blk c ⟨j.val + 1, by omega⟩) hab t (normEmbed blk c y) p.1
  map_add' y₁ y₂ := by
    have hemb : normEmbed blk c (y₁ + y₂) = normEmbed blk c y₁ + normEmbed blk c y₂ := by
      funext q; unfold normEmbed; by_cases h : normPred blk c q <;> simp [h]
    ext p; simp [hemb, map_add]
  map_smul' s y := by
    have hemb : normEmbed blk c (s • y) = s • normEmbed blk c y := by
      funext q; unfold normEmbed; by_cases h : normPred blk c q <;> simp [h]
    ext p; simp [hemb, map_smul]

theorem det_tanDiffOp {blk : Fin n → Fin r} {c : CellType blk} {j : Fin (n - 1)}
    (hab : blk (repPerm blk c ⟨j.val, by omega⟩) < blk (repPerm blk c ⟨j.val + 1, by omega⟩))
    (t : ℝ) : LinearMap.det (tanDiffOp hab t) = 1 := by
  let M : Matrix (TanIdx blk c) (TanIdx blk c) ℝ := LinearMap.toMatrix' (tanDiffOp hab t)
  rw [← LinearMap.det_toMatrix' (tanDiffOp hab t)]
  set a₀ := repPerm blk c ⟨j.val, by omega⟩
  set b₀ := repPerm blk c ⟨j.val + 1, by omega⟩
  let ht : TanIdx blk c → ℕ := fun p => (blk p.1.1.1).val - (blk p.1.1.2).val
  have hM_apply : ∀ p q : TanIdx blk c, M p q =
      (if p = q then 1 else 0) +
      t * (if h1 : p.1.1.2 = b₀ then
        (if (⟨(p.1.1.1, a₀), lt_trans hab (h1 ▸ p.1.2)⟩ : OppIdx blk) = q.1 then 1 else 0) else 0) -
      t * (if h2 : p.1.1.1 = a₀ then
        (if (⟨(b₀, p.1.1.2), lt_trans (h2 ▸ p.1.2) hab⟩ : OppIdx blk) = q.1 then 1 else 0) else 0) := by
    intro p q
    change conjProjOp blk a₀ b₀ hab t (tanEmbed blk c (Pi.single q (1 : ℝ))) p.1 = _
    unfold conjProjOp
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hte : ∀ u : OppIdx blk, tanEmbed blk c (Pi.single q (1 : ℝ)) u =
        if u = q.1 then 1 else 0 := fun u => by
      unfold tanEmbed
      by_cases hu : u = q.1
      · subst hu
        simp [q.2]
      · split_ifs with htan
        · have hne : (⟨u, htan⟩ : TanIdx blk c) ≠ q := fun e => hu (congrArg Subtype.val e)
          simp [hne]
        · rfl
    rw [hte p.1]
    have hpq : (p.1 = q.1) ↔ (p = q) := Subtype.ext_iff.symm
    simp only [hpq]
    have hterm1 : (if h1 : p.1.1.2 = b₀ then
        tanEmbed blk c (Pi.single q (1 : ℝ)) ⟨(p.1.1.1, a₀), lt_trans hab (h1 ▸ p.1.2)⟩ else 0) =
        if h1 : p.1.1.2 = b₀ then
          (if (⟨(p.1.1.1, a₀), lt_trans hab (h1 ▸ p.1.2)⟩ : OppIdx blk) = q.1 then 1 else 0) else 0 := by
      by_cases h1 : p.1.1.2 = b₀ <;> simp [h1, hte]
    have hterm2 : (if h2 : p.1.1.1 = a₀ then
        tanEmbed blk c (Pi.single q (1 : ℝ)) ⟨(b₀, p.1.1.2), lt_trans (h2 ▸ p.1.2) hab⟩ else 0) =
        if h2 : p.1.1.1 = a₀ then
          (if (⟨(b₀, p.1.1.2), lt_trans (h2 ▸ p.1.2) hab⟩ : OppIdx blk) = q.1 then 1 else 0) else 0 := by
      by_cases h2 : p.1.1.1 = a₀ <;> simp [h2, hte]
    rw [hterm1, hterm2]
  refine det_eq_one_of_blockUnitriangular ht M (fun p q hpq => ?_) (fun p q hpq => ?_)
  · rw [hM_apply p q]
    have hne : p ≠ q := fun e => (ne_of_lt hpq) (congrArg ht e).symm
    have h1 : (if h1 : p.1.1.2 = b₀ then
        (if (⟨(p.1.1.1, a₀), lt_trans hab (h1 ▸ p.1.2)⟩ : OppIdx blk) = q.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs with h1 heq
      · exfalso
        have hq' : q.1.1 = (p.1.1.1, a₀) := congrArg Subtype.val heq.symm
        have hq1 : q.1.1.1 = p.1.1.1 := by rw [hq']
        have hq2 : q.1.1.2 = a₀ := by rw [hq']
        have hlt1 : (blk a₀).val < (blk b₀).val := hab
        have hlt2 : (blk b₀).val < (blk p.1.1.1).val := h1 ▸ p.1.2
        have : ht q < ht p := hpq
        dsimp only [ht] at this
        rw [hq1, hq2, h1] at this
        omega
      · rfl
      · rfl
    have h2 : (if h2 : p.1.1.1 = a₀ then
        (if (⟨(b₀, p.1.1.2), lt_trans (h2 ▸ p.1.2) hab⟩ : OppIdx blk) = q.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs with h2 heq
      · exfalso
        have hq' : q.1.1 = (b₀, p.1.1.2) := congrArg Subtype.val heq.symm
        have hq1 : q.1.1.1 = b₀ := by rw [hq']
        have hq2 : q.1.1.2 = p.1.1.2 := by rw [hq']
        have hlt1 : (blk a₀).val < (blk b₀).val := hab
        have hlt2 : (blk p.1.1.2).val < (blk a₀).val := h2 ▸ p.1.2
        have : ht q < ht p := hpq
        dsimp only [ht] at this
        rw [hq1, hq2, h2] at this
        omega
      · rfl
      · rfl
    rw [ite_eq_right hne, h1, h2]
    ring
  · rw [hM_apply p q]
    have h1 : (if h1 : p.1.1.2 = b₀ then
        (if (⟨(p.1.1.1, a₀), lt_trans hab (h1 ▸ p.1.2)⟩ : OppIdx blk) = q.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs with h1 heq
      · exfalso
        have hq' : q.1.1 = (p.1.1.1, a₀) := congrArg Subtype.val heq.symm
        have hq1 : q.1.1.1 = p.1.1.1 := by rw [hq']
        have hq2 : q.1.1.2 = a₀ := by rw [hq']
        have hlt1 : (blk a₀).val < (blk b₀).val := hab
        have hlt2 : (blk b₀).val < (blk p.1.1.1).val := h1 ▸ p.1.2
        dsimp only [ht] at hpq
        rw [hq1, hq2, h1] at hpq
        omega
      · rfl
      · rfl
    have h2 : (if h2 : p.1.1.1 = a₀ then
        (if (⟨(b₀, p.1.1.2), lt_trans (h2 ▸ p.1.2) hab⟩ : OppIdx blk) = q.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs with h2 heq
      · exfalso
        have hq' : q.1.1 = (b₀, p.1.1.2) := congrArg Subtype.val heq.symm
        have hq1 : q.1.1.1 = b₀ := by rw [hq']
        have hq2 : q.1.1.2 = p.1.1.2 := by rw [hq']
        have hlt1 : (blk a₀).val < (blk b₀).val := hab
        have hlt2 : (blk p.1.1.2).val < (blk a₀).val := h2 ▸ p.1.2
        dsimp only [ht] at hpq
        rw [hq1, hq2, h2] at hpq
        omega
      · rfl
      · rfl
    rw [h1, h2]
    ring

theorem normDiffOp_unipotent {blk : Fin n → Fin r} {c : CellType blk} {j : Fin (n - 1)}
    (hab : blk (repPerm blk c ⟨j.val, by omega⟩) < blk (repPerm blk c ⟨j.val + 1, by omega⟩))
    (t : ℝ) : (normDiffOp hab t - 1 : Module.End ℝ (NormIdx blk c → ℝ)) ^ r = 0 := by
  let A : Module.End ℝ (OppIdx blk → ℝ) := conjProjOp blk (repPerm blk c ⟨j.val, by omega⟩)
    (repPerm blk c ⟨j.val + 1, by omega⟩) hab t
  have hproj : ∀ (k : ℕ) (z : OppIdx blk → ℝ),
      (((normDiffOp hab t - 1 : Module.End ℝ (NormIdx blk c → ℝ)) ^ k) (fun p => z p.1)) =
        fun p => (((A - 1 : Module.End ℝ (OppIdx blk → ℝ)) ^ k) z) p.1 := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih z]
      funext p
      set w := ((A - 1 : Module.End ℝ (OppIdx blk → ℝ)) ^ k) z
      have hdiff : ∀ q : OppIdx blk, normPred blk c q →
          (w - normEmbed blk c (fun u => w u.1)) q = 0 := fun q hq => by
        simp [normEmbed, hq]
      have hA0 := conjProjOp_preserves_tan hab t hdiff p.1 p.2
      change A (normEmbed blk c (fun u => w u.1)) p.1 - w p.1 = A w p.1 - w p.1
      have hsub : A w p.1 - A (normEmbed blk c (fun u => w u.1)) p.1 = 0 := by
        rw [← Pi.sub_apply, ← map_sub]
        exact hA0
      linarith
  apply LinearMap.ext
  intro y
  funext p
  have h1 := congrFun (hproj r (normEmbed blk c y)) p
  have heq : (fun q : NormIdx blk c => normEmbed blk c y q.1) = y := by
    funext q; simp [normEmbed, q.2]
  rw [heq] at h1
  rw [h1, conjProjOp_unipotent]
  rfl

theorem hasFDerivAt_chartConj (blk : Fin n → Fin r) (a₀ b₀ : Fin n) (hab : blk a₀ < blk b₀)
    (t : ℝ) :
    let v := transvGL a₀ b₀ (fun e => (ne_of_lt hab) (congrArg blk e)) t
    HasFDerivAt
      (fun z : OppIdx blk → ℝ => fun p : OppIdx blk =>
        lduYMat blk (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          oppMat blk z * (v : Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2)
      (conjProjOp blk a₀ b₀ hab t).toContinuousLinearMap 0 := by
  intro v
  let M : (OppIdx blk → ℝ) → Fin n → Fin n → ℝ := fun z i j =>
    (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * oppMat blk z *
      (v : Matrix (Fin n) (Fin n) ℝ)) i j
  have hM0 : Matrix.of (M 0) = 1 := by
    have hopp0 : oppMat blk 0 = 1 := by
      ext i j; by_cases h : i = j <;> simp [oppMat, Matrix.one_apply, h]
    ext i j
    change (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * oppMat blk 0 *
      (v : Matrix (Fin n) (Fin n) ℝ)) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hopp0, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hM0_mem : M 0 ∈ lduFunSet blk := by
    change Matrix.of (M 0) ∈ lduMatSet blk
    rw [hM0]
    intro a
    have h1 : tailSquare blk a (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      ext i j; simp [tailSquare, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  have hQ0 : lduQMat blk (Matrix.of (M 0)) = 1 := by
    rw [hM0]
    ext i k
    unfold lduQMat
    dsimp only [Matrix.of_apply]
    by_cases h : blk i ≤ blk k
    · simp only [h, ↓reduceDIte]
      have h1 : tailSquare blk (blk i) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        ext a b; simp [tailSquare, Matrix.one_apply, Subtype.ext_iff]
      have hinv1 : (1 : Matrix {t : Fin n // blk i ≤ blk t} {t : Fin n // blk i ≤ blk t} ℝ)⁻¹ = 1 := by
        rw [← Matrix.mul_one (1 : Matrix _ _ ℝ)⁻¹, Matrix.nonsing_inv_mul 1 (by rw [Matrix.det_one]; exact isUnit_one)]
      rw [h1, hinv1, Matrix.one_apply, Matrix.one_apply]
      by_cases hik : i = k <;> simp [Subtype.ext_iff, hik]
    · simp only [h, ↓reduceDIte]
      rw [Matrix.one_apply_ne (fun e => h (by rw [e]))]
  have hM_cd : ContDiff ℝ ∞ M := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have heq : (fun z => M z i j) = fun z =>
        ∑ k : Fin n, (∑ m : Fin n, ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i m *
          oppMat blk z m k) * (v : Matrix (Fin n) (Fin n) ℝ) k j := by
      funext z; simp [M, Matrix.mul_apply]
    rw [heq]
    exact ContDiff.sum fun k _ => (ContDiff.sum fun m _ =>
      contDiff_const.mul (contDiff_oppMat_entry blk m k)).mul contDiff_const
  let LinM : (OppIdx blk → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := fun z i j =>
        (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z - 1) *
          (v : Matrix (Fin n) (Fin n) ℝ)) i j
      map_add' := fun z₁ z₂ => by
        have hsub : oppMat blk (z₁ + z₂) - 1 = (oppMat blk z₁ - 1) + (oppMat blk z₂ - 1) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [oppMat]
          · by_cases h : blk j < blk i <;> simp [oppMat, hij, h]
        funext i j
        have heq : ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk (z₁ + z₂) - 1) *
            (v : Matrix (Fin n) (Fin n) ℝ) =
            ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z₁ - 1) *
              (v : Matrix (Fin n) (Fin n) ℝ) +
            ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z₂ - 1) *
              (v : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hsub]; noncomm_ring
        exact congrFun (congrFun heq i) j
      map_smul' := fun c z => by
        have hsub : oppMat blk (c • z) - 1 = c • (oppMat blk z - 1) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [oppMat]
          · by_cases h : blk j < blk i <;> simp [oppMat, hij, h]
        funext i j
        have heq : ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk (c • z) - 1) *
            (v : Matrix (Fin n) (Fin n) ℝ) =
            c • (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z - 1) *
              (v : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [hsub, Matrix.mul_smul, Matrix.smul_mul]
        exact congrFun (congrFun heq i) j }
  have hM_aff : ∀ z i j, M z i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j + LinM z i j := fun z i j => by
    have h1 : oppMat blk z = 1 + (oppMat blk z - 1) := by abel
    have heq : ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * oppMat blk z *
        (v : Matrix (Fin n) (Fin n) ℝ) =
        1 + (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z - 1) *
          (v : Matrix (Fin n) (Fin n) ℝ)) := by
      calc ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * oppMat blk z *
            (v : Matrix (Fin n) (Fin n) ℝ)
          = ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (1 + (oppMat blk z - 1)) *
              (v : Matrix (Fin n) (Fin n) ℝ) := by rw [← h1]
        _ = ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (v : Matrix (Fin n) (Fin n) ℝ) +
            ((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z - 1) *
              (v : Matrix (Fin n) (Fin n) ℝ) := by noncomm_ring
        _ = 1 + (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (oppMat blk z - 1) *
              (v : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact congrFun (congrFun heq i) j
  have hM_deriv : ∀ i j : Fin n, HasFDerivAt (fun z => M z i j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
          LinM.toContinuousLinearMap)) 0 := fun i j => by
    have heq : (fun z => M z i j) = fun z => (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
            LinM.toContinuousLinearMap)) z := funext fun z => hM_aff z i j
    rw [heq]
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
        LinM.toContinuousLinearMap)).hasFDerivAt).const_add _
  have hQ_diff : ∀ i k : Fin n, DifferentiableAt ℝ (fun z => lduQMat blk (Matrix.of (M z)) i k) 0 := fun i k => by
    have hcd := (contDiffOn_lduQMat_entry blk i k).contDiffAt
      ((isOpen_lduFunSet blk).mem_nhds hM0_mem)
    exact (hcd.comp 0 hM_cd.contDiffAt).differentiableAt (by simp)
  have hpi : HasFDerivAt
      (fun z : OppIdx blk → ℝ => fun p : OppIdx blk =>
        lduYMat blk (Matrix.of (M z)) p.1.1 p.1.2)
      (ContinuousLinearMap.pi fun p : OppIdx blk =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p).comp
          (conjProjOp blk a₀ b₀ hab t).toContinuousLinearMap) 0 := by
    rw [hasFDerivAt_pi]
    intro p
    have heq : (fun z => lduYMat blk (Matrix.of (M z)) p.1.1 p.1.2) =
        fun z => ∑ k : Fin n, lduQMat blk (Matrix.of (M z)) p.1.1 k * M z k p.1.2 := by
      funext z; exact Matrix.mul_apply
    rw [heq]
    have hsum : HasFDerivAt (fun z => ∑ k : Fin n, lduQMat blk (Matrix.of (M z)) p.1.1 k * M z k p.1.2)
        (∑ k : Fin n,
          (lduQMat blk (Matrix.of (M 0)) p.1.1 k •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.1.2).comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) k).comp
                LinM.toContinuousLinearMap)) +
          M 0 k p.1.2 • fderiv ℝ (fun z => lduQMat blk (Matrix.of (M z)) p.1.1 k) 0)) 0 :=
      HasFDerivAt.fun_sum fun k _ => (hQ_diff p.1.1 k).hasFDerivAt.mul (hM_deriv k p.1.2)
    refine hsum.congr_fderiv ?_
    ext z
    have hM0_apply : ∀ a b : Fin n, M 0 a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := fun a b =>
      congrFun (congrFun hM0 a) b
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hQ0, hM0_apply, Matrix.one_apply]
    have hterm1 : ∑ k : Fin n, (if p.1.1 = k then (1 : ℝ) else 0) *
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p.1.2).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) k).comp
            LinM.toContinuousLinearMap)) z = LinM z p.1.1 p.1.2 := by
      rw [Finset.sum_eq_single p.1.1]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hterm2 : ∑ k : Fin n, (if k = p.1.2 then (1 : ℝ) else 0) *
        fderiv ℝ (fun w => lduQMat blk (Matrix.of (M w)) p.1.1 k) 0 z = 0 := by
      rw [Finset.sum_eq_single p.1.2]
      · have hzero : (fun w => lduQMat blk (Matrix.of (M w)) p.1.1 p.1.2) = fun _ => (0 : ℝ) := by
          funext w; exact lduQMat_tri blk (Matrix.of (M w)) p.2
        have hf0 : fderiv ℝ (fun _ : OppIdx blk → ℝ => (0 : ℝ)) 0 = 0 :=
          (hasFDerivAt_const (0 : ℝ) 0).fderiv
        rw [hzero, hf0]
        simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_add_distrib, hterm1, hterm2, add_zero]
    exact (conjProjOp_eq_mat blk a₀ b₀ hab t z p).symm
  refine hpi.congr_fderiv ?_
  ext z p
  rfl

end BruhatCharts

section DistributionTools

theorem commute_unipotent_mul {R : Type*} [Ring R] {a b : R} (hc : Commute a b) {m₁ m₂ : ℕ}
    (ha : (a - 1) ^ m₁ = 0) (hb : (b - 1) ^ m₂ = 0) :
    (a * b - 1) ^ (m₁ + m₂) = 0 := by
  have hsplit : a * b - 1 = a * (b - 1) + (a - 1) := by
    rw [mul_sub, mul_one, sub_add_sub_cancel]
  have hc1 : Commute a (b - 1) := hc.sub_right (Commute.one_right a)
  have hc2 : Commute (a * (b - 1)) (a - 1) :=
    ((Commute.refl a).sub_right (Commute.one_right a)).mul_left
      ((hc.symm.sub_left (Commute.one_left a)).sub_right (Commute.one_right (b - 1)))
  rw [hsplit, hc2.add_pow]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : j ≤ m₁ + m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hc1.mul_pow]
  by_cases hjm : m₂ ≤ j
  · have h0 : (b - 1) ^ j = 0 := by
      rw [← Nat.add_sub_of_le hjm, pow_add, hb, zero_mul]
    rw [h0, mul_zero, zero_mul, zero_mul]
  · have hjm1 : m₁ ≤ m₁ + m₂ - j := by omega
    have h0 : (a - 1) ^ (m₁ + m₂ - j) = 0 := by
      rw [← Nat.add_sub_of_le hjm1, pow_add, ha, zero_mul]
    rw [h0, mul_zero, zero_mul]

theorem commute_list_prod_right {R : Type*} [Monoid R] {a : R} :
    ∀ l : List R, (∀ x ∈ l, Commute a x) → Commute a l.prod
  | [], _ => Commute.one_right a
  | x :: l, h => by
    rw [List.prod_cons]
    exact (h x (List.mem_cons_self ..)).mul_right
      (commute_list_prod_right l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem list_prod_unipotent {R : Type*} [Ring R] {r : ℕ} :
    ∀ l : List R, (∀ a ∈ l, ∀ b ∈ l, Commute a b) → (∀ a ∈ l, (a - 1) ^ r = 0) →
      (l.prod - 1) ^ (l.length * r + 1) = 0
  | [], _, _ => by simp
  | a :: l, hcomm, hunip => by
    have ha : (a - 1) ^ r = 0 := hunip a (List.mem_cons_self ..)
    have hl : (l.prod - 1) ^ (l.length * r + 1) = 0 :=
      list_prod_unipotent l
        (fun x hx y hy => hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (fun x hx => hunip x (List.mem_cons_of_mem _ hx))
    have hc : Commute a l.prod := commute_list_prod_right l fun x hx =>
      hcomm a (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx)
    have hlen : (a :: l).length * r + 1 = r + (l.length * r + 1) := by
      simp only [List.length_cons]
      ring
    rw [List.prod_cons, hlen]
    exact commute_unipotent_mul hc ha hl

def slotOp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ) (q : Fin k) :
    Module.End ℂ ((Fin k → ι) → ℂ) where
  toFun c α := ∑ j : ι, (M (α q) j : ℂ) * c (Function.update α q j)
  map_add' c₁ c₂ := by
    ext α
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' s c := by
    ext α
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

theorem slotOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (q : Fin k) :
    slotOp (1 : Matrix ι ι ℝ) k q = 1 := by
  apply LinearMap.ext
  intro c
  funext α
  change ∑ j : ι, ((1 : Matrix ι ι ℝ) (α q) j : ℂ) * c (Function.update α q j) = c α
  rw [Finset.sum_eq_single (α q)]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne (Ne.symm hj)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem slotOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (k : ℕ) (q : Fin k) :
    slotOp (A * B) k q = slotOp A k q * slotOp B k q := by
  apply LinearMap.ext
  intro c
  funext α
  change ∑ j : ι, (((A * B) (α q) j : ℝ) : ℂ) * c (Function.update α q j) =
    ∑ m : ι, (A (α q) m : ℂ) * ∑ j : ι, (B (Function.update α q m q) j : ℂ) *
      c (Function.update (Function.update α q m) q j)
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Function.update_self, Function.update_idem, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

theorem slotOp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (k : ℕ) (q : Fin k) :
    slotOp (A - B) k q = slotOp A k q - slotOp B k q := by
  apply LinearMap.ext
  intro c
  funext α
  change ∑ j : ι, (((A - B) (α q) j : ℝ) : ℂ) * c (Function.update α q j) =
    (∑ j : ι, (A (α q) j : ℂ) * c (Function.update α q j)) -
    (∑ j : ι, (B (α q) j : ℂ) * c (Function.update α q j))
  simp [sub_mul, Finset.sum_sub_distrib]

theorem slotOp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (q : Fin k) :
    slotOp (0 : Matrix ι ι ℝ) k q = 0 := by
  apply LinearMap.ext
  intro c
  funext α
  change ∑ j : ι, ((0 : Matrix ι ι ℝ) (α q) j : ℂ) * c (Function.update α q j) = 0
  simp

theorem slotOp_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) (q : Fin k) :
    ∀ m : ℕ, slotOp (A ^ m) k q = (slotOp A k q) ^ m
  | 0 => by simp [slotOp_one]
  | m + 1 => by rw [pow_succ, pow_succ, slotOp_mul, slotOp_pow A k q m]

theorem slotOp_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ)
    (q₁ q₂ : Fin k) : Commute (slotOp M k q₁) (slotOp M k q₂) := by
  by_cases hq : q₁ = q₂
  · subst hq; exact Commute.refl _
  · apply LinearMap.ext
    intro c
    funext α
    change ∑ i : ι, (M (α q₁) i : ℂ) *
        (∑ j : ι, (M (Function.update α q₁ i q₂) j : ℂ) *
          c (Function.update (Function.update α q₁ i) q₂ j)) =
      ∑ j : ι, (M (α q₂) j : ℂ) *
        (∑ i : ι, (M (Function.update α q₂ j q₁) i : ℂ) *
          c (Function.update (Function.update α q₂ j) q₁ i))
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Function.update_of_ne (Ne.symm hq), Function.update_of_ne hq, Function.update_comm hq]
    ring

def tensorPowOp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ) :
    Module.End ℂ ((Fin k → ι) → ℂ) :=
  (List.ofFn fun q : Fin k => slotOp M k q).prod

theorem tensorPowOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (k : ℕ)
    (c : (Fin k → ι) → ℂ) (α : Fin k → ι) :
    tensorPowOp M k c α = ∑ β : Fin k → ι, (∏ q : Fin k, (M (α q) (β q) : ℂ)) * c β := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k) (c : (Fin k → ι) → ℂ) (α : Fin k → ι),
      ((List.ofFn fun q : Fin m => slotOp M k ⟨q.val, lt_of_lt_of_le q.isLt hm⟩).prod c) α =
        ∑ β : Fin m → ι, (∏ q : Fin m, (M (α ⟨q.val, lt_of_lt_of_le q.isLt hm⟩) (β q) : ℂ)) *
          c (fun r : Fin k => if hr : r.val < m then β ⟨r.val, hr⟩ else α r) := by
    intro m
    induction m with
    | zero =>
      intro _ c α
      rw [Fintype.sum_unique]
      simp
    | succ m ih =>
      intro hm c α
      have hof : (List.ofFn fun q : Fin (m + 1) => slotOp M k ⟨q.val, lt_of_lt_of_le q.isLt hm⟩) =
          (List.ofFn fun q : Fin m => slotOp M k ⟨q.val, lt_of_lt_of_le q.isLt (Nat.le_of_succ_le hm)⟩) ++
          [slotOp M k ⟨m, hm⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hof, List.prod_append, List.prod_singleton, Module.End.mul_apply,
        ih (Nat.le_of_succ_le hm) (slotOp M k ⟨m, hm⟩ c) α]
      have heq1 :
          ∑ β : Fin m → ι,
            (∏ q : Fin m, (M (α ⟨q.val, lt_of_lt_of_le q.isLt (Nat.le_of_succ_le hm)⟩) (β q) : ℂ)) *
              slotOp M k ⟨m, hm⟩ c (fun r : Fin k => if hr : r.val < m then β ⟨r.val, hr⟩ else α r) =
          ∑ β : Fin m → ι, ∑ j : ι,
            (∏ q : Fin m, (M (α ⟨q.val, lt_of_lt_of_le q.isLt (Nat.le_of_succ_le hm)⟩) (β q) : ℂ)) *
              (M (α ⟨m, hm⟩) j : ℂ) *
              c (fun r : Fin k => if hr : r.val < m + 1 then (Fin.snoc (α := fun _ => ι) β j) ⟨r.val, hr⟩ else α r) := by
        refine Finset.sum_congr rfl fun β _ => ?_
        change _ * ∑ j : ι, (M ((fun r : Fin k => if hr : r.val < m then β ⟨r.val, hr⟩ else α r) ⟨m, hm⟩) j : ℂ) *
          c (Function.update (fun r : Fin k => if hr : r.val < m then β ⟨r.val, hr⟩ else α r) ⟨m, hm⟩ j) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmnot : ¬ (m < m) := lt_irrefl m
        simp only [hmnot, ↓reduceDIte]
        have hupd : Function.update (fun r : Fin k => if hr : r.val < m then β ⟨r.val, hr⟩ else α r) ⟨m, hm⟩ j =
            fun r : Fin k => if hr : r.val < m + 1 then (Fin.snoc (α := fun _ => ι) β j) ⟨r.val, hr⟩ else α r := by
          funext r
          by_cases hrm : r = ⟨m, hm⟩
          · subst hrm
            simp [Fin.snoc]
          · rw [Function.update_of_ne hrm]
            have hne : r.val ≠ m := fun e => hrm (Fin.ext e)
            by_cases hlt : r.val < m
            · have hlt1 : r.val < m + 1 := Nat.lt_succ_of_lt hlt
              have hcs : (⟨r.val, hlt1⟩ : Fin (m + 1)) = (⟨r.val, hlt⟩ : Fin m).castSucc := rfl
              simp only [hlt, hlt1, ↓reduceDIte, hcs, Fin.snoc_castSucc]
            · have hlt1 : ¬ r.val < m + 1 := by omega
              simp only [hlt, hlt1, ↓reduceDIte]
        rw [hupd]
        ring
      rw [heq1]
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => ι).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
  have h0 := hgen k le_rfl c α
  have heq : (List.ofFn fun q : Fin k => slotOp M k ⟨q.val, lt_of_lt_of_le q.isLt le_rfl⟩) =
      List.ofFn fun q : Fin k => slotOp M k q := rfl
  rw [heq] at h0
  rw [tensorPowOp, h0]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  congr 1
  funext r
  simp [r.isLt]

theorem tensorPowOp_unipotent {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {r : ℕ}
    (hM : (M - 1) ^ r = 0) (k : ℕ) :
    (tensorPowOp M k - 1 : Module.End ℂ ((Fin k → ι) → ℂ)) ^ (k * r + 1) = 0 := by
  have h := list_prod_unipotent (r := r) (List.ofFn fun q : Fin k => slotOp M k q)
    (fun a ha b hb => by
      obtain ⟨q₁, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨q₂, rfl⟩ := List.mem_ofFn.mp hb
      exact slotOp_comm M k q₁ q₂)
    (fun a ha => by
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ha
      rw [← slotOp_one k q, ← slotOp_sub, ← slotOp_pow, hM, slotOp_zero])
  simpa [tensorPowOp] using h

theorem unipotent_kill_neg_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    {S : Module.End ℂ W} {N : ℕ} (hS : (S - 1) ^ N = 0) {w : W} (hw : S w = -w) : w = 0 := by
  have h1 : (S - 1) w = (-2 : ℂ) • w := by
    change S w - w = (-2 : ℂ) • w
    rw [hw]
    module
  have hpow : ∀ m : ℕ, (((S - 1) ^ m) w) = ((-2 : ℂ) ^ m) • w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ, mul_comm]
  have h0 : ((-2 : ℂ) ^ N) • w = 0 := by
    rw [← hpow N, hS]
    rfl
  exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero N (by norm_num))

theorem tensorPow_kill_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Module.End ℝ (ι → ℝ)} {r : ℕ} (hB : (B - 1) ^ r = 0) (k : ℕ)
    {c : (Fin k → ι) → ℂ}
    (hc : ∀ α : Fin k → ι,
      ∑ β : Fin k → ι, (∏ q : Fin k, ((LinearMap.toMatrix' B) (α q) (β q) : ℂ)) * c β = -c α) :
    c = 0 := by
  let M : Matrix ι ι ℝ := LinearMap.toMatrix' B
  have hM : (M - 1) ^ r = 0 := by
    have hmap := congrArg (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := ι)) hB
    simp only [map_pow, map_sub, map_one, map_zero] at hmap
    exact hmap
  refine unipotent_kill_neg_one (tensorPowOp_unipotent hM k) ?_
  funext α
  rw [tensorPowOp_apply, Pi.neg_apply]
  exact hc α

universe uDist

theorem iteratedFDeriv_paramIntegral {H E : Type uDist} {α : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace α] {μ : Measure α}
    {Φ : H → α → E} (hΦ : ∀ x, ContDiff ℝ ∞ (fun M => Φ M x))
    (hB : ParamBound μ Set.univ Φ) :
    ∀ (d : ℕ) (M₀ : H),
      iteratedFDeriv ℝ d (fun M => ∫ x, Φ M x ∂μ) M₀ =
        ∫ x, iteratedFDeriv ℝ d (fun M => Φ M x) M₀ ∂μ
  | 0, M₀ => by
    have hcomp := (continuousMultilinearCurryFin0 ℝ H E).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
      (φ := fun x => Φ M₀ x) (by
        obtain ⟨ε, hε, b, hb, hbd⟩ := hB.bound (Set.mem_univ M₀)
        exact hb.mono' (hB.meas (Set.mem_univ M₀)) (hbd.mono fun x hx => hx M₀ (Metric.mem_ball_self hε)))
    rw [iteratedFDeriv_zero_eq_comp]
    simpa [iteratedFDeriv_zero_eq_comp] using hcomp.symm
  | d + 1, M₀ => by
    have hfd : ∀ M, fderiv ℝ (fun M' => ∫ x, Φ M' x ∂μ) M =
        ∫ x, fderiv ℝ (fun M' => Φ M' x) M ∂μ := fun M =>
      (hasFDerivAt_paramIntegral isOpen_univ (fun x => (hΦ x).contDiffOn) hB (Set.mem_univ M)).fderiv
    have hih := iteratedFDeriv_paramIntegral
      (Φ := fun M x => fderiv ℝ (fun M' => Φ M' x) M)
      (fun x => (hΦ x).fderiv_right (by simp)) hB.fd d M₀
    have hInt : Integrable (fun x => iteratedFDeriv ℝ (d + 1) (fun M => Φ M x) M₀) μ := by
      obtain ⟨ε, hε, b, hb, hbd⟩ := (hB (d + 1)).2 M₀ (Set.mem_univ M₀)
      exact hb.mono' ((hB (d + 1)).1 M₀ (Set.mem_univ M₀))
        (hbd.mono fun x hx => hx M₀ (Metric.mem_ball_self hε))
    have hcurry : (continuousMultilinearCurryRightEquiv' ℝ d H E).symm
        (∫ x, iteratedFDeriv ℝ d (fun M => fderiv ℝ (fun M' => Φ M' x) M) M₀ ∂μ) =
        ∫ x, (continuousMultilinearCurryRightEquiv' ℝ d H E).symm
          (iteratedFDeriv ℝ d (fun M => fderiv ℝ (fun M' => Φ M' x) M) M₀) ∂μ :=
      ((continuousMultilinearCurryRightEquiv' ℝ d H E).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
        (φ := fun x => iteratedFDeriv ℝ d (fun M => fderiv ℝ (fun M' => Φ M' x) M) M₀)
        (by
          have heq : (fun x => iteratedFDeriv ℝ d (fun M => fderiv ℝ (fun M' => Φ M' x) M) M₀) =
              fun x => continuousMultilinearCurryRightEquiv' ℝ d H E
                (iteratedFDeriv ℝ (d + 1) (fun M => Φ M x) M₀) := by
            funext x; rw [iteratedFDeriv_succ_eq_comp_right]; simp
          rw [heq]
          exact hInt.norm.mono'
            ((continuousMultilinearCurryRightEquiv' ℝ d H E).continuous.comp_aestronglyMeasurable
              hInt.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [LinearIsometryEquiv.norm_map]))).symm
    have h1 : iteratedFDeriv ℝ (d + 1) (fun M => ∫ x, Φ M x ∂μ) M₀ =
        (continuousMultilinearCurryRightEquiv' ℝ d H E).symm
          (iteratedFDeriv ℝ d (fun M => fderiv ℝ (fun M' => ∫ x, Φ M' x ∂μ) M) M₀) := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp
    rw [h1, show (fun M => fderiv ℝ (fun M' => ∫ x, Φ M' x ∂μ) M) =
      fun M => ∫ x, fderiv ℝ (fun M' => Φ M' x) M ∂μ from funext hfd, hih, hcurry]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp

theorem taylor_integral_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    f 1 = (∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹) • iteratedDeriv j f 0) +
      ((m.factorial : ℝ)⁻¹) • ∫ t in (0 : ℝ)..1, (1 - t) ^ m • iteratedDeriv (m + 1) f t := by
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, iteratedDeriv_zero, pow_zero, zero_add, iteratedDeriv_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (f' := deriv f) (a := (0 : ℝ)) (b := 1)
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
      ((hf.continuous_deriv (by simp)).intervalIntegrable 0 1)
    rw [hftc]
    abel
  | succ m ih =>
    let u : ℝ → ℝ := fun t => -((1 - t) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
    let u' : ℝ → ℝ := fun t => (1 - t) ^ m
    let v : ℝ → E := iteratedDeriv (m + 1) f
    let v' : ℝ → E := iteratedDeriv (m + 2) f
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := (h1.pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)
      have h3 := h2.neg
      refine h3.congr_deriv ?_
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      dsimp only [u']
      rw [Nat.add_sub_cancel]
      field_simp [hm1]
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
      have hcd : ContDiff ℝ ∞ v := by
        have hv_eq : v = fun s => iteratedFDeriv ℝ (m + 1) f s (fun _ => (1 : ℝ)) :=
          funext fun s => iteratedDeriv_eq_iteratedFDeriv
        rw [hv_eq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => ℝ) E (fun _ => (1 : ℝ))).contDiff.comp
          (hf.iteratedFDeriv_right (by simp))
      have hd : HasDerivAt v (deriv v t) t := (hcd.differentiable (by simp) t).hasDerivAt
      simpa only [v, v', iteratedDeriv_succ] using hd
    have huv : ∀ t : ℝ, HasDerivAt (fun s => u s • v s) (u' t • v t + u t • v' t) t := fun t => by
      have h := (hu t).smul (hv t)
      rwa [add_comm] at h
    have hint1 : IntervalIntegrable (fun t => u' t • v t) volume 0 1 := by
      have hc : Continuous (fun t => u' t • v t) :=
        ((continuous_const.sub continuous_id).pow m).smul (hf.continuous_iteratedDeriv (m + 1) (by simp))
      exact hc.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t => u t • v' t) volume 0 1 := by
      have hc : Continuous (fun t => u t • v' t) :=
        ((((continuous_const.sub continuous_id).pow (m + 1)).div_const _).neg).smul
          (hf.continuous_iteratedDeriv (m + 2) (by simp))
      exact hc.intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => huv t) (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hibp
    have hu1 : u 1 = 0 := by simp [u]
    have hu0 : u 0 = -(((m + 1 : ℕ) : ℝ)⁻¹) := by simp only [u, sub_zero, one_pow, one_div]
    have hibp' : ∫ t in (0 : ℝ)..1, (1 - t) ^ m • iteratedDeriv (m + 1) f t =
        (((m + 1 : ℕ) : ℝ)⁻¹) • iteratedDeriv (m + 1) f 0 +
        (((m + 1 : ℕ) : ℝ)⁻¹) • ∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1) • iteratedDeriv (m + 2) f t := by
      have h2eq : ∫ t in (0 : ℝ)..1, u t • v' t =
          -(((m + 1 : ℕ) : ℝ)⁻¹) • ∫ t in (0 : ℝ)..1, (1 - t) ^ (m + 1) • iteratedDeriv (m + 2) f t := by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [u, v']
        rw [smul_smul]
        congr 1
        ring
      rw [hu1, zero_smul, hu0, zero_sub, neg_smul, neg_neg, h2eq] at hibp
      have hsub := eq_sub_of_add_eq hibp
      rw [neg_smul, sub_neg_eq_add] at hsub
      exact hsub
    rw [ih, hibp', smul_add, smul_smul, smul_smul]
    have hfac : ((m.factorial : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ)⁻¹) = (((m + 1).factorial : ℝ)⁻¹) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    rw [hfac, Finset.sum_range_succ (n := m + 1)]
    abel

def euclidCmNorm {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (F : V → E) : ℝ :=
  ∑ d ∈ Finset.range (m + 1), ⨆ x : V, ‖iteratedFDeriv ℝ d F x‖

theorem euclidCmNorm_nonneg {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (F : V → E) :
    0 ≤ euclidCmNorm m F :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

theorem bddAbove_norm_iteratedFDeriv_of_compactSupport {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V → E} (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) (d : ℕ) :
    BddAbove (Set.range fun x : V => ‖iteratedFDeriv ℝ d F x‖) := by
  have hcs : HasCompactSupport (fun x : V => ‖iteratedFDeriv ℝ d F x‖) :=
    (hsupp.iteratedFDeriv d).norm
  have hcont : Continuous (fun x : V => ‖iteratedFDeriv ℝ d F x‖) :=
    (hF.continuous_iteratedFDeriv (m := d) (by simp)).norm
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hC x
  rwa [Real.norm_of_nonneg (norm_nonneg _)] at hx

def partY {ιX ιY E : Type*} [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (α : Fin j → ιY) (F : (ιX → ℝ) × (ιY → ℝ) → E) (x : ιX → ℝ) : E :=
  iteratedFDeriv ℝ j (fun y => F (x, y)) 0 (fun q => Pi.single (α q) (1 : ℝ))

def monoY {ιY : Type*} (j : ℕ) (α : Fin j → ιY) (y : ιY → ℝ) : ℝ :=
  ∏ q : Fin j, y (α q)

theorem contDiff_monoY {ιY : Type*} [Fintype ιY] (j : ℕ) (α : Fin j → ιY) :
    ContDiff ℝ ∞ (monoY j α) :=
  contDiff_prod fun q _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (α q)).contDiff

theorem iteratedFDeriv_zero_fun_eq {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) (x : V) :
    iteratedFDeriv ℝ d (fun _ : V => (0 : E)) x = 0 := by
  cases d with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro _
    simp
  | succ d =>
    exact congrFun (iteratedFDeriv_succ_const d (0 : E)) x

theorem iteratedFDeriv_clm_of_ge_two {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {i : ℕ} (hi : 2 ≤ i) (y : V) :
    iteratedFDeriv ℝ i L y = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have hfd : fderiv ℝ (L : V → W) = fun _ => L := funext fun _ => L.fderiv
  have h1 : iteratedFDeriv ℝ (j + 2) (L : V → W) y =
      (continuousMultilinearCurryRightEquiv' ℝ (j + 1) V W).symm
        (iteratedFDeriv ℝ (j + 1) (fderiv ℝ (L : V → W)) y) := by
    rw [iteratedFDeriv_succ_eq_comp_right]
    rfl
  rw [h1, hfd, iteratedFDeriv_succ_const, Pi.zero_apply]
  exact (continuousMultilinearCurryRightEquiv' ℝ (j + 1) V W).symm.map_zero

theorem norm_iteratedFDeriv_monoY_le {ιY : Type*} [Fintype ιY] :
    ∀ (k : ℕ) (α : Fin k → ιY) (d : ℕ), d ≤ k →
      ∃ C ≥ 0, ∀ y : ιY → ℝ, ‖iteratedFDeriv ℝ d (monoY k α) y‖ ≤ C * ‖y‖ ^ (k - d)
  | 0, α, d, hd => by
    have hd0 : d = 0 := Nat.le_zero.mp hd
    subst hd0
    refine ⟨1, zero_le_one, fun y => ?_⟩
    simp [monoY, norm_iteratedFDeriv_zero]
  | k + 1, α, d, hd => by
    let p0 : (ιY → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (α 0)
    have hsplit : monoY (k + 1) α = fun y => p0 y * monoY k (α ∘ Fin.succ) y := by
      funext y; simp [monoY, p0, Fin.prod_univ_succ]
    have h0 : ∀ y : ιY → ℝ, ‖iteratedFDeriv ℝ 0 p0 y‖ ≤ 1 * ‖y‖ := fun y => by
      rw [norm_iteratedFDeriv_zero, one_mul]
      exact norm_le_pi_norm y (α 0)
    have h1 : ∀ y : ιY → ℝ, ‖iteratedFDeriv ℝ 1 p0 y‖ ≤ 1 := fun y => by
      rw [norm_iteratedFDeriv_one, p0.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact norm_le_pi_norm v (α 0)
    have h2 : ∀ (i : ℕ) (hi : 2 ≤ i) (y : ιY → ℝ), ‖iteratedFDeriv ℝ i p0 y‖ = 0 := fun i hi y => by
      rw [iteratedFDeriv_clm_of_ge_two p0 hi y, norm_zero]
    have hih : ∀ i : ℕ, d - i ≤ k → ∃ C ≥ 0, ∀ y : ιY → ℝ,
        ‖iteratedFDeriv ℝ (d - i) (monoY k (α ∘ Fin.succ)) y‖ ≤ C * ‖y‖ ^ (k - (d - i)) :=
      fun i hi => norm_iteratedFDeriv_monoY_le k (α ∘ Fin.succ) (d - i) hi
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨C₀, hC₀, hbd₀⟩ := hih 0 (Nat.zero_le k)
      refine ⟨C₀, hC₀, fun y => ?_⟩
      rw [hsplit, norm_iteratedFDeriv_zero, norm_mul, Nat.sub_zero, pow_succ']
      have hy0 : ‖p0 y‖ ≤ ‖y‖ := norm_le_pi_norm y (α 0)
      have hrest := hbd₀ y
      rw [norm_iteratedFDeriv_zero, Nat.sub_zero] at hrest
      calc ‖p0 y‖ * ‖monoY k (α ∘ Fin.succ) y‖
          ≤ ‖y‖ * (C₀ * ‖y‖ ^ k) := mul_le_mul hy0 hrest (norm_nonneg _) (norm_nonneg _)
        _ = C₀ * (‖y‖ * ‖y‖ ^ k) := by ring
    · obtain ⟨C₁, hC₁, hbd₁⟩ := hih 1 (by omega)
      by_cases hdk : d ≤ k
      · obtain ⟨C₀, hC₀, hbd₀⟩ := hih 0 hdk
        refine ⟨C₀ + (d : ℝ) * C₁, by positivity, fun y => ?_⟩
        rw [hsplit]
        refine (norm_iteratedFDeriv_mul_le p0.contDiff (contDiff_monoY k (α ∘ Fin.succ)) y (by simp)).trans ?_
        have hsum_le :
            ∑ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i p0 y‖ *
                ‖iteratedFDeriv ℝ (d - i) (monoY k (α ∘ Fin.succ)) y‖ ≤
            (d.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 p0 y‖ * ‖iteratedFDeriv ℝ d (monoY k (α ∘ Fin.succ)) y‖ +
            (d.choose 1 : ℝ) * ‖iteratedFDeriv ℝ 1 p0 y‖ * ‖iteratedFDeriv ℝ (d - 1) (monoY k (α ∘ Fin.succ)) y‖ := by
          have hsub : {0, 1} ⊆ Finset.range (d + 1) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), Nat.sub_zero]
          · intro i _ hi
            have hi2 : 2 ≤ i := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              omega
            rw [h2 i hi2 y, mul_zero, zero_mul]
        refine hsum_le.trans ?_
        have ht0 : (d.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 p0 y‖ *
            ‖iteratedFDeriv ℝ d (monoY k (α ∘ Fin.succ)) y‖ ≤ C₀ * ‖y‖ ^ (k + 1 - d) := by
          have hexp : 1 + (k - d) = k + 1 - d := by omega
          calc (d.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 p0 y‖ *
                ‖iteratedFDeriv ℝ d (monoY k (α ∘ Fin.succ)) y‖
              = ‖iteratedFDeriv ℝ 0 p0 y‖ * ‖iteratedFDeriv ℝ d (monoY k (α ∘ Fin.succ)) y‖ := by simp
            _ ≤ (1 * ‖y‖) * (C₀ * ‖y‖ ^ (k - d)) :=
                mul_le_mul (h0 y) (hbd₀ y) (norm_nonneg _) (by positivity)
            _ = C₀ * (‖y‖ ^ 1 * ‖y‖ ^ (k - d)) := by ring
            _ = C₀ * ‖y‖ ^ (k + 1 - d) := by rw [← pow_add, hexp]
        have ht1 : (d.choose 1 : ℝ) * ‖iteratedFDeriv ℝ 1 p0 y‖ *
            ‖iteratedFDeriv ℝ (d - 1) (monoY k (α ∘ Fin.succ)) y‖ ≤
            ((d : ℝ) * C₁) * ‖y‖ ^ (k + 1 - d) := by
          have hexp : k - (d - 1) = k + 1 - d := by omega
          calc (d.choose 1 : ℝ) * ‖iteratedFDeriv ℝ 1 p0 y‖ *
                ‖iteratedFDeriv ℝ (d - 1) (monoY k (α ∘ Fin.succ)) y‖
              ≤ (d : ℝ) * 1 * (C₁ * ‖y‖ ^ (k - (d - 1))) := by
                rw [Nat.choose_one_right]
                exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 y) (Nat.cast_nonneg d))
                  (hbd₁ y) (norm_nonneg _) (by positivity)
            _ = ((d : ℝ) * C₁) * ‖y‖ ^ (k + 1 - d) := by rw [hexp]; ring
        linarith
      · have hdeq : d = k + 1 := by omega
        subst hdeq
        refine ⟨((k + 1 : ℕ) : ℝ) * C₁, by positivity, fun y => ?_⟩
        rw [hsplit]
        refine (norm_iteratedFDeriv_mul_le p0.contDiff (contDiff_monoY k (α ∘ Fin.succ)) y (by simp)).trans ?_
        have h0' : ‖iteratedFDeriv ℝ (k + 1) (monoY k (α ∘ Fin.succ)) y‖ = 0 := by
          have hdeg : ∀ (m : ℕ) (γ : Fin m → ιY) (r : ℕ), m < r →
              ∀ z : ιY → ℝ, iteratedFDeriv ℝ r (monoY m γ) z = 0 := by
            intro m
            induction m with
            | zero =>
              intro γ r hr z
              obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
              have hc : monoY 0 γ = fun _ => (1 : ℝ) := by funext _; simp [monoY]
              simp [hc, iteratedFDeriv_succ_const]
            | succ m ih =>
              intro γ r hr z
              let q0 : (ιY → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (γ 0)
              have hsp : monoY (m + 1) γ = fun w => q0 w * monoY m (γ ∘ Fin.succ) w := by
                funext w; simp [monoY, q0, Fin.prod_univ_succ]
              rw [hsp, ← norm_eq_zero]
              refine le_antisymm ?_ (norm_nonneg _)
              refine (norm_iteratedFDeriv_mul_le q0.contDiff (contDiff_monoY m (γ ∘ Fin.succ)) z (by simp)).trans ?_
              refine Finset.sum_nonpos fun i _ => ?_
              by_cases hi2 : 2 ≤ i
              · rw [iteratedFDeriv_clm_of_ge_two q0 hi2 z, norm_zero, mul_zero, zero_mul]
              · have hlt : m < r - i := by omega
                rw [ih (γ ∘ Fin.succ) (r - i) hlt z, norm_zero, mul_zero]
          rw [hdeg k (α ∘ Fin.succ) (k + 1) (Nat.lt_succ_self k) y, norm_zero]
        have hsub : {1} ⊆ Finset.range (k + 1 + 1) := by
          intro i hi
          rw [Finset.mem_singleton.mp hi]
          exact Finset.mem_range.mpr (by omega)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_singleton, Nat.choose_one_right, Nat.sub_self, pow_zero, mul_one]
          have hbd := hbd₁ y
          simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at hbd
          calc ((k + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 p0 y‖ *
                ‖iteratedFDeriv ℝ k (monoY k (α ∘ Fin.succ)) y‖
              ≤ ((k + 1 : ℕ) : ℝ) * 1 * C₁ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (h1 y) (Nat.cast_nonneg _)) hbd (norm_nonneg _) (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) * C₁ := by ring
        · intro i _ hi
          have hne1 : i ≠ 1 := by simpa using hi
          by_cases hi0 : i = 0
          · subst hi0; rw [Nat.sub_zero, h0', mul_zero]
          · have hi2 : 2 ≤ i := by omega
            rw [h2 i hi2 y, mul_zero, zero_mul]

theorem multilinear_expand_pi {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => (ι → ℝ)) E) (y : ι → ℝ) :
    L (fun _ => y) = ∑ α : Fin j → ι, monoY j α y • L (fun q => Pi.single (α q) (1 : ℝ)) := by
  have hy : y = ∑ i : ι, y i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hgen : ∀ (m : ℕ) (hm : m ≤ j) (v : Fin j → (ι → ℝ)),
      L (fun q => if q.val < m then y else v q) =
        ∑ α : Fin m → ι, (∏ q : Fin m, y (α q)) •
          L (fun q => if hq : q.val < m then Pi.single (α ⟨q.val, hq⟩) (1 : ℝ) else v q) := by
    intro m
    induction m with
    | zero =>
      intro _ v
      rw [Fintype.sum_unique]
      simp
    | succ m ih =>
      intro hm v
      have hupd : (fun q : Fin j => if q.val < m + 1 then y else v q) =
          Function.update (fun q : Fin j => if q.val < m then y else v q) ⟨m, hm⟩ y := by
        funext q
        by_cases hqm : q = ⟨m, hm⟩
        · subst hqm; simp
        · rw [Function.update_of_ne hqm]
          have hne : q.val ≠ m := fun e => hqm (Fin.ext e)
          by_cases hlt : q.val < m
          · have hlt1 : q.val < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1]
          · have hlt1 : ¬ q.val < m + 1 := by omega
            simp [hlt, hlt1]
      have hlin : L (Function.update (fun q : Fin j => if q.val < m then y else v q) ⟨m, hm⟩ y) =
          ∑ i : ι, y i • L (Function.update (fun q : Fin j => if q.val < m then y else v q) ⟨m, hm⟩
            (Pi.single i (1 : ℝ))) := by
        let w : Fin j → (ι → ℝ) := fun q => if q.val < m then y else v q
        change L (Function.update w ⟨m, hm⟩ y) = ∑ i : ι, y i • L (Function.update w ⟨m, hm⟩ (Pi.single i (1 : ℝ)))
        rw [show Function.update w ⟨m, hm⟩ y =
            Function.update w ⟨m, hm⟩ (∑ i : ι, y i • (Pi.single i (1 : ℝ) : ι → ℝ)) by rw [← hy]]
        change L.toMultilinearMap (Function.update w ⟨m, hm⟩ (∑ i : ι, y i • (Pi.single i (1 : ℝ) : ι → ℝ))) = _
        rw [L.toMultilinearMap.map_update_sum]
        exact Finset.sum_congr rfl fun i _ => L.map_update_smul w ⟨m, hm⟩ (y i) (Pi.single i (1 : ℝ))
      rw [hupd, hlin]
      have hstep : ∀ i : ι,
          L (Function.update (fun q : Fin j => if q.val < m then y else v q) ⟨m, hm⟩
            (Pi.single i (1 : ℝ))) =
          L (fun q : Fin j => if q.val < m then y else
            Function.update v ⟨m, hm⟩ (Pi.single i (1 : ℝ)) q) := fun i => by
        congr 1
        funext q
        by_cases hqm : q = ⟨m, hm⟩
        · subst hqm; simp
        · rw [Function.update_of_ne hqm, Function.update_of_ne hqm]
      simp_rw [hstep, ih (Nat.le_of_succ_le hm), Finset.smul_sum]
      rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => ι).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
      simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        smul_smul, mul_comm]
      congr 1
      congr 1
      funext q
      by_cases hqm : q = ⟨m, hm⟩
      · subst hqm; simp [Fin.snoc]
      · rw [Function.update_of_ne hqm]
        have hne : q.val ≠ m := fun e => hqm (Fin.ext e)
        by_cases hlt : q.val < m
        · have hlt1 : q.val < m + 1 := Nat.lt_succ_of_lt hlt
          have hcs : (⟨q.val, hlt1⟩ : Fin (m + 1)) = (⟨q.val, hlt⟩ : Fin m).castSucc := rfl
          simp only [hlt, hlt1, ↓reduceDIte, hcs, Fin.snoc_castSucc]
        · have hlt1 : ¬ q.val < m + 1 := by omega
          simp only [hlt, hlt1, ↓reduceDIte]
  have h := hgen j le_rfl (fun _ => 0)
  simp only [Fin.is_lt, ↓reduceIte, ↓reduceDIte] at h
  simpa [monoY] using h

theorem iteratedDeriv_line_eq_iteratedFDeriv {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → E} (hg : ContDiff ℝ ∞ g) (y : V) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => g (s • y)) t = iteratedFDeriv ℝ j g (t • y) (fun _ => y) := by
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y
  have hL : (fun s : ℝ => g (s • y)) = g ∘ L := by funext s; simp [L]
  rw [hL, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hg t (i := j) (by simp)]
  simp [L]

theorem hadamard_taylor_decomp {ιX ιY E : Type uDist}
    [Fintype ιX] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιY]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (m : ℕ) (χ : (ιY → ℝ) → ℝ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_one : ∀ y ∈ Metric.closedBall (0 : ιY → ℝ) (1 / 2), χ y = 1)
    (hχ_zero : ∀ y : ιY → ℝ, 1 ≤ ‖y‖ → χ y = 0)
    (T : ((ιX → ℝ) × (ιY → ℝ) → E) → ℂ)
    (hT_add : ∀ F G, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ G → HasCompactSupport G →
      T (F + G) = T F + T G)
    (hT_smul : ∀ (c : ℂ) F, ContDiff ℝ ∞ F → HasCompactSupport F → T (c • F) = c * T F)
    (hT_cont : ∀ K : Set ((ιX → ℝ) × (ιY → ℝ)), IsCompact K →
      ∃ C ≥ 0, ∀ F, ContDiff ℝ ∞ F → tsupport F ⊆ K → ‖T F‖ ≤ C * euclidCmNorm m F)
    (hT_supp : ∀ F, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∃ r > 0, ∀ x y, ‖y‖ < r → F (x, y) = 0) → T F = 0)
    (F : (ιX → ℝ) × (ιY → ℝ) → E) (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) :
    T F = ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ : ℂ) *
      ∑ α : Fin j → ιY, T (fun p => (χ p.2 * monoY j α p.2) • partY j α F p.1) := by
  let term : (j : ℕ) → (Fin j → ιY) → (ιX → ℝ) × (ιY → ℝ) → E :=
    fun j α p => (χ p.2 * monoY j α p.2) • partY j α F p.1
  have hpartY_cd : ∀ (j : ℕ) (α : Fin j → ιY), ContDiff ℝ ∞ (partY j α F) := fun j α => by
    let emb : (ιY → ℝ) →L[ℝ] (ιX → ℝ) × (ιY → ℝ) := ContinuousLinearMap.inr ℝ (ιX → ℝ) (ιY → ℝ)
    have hpeq : partY j α F = fun x =>
        iteratedFDeriv ℝ j F (x, 0) (fun q => emb (Pi.single (α q) (1 : ℝ))) := by
      funext x
      unfold partY
      let Fsh : (ιX → ℝ) × (ιY → ℝ) → E := fun p => F ((x, 0) + p)
      have hcomp : (fun y => F (x, y)) = Fsh ∘ emb := by
        funext y; simp [Fsh, emb]
      have hFsh : ContDiff ℝ ∞ Fsh := hF_cd.comp (contDiff_const.add contDiff_id)
      rw [hcomp, emb.iteratedFDeriv_comp_right hFsh 0 (i := j) (by simp)]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
      have hshift : iteratedFDeriv ℝ j Fsh 0 = iteratedFDeriv ℝ j F (x, 0) := by
        simpa [Fsh] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) j (x, 0) (0 : (ιX → ℝ) × (ιY → ℝ))
      rw [hshift]
    rw [hpeq]
    let eval : ContinuousMultilinearMap ℝ (fun _ : Fin j => (ιX → ℝ) × (ιY → ℝ)) E →L[ℝ] E :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => (ιX → ℝ) × (ιY → ℝ)) E
        (fun q => emb (Pi.single (α q) (1 : ℝ)))
    exact eval.contDiff.comp ((hF_cd.iteratedFDeriv_right (by simp)).comp (contDiff_id.prodMk contDiff_const))
  have hpartY_supp : ∀ (j : ℕ) (α : Fin j → ιY), HasCompactSupport (partY j α F) := fun j α => by
    let KX : Set (ιX → ℝ) := Prod.fst '' tsupport F
    have hKX : IsCompact KX := hF_supp.image continuous_fst
    refine HasCompactSupport.of_support_subset_isCompact hKX fun x hx => ?_
    by_contra hnot
    have hopen : IsOpen (tsupport F)ᶜ := isClosed_tsupport F |>.isOpen_compl
    have hev : (fun y => F (x, y)) =ᶠ[𝓝 (0 : ιY → ℝ)] fun _ => (0 : E) := by
      have hmem : (x, (0 : ιY → ℝ)) ∈ (tsupport F)ᶜ := fun hm => hnot ⟨(x, 0), hm, rfl⟩
      filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmem] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : iteratedFDeriv ℝ j (fun y => F (x, y)) 0 = 0 := by
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun_eq]
    exact hx (by unfold partY; rw [h0]; rfl)
  have hterm_cd : ∀ (j : ℕ) (α : Fin j → ιY), ContDiff ℝ ∞ (term j α) := fun j α =>
    ((hχ_cd.comp contDiff_snd).mul ((contDiff_monoY j α).comp contDiff_snd)).smul
      ((hpartY_cd j α).comp contDiff_fst)
  have hterm_supp : ∀ (j : ℕ) (α : Fin j → ιY), HasCompactSupport (term j α) := fun j α => by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hpartY_supp j α).prod hχ_supp) fun p hp => ?_
    have h1 : χ p.2 ≠ 0 := fun h0 => hp (by simp [term, h0])
    have h2 : partY j α F p.1 ≠ 0 := fun h0 => hp (by simp [term, h0])
    exact ⟨subset_tsupport _ h2, subset_tsupport _ h1⟩
  let P : (ιX → ℝ) × (ιY → ℝ) → E := fun p =>
    ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹) • ∑ α : Fin j → ιY, term j α p
  have hP_eq : P = ∑ j ∈ Finset.range (m + 1),
      (((j.factorial : ℝ)⁻¹ : ℂ) • ∑ α : Fin j → ιY, term j α) := by
    funext p
    simp only [P, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ((j.factorial : ℝ)⁻¹ : ℂ) = (((j.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, ofReal_smul_eq]
  have hP_cd : ContDiff ℝ ∞ P :=
    ContDiff.sum fun j _ =>
      (contDiff_const (c := ((j.factorial : ℝ)⁻¹ : ℝ))).smul (ContDiff.sum fun α _ => hterm_cd j α)
  have hP_supp : HasCompactSupport P := by
    rw [hP_eq]
    refine HasCompactSupport.finset_sum fun j _ =>
      (HasCompactSupport.finset_sum fun α _ => hterm_supp j α).smul_left
  let R : (ιX → ℝ) × (ιY → ℝ) → E := F - P
  have hR_cd : ContDiff ℝ ∞ R := hF_cd.sub hP_cd
  have hR_supp : HasCompactSupport R := hF_supp.sub hP_supp
  have hTR : T R = 0 := by
    let emb : (ιY → ℝ) →L[ℝ] (ιX → ℝ) × (ιY → ℝ) := ContinuousLinearMap.inr ℝ (ιX → ℝ) (ιY → ℝ)
    let G : (Fin (m + 1) → ιY) → (ιX → ℝ) × (ιY → ℝ) → E := fun α p =>
      ((m.factorial : ℝ)⁻¹) • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) F (p.1, t • p.2)
          (fun q => emb (Pi.single (α q) (1 : ℝ)))
    have hR_near : ∀ p : (ιX → ℝ) × (ιY → ℝ), ‖p.2‖ ≤ 1 / 2 →
        R p = ∑ α : Fin (m + 1) → ιY, monoY (m + 1) α p.2 • G α p := by
      intro p hp
      have hχ1 : χ p.2 = 1 := hχ_one p.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)
      have hFy_cd : ContDiff ℝ ∞ (fun y : ιY → ℝ => F (p.1, y)) :=
        hF_cd.comp (contDiff_const.prodMk contDiff_id)
      have hline : ContDiff ℝ ∞ (fun s : ℝ => F (p.1, s • p.2)) :=
        hFy_cd.comp (contDiff_id.smul contDiff_const)
      have htay := taylor_integral_remainder hline m
      have hF1 : F p = F (p.1, (1 : ℝ) • p.2) := by simp
      have hsum_eq : ∑ j ∈ Finset.range (m + 1),
          ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (fun s : ℝ => F (p.1, s • p.2)) 0 = P p := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [iteratedDeriv_line_eq_iteratedFDeriv hFy_cd p.2 j 0,
          zero_smul, multilinear_expand_pi]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [term, hχ1, partY]
      have hrem_eq : ((m.factorial : ℝ)⁻¹) • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ m • iteratedDeriv (m + 1) (fun s : ℝ => F (p.1, s • p.2)) t =
          ∑ α : Fin (m + 1) → ιY, monoY (m + 1) α p.2 • G α p := by
        have hint_eq : ∀ t : ℝ, (1 - t) ^ m • iteratedDeriv (m + 1) (fun s : ℝ => F (p.1, s • p.2)) t =
            ∑ α : Fin (m + 1) → ιY, monoY (m + 1) α p.2 •
              ((1 - t) ^ m • iteratedFDeriv ℝ (m + 1) F (p.1, t • p.2)
                (fun q => emb (Pi.single (α q) (1 : ℝ)))) := fun t => by
          rw [iteratedDeriv_line_eq_iteratedFDeriv hFy_cd p.2 (m + 1) t,
            multilinear_expand_pi, Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [smul_comm]
          congr 2
          let Fsh : (ιX → ℝ) × (ιY → ℝ) → E := fun q => F ((p.1, 0) + q)
          have hcomp : (fun y => F (p.1, y)) = Fsh ∘ emb := by
            funext y; simp [Fsh, emb]
          have hFsh : ContDiff ℝ ∞ Fsh := hF_cd.comp (contDiff_const.add contDiff_id)
          rw [hcomp, emb.iteratedFDeriv_comp_right hFsh (t • p.2) (i := m + 1) (by simp)]
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          have hshift : iteratedFDeriv ℝ (m + 1) Fsh (emb (t • p.2)) =
              iteratedFDeriv ℝ (m + 1) F (p.1, t • p.2) := by
            simpa [Fsh, emb] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) (m + 1) (p.1, 0) (emb (t • p.2))
          rw [hshift]
        simp_rw [hint_eq]
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [intervalIntegral.integral_smul, smul_comm]
        · intro α _
          have hc : Continuous fun t : ℝ => monoY (m + 1) α p.2 •
              ((1 - t) ^ m • iteratedFDeriv ℝ (m + 1) F (p.1, t • p.2)
                (fun q => emb (Pi.single (α q) (1 : ℝ)))) := by
            let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => (ιX → ℝ) × (ιY → ℝ)) E →L[ℝ] E :=
              ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => (ιX → ℝ) × (ιY → ℝ)) E
                (fun q => emb (Pi.single (α q) (1 : ℝ)))
            exact continuous_const.smul (((continuous_const.sub continuous_id).pow m).smul
              (ev.continuous.comp ((hF_cd.continuous_iteratedFDeriv (m := m + 1) (by simp)).comp
                (continuous_const.prodMk (continuous_id.smul continuous_const)))))
          exact hc.intervalIntegrable 0 1
      change F p - P p = _
      rw [hF1, htay, hsum_eq, hrem_eq, add_sub_cancel_left]
    have hG_cd : ∀ α : Fin (m + 1) → ιY, ContDiff ℝ ∞ (G α) := fun α => by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => (ιX → ℝ) × (ιY → ℝ)) E →L[ℝ] E :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => (ιX → ℝ) × (ιY → ℝ)) E
          (fun q => emb (Pi.single (α q) (1 : ℝ)))
      let Φ : ((ιX → ℝ) × (ιY → ℝ)) → ℝ → E := fun p t =>
        (1 - t) ^ m • ev (iteratedFDeriv ℝ (m + 1) F (p.1, t • p.2))
      have hG_int : G α = fun p => ((m.factorial : ℝ)⁻¹) • ∫ t in Set.Ioc (0 : ℝ) 1, Φ p t := by
        funext p
        dsimp only [G, Φ, ev]
        rw [intervalIntegral.integral_of_le zero_le_one]
        rfl
      rw [hG_int]
      have hΦ_joint : ContDiff ℝ ∞ (fun q : ((ιX → ℝ) × (ιY → ℝ)) × ℝ => Φ q.1 q.2) :=
        (((contDiff_const.sub contDiff_snd).pow m).smul
          (ev.contDiff.comp ((hF_cd.iteratedFDeriv_right (by simp)).comp
            ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))))))
      have hB : ParamBound (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ Φ := by
        intro d
        have hder_cont : Continuous (fun q : ((ιX → ℝ) × (ιY → ℝ)) × ℝ =>
            iteratedFDeriv ℝ d (fun p => Φ p q.2) q.1) := by
          have heq : (fun q : ((ιX → ℝ) × (ιY → ℝ)) × ℝ =>
              iteratedFDeriv ℝ d (fun p => Φ p q.2) q.1) =
              fun q => (iteratedFDeriv ℝ d (fun w : ((ιX → ℝ) × (ιY → ℝ)) × ℝ => Φ w.1 w.2) q).compContinuousLinearMap
                (fun _ => ContinuousLinearMap.inl ℝ ((ιX → ℝ) × (ιY → ℝ)) ℝ) := by
            funext q
            let Φsh : ((ιX → ℝ) × (ιY → ℝ)) × ℝ → E := fun w => Φ w.1 (q.2 + w.2)
            have hcomp : (fun p => Φ p q.2) =
                Φsh ∘ ContinuousLinearMap.inl ℝ ((ιX → ℝ) × (ιY → ℝ)) ℝ := by
              funext p; simp [Φsh]
            have hΦsh : ContDiff ℝ ∞ Φsh :=
              hΦ_joint.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
            rw [hcomp, (ContinuousLinearMap.inl ℝ ((ιX → ℝ) × (ιY → ℝ)) ℝ).iteratedFDeriv_comp_right hΦsh q.1 (i := d) (by simp)]
            congr 1
            have hsh := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
              (f := fun w : ((ιX → ℝ) × (ιY → ℝ)) × ℝ => Φ w.1 w.2) d (0, q.2) (q.1, 0)
            simpa [Φsh] using hsh
          rw [heq]
          let compL : ContinuousMultilinearMap ℝ (fun _ : Fin d => ((ιX → ℝ) × (ιY → ℝ)) × ℝ) E →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin d => (ιX → ℝ) × (ιY → ℝ)) E :=
            { toFun := fun L => L.compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ _ _)
              map_add' := fun _ _ => by ext; simp
              map_smul' := fun _ _ => by ext; simp
              cont := (ContinuousMultilinearMap.compContinuousLinearMapL
                (fun _ : Fin d => ContinuousLinearMap.inl ℝ ((ιX → ℝ) × (ιY → ℝ)) ℝ)).continuous }
          exact compL.continuous.comp (hΦ_joint.continuous_iteratedFDeriv (m := d) (by simp))
        refine ⟨fun M _ => (hder_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
          fun M₀ _ => ?_⟩
        obtain ⟨C, hC⟩ := ((isCompact_closedBall M₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
          hder_cont.continuousOn
        refine ⟨1, zero_lt_one, fun _ => max C 0,
          integrableOn_const (C := max C 0) (hs := by simp) (hC := by simp),
          (ae_restrict_mem measurableSet_Ioc).mono fun t ht M hM => ?_⟩
        exact (hC (M, t) ⟨Metric.ball_subset_closedBall hM, Set.Ioc_subset_Icc_self ht⟩).trans (le_max_left C 0)
      exact contDiff_const.smul (contDiffOn_univ.mp (contDiffOn_paramIntegral isOpen_univ
        (fun t => (hΦ_joint.comp (contDiff_id.prodMk contDiff_const)).contDiffOn) hB))
    let K : Set ((ιX → ℝ) × (ιY → ℝ)) := tsupport R
    have hK : IsCompact K := hR_supp
    obtain ⟨C_T, hC_T, hT_bd⟩ := hT_cont K hK
    have hG_bd : ∃ M_G ≥ 0, ∀ (α : Fin (m + 1) → ιY) (d : ℕ), d ≤ m → ∀ p ∈ K,
        ‖iteratedFDeriv ℝ d (G α) p‖ ≤ M_G := by
      have hα : ∀ α : Fin (m + 1) → ιY, ∀ d : ℕ, ∃ C ≥ 0, ∀ p ∈ K,
          ‖iteratedFDeriv ℝ d (G α) p‖ ≤ C := fun α d => by
        obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
          ((hG_cd α).continuous_iteratedFDeriv (m := d) (by simp)).continuousOn
        exact ⟨max C 0, le_max_right _ _, fun p hp => (hC p hp).trans (le_max_left _ _)⟩
      choose C hC_nn hC_bd using hα
      refine ⟨∑ α : Fin (m + 1) → ιY, ∑ d ∈ Finset.range (m + 1), C α d,
        Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun d _ => hC_nn α d,
        fun α d hd p hp => (hC_bd α d p hp).trans ?_⟩
      refine (Finset.single_le_sum (f := fun d => C α d) (fun d' _ => hC_nn α d')
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans ?_
      exact Finset.single_le_sum (f := fun α' => ∑ d' ∈ Finset.range (m + 1), C α' d')
        (fun α' _ => Finset.sum_nonneg fun d' _ => hC_nn α' d') (Finset.mem_univ α)
    obtain ⟨M_G, hM_G, hMG_bd⟩ := hG_bd
    have hmono_bd : ∃ M_m ≥ 0, ∀ (α : Fin (m + 1) → ιY) (d : ℕ), d ≤ m → ∀ y : ιY → ℝ,
        ‖iteratedFDeriv ℝ d (monoY (m + 1) α) y‖ ≤ M_m * ‖y‖ ^ (m + 1 - d) := by
      have h1 : ∀ (α : Fin (m + 1) → ιY) (d : Fin (m + 1)),
          ∃ C ≥ 0, ∀ y : ιY → ℝ, ‖iteratedFDeriv ℝ d.val (monoY (m + 1) α) y‖ ≤ C * ‖y‖ ^ (m + 1 - d.val) :=
        fun α d => norm_iteratedFDeriv_monoY_le (m + 1) α d.val (Nat.le_of_lt d.isLt)
      choose C hC_nn hC_bd using h1
      refine ⟨∑ α : Fin (m + 1) → ιY, ∑ d : Fin (m + 1), C α d,
        Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun d _ => hC_nn α d,
        fun α d hd y => (hC_bd α ⟨d, Nat.lt_succ_of_le hd⟩ y).trans ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg y) _)
      refine (Finset.single_le_sum (f := fun d' : Fin (m + 1) => C α d') (fun d' _ => hC_nn α d')
        (Finset.mem_univ _)).trans ?_
      exact Finset.single_le_sum (f := fun α' => ∑ d' : Fin (m + 1), C α' d')
        (fun α' _ => Finset.sum_nonneg fun d' _ => hC_nn α' d') (Finset.mem_univ α)
    obtain ⟨M_m, hM_m, hMm_bd⟩ := hmono_bd
    have hχ_bd : ∃ M_χ ≥ 0, ∀ (d : ℕ), d ≤ m → ∀ y : ιY → ℝ, ‖iteratedFDeriv ℝ d χ y‖ ≤ M_χ := by
      have h1 : ∀ d : ℕ, ∃ C ≥ 0, ∀ y : ιY → ℝ, ‖iteratedFDeriv ℝ d χ y‖ ≤ C := fun d => by
        obtain ⟨C, hC⟩ := ((hχ_cd.continuous_iteratedFDeriv (m := d) (by simp)).norm).bounded_above_of_compact_support
          ((hχ_supp.iteratedFDeriv d).norm)
        refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
        have hy := hC y
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hy
        exact hy.trans (le_max_left _ _)
      choose C hC_nn hC_bd using h1
      refine ⟨∑ d ∈ Finset.range (m + 1), C d, Finset.sum_nonneg fun d _ => hC_nn d, fun d hd y => ?_⟩
      exact (hC_bd d y).trans (Finset.single_le_sum (f := C) (fun d' _ => hC_nn d')
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))
    obtain ⟨M_χ, hM_χ, hMχ_bd⟩ := hχ_bd
    have hR_deriv : ∃ C_R ≥ 0, ∀ (d : ℕ), d ≤ m → ∀ p : (ιX → ℝ) × (ιY → ℝ), ‖p.2‖ < 1 / 2 →
        ‖iteratedFDeriv ℝ d R p‖ ≤ C_R * ‖p.2‖ ^ (m + 1 - d) := by
      let Nα : ℝ := Fintype.card (Fin (m + 1) → ιY)
      let B : ℝ := (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * M_m * M_G
      refine ⟨Nα * B + 1, by positivity, fun d hd p hp => ?_⟩
      by_cases hpK : p ∈ K
      · have hev : R =ᶠ[𝓝 p] fun q => ∑ α : Fin (m + 1) → ιY, monoY (m + 1) α q.2 • G α q := by
          filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hp]
            with q hq
          exact hR_near q hq.le
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]
        have hsum_fd : iteratedFDeriv ℝ d (fun q : (ιX → ℝ) × (ιY → ℝ) =>
            ∑ α : Fin (m + 1) → ιY, monoY (m + 1) α q.2 • G α q) p =
            ∑ α : Fin (m + 1) → ιY,
              iteratedFDeriv ℝ d (fun q : (ιX → ℝ) × (ιY → ℝ) => monoY (m + 1) α q.2 • G α q) p := by
          have hfn : (fun q : (ιX → ℝ) × (ιY → ℝ) =>
              ∑ α : Fin (m + 1) → ιY, monoY (m + 1) α q.2 • G α q) =
              ∑ α : Fin (m + 1) → ιY, fun q => monoY (m + 1) α q.2 • G α q := by
            funext q; simp [Finset.sum_apply]
          rw [hfn]
          exact iteratedFDeriv_sum_apply fun α _ =>
            (((contDiff_monoY (m + 1) α).comp contDiff_snd).smul (hG_cd α)).contDiffAt.of_le (by simp)
        rw [hsum_fd]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ α : Fin (m + 1) → ιY,
            ‖iteratedFDeriv ℝ d (fun q : (ιX → ℝ) × (ιY → ℝ) => monoY (m + 1) α q.2 • G α q) p‖ ≤
            B * ‖p.2‖ ^ (m + 1 - d) := fun α => by
          refine (norm_iteratedFDeriv_smul_le ((contDiff_monoY (m + 1) α).comp contDiff_snd)
            (hG_cd α) p (by simp)).trans ?_
          have hle1 : ∀ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q : (ιX → ℝ) × (ιY → ℝ) => monoY (m + 1) α q.2) p‖ *
                ‖iteratedFDeriv ℝ (d - i) (G α) p‖ ≤
              (m.choose i : ℝ) * M_m * M_G * ‖p.2‖ ^ (m + 1 - d) := fun i hi => by
            have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hsnd : ‖iteratedFDeriv ℝ i (fun q : (ιX → ℝ) × (ιY → ℝ) => monoY (m + 1) α q.2) p‖ ≤
                ‖iteratedFDeriv ℝ i (monoY (m + 1) α) p.2‖ := by
              have hc : (fun q : (ιX → ℝ) × (ιY → ℝ) => monoY (m + 1) α q.2) =
                  monoY (m + 1) α ∘ ContinuousLinearMap.snd ℝ (ιX → ℝ) (ιY → ℝ) := rfl
              rw [hc, (ContinuousLinearMap.snd ℝ (ιX → ℝ) (ιY → ℝ)).iteratedFDeriv_comp_right
                (contDiff_monoY (m + 1) α) p (i := i) (by simp)]
              refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
              have hprod : ∏ q : Fin i, ‖(ContinuousLinearMap.snd ℝ (ιX → ℝ) (ιY → ℝ)) (v q)‖ ≤
                  ∏ q : Fin i, ‖v q‖ := by
                gcongr with q
                exact norm_snd_le (v q)
              exact (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ i (monoY (m + 1) α) p.2)
                (fun q => (ContinuousLinearMap.snd ℝ (ιX → ℝ) (ιY → ℝ)) (v q))).trans
                (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
            have hpow : ‖p.2‖ ^ (m + 1 - i) ≤ ‖p.2‖ ^ (m + 1 - d) :=
              pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by omega)
            have hch : (d.choose i : ℝ) ≤ (m.choose i : ℝ) :=
              Nat.cast_le.mpr (Nat.choose_le_choose i hd)
            calc (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q : (ιX → ℝ) × (ιY → ℝ) => monoY (m + 1) α q.2) p‖ *
                  ‖iteratedFDeriv ℝ (d - i) (G α) p‖
                ≤ (m.choose i : ℝ) * (M_m * ‖p.2‖ ^ (m + 1 - i)) * M_G :=
                  mul_le_mul (mul_le_mul hch (hsnd.trans (hMm_bd α i (hid.trans hd) p.2)) (norm_nonneg _) (Nat.cast_nonneg _))
                    (hMG_bd α (d - i) (by omega) p hpK) (norm_nonneg _) (by positivity)
              _ ≤ (m.choose i : ℝ) * (M_m * ‖p.2‖ ^ (m + 1 - d)) * M_G :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow hM_m) (Nat.cast_nonneg _)) hM_G
              _ = (m.choose i : ℝ) * M_m * M_G * ‖p.2‖ ^ (m + 1 - d) := by ring
          refine (Finset.sum_le_sum hle1).trans ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hM_m) hM_G) (pow_nonneg (norm_nonneg _) _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hd))
            fun _ _ _ => Nat.cast_nonneg _
        refine (Finset.sum_le_sum fun α _ => hterm α).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : Nα * (B * ‖p.2‖ ^ (m + 1 - d)) = Nα * B * ‖p.2‖ ^ (m + 1 - d) := by ring
        rw [this]
        nlinarith [pow_nonneg (norm_nonneg p.2) (m + 1 - d)]
      · have hopen : IsOpen Kᶜ := isClosed_tsupport R |>.isOpen_compl
        have hev : R =ᶠ[𝓝 p] fun _ => (0 : E) := by
          filter_upwards [hopen.mem_nhds hpK] with q hq
          exact image_eq_zero_of_notMem_tsupport hq
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero_fun_eq, norm_zero]
        positivity
    obtain ⟨C_R, hC_R, hCR_bd⟩ := hR_deriv
    have hnorm_zero : ∀ ε > 0, ‖T R‖ ≤ ε := by
      intro ε hε
      let C_tot : ℝ := C_T * ∑ d ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * M_χ * C_R
      have hC_tot : 0 ≤ C_tot := by
        dsimp only [C_tot]
        exact mul_nonneg hC_T (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => by positivity)
      let δ : ℝ := min (1 / 4) (ε / (C_tot + 1))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_lt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      let χδ : (ιX → ℝ) × (ιY → ℝ) → ℝ := fun p => χ (δ⁻¹ • p.2)
      let R₁ : (ιX → ℝ) × (ιY → ℝ) → E := fun p => χδ p • R p
      let R₂ : (ιX → ℝ) × (ιY → ℝ) → E := fun p => (1 - χδ p) • R p
      have hχδ_cd : ContDiff ℝ ∞ χδ :=
        hχ_cd.comp ((contDiff_const (c := δ⁻¹)).smul contDiff_snd)
      have hR₁_cd : ContDiff ℝ ∞ R₁ := hχδ_cd.smul hR_cd
      have hR₂_cd : ContDiff ℝ ∞ R₂ := (contDiff_const.sub hχδ_cd).smul hR_cd
      have hR₁_sub : tsupport R₁ ⊆ K :=
        closure_minimal (fun p hp => subset_tsupport R (fun h0 => hp (by simp [R₁, h0]))) (isClosed_tsupport R)
      have hR₁_supp : HasCompactSupport R₁ :=
        HasCompactSupport.of_support_subset_isCompact hK (subset_tsupport R₁ |>.trans hR₁_sub)
      have hR₂_supp : HasCompactSupport R₂ :=
        HasCompactSupport.of_support_subset_isCompact hK fun p hp =>
          subset_tsupport R (fun h0 => hp (by simp [R₂, h0]))
      have hR_split : R = R₁ + R₂ := by
        funext p; dsimp only [R₁, R₂, Pi.add_apply]; rw [← add_smul]; simp
      have hTR₂ : T R₂ = 0 := by
        refine hT_supp R₂ hR₂_cd hR₂_supp ⟨δ / 2, by positivity, fun x y hy => ?_⟩
        have hmem : δ⁻¹ • y ∈ Metric.closedBall (0 : ιY → ℝ) (1 / 2) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
          rw [inv_mul_le_iff₀ hδ_pos]
          linarith
        simp [R₂, χδ, hχ_one _ hmem]
      have hTR_eq : T R = T R₁ := by
        rw [hR_split, hT_add R₁ R₂ hR₁_cd hR₁_supp hR₂_cd hR₂_supp, hTR₂, add_zero]
      rw [hTR_eq]
      refine (hT_bd R₁ hR₁_cd hR₁_sub).trans ?_
      have hcm_le : euclidCmNorm m R₁ ≤
          (∑ d ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * M_χ * C_R) * δ := by
        unfold euclidCmNorm
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d hd => ciSup_le fun p => ?_
        have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        by_cases hpδ : δ < ‖p.2‖
        · have hev : R₁ =ᶠ[𝓝 p] fun _ => (0 : E) := by
            filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds hpδ]
              with q hq
            have hge1 : 1 ≤ ‖δ⁻¹ • q.2‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), one_le_inv_mul₀ hδ_pos]
              exact hq.le
            simp [R₁, χδ, hχ_zero _ hge1]
          rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero_fun_eq, norm_zero]
          exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hδ_pos.le
        · have hple : ‖p.2‖ ≤ δ := le_of_not_gt hpδ
          have hplt : ‖p.2‖ < 1 / 2 := hple.trans_lt hδ_lt
          refine (norm_iteratedFDeriv_smul_le hχδ_cd hR_cd p (by simp)).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hχi : ‖iteratedFDeriv ℝ i χδ p‖ ≤ M_χ * δ⁻¹ ^ i := by
            let L : (ιX → ℝ) × (ιY → ℝ) →L[ℝ] (ιY → ℝ) :=
              δ⁻¹ • ContinuousLinearMap.snd ℝ (ιX → ℝ) (ιY → ℝ)
            have hχδ_eq : χδ = χ ∘ L := rfl
            rw [hχδ_eq, L.iteratedFDeriv_comp_right hχ_cd p (i := i) (by simp)]
            refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
            have hprod : ∏ q : Fin i, ‖L (v q)‖ ≤ δ⁻¹ ^ i * ∏ q : Fin i, ‖v q‖ := by
              have h1 : ∀ q : Fin i, ‖L (v q)‖ ≤ δ⁻¹ * ‖v q‖ := fun q => by
                change ‖δ⁻¹ • (v q).2‖ ≤ δ⁻¹ * ‖v q‖
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
                exact mul_le_mul_of_nonneg_left (norm_snd_le (v q)) (inv_nonneg.mpr hδ_pos.le)
              calc ∏ q : Fin i, ‖L (v q)‖
                  ≤ ∏ q : Fin i, (δ⁻¹ * ‖v q‖) := by gcongr with q; exact h1 q
                _ = δ⁻¹ ^ i * ∏ q : Fin i, ‖v q‖ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
            calc ‖(iteratedFDeriv ℝ i χ (L p)) (fun q => L (v q))‖
                ≤ ‖iteratedFDeriv ℝ i χ (L p)‖ * ∏ q : Fin i, ‖L (v q)‖ := ContinuousMultilinearMap.le_opNorm _ _
              _ ≤ M_χ * (δ⁻¹ ^ i * ∏ q : Fin i, ‖v q‖) :=
                  mul_le_mul (hMχ_bd i (hid.trans hdm) (L p)) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_χ
              _ = M_χ * δ⁻¹ ^ i * ∏ q : Fin i, ‖v q‖ := by ring
          have hRi : ‖iteratedFDeriv ℝ (d - i) R p‖ ≤ C_R * δ ^ (m + 1 - (d - i)) :=
            (hCR_bd (d - i) (by omega) p hplt).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hple _) hC_R)
          have hpow_eq : δ⁻¹ ^ i * δ ^ (m + 1 - (d - i)) = δ ^ (m + 1 - d) := by
            have hadd : i + (m + 1 - d) = m + 1 - (d - i) := by omega
            rw [← hadd, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ_pos.ne', one_pow, one_mul]
          have hpow_le : δ ^ (m + 1 - d) ≤ δ := by
            have hge1 : 1 ≤ m + 1 - d := by omega
            calc δ ^ (m + 1 - d) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le (by linarith) hge1
              _ = δ := pow_one δ
          calc (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i χδ p‖ * ‖iteratedFDeriv ℝ (d - i) R p‖
              ≤ (d.choose i : ℝ) * (M_χ * δ⁻¹ ^ i) * (C_R * δ ^ (m + 1 - (d - i))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hχi (Nat.cast_nonneg _)) hRi (norm_nonneg _) (by positivity)
            _ = (d.choose i : ℝ) * M_χ * C_R * (δ⁻¹ ^ i * δ ^ (m + 1 - (d - i))) := by ring
            _ = (d.choose i : ℝ) * M_χ * C_R * δ ^ (m + 1 - d) := by rw [hpow_eq]
            _ ≤ (d.choose i : ℝ) * M_χ * C_R * δ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      calc C_T * euclidCmNorm m R₁
          ≤ C_T * ((∑ d ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * M_χ * C_R) * δ) :=
            mul_le_mul_of_nonneg_left hcm_le hC_T
        _ = C_tot * δ := by ring
        _ ≤ C_tot * (ε / (C_tot + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_tot
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C_tot + 1)]
            nlinarith
    exact norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => by simpa using hnorm_zero ε hε)
  have hT_sub : T F = T P := by
    have hadd : F = R + P := by funext p; simp [R]
    rw [hadd, hT_add R P hR_cd hR_supp hP_cd hP_supp, hTR, zero_add]
  have hT_sum : ∀ {ι : Type uDist} (s : Finset ι) (f : ι → (ιX → ℝ) × (ιY → ℝ) → E),
      (∀ i ∈ s, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (0 : (ιX → ℝ) × (ιY → ℝ) → E) = (0 : ℂ) • (0 : (ιX → ℝ) × (ιY → ℝ) → E) := by simp
      rw [h0, hT_smul 0 0 contDiff_const HasCompactSupport.zero, zero_mul]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs_cd : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
        have hfn : (∑ i ∈ s, f i) = fun p => ∑ i ∈ s, f i p := funext fun p => Finset.sum_apply p s f
        rw [hfn]
        exact ContDiff.sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
      have hfs_supp : HasCompactSupport (∑ i ∈ s, f i) :=
        HasCompactSupport.finset_sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).2
      rw [hT_add (f a) (∑ i ∈ s, f i) hfa.1 hfa.2 hfs_cd hfs_supp,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  have hT_sum_nat : ∀ (s : Finset ℕ) (f : ℕ → (ιX → ℝ) × (ιY → ℝ) → E),
      (∀ i ∈ s, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (0 : (ιX → ℝ) × (ιY → ℝ) → E) = (0 : ℂ) • (0 : (ιX → ℝ) × (ιY → ℝ) → E) := by simp
      rw [h0, hT_smul 0 0 contDiff_const HasCompactSupport.zero, zero_mul]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs_cd : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
        have hfn : (∑ i ∈ s, f i) = fun p => ∑ i ∈ s, f i p := funext fun p => Finset.sum_apply p s f
        rw [hfn]
        exact ContDiff.sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
      have hfs_supp : HasCompactSupport (∑ i ∈ s, f i) :=
        HasCompactSupport.finset_sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).2
      rw [hT_add (f a) (∑ i ∈ s, f i) hfa.1 hfa.2 hfs_cd hfs_supp,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  rw [hT_sub, hP_eq, hT_sum_nat]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hsum_cd : ContDiff ℝ ∞ (∑ α : Fin j → ιY, term j α) := by
      have hfn : (∑ α : Fin j → ιY, term j α) = fun p => ∑ α : Fin j → ιY, term j α p :=
        funext fun p => Finset.sum_apply p _ _
      rw [hfn]
      exact ContDiff.sum fun α _ => hterm_cd j α
    rw [hT_smul _ _ hsum_cd (HasCompactSupport.finset_sum fun α _ => hterm_supp j α)]
    congr 1
    exact hT_sum Finset.univ (term j) fun α _ => ⟨hterm_cd j α, hterm_supp j α⟩
  · intro j _
    have hsum_cd : ContDiff ℝ ∞ (∑ α : Fin j → ιY, term j α) := by
      have hfn : (∑ α : Fin j → ιY, term j α) = fun p => ∑ α : Fin j → ιY, term j α p :=
        funext fun p => Finset.sum_apply p _ _
      rw [hfn]
      exact ContDiff.sum fun α _ => hterm_cd j α
    exact ⟨contDiff_const.smul hsum_cd,
      (HasCompactSupport.finset_sum fun α _ => hterm_supp j α).smul_left⟩

theorem measurePreserving_of_bijective_abs_det_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf_bij : Function.Bijective f) (hf_cd : ContDiff ℝ ∞ f)
    (hdet : ∀ x : ι → ℝ, |(fderiv ℝ f x).det| = 1) :
    MeasurePreserving f volume volume := by
  refine ⟨hf_cd.continuous.measurable, ?_⟩
  apply Measure.ext fun s hs => ?_
  rw [Measure.map_apply hf_cd.continuous.measurable hs]
  have him : f '' (f ⁻¹' s) = s := Set.image_preimage_eq s hf_bij.2
  have hmeas : MeasurableSet (f ⁻¹' s) := hf_cd.continuous.measurable hs
  have hjac := lintegral_abs_det_fderiv_eq_addHaar_image volume hmeas
    (fun x _ => (hf_cd.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) hf_bij.1.injOn
  rw [him] at hjac
  rw [← hjac]
  simp [hdet]

structure UnipotentGroup (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mul : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)
  inv : (ι → ℝ) → (ι → ℝ)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_zero : ∀ x, mul x 0 = x
  zero_mul : ∀ x, mul 0 x = x
  mul_inv : ∀ x, mul x (inv x) = 0
  inv_mul : ∀ x, mul (inv x) x = 0
  contDiff_mul : ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → ℝ) => mul p.1 p.2)
  contDiff_inv : ContDiff ℝ ∞ inv
  mp_mul_right : ∀ a, MeasurePreserving (fun x => mul x a) volume volume
  mp_mul_left : ∀ a, MeasurePreserving (fun x => mul a x) volume volume
  mp_inv : MeasurePreserving inv volume volume

theorem UnipotentGroup.inv_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : UnipotentGroup ι) (x : ι → ℝ) : G.inv (G.inv x) = x := by
  calc G.inv (G.inv x) = G.mul (G.inv (G.inv x)) 0 := (G.mul_zero _).symm
    _ = G.mul (G.inv (G.inv x)) (G.mul (G.inv x) x) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv x)) (G.inv x)) x := (G.mul_assoc _ _ _).symm
    _ = G.mul 0 x := by rw [G.inv_mul]
    _ = x := G.zero_mul x

theorem UnipotentGroup.inv_mul_rev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : UnipotentGroup ι) (x y : ι → ℝ) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  have h1 : G.mul (G.mul x y) (G.mul (G.inv y) (G.inv x)) = 0 := by
    calc G.mul (G.mul x y) (G.mul (G.inv y) (G.inv x))
        = G.mul x (G.mul (G.mul y (G.inv y)) (G.inv x)) := by simp [G.mul_assoc]
      _ = G.mul x (G.mul 0 (G.inv x)) := by rw [G.mul_inv]
      _ = G.mul x (G.inv x) := by rw [G.zero_mul]
      _ = 0 := G.mul_inv x
  calc G.inv (G.mul x y)
      = G.mul (G.inv (G.mul x y)) 0 := (G.mul_zero _).symm
    _ = G.mul (G.inv (G.mul x y)) (G.mul (G.mul x y) (G.mul (G.inv y) (G.inv x))) := by rw [h1]
    _ = G.mul (G.mul (G.inv (G.mul x y)) (G.mul x y)) (G.mul (G.inv y) (G.inv x)) := (G.mul_assoc _ _ _).symm
    _ = G.mul 0 (G.mul (G.inv y) (G.inv x)) := by rw [G.inv_mul]
    _ = G.mul (G.inv y) (G.inv x) := G.zero_mul _

theorem abs_det_inv_of_mul_det_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mul : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)} {inv : (ι → ℝ) → (ι → ℝ)}
    (hmul_cd : ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → ℝ) => mul p.1 p.2))
    (hinv_cd : ContDiff ℝ ∞ inv)
    (hinv_mul : ∀ x, mul (inv x) x = 0)
    (hdet_r : ∀ a x, (fderiv ℝ (fun y => mul y a) x).det = 1)
    (hdet_l : ∀ a x, (fderiv ℝ (fun y => mul a y) x).det = 1)
    (x : ι → ℝ) : |(fderiv ℝ inv x).det| = 1 := by
  let F : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun p => mul p.1 p.2
  have hF : HasFDerivAt F (fderiv ℝ F (inv x, x)) (inv x, x) :=
    (hmul_cd.differentiable (by simp) (inv x, x)).hasFDerivAt
  have hg : HasFDerivAt (fun y : ι → ℝ => (inv y, y))
      ((fderiv ℝ inv x).prod (ContinuousLinearMap.id ℝ (ι → ℝ))) x :=
    (hinv_cd.differentiable (by simp) x).hasFDerivAt.prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (F ∘ fun y : ι → ℝ => (inv y, y))
      ((fderiv ℝ F (inv x, x)).comp ((fderiv ℝ inv x).prod (ContinuousLinearMap.id ℝ (ι → ℝ)))) x :=
    HasFDerivAt.comp (f := fun y : ι → ℝ => (inv y, y)) (g := F) x hF hg
  have hzero : fderiv ℝ (F ∘ fun y : ι → ℝ => (inv y, y)) x = 0 := by
    have he : (F ∘ fun y : ι → ℝ => (inv y, y)) = fun _ => 0 := funext hinv_mul
    rw [he]
    exact (hasFDerivAt_const (0 : ι → ℝ) x).fderiv
  have hF0 : (fderiv ℝ F (inv x, x)).comp ((fderiv ℝ inv x).prod (ContinuousLinearMap.id ℝ (ι → ℝ))) = 0 := by
    rw [← hcomp.fderiv, hzero]
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := (fderiv ℝ F (inv x, x)).comp (ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ))
  let B : (ι → ℝ) →L[ℝ] (ι → ℝ) := (fderiv ℝ F (inv x, x)).comp (ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ))
  have hA : A = fderiv ℝ (fun y => mul y x) (inv x) := by
    have h1 : HasFDerivAt (fun y : ι → ℝ => (y, x))
        (ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ)) (inv x) :=
      ((hasFDerivAt_id (inv x)).prodMk (hasFDerivAt_const x (inv x))).congr_fderiv (by ext <;> simp)
    exact (hF.comp (inv x) h1).fderiv.symm
  have hB : B = fderiv ℝ (fun y => mul (inv x) y) x := by
    have h1 : HasFDerivAt (fun y : ι → ℝ => (inv x, y))
        (ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ)) x :=
      ((hasFDerivAt_const (inv x) x).prodMk (hasFDerivAt_id x)).congr_fderiv (by ext <;> simp)
    exact (hF.comp x h1).fderiv.symm
  have hrel : A.comp (fderiv ℝ inv x) = -B := by
    apply ContinuousLinearMap.ext
    intro v
    have h0 := ContinuousLinearMap.ext_iff.mp hF0 v
    have hv : (fderiv ℝ inv x v, v) =
        ContinuousLinearMap.inl ℝ (ι → ℝ) (ι → ℝ) (fderiv ℝ inv x v) +
        ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ) v := by
      ext <;> simp
    change A (fderiv ℝ inv x v) = - B v
    have hsum : A (fderiv ℝ inv x v) + B v = 0 := by
      dsimp only [A, B]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add, ← hv]
      exact h0
    exact eq_neg_of_add_eq_zero_left hsum
  have hdetA : A.det = 1 := by rw [hA]; exact hdet_r x (inv x)
  have hdetB : B.det = 1 := by rw [hB]; exact hdet_l (inv x) x
  have hdet_eq : A.det * (fderiv ℝ inv x).det = (-B).det := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_comp]
    exact congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => LinearMap.det L.toLinearMap) hrel
  have hdet_neg : (-B).det = (-1 : ℝ) ^ Fintype.card ι * B.det := by
    unfold ContinuousLinearMap.det
    have hneg : (-B).toLinearMap = (-1 : ℝ) • B.toLinearMap := by ext; simp
    rw [hneg, LinearMap.det_smul, Module.finrank_pi]
  rw [hdetA, one_mul, hdet_neg, hdetB, mul_one] at hdet_eq
  rw [hdet_eq, abs_pow, abs_neg, abs_one, one_pow]

theorem continuous_iteratedFDeriv_param {U V E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : U × V → E} (hΦ : ContDiff ℝ ∞ Φ) (d : ℕ) :
    Continuous (fun p : U × V => iteratedFDeriv ℝ d (fun v => Φ (p.1, v)) p.2) := by
  have heq : (fun p : U × V => iteratedFDeriv ℝ d (fun v => Φ (p.1, v)) p.2) =
      fun p => (iteratedFDeriv ℝ d Φ p).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ U V) := by
    funext p
    let Φsh : U × V → E := fun w => Φ ((p.1, 0) + w)
    have hcomp : (fun v => Φ (p.1, v)) = Φsh ∘ ContinuousLinearMap.inr ℝ U V := by
      funext v; simp [Φsh]
    have hΦsh : ContDiff ℝ ∞ Φsh :=
      hΦ.comp (contDiff_const.add contDiff_id)
    rw [hcomp, (ContinuousLinearMap.inr ℝ U V).iteratedFDeriv_comp_right hΦsh p.2 (i := d) (by simp)]
    congr 1
    have hsh := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := Φ) d (p.1, 0) (0, p.2)
    simpa [Φsh] using hsh
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin d => ContinuousLinearMap.inr ℝ U V)).continuous.comp
    (hΦ.continuous_iteratedFDeriv (m := d) (by simp))

section UnipotentSubgroups

variable {n r : ℕ}

def oppNPMul (blk : Fin n → Fin r) (z₁ z₂ : OppIdx blk → ℝ) : OppIdx blk → ℝ :=
  oppCoord blk (oppGL blk z₁ * oppGL blk z₂)

def oppNPInv (blk : Fin n → Fin r) (z : OppIdx blk → ℝ) : OppIdx blk → ℝ :=
  oppCoord blk (oppGL blk z)⁻¹

theorem contDiff_oppNPMul (blk : Fin n → Fin r) :
    ContDiff ℝ ∞ (fun p : (OppIdx blk → ℝ) × (OppIdx blk → ℝ) => oppNPMul blk p.1 p.2) := by
  refine contDiff_pi.mpr fun q => ?_
  have heq : (fun p : (OppIdx blk → ℝ) × (OppIdx blk → ℝ) => oppNPMul blk p.1 p.2 q) =
      fun p => ∑ k : Fin n, oppMat blk p.1 q.1.1 k * oppMat blk p.2 k q.1.2 := by
    funext p
    change (oppMat blk p.1 * oppMat blk p.2) q.1.1 q.1.2 = _
    rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.sum fun k _ =>
    ((contDiff_oppMat_entry blk q.1.1 k).comp contDiff_fst).mul
      ((contDiff_oppMat_entry blk k q.1.2).comp contDiff_snd)

theorem contDiff_oppNPInv (blk : Fin n → Fin r) :
    ContDiff ℝ ∞ (oppNPInv blk) := by
  refine contDiff_pi.mpr fun q => ?_
  let fM : (OppIdx blk → ℝ) → (Fin n → Fin n → ℝ) := fun z i j => oppMat blk z i j
  have hfM_cd : ContDiff ℝ ∞ fM :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_oppMat_entry blk i j
  have hfM_mem : ∀ z, fM z ∈ {M : Fin n → Fin n → ℝ | IsUnit (Matrix.of M).det} := fun z => by
    change IsUnit (oppMat blk z).det
    rw [oppMat_det]
    exact isUnit_one
  have heq : (fun z => oppNPInv blk z q) =
      fun z => (Matrix.of (fM z))⁻¹ q.1.1 q.1.2 := by
    funext z
    change (((oppGL blk z)⁻¹.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2 = _
    let _ := Units.invertible (oppGL blk z).1
    rw [Subgroup.coe_inv, Matrix.coe_units_inv]
    rfl
  rw [heq]
  exact (contDiffOn_matrix_inv_entry q.1.1 q.1.2).comp_contDiff hfM_cd hfM_mem

theorem det_fderiv_oppNPMul_right (blk : Fin n → Fin r) (a x₀ : OppIdx blk → ℝ) :
    (fderiv ℝ (fun x => oppNPMul blk x a) x₀).det = 1 := by
  let L : (OppIdx blk → ℝ) →L[ℝ] (OppIdx blk → ℝ) :=
    ContinuousLinearMap.pi fun p : OppIdx blk =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        if h : blk k < blk p.1.1 then
          oppMat blk a k p.1.2 •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(p.1.1, k), h⟩
        else 0
  have haff : (fun x => oppNPMul blk x a) = fun x => L x + a := by
    funext x p
    change (oppMat blk x * oppMat blk a) p.1.1 p.1.2 = L x p + a p
    rw [oppMat_mul_apply]
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        oppMat blk x p.1.1 k * oppMat blk a k p.1.2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
          (if h : blk k < blk p.1.1 then
            oppMat blk a k p.1.2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(p.1.1, k), h⟩
          else 0) x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hne : p.1.1 ≠ k := fun e => (ne_of_gt hk'.2) (congrArg blk e)
      simp only [hk'.2, ↓reduceDIte, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, oppMat, Matrix.of_apply, hne, ↓reduceIte]
      ring
    rw [hsum]
    ring
  have hfd : fderiv ℝ (fun x => oppNPMul blk x a) x₀ = L := by
    rw [haff]
    exact (L.hasFDerivAt.add_const a).fderiv
  rw [hfd]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix' L.toLinearMap]
  let ht : OppIdx blk → ℕ := fun p => (blk p.1.1).val - (blk p.1.2).val
  refine det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ ht) (LinearMap.toMatrix' L.toLinearMap) ?_ ?_
  · intro p q hpq
    have hlt : ht p < ht q := hpq
    have hne : p ≠ q := fun e => (ne_of_lt hlt) (congrArg ht e)
    change L (Pi.single q 1) p = 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
      Pi.single_eq_of_ne hne, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    have hne2 : (⟨(p.1.1, k), hk'.2⟩ : OppIdx blk) ≠ q := by
      intro e
      have hht : ht ⟨(p.1.1, k), hk'.2⟩ < ht p := by
        dsimp only [ht]
        have h1 : (blk p.1.2).val < (blk k).val := hk'.1
        have h2 : (blk k).val < (blk p.1.1).val := hk'.2
        omega
      rw [e] at hht
      omega
    simp [hk'.2, Pi.single_eq_of_ne hne2]
  · intro p q hpq
    have heq : ht p = ht q := hpq
    change L (Pi.single q 1) p = if p = q then 1 else 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        (if h : blk k < blk p.1.1 then
          oppMat blk a k p.1.2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(p.1.1, k), h⟩
        else 0) (Pi.single q 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hne2 : (⟨(p.1.1, k), hk'.2⟩ : OppIdx blk) ≠ q := by
        intro e
        have hht : ht ⟨(p.1.1, k), hk'.2⟩ < ht p := by
          dsimp only [ht]
          have h1 : (blk p.1.2).val < (blk k).val := hk'.1
          have h2 : (blk k).val < (blk p.1.1).val := hk'.2
          omega
        rw [e] at hht
        omega
      simp [hk'.2, Pi.single_eq_of_ne hne2]
    rw [hsum0, add_zero, Pi.single_apply]

theorem det_fderiv_oppNPMul_left (blk : Fin n → Fin r) (a x₀ : OppIdx blk → ℝ) :
    (fderiv ℝ (fun x => oppNPMul blk a x) x₀).det = 1 := by
  let L : (OppIdx blk → ℝ) →L[ℝ] (OppIdx blk → ℝ) :=
    ContinuousLinearMap.pi fun p : OppIdx blk =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        if h : blk p.1.2 < blk k then
          oppMat blk a p.1.1 k •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(k, p.1.2), h⟩
        else 0
  have haff : (fun x => oppNPMul blk a x) = fun x => L x + a := by
    funext x p
    change (oppMat blk a * oppMat blk x) p.1.1 p.1.2 = L x p + a p
    rw [oppMat_mul_apply]
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        oppMat blk a p.1.1 k * oppMat blk x k p.1.2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
          (if h : blk p.1.2 < blk k then
            oppMat blk a p.1.1 k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(k, p.1.2), h⟩
          else 0) x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hne : k ≠ p.1.2 := fun e => (ne_of_gt hk'.1) (congrArg blk e)
      simp only [hk'.1, ↓reduceDIte, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, oppMat, Matrix.of_apply, hne, ↓reduceIte]
    rw [hsum]
    ring
  have hfd : fderiv ℝ (fun x => oppNPMul blk a x) x₀ = L := by
    rw [haff]
    exact (L.hasFDerivAt.add_const a).fderiv
  rw [hfd]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix' L.toLinearMap]
  let ht : OppIdx blk → ℕ := fun p => (blk p.1.1).val - (blk p.1.2).val
  refine det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ ht) (LinearMap.toMatrix' L.toLinearMap) ?_ ?_
  · intro p q hpq
    have hlt : ht p < ht q := hpq
    have hne : p ≠ q := fun e => (ne_of_lt hlt) (congrArg ht e)
    change L (Pi.single q 1) p = 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
      Pi.single_eq_of_ne hne, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    have hne2 : (⟨(k, p.1.2), hk'.1⟩ : OppIdx blk) ≠ q := by
      intro e
      have hht : ht ⟨(k, p.1.2), hk'.1⟩ < ht p := by
        dsimp only [ht]
        have h1 : (blk p.1.2).val < (blk k).val := hk'.1
        have h2 : (blk k).val < (blk p.1.1).val := hk'.2
        omega
      rw [e] at hht
      omega
    simp [hk'.1, Pi.single_eq_of_ne hne2]
  · intro p q hpq
    have heq : ht p = ht q := hpq
    change L (Pi.single q 1) p = if p = q then 1 else 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        (if h : blk p.1.2 < blk k then
          oppMat blk a p.1.1 k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) ⟨(k, p.1.2), h⟩
        else 0) (Pi.single q 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hne2 : (⟨(k, p.1.2), hk'.1⟩ : OppIdx blk) ≠ q := by
        intro e
        have hht : ht ⟨(k, p.1.2), hk'.1⟩ < ht p := by
          dsimp only [ht]
          have h1 : (blk p.1.2).val < (blk k).val := hk'.1
          have h2 : (blk k).val < (blk p.1.1).val := hk'.2
          omega
        rw [e] at hht
        omega
      simp [hk'.1, Pi.single_eq_of_ne hne2]
    rw [hsum0, add_zero, Pi.single_apply]

def oppNPUnipotent (blk : Fin n → Fin r) : UnipotentGroup (OppIdx blk) where
  mul := oppNPMul blk
  inv := oppNPInv blk
  mul_assoc x y z := by
    simp only [oppNPMul, oppGL_oppCoord, mul_assoc]
  mul_zero x := by
    simp only [oppNPMul, oppGL_zero, mul_one, oppCoord_oppGL]
  zero_mul x := by
    simp only [oppNPMul, oppGL_zero, one_mul, oppCoord_oppGL]
  mul_inv x := by
    simp only [oppNPMul, oppNPInv, oppGL_oppCoord, mul_inv_cancel, ← oppGL_zero, oppCoord_oppGL]
  inv_mul x := by
    simp only [oppNPMul, oppNPInv, oppGL_oppCoord, inv_mul_cancel, ← oppGL_zero, oppCoord_oppGL]
  contDiff_mul := contDiff_oppNPMul blk
  contDiff_inv := contDiff_oppNPInv blk
  mp_mul_right a := measurePreserving_of_bijective_abs_det_one (f := fun x => oppNPMul blk x a)
    ⟨fun x y h => by
      dsimp only at h
      have h1 : oppGL blk x * oppGL blk a = oppGL blk y * oppGL blk a := by
        rw [← oppGL_oppCoord blk (oppGL blk x * oppGL blk a)]
        change oppGL blk (oppNPMul blk x a) = _
        rw [h, oppNPMul, oppGL_oppCoord]
      have h2 := mul_right_cancel h1
      rw [← oppCoord_oppGL blk x, h2, oppCoord_oppGL],
     fun y => ⟨oppNPMul blk y (oppNPInv blk a), by
      change oppCoord blk (oppGL blk (oppCoord blk (oppGL blk y * oppGL blk (oppCoord blk (oppGL blk a)⁻¹))) * oppGL blk a) = y
      rw [oppGL_oppCoord, oppGL_oppCoord, mul_assoc, inv_mul_cancel, mul_one, oppCoord_oppGL]⟩⟩
    (by
      change ContDiff ℝ ∞ ((fun p : (OppIdx blk → ℝ) × (OppIdx blk → ℝ) => oppNPMul blk p.1 p.2) ∘
        (fun x : OppIdx blk → ℝ => (x, a)))
      exact (contDiff_oppNPMul blk).comp (contDiff_id.prodMk contDiff_const))
    (fun x => by rw [det_fderiv_oppNPMul_right, abs_one])
  mp_mul_left a := measurePreserving_of_bijective_abs_det_one (f := fun x => oppNPMul blk a x)
    ⟨fun x y h => by
      dsimp only at h
      have h1 : oppGL blk a * oppGL blk x = oppGL blk a * oppGL blk y := by
        rw [← oppGL_oppCoord blk (oppGL blk a * oppGL blk x)]
        change oppGL blk (oppNPMul blk a x) = _
        rw [h, oppNPMul, oppGL_oppCoord]
      have h2 := mul_left_cancel h1
      rw [← oppCoord_oppGL blk x, h2, oppCoord_oppGL],
     fun y => ⟨oppNPMul blk (oppNPInv blk a) y, by
      change oppCoord blk (oppGL blk a * oppGL blk (oppCoord blk (oppGL blk (oppCoord blk (oppGL blk a)⁻¹) * oppGL blk y))) = y
      rw [oppGL_oppCoord, oppGL_oppCoord, ← mul_assoc, mul_inv_cancel, one_mul, oppCoord_oppGL]⟩⟩
    (by
      change ContDiff ℝ ∞ ((fun p : (OppIdx blk → ℝ) × (OppIdx blk → ℝ) => oppNPMul blk p.1 p.2) ∘
        (fun x : OppIdx blk → ℝ => (a, x)))
      exact (contDiff_oppNPMul blk).comp (contDiff_const.prodMk contDiff_id))
    (fun x => by rw [det_fderiv_oppNPMul_left, abs_one])
  mp_inv := measurePreserving_of_bijective_abs_det_one (f := oppNPInv blk)
    ⟨fun x y h => by
      have h1 : (oppGL blk x)⁻¹ = (oppGL blk y)⁻¹ := by
        rw [← oppGL_oppCoord blk (oppGL blk x)⁻¹]
        change oppGL blk (oppNPInv blk x) = _
        rw [h, oppNPInv, oppGL_oppCoord]
      have h2 := inv_injective h1
      rw [← oppCoord_oppGL blk x, h2, oppCoord_oppGL],
     fun y => ⟨oppNPInv blk y, by
      change oppCoord blk (oppGL blk (oppCoord blk (oppGL blk y)⁻¹))⁻¹ = y
      rw [oppGL_oppCoord, inv_inv, oppCoord_oppGL]⟩⟩
    (contDiff_oppNPInv blk)
    (fun x => abs_det_inv_of_mul_det_one (contDiff_oppNPMul blk) (contDiff_oppNPInv blk)
      (fun z => by
        change oppCoord blk (oppGL blk (oppCoord blk (oppGL blk z)⁻¹) * oppGL blk z) = 0
        rw [oppGL_oppCoord, inv_mul_cancel, ← oppGL_zero, oppCoord_oppGL])
      (det_fderiv_oppNPMul_right blk) (det_fderiv_oppNPMul_left blk) x)

def oppNPTanMul (blk : Fin n → Fin r) (c : CellType blk)
    (x₁ x₂ : TanIdx blk c → ℝ) : TanIdx blk c → ℝ :=
  fun q => oppNPMul blk (tanEmbed blk c x₁) (tanEmbed blk c x₂) q.1

def oppNPTanInv (blk : Fin n → Fin r) (c : CellType blk)
    (x : TanIdx blk c → ℝ) : TanIdx blk c → ℝ :=
  fun q => oppNPInv blk (tanEmbed blk c x) q.1

theorem tanEmbed_zero (blk : Fin n → Fin r) (c : CellType blk) :
    tanEmbed blk c 0 = 0 := by
  funext p; unfold tanEmbed; split_ifs <;> rfl

theorem tanEmbed_oppNPTanMul (blk : Fin n → Fin r) (c : CellType blk)
    (x₁ x₂ : TanIdx blk c → ℝ) :
    tanEmbed blk c (oppNPTanMul blk c x₁ x₂) =
      oppNPMul blk (tanEmbed blk c x₁) (tanEmbed blk c x₂) := by
  funext p
  by_cases hp : tanPred blk c p
  · simp [tanEmbed, hp, oppNPTanMul]
  · simp only [tanEmbed, hp, ↓reduceDIte]
    have hmem : (oppGL blk (tanEmbed blk c x₁) * oppGL blk (tanEmbed blk c x₂)).1 ∈ oppNPTan blk c :=
      (oppNPTan blk c).mul_mem (oppNPTanGL blk c x₁).2 (oppNPTanGL blk c x₂).2
    exact ((mem_oppNPTan_iff blk c (oppGL blk (tanEmbed blk c x₁) * oppGL blk (tanEmbed blk c x₂)).2).mp
      hmem p ((not_tanPred_iff_normPred blk c p).mp hp)).symm

theorem tanEmbed_oppNPTanInv (blk : Fin n → Fin r) (c : CellType blk)
    (x : TanIdx blk c → ℝ) :
    tanEmbed blk c (oppNPTanInv blk c x) = oppNPInv blk (tanEmbed blk c x) := by
  funext p
  by_cases hp : tanPred blk c p
  · simp [tanEmbed, hp, oppNPTanInv]
  · simp only [tanEmbed, hp, ↓reduceDIte]
    have hmem : (oppGL blk (tanEmbed blk c x))⁻¹.1 ∈ oppNPTan blk c :=
      (oppNPTan blk c).inv_mem (oppNPTanGL blk c x).2
    exact ((mem_oppNPTan_iff blk c (oppGL blk (tanEmbed blk c x))⁻¹.2).mp
      hmem p ((not_tanPred_iff_normPred blk c p).mp hp)).symm

theorem contDiff_tanEmbed (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (tanEmbed blk c) := by
  refine contDiff_pi.mpr fun p => ?_
  by_cases hp : tanPred blk c p
  · simp only [tanEmbed, hp, ↓reduceDIte]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨p, hp⟩).contDiff
  · simp only [tanEmbed, hp, ↓reduceDIte]
    exact contDiff_const

theorem contDiff_oppNPTanMul (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (fun p : (TanIdx blk c → ℝ) × (TanIdx blk c → ℝ) => oppNPTanMul blk c p.1 p.2) := by
  refine contDiff_pi.mpr fun q => ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) q.1).contDiff.comp
    ((contDiff_oppNPMul blk).comp
      (((contDiff_tanEmbed blk c).comp contDiff_fst).prodMk ((contDiff_tanEmbed blk c).comp contDiff_snd))))

theorem contDiff_oppNPTanInv (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (oppNPTanInv blk c) := by
  refine contDiff_pi.mpr fun q => ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) q.1).contDiff.comp
    ((contDiff_oppNPInv blk).comp (contDiff_tanEmbed blk c)))

theorem det_fderiv_oppNPTanMul_right (blk : Fin n → Fin r) (c : CellType blk)
    (a x₀ : TanIdx blk c → ℝ) :
    (fderiv ℝ (fun x => oppNPTanMul blk c x a) x₀).det = 1 := by
  let L : (TanIdx blk c → ℝ) →L[ℝ] (TanIdx blk c → ℝ) :=
    ContinuousLinearMap.pi fun q : TanIdx blk c =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) q +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk q.1.1.2 < blk k ∧ blk k < blk q.1.1.1),
        if h : blk k < blk q.1.1.1 then
          if ht : tanPred blk c ⟨(q.1.1.1, k), h⟩ then
            oppMat blk (tanEmbed blk c a) k q.1.1.2 •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨⟨(q.1.1.1, k), h⟩, ht⟩
          else 0
        else 0
  have haff : (fun x => oppNPTanMul blk c x a) = fun x => L x + a := by
    funext x q
    change (oppMat blk (tanEmbed blk c x) * oppMat blk (tanEmbed blk c a)) q.1.1.1 q.1.1.2 = L x q + a q
    rw [oppMat_mul_apply]
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
      tanEmbed, q.2, ↓reduceDIte]
    have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk q.1.1.2 < blk k ∧ blk k < blk q.1.1.1),
        oppMat blk (tanEmbed blk c x) q.1.1.1 k * oppMat blk (tanEmbed blk c a) k q.1.1.2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk q.1.1.2 < blk k ∧ blk k < blk q.1.1.1),
          (if h : blk k < blk q.1.1.1 then
            if ht : tanPred blk c ⟨(q.1.1.1, k), h⟩ then
              oppMat blk (tanEmbed blk c a) k q.1.1.2 •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨⟨(q.1.1.1, k), h⟩, ht⟩
            else 0
          else 0) x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hne : q.1.1.1 ≠ k := fun e => (ne_of_gt hk'.2) (congrArg blk e)
      by_cases htk : tanPred blk c ⟨(q.1.1.1, k), hk'.2⟩
      · simp only [hk'.2, htk, ↓reduceDIte, _root_.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, oppMat, Matrix.of_apply, hne, ↓reduceIte, tanEmbed]
        ring
      · simp [hk'.2, htk, oppMat, hne, tanEmbed]
    rw [hsum]
    ring
  have hfd : fderiv ℝ (fun x => oppNPTanMul blk c x a) x₀ = L := by
    rw [haff]
    exact (L.hasFDerivAt.add_const a).fderiv
  rw [hfd]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix' L.toLinearMap]
  let ht : TanIdx blk c → ℕ := fun q => (blk q.1.1.1).val - (blk q.1.1.2).val
  refine det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ ht) (LinearMap.toMatrix' L.toLinearMap) ?_ ?_
  · intro p q hpq
    have hlt : ht p < ht q := hpq
    have hne : p ≠ q := fun e => (ne_of_lt hlt) (congrArg ht e)
    change L (Pi.single q 1) p = 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
      Pi.single_eq_of_ne hne, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    by_cases htk : tanPred blk c ⟨(p.1.1.1, k), hk'.2⟩
    · have hne2 : (⟨⟨(p.1.1.1, k), hk'.2⟩, htk⟩ : TanIdx blk c) ≠ q := by
        intro e
        have hht : ht ⟨⟨(p.1.1.1, k), hk'.2⟩, htk⟩ < ht p := by
          dsimp only [ht]
          have h1 : (blk p.1.1.2).val < (blk k).val := hk'.1
          have h2 : (blk k).val < (blk p.1.1.1).val := hk'.2
          omega
        rw [e] at hht
        omega
      simp [hk'.2, htk, Pi.single_eq_of_ne hne2]
    · simp [hk'.2, htk]
  · intro p q hpq
    have heq : ht p = ht q := hpq
    change L (Pi.single q 1) p = if p = q then 1 else 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.1.2 < blk k ∧ blk k < blk p.1.1.1),
        (if h : blk k < blk p.1.1.1 then
          if htk : tanPred blk c ⟨(p.1.1.1, k), h⟩ then
            oppMat blk (tanEmbed blk c a) k p.1.1.2 •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨⟨(p.1.1.1, k), h⟩, htk⟩
          else 0
        else 0) (Pi.single q 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      by_cases htk : tanPred blk c ⟨(p.1.1.1, k), hk'.2⟩
      · have hne2 : (⟨⟨(p.1.1.1, k), hk'.2⟩, htk⟩ : TanIdx blk c) ≠ q := by
          intro e
          have hht : ht ⟨⟨(p.1.1.1, k), hk'.2⟩, htk⟩ < ht p := by
            dsimp only [ht]
            have h1 : (blk p.1.1.2).val < (blk k).val := hk'.1
            have h2 : (blk k).val < (blk p.1.1.1).val := hk'.2
            omega
          rw [e] at hht
          omega
        simp [hk'.2, htk, Pi.single_eq_of_ne hne2]
      · simp [hk'.2, htk]
    rw [hsum0, add_zero, Pi.single_apply]

theorem det_fderiv_oppNPTanMul_left (blk : Fin n → Fin r) (c : CellType blk)
    (a x₀ : TanIdx blk c → ℝ) :
    (fderiv ℝ (fun x => oppNPTanMul blk c a x) x₀).det = 1 := by
  let L : (TanIdx blk c → ℝ) →L[ℝ] (TanIdx blk c → ℝ) :=
    ContinuousLinearMap.pi fun q : TanIdx blk c =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) q +
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk q.1.1.2 < blk k ∧ blk k < blk q.1.1.1),
        if h : blk q.1.1.2 < blk k then
          if ht : tanPred blk c ⟨(k, q.1.1.2), h⟩ then
            oppMat blk (tanEmbed blk c a) q.1.1.1 k •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨⟨(k, q.1.1.2), h⟩, ht⟩
          else 0
        else 0
  have haff : (fun x => oppNPTanMul blk c a x) = fun x => L x + a := by
    funext x q
    change (oppMat blk (tanEmbed blk c a) * oppMat blk (tanEmbed blk c x)) q.1.1.1 q.1.1.2 = L x q + a q
    rw [oppMat_mul_apply]
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
      tanEmbed, q.2, ↓reduceDIte]
    have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk q.1.1.2 < blk k ∧ blk k < blk q.1.1.1),
        oppMat blk (tanEmbed blk c a) q.1.1.1 k * oppMat blk (tanEmbed blk c x) k q.1.1.2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk q.1.1.2 < blk k ∧ blk k < blk q.1.1.1),
          (if h : blk q.1.1.2 < blk k then
            if ht : tanPred blk c ⟨(k, q.1.1.2), h⟩ then
              oppMat blk (tanEmbed blk c a) q.1.1.1 k •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨⟨(k, q.1.1.2), h⟩, ht⟩
            else 0
          else 0) x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      have hne : k ≠ q.1.1.2 := fun e => (ne_of_gt hk'.1) (congrArg blk e)
      by_cases htk : tanPred blk c ⟨(k, q.1.1.2), hk'.1⟩
      · simp only [hk'.1, htk, ↓reduceDIte, _root_.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul, oppMat, Matrix.of_apply, hne, ↓reduceIte, tanEmbed]
      · simp [hk'.1, htk, oppMat, hne, tanEmbed]
    rw [hsum]
    ring
  have hfd : fderiv ℝ (fun x => oppNPTanMul blk c a x) x₀ = L := by
    rw [haff]
    exact (L.hasFDerivAt.add_const a).fderiv
  rw [hfd]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix' L.toLinearMap]
  let ht : TanIdx blk c → ℕ := fun q => (blk q.1.1.1).val - (blk q.1.1.2).val
  refine det_eq_one_of_blockUnitriangular (OrderDual.toDual ∘ ht) (LinearMap.toMatrix' L.toLinearMap) ?_ ?_
  · intro p q hpq
    have hlt : ht p < ht q := hpq
    have hne : p ≠ q := fun e => (ne_of_lt hlt) (congrArg ht e)
    change L (Pi.single q 1) p = 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply,
      Pi.single_eq_of_ne hne, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    by_cases htk : tanPred blk c ⟨(k, p.1.1.2), hk'.1⟩
    · have hne2 : (⟨⟨(k, p.1.1.2), hk'.1⟩, htk⟩ : TanIdx blk c) ≠ q := by
        intro e
        have hht : ht ⟨⟨(k, p.1.1.2), hk'.1⟩, htk⟩ < ht p := by
          dsimp only [ht]
          have h1 : (blk p.1.1.2).val < (blk k).val := hk'.1
          have h2 : (blk k).val < (blk p.1.1.1).val := hk'.2
          omega
        rw [e] at hht
        omega
      simp [hk'.1, htk, Pi.single_eq_of_ne hne2]
    · simp [hk'.1, htk]
  · intro p q hpq
    have heq : ht p = ht q := hpq
    change L (Pi.single q 1) p = if p = q then 1 else 0
    simp only [L, ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.1.2 < blk k ∧ blk k < blk p.1.1.1),
        (if h : blk p.1.1.2 < blk k then
          if htk : tanPred blk c ⟨(k, p.1.1.2), h⟩ then
            oppMat blk (tanEmbed blk c a) p.1.1.1 k •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨⟨(k, p.1.1.2), h⟩, htk⟩
          else 0
        else 0) (Pi.single q 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := (Finset.mem_filter.mp hk).2
      by_cases htk : tanPred blk c ⟨(k, p.1.1.2), hk'.1⟩
      · have hne2 : (⟨⟨(k, p.1.1.2), hk'.1⟩, htk⟩ : TanIdx blk c) ≠ q := by
          intro e
          have hht : ht ⟨⟨(k, p.1.1.2), hk'.1⟩, htk⟩ < ht p := by
            dsimp only [ht]
            have h1 : (blk p.1.1.2).val < (blk k).val := hk'.1
            have h2 : (blk k).val < (blk p.1.1.1).val := hk'.2
            omega
          rw [e] at hht
          omega
        simp [hk'.1, htk, Pi.single_eq_of_ne hne2]
      · simp [hk'.1, htk]
    rw [hsum0, add_zero, Pi.single_apply]

def oppNPTanUnipotent (blk : Fin n → Fin r) (c : CellType blk) : UnipotentGroup (TanIdx blk c) where
  mul := oppNPTanMul blk c
  inv := oppNPTanInv blk c
  mul_assoc x y z := by
    funext q
    simp only [oppNPTanMul, tanEmbed_oppNPTanMul]
    exact congrFun ((oppNPUnipotent blk).mul_assoc _ _ _) q.1
  mul_zero x := by
    funext q
    simp only [oppNPTanMul, tanEmbed_zero]
    have h := congrFun ((oppNPUnipotent blk).mul_zero (tanEmbed blk c x)) q.1
    simpa [oppNPUnipotent, tanEmbed, q.2] using h
  zero_mul x := by
    funext q
    simp only [oppNPTanMul, tanEmbed_zero]
    have h := congrFun ((oppNPUnipotent blk).zero_mul (tanEmbed blk c x)) q.1
    simpa [oppNPUnipotent, tanEmbed, q.2] using h
  mul_inv x := by
    funext q
    simp only [oppNPTanMul, tanEmbed_oppNPTanInv]
    exact congrFun ((oppNPUnipotent blk).mul_inv (tanEmbed blk c x)) q.1
  inv_mul x := by
    funext q
    simp only [oppNPTanMul, tanEmbed_oppNPTanInv]
    exact congrFun ((oppNPUnipotent blk).inv_mul (tanEmbed blk c x)) q.1
  contDiff_mul := contDiff_oppNPTanMul blk c
  contDiff_inv := contDiff_oppNPTanInv blk c
  mp_mul_right a := measurePreserving_of_bijective_abs_det_one (f := fun x => oppNPTanMul blk c x a)
    ⟨fun x y h => by
      dsimp only at h
      have h1 : oppNPTanMul blk c (oppNPTanMul blk c x a) (oppNPTanInv blk c a) =
          oppNPTanMul blk c (oppNPTanMul blk c y a) (oppNPTanInv blk c a) := by rw [h]
      have hass : ∀ z, oppNPTanMul blk c (oppNPTanMul blk c z a) (oppNPTanInv blk c a) = z := fun z => by
        funext q
        simp only [oppNPTanMul, tanEmbed_oppNPTanMul, tanEmbed_oppNPTanInv]
        have h' := congrFun ((oppNPUnipotent blk).mul_assoc (tanEmbed blk c z) (tanEmbed blk c a)
          (oppNPInv blk (tanEmbed blk c a))) q.1
        rw [show (oppNPUnipotent blk).mul (tanEmbed blk c a) (oppNPInv blk (tanEmbed blk c a)) = 0 from
          (oppNPUnipotent blk).mul_inv _, (oppNPUnipotent blk).mul_zero] at h'
        simpa [oppNPUnipotent, tanEmbed, q.2] using h'
      simpa [hass] using h1,
     fun y => ⟨oppNPTanMul blk c y (oppNPTanInv blk c a), by
      funext q
      simp only [oppNPTanMul, tanEmbed_oppNPTanMul, tanEmbed_oppNPTanInv]
      have h' := congrFun ((oppNPUnipotent blk).mul_assoc (tanEmbed blk c y)
        (oppNPInv blk (tanEmbed blk c a)) (tanEmbed blk c a)) q.1
      rw [show (oppNPUnipotent blk).mul (oppNPInv blk (tanEmbed blk c a)) (tanEmbed blk c a) = 0 from
        (oppNPUnipotent blk).inv_mul _, (oppNPUnipotent blk).mul_zero] at h'
      simpa [oppNPUnipotent, tanEmbed, q.2] using h'⟩⟩
    (by
      change ContDiff ℝ ∞ ((fun p : (TanIdx blk c → ℝ) × (TanIdx blk c → ℝ) => oppNPTanMul blk c p.1 p.2) ∘
        (fun x : TanIdx blk c → ℝ => (x, a)))
      exact (contDiff_oppNPTanMul blk c).comp (contDiff_id.prodMk contDiff_const))
    (fun x => by rw [det_fderiv_oppNPTanMul_right, abs_one])
  mp_mul_left a := measurePreserving_of_bijective_abs_det_one (f := fun x => oppNPTanMul blk c a x)
    ⟨fun x y h => by
      dsimp only at h
      have h1 : oppNPTanMul blk c (oppNPTanInv blk c a) (oppNPTanMul blk c a x) =
          oppNPTanMul blk c (oppNPTanInv blk c a) (oppNPTanMul blk c a y) := by rw [h]
      have hass : ∀ z, oppNPTanMul blk c (oppNPTanInv blk c a) (oppNPTanMul blk c a z) = z := fun z => by
        funext q
        simp only [oppNPTanMul, tanEmbed_oppNPTanMul, tanEmbed_oppNPTanInv]
        have h' := congrFun ((oppNPUnipotent blk).mul_assoc (oppNPInv blk (tanEmbed blk c a))
          (tanEmbed blk c a) (tanEmbed blk c z)) q.1
        rw [show (oppNPUnipotent blk).mul (oppNPInv blk (tanEmbed blk c a)) (tanEmbed blk c a) = 0 from
          (oppNPUnipotent blk).inv_mul _, (oppNPUnipotent blk).zero_mul] at h'
        simpa [oppNPUnipotent, tanEmbed, q.2] using h'.symm
      simpa [hass] using h1,
     fun y => ⟨oppNPTanMul blk c (oppNPTanInv blk c a) y, by
      funext q
      simp only [oppNPTanMul, tanEmbed_oppNPTanMul, tanEmbed_oppNPTanInv]
      have h' := congrFun ((oppNPUnipotent blk).mul_assoc (tanEmbed blk c a)
        (oppNPInv blk (tanEmbed blk c a)) (tanEmbed blk c y)) q.1
      rw [show (oppNPUnipotent blk).mul (tanEmbed blk c a) (oppNPInv blk (tanEmbed blk c a)) = 0 from
        (oppNPUnipotent blk).mul_inv _, (oppNPUnipotent blk).zero_mul] at h'
      simpa [oppNPUnipotent, tanEmbed, q.2] using h'.symm⟩⟩
    (by
      change ContDiff ℝ ∞ ((fun p : (TanIdx blk c → ℝ) × (TanIdx blk c → ℝ) => oppNPTanMul blk c p.1 p.2) ∘
        (fun x : TanIdx blk c → ℝ => (a, x)))
      exact (contDiff_oppNPTanMul blk c).comp (contDiff_const.prodMk contDiff_id))
    (fun x => by rw [det_fderiv_oppNPTanMul_left, abs_one])
  mp_inv := measurePreserving_of_bijective_abs_det_one
    ⟨fun x y h => by
      have hinv : ∀ z, oppNPTanInv blk c (oppNPTanInv blk c z) = z := fun z => by
        funext q
        simp only [oppNPTanInv, tanEmbed_oppNPTanInv]
        have h' := congrFun ((oppNPUnipotent blk).inv_inv (tanEmbed blk c z)) q.1
        simpa [oppNPUnipotent, tanEmbed, q.2] using h'
      calc x = oppNPTanInv blk c (oppNPTanInv blk c x) := (hinv x).symm
        _ = oppNPTanInv blk c (oppNPTanInv blk c y) := by rw [h]
        _ = y := hinv y,
     fun y => ⟨oppNPTanInv blk c y, by
      funext q
      simp only [oppNPTanInv, tanEmbed_oppNPTanInv]
      have h' := congrFun ((oppNPUnipotent blk).inv_inv (tanEmbed blk c y)) q.1
      simpa [oppNPUnipotent, tanEmbed, q.2] using h'⟩⟩
    (contDiff_oppNPTanInv blk c)
    (fun x => abs_det_inv_of_mul_det_one (contDiff_oppNPTanMul blk c) (contDiff_oppNPTanInv blk c)
      (fun z => by
        funext q
        simp only [oppNPTanMul, tanEmbed_oppNPTanInv]
        exact congrFun ((oppNPUnipotent blk).inv_mul (tanEmbed blk c z)) q.1)
      (det_fderiv_oppNPTanMul_right blk c) (det_fderiv_oppNPTanMul_left blk c) x)

end UnipotentSubgroups

def boxIoc (ι : Type*) (R : ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun _ => Set.Ioc (-R) R

def boxIcc (ι : Type*) (R : ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-R) R

def subCell {ι : Type*} (N : ℕ) (R : ℝ) (k : ι → Fin N) : Set (ι → ℝ) :=
  Set.univ.pi fun i =>
    Set.Ioc (-R + (k i : ℝ) * (2 * R / N)) (-R + ((k i : ℝ) + 1) * (2 * R / N))

def subPt {ι : Type*} (N : ℕ) (R : ℝ) (k : ι → Fin N) : ι → ℝ :=
  fun i => -R + (k i : ℝ) * (2 * R / N)

theorem box_riemann_approx {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {F : (ι → ℝ) → W} (hF : ContinuousOn F (boxIcc ι R))
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hosc : ∀ y₁ ∈ boxIcc ι R, ∀ y₂ ∈ boxIcc ι R, ‖y₁ - y₂‖ ≤ 2 * R / N → ‖F y₁ - F y₂‖ ≤ ε) :
    ‖(∫ y in boxIoc ι R, F y) -
        ∑ k : ι → Fin N, ((2 * R / N) ^ Fintype.card ι) • F (subPt N R k)‖ ≤
      (2 * R) ^ Fintype.card ι * ε := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh_pos : 0 < 2 * R / N := by positivity
  have h1d_union : (⋃ j : Fin N,
      Set.Ioc (-R + (j : ℝ) * (2 * R / N)) (-R + ((j : ℝ) + 1) * (2 * R / N))) = Set.Ioc (-R) R := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
      have hlo : -R ≤ -R + (j : ℝ) * (2 * R / N) := by nlinarith
      have hhi : -R + ((j : ℝ) + 1) * (2 * R / N) ≤ R := by
        have : ((j : ℝ) + 1) * (2 * R / N) ≤ (N : ℝ) * (2 * R / N) :=
          mul_le_mul_of_nonneg_right hjN hh_pos.le
        rw [mul_div_cancel₀ _ hN_pos.ne'] at this
        linarith
      exact ⟨hlo.trans_lt h1, h2.trans hhi⟩
    · rintro ⟨h1, h2⟩
      let s : ℝ := (t + R) / (2 * R / N)
      have hs_pos : 0 < s := div_pos (by linarith) hh_pos
      have hs_le : s ≤ N := by
        rw [div_le_iff₀ hh_pos]
        have : (N : ℝ) * (2 * R / N) = 2 * R := mul_div_cancel₀ _ hN_pos.ne'
        linarith
      let m : ℕ := Nat.ceil s
      have hm_pos : 0 < m := Nat.ceil_pos.mpr hs_pos
      have hm_le : m ≤ N := Nat.ceil_le.mpr hs_le
      refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
      · have hlt : ((m - 1 : ℕ) : ℝ) < s := by
          have : m - 1 < m := by omega
          exact Nat.lt_ceil.mp this
        have hmul := (lt_div_iff₀ hh_pos).mp hlt
        dsimp only
        linarith
      · have hge : s ≤ (m : ℝ) := Nat.le_ceil s
        have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : (m - 1) + 1 = m := by omega
          exact_mod_cast this
        have hmul := (div_le_iff₀ hh_pos).mp hge
        dsimp only
        rw [hcast]
        linarith
  have hunion : (⋃ k ∈ (Finset.univ : Finset (ι → Fin N)), subCell N R k) = boxIoc ι R := by
    ext y
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, subCell, boxIoc, Set.mem_univ_pi]
    constructor
    · rintro ⟨k, hk⟩ i
      rw [← h1d_union]
      exact Set.mem_iUnion.mpr ⟨k i, hk i⟩
    · intro hy
      have h1 : ∀ i, ∃ j : Fin N, y i ∈
          Set.Ioc (-R + (j : ℝ) * (2 * R / N)) (-R + ((j : ℝ) + 1) * (2 * R / N)) := fun i =>
        Set.mem_iUnion.mp (h1d_union.symm ▸ hy i)
      choose k hk using h1
      exact ⟨k, hk⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ι → Fin N)) : Set (ι → Fin N)) (subCell N R) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have hex : ∃ i, k₁ i ≠ k₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h1 := hy₁ i (Set.mem_univ i)
    have h2 := hy₂ i (Set.mem_univ i)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast hlt
      have hmid : -R + ((k₁ i : ℝ) + 1) * (2 * R / N) ≤ -R + (k₂ i : ℝ) * (2 * R / N) := by
        nlinarith
      linarith [h1.2, h2.1]
    · have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast hgt
      have hmid : -R + ((k₂ i : ℝ) + 1) * (2 * R / N) ≤ -R + (k₁ i : ℝ) * (2 * R / N) := by
        nlinarith
      linarith [h2.2, h1.1]
  have hmeas : ∀ k : ι → Fin N, MeasurableSet (subCell N R k) := fun k =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hvol : ∀ k : ι → Fin N, volume (subCell N R k) = ENNReal.ofReal ((2 * R / N) ^ Fintype.card ι) := fun k => by
    unfold subCell
    rw [volume_pi_pi]
    have h1 : ∀ i : ι, volume (Set.Ioc (-R + (k i : ℝ) * (2 * R / N))
        (-R + ((k i : ℝ) + 1) * (2 * R / N))) = ENNReal.ofReal (2 * R / N) := fun i => by
      rw [Real.volume_Ioc]
      congr 1
      ring
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hh_pos.le]
  have hsub_icc : ∀ k : ι → Fin N, subCell N R k ⊆ boxIcc ι R := fun k y hy i _ => by
    have h1 : y ∈ boxIoc ι R := hunion ▸ Set.mem_biUnion (Finset.mem_univ k) hy
    exact Set.Ioc_subset_Icc_self (h1 i (Set.mem_univ i))
  have hpt_icc : ∀ k : ι → Fin N, subPt N R k ∈ boxIcc ι R := fun k i _ => by
    have hk0 : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
    have hkN : (k i : ℝ) ≤ N := by exact_mod_cast (k i).isLt.le
    have hlo : -R ≤ -R + (k i : ℝ) * (2 * R / N) := by nlinarith
    have hhi : -R + (k i : ℝ) * (2 * R / N) ≤ R := by
      have : (k i : ℝ) * (2 * R / N) ≤ (N : ℝ) * (2 * R / N) :=
        mul_le_mul_of_nonneg_right hkN hh_pos.le
      rw [mul_div_cancel₀ _ hN_pos.ne'] at this
      linarith
    exact ⟨hlo, hhi⟩
  have hdist : ∀ (k : ι → Fin N) (y : ι → ℝ), y ∈ subCell N R k → ‖y - subPt N R k‖ ≤ 2 * R / N := by
    intro k y hy
    refine (pi_norm_le_iff_of_nonneg hh_pos.le).mpr fun i => ?_
    have hi := hy i (Set.mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp only [subPt]
    constructor <;> linarith [hi.1, hi.2]
  have hcomp_icc : IsCompact (boxIcc ι R) := isCompact_univ_pi fun _ => isCompact_Icc
  have hF_int_icc : IntegrableOn F (boxIcc ι R) volume := hF.integrableOn_compact hcomp_icc
  have hF_int : ∀ k : ι → Fin N, IntegrableOn F (subCell N R k) volume := fun k =>
    hF_int_icc.mono_set (hsub_icc k)
  have hint_split : ∫ y in boxIoc ι R, F y = ∑ k : ι → Fin N, ∫ y in subCell N R k, F y := by
    rw [← hunion]
    exact integral_biUnion_finset Finset.univ (fun k _ => hmeas k) hdisj (fun k _ => hF_int k)
  have hconst_int : ∀ k : ι → Fin N,
      ((2 * R / N) ^ Fintype.card ι) • F (subPt N R k) = ∫ _ in subCell N R k, F (subPt N R k) := fun k => by
    rw [setIntegral_const, Measure.real, hvol k, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le _)]
  rw [hint_split]
  simp_rw [hconst_int]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : ι → Fin N,
      ‖(∫ y in subCell N R k, F y) - (∫ _ in subCell N R k, F (subPt N R k))‖ ≤
        (2 * R / N) ^ Fintype.card ι * ε := fun k => by
    have hci : IntegrableOn (fun _ : ι → ℝ => F (subPt N R k)) (subCell N R k) volume :=
      integrableOn_const (hs := by rw [hvol k]; exact ENNReal.ofReal_ne_top) (hC := by simp)
    rw [← integral_sub (hF_int k) hci]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbd : ∀ y ∈ subCell N R k, ‖F y - F (subPt N R k)‖ ≤ ε := fun y hy =>
      hosc y (hsub_icc k hy) (subPt N R k) (hpt_icc k) (hdist k y hy)
    have hle := setIntegral_mono_on ((hF_int k).sub hci).norm
      (integrableOn_const (C := ε) (hs := by rw [hvol k]; exact ENNReal.ofReal_ne_top) (hC := by simp))
      (hmeas k) hbd
    rw [setIntegral_const, Measure.real, hvol k, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le _), smul_eq_mul] at hle
    exact hle
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hN_pos.ne']

def unipBump (ι : Type*) [Fintype ι] (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ι → ℝ) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

def unipEta (ι : Type*) [Fintype ι] (ε : ℝ) (hε : 0 < ε) : (ι → ℝ) → ℝ :=
  (unipBump ι ε hε).normed volume

def unipPhi {ι : Type*} [Fintype ι] (ψ : (ι → ℝ) → ℂ) (ε : ℝ) (hε : 0 < ε) (x : ι → ℝ) : ℂ :=
  ψ x * (unipEta ι ε hε x : ℂ)

def unipMoll {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : UnipotentGroup ι) (ψ : (ι → ℝ) → ℂ) (ε : ℝ) (hε : 0 < ε)
    (g : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  ∫ y : ι → ℝ, unipPhi ψ ε hε (G.mul x (G.inv y)) • g y

theorem contDiff_unipPhi {ι : Type*} [Fintype ι] {ψ : (ι → ℝ) → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (unipPhi ψ ε hε) :=
  hψ_cd.mul (Complex.ofRealCLM.contDiff.comp (unipBump ι ε hε).contDiff_normed)

theorem tsupport_unipPhi_subset {ι : Type*} [Fintype ι] (ψ : (ι → ℝ) → ℂ)
    (ε : ℝ) (hε : 0 < ε) : tsupport (unipPhi ψ ε hε) ⊆ Metric.closedBall 0 ε := by
  have hts : tsupport (unipEta ι ε hε) = Metric.closedBall 0 ε :=
    (unipBump ι ε hε).tsupport_normed_eq (μ := volume)
  rw [← hts]
  refine closure_minimal (fun x hx => subset_tsupport _ ?_) (isClosed_tsupport _)
  intro h0
  exact hx (by simp [unipPhi, h0])

theorem hasCompactSupport_unipPhi {ι : Type*} [Fintype ι] (ψ : (ι → ℝ) → ℂ)
    (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (unipPhi ψ ε hε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (tsupport_unipPhi_subset ψ ε hε))

theorem unipotent_moll_eq_val {ι E : Type uDist}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : UnipotentGroup ι) (ψ : (ι → ℝ) → ℂ)
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_mul : ∀ x y, ψ (G.mul x y) = ψ x * ψ y)
    (hψ_norm : ∀ x, ‖ψ x‖ = 1)
    (m : ℕ) (T : ((ι → ℝ) → E) → ℂ)
    (hT_add : ∀ f g, ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
      T (f + g) = T f + T g)
    (hT_smul : ∀ (c : ℂ) f, ContDiff ℝ ∞ f → HasCompactSupport f → T (c • f) = c * T f)
    (hT_cont : ∀ K : Set (ι → ℝ), IsCompact K →
      ∃ C ≥ 0, ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ K → ‖T f‖ ≤ C * euclidCmNorm m f)
    (hT_eqv : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ a : ι → ℝ,
      T (fun x => f (G.mul x a)) = ψ a * T f)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Λ : E →L[ℂ] ℂ) (hΛ : ∀ v : E, Λ v = T (fun x => unipPhi ψ ε hε x • v))
    (g : (ι → ℝ) → E) (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    T (unipMoll G ψ ε hε g) = Λ (∫ y : ι → ℝ, (ψ y)⁻¹ • g y) := by
  have hψ_ne : ∀ x, ψ x ≠ 0 := fun x h0 => by
    have := hψ_norm x; rw [h0, norm_zero] at this; norm_num at this
  have hψ0 : ψ 0 = 1 := by
    have h := hψ_mul 0 0
    rw [G.mul_zero] at h
    exact mul_left_cancel₀ (hψ_ne 0) (by rw [← h, mul_one])
  have hψ_inv : ∀ x, ψ (G.inv x) = (ψ x)⁻¹ := fun x => by
    have h := hψ_mul (G.inv x) x
    rw [G.inv_mul, hψ0] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hT_sum : ∀ {α : Type uDist} (s : Finset α) (f : α → (ι → ℝ) → E),
      (∀ i ∈ s, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
      T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
    intro α s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (0 : (ι → ℝ) → E) = (0 : ℂ) • (0 : (ι → ℝ) → E) := by simp
      rw [h0, hT_smul 0 0 contDiff_const HasCompactSupport.zero, zero_mul]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs_cd : ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
        have hfn : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := funext fun x => Finset.sum_apply x s f
        rw [hfn]
        exact ContDiff.sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
      have hfs_supp : HasCompactSupport (∑ i ∈ s, f i) :=
        HasCompactSupport.finset_sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).2
      rw [hT_add (f a) (∑ i ∈ s, f i) hfa.1 hfa.2 hfs_cd hfs_supp,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  let K₀ : Set (ι → ℝ) := (fun p : (ι → ℝ) × (ι → ℝ) => G.mul p.1 p.2) ''
    (Metric.closedBall (0 : ι → ℝ) 1 ×ˢ tsupport g)
  have hK₀ : IsCompact K₀ :=
    ((isCompact_closedBall 0 1).prod hg_supp).image G.contDiff_mul.continuous
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : ι → ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  have hsupp_box : tsupport g ⊆ boxIoc ι R := fun y hy i _ => by
    have h1 : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy
    have hi : |y i| ≤ R₀ := (norm_le_pi_norm y i).trans h1
    rw [abs_le] at hi
    dsimp only [R]
    constructor <;> linarith [le_max_left R₀ 0]
  let Φ : (ι → ℝ) → (ι → ℝ) → E := fun x y => unipPhi ψ ε hε (G.mul x (G.inv y)) • g y
  have hΦ_joint : ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → ℝ) => Φ p.1 p.2) :=
    ((contDiff_unipPhi hψ_cd ε hε).comp (G.contDiff_mul.comp (contDiff_fst.prodMk (G.contDiff_inv.comp contDiff_snd)))).smul
      (hg_cd.comp contDiff_snd)
  have hΦ_x_cd : ∀ y, ContDiff ℝ ∞ (fun x => Φ x y) := fun y =>
    hΦ_joint.comp (contDiff_id.prodMk contDiff_const)
  have hΦ_supp_y : ∀ x y, y ∉ tsupport g → Φ x y = 0 := fun x y hy => by
    simp [Φ, image_eq_zero_of_notMem_tsupport hy]
  have hΦ_supp_x : ∀ x y, Φ x y ≠ 0 → x ∈ K₀ := fun x y hne => by
    have h1 : g y ≠ 0 := fun h0 => hne (by simp [Φ, h0])
    have h2 : unipPhi ψ ε hε (G.mul x (G.inv y)) ≠ 0 := fun h0 => hne (by simp [Φ, h0])
    have hu : G.mul x (G.inv y) ∈ Metric.closedBall (0 : ι → ℝ) 1 :=
      Metric.closedBall_subset_closedBall hε1 (tsupport_unipPhi_subset ψ ε hε (subset_tsupport _ h2))
    refine ⟨(G.mul x (G.inv y), y), ⟨hu, subset_tsupport _ h1⟩, ?_⟩
    dsimp only
    rw [G.mul_assoc, G.inv_mul, G.mul_zero]
  have hB : ParamBound volume Set.univ Φ := by
    intro d
    have hder_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
        iteratedFDeriv ℝ d (fun x => Φ x p.2) p.1) := by
      have hswap : ContDiff ℝ ∞ (fun q : (ι → ℝ) × (ι → ℝ) => Φ q.2 q.1) :=
        hΦ_joint.comp (contDiff_snd.prodMk contDiff_fst)
      exact (continuous_iteratedFDeriv_param hswap d).comp (continuous_snd.prodMk continuous_fst)
    have hder_zero : ∀ x y, y ∉ tsupport g → iteratedFDeriv ℝ d (fun x' => Φ x' y) x = 0 := by
      intro x y hy
      have hfn : (fun x' => Φ x' y) = fun _ => (0 : E) := funext fun x' => hΦ_supp_y x' y hy
      rw [hfn, iteratedFDeriv_zero_fun_eq]
    refine ⟨fun x _ => (hder_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      fun x₀ _ => ?_⟩
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod hg_supp).exists_bound_of_continuousOn
      hder_cont.continuousOn
    let M : ℝ := max C 0
    let b : (ι → ℝ) → ℝ := (tsupport g).indicator (fun _ => M)
    have hb_int : Integrable b volume :=
      (integrableOn_const (C := M) (hs := hg_supp.measure_lt_top.ne) (hC := by simp)).integrable_indicator
        (isClosed_tsupport g).measurableSet
    refine ⟨1, zero_lt_one, b, hb_int, Eventually.of_forall fun y x hx => ?_⟩
    by_cases hy : y ∈ tsupport g
    · simp only [b, Set.indicator_of_mem hy]
      exact (hC (x, y) ⟨Metric.ball_subset_closedBall hx, hy⟩).trans (le_max_left C 0)
    · simp only [b, Set.indicator_of_notMem hy, hder_zero x y hy, norm_zero, le_rfl]
  have hmoll_cd : ContDiff ℝ ∞ (unipMoll G ψ ε hε g) :=
    contDiffOn_univ.mp (contDiffOn_paramIntegral isOpen_univ (fun y => (hΦ_x_cd y).contDiffOn) hB)
  have hmoll_tsupp : tsupport (unipMoll G ψ ε hε g) ⊆ K₀ := by
    refine closure_minimal (fun x hx => ?_) hK₀.isClosed
    by_contra hnot
    have h0 : unipMoll G ψ ε hε g x = 0 := by
      have hfn : (fun y => Φ x y) = fun _ => (0 : E) := funext fun y => by
        by_contra hne
        exact hnot (hΦ_supp_x x y hne)
      change ∫ y, Φ x y = 0
      rw [hfn, integral_zero]
    exact hx h0
  have hmoll_deriv : ∀ (d : ℕ) (x : ι → ℝ),
      iteratedFDeriv ℝ d (unipMoll G ψ ε hε g) x =
        ∫ y in boxIoc ι R, iteratedFDeriv ℝ d (fun x' => Φ x' y) x := fun d x => by
    change iteratedFDeriv ℝ d (fun x' => ∫ y, Φ x' y) x = _
    rw [iteratedFDeriv_paramIntegral hΦ_x_cd hB d x]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hnot : y ∉ tsupport g := fun hm => hy (hsupp_box hm)
    have hfn : (fun x' => Φ x' y) = fun _ => (0 : E) := funext fun x' => hΦ_supp_y x' y hnot
    rw [hfn, iteratedFDeriv_zero_fun_eq]
  let SN : ℕ → (ι → ℝ) → E := fun N =>
    ∑ k : ι → Fin N, (((2 * R / N) ^ Fintype.card ι : ℝ) : ℂ) • (fun x => Φ x (subPt N R k))
  have hSN_cd : ∀ N, ContDiff ℝ ∞ (SN N) := fun N => by
    have hfn : SN N = fun x => ∑ k : ι → Fin N,
        (((2 * R / N) ^ Fintype.card ι : ℝ) : ℂ) • Φ x (subPt N R k) := by
      funext x; simp [SN, Finset.sum_apply]
    rw [hfn]
    exact ContDiff.sum fun k _ => contDiff_const.smul (hΦ_x_cd (subPt N R k))
  have hSN_tsupp : ∀ N, tsupport (SN N) ⊆ K₀ := fun N => by
    refine closure_minimal (fun x hx => ?_) hK₀.isClosed
    by_contra hnot
    have h0 : SN N x = 0 := by
      simp only [SN, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hΦ0 : Φ x (subPt N R k) = 0 := by
        by_contra hne
        exact hnot (hΦ_supp_x x (subPt N R k) hne)
      rw [hΦ0, smul_zero]
    exact hx h0
  have hTSN : ∀ N : ℕ,
      T (SN N) = Λ (∑ k : ι → Fin N, ((2 * R / N) ^ Fintype.card ι) •
        ((ψ (subPt N R k))⁻¹ • g (subPt N R k))) := fun N => by
    have hterm_ok : ∀ k : ι → Fin N,
        ContDiff ℝ ∞ ((((2 * R / N) ^ Fintype.card ι : ℝ) : ℂ) • fun x => Φ x (subPt N R k)) ∧
        HasCompactSupport ((((2 * R / N) ^ Fintype.card ι : ℝ) : ℂ) • fun x => Φ x (subPt N R k)) := fun k => by
      refine ⟨(hΦ_x_cd _).const_smul _,
        HasCompactSupport.of_support_subset_isCompact hK₀ fun x hx => ?_⟩
      exact hΦ_supp_x x (subPt N R k) (fun h0 => Function.mem_support.mp hx (by simp [h0]))
    dsimp only [SN]
    rw [hT_sum (α := ι → Fin N) Finset.univ
      (fun k => (((2 * R / N) ^ Fintype.card ι : ℝ) : ℂ) • fun x => Φ x (subPt N R k))
      (fun k _ => hterm_ok k), _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hΦk_supp : HasCompactSupport (fun x => Φ x (subPt N R k)) :=
      HasCompactSupport.of_support_subset_isCompact hK₀ fun x hx =>
        hΦ_supp_x x (subPt N R k) (Function.mem_support.mp hx)
    rw [hT_smul _ _ (hΦ_x_cd _) hΦk_supp]
    have hsh : (fun x => Φ x (subPt N R k)) =
        fun x => (fun z => unipPhi ψ ε hε z • g (subPt N R k)) (G.mul x (G.inv (subPt N R k))) := rfl
    rw [hsh, hT_eqv (fun z => unipPhi ψ ε hε z • g (subPt N R k))
      ((contDiff_unipPhi hψ_cd ε hε).smul contDiff_const)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun z hz =>
        tsupport_unipPhi_subset ψ ε hε (subset_tsupport _ (fun h0 => Function.mem_support.mp hz (by simp [h0]))))
      (G.inv (subPt N R k)),
      hψ_inv, ← hΛ (g (subPt N R k)), ← ofReal_smul_eq,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hTSN_rhs : Tendsto (fun N : ℕ => T (SN (N + 1))) atTop
      (𝓝 (Λ (∫ y : ι → ℝ, (ψ y)⁻¹ • g y))) := by
    simp_rw [hTSN]
    refine Λ.continuous.continuousAt.tendsto.comp ?_
    have hint_eq : (∫ y : ι → ℝ, (ψ y)⁻¹ • g y) = ∫ y in boxIoc ι R, (ψ y)⁻¹ • g y := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      simp [image_eq_zero_of_notMem_tsupport (fun hm => hy (hsupp_box hm))]
    rw [hint_eq, Metric.tendsto_atTop]
    intro δ hδ
    let F0 : (ι → ℝ) → E := fun y => (ψ y)⁻¹ • g y
    have hF0_cont : Continuous F0 :=
      (hψ_cd.continuous.inv₀ hψ_ne).smul hg_cd.continuous
    have huc := (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
      hF0_cont.continuousOn
    have hscale : 0 < (2 * R) ^ Fintype.card ι := by positivity
    obtain ⟨η0, hη0_pos, hη0⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / (2 * (2 * R) ^ Fintype.card ι))
      (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / η0)
    refine ⟨N₀, fun N hN => ?_⟩
    have hstep_lt : 2 * R / (N + 1 : ℕ) < η0 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      have h1 : 2 * R / η0 < (N + 1 : ℕ) := hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
      have h2 := (div_lt_iff₀ hη0_pos).mp h1
      linarith
    rw [dist_comm, dist_eq_norm]
    have happrox := box_riemann_approx (ι := ι) hR (Nat.succ_pos N) hF0_cont.continuousOn
      (by positivity : (0 : ℝ) ≤ δ / (2 * (2 * R) ^ Fintype.card ι))
      (fun y₁ hy₁ y₂ hy₂ hdist => by
        have hd : dist y₁ y₂ < η0 := by rw [dist_eq_norm]; exact hdist.trans_lt hstep_lt
        have hlt := hη0 y₁ hy₁ y₂ hy₂ hd
        rw [dist_eq_norm] at hlt
        exact hlt.le)
    calc ‖(∫ y in boxIoc ι R, F0 y) -
            ∑ k : ι → Fin (N + 1), ((2 * R / (N + 1 : ℕ)) ^ Fintype.card ι) • F0 (subPt (N + 1) R k)‖
        ≤ (2 * R) ^ Fintype.card ι * (δ / (2 * (2 * R) ^ Fintype.card ι)) := happrox
      _ = δ / 2 := by field_simp [hscale.ne']
      _ < δ := half_lt_self hδ
  have hTSN_lhs : Tendsto (fun N : ℕ => T (SN (N + 1))) atTop (𝓝 (T (unipMoll G ψ ε hε g))) := by
    obtain ⟨C_T, hC_T, hT_bd⟩ := hT_cont K₀ hK₀
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hder_joint : ∀ d : ℕ, Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
        iteratedFDeriv ℝ d (fun x' => Φ x' p.2) p.1) := fun d => by
      have hswap : ContDiff ℝ ∞ (fun q : (ι → ℝ) × (ι → ℝ) => Φ q.2 q.1) :=
        hΦ_joint.comp (contDiff_snd.prodMk contDiff_fst)
      exact (continuous_iteratedFDeriv_param hswap d).comp (continuous_snd.prodMk continuous_fst)
    have hscale : 0 < (2 * R) ^ Fintype.card ι := by positivity
    let ε0 : ℝ := δ / (2 * (C_T + 1) * (m + 1 : ℝ) * (2 * R) ^ Fintype.card ι)
    have hε0_pos : 0 < ε0 := by positivity
    have hη_ex : ∀ d : Fin (m + 1), ∃ ηd > 0,
        ∀ x ∈ K₀, ∀ y₁ ∈ boxIcc ι R, ∀ y₂ ∈ boxIcc ι R, ‖y₁ - y₂‖ < ηd →
          ‖iteratedFDeriv ℝ d.val (fun x' => Φ x' y₁) x -
            iteratedFDeriv ℝ d.val (fun x' => Φ x' y₂) x‖ ≤ ε0 := fun d => by
      have hcomp : IsCompact (K₀ ×ˢ boxIcc ι R) :=
        hK₀.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have huc := hcomp.uniformContinuousOn_of_continuous (hder_joint d.val).continuousOn
      obtain ⟨ηd, hηd_pos, hηd⟩ := Metric.uniformContinuousOn_iff.mp huc ε0 hε0_pos
      refine ⟨ηd, hηd_pos, fun x hx y₁ hy₁ y₂ hy₂ hdist => ?_⟩
      have hpd : dist (x, y₁) (x, y₂) < ηd := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact hdist
      have hlt := hηd (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩ hpd
      rw [dist_eq_norm] at hlt
      exact hlt.le
    choose ηd hηd_pos hηd_bd using hη_ex
    let ηmin : ℝ := (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty ηd
    have hηmin_pos : 0 < ηmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun d _ => hηd_pos d
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / ηmin)
    refine ⟨N₀, fun N hN => ?_⟩
    have hstep_lt : 2 * R / (N + 1 : ℕ) < ηmin := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      have h1 : 2 * R / ηmin < (N + 1 : ℕ) := hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
      have h2 := (div_lt_iff₀ hηmin_pos).mp h1
      linarith
    have hdiff_cd : ContDiff ℝ ∞ (unipMoll G ψ ε hε g - SN (N + 1)) := hmoll_cd.sub (hSN_cd (N + 1))
    have hdiff_tsupp : tsupport (unipMoll G ψ ε hε g - SN (N + 1)) ⊆ K₀ := by
      refine closure_minimal (fun x hx => ?_) hK₀.isClosed
      by_contra hnot
      have h1 : unipMoll G ψ ε hε g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (hmoll_tsupp hm))
      have h2 : SN (N + 1) x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (hSN_tsupp (N + 1) hm))
      exact hx (by simp [h1, h2])
    have hT_sub : T (unipMoll G ψ ε hε g) - T (SN (N + 1)) = T (unipMoll G ψ ε hε g - SN (N + 1)) := by
      have hadd : unipMoll G ψ ε hε g = (unipMoll G ψ ε hε g - SN (N + 1)) + SN (N + 1) := by funext x; simp
      have h1 := hT_add (unipMoll G ψ ε hε g - SN (N + 1)) (SN (N + 1)) hdiff_cd
        (HasCompactSupport.of_support_subset_isCompact hK₀ ((subset_tsupport _).trans hdiff_tsupp))
        (hSN_cd (N + 1))
        (HasCompactSupport.of_support_subset_isCompact hK₀ ((subset_tsupport _).trans (hSN_tsupp (N + 1))))
      rw [← hadd] at h1
      exact sub_eq_of_eq_add h1
    rw [dist_comm, dist_eq_norm, hT_sub]
    refine (hT_bd _ hdiff_cd hdiff_tsupp).trans_lt ?_
    have hcm_le : euclidCmNorm m (unipMoll G ψ ε hε g - SN (N + 1)) ≤
        (m + 1 : ℝ) * ((2 * R) ^ Fintype.card ι * ε0) := by
      unfold euclidCmNorm
      have hcard : (m + 1 : ℝ) * ((2 * R) ^ Fintype.card ι * ε0) =
          ∑ _ ∈ Finset.range (m + 1), ((2 * R) ^ Fintype.card ι * ε0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [hcard]
      refine Finset.sum_le_sum fun d hd => ciSup_le fun x => ?_
      have hdm : d < m + 1 := Finset.mem_range.mp hd
      by_cases hx : x ∈ K₀
      · have hsub_fd : iteratedFDeriv ℝ d (unipMoll G ψ ε hε g - SN (N + 1)) x =
            iteratedFDeriv ℝ d (unipMoll G ψ ε hε g) x - iteratedFDeriv ℝ d (SN (N + 1)) x :=
          iteratedFDeriv_sub_apply (hmoll_cd.contDiffAt.of_le (by simp))
            ((hSN_cd (N + 1)).contDiffAt.of_le (by simp))
        have hSN_fd : iteratedFDeriv ℝ d (SN (N + 1)) x =
            ∑ k : ι → Fin (N + 1), ((2 * R / (N + 1 : ℕ)) ^ Fintype.card ι) •
              iteratedFDeriv ℝ d (fun x' => Φ x' (subPt (N + 1) R k)) x := by
          have hfn : SN (N + 1) = ∑ k : ι → Fin (N + 1),
              fun x' => ((2 * R / (N + 1 : ℕ)) ^ Fintype.card ι) • Φ x' (subPt (N + 1) R k) := by
            funext x'
            simp only [SN, Finset.sum_apply, Pi.smul_apply]
            exact Finset.sum_congr rfl fun k _ => ofReal_smul_eq _ _
          rw [hfn, iteratedFDeriv_sum_apply fun k _ =>
            ((hΦ_x_cd _).const_smul _).contDiffAt.of_le (by simp)]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact iteratedFDeriv_const_smul_apply ((hΦ_x_cd _).contDiffAt.of_le (by simp))
        rw [hsub_fd, hmoll_deriv d x, hSN_fd]
        have hηle : ηmin ≤ ηd ⟨d, hdm⟩ := Finset.inf'_le ηd (Finset.mem_univ ⟨d, hdm⟩)
        exact box_riemann_approx (ι := ι) hR (Nat.succ_pos N)
          ((hder_joint d).comp (continuous_const.prodMk continuous_id)).continuousOn hε0_pos.le
          (fun y₁ hy₁ y₂ hy₂ hdist => hηd_bd ⟨d, hdm⟩ x hx y₁ hy₁ y₂ hy₂ (hdist.trans_lt (hstep_lt.trans_le hηle)))
      · have hev : (unipMoll G ψ ε hε g - SN (N + 1)) =ᶠ[𝓝 x] fun _ => (0 : E) := by
          filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hx] with x' hx'
          exact image_eq_zero_of_notMem_tsupport (fun hm => hx' (hdiff_tsupp hm))
        rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero_fun_eq, norm_zero]
        positivity
    calc C_T * euclidCmNorm m (unipMoll G ψ ε hε g - SN (N + 1))
        ≤ C_T * ((m + 1 : ℝ) * ((2 * R) ^ Fintype.card ι * ε0)) := mul_le_mul_of_nonneg_left hcm_le hC_T
      _ ≤ (C_T + 1) * ((m + 1 : ℝ) * ((2 * R) ^ Fintype.card ι * ε0)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 2 := by
          dsimp only [ε0]
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          have hC1 : C_T + 1 ≠ 0 := by positivity
          field_simp [hC1, hm1, hscale.ne']
      _ < δ := half_lt_self hδ
  exact tendsto_nhds_unique hTSN_lhs hTSN_rhs

theorem unipotent_moll_tendsto {ι E : Type uDist}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : UnipotentGroup ι) (ψ : (ι → ℝ) → ℂ)
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_mul : ∀ x y, ψ (G.mul x y) = ψ x * ψ y)
    (hψ_norm : ∀ x, ‖ψ x‖ = 1)
    (m : ℕ) (T : ((ι → ℝ) → E) → ℂ)
    (hT_add : ∀ f g, ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
      T (f + g) = T f + T g)
    (hT_cont : ∀ K : Set (ι → ℝ), IsCompact K →
      ∃ C ≥ 0, ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ K → ‖T f‖ ≤ C * euclidCmNorm m f)
    (g : (ι → ℝ) → E) (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun k : ℕ => T (unipMoll G ψ (1 / (k + 1 : ℝ)) (by positivity) g)) atTop (𝓝 (T g)) := by
  have hψ_ne : ∀ x, ψ x ≠ 0 := fun x h0 => by
    have := hψ_norm x; rw [h0, norm_zero] at this; norm_num at this
  have hψ0 : ψ 0 = 1 := by
    have h := hψ_mul 0 0
    rw [G.mul_zero] at h
    exact mul_left_cancel₀ (hψ_ne 0) (by rw [← h, mul_one])
  let K₀ : Set (ι → ℝ) := (fun p : (ι → ℝ) × (ι → ℝ) => G.mul p.1 p.2) ''
    (Metric.closedBall (0 : ι → ℝ) 1 ×ˢ tsupport g)
  have hK₀ : IsCompact K₀ :=
    ((isCompact_closedBall 0 1).prod hg_supp).image G.contDiff_mul.continuous
  have hg_sub_K₀ : tsupport g ⊆ K₀ := fun x hx =>
    ⟨(0, x), ⟨Metric.mem_closedBall_self zero_le_one, hx⟩, G.zero_mul x⟩
  obtain ⟨C_T, hC_T, hT_bd⟩ := hT_cont K₀ hK₀
  let Ψ : (ι → ℝ) × (ι → ℝ) → E := fun p => ψ p.1 • g (G.mul (G.inv p.1) p.2)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    (hψ_cd.comp contDiff_fst).smul
      (hg_cd.comp (G.contDiff_mul.comp ((G.contDiff_inv.comp contDiff_fst).prodMk contDiff_snd)))
  have hΨ_u_cd : ∀ u, ContDiff ℝ ∞ (fun x => Ψ (u, x)) := fun u =>
    hΨ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hΨ0 : (fun x => Ψ (0, x)) = g := by
    funext x
    have hinv0 : G.inv 0 = 0 := by
      calc G.inv 0 = G.mul (G.inv 0) 0 := (G.mul_zero _).symm
        _ = 0 := G.inv_mul 0
    simp [Ψ, hψ0, hinv0, G.zero_mul]
  have hmoll_rew : ∀ (ε : ℝ) (hε : 0 < ε) (x : ι → ℝ),
      unipMoll G ψ ε hε g x = ∫ u : ι → ℝ, unipEta ι ε hε u • Ψ (u, x) := fun ε hε x => by
    let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
      { toFun := fun y => G.mul x (G.inv y)
        invFun := fun u => G.mul (G.inv u) x
        left_inv := fun y => by
          dsimp only
          rw [G.inv_mul_rev, G.inv_inv, G.mul_assoc, G.inv_mul, G.mul_zero]
        right_inv := fun u => by
          dsimp only
          rw [G.inv_mul_rev, G.inv_inv, ← G.mul_assoc, G.mul_inv, G.zero_mul]
        measurable_toFun :=
          (G.contDiff_mul.continuous.comp (continuous_const.prodMk G.contDiff_inv.continuous)).measurable
        measurable_invFun :=
          (G.contDiff_mul.continuous.comp (G.contDiff_inv.continuous.prodMk continuous_const)).measurable }
    have hmp : MeasurePreserving e volume volume := (G.mp_mul_left x).comp G.mp_inv
    have hchange := hmp.integral_comp' (g := fun u => unipEta ι ε hε u • Ψ (u, x))
    rw [← hchange]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hleft : G.mul (G.inv (G.mul x (G.inv y))) x = y := e.left_inv y
    dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Ψ, unipPhi]
    rw [hleft, ← ofReal_smul_eq, smul_smul, mul_comm]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε0 : ℝ := δ / (2 * (C_T + 1) * (m + 1 : ℝ))
  have hε0_pos : 0 < ε0 := by positivity
  have hη_ex : ∀ d : Fin (m + 1), ∃ ηd > 0,
      ∀ u ∈ Metric.closedBall (0 : ι → ℝ) 1, ‖u‖ ≤ ηd → ∀ x ∈ K₀,
        ‖iteratedFDeriv ℝ d.val (fun x' => Ψ (u, x')) x - iteratedFDeriv ℝ d.val g x‖ ≤ ε0 := fun d => by
    have hder := continuous_iteratedFDeriv_param hΨ_cd d.val
    have hcomp : IsCompact (Metric.closedBall (0 : ι → ℝ) 1 ×ˢ K₀) :=
      (isCompact_closedBall 0 1).prod hK₀
    have huc := hcomp.uniformContinuousOn_of_continuous hder.continuousOn
    obtain ⟨ηd, hηd_pos, hηd⟩ := Metric.uniformContinuousOn_iff.mp huc ε0 hε0_pos
    refine ⟨ηd / 2, by positivity, fun u hu hule x hx => ?_⟩
    have hpd : dist (u, x) (0, x) < ηd := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]
      linarith
    have hlt := hηd (u, x) ⟨hu, hx⟩ (0, x) ⟨Metric.mem_closedBall_self zero_le_one, hx⟩ hpd
    rw [dist_eq_norm] at hlt
    simpa only [hΨ0] using hlt.le
  choose ηd hηd_pos hηd_bd using hη_ex
  let ηmin : ℝ := (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty ηd
  have hηmin_pos : 0 < ηmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun d _ => hηd_pos d
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / ηmin)
  refine ⟨K₁, fun k hk => ?_⟩
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hε_le : ε ≤ ηmin := by
    have h1 : 1 / ηmin < (k + 1 : ℝ) := hK₁.trans_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
    have h2 := (div_lt_iff₀ hηmin_pos).mp h1
    dsimp only [ε]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    linarith
  have hΘ_swap : ContDiff ℝ ∞ (fun q : (ι → ℝ) × (ι → ℝ) => unipEta ι ε hε q.1 • Ψ (q.1, q.2)) :=
    ((unipBump ι ε hε).contDiff_normed.comp contDiff_fst).smul hΨ_cd
  have hΘ_x_cd : ∀ u, ContDiff ℝ ∞ (fun x => unipEta ι ε hε u • Ψ (u, x)) := fun u => by
    change ContDiff ℝ ∞ ((fun q : (ι → ℝ) × (ι → ℝ) => unipEta ι ε hε q.1 • Ψ (q.1, q.2)) ∘
      fun x : ι → ℝ => (u, x))
    exact hΘ_swap.comp (contDiff_const.prodMk contDiff_id)
  have hη_tsupp : tsupport (unipEta ι ε hε) = Metric.closedBall 0 ε :=
    (unipBump ι ε hε).tsupport_normed_eq
  have hBΘ : ParamBound volume Set.univ (fun x u => unipEta ι ε hε u • Ψ (u, x)) := by
    intro d
    have hder_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
        iteratedFDeriv ℝ d (fun x' => unipEta ι ε hε p.2 • Ψ (p.2, x')) p.1) := by
      change Continuous ((fun q : (ι → ℝ) × (ι → ℝ) =>
        iteratedFDeriv ℝ d (fun x' => unipEta ι ε hε q.1 • Ψ (q.1, x')) q.2) ∘
        fun p : (ι → ℝ) × (ι → ℝ) => (p.2, p.1))
      exact (continuous_iteratedFDeriv_param hΘ_swap d).comp (continuous_snd.prodMk continuous_fst)
    refine ⟨fun x _ => (hder_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
      fun x₀ _ => ?_⟩
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod (isCompact_closedBall (0 : ι → ℝ) ε)).exists_bound_of_continuousOn
      hder_cont.continuousOn
    let M : ℝ := max C 0
    let b : (ι → ℝ) → ℝ := (Metric.closedBall (0 : ι → ℝ) ε).indicator (fun _ => M)
    have hb_int : Integrable b volume :=
      (integrableOn_const (C := M) (hs := (isCompact_closedBall 0 ε).measure_lt_top.ne) (hC := by simp)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine ⟨1, zero_lt_one, b, hb_int, Eventually.of_forall fun u x hx => ?_⟩
    by_cases hu : u ∈ Metric.closedBall (0 : ι → ℝ) ε
    · simp only [b, Set.indicator_of_mem hu]
      exact (hC (x, u) ⟨Metric.ball_subset_closedBall hx, hu⟩).trans (le_max_left C 0)
    · have hη0 : unipEta ι ε hε u = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hη_tsupp])
      have hfn : (fun x' => unipEta ι ε hε u • Ψ (u, x')) = fun _ => (0 : E) := funext fun x' => by simp [hη0]
      simp only [b, Set.indicator_of_notMem hu, hfn, iteratedFDeriv_zero_fun_eq, norm_zero, le_rfl]
  have hmoll_eq_int : unipMoll G ψ ε hε g = fun x => ∫ u, unipEta ι ε hε u • Ψ (u, x) :=
    funext fun x => hmoll_rew ε hε x
  have hmoll_cd : ContDiff ℝ ∞ (unipMoll G ψ ε hε g) := by
    rw [hmoll_eq_int]
    exact contDiffOn_univ.mp (contDiffOn_paramIntegral isOpen_univ (fun u => (hΘ_x_cd u).contDiffOn) hBΘ)
  have hmoll_tsupp : tsupport (unipMoll G ψ ε hε g) ⊆ K₀ := by
    refine closure_minimal (fun x hx => ?_) hK₀.isClosed
    by_contra hnot
    have h0 : unipMoll G ψ ε hε g x = 0 := by
      rw [hmoll_rew ε hε x]
      have hfn : (fun u => unipEta ι ε hε u • Ψ (u, x)) = fun _ => (0 : E) := funext fun u => by
        by_cases hu : u ∈ Metric.closedBall (0 : ι → ℝ) ε
        · have hnotg : G.mul (G.inv u) x ∉ tsupport g := by
            intro hm
            have hu1 : u ∈ Metric.closedBall (0 : ι → ℝ) 1 := Metric.closedBall_subset_closedBall hε1 hu
            refine hnot ⟨(u, G.mul (G.inv u) x), ⟨hu1, hm⟩, ?_⟩
            dsimp only
            rw [← G.mul_assoc, G.mul_inv, G.zero_mul]
          simp [Ψ, image_eq_zero_of_notMem_tsupport hnotg]
        · simp [image_eq_zero_of_notMem_tsupport (by rwa [hη_tsupp] : u ∉ tsupport (unipEta ι ε hε))]
      rw [hfn, integral_zero]
    exact hx h0
  have hdiff_cd : ContDiff ℝ ∞ (unipMoll G ψ ε hε g - g) := hmoll_cd.sub hg_cd
  have hdiff_tsupp : tsupport (unipMoll G ψ ε hε g - g) ⊆ K₀ := by
    refine closure_minimal (fun x hx => ?_) hK₀.isClosed
    by_contra hnot
    have h1 : unipMoll G ψ ε hε g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (hmoll_tsupp hm))
    have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnot (hg_sub_K₀ hm))
    exact hx (by simp [h1, h2])
  have hT_sub : T (unipMoll G ψ ε hε g) - T g = T (unipMoll G ψ ε hε g - g) := by
    have hadd : unipMoll G ψ ε hε g = (unipMoll G ψ ε hε g - g) + g := by funext x; simp
    have h1 := hT_add (unipMoll G ψ ε hε g - g) g hdiff_cd
      (HasCompactSupport.of_support_subset_isCompact hK₀ ((subset_tsupport _).trans hdiff_tsupp))
      hg_cd hg_supp
    rw [← hadd] at h1
    exact sub_eq_of_eq_add h1
  rw [dist_eq_norm, hT_sub]
  refine (hT_bd _ hdiff_cd hdiff_tsupp).trans_lt ?_
  have hcm_le : euclidCmNorm m (unipMoll G ψ ε hε g - g) ≤ (m + 1 : ℝ) * ε0 := by
    unfold euclidCmNorm
    have hcard : (m + 1 : ℝ) * ε0 = ∑ _ ∈ Finset.range (m + 1), ε0 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [hcard]
    refine Finset.sum_le_sum fun d hd => ciSup_le fun x => ?_
    have hdm : d < m + 1 := Finset.mem_range.mp hd
    by_cases hx : x ∈ K₀
    · have hsub_fd : iteratedFDeriv ℝ d (unipMoll G ψ ε hε g - g) x =
          iteratedFDeriv ℝ d (unipMoll G ψ ε hε g) x - iteratedFDeriv ℝ d g x :=
        iteratedFDeriv_sub_apply (hmoll_cd.contDiffAt.of_le (by simp)) (hg_cd.contDiffAt.of_le (by simp))
      have h1 : iteratedFDeriv ℝ d (unipMoll G ψ ε hε g) x =
          ∫ u, unipEta ι ε hε u • iteratedFDeriv ℝ d (fun x' => Ψ (u, x')) x := by
        rw [hmoll_eq_int, iteratedFDeriv_paramIntegral hΘ_x_cd hBΘ d x]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        exact iteratedFDeriv_const_smul_apply ((hΨ_u_cd u).contDiffAt.of_le (by simp))
      have h2 : iteratedFDeriv ℝ d g x = ∫ u, unipEta ι ε hε u • iteratedFDeriv ℝ d g x :=
        ((unipBump ι ε hε).integral_normed_smul volume (iteratedFDeriv ℝ d g x)).symm
      have hint1 : Integrable (fun u => unipEta ι ε hε u • iteratedFDeriv ℝ d (fun x' => Ψ (u, x')) x) volume := by
        obtain ⟨δ1, hδ1, b1, hb1, hbd1⟩ := (hBΘ d).2 x (Set.mem_univ x)
        have heq : (fun u => unipEta ι ε hε u • iteratedFDeriv ℝ d (fun x' => Ψ (u, x')) x) =
            fun u => iteratedFDeriv ℝ d (fun x' => unipEta ι ε hε u • Ψ (u, x')) x :=
          funext fun u => (iteratedFDeriv_const_smul_apply ((hΨ_u_cd u).contDiffAt.of_le (by simp))).symm
        rw [heq]
        exact hb1.mono' ((hBΘ d).1 x (Set.mem_univ x))
          (hbd1.mono fun u hu => hu x (Metric.mem_ball_self hδ1))
      have hint2 : Integrable (fun u => unipEta ι ε hε u • iteratedFDeriv ℝ d g x) volume :=
        ((unipBump ι ε hε).integrable_normed).smul_const _
      rw [hsub_fd, h1, h2, ← integral_sub hint1 hint2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ u : ι → ℝ,
          ‖unipEta ι ε hε u • iteratedFDeriv ℝ d (fun x' => Ψ (u, x')) x -
            unipEta ι ε hε u • iteratedFDeriv ℝ d g x‖ ≤ unipEta ι ε hε u * ε0 := fun u => by
        rw [← smul_sub, norm_smul,
          Real.norm_of_nonneg (show 0 ≤ unipEta ι ε hε u from (unipBump ι ε hε).nonneg_normed u)]
        by_cases hu : u ∈ Metric.closedBall (0 : ι → ℝ) ε
        · have hule : ‖u‖ ≤ ηd ⟨d, hdm⟩ := by
            have h1 : ‖u‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
            exact h1.trans (hε_le.trans (Finset.inf'_le ηd (Finset.mem_univ ⟨d, hdm⟩)))
          exact mul_le_mul_of_nonneg_left
            (hηd_bd ⟨d, hdm⟩ u (Metric.closedBall_subset_closedBall hε1 hu) hule x hx)
            ((unipBump ι ε hε).nonneg_normed u)
        · have h0 : unipEta ι ε hε u = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hη_tsupp])
          rw [h0, zero_mul, zero_mul]
      have hle := integral_mono (hint1.sub hint2).norm
        (((unipBump ι ε hε).integrable_normed).mul_const ε0) hpt
      rwa [integral_mul_const, (unipBump ι ε hε).integral_normed, one_mul] at hle
    · have hev : (unipMoll G ψ ε hε g - g) =ᶠ[𝓝 x] fun _ => (0 : E) := by
        filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hx] with x' hx'
        exact image_eq_zero_of_notMem_tsupport (fun hm => hx' (hdiff_tsupp hm))
      rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero_fun_eq, norm_zero]
      exact hε0_pos.le
  calc C_T * euclidCmNorm m (unipMoll G ψ ε hε g - g)
      ≤ C_T * ((m + 1 : ℝ) * ε0) := mul_le_mul_of_nonneg_left hcm_le hC_T
    _ ≤ (C_T + 1) * ((m + 1 : ℝ) * ε0) := by nlinarith [hε0_pos]
    _ = δ / 2 := by
        dsimp only [ε0]
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have hC1 : C_T + 1 ≠ 0 := by positivity
        field_simp [hC1, hm1]
    _ < δ := half_lt_self hδ

theorem unipotent_right_equiv_dist_unique {ι E : Type uDist}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : UnipotentGroup ι) (ψ : (ι → ℝ) → ℂ)
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_mul : ∀ x y, ψ (G.mul x y) = ψ x * ψ y)
    (hψ_norm : ∀ x, ‖ψ x‖ = 1)
    (m : ℕ) (T : ((ι → ℝ) → E) → ℂ)
    (hT_add : ∀ f g, ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ g → HasCompactSupport g →
      T (f + g) = T f + T g)
    (hT_smul : ∀ (c : ℂ) f, ContDiff ℝ ∞ f → HasCompactSupport f → T (c • f) = c * T f)
    (hT_cont : ∀ K : Set (ι → ℝ), IsCompact K →
      ∃ C ≥ 0, ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ K → ‖T f‖ ≤ C * euclidCmNorm m f)
    (hT_eqv : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ a : ι → ℝ,
      T (fun x => f (G.mul x a)) = ψ a * T f) :
    ∃ Λ : E →L[ℂ] ℂ, ∀ g : (ι → ℝ) → E, ContDiff ℝ ∞ g → HasCompactSupport g →
      T g = Λ (∫ y : ι → ℝ, (ψ y)⁻¹ • g y) := by
  have hψ_ne : ∀ x, ψ x ≠ 0 := fun x h0 => by
    have := hψ_norm x; rw [h0, norm_zero] at this; norm_num at this
  have hmkΛ : ∀ (ε : ℝ) (hε : 0 < ε), ∃ Λ : E →L[ℂ] ℂ,
      ∀ v : E, Λ v = T (fun x => unipPhi ψ ε hε x • v) := fun ε hε => by
    obtain ⟨C, hC, hbd⟩ := hT_cont (Metric.closedBall 0 ε) (isCompact_closedBall 0 ε)
    have hsmul_cd : ∀ v : E, ContDiff ℝ ∞ (fun x => unipPhi ψ ε hε x • v) := fun v =>
      (contDiff_unipPhi hψ_cd ε hε).smul contDiff_const
    have hsmul_tsupp : ∀ v : E, tsupport (fun x => unipPhi ψ ε hε x • v) ⊆ Metric.closedBall 0 ε := fun v =>
      (closure_minimal (fun x hx => subset_tsupport _ (fun h0 => Function.mem_support.mp hx (by simp [h0])))
        (isClosed_tsupport _)).trans (tsupport_unipPhi_subset ψ ε hε)
    have hsmul_supp : ∀ v : E, HasCompactSupport (fun x => unipPhi ψ ε hε x • v) := fun v =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
        ((subset_tsupport _).trans (hsmul_tsupp v))
    let LM : E →ₗ[ℂ] ℂ :=
      { toFun := fun v => T (fun x => unipPhi ψ ε hε x • v)
        map_add' := fun v w => by
          have heq : (fun x => unipPhi ψ ε hε x • (v + w)) =
              (fun x => unipPhi ψ ε hε x • v) + (fun x => unipPhi ψ ε hε x • w) := by
            funext x; simp [smul_add]
          rw [heq, hT_add _ _ (hsmul_cd v) (hsmul_supp v) (hsmul_cd w) (hsmul_supp w)]
        map_smul' := fun c v => by
          have heq : (fun x => unipPhi ψ ε hε x • (c • v)) = c • (fun x => unipPhi ψ ε hε x • v) := by
            funext x
            dsimp only [Pi.smul_apply]
            rw [smul_comm]
          rw [heq, hT_smul c _ (hsmul_cd v) (hsmul_supp v), RingHom.id_apply, smul_eq_mul] }
    have hnorm_le : ∀ v : E, ‖LM v‖ ≤ (C * euclidCmNorm m (unipPhi ψ ε hε)) * ‖v‖ := fun v => by
      refine (hbd _ (hsmul_cd v) (hsmul_tsupp v)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      unfold euclidCmNorm
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ciSup_le fun x => ?_
      let Lv : ℂ →L[ℝ] E := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v).restrictScalars ℝ
      have hLv_norm : ‖Lv‖ ≤ ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z => by
          change ‖z • v‖ ≤ ‖v‖ * ‖z‖
          rw [norm_smul, mul_comm]
      have hcomp : (fun y => unipPhi ψ ε hε y • v) = Lv ∘ unipPhi ψ ε hε := by funext y; simp [Lv]
      have h1 : ‖iteratedFDeriv ℝ d (Lv ∘ unipPhi ψ ε hε) x‖ ≤
          ‖Lv‖ * ‖iteratedFDeriv ℝ d (unipPhi ψ ε hε) x‖ :=
        Lv.norm_iteratedFDeriv_comp_left ((contDiff_unipPhi hψ_cd ε hε).contDiffAt) (n := d) (by simp)
      have h2 : ‖iteratedFDeriv ℝ d (unipPhi ψ ε hε) x‖ ≤
          ⨆ y : ι → ℝ, ‖iteratedFDeriv ℝ d (unipPhi ψ ε hε) y‖ :=
        le_ciSup (bddAbove_norm_iteratedFDeriv_of_compactSupport
          (contDiff_unipPhi hψ_cd ε hε) (hasCompactSupport_unipPhi ψ ε hε) d) x
      rw [hcomp]
      calc ‖iteratedFDeriv ℝ d (Lv ∘ unipPhi ψ ε hε) x‖
          ≤ ‖Lv‖ * ‖iteratedFDeriv ℝ d (unipPhi ψ ε hε) x‖ := h1
        _ ≤ ‖v‖ * ⨆ y : ι → ℝ, ‖iteratedFDeriv ℝ d (unipPhi ψ ε hε) y‖ :=
            mul_le_mul hLv_norm h2 (norm_nonneg _) (norm_nonneg v)
        _ = (⨆ y : ι → ℝ, ‖iteratedFDeriv ℝ d (unipPhi ψ ε hε) y‖) * ‖v‖ := mul_comm _ _
    exact ⟨LM.mkContinuous (C * euclidCmNorm m (unipPhi ψ ε hε)) hnorm_le, fun _ => rfl⟩
  choose Λ hΛ using hmkΛ
  refine ⟨Λ 1 zero_lt_one, fun g hg_cd hg_supp => ?_⟩
  let v : E := ∫ y : ι → ℝ, (ψ y)⁻¹ • g y
  have hΛ_tendsto : Tendsto (fun k : ℕ => Λ (1 / (k + 1 : ℝ)) (by positivity) v) atTop
      (𝓝 (Λ 1 zero_lt_one v)) := by
    let gv : (ι → ℝ) → E := fun x => unipPhi ψ 1 zero_lt_one x • v
    have hgv_cd : ContDiff ℝ ∞ gv := (contDiff_unipPhi hψ_cd 1 zero_lt_one).smul contDiff_const
    have hgv_supp : HasCompactSupport gv :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx =>
        tsupport_unipPhi_subset ψ 1 zero_lt_one (subset_tsupport _ (fun h0 => Function.mem_support.mp hx (by simp [gv, h0])))
    have hgv_int : ∫ y : ι → ℝ, (ψ y)⁻¹ • gv y = v := by
      have heq : (fun y => (ψ y)⁻¹ • gv y) = fun y => unipEta ι 1 zero_lt_one y • v := by
        funext y
        dsimp only [gv, unipPhi]
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hψ_ne y), one_mul, ofReal_smul_eq]
      rw [heq]
      exact (unipBump ι 1 zero_lt_one).integral_normed_smul volume v
    have h1 := unipotent_moll_tendsto G ψ hψ_cd hψ_mul hψ_norm m T hT_add hT_cont gv hgv_cd hgv_supp
    have heq_k : ∀ k : ℕ, T (unipMoll G ψ (1 / (k + 1 : ℝ)) (by positivity) gv) =
        Λ (1 / (k + 1 : ℝ)) (by positivity) v := fun k => by
      rw [unipotent_moll_eq_val G ψ hψ_cd hψ_mul hψ_norm m T hT_add hT_smul hT_cont hT_eqv
        (1 / (k + 1 : ℝ)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
        (Λ (1 / (k + 1 : ℝ)) (by positivity)) (hΛ _ _) gv hgv_cd hgv_supp, hgv_int]
    simp_rw [heq_k] at h1
    rwa [hΛ 1 zero_lt_one v]
  have h2 := unipotent_moll_tendsto G ψ hψ_cd hψ_mul hψ_norm m T hT_add hT_cont g hg_cd hg_supp
  have heq_g : ∀ k : ℕ, T (unipMoll G ψ (1 / (k + 1 : ℝ)) (by positivity) g) =
      Λ (1 / (k + 1 : ℝ)) (by positivity) v := fun k =>
    unipotent_moll_eq_val G ψ hψ_cd hψ_mul hψ_norm m T hT_add hT_smul hT_cont hT_eqv
      (1 / (k + 1 : ℝ)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      (Λ (1 / (k + 1 : ℝ)) (by positivity)) (hΛ _ _) g hg_cd hg_supp
  simp_rw [heq_g] at h2
  exact tendsto_nhds_unique h2 hΛ_tendsto

end DistributionTools

section LeftPPartition

variable {n r : ℕ}

def KPsub (blk : Fin n → Fin r) : Subgroup (GL (Fin n) ℝ) := Psub blk ⊓ Ksub n

theorem isClosed_Psub (blk : Fin n → Fin r) : IsClosed (Psub blk : Set (GL (Fin n) ℝ)) := by
  have heq : (Psub blk : Set (GL (Fin n) ℝ)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : blk j < blk i),
        {g : GL (Fin n) ℝ | (g : Matrix (Fin n) (Fin n) ℝ) i j = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem isCompact_KPsub (blk : Fin n → Fin r) : IsCompact (KPsub blk : Set (GL (Fin n) ℝ)) :=
  isCompact_Ksub.inter_left (isClosed_Psub blk)

instance compactSpace_KPsub (blk : Fin n → Fin r) : CompactSpace (KPsub blk) :=
  isCompact_iff_compactSpace.mp (isCompact_KPsub blk)

instance polishSpace_KPsub (blk : Fin n → Fin r) : PolishSpace (KPsub blk) :=
  (isCompact_KPsub blk).isClosed.polishSpace

def haarKP (blk : Fin n → Fin r) : Measure (KPsub blk) := haarMeasure ⊤

instance isHaarMeasure_haarKP (blk : Fin n → Fin r) : IsHaarMeasure (haarKP blk) :=
  isHaarMeasure_haarMeasure _

instance isProbabilityMeasure_haarKP (blk : Fin n → Fin r) : IsProbabilityMeasure (haarKP blk) :=
  ⟨haarMeasure_self (K₀ := ⊤)⟩

theorem Bsub_le_Psub {blk : Fin n → Fin r} (hblk : Monotone blk) : Bsub n ≤ Psub blk :=
  fun _ hb => upperGL_le_Psub hblk hb.1

def tri (g : GL (Fin n) ℝ) : GL (Fin n) ℝ := Classical.epsilon (fun b => b ∈ Bsub n ∧ ∃ k ∈ Ksub n, g = b * k)

theorem tri_mem (g : GL (Fin n) ℝ) : tri g ∈ Bsub n := (Classical.epsilon_spec (exists_iwasawa g)).1

def ort (g : GL (Fin n) ℝ) : GL (Fin n) ℝ := (Classical.epsilon_spec (exists_iwasawa g)).2.choose

theorem ort_mem (g : GL (Fin n) ℝ) : ort g ∈ Ksub n :=
  (Classical.epsilon_spec (exists_iwasawa g)).2.choose_spec.1

theorem split_real (g : GL (Fin n) ℝ) : g = tri g * ort g :=
  (Classical.epsilon_spec (exists_iwasawa g)).2.choose_spec.2

theorem split_eq {g b k : GL (Fin n) ℝ} (hb : b ∈ Bsub n) (hk : k ∈ Ksub n)
    (he : g = b * k) : tri g = b ∧ ort g = k := by
  have e : b⁻¹ * tri g = k * (ort g)⁻¹ := by
    calc b⁻¹ * tri g = b⁻¹ * (tri g * ort g) * (ort g)⁻¹ := by group
      _ = k * (ort g)⁻¹ := by rw [← split_real, he]; group
  have e1 := eq_one_of_mem_B_K ((Bsub n).mul_mem ((Bsub n).inv_mem hb) (tri_mem g))
    (e.symm ▸ (Ksub n).mul_mem hk ((Ksub n).inv_mem (ort_mem g)))
  exact ⟨(inv_mul_eq_one.mp e1).symm, (mul_inv_eq_one.mp (e.symm.trans e1)).symm⟩

theorem tri_entry (g : GL (Fin n) ℝ) (i j : Fin n) :
    (tri g : Matrix (Fin n) (Fin n) ℝ) i j =
      ∑ a, (g : Matrix (Fin n) (Fin n) ℝ) i a * (ort g : Matrix (Fin n) (Fin n) ℝ) j a := by
  have h : (tri g : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ) * (ort g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have he := congrArg (fun x : GL (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) (split_real g)
    change (g : Matrix (Fin n) (Fin n) ℝ) =
      (tri g : Matrix (Fin n) (Fin n) ℝ) * (ort g : Matrix (Fin n) (Fin n) ℝ) at he
    rw [he, Matrix.mul_assoc, mul_eq_one_comm.mp (ort_mem g), Matrix.mul_one]
  rw [h, Matrix.mul_apply]
  rfl

theorem tri_sq (g : GL (Fin n) ℝ) (i : Fin n) :
    (tri g : Matrix (Fin n) (Fin n) ℝ) i i ^ 2 =
      (∑ a, (g : Matrix (Fin n) (Fin n) ℝ) i a ^ 2) -
        ∑ a ∈ Finset.Ioi i, (tri g : Matrix (Fin n) (Fin n) ℝ) i a ^ 2 := by
  have h : (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      (tri g : Matrix (Fin n) (Fin n) ℝ) * (tri g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have he := congrArg (fun x : GL (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) (split_real g)
    change (g : Matrix (Fin n) (Fin n) ℝ) =
      (tri g : Matrix (Fin n) (Fin n) ℝ) * (ort g : Matrix (Fin n) (Fin n) ℝ) at he
    rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ort g : Matrix (Fin n) (Fin n) ℝ),
      mul_eq_one_comm.mp (ort_mem g), Matrix.one_mul]
  have h' := congrArg (fun x : Matrix (Fin n) (Fin n) ℝ => x i i) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at h'
  rw [h', eq_sub_iff_add_eq,
    ← sum_insert (f := fun a => (tri g : Matrix (Fin n) (Fin n) ℝ) i a ^ 2)
      (by simp : i ∉ Finset.Ioi i)]
  exact sum_subset (subset_univ _) fun a _ ha => by
    have hlt : a < i := by simpa using ha
    rw [(tri_mem g).1 hlt]; simp

theorem ort_entry (g : GL (Fin n) ℝ) (i l : Fin n) :
    (ort g : Matrix (Fin n) (Fin n) ℝ) i l =
      ((g : Matrix (Fin n) (Fin n) ℝ) i l -
        ∑ j ∈ Finset.Ioi i, (tri g : Matrix (Fin n) (Fin n) ℝ) i j *
          (ort g : Matrix (Fin n) (Fin n) ℝ) j l) /
        (tri g : Matrix (Fin n) (Fin n) ℝ) i i := by
  rw [eq_div_iff ((tri_mem g).2 i).ne', mul_comm, eq_sub_iff_add_eq,
    ← sum_insert (f := fun a => (tri g : Matrix (Fin n) (Fin n) ℝ) i a *
      (ort g : Matrix (Fin n) (Fin n) ℝ) a l) (by simp : i ∉ Finset.Ioi i)]
  have he : (g : Matrix (Fin n) (Fin n) ℝ) =
      (tri g : Matrix (Fin n) (Fin n) ℝ) * (ort g : Matrix (Fin n) (Fin n) ℝ) :=
    congrArg (fun x : GL (Fin n) ℝ => (x : Matrix (Fin n) (Fin n) ℝ)) (split_real g)
  rw [he, Matrix.mul_apply]
  exact sum_subset (subset_univ _) fun a _ ha => by
    have hlt : a < i := by simpa using ha
    rw [(tri_mem g).1 hlt, zero_mul]

open Classical in
def asGL (M : Fin n → Fin n → ℝ) : GL (Fin n) ℝ :=
  if h : IsUnit (Matrix.of M) then h.unit else 1

theorem asGL_entry (i a : Fin n) :
    ContDiffOn ℝ ∞ (fun M => (asGL M : Matrix (Fin n) (Fin n) ℝ) i a) (unitSet n) := by
  refine (show ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => M i a) (unitSet n)
    by fun_prop).congr ?_
  intro M hM
  have h : IsUnit (Matrix.of M) := hM
  rw [asGL, dite_eq_left h]
  rfl

theorem iw_smooth (i : Fin n) :
    ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i i) (unitSet n) ∧
    ∀ l, ContDiffOn ℝ ∞ (fun M => (ort (asGL M) : Matrix (Fin n) (Fin n) ℝ) i l) (unitSet n) := by
  induction i using WellFounded.induction (wellFounded_gt : WellFounded ((· > ·) : Fin n → Fin n → Prop)) with
  | h i ih =>
    have ho (j : Fin n) (hj : j ∈ Finset.Ioi i) :
        ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i j) (unitSet n) := by
      simp_rw [tri_entry]
      exact ContDiffOn.sum fun a _ => (asGL_entry i a).mul ((ih j (mem_Ioi.mp hj)).2 a)
    have hd : ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i i ^ 2) (unitSet n) := by
      simp_rw [tri_sq]
      exact (ContDiffOn.sum fun a _ => (asGL_entry i a).pow 2).sub
        (ContDiffOn.sum fun j hj => (ho j hj).pow 2)
    have ht := hd.sqrt (fun M _ => pow_ne_zero _ ((tri_mem (asGL M)).2 i).ne')
    have ht' : ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i i) (unitSet n) :=
      ht.congr fun M _ => (Real.sqrt_sq ((tri_mem (asGL M)).2 i).le).symm
    refine ⟨ht', fun l => ?_⟩
    simp_rw [ort_entry _ i l]
    exact ((asGL_entry i l).sub (ContDiffOn.sum fun j hj =>
      (ho j hj).mul ((ih j (mem_Ioi.mp hj)).2 l))).div ht' fun M _ => ((tri_mem (asGL M)).2 i).ne'

theorem ort_mul_left_P {blk : Fin n → Fin r} (hblk : Monotone blk)
    (p : Psub blk) (g : GL (Fin n) ℝ) :
    ∃ k' : KPsub blk, ort (p.1 * g) = k'.1 * ort g := by
  let u : GL (Fin n) ℝ := p.1 * tri g
  have huP : u ∈ Psub blk := (Psub blk).mul_mem p.2 (Bsub_le_Psub hblk (tri_mem g))
  have hkP : ort u ∈ Psub blk := by
    have heq : ort u = (tri u)⁻¹ * u := by
      have hs := split_real u
      calc ort u = (tri u)⁻¹ * (tri u * ort u) := by group
        _ = (tri u)⁻¹ * u := by rw [← hs]
    rw [heq]
    exact (Psub blk).mul_mem ((Psub blk).inv_mem (Bsub_le_Psub hblk (tri_mem u))) huP
  let k' : KPsub blk := ⟨ort u, hkP, ort_mem u⟩
  have hsplit : p.1 * g = tri u * (k'.1 * ort g) := by
    calc p.1 * g = p.1 * (tri g * ort g) := by rw [← split_real g]
      _ = u * ort g := by dsimp only [u]; group
      _ = (tri u * ort u) * ort g := by rw [← split_real u]
      _ = tri u * (k'.1 * ort g) := by dsimp only [k']; group
  exact ⟨k', (split_eq (tri_mem u) ((Ksub n).mul_mem (ort_mem u) (ort_mem g)) hsplit).2⟩

theorem continuousOn_GL {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → GL (Fin n) ℝ}
    (hf1 : ∀ i j : Fin n, ContinuousOn (fun x => (f x : Matrix (Fin n) (Fin n) ℝ) i j) s)
    (hf2 : ∀ i j : Fin n, ContinuousOn (fun x => (((f x)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) s) :
    ContinuousOn f s := by
  rw [Units.isInducing_embedProduct.continuousOn_iff]
  refine ContinuousOn.prodMk ?_ (MulOpposite.continuous_op.comp_continuousOn ?_)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => (continuousOn_iff_continuous_domRestrict.mp (hf1 i j))
  · rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => (continuousOn_iff_continuous_domRestrict.mp (hf2 i j))

theorem continuousOn_asGL (n : ℕ) :
    ContinuousOn (fun M : Automorphic.Arch.Mat n => asGL M) (unitSet n) := by
  refine continuousOn_GL (fun i j => (asGL_entry i j).continuousOn) (fun i j => ?_)
  have heq : Set.EqOn (fun M : Automorphic.Arch.Mat n => (((asGL M)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j)
      (fun M => (Matrix.of M)⁻¹ i j) (unitSet n) := fun M hM => by
    have h : IsUnit (Matrix.of M) := hM
    simp only [asGL, h, ↓reduceDIte]
    let _ := Units.invertible h.unit
    rw [Matrix.coe_units_inv]
    rfl
  have hsub : unitSet n ⊆ {M : Fin n → Fin n → ℝ | IsUnit (Matrix.of M).det} := fun M hM =>
    (Matrix.isUnit_iff_isUnit_det (Matrix.of M)).mp hM
  exact ((contDiffOn_matrix_inv_entry i j).continuousOn.mono hsub).congr heq

theorem asGL_toMat (g : GL (Fin n) ℝ) : asGL (toMat (g : Matrix (Fin n) (Fin n) ℝ)) = g := by
  have h : IsUnit (Matrix.of (toMat (g : Matrix (Fin n) (Fin n) ℝ))) := g.isUnit
  rw [asGL, dite_eq_left h]
  exact Units.ext rfl

theorem continuous_ort (n : ℕ) : Continuous (ort (n := n)) := by
  have htoMat : Continuous (fun g : GL (Fin n) ℝ => toMat (g : Matrix (Fin n) (Fin n) ℝ)) :=
    continuous_pi fun i => continuous_pi fun j => Units.continuous_val.matrix_elem i j
  have hentry : ∀ i j : Fin n, Continuous (fun g : GL (Fin n) ℝ => (ort g : Matrix (Fin n) (Fin n) ℝ) i j) :=
    fun i j => by
      have heq : (fun g : GL (Fin n) ℝ => (ort g : Matrix (Fin n) (Fin n) ℝ) i j) =
          (fun M : Automorphic.Arch.Mat n => (ort (asGL M) : Matrix (Fin n) (Fin n) ℝ) i j) ∘
            (fun g : GL (Fin n) ℝ => toMat (g : Matrix (Fin n) (Fin n) ℝ)) := by
        funext g; simp [asGL_toMat]
      rw [heq]
      exact ((iw_smooth i).2 j).continuousOn.comp_continuous htoMat toMat_mem
  rw [← continuousOn_univ]
  refine continuousOn_GL (fun i j => (hentry i j).continuousOn) (fun i j => ?_)
  have hinv : (fun g : GL (Fin n) ℝ => (((ort g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) =
      fun g => (ort g : Matrix (Fin n) (Fin n) ℝ) j i := by
    funext g
    let _ := Units.invertible (ort g)
    rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv (ort_mem g), Matrix.transpose_apply]
  rw [hinv]
  exact (hentry j i).continuousOn

theorem continuousOn_iteratedFDeriv_param {U V E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set V} (hs : IsOpen s) {Φ : U × V → E} (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ s)) (d : ℕ) :
    ContinuousOn (fun p : U × V => iteratedFDeriv ℝ d (fun v => Φ (p.1, v)) p.2) (Set.univ ×ˢ s) := by
  intro p₀ hp₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hs p₀.2 hp₀.2
  let b : ContDiffBump p₀.2 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let Φloc : U × V → E := fun p => b p.2 • Φ p
  have hΦloc_cd : ContDiff ℝ ∞ Φloc := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ Metric.ball p₀.2 r
    · have hmem : p ∈ Set.univ ×ˢ s := ⟨Set.mem_univ _, hr_sub hp⟩
      exact (b.contDiff.contDiffAt.comp p contDiff_snd.contDiffAt).smul
        (hΦ.contDiffAt ((isOpen_univ.prod hs).mem_nhds hmem))
    · have hopen : IsOpen (Metric.closedBall p₀.2 (r / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hp' : p.2 ∈ (Metric.closedBall p₀.2 (r / 2))ᶜ := by
        intro hle
        exact hp (Metric.closedBall_subset_ball (by linarith) hle)
      have hev : Φloc =ᶠ[𝓝 p] fun _ => (0 : E) := by
        filter_upwards [(hopen.preimage continuous_snd).mem_nhds hp'] with q hq
        have hq' : ¬ dist q.2 p₀.2 ≤ r / 2 := hq
        have hb0 : b q.2 = 0 := b.zero_of_le_dist (not_le.mp hq').le
        simp [Φloc, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcont := continuous_iteratedFDeriv_param hΦloc_cd d
  have hev_der : (fun p : U × V => iteratedFDeriv ℝ d (fun v => Φ (p.1, v)) p.2) =ᶠ[𝓝 p₀]
      fun p : U × V => iteratedFDeriv ℝ d (fun v => Φloc (p.1, v)) p.2 := by
    have hnb : Metric.ball p₀.2 (r / 4) ∈ 𝓝 p₀.2 := Metric.ball_mem_nhds p₀.2 (by positivity)
    filter_upwards [(Metric.isOpen_ball.preimage continuous_snd).mem_nhds (Metric.mem_ball_self (by positivity) : p₀.2 ∈ Metric.ball p₀.2 (r / 4))] with p hp
    have hev_v : (fun v => Φ (p.1, v)) =ᶠ[𝓝 p.2] fun v => Φloc (p.1, v) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp] with v hv
      have hb1 : b v = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)
      simp [Φloc, hb1]
    exact (hev_v.iteratedFDeriv ℝ d).eq_of_nhds
  exact (hcont.continuousAt.congr hev_der.symm).continuousWithinAt

theorem exists_leftP_partition_of_unity {blk : Fin n → Fin r} (hblk : Monotone blk)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Set (GL (Fin n) ℝ)) (hU_open : ∀ i, IsOpen (U i))
    (hU_inv : ∀ i (p : Psub blk) g, g ∈ U i → p.1 * g ∈ U i)
    (hU_cov : ∀ g : GL (Fin n) ℝ, ∃ i, g ∈ U i) :
    ∃ Θ : ι → GL (Fin n) ℝ → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun M => Θ i (asGL M)) (unitSet n)) ∧
      (∀ i (p : Psub blk) g, Θ i (p.1 * g) = Θ i g) ∧
      (∀ g, ∑ i, Θ i g = 1) ∧
      (∀ i, tsupport (Θ i) ⊆ U i) := by
  have hpt : ∀ k : Ksub n, ∃ (i : ι) (rad : ℝ), 0 < rad ∧
      Metric.closedBall (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) rad ⊆
        (asGL ⁻¹' U i) ∩ unitSet n := by
    intro k
    obtain ⟨i, hi⟩ := hU_cov k.1
    have hopen : IsOpen ((asGL ⁻¹' U i) ∩ unitSet n) := by
      rw [Set.inter_comm]
      exact (continuousOn_asGL n).isOpen_inter_preimage isOpen_unitSet (hU_open i)
    have hmem : toMat (k.1 : Matrix (Fin n) (Fin n) ℝ) ∈ (asGL ⁻¹' U i) ∩ unitSet n :=
      ⟨by simpa [asGL_toMat] using hi, toMat_mem k.1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
    exact ⟨i, ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose idx rad hrad_pos hrad_sub using hpt
  have hcov_K : (Set.univ : Set (Ksub n)) ⊆
      ⋃ k : Ksub n, {x : Ksub n | toMat (x.1 : Matrix (Fin n) (Fin n) ℝ) ∈
        Metric.ball (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) (rad k / 2)} := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (div_pos (hrad_pos x) two_pos)⟩
  have hopen_ball : ∀ k : Ksub n, IsOpen {x : Ksub n | toMat (x.1 : Matrix (Fin n) (Fin n) ℝ) ∈
      Metric.ball (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) (rad k / 2)} := fun k =>
    Metric.isOpen_ball.preimage
      (continuous_pi fun i => continuous_pi fun j =>
        (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen_ball hcov_K
  let b : (k : Ksub n) → ContDiffBump (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) := fun k =>
    ⟨rad k / 2, rad k, div_pos (hrad_pos k) two_pos, by linarith [hrad_pos k]⟩
  let ψt : Ksub n → GL (Fin n) ℝ → ℝ := fun k g =>
    ∫ h : KPsub blk, b k (toMat ((h.1⁻¹ * ort g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ∂(haarKP blk)
  have hψt_nonneg : ∀ k g, 0 ≤ ψt k g := fun k g =>
    integral_nonneg fun h => (b k).nonneg
  have hψt_inv : ∀ k (p : Psub blk) g, ψt k (p.1 * g) = ψt k g := by
    intro k p g
    obtain ⟨k', hk'⟩ := ort_mul_left_P hblk p g
    dsimp only [ψt]
    rw [hk']
    have hrew : ∀ h : KPsub blk,
        (h.1⁻¹ * (k'.1 * ort g) : GL (Fin n) ℝ) = ((k'⁻¹ * h : KPsub blk).1⁻¹ * ort g) := fun h => by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    simp_rw [hrew]
    exact integral_mul_left_eq_self
      (fun h : KPsub blk => b k (toMat ((h.1⁻¹ * ort g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) k'⁻¹
  have hψt_cd : ∀ k, ContDiffOn ℝ ∞ (fun M => ψt k (asGL M)) (unitSet n) := by
    intro k
    let F : Automorphic.Arch.Mat n × Automorphic.Arch.Mat n → ℝ := fun p =>
      b k (fun i j => ∑ m : Fin n, p.1 i m * (ort (asGL p.2) : Matrix (Fin n) (Fin n) ℝ) m j)
    have hF_cd : ContDiffOn ℝ ∞ F (Set.univ ×ˢ unitSet n) := by
      refine (b k).contDiff.comp_contDiffOn ?_
      refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ContDiffOn.sum fun m _ => ?_
      have h1 : ContDiffOn ℝ ∞ (fun p : Automorphic.Arch.Mat n × Automorphic.Arch.Mat n => p.1 i m)
          (Set.univ ×ˢ unitSet n) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)).contDiff.comp
          contDiff_fst).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun p : Automorphic.Arch.Mat n × Automorphic.Arch.Mat n =>
          (ort (asGL p.2) : Matrix (Fin n) (Fin n) ℝ) m j) (Set.univ ×ˢ unitSet n) :=
        ((iw_smooth m).2 j).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
      exact h1.mul h2
    let Φ : Automorphic.Arch.Mat n → KPsub blk → ℝ := fun M h =>
      F (toMat ((h.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ), M)
    have hΦ_eq : ∀ M, ψt k (asGL M) = ∫ h : KPsub blk, Φ M h ∂(haarKP blk) := fun M => by
      dsimp only [ψt, Φ, F]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      congr 1
    have hB : ParamBound (haarKP blk) (unitSet n) Φ := by
      intro d
      have hder_F := continuousOn_iteratedFDeriv_param isOpen_unitSet hF_cd d
      have hmap : Continuous (fun h : KPsub blk => toMat ((h.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :=
        continuous_pi fun i => continuous_pi fun j =>
          (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_elem i j
      have hder_cont : ContinuousOn (fun p : KPsub blk × Automorphic.Arch.Mat n =>
          iteratedFDeriv ℝ d (fun M => Φ M p.1) p.2) (Set.univ ×ˢ unitSet n) := by
        change ContinuousOn ((fun q : Automorphic.Arch.Mat n × Automorphic.Arch.Mat n =>
          iteratedFDeriv ℝ d (fun M => F (q.1, M)) q.2) ∘
          fun p : KPsub blk × Automorphic.Arch.Mat n =>
            (toMat ((p.1.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ), p.2)) (Set.univ ×ˢ unitSet n)
        exact hder_F.comp (hmap.continuousOn.prodMap continuousOn_id) (fun p hp => ⟨Set.mem_univ _, hp.2⟩)
      refine ⟨fun M hM => (hder_cont.comp_continuous (continuous_id.prodMk continuous_const)
        (fun h => ⟨Set.mem_univ h, hM⟩)).aestronglyMeasurable, fun M₀ hM₀ => ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_unitSet M₀ hM₀
      have hcb : Metric.closedBall M₀ (ε / 2) ⊆ unitSet n :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall M₀ (ε / 2))).exists_bound_of_continuousOn
        (hder_cont.mono fun p hp => ⟨Set.mem_univ _, hcb hp.2⟩)
      refine ⟨ε / 2, by positivity, fun _ => max C 0, integrable_const _,
        Eventually.of_forall fun h M hM => ?_⟩
      exact (hC (h, M) ⟨Set.mem_univ h, Metric.ball_subset_closedBall hM⟩).trans (le_max_left C 0)
    have hΦ_cd : ∀ h : KPsub blk, ContDiffOn ℝ ∞ (fun M => Φ M h) (unitSet n) := fun h =>
      hF_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun M hM => ⟨Set.mem_univ _, hM⟩)
    have hmain := contDiffOn_paramIntegral isOpen_unitSet hΦ_cd hB
    exact hmain.congr fun M _ => hΦ_eq M
  have hS_pos : ∀ g : GL (Fin n) ℝ, 0 < ∑ k ∈ s, ψt k g := by
    intro g
    have hmem := hs (Set.mem_univ (⟨ort g, ort_mem g⟩ : Ksub n))
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨k, hks, hball⟩ := hmem
    have hk_pos : 0 < ψt k g := by
      let f_h : KPsub blk → ℝ := fun h =>
        b k (toMat ((h.1⁻¹ * ort g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      have hf_cont : Continuous f_h :=
        (b k).continuous.comp (continuous_pi fun i => continuous_pi fun j =>
          (Units.continuous_val.comp ((continuous_inv.comp continuous_subtype_val).mul continuous_const)).matrix_elem i j)
      have hf_pos1 : 0 < f_h 1 := by
        have h1 : f_h 1 = 1 := by
          dsimp only [f_h]
          rw [OneMemClass.coe_one, inv_one, one_mul]
          exact (b k).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
        linarith
      have hsupp : Function.support f_h = {h : KPsub blk | 0 < f_h h} := by
        ext h
        simp only [Function.mem_support, Set.mem_ofPred_eq]
        exact ⟨fun hne => lt_of_le_of_ne (b k).nonneg hne.symm, ne_of_gt⟩
      exact (integral_pos_iff_support_of_nonneg (fun h => (b k).nonneg)
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
        (by rw [hsupp]; exact (isOpen_lt continuous_const hf_cont).measure_pos (haarKP blk) ⟨1, hf_pos1⟩)
    exact hk_pos.trans_le (Finset.single_le_sum (fun j _ => hψt_nonneg j g) hks)
  have hψt_supp : ∀ k, tsupport (ψt k) ⊆ U (idx k) := by
    intro k
    let V : Set (Ksub n) := Prod.snd '' {p : KPsub blk × Ksub n |
      toMat ((p.1.1⁻¹ * p.2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
        Metric.closedBall (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) (rad k)}
    have hV_closed : IsClosed V := by
      have hset_closed : IsClosed {p : KPsub blk × Ksub n |
          toMat ((p.1.1⁻¹ * p.2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
            Metric.closedBall (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) (rad k)} :=
        Metric.isClosed_closedBall.preimage (continuous_pi fun i => continuous_pi fun j =>
          (Units.continuous_val.comp
            ((continuous_inv.comp (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp continuous_snd))).matrix_elem i j)
      exact (hset_closed.isCompact.image continuous_snd).isClosed
    let W : Set (GL (Fin n) ℝ) := (fun g : GL (Fin n) ℝ => (⟨ort g, ort_mem g⟩ : Ksub n)) ⁻¹' V
    have hW_closed : IsClosed W :=
      hV_closed.preimage ((continuous_ort n).subtype_mk ort_mem)
    have hW_sub : W ⊆ U (idx k) := by
      intro g hg
      obtain ⟨⟨h, x⟩, hx_mem, hx_eq⟩ := hg
      have hxeq : x.1 = ort g := congrArg Subtype.val hx_eq
      change toMat ((h.1⁻¹ * x.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
        Metric.closedBall (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) (rad k) at hx_mem
      rw [hxeq] at hx_mem
      have hmemU : asGL (toMat ((h.1⁻¹ * ort g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ∈ U (idx k) :=
        (hrad_sub k hx_mem).1
      rw [asGL_toMat] at hmemU
      have hdecomp : g = (tri g * h.1) * (h.1⁻¹ * ort g) := by
        calc g = tri g * ort g := split_real g
          _ = (tri g * h.1) * (h.1⁻¹ * ort g) := by group
      have hp : tri g * h.1 ∈ Psub blk :=
        (Psub blk).mul_mem (Bsub_le_Psub hblk (tri_mem g)) h.2.1
      rw [hdecomp]
      exact hU_inv (idx k) ⟨tri g * h.1, hp⟩ (h.1⁻¹ * ort g) hmemU
    have hsupp_sub : Function.support (ψt k) ⊆ W := by
      intro g hg
      by_contra hnot
      have h0 : ψt k g = 0 := by
        dsimp only [ψt]
        have hfn : (fun h : KPsub blk =>
            b k (toMat ((h.1⁻¹ * ort g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) = fun _ => 0 := by
          funext h
          have hnot_ball : toMat ((h.1⁻¹ * ort g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∉
              Metric.closedBall (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) (rad k) := fun hm =>
            hnot ⟨(h, ⟨ort g, ort_mem g⟩), hm, rfl⟩
          exact (b k).zero_of_le_dist (not_le.mp hnot_ball).le
        rw [hfn, integral_zero]
      exact hg h0
    exact (closure_minimal hsupp_sub hW_closed).trans hW_sub
  let S : GL (Fin n) ℝ → ℝ := fun g => ∑ k ∈ s, ψt k g
  let Θ : ι → GL (Fin n) ℝ → ℝ := fun i g =>
    (∑ k ∈ s.filter (fun k => idx k = i), ψt k g) / S g
  refine ⟨Θ, ?_, ?_, ?_, ?_⟩
  · intro i
    have hnum : ContDiffOn ℝ ∞ (fun M => ∑ k ∈ s.filter (fun k => idx k = i), ψt k (asGL M)) (unitSet n) :=
      ContDiffOn.sum fun k _ => hψt_cd k
    have hden : ContDiffOn ℝ ∞ (fun M => S (asGL M)) (unitSet n) :=
      ContDiffOn.sum fun k _ => hψt_cd k
    exact hnum.div hden fun M _ => (hS_pos (asGL M)).ne'
  · intro i p g
    dsimp only [Θ, S]
    simp_rw [hψt_inv]
  · intro g
    dsimp only [Θ]
    rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    exact div_self (hS_pos g).ne'
  · intro i
    have hclosed : IsClosed (⋃ k ∈ s.filter (fun k => idx k = i), tsupport (ψt k)) :=
      (s.filter (fun k => idx k = i)).finite_toSet.isClosed_biUnion fun k _ => isClosed_tsupport _
    have hsub : Function.support (Θ i) ⊆ ⋃ k ∈ s.filter (fun k => idx k = i), tsupport (ψt k) := by
      intro g hg
      by_contra hnot
      have h0 : Θ i g = 0 := by
        dsimp only [Θ]
        have hsum0 : ∑ k ∈ s.filter (fun k => idx k = i), ψt k g = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hnk : g ∉ tsupport (ψt k) := fun hm => hnot (Set.mem_biUnion hk hm)
          exact image_eq_zero_of_notMem_tsupport hnk
        rw [hsum0, zero_div]
      exact hg h0
    refine (closure_minimal hsub hclosed).trans ?_
    intro g hg
    obtain ⟨k, hk, hgk⟩ := Set.mem_iUnion₂.mp hg
    rw [← (Finset.mem_filter.mp hk).2]
    exact hψt_supp k hgk

def lieRVecWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    List (Matrix (Fin n) (Fin n) ℝ) → (GL (Fin n) ℝ → E) → GL (Fin n) ℝ → E
  | [], f => f
  | X :: w, f => lieRVec X (lieRVecWord w f)

theorem lieRVecWord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : GL (Fin n) ℝ → E} (hf : SmoothVec f) :
    ∀ w : List (Matrix (Fin n) (Fin n) ℝ), SmoothVec (lieRVecWord w f)
  | [] => hf
  | X :: w => (lieRVecWord_smooth hf w).lieRVec_smooth X

theorem lieKw_eq_lieRVecWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : GL (Fin n) ℝ → E) :
    ∀ (w : List (SkewMat n)) (k : Ksub n),
      lieKw w (fun u : Ksub n => f u.1) k = lieRVecWord (w.map Subtype.val) f k.1
  | [], _ => rfl
  | X :: w, k => by
    simp only [List.map_cons, lieKw_cons, lieRVecWord]
    have hfun : lieKw w (fun u : Ksub n => f u.1) = fun u : Ksub n => lieRVecWord (w.map Subtype.val) f u.1 :=
      funext fun u => lieKw_eq_lieRVecWord f w u
    rw [hfun]
    rfl

theorem norm_toMat_Ksub_le_one (k : Ksub n) :
    ‖toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  have horth : ((k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * (k.1 : Matrix (Fin n) (Fin n) ℝ)) j j = 1 := by
    rw [k.2, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at horth
  have hsq : ((k.1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 ≤ 1 := by
    rw [← horth]
    have hle := Finset.single_le_sum
      (f := fun m : Fin n => (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ j m * (k.1 : Matrix (Fin n) (Fin n) ℝ) m j)
      (fun m _ => by simp only [Matrix.transpose_apply, ← sq]; exact sq_nonneg _)
      (Finset.mem_univ i)
    simpa only [Matrix.transpose_apply, ← sq] using hle
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  exact hsq

theorem iteratedFDeriv_lieRVecWord_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (d : ℕ),
      ∃ C ≥ 0, ∀ (f : GL (Fin n) ℝ → E), SmoothVec f → ∀ (k : Ksub n),
        ‖iteratedFDeriv ℝ d (extVec (lieRVecWord w f)) (toMat k.1)‖ ≤
          C * ∑ j ∈ Finset.range (d + w.length + 1), ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖
  | [], d => by
    refine ⟨1, zero_le_one, fun f _ k => ?_⟩
    rw [one_mul, List.length_nil, add_zero]
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self d))
  | X :: w, d => by
    let RX : Automorphic.Arch.Mat n →L[ℝ] Automorphic.Arch.Mat n :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        ∑ m : Fin n, X m j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i))
    have hRX_apply : ∀ M : Automorphic.Arch.Mat n, RX M = toMat (Matrix.of M * X) := fun M => by
      funext i j
      simp only [RX, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, toMat, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hih : ∀ i : Fin (d + 1), ∃ C ≥ 0, ∀ (f : GL (Fin n) ℝ → E), SmoothVec f → ∀ (k : Ksub n),
        ‖iteratedFDeriv ℝ (i.val + 1) (extVec (lieRVecWord w f)) (toMat k.1)‖ ≤
          C * ∑ j ∈ Finset.range (i.val + 1 + w.length + 1), ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖ :=
      fun i => iteratedFDeriv_lieRVecWord_le w (i.val + 1)
    choose Ci hCi_nn hCi_bd using hih
    let Ctot : ℝ := ∑ i : Fin (d + 1), (d.choose i.val : ℝ) * ‖RX‖ * Ci i
    refine ⟨Ctot, Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (hCi_nn i), fun f hf k => ?_⟩
    have hw_sm : SmoothVec (lieRVecWord w f) := lieRVecWord_smooth hf w
    let h : Automorphic.Arch.Mat n → E := extVec (lieRVecWord w f)
    have h_eqOn : Set.EqOn (extVec (lieRVecWord (X :: w) f)) (fun M => (fderiv ℝ h M) (RX M)) (unitSet n) := by
      intro M hM
      have hM' : IsUnit (Matrix.of M) := hM
      have he : extVec (lieRVecWord (X :: w) f) M = lieRVec X (lieRVecWord w f) hM'.unit := by
        simp only [extVec, hM', ↓reduceDIte, lieRVecWord]
      rw [he, hw_sm.lieRVec_eq X hM'.unit]
      dsimp only
      rw [hRX_apply]
      rfl
    have hev : extVec (lieRVecWord (X :: w) f) =ᶠ[𝓝 (toMat k.1)] fun M => (fderiv ℝ h M) (RX M) :=
      Filter.eventuallyEq_of_mem (isOpen_unitSet.mem_nhds (toMat_mem k.1)) h_eqOn
    rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen d isOpen_unitSet (toMat_mem k.1)]
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ h) (unitSet n) :=
      hw_sm.fderiv_of_isOpen isOpen_unitSet (by simp)
    refine (norm_iteratedFDerivWithin_clm_apply hfd_cd RX.contDiff.contDiffOn
      isOpen_unitSet.uniqueDiffOn (toMat_mem k.1) (by simp)).trans ?_
    rw [Finset.sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [iteratedFDerivWithin_of_isOpen i.val isOpen_unitSet (toMat_mem k.1),
      iteratedFDerivWithin_of_isOpen (d - i.val) isOpen_unitSet (toMat_mem k.1)]
    have hfd_norm : ‖iteratedFDeriv ℝ i.val (fderiv ℝ h) (toMat k.1)‖ =
        ‖iteratedFDeriv ℝ (i.val + 1) h (toMat k.1)‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hRX_norm : ‖iteratedFDeriv ℝ (d - i.val) RX (toMat k.1)‖ ≤ ‖RX‖ := by
      by_cases h0 : d - i.val = 0
      · rw [h0, norm_iteratedFDeriv_zero]
        exact (RX.le_opNorm _).trans (by
          calc ‖RX‖ * ‖toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖RX‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_toMat_Ksub_le_one k) (norm_nonneg _)
            _ = ‖RX‖ := mul_one _)
      · by_cases h1 : d - i.val = 1
        · rw [h1, norm_iteratedFDeriv_one, RX.fderiv]
        · have h2 : 2 ≤ d - i.val := by omega
          rw [iteratedFDeriv_clm_of_ge_two RX h2 (toMat k.1), norm_zero]
          exact norm_nonneg _
    have hsum_le : ∑ j ∈ Finset.range (i.val + 1 + w.length + 1), ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖ ≤
        ∑ j ∈ Finset.range (d + (X :: w).length + 1), ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun _ _ _ => norm_nonneg _
      simp only [List.length_cons]
      omega
    rw [hfd_norm]
    calc (d.choose i.val : ℝ) * ‖iteratedFDeriv ℝ (i.val + 1) h (toMat k.1)‖ *
          ‖iteratedFDeriv ℝ (d - i.val) RX (toMat k.1)‖
        ≤ (d.choose i.val : ℝ) * (Ci i * ∑ j ∈ Finset.range (i.val + 1 + w.length + 1),
            ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖) * ‖RX‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hCi_bd i f hf k) (Nat.cast_nonneg _))
            hRX_norm (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCi_nn i) (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
      _ ≤ (d.choose i.val : ℝ) * (Ci i * ∑ j ∈ Finset.range (d + (X :: w).length + 1),
            ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖) * ‖RX‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (hCi_nn i)) (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = (d.choose i.val : ℝ) * ‖RX‖ * Ci i *
            ∑ j ∈ Finset.range (d + (X :: w).length + 1), ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖ := by ring

theorem cmNorm_le_of_smoothVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) :
    ∃ C ≥ 0, ∀ (f : GL (Fin n) ℝ → E), SmoothVec f →
      cmNorm m (fun k : Ksub n => f k.1) ≤
        C * ∑ j ∈ Finset.range (m + 1), ⨆ k : Ksub n, ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖ := by
  have hw : ∀ (d : Fin (m + 1)) (p : Fin d.val → SkewIdx n),
      ∃ C ≥ 0, ∀ (f : GL (Fin n) ℝ → E), SmoothVec f → ∀ (k : Ksub n),
        ‖lieKw (List.ofFn fun q => skewBasis n (p q)) (fun u : Ksub n => f u.1) k‖ ≤
          C * ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j (extVec f) (toMat k.1)‖ := by
    intro d p
    obtain ⟨C, hC, hbd⟩ := iteratedFDeriv_lieRVecWord_le (E := E)
      ((List.ofFn fun q => skewBasis n (p q)).map Subtype.val) 0
    refine ⟨C, hC, fun f hf k => ?_⟩
    rw [lieKw_eq_lieRVecWord]
    have h0 := hbd f hf k
    rw [norm_iteratedFDeriv_zero, extVec_toMat, zero_add, List.length_map, List.length_ofFn] at h0
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ d.isLt)))
      fun _ _ _ => norm_nonneg _
  choose Cw hCw_nn hCw_bd using hw
  let Ctot : ℝ := ∑ d : Fin (m + 1), ∑ p : Fin d.val → SkewIdx n, Cw d p
  refine ⟨Ctot, Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun p _ => hCw_nn d p, fun f hf => ?_⟩
  unfold cmNorm
  rw [Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ciSup_le fun k => ?_
  refine (hCw_bd d p f hf k).trans (mul_le_mul_of_nonneg_left ?_ (hCw_nn d p))
  refine Finset.sum_le_sum fun j _ => ?_
  have hcont : Continuous (fun u : Ksub n => ‖iteratedFDeriv ℝ j (extVec f) (toMat u.1)‖) := by
    have hto : Continuous (fun u : Ksub n => toMat (u.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_pi fun a => continuous_pi fun b =>
        (Units.continuous_val.comp continuous_subtype_val).matrix_elem a b
    have hd_on : ContinuousOn (fun M => iteratedFDeriv ℝ j (extVec f) M) (unitSet n) := by
      have h1 := hf.continuousOn_iteratedFDerivWithin (m := j) (by simp) isOpen_unitSet.uniqueDiffOn
      exact h1.congr fun M hM => (iteratedFDerivWithin_of_isOpen j isOpen_unitSet hM).symm
    exact (hd_on.comp_continuous hto (fun u => toMat_mem u.1)).norm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine le_ciSup (f := fun u : Ksub n => ‖iteratedFDeriv ℝ j (extVec f) (toMat u.1)‖) ⟨B, ?_⟩ k
  rintro _ ⟨u, rfl⟩
  have hu := hB u (Set.mem_univ u)
  rwa [Real.norm_of_nonneg (norm_nonneg _)] at hu

theorem isClosed_oppNP_image_of_isCompact (blk : Fin n → Fin r) (c : CellType blk)
    {K : Set (OppIdx blk → ℝ)} (hK : IsCompact K) :
    IsClosed {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ z ∈ K, g = p.1 * (oppGL blk z).1 * repW blk c} := by
  let S : Set (GL (Fin n) ℝ) :=
    {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ z ∈ K, g = p.1 * (oppGL blk z).1 * repW blk c}
  have hopp_cont : Continuous (fun z : OppIdx blk → ℝ => (oppGL blk z).1) := by
    rw [← continuousOn_univ]
    refine continuousOn_GL (fun i j => (contDiff_oppMat_entry blk i j).continuous.continuousOn) (fun i j => ?_)
    have heq : (fun z : OppIdx blk → ℝ => ((((oppGL blk z).1)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) =
        fun z => (Matrix.of (fun a b => oppMat blk z a b))⁻¹ i j := by
      funext z
      let _ := Units.invertible (oppGL blk z).1
      rw [Matrix.coe_units_inv]
      rfl
    rw [heq]
    exact ((contDiffOn_matrix_inv_entry i j).comp_contDiff
      (contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => contDiff_oppMat_entry blk a b)
      (fun z => by change IsUnit (oppMat blk z).det; rw [oppMat_det]; exact isUnit_one)).continuous.continuousOn
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  choose p z hz hu_eq using hu
  obtain ⟨z₀, hz₀, φ, hφ_mono, hz_lim⟩ := hK.tendsto_subseq hz
  have hp_lim : Tendsto (fun k => (p (φ k)).1) atTop
      (𝓝 (g * (repW blk c)⁻¹ * (oppGL blk z₀).1⁻¹)) := by
    have heq : ∀ k, (p (φ k)).1 = u (φ k) * (repW blk c)⁻¹ * (oppGL blk (z (φ k))).1⁻¹ := fun k => by
      rw [hu_eq (φ k)]; group
    simp_rw [heq]
    exact (((hlim.comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds).mul
      ((hopp_cont.continuousAt.tendsto.comp hz_lim).inv))
  have hp_mem : g * (repW blk c)⁻¹ * (oppGL blk z₀).1⁻¹ ∈ Psub blk :=
    (isClosed_Psub blk).mem_of_tendsto hp_lim (Eventually.of_forall fun k => (p (φ k)).2)
  refine ⟨⟨_, hp_mem⟩, z₀, hz₀, ?_⟩
  group

end LeftPPartition

section ParabolicInduction

variable {n r : ℕ}

theorem iteratedFDeriv_prod_vanish_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (k : ℕ) (f : Fin k → V → ℝ),
      (∀ q, ContDiff ℝ ∞ (f q)) → (∀ q, f q 0 = 0) →
      ∀ (j : ℕ), j < k → iteratedFDeriv ℝ j (fun y => ∏ q : Fin k, f q y) 0 = 0
  | 0, _, _, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | k + 1, f, hcd, hf0, j, hj => by
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    have hsp : (fun y => ∏ q : Fin (k + 1), f q y) =
        fun y => f 0 y * ∏ q : Fin k, f q.succ y := by
      funext y; exact Fin.prod_univ_succ fun q => f q y
    rw [hsp]
    refine (norm_iteratedFDeriv_mul_le (hcd 0) (contDiff_prod fun q _ => hcd q.succ) 0 (by simp)).trans ?_
    refine Finset.sum_nonpos fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      rw [norm_iteratedFDeriv_zero, hf0 0, norm_zero, mul_zero, zero_mul]
    · have hlt : j - i < k := by omega
      rw [iteratedFDeriv_prod_vanish_zero k (fun q => f q.succ) (fun q => hcd q.succ)
        (fun q => hf0 q.succ) (j - i) hlt, norm_zero, mul_zero]

theorem iteratedFDeriv_prod_linearize_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (k : ℕ) (f : Fin k → V → ℝ),
      (∀ q, ContDiff ℝ ∞ (f q)) → (∀ q, f q 0 = 0) →
      iteratedFDeriv ℝ k (fun y => ∏ q : Fin k, f q y) 0 =
        iteratedFDeriv ℝ k (fun y => ∏ q : Fin k, fderiv ℝ (f q) 0 y) 0
  | 0, _, _, _ => by simp
  | k + 1, f, hcd, hf0 => by
    let L0 : V →L[ℝ] ℝ := fderiv ℝ (f 0) 0
    let r0 : V → ℝ := fun y => f 0 y - L0 y
    let Pf : V → ℝ := fun y => ∏ q : Fin k, f q.succ y
    let PL : V → ℝ := fun y => ∏ q : Fin k, fderiv ℝ (f q.succ) 0 y
    have hr0_cd : ContDiff ℝ ∞ r0 := (hcd 0).sub L0.contDiff
    have hPf_cd : ContDiff ℝ ∞ Pf := contDiff_prod fun q _ => hcd q.succ
    have hPL_cd : ContDiff ℝ ∞ PL := contDiff_prod fun q _ => (fderiv ℝ (f q.succ) 0).contDiff
    have hr0_0 : r0 0 = 0 := by simp [r0, hf0 0]
    have hr0_1 : fderiv ℝ r0 0 = 0 := by
      have hfd := ((hcd 0).differentiable (by simp) 0).hasFDerivAt.sub L0.hasFDerivAt
      change fderiv ℝ (f 0 - ⇑L0) 0 = 0
      rw [hfd.fderiv]
      simp [L0]
    have hdiff : (fun y => ∏ q : Fin (k + 1), f q y) - (fun y => ∏ q : Fin (k + 1), fderiv ℝ (f q) 0 y) =
        (fun y => r0 y * Pf y) + (fun y => L0 y * (Pf y - PL y)) := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, Fin.prod_univ_succ, r0, L0, Pf, PL]
      ring
    suffices h0 : iteratedFDeriv ℝ (k + 1)
        ((fun y => ∏ q : Fin (k + 1), f q y) - (fun y => ∏ q : Fin (k + 1), fderiv ℝ (f q) 0 y)) 0 = 0 by
      have hp1 : ContDiff ℝ ∞ (fun y => ∏ q : Fin (k + 1), f q y) := contDiff_prod fun q _ => hcd q
      have hp2 : ContDiff ℝ ∞ (fun y => ∏ q : Fin (k + 1), fderiv ℝ (f q) 0 y) :=
        contDiff_prod fun q _ => (fderiv ℝ (f q) 0).contDiff
      have hsub : iteratedFDeriv ℝ (k + 1)
          ((fun y => ∏ q : Fin (k + 1), f q y) - (fun y => ∏ q : Fin (k + 1), fderiv ℝ (f q) 0 y)) 0 =
          iteratedFDeriv ℝ (k + 1) (fun y => ∏ q : Fin (k + 1), f q y) 0 -
          iteratedFDeriv ℝ (k + 1) (fun y => ∏ q : Fin (k + 1), fderiv ℝ (f q) 0 y) 0 :=
        iteratedFDeriv_sub_apply (hp1.contDiffAt.of_le (by simp)) (hp2.contDiffAt.of_le (by simp))
      exact sub_eq_zero.mp (hsub.symm.trans h0)
    have h1_cd : ContDiff ℝ ∞ (fun y => r0 y * Pf y) := hr0_cd.mul hPf_cd
    have h2_cd : ContDiff ℝ ∞ (fun y => L0 y * (Pf y - PL y)) := L0.contDiff.mul (hPf_cd.sub hPL_cd)
    rw [hdiff, iteratedFDeriv_add_apply (h1_cd.contDiffAt.of_le (by simp)) (h2_cd.contDiffAt.of_le (by simp))]
    have ht1 : iteratedFDeriv ℝ (k + 1) (fun y => r0 y * Pf y) 0 = 0 := by
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      refine (norm_iteratedFDeriv_mul_le hr0_cd hPf_cd 0 (by simp)).trans ?_
      refine Finset.sum_nonpos fun i hi => ?_
      have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i = 0
      · subst hi0; rw [norm_iteratedFDeriv_zero, hr0_0, norm_zero, mul_zero, zero_mul]
      · by_cases hi1 : i = 1
        · subst hi1; rw [norm_iteratedFDeriv_one, hr0_1, norm_zero, mul_zero, zero_mul]
        · have hlt : k + 1 - i < k := by omega
          rw [iteratedFDeriv_prod_vanish_zero k (fun q => f q.succ) (fun q => hcd q.succ)
            (fun q => hf0 q.succ) (k + 1 - i) hlt, norm_zero, mul_zero]
    have ht2 : iteratedFDeriv ℝ (k + 1) (fun y => L0 y * (Pf y - PL y)) 0 = 0 := by
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      refine (norm_iteratedFDeriv_mul_le L0.contDiff (hPf_cd.sub hPL_cd) 0 (by simp)).trans ?_
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi0 : i = 0
      · subst hi0; rw [norm_iteratedFDeriv_zero, map_zero, norm_zero, mul_zero, zero_mul]
      · by_cases hi1 : i = 1
        · subst hi1
          have hih := iteratedFDeriv_prod_linearize_zero k (fun q => f q.succ)
            (fun q => hcd q.succ) (fun q => hf0 q.succ)
          have hsub0 : iteratedFDeriv ℝ k (Pf - PL) 0 = 0 := by
            rw [iteratedFDeriv_sub_apply (hPf_cd.contDiffAt.of_le (by simp))
              (hPL_cd.contDiffAt.of_le (by simp)), hih, sub_self]
          change _ * ‖iteratedFDeriv ℝ (k + 1 - 1) (Pf - PL) 0‖ ≤ 0
          rw [Nat.add_sub_cancel, hsub0, norm_zero, mul_zero]
        · have hi2 : 2 ≤ i := by omega
          rw [iteratedFDeriv_clm_of_ge_two L0 hi2 0, norm_zero, mul_zero, zero_mul]
    rw [ht1, ht2, add_zero]

theorem iteratedFDeriv_monoY_comp_smul_lt {ιY E : Type*} [Fintype ιY]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (γ : Fin k → ιY) {ψ : (ιY → ℝ) → (ιY → ℝ)} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    {H : (ιY → ℝ) → E} (hH_cd : ContDiff ℝ ∞ H) {j : ℕ} (hj : j < k) :
    iteratedFDeriv ℝ j (fun y => monoY k γ (ψ y) • H y) 0 = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  have hm_cd : ContDiff ℝ ∞ (fun y => monoY k γ (ψ y)) := (contDiff_monoY k γ).comp hψ_cd
  refine (norm_iteratedFDeriv_smul_le hm_cd hH_cd 0 (by simp)).trans ?_
  refine Finset.sum_nonpos fun i hi => ?_
  have hik : i < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
  have h0 := iteratedFDeriv_prod_vanish_zero k (fun q y => ψ y (γ q))
    (fun q => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (γ q)).contDiff.comp hψ_cd)
    (fun q => by simp [hψ0]) i hik
  change _ * ‖iteratedFDeriv ℝ i (fun y => ∏ q : Fin k, ψ y (γ q)) 0‖ * _ ≤ 0
  rw [h0, norm_zero, mul_zero, zero_mul]

theorem iteratedFDeriv_monoY_comp_smul_eq {ιY E : Type*} [Fintype ιY]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (γ : Fin k → ιY) {ψ : (ιY → ℝ) → (ιY → ℝ)} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    {H : (ιY → ℝ) → E} (hH_cd : ContDiff ℝ ∞ H) (v : Fin k → (ιY → ℝ)) :
    iteratedFDeriv ℝ k (fun y => monoY k γ (ψ y) • H y) 0 v =
      (iteratedFDeriv ℝ k (fun y => monoY k γ (fderiv ℝ ψ 0 y)) 0 v) • H 0 := by
  have hm_cd : ContDiff ℝ ∞ (fun y => monoY k γ (ψ y)) := (contDiff_monoY k γ).comp hψ_cd
  have hsplit : (fun y => monoY k γ (ψ y) • H y) =
      (fun y => monoY k γ (ψ y) • H 0) + (fun y => monoY k γ (ψ y) • (H y - H 0)) := by
    funext y; simp [smul_sub]
  have hrem0 : iteratedFDeriv ℝ k (fun y => monoY k γ (ψ y) • (H y - H 0)) 0 = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine (norm_iteratedFDeriv_smul_le hm_cd (hH_cd.sub contDiff_const) 0 (by simp)).trans ?_
    refine Finset.sum_nonpos fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases eq_or_lt_of_le hik with rfl | hlt
    · rw [Nat.sub_self, norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero]
    · have h0 := iteratedFDeriv_prod_vanish_zero k (fun q y => ψ y (γ q))
        (fun q => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (γ q)).contDiff.comp hψ_cd)
        (fun q => by simp [hψ0]) i hlt
      change _ * ‖iteratedFDeriv ℝ i (fun y => ∏ q : Fin k, ψ y (γ q)) 0‖ * _ ≤ 0
      rw [h0, norm_zero, mul_zero, zero_mul]
  have h1_cd : ContDiff ℝ ∞ (fun y => monoY k γ (ψ y) • H 0) := hm_cd.smul contDiff_const
  have h2_cd : ContDiff ℝ ∞ (fun y => monoY k γ (ψ y) • (H y - H 0)) := hm_cd.smul (hH_cd.sub contDiff_const)
  rw [hsplit, iteratedFDeriv_add_apply (h1_cd.contDiffAt.of_le (by simp))
    (h2_cd.contDiffAt.of_le (by simp)), hrem0, add_zero]
  let L0 : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (H 0)
  have hcomp : (fun y => monoY k γ (ψ y) • H 0) = L0 ∘ (fun y => monoY k γ (ψ y)) := by
    funext y; simp [L0]
  rw [hcomp, L0.iteratedFDeriv_comp_left (hm_cd.contDiffAt) (i := k) (by simp)]
  have hlin := iteratedFDeriv_prod_linearize_zero k (fun q y => ψ y (γ q))
    (fun q => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (γ q)).contDiff.comp hψ_cd)
    (fun q => by simp [hψ0])
  have hfd_proj : ∀ (q : Fin k) (y : ιY → ℝ),
      fderiv ℝ (fun z => ψ z (γ q)) 0 y = (fderiv ℝ ψ 0 y) (γ q) := fun q y => by
    let pr : (ιY → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιY => ℝ) (γ q)
    have h1 := (pr.hasFDerivAt.comp (0 : ιY → ℝ) (hψ_cd.differentiable (by simp) 0).hasFDerivAt).fderiv
    exact congrArg (fun L : (ιY → ℝ) →L[ℝ] ℝ => L y) h1
  have heq_mono : (fun y => ∏ q : Fin k, fderiv ℝ (fun z => ψ z (γ q)) 0 y) =
      fun y => monoY k γ (fderiv ℝ ψ 0 y) := by
    funext y; unfold monoY; exact Finset.prod_congr rfl fun q _ => hfd_proj q y
  rw [heq_mono] at hlin
  change L0 (iteratedFDeriv ℝ k (fun y => ∏ q : Fin k, ψ y (γ q)) 0 v) = _
  rw [hlin]
  simp [L0]

structure SmoothFiberRep (blk : Fin n → Fin r) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] where
  act : Psub blk → (E →L[ℂ] E)
  act_one : act 1 = ContinuousLinearMap.id ℂ E
  act_mul : ∀ p₁ p₂ : Psub blk, act (p₁ * p₂) = (act p₁).comp (act p₂)
  act_NP : ∀ u : NPsub blk, act ⟨u.1, NPsub_le_Psub blk u.2⟩ = ContinuousLinearMap.id ℂ E
  act_smoothOn : ∀ {s : Set (Automorphic.Arch.Mat n)} {p : Automorphic.Arch.Mat n → Psub blk}
    {v : Automorphic.Arch.Mat n → E},
    IsOpen s →
    (∀ i j : Fin n, ContDiffOn ℝ ∞ (fun M => ((p M).1 : Matrix (Fin n) (Fin n) ℝ) i j) s) →
    ContDiffOn ℝ ∞ v s →
    ContDiffOn ℝ ∞ (fun M => act (p M) (v M)) s
  act_deriv_bound : ∀ (m : ℕ) {s : Set (Automorphic.Arch.Mat n)} {p : Automorphic.Arch.Mat n → Psub blk}
    (_hs : IsOpen s)
    (_hp : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun M => ((p M).1 : Matrix (Fin n) (Fin n) ℝ) i j) s)
    (K : Set (Automorphic.Arch.Mat n)) (_hK : IsCompact K) (_hKs : K ⊆ s),
    ∃ C ≥ 0, ∀ (v : Automorphic.Arch.Mat n → E), ContDiffOn ℝ ∞ v s →
      ∀ (d : ℕ), d ≤ m → ∀ M ∈ K,
        ‖iteratedFDeriv ℝ d (fun M' => act (p M') (v M')) M‖ ≤
          C * ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j v M‖
  act_continuous_orbit : ∀ v : E, Continuous (fun p : Psub blk => act p v)

theorem SmoothFiberRep.act_inv_act {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (p : Psub blk) (v : E) :
    σ.act p⁻¹ (σ.act p v) = v := by
  have h := congrArg (fun L : E →L[ℂ] E => L v) (σ.act_mul p⁻¹ p)
  rw [inv_mul_cancel, σ.act_one] at h
  exact h.symm

theorem SmoothFiberRep.act_eq_zero_iff {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (p : Psub blk) (v : E) :
    σ.act p v = 0 ↔ v = 0 :=
  ⟨fun h => by rw [← σ.act_inv_act p v, h, map_zero], fun h => by rw [h, map_zero]⟩

def IndSmooth (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) : Submodule ℂ (GL (Fin n) ℝ → E) where
  carrier := {f | SmoothVec f ∧ ∀ (p : Psub blk) (g : GL (Fin n) ℝ), f (p.1 * g) = σ.act p (f g)}
  add_mem' {f₁ f₂} h₁ h₂ := by
    refine ⟨(h₁.1.add h₂.1).congr fun M hM => ?_, fun p g => by simp [h₁.2, h₂.2, map_add]⟩
    have h : IsUnit (Matrix.of M) := hM
    simp [extVec, h]
  zero_mem' := by
    refine ⟨(contDiffOn_const (c := (0 : E))).congr fun M hM => ?_, fun p g => by simp⟩
    have h : IsUnit (Matrix.of M) := hM
    simp [extVec, h]
  smul_mem' c {f} hf := by
    refine ⟨(hf.1.const_smul c).congr fun M hM => ?_, fun p g => by simp [hf.2]⟩
    have h : IsUnit (Matrix.of M) := hM
    simp [extVec, h]

def indRshift {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (u : GL (Fin n) ℝ) (f : IndSmooth blk σ) : IndSmooth blk σ :=
  ⟨fun g => f.1 (g * u), by
    have hmul : ContDiff ℝ ∞ (fun M : Automorphic.Arch.Mat n => toMat (Matrix.of M * (u : Matrix (Fin n) (Fin n) ℝ))) :=
      contDiff_mulRight (u : Matrix (Fin n) (Fin n) ℝ)
    have hcomp : ContDiffOn ℝ ∞ (fun M : Automorphic.Arch.Mat n =>
        extVec f.1 (toMat (Matrix.of M * (u : Matrix (Fin n) (Fin n) ℝ)))) (unitSet n) :=
      f.2.1.comp hmul.contDiffOn fun M hM => by
        have hM' : IsUnit (Matrix.of M) := hM
        exact toMat_mem (hM'.unit * u)
    refine hcomp.congr fun M hM => ?_
    have hM' : IsUnit (Matrix.of M) := hM
    simp only [extVec, hM', ↓reduceDIte]
    exact (extVec_toMat f.1 (hM'.unit * u)).symm,
   fun p g => by dsimp only; rw [mul_assoc, f.2.2 p (g * u)]⟩

def indMulLeftP {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (θ : GL (Fin n) ℝ → ℝ)
    (hθ_cd : ContDiffOn ℝ ∞ (fun M => θ (asGL M)) (unitSet n))
    (hθ_inv : ∀ (p : Psub blk) g, θ (p.1 * g) = θ g)
    (f : IndSmooth blk σ) : IndSmooth blk σ :=
  ⟨fun g => (θ g : ℂ) • f.1 g, by
    have h1 : ContDiffOn ℝ ∞ (fun M => θ (asGL M) • extVec f.1 M) (unitSet n) :=
      hθ_cd.smul f.2.1
    refine h1.congr fun M hM => ?_
    have hM' : IsUnit (Matrix.of M) := hM
    simp only [extVec, asGL, hM', ↓reduceDIte]
    exact ofReal_smul_eq (θ hM'.unit) (f.1 hM'.unit),
   fun p g => by dsimp only; rw [hθ_inv p g, f.2.2 p g, map_smul]⟩

structure ContWhittaker (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) where
  toLinearMap : IndSmooth blk σ →ₗ[ℂ] ℂ
  order : ℕ
  bound : ∃ C ≥ 0, ∀ f : IndSmooth blk σ, ‖toLinearMap f‖ ≤ C * cmNorm order (fun k : Ksub n => f.1 k.1)
  equiv : ∀ (u : Nsub n) (f : IndSmooth blk σ), toLinearMap (indRshift u.1 f) = psiInf n u * toLinearMap f

def chartFwd (blk : Fin n → Fin r) (c : CellType blk)
    (p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) : OppIdx blk → ℝ :=
  sliceFwd blk c (p.2, p.1)

def chartInv (blk : Fin n → Fin r) (c : CellType blk)
    (z : OppIdx blk → ℝ) : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) :=
  ((sliceInv blk c z).2, (sliceInv blk c z).1)

theorem chartFwd_chartInv (blk : Fin n → Fin r) (c : CellType blk) (z : OppIdx blk → ℝ) :
    chartFwd blk c (chartInv blk c z) = z :=
  sliceFwd_sliceInv blk c z

theorem chartInv_chartFwd (blk : Fin n → Fin r) (c : CellType blk)
    (p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :
    chartInv blk c (chartFwd blk c p) = p := by
  have h := sliceInv_sliceFwd blk c (p.2, p.1)
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem contDiff_chartFwd (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (chartFwd blk c) :=
  (contDiff_sliceFwd blk c).comp (contDiff_snd.prodMk contDiff_fst)

theorem contDiff_chartInv (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (chartInv blk c) :=
  (contDiff_snd.comp (contDiff_sliceInv blk c)).prodMk (contDiff_fst.comp (contDiff_sliceInv blk c))

def uTan (blk : Fin n → Fin r) (c : CellType blk) (a : TanIdx blk c → ℝ) : Nsub n :=
  ⟨(repW blk c)⁻¹ * (oppNPTanGL blk c a).1 * repW blk c, (oppNPTanGL blk c a).2.2⟩

def psiTan (blk : Fin n → Fin r) (c : CellType blk) (a : TanIdx blk c → ℝ) : ℂ :=
  psiInf n (uTan blk c a)

theorem psiTan_mul (blk : Fin n → Fin r) (c : CellType blk) (a b : TanIdx blk c → ℝ) :
    psiTan blk c (oppNPTanMul blk c a b) = psiTan blk c a * psiTan blk c b := by
  unfold psiTan
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change (repW blk c)⁻¹ * (oppGL blk (tanEmbed blk c (oppNPTanMul blk c a b))).1 * repW blk c =
    ((repW blk c)⁻¹ * (oppGL blk (tanEmbed blk c a)).1 * repW blk c) *
    ((repW blk c)⁻¹ * (oppGL blk (tanEmbed blk c b)).1 * repW blk c)
  rw [tanEmbed_oppNPTanMul, oppNPMul, oppGL_oppCoord]
  simp only [Subgroup.coe_mul]
  group

theorem psiTan_norm (blk : Fin n → Fin r) (c : CellType blk) (a : TanIdx blk c → ℝ) :
    ‖psiTan blk c a‖ = 1 := by
  unfold psiTan psiInf
  change ‖Complex.exp _‖ = 1
  have heq : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(superDiagSum ((uTan blk c a).1 : Matrix (Fin n) (Fin n) ℝ)) =
      ↑(2 * Real.pi * superDiagSum ((uTan blk c a).1 : Matrix (Fin n) (Fin n) ℝ)) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

theorem contDiff_psiTan (blk : Fin n → Fin r) (c : CellType blk) :
    ContDiff ℝ ∞ (psiTan blk c) := by
  have heq : psiTan blk c = fun a =>
      Complex.exp ((2 * Real.pi * Complex.I) *
        ((∑ j : Fin (n - 1), oppMat blk (tanEmbed blk c a)
          (repPerm blk c ⟨j.val, by omega⟩) (repPerm blk c ⟨j.val + 1, by omega⟩) : ℝ) : ℂ)) := by
    funext a
    unfold psiTan psiInf superDiagSum
    change Complex.exp _ = Complex.exp _
    congr 1
    have hsum : ∑ j : Fin (n - 1), ((uTan blk c a).1 : Matrix (Fin n) (Fin n) ℝ)
        ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ =
        ∑ j : Fin (n - 1), oppMat blk (tanEmbed blk c a)
          (repPerm blk c ⟨j.val, by omega⟩) (repPerm blk c ⟨j.val + 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (((repW blk c)⁻¹ * (oppGL blk (tanEmbed blk c a)).1 * repW blk c : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) _ _ = _
      rw [conj_repW_inv_apply]
      rfl
    rw [hsum]
  rw [heq]
  refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  change ContDiff ℝ ∞ (fun a => ∑ j : Fin (n - 1),
    oppMat blk (tanEmbed blk c a) (repPerm blk c ⟨j.val, by omega⟩) (repPerm blk c ⟨j.val + 1, by omega⟩))
  exact ContDiff.sum fun (j : Fin (n - 1)) _ =>
    (contDiff_oppMat_entry blk (repPerm blk c ⟨j.val, by omega⟩)
      (repPerm blk c ⟨j.val + 1, by omega⟩)).comp (contDiff_tanEmbed blk c)

open scoped Classical in
def extChartFun (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E) (g : GL (Fin n) ℝ) : E :=
  if hg : g ∈ chartOpen blk c then
    σ.act (lduP blk hg) (F (chartInv blk c (oppCoord blk (lduY blk hg))))
  else 0

theorem extChartFun_apply (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E)
    (p : Psub blk) (q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :
    extChartFun blk σ c F (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) = σ.act p (F q) := by
  have hg : p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c ∈ chartOpen blk c :=
    (mem_chartOpen_iff blk c _).mpr ⟨p, oppGL blk (chartFwd blk c q), rfl⟩
  unfold extChartFun
  rw [dite_eq_left hg]
  have hmul : (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (repW blk c)⁻¹ =
      p.1 * (oppGL blk (chartFwd blk c q)).1 := by group
  have hu := ldu_unique blk (p₁ := lduP blk hg) (p₂ := p) (y₁ := lduY blk hg)
    (y₂ := oppGL blk (chartFwd blk c q)) (by rw [lduP_mul_lduY blk hg, hmul])
  rw [hu.1, hu.2, oppCoord_oppGL, chartInv_chartFwd]

theorem extChartFun_equiv (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E) (p : Psub blk) (g : GL (Fin n) ℝ) :
    extChartFun blk σ c F (p.1 * g) = σ.act p (extChartFun blk σ c F g) := by
  by_cases hg : g ∈ chartOpen blk c
  · obtain ⟨p', y', rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
    have hrew : p.1 * (p'.1 * y'.1 * repW blk c) =
        (p * p').1 * (oppGL blk (chartFwd blk c (chartInv blk c (oppCoord blk y')))).1 * repW blk c := by
      rw [chartFwd_chartInv, oppGL_oppCoord]; simp only [Subgroup.coe_mul]; group
    have hrew2 : p'.1 * y'.1 * repW blk c =
        p'.1 * (oppGL blk (chartFwd blk c (chartInv blk c (oppCoord blk y')))).1 * repW blk c := by
      rw [chartFwd_chartInv, oppGL_oppCoord]
    rw [hrew, extChartFun_apply, hrew2, extChartFun_apply, σ.act_mul]
    rfl
  · have hpg : p.1 * g ∉ chartOpen blk c := fun hm =>
      hg (by simpa [← mul_assoc] using chartOpen_mul_left_P blk c p⁻¹ hm)
    simp only [extChartFun, dite_eq_right hg, dite_eq_right hpg, map_zero]

theorem tsupport_extChartFun_subset (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    {F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E} {K : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))}
    (hK : IsCompact K) (hF : tsupport F ⊆ K) :
    tsupport (extChartFun blk σ c F) ⊆
      {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ q ∈ K, g = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c} := by
  let S : Set (GL (Fin n) ℝ) :=
    {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ z ∈ chartFwd blk c '' K, g = p.1 * (oppGL blk z).1 * repW blk c}
  have hS_closed : IsClosed S :=
    isClosed_oppNP_image_of_isCompact blk c (hK.image (contDiff_chartFwd blk c).continuous)
  have hS_eq : S = {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ q ∈ K,
      g = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c} := by
    ext g; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨p, _, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨p, q, hq, rfl⟩
    · rintro ⟨p, q, hq, rfl⟩; exact ⟨p, chartFwd blk c q, ⟨q, hq, rfl⟩, rfl⟩
  rw [← hS_eq]
  refine closure_minimal (fun g hg => ?_) hS_closed
  by_cases hgc : g ∈ chartOpen blk c
  · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hgc
    let q := chartInv blk c (oppCoord blk y)
    have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
      rw [chartFwd_chartInv, oppGL_oppCoord]
    rw [hgy] at hg
    have hFq : F q ≠ 0 := by
      intro h0
      exact Function.mem_support.mp hg (by rw [extChartFun_apply, h0, map_zero])
    exact ⟨p, chartFwd blk c q, ⟨q, hF (subset_tsupport F hFq), rfl⟩, hgy⟩
  · exfalso
    exact Function.mem_support.mp hg (by simp [extChartFun, hgc])

open scoped Classical in
def chartPMap (blk : Fin n → Fin r) (c : CellType blk) (M : Automorphic.Arch.Mat n) : Psub blk :=
  if h : asGL M ∈ chartOpen blk c then lduP blk h else 1

def chartMulW (blk : Fin n → Fin r) (c : CellType blk) (M : Automorphic.Arch.Mat n) : Automorphic.Arch.Mat n :=
  toMat (Matrix.of M * (((repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))

def chartMatOpen (blk : Fin n → Fin r) (c : CellType blk) : Set (Automorphic.Arch.Mat n) :=
  {M : Automorphic.Arch.Mat n | M ∈ unitSet n ∧ asGL M ∈ chartOpen blk c}

theorem isOpen_chartMatOpen (blk : Fin n → Fin r) (c : CellType blk) :
    IsOpen (chartMatOpen blk c) := by
  have heq : chartMatOpen blk c = unitSet n ∩ asGL ⁻¹' chartOpen blk c := by ext M; rfl
  rw [heq]
  exact (continuousOn_asGL n).isOpen_inter_preimage isOpen_unitSet (isOpen_chartOpen blk c)

theorem chartMulW_eq_val (blk : Fin n → Fin r) (c : CellType blk)
    {M : Automorphic.Arch.Mat n} (hM : M ∈ unitSet n) :
    Matrix.of (chartMulW blk c M) =
      ((asGL M * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [chartMulW, asGL, hM', ↓reduceDIte, Units.val_mul]
  rfl

theorem chartMulW_mem_lduFunSet (blk : Fin n → Fin r) (c : CellType blk)
    {M : Automorphic.Arch.Mat n} (hM : M ∈ chartMatOpen blk c) :
    chartMulW blk c M ∈ lduFunSet blk := by
  change Matrix.of (chartMulW blk c M) ∈ lduMatSet blk
  rw [chartMulW_eq_val blk c hM.1]
  exact hM.2

theorem contDiffOn_chartPMap (blk : Fin n → Fin r) (c : CellType blk) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun M => ((chartPMap blk c M).1 : Matrix (Fin n) (Fin n) ℝ) i j) (chartMatOpen blk c) := by
  have hmulW_cd : ContDiff ℝ ∞ (chartMulW blk c) := contDiff_mulRight _
  let fQ : Automorphic.Arch.Mat n → Fin n → Fin n → ℝ :=
    fun M x y => lduQMat blk (Matrix.of (chartMulW blk c M)) x y
  have hfQ_cd : ContDiffOn ℝ ∞ fQ (chartMatOpen blk c) :=
    contDiffOn_pi.mpr fun x => contDiffOn_pi.mpr fun y =>
      (contDiffOn_lduQMat_entry blk x y).comp hmulW_cd.contDiffOn
        (fun M hM => chartMulW_mem_lduFunSet blk c hM)
  have hfQ_det : ∀ M ∈ chartMatOpen blk c, fQ M ∈ {N : Fin n → Fin n → ℝ | IsUnit (Matrix.of N).det} := fun M hM => by
    change IsUnit (lduQMat blk (Matrix.of (chartMulW blk c M))).det
    have hY := lduYMat_det (chartMulW_mem_lduFunSet blk c hM)
    have hmul_det : (lduQMat blk (Matrix.of (chartMulW blk c M))).det *
        (Matrix.of (chartMulW blk c M)).det = 1 := by
      rw [← Matrix.det_mul]; exact hY
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul_det)
  refine ((contDiffOn_matrix_inv_entry i j).comp hfQ_cd hfQ_det).congr fun M hM => ?_
  have hch : asGL M ∈ chartOpen blk c := hM.2
  simp only [chartPMap, hch, ↓reduceDIte]
  have hmul : (lduP blk hch).1 * (lduY blk hch).1 = asGL M * (repW blk c)⁻¹ := lduP_mul_lduY blk hch
  have hYmat : ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) = lduYMat blk (Matrix.of (chartMulW blk c M)) := by
    change lduYMat blk ((asGL M * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = _
    rw [← chartMulW_eq_val blk c hM.1]
  have hQmul : lduQMat blk (Matrix.of (chartMulW blk c M)) * ((lduP blk hch).1 : Matrix (Fin n) (Fin n) ℝ) *
      ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) = ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.mul_assoc, ← Units.val_mul, hmul, hYmat, ← chartMulW_eq_val blk c hM.1]
    rfl
  have hQP : lduQMat blk (Matrix.of (chartMulW blk c M)) * ((lduP blk hch).1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have hinv := congrArg (fun A => A * (((lduY blk hch).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) hQmul
    have hmul1 : ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) *
        (((lduY blk hch).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.mul_assoc, hmul1, Matrix.mul_one] at hinv
    exact hinv
  have hPeq : ((lduP blk hch).1 : Matrix (Fin n) (Fin n) ℝ) = (lduQMat blk (Matrix.of (chartMulW blk c M)))⁻¹ :=
    (Matrix.inv_eq_right_inv hQP).symm
  rw [hPeq]
  rfl

theorem extChartFun_smooth (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    {F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E}
    (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) :
    SmoothVec (extChartFun blk σ c F) := by
  have hS_closed : IsClosed (tsupport (extChartFun blk σ c F)) := isClosed_tsupport _
  have hS_sub : tsupport (extChartFun blk σ c F) ⊆ chartOpen blk c := by
    refine (tsupport_extChartFun_subset blk σ c hF_supp subset_rfl).trans ?_
    rintro g ⟨p, q, _, rfl⟩
    exact (mem_chartOpen_iff blk c _).mpr ⟨p, oppGL blk (chartFwd blk c q), rfl⟩
  let φMap : Automorphic.Arch.Mat n → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) := fun M =>
    chartInv blk c (fun p => lduYMat blk (Matrix.of (chartMulW blk c M)) p.1.1 p.1.2)
  have hφMap_cd : ContDiffOn ℝ ∞ φMap (chartMatOpen blk c) :=
    (contDiff_chartInv blk c).comp_contDiffOn
      ((contDiffOn_lduYCoord blk).comp (contDiff_mulRight _).contDiffOn
        (fun M hM => chartMulW_mem_lduFunSet blk c hM))
  have hU_cd : ContDiffOn ℝ ∞ (extVec (extChartFun blk σ c F)) (chartMatOpen blk c) := by
    have hact := σ.act_smoothOn (isOpen_chartMatOpen blk c) (contDiffOn_chartPMap blk c)
      (hF_cd.comp_contDiffOn hφMap_cd)
    refine hact.congr fun M hM => ?_
    have hM' : IsUnit (Matrix.of M) := hM.1
    have hch : asGL M ∈ chartOpen blk c := hM.2
    have heq_as : hM'.unit = asGL M := by simp only [asGL, hM', ↓reduceDIte]
    simp only [extVec, hM', ↓reduceDIte, heq_as, extChartFun, hch, chartPMap, φMap]
    congr 3
    funext q
    change lduYMat blk ((asGL M * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2 = _
    rw [← chartMulW_eq_val blk c hM.1]
  intro M hM
  by_cases hMU : M ∈ chartMatOpen blk c
  · exact (hU_cd.contDiffAt ((isOpen_chartMatOpen blk c).mem_nhds hMU)).contDiffWithinAt
  · have hnot : asGL M ∉ tsupport (extChartFun blk σ c F) := fun hm =>
      hMU ⟨hM, hS_sub hm⟩
    have hopenV : IsOpen (unitSet n ∩ asGL ⁻¹' (tsupport (extChartFun blk σ c F))ᶜ) :=
      (continuousOn_asGL n).isOpen_inter_preimage isOpen_unitSet hS_closed.isOpen_compl
    have hev : extVec (extChartFun blk σ c F) =ᶠ[𝓝 M] fun _ => (0 : E) := by
      filter_upwards [hopenV.mem_nhds ⟨hM, hnot⟩] with N hN
      have hN' : IsUnit (Matrix.of N) := hN.1
      have heq_as : hN'.unit = asGL N := by simp only [asGL, hN', ↓reduceDIte]
      simp only [extVec, hN', ↓reduceDIte, heq_as]
      exact image_eq_zero_of_notMem_tsupport hN.2
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

def extChart (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E)
    (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F) : IndSmooth blk σ :=
  ⟨extChartFun blk σ c F, extChartFun_smooth blk σ c hF_cd hF_supp, extChartFun_equiv blk σ c F⟩

theorem cmNorm_extChart_le (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk) (m : ℕ)
    (K : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))) (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E),
      ContDiff ℝ ∞ F → tsupport F ⊆ K →
      cmNorm m (fun k : Ksub n => extChartFun blk σ c F k.1) ≤ C * euclidCmNorm m F := by
  let S : Set (GL (Fin n) ℝ) :=
    {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ q ∈ K, g = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c}
  have hS_closed : IsClosed S := by
    have heq : S = {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ z ∈ chartFwd blk c '' K,
        g = p.1 * (oppGL blk z).1 * repW blk c} := by
      ext g; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨p, q, hq, rfl⟩; exact ⟨p, chartFwd blk c q, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨p, _, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨p, q, hq, rfl⟩
    rw [heq]
    exact isClosed_oppNP_image_of_isCompact blk c (hK.image (contDiff_chartFwd blk c).continuous)
  let K_M : Set (Automorphic.Arch.Mat n) :=
    (fun k : Ksub n => toMat (k.1 : Matrix (Fin n) (Fin n) ℝ)) '' {k : Ksub n | k.1 ∈ S}
  have hKM_comp : IsCompact K_M := by
    have hc : IsClosed {k : Ksub n | k.1 ∈ S} := hS_closed.preimage continuous_subtype_val
    exact hc.isCompact.image (continuous_pi fun i => continuous_pi fun j =>
      (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)
  have hKM_sub : K_M ⊆ chartMatOpen blk c := by
    rintro M ⟨k, hk, rfl⟩
    refine ⟨toMat_mem k.1, ?_⟩
    rw [asGL_toMat]
    obtain ⟨p, q, _, hkeq⟩ := hk
    rw [hkeq]
    exact (mem_chartOpen_iff blk c _).mpr ⟨p, oppGL blk (chartFwd blk c q), rfl⟩
  let φMap : Automorphic.Arch.Mat n → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) := fun M =>
    chartInv blk c (fun p => lduYMat blk (Matrix.of (chartMulW blk c M)) p.1.1 p.1.2)
  have hφMap_cd : ContDiffOn ℝ ∞ φMap (chartMatOpen blk c) :=
    (contDiff_chartInv blk c).comp_contDiffOn
      ((contDiffOn_lduYCoord blk).comp (contDiff_mulRight _).contDiffOn
        (fun M hM => chartMulW_mem_lduFunSet blk c hM))
  obtain ⟨C₁, hC₁, hcm_bd⟩ := cmNorm_le_of_smoothVec (n := n) (E := E) m
  obtain ⟨C₂, hC₂, hact_bd⟩ := σ.act_deriv_bound m (isOpen_chartMatOpen blk c)
    (contDiffOn_chartPMap blk c) K_M hKM_comp hKM_sub
  have hD_ex : ∃ D ≥ 1, ∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ M ∈ K_M,
      ‖iteratedFDerivWithin ℝ i φMap (chartMatOpen blk c) M‖ ≤ D ^ i := by
    have hbd1 : ∀ i : Fin (m + 1), ∃ B ≥ 0, ∀ M ∈ K_M,
        ‖iteratedFDerivWithin ℝ i.val φMap (chartMatOpen blk c) M‖ ≤ B := fun i => by
      have hcont := hφMap_cd.continuousOn_iteratedFDerivWithin (m := i.val) (by simp)
        (isOpen_chartMatOpen blk c).uniqueDiffOn
      obtain ⟨B, hB⟩ := hKM_comp.exists_bound_of_continuousOn (hcont.mono hKM_sub)
      exact ⟨max B 0, le_max_right _ _, fun M hM => (hB M hM).trans (le_max_left _ _)⟩
    choose B hB_nn hB_bd using hbd1
    let D : ℝ := 1 + ∑ i : Fin (m + 1), B i
    have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), B i := Finset.sum_nonneg fun i _ => hB_nn i
    refine ⟨D, by dsimp only [D]; linarith, fun i hi1 him M hM => ?_⟩
    have hBi : B ⟨i, Nat.lt_succ_of_le him⟩ ≤ D := by
      dsimp only [D]
      have hle := Finset.single_le_sum (f := B) (fun j _ => hB_nn j) (Finset.mem_univ ⟨i, Nat.lt_succ_of_le him⟩)
      linarith
    have hD1 : 1 ≤ D := by dsimp only [D]; linarith
    calc ‖iteratedFDerivWithin ℝ i φMap (chartMatOpen blk c) M‖
        ≤ B ⟨i, Nat.lt_succ_of_le him⟩ := hB_bd ⟨i, Nat.lt_succ_of_le him⟩ M hM
      _ ≤ D := hBi
      _ = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi1
  obtain ⟨D, hD1, hD_bd⟩ := hD_ex
  let C₃ : ℝ := ∑ j ∈ Finset.range (m + 1), (j.factorial : ℝ) * D ^ j
  have hC₃ : 0 ≤ C₃ := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨C₁ * (m + 1 : ℝ) * C₂ * C₃, by positivity, fun F hF_cd hF_K => ?_⟩
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport F).trans hF_K)
  have hsm := extChartFun_smooth blk σ c hF_cd hF_supp
  refine (hcm_bd _ hsm).trans ?_
  have hpt : ∀ j ∈ Finset.range (m + 1), ∀ k : Ksub n,
      ‖iteratedFDeriv ℝ j (extVec (extChartFun blk σ c F)) (toMat k.1)‖ ≤
        C₂ * C₃ * euclidCmNorm m F := by
    intro j hj k
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hkS : k.1 ∈ S
    · have hkM : toMat (k.1 : Matrix (Fin n) (Fin n) ℝ) ∈ K_M := ⟨k, hkS, rfl⟩
      have hkU : toMat (k.1 : Matrix (Fin n) (Fin n) ℝ) ∈ chartMatOpen blk c := hKM_sub hkM
      have heqU : Set.EqOn (extVec (extChartFun blk σ c F))
          (fun M => σ.act (chartPMap blk c M) (F (φMap M))) (chartMatOpen blk c) := by
        intro M hM
        have hM' : IsUnit (Matrix.of M) := hM.1
        have hch : asGL M ∈ chartOpen blk c := hM.2
        have heq_as : hM'.unit = asGL M := by simp only [asGL, hM', ↓reduceDIte]
        simp only [extVec, hM', ↓reduceDIte, heq_as, extChartFun, hch, chartPMap, φMap]
        congr 3
        funext q
        change lduYMat blk ((asGL M * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) q.1.1 q.1.2 = _
        rw [← chartMulW_eq_val blk c hM.1]
      have hev : extVec (extChartFun blk σ c F) =ᶠ[𝓝 (toMat k.1)]
          fun M => σ.act (chartPMap blk c M) (F (φMap M)) :=
        Filter.eventuallyEq_of_mem ((isOpen_chartMatOpen blk c).mem_nhds hkU) heqU
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      refine (hact_bd (F ∘ φMap) (hF_cd.comp_contDiffOn hφMap_cd) j hjm (toMat k.1) hkM).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂
      dsimp only [C₃]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← iteratedFDerivWithin_of_isOpen i (isOpen_chartMatOpen blk c) hkU]
      have hcomp := norm_iteratedFDerivWithin_comp_le hF_cd.contDiffOn hφMap_cd (by simp)
        uniqueDiffOn_univ (isOpen_chartMatOpen blk c).uniqueDiffOn (Set.mapsTo_univ _ _) hkU
        (C := euclidCmNorm m F) (D := D)
        (fun l hl => by
          rw [iteratedFDerivWithin_univ]
          have hlm : l ≤ m := hl.trans him
          exact (le_ciSup (bddAbove_norm_iteratedFDeriv_of_compactSupport hF_cd hF_supp l) _).trans
            (Finset.single_le_sum (f := fun d => ⨆ x, ‖iteratedFDeriv ℝ d F x‖)
              (fun d _ => Real.iSup_nonneg fun _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlm))))
        (fun l hl1 hli => hD_bd l hl1 (hli.trans him) (toMat k.1) hkM)
      linarith [hcomp]
    · have hopenV : IsOpen (unitSet n ∩ asGL ⁻¹' Sᶜ) :=
        (continuousOn_asGL n).isOpen_inter_preimage isOpen_unitSet hS_closed.isOpen_compl
      have hmemV : toMat (k.1 : Matrix (Fin n) (Fin n) ℝ) ∈ unitSet n ∩ asGL ⁻¹' Sᶜ :=
        ⟨toMat_mem k.1, by simpa [asGL_toMat] using hkS⟩
      have hev : extVec (extChartFun blk σ c F) =ᶠ[𝓝 (toMat k.1)] fun _ => (0 : E) := by
        filter_upwards [hopenV.mem_nhds hmemV] with M hM
        have hM' : IsUnit (Matrix.of M) := hM.1
        have heq_as : hM'.unit = asGL M := by simp only [asGL, hM', ↓reduceDIte]
        simp only [extVec, hM', ↓reduceDIte, heq_as]
        exact image_eq_zero_of_notMem_tsupport fun hm =>
          hM.2 (tsupport_extChartFun_subset blk σ c hK hF_K hm)
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun_eq, norm_zero]
      exact mul_nonneg (mul_nonneg hC₂ hC₃) (euclidCmNorm_nonneg m F)
  have hsum_le : ∑ j ∈ Finset.range (m + 1), ⨆ k : Ksub n,
      ‖iteratedFDeriv ℝ j (extVec (extChartFun blk σ c F)) (toMat k.1)‖ ≤
      (m + 1 : ℝ) * (C₂ * C₃ * euclidCmNorm m F) := by
    have hcard : (m + 1 : ℝ) * (C₂ * C₃ * euclidCmNorm m F) =
        ∑ _ ∈ Finset.range (m + 1), (C₂ * C₃ * euclidCmNorm m F) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [hcard]
    exact Finset.sum_le_sum fun j hj => ciSup_le fun k => hpt j hj k
  calc C₁ * ∑ j ∈ Finset.range (m + 1), ⨆ k : Ksub n,
          ‖iteratedFDeriv ℝ j (extVec (extChartFun blk σ c F)) (toMat k.1)‖
      ≤ C₁ * ((m + 1 : ℝ) * (C₂ * C₃ * euclidCmNorm m F)) := mul_le_mul_of_nonneg_left hsum_le hC₁
    _ = C₁ * (m + 1 : ℝ) * C₂ * C₃ * euclidCmNorm m F := by ring

theorem pullbackChart_compactSupport {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (c : CellType blk) (f : IndSmooth blk σ)
    (hsupp : tsupport f.1 ⊆ chartOpen blk c) :
    let F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E :=
      fun q => f.1 ((oppGL blk (chartFwd blk c q)).1 * repW blk c)
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      extChartFun blk σ c F = f.1 := by
  intro F
  have hF_cd : ContDiff ℝ ∞ F := by
    let gMap : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → Automorphic.Arch.Mat n := fun q =>
      toMat (((oppGL blk (chartFwd blk c q)).1 * repW blk c : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    have hgMap_cd : ContDiff ℝ ∞ gMap := by
      refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
      have heq : (fun q => gMap q i j) = fun q =>
          ∑ m : Fin n, oppMat blk (chartFwd blk c q) i m * (repW blk c : Matrix (Fin n) (Fin n) ℝ) m j := by
        funext q; change (oppMat blk (chartFwd blk c q) * (repW blk c : Matrix (Fin n) (Fin n) ℝ)) i j = _
        rw [Matrix.mul_apply]
      rw [heq]
      exact ContDiff.sum fun m _ => ((contDiff_oppMat_entry blk i m).comp (contDiff_chartFwd blk c)).mul contDiff_const
    have hcomp : F = extVec f.1 ∘ gMap := by
      funext q; exact (extVec_toMat f.1 _).symm
    rw [hcomp]
    exact f.2.1.comp_contDiff hgMap_cd fun q => toMat_mem _
  have hF_supp : HasCompactSupport F := by
    let Kf : Set (Ksub n) := {k : Ksub n | k.1 ∈ tsupport f.1}
    have hKf_comp : IsCompact Kf := ((isClosed_tsupport f.1).preimage continuous_subtype_val).isCompact
    let chartCoordK : Ksub n → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) := fun k =>
      chartInv blk c (fun p => lduYMat blk ((k.1 * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2)
    have hcoord_cont : ContinuousOn chartCoordK Kf := by
      have hmul : Continuous (fun k : Ksub n =>
          toMat ((k.1 * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :=
        continuous_pi fun i => continuous_pi fun j =>
          (Units.continuous_val.comp ((continuous_subtype_val).mul continuous_const)).matrix_elem i j
      have hmem : ∀ k ∈ Kf, toMat ((k.1 * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈ lduFunSet blk :=
        fun k hk => hsupp hk
      exact (contDiff_chartInv blk c).continuous.comp_continuousOn
        ((contDiffOn_lduYCoord blk).continuousOn.comp hmul.continuousOn hmem)
    refine HasCompactSupport.of_support_subset_isCompact (hKf_comp.image_of_continuousOn hcoord_cont) fun q hq => ?_
    let g : GL (Fin n) ℝ := (oppGL blk (chartFwd blk c q)).1 * repW blk c
    have hg_ne : f.1 g ≠ 0 := Function.mem_support.mp hq
    let k : Ksub n := ⟨ort g, ort_mem g⟩
    have hk_ne : f.1 k.1 ≠ 0 := by
      have hsplit : g = tri g * k.1 := split_real g
      have h1 : f.1 g = σ.act ⟨tri g, Bsub_le_Psub hblk (tri_mem g)⟩ (f.1 k.1) := by
        conv_lhs => rw [hsplit]
        exact f.2.2 ⟨tri g, Bsub_le_Psub hblk (tri_mem g)⟩ k.1
      intro h0; exact hg_ne (by rw [h1, h0, map_zero])
    refine ⟨k, subset_tsupport _ hk_ne, ?_⟩
    have hk_ch : k.1 ∈ chartOpen blk c := hsupp (subset_tsupport _ hk_ne)
    have hk_eq : k.1 * (repW blk c)⁻¹ = (tri g)⁻¹ * (oppGL blk (chartFwd blk c q)).1 := by
      have hs := split_real g
      change ort g * (repW blk c)⁻¹ = _
      calc ort g * (repW blk c)⁻¹ = (tri g)⁻¹ * (tri g * ort g) * (repW blk c)⁻¹ := by group
        _ = (tri g)⁻¹ * g * (repW blk c)⁻¹ := by rw [← hs]
        _ = (tri g)⁻¹ * (oppGL blk (chartFwd blk c q)).1 := by dsimp only [g]; group
    have hu := ldu_unique blk (p₁ := lduP blk hk_ch)
      (p₂ := ⟨(tri g)⁻¹, (Psub blk).inv_mem (Bsub_le_Psub hblk (tri_mem g))⟩)
      (y₁ := lduY blk hk_ch) (y₂ := oppGL blk (chartFwd blk c q))
      (by rw [lduP_mul_lduY blk hk_ch, hk_eq])
    have hy_eq : (fun p : OppIdx blk =>
        lduYMat blk ((k.1 * (repW blk c)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2) =
        chartFwd blk c q := by
      change oppCoord blk (lduY blk hk_ch) = _
      rw [hu.2, oppCoord_oppGL]
    dsimp only [chartCoordK]
    rw [hy_eq, chartInv_chartFwd]
  refine ⟨hF_cd, hF_supp, ?_⟩
  funext g
  by_cases hg : g ∈ chartOpen blk c
  · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
    let q := chartInv blk c (oppCoord blk y)
    have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
      rw [chartFwd_chartInv, oppGL_oppCoord]
    rw [hgy, extChartFun_apply]
    dsimp only [F]
    rw [mul_assoc, f.2.2 p]
  · simp only [extChartFun, dite_eq_right hg]
    exact (image_eq_zero_of_notMem_tsupport fun hm => hg (hsupp hm)).symm

def chartFwdLin (blk : Fin n → Fin r) (c : CellType blk) :
    ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) →L[ℝ] (OppIdx blk → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    if h : tanPred blk c p then
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TanIdx blk c => ℝ) ⟨p, h⟩).comp
        (ContinuousLinearMap.fst ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ))
    else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NormIdx blk c => ℝ)
        ⟨p, (not_tanPred_iff_normPred blk c p).mp h⟩).comp
        (ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ))

def chartInvLin (blk : Fin n → Fin r) (c : CellType blk) :
    (OppIdx blk → ℝ) →L[ℝ] ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
  (ContinuousLinearMap.pi fun q : TanIdx blk c =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) q.1).prod
  (ContinuousLinearMap.pi fun q : NormIdx blk c =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) q.1)

theorem chartFwdLin_apply (blk : Fin n → Fin r) (c : CellType blk)
    (q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) (p : OppIdx blk) :
    chartFwdLin blk c q p = tanEmbed blk c q.1 p + normEmbed blk c q.2 p := by
  by_cases h : tanPred blk c p
  · have hn : ¬ normPred blk c p := fun hm => not_lt_of_gt h hm
    simp [chartFwdLin, h, hn, tanEmbed, normEmbed]
  · have hn : normPred blk c p := (not_tanPred_iff_normPred blk c p).mp h
    simp [chartFwdLin, h, hn, tanEmbed, normEmbed]

theorem chartFwdLin_comp_chartInvLin (blk : Fin n → Fin r) (c : CellType blk) :
    (chartFwdLin blk c).comp (chartInvLin blk c) = ContinuousLinearMap.id ℝ (OppIdx blk → ℝ) := by
  apply ContinuousLinearMap.ext
  intro z
  funext p
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, chartFwdLin_apply]
  by_cases h : tanPred blk c p
  · have hn : ¬ normPred blk c p := fun hm => not_lt_of_gt h hm
    simp [chartInvLin, tanEmbed, normEmbed, h, hn]
  · have hn : normPred blk c p := (not_tanPred_iff_normPred blk c p).mp h
    simp [chartInvLin, tanEmbed, normEmbed, h, hn]

theorem hasFDerivAt_chartFwd_zero (blk : Fin n → Fin r) (c : CellType blk) :
    HasFDerivAt (chartFwd blk c) (chartFwdLin blk c) 0 := by
  have hpi : chartFwdLin blk c = ContinuousLinearMap.pi fun p =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p).comp (chartFwdLin blk c) := by
    apply ContinuousLinearMap.ext; intro q; funext p; simp
  rw [hpi]
  change HasFDerivAt (fun q p => chartFwd blk c q p) _ 0
  rw [hasFDerivAt_pi]
  intro p
  have heq : (fun q => chartFwd blk c q p) = fun q =>
      normEmbed blk c q.2 p + tanEmbed blk c q.1 p +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
          oppMat blk (normEmbed blk c q.2) p.1.1 k * oppMat blk (tanEmbed blk c q.1) k p.1.2 := by
    funext q
    change (oppMat blk (normEmbed blk c q.2) * oppMat blk (tanEmbed blk c q.1)) p.1.1 p.1.2 = _
    exact oppMat_mul_apply blk (normEmbed blk c q.2) (tanEmbed blk c q.1) p
  rw [heq]
  have hlin : HasFDerivAt (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) =>
      normEmbed blk c q.2 p + tanEmbed blk c q.1 p)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p).comp (chartFwdLin blk c)) 0 := by
    have hfun : (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) =>
        normEmbed blk c q.2 p + tanEmbed blk c q.1 p) =
        fun q => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p).comp
          (chartFwdLin blk c)) q := by
      funext q
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, chartFwdLin_apply, add_comm]
    rw [hfun]
    exact ContinuousLinearMap.hasFDerivAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : OppIdx blk => ℝ) p).comp (chartFwdLin blk c))
  have hquad : HasFDerivAt (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        oppMat blk (normEmbed blk c q.2) p.1.1 k * oppMat blk (tanEmbed blk c q.1) k p.1.2)
      (0 : ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) →L[ℝ] ℝ) 0 := by
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin n => blk p.1.2 < blk k ∧ blk k < blk p.1.1),
        HasFDerivAt (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) =>
          oppMat blk (normEmbed blk c q.2) p.1.1 k * oppMat blk (tanEmbed blk c q.1) k p.1.2)
          (0 : ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) →L[ℝ] ℝ) 0 := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hne1 : p.1.1 ≠ k := fun e => (ne_of_gt hk'.2) (congrArg blk e)
      have hne2 : k ≠ p.1.2 := fun e => (ne_of_gt hk'.1) (congrArg blk e)
      have hcd1 : ContDiff ℝ ∞ (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) =>
          oppMat blk (normEmbed blk c q.2) p.1.1 k) := by
        have h1 : ContDiff ℝ ∞ (normEmbed blk c) := contDiff_pi.mpr fun q' => by
          by_cases hq : normPred blk c q'
          · simp only [normEmbed, hq, ↓reduceDIte]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : NormIdx blk c => ℝ) ⟨q', hq⟩).contDiff
          · simp only [normEmbed, hq, ↓reduceDIte]; exact contDiff_const
        exact (contDiff_oppMat_entry blk p.1.1 k).comp (h1.comp contDiff_snd)
      have hcd2 : ContDiff ℝ ∞ (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) =>
          oppMat blk (tanEmbed blk c q.1) k p.1.2) :=
        (contDiff_oppMat_entry blk k p.1.2).comp ((contDiff_tanEmbed blk c).comp contDiff_fst)
      have h01 : oppMat blk (normEmbed blk c (0 : NormIdx blk c → ℝ)) p.1.1 k = 0 := by
        simp [oppMat, hne1, normEmbed]
      have h02 : oppMat blk (tanEmbed blk c (0 : TanIdx blk c → ℝ)) k p.1.2 = 0 := by
        simp [oppMat, hne2, tanEmbed]
      have hm := (hcd1.differentiable (by simp) 0).hasFDerivAt.mul (hcd2.differentiable (by simp) 0).hasFDerivAt
      refine hm.congr_fderiv ?_
      change oppMat blk (normEmbed blk c 0) p.1.1 k • _ + oppMat blk (tanEmbed blk c 0) k p.1.2 • _ = 0
      rw [h01, h02, zero_smul, zero_smul, add_zero]
    simpa using HasFDerivAt.fun_sum hterm
  simpa only [add_zero] using hlin.fun_add hquad

theorem hasFDerivAt_chartInv_zero (blk : Fin n → Fin r) (c : CellType blk) :
    HasFDerivAt (chartInv blk c) (chartInvLin blk c) 0 := by
  have h0 : chartFwd blk c 0 = 0 := by
    unfold chartFwd sliceFwd
    have h1 : normEmbed blk c 0 = 0 := by funext p; unfold normEmbed; split_ifs <;> rfl
    change oppCoord blk (oppGL blk (normEmbed blk c 0) * oppGL blk (tanEmbed blk c 0)) = 0
    rw [h1, tanEmbed_zero, oppGL_zero, mul_one, ← oppGL_zero, oppCoord_oppGL]
  have hd_inv : HasFDerivAt (chartInv blk c) (fderiv ℝ (chartInv blk c) 0) 0 :=
    ((contDiff_chartInv blk c).differentiable (by simp) 0).hasFDerivAt
  have hd_inv' : HasFDerivAt (chartInv blk c) (fderiv ℝ (chartInv blk c) 0) (chartFwd blk c 0) := by
    rwa [h0]
  have hcomp : HasFDerivAt (chartInv blk c ∘ chartFwd blk c)
      ((fderiv ℝ (chartInv blk c) 0).comp (chartFwdLin blk c)) 0 :=
    hd_inv'.comp (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) (hasFDerivAt_chartFwd_zero blk c)
  have hid : (chartInv blk c ∘ chartFwd blk c) = id := funext (chartInv_chartFwd blk c)
  rw [hid] at hcomp
  have heq_id : (fderiv ℝ (chartInv blk c) 0).comp (chartFwdLin blk c) =
      ContinuousLinearMap.id ℝ ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
    hcomp.unique (hasFDerivAt_id 0)
  have hL : fderiv ℝ (chartInv blk c) 0 = chartInvLin blk c := by
    calc fderiv ℝ (chartInv blk c) 0
        = (fderiv ℝ (chartInv blk c) 0).comp (ContinuousLinearMap.id ℝ (OppIdx blk → ℝ)) := by
            apply ContinuousLinearMap.ext; intro z; simp
      _ = (fderiv ℝ (chartInv blk c) 0).comp ((chartFwdLin blk c).comp (chartInvLin blk c)) := by
            rw [chartFwdLin_comp_chartInvLin]
      _ = ((fderiv ℝ (chartInv blk c) 0).comp (chartFwdLin blk c)).comp (chartInvLin blk c) := by
            apply ContinuousLinearMap.ext; intro z; simp
      _ = chartInvLin blk c := by
            rw [heq_id]; apply ContinuousLinearMap.ext; intro z; simp
  rwa [hL] at hd_inv

theorem oppGL_chartFwd (blk : Fin n → Fin r) (c : CellType blk)
    (q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :
    (oppGL blk (chartFwd blk c q)).1 = (oppNPNormGL blk c q.2).1 * (oppNPTanGL blk c q.1).1 := by
  unfold chartFwd sliceFwd
  rw [oppGL_oppCoord, Subgroup.coe_mul]
  rfl

theorem chartConj_act_smooth {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (c : CellType blk)
    (u₀ : Nsub n) (v : GL (Fin n) ℝ) (hv_NP : v ∈ NPsub blk)
    (Ω : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)))
    (conjPhi : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))
    (conjP : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → Psub blk)
    (hprod_eq : ∀ q ∈ Ω, ((oppGL blk (chartFwd blk c q)).1 * repW blk c) * u₀.1 =
      (⟨v, NPsub_le_Psub blk hv_NP⟩ * conjP q).1 * (oppGL blk (chartFwd blk c (conjPhi q))).1 * repW blk c)
    (v₀ : E) :
    ContDiffOn ℝ ∞ (fun q => σ.act (conjP q) v₀) Ω := by
  have hv_P : v ∈ Psub blk := NPsub_le_Psub blk hv_NP
  let gM : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → Automorphic.Arch.Mat n := fun q =>
    toMat (((oppGL blk (chartFwd blk c q)).1 * repW blk c * u₀.1 : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)
  have hgM_cd : ContDiff ℝ ∞ gM := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    let R : Matrix (Fin n) (Fin n) ℝ := (repW blk c * u₀.1 : GL (Fin n) ℝ)
    have heq : (fun q => gM q i j) = fun q =>
        ∑ k : Fin n, oppMat blk (chartFwd blk c q) i k * R k j := by
      funext q
      dsimp only [gM, toMat, R]
      rw [mul_assoc, Units.val_mul]
      exact Matrix.mul_apply
    rw [heq]
    exact ContDiff.sum fun k _ =>
      ((contDiff_oppMat_entry blk i k).comp (contDiff_chartFwd blk c)).mul contDiff_const
  have hgM_mem : ∀ q ∈ Ω, gM q ∈ chartMatOpen blk c := fun q hq => by
    refine ⟨toMat_mem ((oppGL blk (chartFwd blk c q)).1 * repW blk c * u₀.1), ?_⟩
    let p₀ : Psub blk := ⟨v, hv_P⟩ * conjP q
    let y₀ : oppNPsub blk := oppGL blk (chartFwd blk c (conjPhi q))
    have h_asGL : asGL (gM q) = p₀.1 * y₀.1 * repW blk c := (asGL_toMat _).trans (hprod_eq q hq)
    change asGL (gM q) ∈ chartOpen blk c
    rw [h_asGL, mem_chartOpen_iff]
    exact ⟨p₀, y₀, rfl⟩
  have hbase := σ.act_smoothOn (isOpen_chartMatOpen blk c) (contDiffOn_chartPMap blk c)
    (contDiffOn_const (c := v₀))
  refine (hbase.comp hgM_cd.contDiffOn hgM_mem).congr fun q hq => ?_
  have hmem_ch : asGL (gM q) ∈ chartOpen blk c := (hgM_mem q hq).2
  have hP_eq : chartPMap blk c (gM q) = ⟨v, hv_P⟩ * conjP q := by
    unfold chartPMap
    rw [dite_eq_left hmem_ch]
    have hmul2 : asGL (gM q) * (repW blk c)⁻¹ =
        (⟨v, hv_P⟩ * conjP q).1 * (oppGL blk (chartFwd blk c (conjPhi q))).1 := by
      rw [asGL_toMat, hprod_eq q hq]; group
    exact (ldu_unique blk (p₁ := lduP blk hmem_ch) (p₂ := ⟨v, hv_P⟩ * conjP q)
      (y₁ := lduY blk hmem_ch) (y₂ := oppGL blk (chartFwd blk c (conjPhi q)))
      (by rw [lduP_mul_lduY blk hmem_ch, hmul2])).1
  change σ.act (conjP q) v₀ = σ.act (chartPMap blk c (gM q)) v₀
  rw [hP_eq, σ.act_mul, ContinuousLinearMap.comp_apply, σ.act_NP ⟨v, hv_NP⟩, ContinuousLinearMap.id_apply]

theorem chartConj_local_data {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) {c : CellType blk} (hne : c ≠ openCell blk) :
    ∃ (j₀ : Fin (n - 1))
      (hab : blk (repPerm blk c ⟨j₀.val, by omega⟩) < blk (repPerm blk c ⟨j₀.val + 1, by omega⟩))
      (Ω : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)))
      (conjPhi : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))
      (conjP : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → Psub blk)
      (r₀ r₁ : ℝ),
      IsOpen Ω ∧ (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) ∈ Ω ∧
      0 < r₀ ∧ 0 < r₁ ∧ Metric.closedBall 0 r₀ ⊆ Ω ∧
      ContDiffOn ℝ ∞ conjPhi Ω ∧
      conjPhi 0 = 0 ∧ conjP 0 = 1 ∧ ContinuousOn conjP Ω ∧
      (∀ v₀ : E, ContDiffOn ℝ ∞ (fun q => σ.act (conjP q) v₀) Ω) ∧
      (∀ x, (x, (0 : NormIdx blk c → ℝ)) ∈ Ω → (conjPhi (x, 0)).2 = 0) ∧
      HasFDerivAt (fun x => (conjPhi (x, 0)).1) (tanDiffOp hab (1 / 2)).toContinuousLinearMap 0 ∧
      HasFDerivAt (fun y => (conjPhi (0, y)).2) (normDiffOp hab (1 / 2)).toContinuousLinearMap 0 ∧
      (∀ δ > 0, ∃ r₂ > 0, r₂ ≤ r₁ ∧
        ∀ (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E)
          (hF_cd : ContDiff ℝ ∞ F) (hF_K : tsupport F ⊆ Metric.closedBall 0 r₂),
          ∃ (F' : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E)
            (hF'_cd : ContDiff ℝ ∞ F') (hF'_supp : HasCompactSupport F'),
            tsupport F' ⊆ Metric.ball 0 δ ∧
            (∀ q ∈ Ω, F' q = σ.act (conjP q) (F (conjPhi q))) ∧
            indRshift (simpleRoot n j₀ (1 / 2)).1
              (extChart blk σ c F hF_cd (HasCompactSupport.of_support_subset_isCompact
                (isCompact_closedBall 0 r₂) ((subset_tsupport F).trans hF_K))) =
            extChart blk σ c F' hF'_cd hF'_supp) := by
  have hnot : ¬ Antitone c.1 := mt (eq_openCell_iff_antitone blk c).mpr hne
  have hex : ∃ j : Fin (n - 1), c.1 ⟨j.val, by omega⟩ < c.1 ⟨j.val + 1, by omega⟩ := by
    by_contra hall
    push Not at hall
    apply hnot
    intro a b hab_le
    have hind : ∀ d : ℕ, ∀ x : Fin n, (hxd : x.val + d < n) → c.1 ⟨x.val + d, hxd⟩ ≤ c.1 x := by
      intro d
      induction d with
      | zero => intro x _; exact le_rfl
      | succ d ih =>
        intro x hxd
        have hstep := hall ⟨x.val + d, by omega⟩
        exact hstep.trans (ih x (by omega))
    have h := hind (b.val - a.val) a (by omega)
    have hfin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
    rwa [hfin] at h
  obtain ⟨j₀, hj₀⟩ := hex
  have hab : blk (repPerm blk c ⟨j₀.val, by omega⟩) < blk (repPerm blk c ⟨j₀.val + 1, by omega⟩) := by
    have h1 : blk (repPerm blk c ⟨j₀.val, by omega⟩) = c.1 ⟨j₀.val, by omega⟩ :=
      congrFun (blk_comp_repPerm blk c) ⟨j₀.val, by omega⟩
    have h2 : blk (repPerm blk c ⟨j₀.val + 1, by omega⟩) = c.1 ⟨j₀.val + 1, by omega⟩ :=
      congrFun (blk_comp_repPerm blk c) ⟨j₀.val + 1, by omega⟩
    rwa [h1, h2]
  let a₀ : Fin n := repPerm blk c ⟨j₀.val, by omega⟩
  let b₀ : Fin n := repPerm blk c ⟨j₀.val + 1, by omega⟩
  have hne_ab : a₀ ≠ b₀ := fun e => (ne_of_lt hab) (congrArg blk e)
  let u₀ : Nsub n := simpleRoot n j₀ (1 / 2)
  let v : GL (Fin n) ℝ := transvGL a₀ b₀ hne_ab (1 / 2)
  have hv_eq : repW blk c * u₀.1 * (repW blk c)⁻¹ = v := by
    unfold u₀ simpleRoot simpleRootGL repW
    exact permGL_conj_transv (repPerm blk c) ⟨j₀.val, by omega⟩ ⟨j₀.val + 1, by omega⟩
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega) (1 / 2)
  have hv_NP : v ∈ NPsub blk := transvGL_mem_NPsub hab (1 / 2)
  have hv_P : v ∈ Psub blk := NPsub_le_Psub blk hv_NP
  let rawConj : (OppIdx blk → ℝ) → Automorphic.Arch.Mat n := fun z =>
    toMat ((((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * oppMat blk z *
      (v : Matrix (Fin n) (Fin n) ℝ)))
  have hraw_cd : ContDiff ℝ ∞ rawConj := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have heq : (fun z => rawConj z i j) = fun z =>
        ∑ k : Fin n, (∑ m : Fin n, (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i m *
          oppMat blk z m k)) * (v : Matrix (Fin n) (Fin n) ℝ) k j := by
      funext z; simp [rawConj, toMat, Matrix.mul_apply]
    rw [heq]
    exact ContDiff.sum fun k _ => (ContDiff.sum fun m _ =>
      contDiff_const.mul (contDiff_oppMat_entry blk m k)).mul contDiff_const
  let Ω : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
    {q | rawConj (chartFwd blk c q) ∈ lduFunSet blk}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lduFunSet blk).preimage (hraw_cd.comp (contDiff_chartFwd blk c)).continuous
  have hfwd0 : chartFwd blk c 0 = 0 := by
    unfold chartFwd sliceFwd
    have h1 : normEmbed blk c 0 = 0 := by funext p; unfold normEmbed; split_ifs <;> rfl
    change oppCoord blk (oppGL blk (normEmbed blk c 0) * oppGL blk (tanEmbed blk c 0)) = 0
    rw [h1, tanEmbed_zero, oppGL_zero, mul_one, ← oppGL_zero, oppCoord_oppGL]
  have hraw0 : Matrix.of (rawConj 0) = 1 := by
    have hopp0 : oppMat blk 0 = 1 := by
      ext i j; by_cases h : i = j <;> simp [oppMat, Matrix.one_apply, h]
    ext i j
    change (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * oppMat blk 0 *
      (v : Matrix (Fin n) (Fin n) ℝ)) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hopp0, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0_mem : (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) ∈ Ω := by
    change Matrix.of (rawConj (chartFwd blk c 0)) ∈ lduMatSet blk
    rw [hfwd0, hraw0]
    intro a
    have h1 : tailSquare blk a (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      ext i j; simp [tailSquare, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  have hΩ_iff : ∀ q, q ∈ Ω ↔ v⁻¹ * (oppGL blk (chartFwd blk c q)).1 * v ∈ lduSet blk := fun q => Iff.rfl
  let conjPhi : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) :=
    fun q => chartInv blk c (fun p => lduYMat blk (Matrix.of (rawConj (chartFwd blk c q))) p.1.1 p.1.2)
  have hconjPhi_cd : ContDiffOn ℝ ∞ conjPhi Ω :=
    (contDiff_chartInv blk c).comp_contDiffOn
      ((contDiffOn_lduYCoord blk).comp (hraw_cd.comp (contDiff_chartFwd blk c)).contDiffOn fun _ hq => hq)
  have hconjPhi0 : conjPhi 0 = 0 := by
    have h1 : (fun p : OppIdx blk => lduYMat blk (Matrix.of (rawConj (chartFwd blk c 0))) p.1.1 p.1.2) = 0 := by
      rw [hfwd0, hraw0]
      have hldu1 : (1 : GL (Fin n) ℝ) ∈ lduSet blk := by
        simpa [hΩ_iff, hfwd0, oppGL_zero] using h0_mem
      have hu := ldu_unique blk (p₁ := lduP blk hldu1) (p₂ := 1) (y₁ := lduY blk hldu1) (y₂ := 1)
        (by rw [lduP_mul_lduY blk hldu1]; simp)
      funext p
      change oppCoord blk (lduY blk hldu1) p = 0
      rw [hu.2, ← oppGL_zero, oppCoord_oppGL]
      rfl
    unfold conjPhi
    rw [h1, ← hfwd0, chartInv_chartFwd]
  classical
  let conjP : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → Psub blk := fun q =>
    if hq : q ∈ Ω then lduP blk ((hΩ_iff q).mp hq) else 1
  have hconjP0 : conjP 0 = 1 := by
    simp only [conjP, h0_mem, ↓reduceDIte]
    have hmul : v⁻¹ * (oppGL blk (chartFwd blk c 0)).1 * v = 1 := by
      rw [hfwd0, oppGL_zero]; simp only [OneMemClass.coe_one, mul_one, inv_mul_cancel]
    exact (ldu_unique blk (p₁ := lduP blk ((hΩ_iff 0).mp h0_mem)) (p₂ := 1)
      (y₁ := lduY blk ((hΩ_iff 0).mp h0_mem)) (y₂ := 1)
      (by rw [lduP_mul_lduY, hmul]; simp)).1
  have hconjP_cont : ContinuousOn conjP Ω := by
    have hval : ContinuousOn (fun q => (conjP q).1) Ω := by
      have hfQ_cd : ContDiffOn ℝ ∞ (fun q x y => lduQMat blk (Matrix.of (rawConj (chartFwd blk c q))) x y) Ω :=
        contDiffOn_pi.mpr fun x => contDiffOn_pi.mpr fun y =>
          (contDiffOn_lduQMat_entry blk x y).comp (hraw_cd.comp (contDiff_chartFwd blk c)).contDiffOn fun _ hq => hq
      have hfQ_det : ∀ q ∈ Ω, (fun x y => lduQMat blk (Matrix.of (rawConj (chartFwd blk c q))) x y) ∈
          {N : Fin n → Fin n → ℝ | IsUnit (Matrix.of N).det} := fun q hq => by
        change IsUnit (lduQMat blk (Matrix.of (rawConj (chartFwd blk c q)))).det
        have hY := lduYMat_det hq
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul]; exact hY))
      have hPmat : ∀ q ∈ Ω, ((conjP q).1 : Matrix (Fin n) (Fin n) ℝ) =
          (lduQMat blk (Matrix.of (rawConj (chartFwd blk c q))))⁻¹ := fun q hq => by
        simp only [conjP, hq, ↓reduceDIte]
        have hch := (hΩ_iff q).mp hq
        have hmul := lduP_mul_lduY blk hch
        have hQmul : lduQMat blk (Matrix.of (rawConj (chartFwd blk c q))) *
            ((lduP blk hch).1 : Matrix (Fin n) (Fin n) ℝ) *
            ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) =
            ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Matrix.mul_assoc, ← Units.val_mul, hmul]; rfl
        have hQP : lduQMat blk (Matrix.of (rawConj (chartFwd blk c q))) *
            ((lduP blk hch).1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          have hinv := congrArg (fun A => A * (((lduY blk hch).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) hQmul
          have h1 : ((lduY blk hch).1 : Matrix (Fin n) (Fin n) ℝ) *
              (((lduY blk hch).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [Matrix.mul_assoc, h1, Matrix.mul_one] at hinv
          exact hinv
        exact (Matrix.inv_eq_right_inv hQP).symm
      refine continuousOn_GL (fun i j => ?_) (fun i j => ?_)
      · exact ((contDiffOn_matrix_inv_entry i j).comp hfQ_cd hfQ_det).continuousOn.congr fun q hq => by
          rw [hPmat q hq]; rfl
      · exact ((contDiffOn_lduQMat_entry blk i j).comp (hraw_cd.comp (contDiff_chartFwd blk c)).contDiffOn
          fun _ hq => hq).continuousOn.congr fun q hq => by
          have h1 : (((conjP q).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
              lduQMat blk (Matrix.of (rawConj (chartFwd blk c q))) := by
            let _ := Units.invertible (conjP q).1
            rw [Matrix.coe_units_inv, hPmat q hq, Matrix.nonsing_inv_nonsing_inv]
            exact hfQ_det q hq
          rw [h1]; rfl
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hval).subtype_mk fun q => (conjP q.1).2)
  have hnorm_zero : ∀ x, (x, (0 : NormIdx blk c → ℝ)) ∈ Ω → (conjPhi (x, 0)).2 = 0 := by
    intro x hx
    have hch := (hΩ_iff (x, 0)).mp hx
    have hcf0 : chartFwd blk c (x, 0) = tanEmbed blk c x := by
      unfold chartFwd sliceFwd
      have h1 : normEmbed blk c 0 = 0 := by funext p; unfold normEmbed; split_ifs <;> rfl
      rw [h1, oppGL_zero, one_mul, oppCoord_oppGL]
    have hcell : (oppGL blk (chartFwd blk c (x, 0))).1 * repW blk c ∈ cellSet blk c := by
      rw [hcf0]
      refine ⟨1, ⟨(repW blk c)⁻¹ * (oppNPTanGL blk c x).1 * repW blk c, (oppNPTanGL blk c x).2.2⟩, ?_⟩
      change (oppNPTanGL blk c x).1 * repW blk c = 1 * repW blk c * ((repW blk c)⁻¹ * (oppNPTanGL blk c x).1 * repW blk c)
      group
    have hcell2 : ((oppGL blk (chartFwd blk c (x, 0))).1 * repW blk c) * u₀.1 ∈ cellSet blk c := by
      obtain ⟨p1, u1, h1⟩ := hcell
      exact ⟨p1, u1 * u₀, by rw [h1]; simp only [Subgroup.coe_mul]; group⟩
    have hdecomp : ((oppGL blk (chartFwd blk c (x, 0))).1 * repW blk c) * u₀.1 =
        (⟨v, hv_P⟩ * lduP blk hch).1 * (oppGL blk (chartFwd blk c (conjPhi (x, 0)))).1 * repW blk c := by
      have hmul := lduP_mul_lduY blk hch
      have hy_eq : oppGL blk (chartFwd blk c (conjPhi (x, 0))) = lduY blk hch := by
        unfold conjPhi
        rw [chartFwd_chartInv]
        exact oppGL_oppCoord blk (lduY blk hch)
      rw [hy_eq, Subgroup.coe_mul, mul_assoc v, mul_assoc v, hmul, ← mul_assoc v]
      calc (oppGL blk (chartFwd blk c (x, 0))).1 * repW blk c * u₀.1
          = (oppGL blk (chartFwd blk c (x, 0))).1 * (repW blk c * u₀.1 * (repW blk c)⁻¹) * repW blk c := by group
        _ = (oppGL blk (chartFwd blk c (x, 0))).1 * v * repW blk c := by rw [hv_eq]
        _ = v * (v⁻¹ * (oppGL blk (chartFwd blk c (x, 0))).1 * v) * repW blk c := by group
    let p₀ : Psub blk := ⟨v, hv_P⟩ * lduP blk hch
    let q₀ : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) := conjPhi (x, 0)
    have hcell3 : p₀.1 * (oppNPNormGL blk c q₀.2).1 * (oppNPTanGL blk c q₀.1).1 * repW blk c ∈ cellSet blk c := by
      have h1 : p₀.1 * (oppNPNormGL blk c q₀.2).1 * (oppNPTanGL blk c q₀.1).1 * repW blk c =
          p₀.1 * (oppGL blk (chartFwd blk c q₀)).1 * repW blk c := by
        rw [oppGL_chartFwd blk c q₀, mul_assoc p₀.1]
      rw [h1, ← hdecomp]
      exact hcell2
    exact (slice_cut_out hblk c p₀ q₀.2 q₀.1).mp hcell3
  have hder_all : HasFDerivAt conjPhi
      ((chartInvLin blk c).comp
        ((conjProjOp blk a₀ b₀ hab (1 / 2)).toContinuousLinearMap.comp (chartFwdLin blk c))) 0 := by
    have h1 := hasFDerivAt_chartConj blk a₀ b₀ hab (1 / 2)
    rw [← hfwd0] at h1
    have h2 := h1.comp (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) (hasFDerivAt_chartFwd_zero blk c)
    have hmid0 : (fun p : OppIdx blk =>
        lduYMat blk (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          oppMat blk (chartFwd blk c 0) * (v : Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2) = 0 := by
      have hldu1 : (1 : GL (Fin n) ℝ) ∈ lduSet blk := by
        simpa [hΩ_iff, hfwd0, oppGL_zero] using h0_mem
      have hu := ldu_unique blk (p₁ := lduP blk hldu1) (p₂ := 1) (y₁ := lduY blk hldu1) (y₂ := 1)
        (by rw [lduP_mul_lduY blk hldu1]; simp)
      funext p
      have heqM : (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          oppMat blk (chartFwd blk c 0) * (v : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
        rw [hfwd0]; exact hraw0
      rw [heqM]
      change oppCoord blk (lduY blk hldu1) p = 0
      rw [hu.2, ← oppGL_zero, oppCoord_oppGL]; rfl
    have hinv := hasFDerivAt_chartInv_zero blk c
    rw [← hmid0] at hinv
    have h3 := hinv.comp (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) h2
    have hcomp_eq : (chartInv blk c ∘
        ((fun z p => lduYMat blk (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          oppMat blk z * (v : Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2) ∘ chartFwd blk c)) = conjPhi := rfl
    rw [hcomp_eq] at h3
    exact h3
  have hder_tan : HasFDerivAt (fun x => (conjPhi (x, 0)).1)
      (tanDiffOp hab (1 / 2)).toContinuousLinearMap 0 := by
    have h1 := ((hasFDerivAt_fst.comp (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) hder_all).comp
      (0 : TanIdx blk c → ℝ) (ContinuousLinearMap.inl ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).hasFDerivAt)
    have hcomp_eq : (fun x => (conjPhi (x, 0)).1) =
        (Prod.fst ∘ conjPhi) ∘ ContinuousLinearMap.inl ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ) := rfl
    rw [hcomp_eq]
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    funext q
    have hfx : chartFwdLin blk c (x, 0) = tanEmbed blk c x := by
      funext p; rw [chartFwdLin_apply]; simp [normEmbed]
    simp [ContinuousLinearMap.comp_apply, chartInvLin, tanDiffOp, a₀, b₀, hfx]
  have hder_norm : HasFDerivAt (fun y => (conjPhi (0, y)).2)
      (normDiffOp hab (1 / 2)).toContinuousLinearMap 0 := by
    have h1 := ((hasFDerivAt_snd.comp (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) hder_all).comp
      (0 : NormIdx blk c → ℝ) (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).hasFDerivAt)
    have hcomp_eq : (fun y => (conjPhi (0, y)).2) =
        (Prod.snd ∘ conjPhi) ∘ ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ) := rfl
    rw [hcomp_eq]
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    funext q
    have hfy : chartFwdLin blk c (0, y) = normEmbed blk c y := by
      funext p; rw [chartFwdLin_apply]; simp [tanEmbed]
    simp [ContinuousLinearMap.comp_apply, chartInvLin, normDiffOp, a₀, b₀, hfy]
  obtain ⟨r₀', hr₀'_pos, hr₀'_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0_mem
  let r₀ : ℝ := r₀' / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_sub : Metric.closedBall 0 r₀ ⊆ Ω :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith)).trans hr₀'_sub
  let rawInv : (OppIdx blk → ℝ) → Automorphic.Arch.Mat n := fun z =>
    toMat ((v : Matrix (Fin n) (Fin n) ℝ) * oppMat blk z *
      (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)))
  have hrawInv_cont : Continuous rawInv := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun z => rawInv z i j) = fun z =>
        ∑ k : Fin n, (∑ m : Fin n, (v : Matrix (Fin n) (Fin n) ℝ) i m * oppMat blk z m k) *
          (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) k j := by
      funext z; simp [rawInv, toMat, Matrix.mul_apply]
    rw [heq]
    exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun m _ =>
      continuous_const.mul (contDiff_oppMat_entry blk m k).continuous).mul continuous_const
  let Ωinv : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
    {q | rawInv (chartFwd blk c q) ∈ lduFunSet blk}
  have hΩinv_open : IsOpen Ωinv :=
    (isOpen_lduFunSet blk).preimage (hrawInv_cont.comp (contDiff_chartFwd blk c).continuous)
  have h0_inv : (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) ∈ Ωinv := by
    change Matrix.of (rawInv (chartFwd blk c 0)) ∈ lduMatSet blk
    have hopp0 : oppMat blk 0 = 1 := by
      ext i j; by_cases h : i = j <;> simp [oppMat, Matrix.one_apply, h]
    have h1 : Matrix.of (rawInv (chartFwd blk c 0)) = 1 := by
      rw [hfwd0]
      ext i j
      change ((v : Matrix (Fin n) (Fin n) ℝ) * oppMat blk 0 *
        (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      rw [hopp0, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [h1]
    intro a
    have h2 : tailSquare blk a (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      ext i j; simp [tailSquare, Matrix.one_apply, Subtype.ext_iff]
    rw [h2, Matrix.det_one]
    exact isUnit_one
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.isOpen_iff.mp hΩinv_open 0 h0_inv
  let r₁ : ℝ := r₁' / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_sub : Metric.closedBall 0 r₁ ⊆ Ωinv :=
    (Metric.closedBall_subset_ball (by dsimp only [r₁]; linarith)).trans hr₁'_sub
  let conjPhiInv : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) :=
    fun q => chartInv blk c (fun p => lduYMat blk (Matrix.of (rawInv (chartFwd blk c q))) p.1.1 p.1.2)
  have hconjPhiInv_cont : ContinuousOn conjPhiInv Ωinv :=
    (contDiff_chartInv blk c).continuous.comp_continuousOn
      ((contDiffOn_lduYCoord blk).continuousOn.comp
        (hrawInv_cont.comp (contDiff_chartFwd blk c).continuous).continuousOn fun _ hq => hq)
  have hconjPhiInv0 : conjPhiInv 0 = 0 := by
    have hopp0 : oppMat blk 0 = 1 := by
      ext i j; by_cases h : i = j <;> simp [oppMat, Matrix.one_apply, h]
    have hrawInv0 : Matrix.of (rawInv (chartFwd blk c 0)) = 1 := by
      rw [hfwd0]
      ext i j
      change ((v : Matrix (Fin n) (Fin n) ℝ) * oppMat blk 0 *
        (((v⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      rw [hopp0, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hldu1 : (1 : GL (Fin n) ℝ) ∈ lduSet blk := by
      simpa [hΩ_iff, hfwd0, oppGL_zero] using h0_mem
    have hu := ldu_unique blk (p₁ := lduP blk hldu1) (p₂ := 1) (y₁ := lduY blk hldu1) (y₂ := 1)
      (by rw [lduP_mul_lduY blk hldu1]; simp)
    have h1 : (fun p : OppIdx blk => lduYMat blk (Matrix.of (rawInv (chartFwd blk c 0))) p.1.1 p.1.2) = 0 := by
      rw [hrawInv0]
      funext p
      change oppCoord blk (lduY blk hldu1) p = 0
      rw [hu.2, ← oppGL_zero, oppCoord_oppGL]; rfl
    unfold conjPhiInv
    rw [h1, ← hfwd0, chartInv_chartFwd]
  have hprod_eq : ∀ q ∈ Ω, ((oppGL blk (chartFwd blk c q)).1 * repW blk c) * u₀.1 =
      (⟨v, hv_P⟩ * conjP q).1 * (oppGL blk (chartFwd blk c (conjPhi q))).1 * repW blk c := by
    intro q hq
    have hch := (hΩ_iff q).mp hq
    have hmul := lduP_mul_lduY blk hch
    have hy_eq : oppGL blk (chartFwd blk c (conjPhi q)) = lduY blk hch := by
      unfold conjPhi; rw [chartFwd_chartInv]; exact oppGL_oppCoord blk (lduY blk hch)
    simp only [conjP, hq, ↓reduceDIte]
    rw [hy_eq, Subgroup.coe_mul, mul_assoc v, mul_assoc v, hmul, ← mul_assoc v]
    calc (oppGL blk (chartFwd blk c q)).1 * repW blk c * u₀.1
        = (oppGL blk (chartFwd blk c q)).1 * (repW blk c * u₀.1 * (repW blk c)⁻¹) * repW blk c := by group
      _ = (oppGL blk (chartFwd blk c q)).1 * v * repW blk c := by rw [hv_eq]
      _ = v * (v⁻¹ * (oppGL blk (chartFwd blk c q)).1 * v) * repW blk c := by group
  have hconjP_act_cd : ∀ v₀ : E, ContDiffOn ℝ ∞ (fun q => σ.act (conjP q) v₀) Ω :=
    chartConj_act_smooth σ c u₀ v hv_NP Ω conjPhi conjP hprod_eq
  refine ⟨j₀, hab, Ω, conjPhi, conjP, r₀, r₁, hΩ_open, h0_mem, hr₀_pos, hr₁_pos, hr₀_sub,
    hconjPhi_cd, hconjPhi0, hconjP0, hconjP_cont, hconjP_act_cd, hnorm_zero, hder_tan, hder_norm, ?_⟩
  intro δ hδ
  have hca : ContinuousAt conjPhiInv 0 := hconjPhiInv_cont.continuousAt (hΩinv_open.mem_nhds h0_inv)
  have hmem_nb : conjPhiInv ⁻¹' Metric.ball 0 (δ / 2) ∈ 𝓝 (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
    hca.preimage_mem_nhds (by rw [hconjPhiInv0]; exact Metric.ball_mem_nhds 0 (by positivity))
  obtain ⟨r₂', hr₂'_pos, hr₂'_sub⟩ := Metric.mem_nhds_iff.mp hmem_nb
  let r₂ : ℝ := min r₁ (r₂' / 2)
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos (by positivity)
  have hr₂_le : r₂ ≤ r₁ := min_le_left _ _
  have hr₂_ball : ∀ q ∈ Metric.closedBall (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) r₂,
      conjPhiInv q ∈ Metric.closedBall 0 (δ / 2) := fun q hq =>
    Metric.ball_subset_closedBall (hr₂'_sub (Metric.closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self hr₂'_pos)) hq))
  refine ⟨r₂, hr₂_pos, hr₂_le, fun F hF_cd hF_K => ?_⟩
  let hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₂) ((subset_tsupport F).trans hF_K)
  let fShift : IndSmooth blk σ := indRshift u₀.1 (extChart blk σ c F hF_cd hF_supp)
  have hfShift_supp : tsupport fShift.1 ⊆ chartOpen blk c := by
    let S : Set (GL (Fin n) ℝ) :=
      {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ q ∈ Metric.closedBall 0 r₂,
        g = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c}
    have hS_closed : IsClosed S := by
      have heq : S = {g : GL (Fin n) ℝ | ∃ p : Psub blk, ∃ z ∈ chartFwd blk c '' Metric.closedBall 0 r₂,
          g = p.1 * (oppGL blk z).1 * repW blk c} := by
        ext g; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨p, q, hq, rfl⟩; exact ⟨p, chartFwd blk c q, ⟨q, hq, rfl⟩, rfl⟩
        · rintro ⟨p, _, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨p, q, hq, rfl⟩
      rw [heq]
      exact isClosed_oppNP_image_of_isCompact blk c ((isCompact_closedBall 0 r₂).image (contDiff_chartFwd blk c).continuous)
    have hpre_closed : IsClosed ((fun g : GL (Fin n) ℝ => g * u₀.1) ⁻¹' S) :=
      hS_closed.preimage (continuous_id.mul continuous_const)
    have hsub : Function.support fShift.1 ⊆ (fun g : GL (Fin n) ℝ => g * u₀.1) ⁻¹' S := fun g hg =>
      tsupport_extChartFun_subset blk σ c (isCompact_closedBall 0 r₂) hF_K (subset_tsupport _ hg)
    refine (closure_minimal hsub hpre_closed).trans ?_
    intro g hg
    obtain ⟨p, q, hq, hgu⟩ := hg
    dsimp only at hgu
    have hq_inv : v * (oppGL blk (chartFwd blk c q)).1 * v⁻¹ ∈ lduSet blk :=
      hr₁_sub (Metric.closedBall_subset_closedBall hr₂_le hq)
    have hg_eq : g * (repW blk c)⁻¹ = (p.1 * v⁻¹) * (v * (oppGL blk (chartFwd blk c q)).1 * v⁻¹) := by
      calc g * (repW blk c)⁻¹ = (g * u₀.1) * (repW blk c)⁻¹ * (repW blk c * u₀.1 * (repW blk c)⁻¹)⁻¹ := by group
        _ = (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (repW blk c)⁻¹ * v⁻¹ := by rw [hgu, hv_eq]
        _ = (p.1 * v⁻¹) * (v * (oppGL blk (chartFwd blk c q)).1 * v⁻¹) := by group
    change g * (repW blk c)⁻¹ ∈ lduSet blk
    rw [hg_eq]
    have hpv : p.1 * v⁻¹ ∈ Psub blk := (Psub blk).mul_mem p.2 ((Psub blk).inv_mem hv_P)
    obtain ⟨p2, y2, h2⟩ := (mem_lduSet_iff blk _).mp hq_inv
    exact (mem_lduSet_iff blk _).mpr ⟨⟨p.1 * v⁻¹, hpv⟩ * p2, y2, by rw [h2]; simp only [Subgroup.coe_mul]; group⟩
  obtain ⟨hF'_cd, hF'_supp, hF'_eq⟩ := pullbackChart_compactSupport hblk c fShift hfShift_supp
  refine ⟨fun q => fShift.1 ((oppGL blk (chartFwd blk c q)).1 * repW blk c), hF'_cd, hF'_supp, ?_, ?_, ?_⟩
  · refine (closure_minimal (fun q hq => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (half_lt_self hδ))
    have hne0 : extChartFun blk σ c F (((oppGL blk (chartFwd blk c q)).1 * repW blk c) * u₀.1) ≠ 0 :=
      Function.mem_support.mp hq
    have hmemS := tsupport_extChartFun_subset blk σ c (isCompact_closedBall 0 r₂) hF_K (subset_tsupport _ hne0)
    obtain ⟨p', q', hq', hgu⟩ := hmemS
    have hq'_inv : v * (oppGL blk (chartFwd blk c q')).1 * v⁻¹ ∈ lduSet blk :=
      hr₁_sub (Metric.closedBall_subset_closedBall hr₂_le hq')
    have hmul_inv := lduP_mul_lduY blk hq'_inv
    have hrel : (1 : Psub blk).1 * (oppGL blk (chartFwd blk c q)).1 =
        (⟨p'.1 * v⁻¹, (Psub blk).mul_mem p'.2 ((Psub blk).inv_mem hv_P)⟩ * lduP blk hq'_inv).1 *
        (lduY blk hq'_inv).1 := by
      simp only [OneMemClass.coe_one, one_mul, Subgroup.coe_mul]
      rw [mul_assoc (p'.1 * v⁻¹), hmul_inv]
      calc (oppGL blk (chartFwd blk c q)).1
          = ((oppGL blk (chartFwd blk c q)).1 * repW blk c * u₀.1) * (repW blk c)⁻¹ * (repW blk c * u₀.1 * (repW blk c)⁻¹)⁻¹ := by group
        _ = (p'.1 * (oppGL blk (chartFwd blk c q')).1 * repW blk c) * (repW blk c)⁻¹ * v⁻¹ := by rw [hgu, hv_eq]
        _ = p'.1 * v⁻¹ * (v * (oppGL blk (chartFwd blk c q')).1 * v⁻¹) := by group
    have hu := ldu_unique blk hrel
    have hq_eq : q = conjPhiInv q' := by
      rw [← chartInv_chartFwd blk c q, ← oppCoord_oppGL blk (chartFwd blk c q), hu.2]
      rfl
    rw [hq_eq]
    exact hr₂_ball q' hq'
  · intro q hq
    change extChartFun blk σ c F (((oppGL blk (chartFwd blk c q)).1 * repW blk c) * u₀.1) = _
    rw [hprod_eq q hq, extChartFun_apply, σ.act_mul, ContinuousLinearMap.comp_apply, σ.act_NP ⟨v, hv_NP⟩,
      ContinuousLinearMap.id_apply]
  · apply Subtype.ext
    exact hF'_eq.symm

theorem monoY_comp_linear_expand {ιY : Type*} [Fintype ιY] [DecidableEq ιY]
    (k : ℕ) (γ : Fin k → ιY) (B : (ιY → ℝ) →ₗ[ℝ] (ιY → ℝ)) (y : ιY → ℝ) :
    monoY k γ (B y) =
      ∑ β : Fin k → ιY, (∏ q : Fin k, LinearMap.toMatrix' B (γ q) (β q)) * monoY k β y := by
  have hBy : ∀ i : ιY, B y i = ∑ j : ιY, LinearMap.toMatrix' B i j * y j := fun i => by
    have h1 := congrFun (LinearMap.toMatrix'_mulVec B y) i
    simpa [Matrix.mulVec, dotProduct] using h1.symm
  unfold monoY
  simp_rw [hBy]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib]

theorem iteratedFDeriv_monoY_comp_linear {ιY : Type*} [Fintype ιY] [DecidableEq ιY]
    (k : ℕ) (γ : Fin k → ιY) (B : (ιY → ℝ) →L[ℝ] (ιY → ℝ)) (v : Fin k → (ιY → ℝ)) :
    iteratedFDeriv ℝ k (fun y => monoY k γ (B y)) 0 v =
      ∑ β : Fin k → ιY, (∏ q : Fin k, LinearMap.toMatrix' B.toLinearMap (γ q) (β q)) *
        iteratedFDeriv ℝ k (monoY k β) 0 v := by
  let coeff : (Fin k → ιY) → ℝ := fun β => ∏ q : Fin k, LinearMap.toMatrix' B.toLinearMap (γ q) (β q)
  have heq : (fun y => monoY k γ (B y)) =
      fun y => ∑ β : Fin k → ιY, coeff β • monoY k β y := by
    funext y
    simpa [coeff, smul_eq_mul] using monoY_comp_linear_expand k γ B.toLinearMap y
  rw [heq]
  have hsum : ∀ s : Finset (Fin k → ιY),
      iteratedFDeriv ℝ k (fun y => ∑ β ∈ s, coeff β • monoY k β y) 0 v =
        ∑ β ∈ s, coeff β * iteratedFDeriv ℝ k (monoY k β) 0 v := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [iteratedFDeriv_zero_fun_eq]
      rfl
    | @insert β s hβ ih =>
      simp_rw [Finset.sum_insert hβ]
      have h1 : ContDiff ℝ ∞ (fun y => coeff β • monoY k β y) := by
        simpa only [smul_eq_mul] using contDiff_const.mul (contDiff_monoY k β)
      have h2 : ContDiff ℝ ∞ (fun y => ∑ β' ∈ s, coeff β' • monoY k β' y) :=
        ContDiff.sum fun β' _ => by simpa only [smul_eq_mul] using contDiff_const.mul (contDiff_monoY k β')
      have hadd := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k => ιY → ℝ) ℝ => M v)
        (iteratedFDeriv_add_apply (x := (0 : ιY → ℝ)) (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp)))
      change iteratedFDeriv ℝ k ((fun y => coeff β • monoY k β y) +
        (fun y => ∑ β' ∈ s, coeff β' • monoY k β' y)) 0 v = _
      rw [hadd, _root_.add_apply, ih]
      congr 1
      have hsm := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k => ιY → ℝ) ℝ => M v)
        (iteratedFDeriv_const_smul_apply (x := (0 : ιY → ℝ)) (a := coeff β) ((contDiff_monoY k β).contDiffAt.of_le (by simp)))
      change iteratedFDeriv ℝ k (coeff β • monoY k β) 0 v = _
      simpa only [_root_.smul_apply, smul_eq_mul] using hsm
  exact hsum Finset.univ

theorem local_diffeo_bump_tendsto {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hφ_cd : ContDiffAt ℝ ∞ φ 0) (hφ0 : φ 0 = 0) (hφ_fd : HasFDerivAt φ L 0)
    (hL_det : |L.det| = 1)
    {U : Set (ι → ℝ)} (hU_open : IsOpen U) (h0U : (0 : ι → ℝ) ∈ U) :
    ∃ (δ ε₀ : ℝ), 0 < δ ∧ 0 < ε₀ ∧ Metric.closedBall 0 δ ⊆ U ∧
      ∀ (H : (ι → ℝ) → E), ContinuousOn H (Metric.closedBall 0 δ) →
        Tendsto (fun k : ℕ => ∫ x in Metric.ball (0 : ι → ℝ) δ,
          unipEta ι (1 / (k + 1 : ℝ)) (by positivity) (φ x) • H x) atTop (𝓝 (H 0)) := by
  have hdet_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    intro h0
    change |LinearMap.det L.toLinearMap| = 1 at hL_det
    rw [h0, abs_zero] at hL_det
    norm_num at hL_det
  let M : Matrix ι ι ℝ := LinearMap.toMatrix' L.toLinearMap
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by simpa [M] using hdet_ne)
  let Linv_lin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' M⁻¹
  have hL_left : Linv_lin.comp L.toLinearMap = LinearMap.id := by
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
    exact Matrix.nonsing_inv_mul M hM_unit
  have hL_right : L.toLinearMap.comp Linv_lin = LinearMap.id := by
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
    exact Matrix.mul_nonsing_inv M hM_unit
  let Le : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap
          invFun := Linv_lin
          left_inv := fun x => congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) => f x) hL_left
          right_inv := fun x => congrArg (fun f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) => f x) hL_right }
      continuous_toFun := L.continuous
      continuous_invFun := Linv_lin.continuous_of_finiteDimensional }
  have hstrict : HasStrictFDerivAt φ (Le : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 :=
    hφ_cd.hasStrictFDerivAt' hφ_fd (by simp)
  let e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) := hstrict.toOpenPartialHomeomorph φ
  have h0_src : (0 : ι → ℝ) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have he_eq : ∀ x, e x = φ x := fun _ => rfl
  have he_symm0 : e.symm 0 = 0 := by
    have h1 := e.left_inv h0_src
    rwa [he_eq, hφ0] at h1
  obtain ⟨s_cd, hs_cd_mem, hs_cd⟩ := hφ_cd.contDiffOn (m := (2 : ℕ∞)) (by simp) (by simp)
  obtain ⟨r_cd, hr_cd_pos, hr_cd_sub⟩ := Metric.mem_nhds_iff.mp hs_cd_mem
  have hfd_cont : ContinuousOn (fun x => |(fderiv ℝ φ x).det|) (Metric.ball 0 r_cd) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) (Metric.ball 0 r_cd) :=
      (hs_cd.mono hr_cd_sub).fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have h2 : ContinuousOn (fun x => LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap) (Metric.ball 0 r_cd) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_matrix fun i j => ?_
      have heq : (fun a : Metric.ball (0 : ι → ℝ) r_cd =>
          (Metric.ball (0 : ι → ℝ) r_cd).domRestrict (fun x => LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap) a i j) =
          fun a => (fderiv ℝ φ a.1) (Pi.single j (1 : ℝ)) i := by
        funext a; simp [LinearMap.toMatrix'_apply]
      rw [heq]
      exact ((continuous_apply i).comp
        ((ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j (1 : ℝ))).continuous)).comp
        (continuousOn_iff_continuous_domRestrict.mp h1.continuousOn)
    have hdet_eq : Set.EqOn (fun x => |(fderiv ℝ φ x).det|)
        (fun x => |(LinearMap.toMatrix' (fderiv ℝ φ x).toLinearMap).det|) (Metric.ball 0 r_cd) := fun x _ => by
      dsimp only
      unfold ContinuousLinearMap.det
      rw [LinearMap.det_toMatrix']
    exact (continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn h2)).congr hdet_eq
  have hdet_nb : {x : ι → ℝ | (1 / 2 : ℝ) < |(fderiv ℝ φ x).det|} ∈ 𝓝 (0 : ι → ℝ) := by
    have hca : ContinuousAt (fun x => |(fderiv ℝ φ x).det|) 0 :=
      hfd_cont.continuousAt (Metric.ball_mem_nhds 0 hr_cd_pos)
    have h0val : (1 / 2 : ℝ) < |(fderiv ℝ φ 0).det| := by rw [hφ_fd.fderiv, hL_det]; norm_num
    exact hca.preimage_mem_nhds (isOpen_Ioi.mem_nhds h0val)
  have hU_nb : U ∩ e.source ∩ Metric.ball 0 r_cd ∩ {x : ι → ℝ | (1 / 2 : ℝ) < |(fderiv ℝ φ x).det|} ∈
      𝓝 (0 : ι → ℝ) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hU_open.mem_nhds h0U)
      (e.open_source.mem_nhds h0_src)) (Metric.ball_mem_nhds 0 hr_cd_pos)) hdet_nb
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp hU_nb
  let δ : ℝ := δ' / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_cb : Metric.closedBall (0 : ι → ℝ) δ ⊆
      U ∩ e.source ∩ Metric.ball 0 r_cd ∩ {x : ι → ℝ | (1 / 2 : ℝ) < |(fderiv ℝ φ x).det|} :=
    (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hδ'_sub
  have him_open : IsOpen (φ '' Metric.ball 0 δ) := by
    have heq : φ '' Metric.ball 0 δ = e '' Metric.ball 0 δ := rfl
    rw [heq]
    exact e.isOpen_image_of_subset_source Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans hδ_cb).trans fun _ hx => hx.1.1.2)
  have h0_im : (0 : ι → ℝ) ∈ φ '' Metric.ball 0 δ := ⟨0, Metric.mem_ball_self hδ_pos, hφ0⟩
  obtain ⟨ε₀', hε₀'_pos, hε₀'_sub⟩ := Metric.isOpen_iff.mp him_open 0 h0_im
  let ε₀ : ℝ := ε₀' / 2
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_cb : Metric.closedBall (0 : ι → ℝ) ε₀ ⊆ φ '' Metric.ball 0 δ :=
    (Metric.closedBall_subset_ball (by dsimp only [ε₀]; linarith)).trans hε₀'_sub
  refine ⟨δ, ε₀, hδ_pos, hε₀_pos, hδ_cb.trans fun _ hx => hx.1.1.1, fun H hH_cont => ?_⟩
  let G : (ι → ℝ) → E := fun u => |(fderiv ℝ φ (e.symm u)).det|⁻¹ • H (e.symm u)
  have hG_cont : ContinuousAt G 0 := by
    have h0_tgt : (0 : ι → ℝ) ∈ e.target := by
      have := e.map_source h0_src
      rwa [he_eq, hφ0] at this
    have hsymm_ca : ContinuousAt e.symm 0 := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_tgt)
    have hH_ca : ContinuousAt H 0 :=
      hH_cont.continuousAt (Metric.closedBall_mem_nhds 0 hδ_pos)
    have hdet_ca : ContinuousAt (fun x => |(fderiv ℝ φ x).det|) 0 :=
      hfd_cont.continuousAt (Metric.ball_mem_nhds 0 hr_cd_pos)
    have hdet0 : |(fderiv ℝ φ (e.symm 0)).det| ≠ 0 := by
      rw [he_symm0, hφ_fd.fderiv, hL_det]; exact one_ne_zero
    have h1 : ContinuousAt (fun u => |(fderiv ℝ φ (e.symm u)).det|) 0 :=
      (by rwa [he_symm0] : ContinuousAt (fun x => |(fderiv ℝ φ x).det|) (e.symm 0)).comp hsymm_ca
    have h2 : ContinuousAt (fun u => H (e.symm u)) 0 :=
      (by rwa [he_symm0] : ContinuousAt H (e.symm 0)).comp hsymm_ca
    exact (h1.inv₀ hdet0).smul h2
  have hG0 : G 0 = H 0 := by
    dsimp only [G]
    rw [he_symm0, hφ_fd.fderiv, hL_det, inv_one, one_smul]
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨r_G, hr_G_pos, hr_G⟩ := Metric.continuousAt_iff.mp hG_cont (η / 2) (by positivity)
  let r_use : ℝ := min ε₀ (r_G / 2)
  have hr_use_pos : 0 < r_use := lt_min hε₀_pos (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / r_use)
  refine ⟨N₀, fun k hk => ?_⟩
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le_use : ε ≤ r_use := by
    have h1 : 1 / r_use < (k + 1 : ℝ) := hN₀.trans_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
    have h2 := (div_lt_iff₀ hr_use_pos).mp h1
    dsimp only [ε]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)]; linarith
  have hε_le_ε₀ : ε ≤ ε₀ := hε_le_use.trans (min_le_left _ _)
  have hε_lt_rG : ε < r_G := hε_le_use.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_G_pos))
  have hchange : ∫ x in Metric.ball (0 : ι → ℝ) δ, unipEta ι ε hε_pos (φ x) • H x =
      ∫ u : ι → ℝ, unipEta ι ε hε_pos u • G u := by
    have hjac := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      (s := Metric.ball (0 : ι → ℝ) δ) (f := φ) (f' := fderiv ℝ φ)
      Metric.isOpen_ball.measurableSet
      (fun x hx => ((hs_cd.mono hr_cd_sub).differentiableOn (by simp) x
        ((Metric.ball_subset_closedBall.trans hδ_cb hx).1.2)).differentiableAt
          (Metric.isOpen_ball.mem_nhds ((Metric.ball_subset_closedBall.trans hδ_cb hx).1.2))
        |>.hasFDerivAt.hasFDerivWithinAt)
      (e.injOn.mono ((Metric.ball_subset_closedBall.trans hδ_cb).trans fun _ hx => hx.1.1.2))
      (fun u => unipEta ι ε hε_pos u • G u)
    have hset_eq : ∫ u in φ '' Metric.ball 0 δ, unipEta ι ε hε_pos u • G u =
        ∫ u : ι → ℝ, unipEta ι ε hε_pos u • G u := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have hnot : u ∉ Metric.closedBall (0 : ι → ℝ) ε := fun hm =>
        hu (hε₀_cb (Metric.closedBall_subset_closedBall hε_le_ε₀ hm))
      have hts : tsupport (unipEta ι ε hε_pos) = Metric.closedBall 0 ε :=
        (unipBump ι ε hε_pos).tsupport_normed_eq
      rw [image_eq_zero_of_notMem_tsupport (f := unipEta ι ε hε_pos) (by rwa [hts]), zero_smul]
    rw [← hset_eq, hjac]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
    have hx_cb := Metric.ball_subset_closedBall hx
    have hx_src : x ∈ e.source := (hδ_cb hx_cb).1.1.2
    have hx_det : (1 / 2 : ℝ) < |(fderiv ℝ φ x).det| := (hδ_cb hx_cb).2
    have hsymm : e.symm (φ x) = x := e.left_inv hx_src
    dsimp only [G]
    rw [hsymm, smul_comm (|(fderiv ℝ φ x).det|), smul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ (by linarith : |(fderiv ℝ φ x).det| ≠ 0), mul_one]
  rw [hchange, dist_eq_norm]
  have hH0_int : H 0 = ∫ u : ι → ℝ, unipEta ι ε hε_pos u • H 0 :=
    ((unipBump ι ε hε_pos).integral_normed_smul volume (H 0)).symm
  have hint1 : Integrable (fun u : ι → ℝ => unipEta ι ε hε_pos u • G u) volume := by
    have hcont : ContinuousOn (fun u => unipEta ι ε hε_pos u • G u) (Metric.closedBall 0 ε) := by
      have hcb_tgt : Metric.closedBall (0 : ι → ℝ) ε ⊆ e.target :=
        (Metric.closedBall_subset_closedBall hε_le_ε₀).trans
          (hε₀_cb.trans (by
            rintro u ⟨x, hx, rfl⟩
            exact e.map_source ((Metric.ball_subset_closedBall.trans hδ_cb hx).1.1.2)))
      have hcb_src : ∀ u ∈ Metric.closedBall (0 : ι → ℝ) ε, e.symm u ∈ Metric.closedBall (0 : ι → ℝ) δ := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := hε₀_cb (Metric.closedBall_subset_closedBall hε_le_ε₀ hu)
        rw [← he_eq x, e.left_inv ((Metric.ball_subset_closedBall.trans hδ_cb hx).1.1.2)]
        exact Metric.ball_subset_closedBall hx
      have h1 : ContinuousOn (fun u => |(fderiv ℝ φ (e.symm u)).det|) (Metric.closedBall 0 ε) :=
        hfd_cont.comp (e.continuousOn_symm.mono hcb_tgt) fun u hu => (hδ_cb (hcb_src u hu)).1.2
      have h2 : ContinuousOn (fun u => H (e.symm u)) (Metric.closedBall 0 ε) :=
        hH_cont.comp (e.continuousOn_symm.mono hcb_tgt) hcb_src
      have hG_on : ContinuousOn G (Metric.closedBall 0 ε) :=
        (h1.inv₀ fun u hu => by
          have hgt : (1 / 2 : ℝ) < |(fderiv ℝ φ (e.symm u)).det| := (hδ_cb (hcb_src u hu)).2
          linarith).smul h2
      exact (unipBump ι ε hε_pos).continuous_normed.continuousOn.smul hG_on
    have hts : tsupport (unipEta ι ε hε_pos) = Metric.closedBall 0 ε :=
      (unipBump ι ε hε_pos).tsupport_normed_eq
    have heq_ind : (fun u => unipEta ι ε hε_pos u • G u) =
        (Metric.closedBall 0 ε).indicator (fun u => unipEta ι ε hε_pos u • G u) := by
      funext u
      by_cases hu : u ∈ Metric.closedBall (0 : ι → ℝ) ε
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu, image_eq_zero_of_notMem_tsupport (f := unipEta ι ε hε_pos) (by rwa [hts])]
    rw [heq_ind]
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 ε)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hint2 : Integrable (fun u : ι → ℝ => unipEta ι ε hε_pos u • H 0) volume :=
    ((unipBump ι ε hε_pos).integrable_normed).smul_const (H 0)
  rw [hH0_int, ← integral_sub hint1 hint2]
  refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hη)
  have hpt : ∀ u : ι → ℝ, ‖unipEta ι ε hε_pos u • G u - unipEta ι ε hε_pos u • H 0‖ ≤
      unipEta ι ε hε_pos u * (η / 2) := fun u => by
    rw [← smul_sub, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ unipEta ι ε hε_pos u from (unipBump ι ε hε_pos).nonneg_normed u)]
    by_cases hu : u ∈ Metric.closedBall (0 : ι → ℝ) ε
    · have hdist : dist u 0 < r_G := by
        have h1 : dist u 0 ≤ ε := hu
        exact h1.trans_lt hε_lt_rG
      have hG_lt := hr_G hdist
      rw [hG0, dist_eq_norm] at hG_lt
      exact mul_le_mul_of_nonneg_left hG_lt.le ((unipBump ι ε hε_pos).nonneg_normed u)
    · have hts : tsupport (unipEta ι ε hε_pos) = Metric.closedBall 0 ε :=
        (unipBump ι ε hε_pos).tsupport_normed_eq
      rw [image_eq_zero_of_notMem_tsupport (f := unipEta ι ε hε_pos) (by rwa [hts]), zero_mul, zero_mul]
  have hle := integral_mono (hint1.sub hint2).norm
    (((unipBump ι ε hε_pos).integrable_normed).mul_const (η / 2)) hpt
  rwa [integral_mul_const, (unipBump ι ε hε_pos).integral_normed, one_mul] at hle

theorem exists_slice_functional {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : CellType blk) (m : ℕ)
    (χ : (NormIdx blk c → ℝ) → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (T : ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E) → ℂ)
    (hT_add : ∀ F G, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ G → HasCompactSupport G →
      T (F + G) = T F + T G)
    (hT_smul : ∀ (a : ℂ) F, ContDiff ℝ ∞ F → HasCompactSupport F → T (a • F) = a * T F)
    (hT_cont : ∀ K : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)), IsCompact K →
      ∃ C ≥ 0, ∀ F, ContDiff ℝ ∞ F → tsupport F ⊆ K → ‖T F‖ ≤ C * euclidCmNorm m F)
    (hT_tan_eqv : ∀ F, ContDiff ℝ ∞ F → HasCompactSupport F → ∀ a : TanIdx blk c → ℝ,
      T (fun q => F (oppNPTanMul blk c q.1 a, q.2)) = psiTan blk c a * T F)
    (j : ℕ) (α : Fin j → NormIdx blk c) :
    ∃ Λ : E →L[ℂ] ℂ,
      ∀ h : (TanIdx blk c → ℝ) → E, ContDiff ℝ ∞ h → HasCompactSupport h →
        T (fun p => (χ p.2 * monoY j α p.2) • h p.1) =
          Λ (∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • h x) := by
  let Tjα : ((TanIdx blk c → ℝ) → E) → ℂ := fun h => T (fun p => (χ p.2 * monoY j α p.2) • h p.1)
  let ϕ : (NormIdx blk c → ℝ) → ℝ := fun y => χ y * monoY j α y
  have hϕ_cd : ContDiff ℝ ∞ ϕ := hχ_cd.mul (contDiff_monoY j α)
  have hϕ_supp : HasCompactSupport ϕ := hχ_supp.mul_right
  have hlift_cd : ∀ h : (TanIdx blk c → ℝ) → E, ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => ϕ p.2 • h p.1) := by
    intro h hh
    have h1 : ContDiff ℝ ∞ (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => ϕ p.2) := hϕ_cd.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => h p.1) := hh.comp contDiff_fst
    exact h1.smul h2
  have hlift_supp : ∀ h : (TanIdx blk c → ℝ) → E, HasCompactSupport h →
      HasCompactSupport (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => ϕ p.2 • h p.1) :=
    fun h hh => HasCompactSupport.of_support_subset_isCompact (hh.prod hϕ_supp) fun p hp =>
      ⟨subset_tsupport h (fun h0 => Function.mem_support.mp hp (by simp [h0])),
       subset_tsupport ϕ (fun h0 => Function.mem_support.mp hp (by simp [h0]))⟩
  refine unipotent_right_equiv_dist_unique (oppNPTanUnipotent blk c) (psiTan blk c)
    (contDiff_psiTan blk c) (psiTan_mul blk c) (psiTan_norm blk c) m Tjα ?_ ?_ ?_ ?_
  · intro h₁ h₂ hh₁ hs₁ hh₂ hs₂
    have heq : (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => ϕ p.2 • (h₁ + h₂) p.1) =
        (fun p => ϕ p.2 • h₁ p.1) + (fun p => ϕ p.2 • h₂ p.1) := by funext p; simp [smul_add]
    dsimp only [Tjα]; rw [heq, hT_add _ _ (hlift_cd h₁ hh₁) (hlift_supp h₁ hs₁) (hlift_cd h₂ hh₂) (hlift_supp h₂ hs₂)]
  · intro a h hh hs
    have heq : (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => ϕ p.2 • (a • h) p.1) =
        a • (fun p => ϕ p.2 • h p.1) := by
      funext p; dsimp only [Pi.smul_apply]; rw [smul_comm]
    dsimp only [Tjα]; rw [heq, hT_smul a _ (hlift_cd h hh) (hlift_supp h hs)]
  · intro KX hKX
    obtain ⟨CT, hCT, hT_bd⟩ := hT_cont (KX ×ˢ tsupport ϕ) (hKX.prod hϕ_supp)
    have hϕ_bd : ∃ Mϕ ≥ 0, ∀ d ≤ m, ∀ y : NormIdx blk c → ℝ, ‖iteratedFDeriv ℝ d ϕ y‖ ≤ Mϕ := by
      have h1 : ∀ d : Fin (m + 1), ∃ B ≥ 0, ∀ y, ‖iteratedFDeriv ℝ d.val ϕ y‖ ≤ B := fun d => by
        obtain ⟨B, hB⟩ := ((hϕ_cd.continuous_iteratedFDeriv (m := d.val) (by simp)).norm).bounded_above_of_compact_support
          ((hϕ_supp.iteratedFDeriv d.val).norm)
        refine ⟨max B 0, le_max_right _ _, fun y => ?_⟩
        have hy := hB y; rw [Real.norm_of_nonneg (norm_nonneg _)] at hy; exact hy.trans (le_max_left _ _)
      choose B hB_nn hB_bd using h1
      refine ⟨∑ d : Fin (m + 1), B d, Finset.sum_nonneg fun d _ => hB_nn d, fun d hd y =>
        (hB_bd ⟨d, Nat.lt_succ_of_le hd⟩ y).trans (Finset.single_le_sum (f := B) (fun d' _ => hB_nn d') (Finset.mem_univ _))⟩
    obtain ⟨Mϕ, hMϕ, hMϕ_bd⟩ := hϕ_bd
    let Cmul : ℝ := ∑ d ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * Mϕ
    have hCmul : 0 ≤ Cmul := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => by positivity
    refine ⟨CT * Cmul, mul_nonneg hCT hCmul, fun h hh hK => ?_⟩
    have hs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact hKX ((subset_tsupport h).trans hK)
    have hts : tsupport (fun p : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => ϕ p.2 • h p.1) ⊆ KX ×ˢ tsupport ϕ := by
      refine closure_minimal (fun p hp => ⟨hK (subset_tsupport _ (fun h0 => Function.mem_support.mp hp (by simp [h0]))),
        subset_tsupport _ (fun h0 => Function.mem_support.mp hp (by simp [h0]))⟩) (hKX.isClosed.prod (isClosed_tsupport ϕ))
    refine (hT_bd _ (hlift_cd h hh) hts).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCT
    unfold euclidCmNorm
    dsimp only [Cmul]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ciSup_le fun p => ?_
    have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    refine (norm_iteratedFDeriv_smul_le (hϕ_cd.comp contDiff_snd) (hh.comp contDiff_fst) p (by simp)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ‖iteratedFDeriv ℝ i (ϕ ∘ ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)) p‖ ≤ Mϕ := by
      rw [(ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).iteratedFDeriv_comp_right hϕ_cd p (i := i) (by simp)]
      refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_).trans (hMϕ_bd i (hid.trans hdm) p.2)
      have hpr : ∏ q : Fin i, ‖(ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)) (v q)‖ ≤
          ∏ q : Fin i, ‖v q‖ := by gcongr with q; exact norm_snd_le (v q)
      exact (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ i ϕ p.2) _).trans
        (mul_le_mul_of_nonneg_left hpr (norm_nonneg _))
    have h2 : ‖iteratedFDeriv ℝ (d - i) (h ∘ ContinuousLinearMap.fst ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)) p‖ ≤
        ∑ j ∈ Finset.range (m + 1), ⨆ x : TanIdx blk c → ℝ, ‖iteratedFDeriv ℝ j h x‖ := by
      rw [(ContinuousLinearMap.fst ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).iteratedFDeriv_comp_right hh p (i := d - i) (by simp)]
      refine (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (iteratedFDeriv ℝ (d - i) h p.1)) fun v => ?_).trans ?_
      · have hpr : ∏ q : Fin (d - i), ‖(ContinuousLinearMap.fst ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)) (v q)‖ ≤
            ∏ q : Fin (d - i), ‖v q‖ := by gcongr with q; exact norm_fst_le (v q)
        exact (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (d - i) h p.1) _).trans
          (mul_le_mul_of_nonneg_left hpr (norm_nonneg _))
      · exact (le_ciSup (bddAbove_norm_iteratedFDeriv_of_compactSupport hh hs (d - i)) p.1).trans
          (Finset.single_le_sum (f := fun j => ⨆ x, ‖iteratedFDeriv ℝ j h x‖)
            (fun j _ => Real.iSup_nonneg fun _ => norm_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega))))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
  · intro h hh hs a
    exact hT_tan_eqv (fun p => ϕ p.2 • h p.1) (hlift_cd h hh) (hlift_supp h hs) a

theorem vanish_on_nonopen_cell {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} {c : CellType blk} (hne : c ≠ openCell blk)
    (W : ContWhittaker blk σ)
    (hvan : ∀ f : IndSmooth blk σ, tsupport f.1 ⊆ bruhatOpen blk (cellWeight blk c + 1) →
      W.toLinearMap f = 0)
    (f : IndSmooth blk σ) (hsupp : tsupport f.1 ⊆ chartOpen blk c) :
    W.toLinearMap f = 0 := by
  let m : ℕ := W.order
  obtain ⟨CW, hCW, hW_bd⟩ := W.bound
  classical
  let T : ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E) → ℂ := fun F =>
    if h : ContDiff ℝ ∞ F ∧ HasCompactSupport F then W.toLinearMap (extChart blk σ c F h.1 h.2) else 0
  have hT_eq : ∀ F (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F),
      T F = W.toLinearMap (extChart blk σ c F hF_cd hF_supp) := fun F h1 h2 => by
    simp only [T, h1, h2, and_self, ↓reduceDIte]
  have hT_add : ∀ F G, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ G → HasCompactSupport G →
      T (F + G) = T F + T G := fun F G hFc hFs hGc hGs => by
    rw [hT_eq (F + G) (hFc.add hGc) (hFs.add hGs), hT_eq F hFc hFs, hT_eq G hGc hGs, ← map_add]
    congr 1
    apply Subtype.ext
    funext g
    by_cases hg : g ∈ chartOpen blk c
    · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
      let q := chartInv blk c (oppCoord blk y)
      have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
        rw [chartFwd_chartInv, oppGL_oppCoord]
      rw [hgy]
      change extChartFun blk σ c (F + G) _ = extChartFun blk σ c F _ + extChartFun blk σ c G _
      rw [extChartFun_apply, extChartFun_apply, extChartFun_apply, Pi.add_apply, map_add]
    · change extChartFun blk σ c (F + G) g = extChartFun blk σ c F g + extChartFun blk σ c G g
      simp [extChartFun, hg]
  have hT_smul : ∀ (a : ℂ) F, ContDiff ℝ ∞ F → HasCompactSupport F → T (a • F) = a * T F :=
    fun a F hFc hFs => by
      rw [hT_eq (a • F) (hFc.const_smul a) hFs.smul_left, hT_eq F hFc hFs, ← smul_eq_mul, ← map_smul]
      congr 1
      apply Subtype.ext
      funext g
      by_cases hg : g ∈ chartOpen blk c
      · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
        let q := chartInv blk c (oppCoord blk y)
        have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
          rw [chartFwd_chartInv, oppGL_oppCoord]
        rw [hgy]
        change extChartFun blk σ c (a • F) _ = a • extChartFun blk σ c F _
        rw [extChartFun_apply, extChartFun_apply, Pi.smul_apply, map_smul]
      · change extChartFun blk σ c (a • F) g = a • extChartFun blk σ c F g
        simp [extChartFun, hg]
  have hT_cont : ∀ K : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)), IsCompact K →
      ∃ C ≥ 0, ∀ F, ContDiff ℝ ∞ F → tsupport F ⊆ K → ‖T F‖ ≤ C * euclidCmNorm m F := by
    intro K hK
    obtain ⟨CK, hCK, hcm⟩ := cmNorm_extChart_le blk σ c m K hK
    refine ⟨CW * CK, mul_nonneg hCW hCK, fun F hFc hFK => ?_⟩
    have hFs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport F).trans hFK)
    rw [hT_eq F hFc hFs]
    exact (hW_bd _).trans ((mul_le_mul_of_nonneg_left (hcm F hFc hFK) hCW).trans_eq (mul_assoc _ _ _).symm)
  have hT_supp : ∀ F, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∃ r > 0, ∀ x y, ‖y‖ < r → F (x, y) = 0) → T F = 0 := by
    intro F hFc hFs ⟨r, hr, hzero⟩
    rw [hT_eq F hFc hFs]
    refine hvan _ ?_
    refine (tsupport_extChartFun_subset blk σ c hFs subset_rfl).trans ?_
    rintro g ⟨p, ⟨x, y⟩, hxy, rfl⟩
    refine chartOpen_diff_cellSet_subset_bruhatOpen_succ hblk c ((mem_chartOpen_iff blk c _).mpr
      ⟨p, oppGL blk (chartFwd blk c (x, y)), rfl⟩) ?_
    intro hmem
    rw [oppGL_chartFwd, ← mul_assoc] at hmem
    have hy0 : y = 0 := (slice_cut_out hblk c p y x).mp hmem
    have hopen : IsOpen {q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) | ‖q.2‖ < r} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have hnot : (x, y) ∉ tsupport F := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hopen.mem_nhds (by simp [hy0, hr] : ‖y‖ < r)] with q hq
      exact hzero q.1 q.2 hq
    exact hnot hxy
  have hT_tan_eqv : ∀ F, ContDiff ℝ ∞ F → HasCompactSupport F → ∀ a : TanIdx blk c → ℝ,
      T (fun q => F (oppNPTanMul blk c q.1 a, q.2)) = psiTan blk c a * T F := by
    intro F hFc hFs a
    let sh : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) :=
      fun q => (oppNPTanMul blk c q.1 a, q.2)
    have hsh_cd : ContDiff ℝ ∞ sh :=
      ((contDiff_oppNPTanMul blk c).comp (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd
    have hsh_inv : ∀ q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ),
        (oppNPTanMul blk c (oppNPTanMul blk c q.1 a) (oppNPTanInv blk c a), q.2) = q := fun q => by
      refine Prod.ext ?_ rfl
      change (oppNPTanUnipotent blk c).mul ((oppNPTanUnipotent blk c).mul q.1 a) ((oppNPTanUnipotent blk c).inv a) = q.1
      rw [(oppNPTanUnipotent blk c).mul_assoc, (oppNPTanUnipotent blk c).mul_inv, (oppNPTanUnipotent blk c).mul_zero]
    have hFs' : HasCompactSupport (F ∘ sh) := by
      let K' : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
        (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2)) '' tsupport F
      have hK' : IsCompact K' :=
        hFs.image (((contDiff_oppNPTanMul blk c).comp (contDiff_fst.prodMk contDiff_const)).continuous.prodMk continuous_snd)
      refine HasCompactSupport.of_support_subset_isCompact hK' fun q hq => ?_
      refine ⟨sh q, subset_tsupport F (Function.mem_support.mp hq), hsh_inv q⟩
    change T (F ∘ sh) = psiTan blk c a * T F
    rw [hT_eq (F ∘ sh) (hFc.comp hsh_cd) hFs', hT_eq F hFc hFs]
    unfold psiTan
    rw [← W.equiv (uTan blk c a)]
    congr 1
    apply Subtype.ext
    funext g
    have hmul_uTan : ∀ (p : Psub blk) (q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)),
        (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (uTan blk c a).1 =
        p.1 * (oppGL blk (chartFwd blk c (sh q))).1 * repW blk c := fun p q => by
      have h1 : (oppGL blk (chartFwd blk c q)).1 * (oppNPTanGL blk c a).1 =
          (oppGL blk (chartFwd blk c (sh q))).1 := by
        unfold chartFwd sliceFwd oppNPTanGL sh
        rw [oppGL_oppCoord, oppGL_oppCoord, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc]
        congr 1
        rw [← Subgroup.coe_mul, ← oppGL_oppCoord blk (oppGL blk (tanEmbed blk c q.1) * oppGL blk (tanEmbed blk c a))]
        change (oppGL blk (oppNPMul blk (tanEmbed blk c q.1) (tanEmbed blk c a))).1 = _
        rw [← tanEmbed_oppNPTanMul]
      calc (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (uTan blk c a).1
          = p.1 * ((oppGL blk (chartFwd blk c q)).1 * (oppNPTanGL blk c a).1) * repW blk c := by
              unfold uTan; group
        _ = p.1 * (oppGL blk (chartFwd blk c (sh q))).1 * repW blk c := by rw [h1]
    by_cases hg : g ∈ chartOpen blk c
    · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
      let q := chartInv blk c (oppCoord blk y)
      have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
        rw [chartFwd_chartInv, oppGL_oppCoord]
      rw [hgy]
      change extChartFun blk σ c (F ∘ sh) _ = extChartFun blk σ c F _
      rw [hmul_uTan p q, extChartFun_apply, extChartFun_apply]
      rfl
    · have hgu : g * (uTan blk c a).1 ∉ chartOpen blk c := by
        intro hm
        obtain ⟨p, y, hpy⟩ := (mem_chartOpen_iff blk c _).mp hm
        let q := chartInv blk c (oppCoord blk y)
        have hgy : g * (uTan blk c a).1 = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
          rw [hpy, chartFwd_chartInv, oppGL_oppCoord]
        have hg_eq : g = p.1 * (oppGL blk (chartFwd blk c (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2))).1 *
            repW blk c := by
          have h1 := hmul_uTan p (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2)
          have hsh2 : sh (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2) = q := by
            refine Prod.ext ?_ rfl
            change (oppNPTanUnipotent blk c).mul ((oppNPTanUnipotent blk c).mul q.1 ((oppNPTanUnipotent blk c).inv a)) a = q.1
            rw [(oppNPTanUnipotent blk c).mul_assoc, (oppNPTanUnipotent blk c).inv_mul, (oppNPTanUnipotent blk c).mul_zero]
          rw [hsh2, ← hgy] at h1
          exact mul_right_cancel h1.symm
        exact hg ((mem_chartOpen_iff blk c g).mpr ⟨p, oppGL blk _, hg_eq⟩)
      change extChartFun blk σ c (F ∘ sh) g = extChartFun blk σ c F (g * (uTan blk c a).1)
      simp [extChartFun, hg, hgu]
  let χb : ContDiffBump (0 : NormIdx blk c → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let χ : (NormIdx blk c → ℝ) → ℝ := χb
  have hχ_cd : ContDiff ℝ ∞ χ := χb.contDiff
  have hχ_supp : HasCompactSupport χ := χb.hasCompactSupport
  have hχ_one : ∀ y ∈ Metric.closedBall (0 : NormIdx blk c → ℝ) (1 / 2), χ y = 1 := fun y hy =>
    χb.one_of_mem_closedBall hy
  have hχ_zero : ∀ y : NormIdx blk c → ℝ, 1 ≤ ‖y‖ → χ y = 0 := fun y hy =>
    χb.zero_of_le_dist (by simpa [dist_zero_right] using hy)
  have hmkΛ : ∀ (j : ℕ) (α : Fin j → NormIdx blk c), ∃ Λ : E →L[ℂ] ℂ,
      ∀ h : (TanIdx blk c → ℝ) → E, ContDiff ℝ ∞ h → HasCompactSupport h →
        T (fun p => (χ p.2 * monoY j α p.2) • h p.1) =
          Λ (∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • h x) :=
    exists_slice_functional c m χ hχ_cd hχ_supp T hT_add hT_smul hT_cont hT_tan_eqv
  choose Λ hΛ using hmkΛ
  have hT_repr : ∀ F, ContDiff ℝ ∞ F → HasCompactSupport F →
      T F = ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℝ)⁻¹ : ℂ) *
        ∑ α : Fin j → NormIdx blk c, Λ j α (∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • partY j α F x) := by
    intro F hFc hFs
    rw [hadamard_taylor_decomp m χ hχ_cd hχ_supp hχ_one hχ_zero T hT_add hT_smul hT_cont hT_supp F hFc hFs]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    have hp_cd : ContDiff ℝ ∞ (partY j α F) := by
      let emb : (NormIdx blk c → ℝ) →L[ℝ] (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) :=
        ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)
      have hpeq : partY j α F = fun x =>
          iteratedFDeriv ℝ j F (x, 0) (fun q => emb (Pi.single (α q) (1 : ℝ))) := by
        funext x; unfold partY
        let Fsh : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun p => F ((x, 0) + p)
        have hcomp : (fun y => F (x, y)) = Fsh ∘ emb := by funext y; simp [Fsh, emb]
        have hFsh : ContDiff ℝ ∞ Fsh := hFc.comp (contDiff_const.add contDiff_id)
        rw [hcomp, emb.iteratedFDeriv_comp_right hFsh 0 (i := j) (by simp)]
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
        have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) j (x, 0) (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))
        have hshift' : iteratedFDeriv ℝ j Fsh 0 = iteratedFDeriv ℝ j F (x, 0) := by simpa [Fsh] using hshift
        exact congrArg (fun M => M (fun q => emb (Pi.single (α q) (1 : ℝ)))) hshift'
      rw [hpeq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) E
        (fun q => emb (Pi.single (α q) (1 : ℝ)))).contDiff.comp
        ((hFc.iteratedFDeriv_right (by simp)).comp (contDiff_id.prodMk contDiff_const))
    have hp_supp : HasCompactSupport (partY j α F) := by
      refine HasCompactSupport.of_support_subset_isCompact (hFs.image continuous_fst) fun x hx => ?_
      by_contra hnot
      have hev : (fun y => F (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)] fun _ => (0 : E) := by
        have hmem : (x, (0 : NormIdx blk c → ℝ)) ∈ (tsupport F)ᶜ := fun hm => hnot ⟨(x, 0), hm, rfl⟩
        filter_upwards [((isClosed_tsupport F).isOpen_compl.preimage
          (continuous_const.prodMk continuous_id)).mem_nhds hmem] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : iteratedFDeriv ℝ j (fun y => F (x, y)) 0 = 0 := by
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun_eq]
      exact Function.mem_support.mp hx (by unfold partY; rw [h0]; rfl)
    exact hΛ j α (partY j α F) hp_cd hp_supp
  obtain ⟨j₀, hab, Ω, conjPhi, conjP, r₀, r₁, hΩ_open, h0_mem, hr₀_pos, hr₁_pos, hr₀_sub,
    hconjPhi_cd, hconjPhi0, hconjP0, hconjP_cont, hconjP_act_cd, hnorm_zero, hder_tan, hder_norm, hconj_shift⟩ :=
    chartConj_local_data hblk σ hne
  have hpsi_ne : ∀ x, psiTan blk c x ≠ 0 := fun x h0 => by
    have := psiTan_norm blk c x; rw [h0, norm_zero] at this; norm_num at this
  have hpsi0 : psiTan blk c 0 = 1 := by
    have h := psiTan_mul blk c 0 0
    have h00 : oppNPTanMul blk c 0 0 = 0 := (oppNPTanUnipotent blk c).mul_zero 0
    rw [h00] at h
    exact mul_left_cancel₀ (hpsi_ne 0) (by rw [← h, mul_one])
  have hdet_tan : |(tanDiffOp hab (1 / 2)).toContinuousLinearMap.det| = 1 := by
    change |(LinearMap.det (tanDiffOp hab (1 / 2)))| = 1
    rw [det_tanDiffOp, abs_one]
  have htan_cd : ContDiffAt ℝ ∞ (fun x => (conjPhi (x, 0)).1) 0 := by
    have h1 : ContDiffOn ℝ ∞ (fun x => (conjPhi (x, 0)).1) {x | (x, (0 : NormIdx blk c → ℝ)) ∈ Ω} :=
      contDiff_fst.comp_contDiffOn (hconjPhi_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => hx)
    exact h1.contDiffAt ((hΩ_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds h0_mem)
  obtain ⟨δ, ε₀, hδ_pos, hε₀_pos, hδ_sub, hlim_diffeo⟩ := local_diffeo_bump_tendsto
    (E := E) htan_cd (by rw [show (0, (0 : NormIdx blk c → ℝ)) = (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) from rfl, hconjPhi0]; rfl)
    hder_tan hdet_tan (hΩ_open.preimage (continuous_id.prodMk continuous_const)) h0_mem
  obtain ⟨r₂, hr₂_pos, _, hshift_r₂⟩ := hconj_shift δ hδ_pos
  have hfderiv_y_eq : ∀ x ∈ Metric.closedBall (0 : TanIdx blk c → ℝ) δ,
      fderiv ℝ (fun y' : NormIdx blk c → ℝ => (conjPhi (x, y')).2) 0 =
      (ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).comp
        ((fderiv ℝ conjPhi (x, 0)).comp (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ))) := by
    intro x hx
    have hxΩ : (x, (0 : NormIdx blk c → ℝ)) ∈ Ω := hδ_sub hx
    have hd_phi : HasFDerivAt conjPhi (fderiv ℝ conjPhi (x, 0)) (x, 0) :=
      ((hconjPhi_cd.contDiffAt (hΩ_open.mem_nhds hxΩ)).differentiableAt (by simp)).hasFDerivAt
    have hd_ins : HasFDerivAt (fun y' : NormIdx blk c → ℝ => (x, y'))
        (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)) 0 := by
      have h1 : (fun y' : NormIdx blk c → ℝ => (x, y')) =
          fun y' => (x, (0 : NormIdx blk c → ℝ)) + ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ) y' := by
        funext y'; ext <;> simp
      rw [h1]
      simpa using (hasFDerivAt_const (x, (0 : NormIdx blk c → ℝ)) (0 : NormIdx blk c → ℝ)).fun_add
        (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).hasFDerivAt
    have hcomp := (hasFDerivAt_snd.comp (x, (0 : NormIdx blk c → ℝ)) hd_phi).comp (0 : NormIdx blk c → ℝ) hd_ins
    simpa only [Function.comp_def, ContinuousLinearMap.comp_assoc] using hcomp.fderiv
  have hfderiv_y_cont : ContinuousOn (fun x : TanIdx blk c → ℝ =>
      fderiv ℝ (fun y' : NormIdx blk c → ℝ => (conjPhi (x, y')).2) 0) (Metric.closedBall 0 δ) := by
    have hcd2 : ContDiffOn ℝ 2 conjPhi Ω := hconjPhi_cd.of_le (by simp)
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ conjPhi) Ω := hcd2.fderiv_of_isOpen hΩ_open (by norm_num)
    have hfd_phi_cont : ContinuousOn (fderiv ℝ conjPhi) Ω := hcd1.continuousOn
    have hcomp1 : ContinuousOn (fun x : TanIdx blk c → ℝ => fderiv ℝ conjPhi (x, 0)) (Metric.closedBall 0 δ) :=
      hfd_phi_cont.comp (continuous_id.prodMk continuous_const).continuousOn hδ_sub
    have hcomp2 : ContinuousOn (fun x : TanIdx blk c → ℝ =>
        (ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).comp
          ((fderiv ℝ conjPhi (x, 0)).comp (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ))))
        (Metric.closedBall 0 δ) := by
      have hR : Continuous (fun L : ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) →L[ℝ]
            ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) =>
          (ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)).comp
            (L.comp (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ)))) :=
        ((ContinuousLinearMap.compL ℝ (NormIdx blk c → ℝ) ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))
          (NormIdx blk c → ℝ)) (ContinuousLinearMap.snd ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ))).continuous.comp
        ((ContinuousLinearMap.compL ℝ (NormIdx blk c → ℝ) ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))
          ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ))).flip
            (ContinuousLinearMap.inr ℝ (TanIdx blk c → ℝ) (NormIdx blk c → ℝ))).continuous
      exact hR.comp_continuousOn hcomp1
    exact hcomp2.congr hfderiv_y_eq
  have hΛ_zero : ∀ d : ℕ, d ≤ m → ∀ α : Fin (m - d) → NormIdx blk c, Λ (m - d) α = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdm α
      let k : ℕ := m - d
      have hkm : k ≤ m := Nat.sub_le m d
      have hgt : ∀ j : ℕ, k < j → j ≤ m → ∀ α' : Fin j → NormIdx blk c, Λ j α' = 0 := by
        intro j hkj hjm α'
        have h1 : m - j < d := by omega
        have h2 : m - j ≤ m := Nat.sub_le m j
        have heq : m - (m - j) = j := by omega
        have h3 := ih (m - j) h1 h2
        rw [heq] at h3
        exact h3 α'
      have hmono_id : ∀ (β : Fin k → NormIdx blk c) (w : E),
          ∑ α' : Fin k → NormIdx blk c, ((k.factorial : ℝ)⁻¹ : ℂ) *
            ((iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ)) : ℝ) : ℂ) *
            Λ k α' w = Λ k β w := by
        intro β w
        let G0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun p =>
          (χ p.2 * monoY k β p.2) • (unipPhi (psiTan blk c) 1 zero_lt_one p.1 • w)
        have hG0_cd : ContDiff ℝ ∞ G0 :=
          ((hχ_cd.comp contDiff_snd).mul ((contDiff_monoY k β).comp contDiff_snd)).smul
            (((contDiff_unipPhi (contDiff_psiTan blk c) 1 zero_lt_one).smul contDiff_const).comp contDiff_fst)
        have hG0_supp : HasCompactSupport G0 :=
          HasCompactSupport.of_support_subset_isCompact
            ((isCompact_closedBall 0 1).prod hχ_supp) fun p hp =>
            ⟨tsupport_unipPhi_subset (psiTan blk c) 1 zero_lt_one
              (subset_tsupport _ (fun h0 => Function.mem_support.mp hp (by simp [G0, h0]))),
             subset_tsupport _ (fun h0 => Function.mem_support.mp hp (by simp [G0, h0]))⟩
        have hL_eval : T G0 = Λ k β w := by
          have hh_cd : ContDiff ℝ ∞ (fun x : TanIdx blk c → ℝ => unipPhi (psiTan blk c) 1 zero_lt_one x • w) :=
            (contDiff_unipPhi (contDiff_psiTan blk c) 1 zero_lt_one).smul contDiff_const
          have hh_supp : HasCompactSupport (fun x : TanIdx blk c → ℝ => unipPhi (psiTan blk c) 1 zero_lt_one x • w) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx =>
              tsupport_unipPhi_subset (psiTan blk c) 1 zero_lt_one
                (subset_tsupport _ (fun h0 => Function.mem_support.mp hx (by simp [h0])))
          dsimp only [G0]
          rw [hΛ k β (fun x => unipPhi (psiTan blk c) 1 zero_lt_one x • w) hh_cd hh_supp]
          congr 1
          have heq : (fun x => (psiTan blk c x)⁻¹ • (unipPhi (psiTan blk c) 1 zero_lt_one x • w)) =
              fun x => unipEta (TanIdx blk c) 1 zero_lt_one x • w := by
            funext x; unfold unipPhi; rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hpsi_ne x), one_mul, ofReal_smul_eq]
          rw [heq]
          exact (unipBump (TanIdx blk c) 1 zero_lt_one).integral_normed_smul volume w
        have hR_eval := hT_repr G0 hG0_cd hG0_supp
        rw [hL_eval] at hR_eval
        have hsingle : ∑ j' ∈ Finset.range (m + 1), ((j'.factorial : ℝ)⁻¹ : ℂ) *
            ∑ α' : Fin j' → NormIdx blk c, Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' G0 x) =
            ((k.factorial : ℝ)⁻¹ : ℂ) *
            ∑ α' : Fin k → NormIdx blk c, Λ k α' (∫ x, (psiTan blk c x)⁻¹ • partY k α' G0 x) := by
          refine Finset.sum_eq_single k (fun j' hj' hne_j => ?_) (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hnot)
          have hj'm : j' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
          rcases lt_or_gt_of_ne hne_j with hlt | hgt_j
          · have hsum0 : ∑ α' : Fin j' → NormIdx blk c,
                Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' G0 x) = 0 := by
              refine Finset.sum_eq_zero fun α' _ => ?_
              have hpy0 : ∀ x, partY j' α' G0 x = 0 := fun x => by
                unfold partY
                have hev : (fun y => G0 (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)]
                    fun y => monoY k β y • (unipPhi (psiTan blk c) 1 zero_lt_one x • w) := by
                  filter_upwards [Metric.ball_mem_nhds (0 : NormIdx blk c → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
                  simp [G0, hχ_one y (Metric.ball_subset_closedBall hy)]
                rw [(hev.iteratedFDeriv ℝ j').eq_of_nhds]
                have hz := iteratedFDeriv_monoY_comp_smul_lt k β contDiff_id rfl
                  (contDiff_const (c := unipPhi (psiTan blk c) 1 zero_lt_one x • w)) hlt
                change iteratedFDeriv ℝ j' (fun y => monoY k β (id y) • (unipPhi (psiTan blk c) 1 zero_lt_one x • w)) 0 _ = 0
                rw [hz]; rfl
              simp [hpy0]
            rw [hsum0, mul_zero]
          · have hsum0 : ∑ α' : Fin j' → NormIdx blk c,
                Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' G0 x) = 0 := by
              refine Finset.sum_eq_zero fun α' _ => ?_
              rw [hgt j' hgt_j hj'm α']; rfl
            rw [hsum0, mul_zero]
        rw [hsingle, Finset.mul_sum] at hR_eval
        rw [hR_eval]
        refine Finset.sum_congr rfl fun α' _ => ?_
        have hpy : ∀ x, partY k α' G0 x =
            (iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ))) •
              (unipPhi (psiTan blk c) 1 zero_lt_one x • w) := fun x => by
          unfold partY
          have hev : (fun y => G0 (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)]
              fun y => monoY k β y • (unipPhi (psiTan blk c) 1 zero_lt_one x • w) := by
            filter_upwards [Metric.ball_mem_nhds (0 : NormIdx blk c → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
            simp [G0, hχ_one y (Metric.ball_subset_closedBall hy)]
          rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
          have h1 := iteratedFDeriv_monoY_comp_smul_eq k β contDiff_id rfl
            (contDiff_const (c := unipPhi (psiTan blk c) 1 zero_lt_one x • w))
            (fun q => Pi.single (α' q) (1 : ℝ))
          simpa [fderiv_id] using h1
        simp_rw [hpy]
        have hint : ∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ •
            ((iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ))) •
              (unipPhi (psiTan blk c) 1 zero_lt_one x • w)) =
            ((iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ)) : ℝ) : ℂ) • w := by
          have heq : (fun x => (psiTan blk c x)⁻¹ •
              ((iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ))) •
                (unipPhi (psiTan blk c) 1 zero_lt_one x • w))) =
              fun x => unipEta (TanIdx blk c) 1 zero_lt_one x •
                (((iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ)) : ℝ) : ℂ) • w) := by
            funext x
            unfold unipPhi
            rw [← ofReal_smul_eq, ← ofReal_smul_eq, smul_smul, smul_smul, smul_smul]
            congr 1
            have hne := hpsi_ne x
            field_simp [hne]
          rw [heq]
          exact (unipBump (TanIdx blk c) 1 zero_lt_one).integral_normed_smul volume _
        rw [hint, map_smul, smul_eq_mul, mul_assoc]
      ext v₀
      change Λ k α v₀ = 0
      suffices hall : ∀ γ : Fin k → NormIdx blk c, Λ k γ v₀ = 0 from hall α
      refine fun γ => congrFun (tensorPow_kill_neg_one (normDiffOp_unipotent hab (1 / 2)) k
        (c := fun β => Λ k β v₀) ?_) γ
      intro γ
      let ρ : ℝ := min (r₂ / 4) (1 / 2)
      have hρ_pos : 0 < ρ := lt_min (by positivity) (by norm_num)
      let χρ : (NormIdx blk c → ℝ) → ℝ := fun y => χ (ρ⁻¹ • y)
      have hχρ_cd : ContDiff ℝ ∞ χρ :=
        hχ_cd.comp ((ρ⁻¹ • ContinuousLinearMap.id ℝ (NormIdx blk c → ℝ)).contDiff)
      have hχρ_one : ∀ y ∈ Metric.closedBall (0 : NormIdx blk c → ℝ) (ρ / 2), χρ y = 1 := fun y hy => by
        apply hχ_one
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
          inv_mul_le_iff₀ hρ_pos]
        have hy' : ‖y‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        linarith
      have hχρ_tsupp : tsupport χρ ⊆ Metric.closedBall 0 ρ := by
        refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
        by_contra hnot
        have hgt_y : ρ < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
        have hge : 1 ≤ ‖ρ⁻¹ • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), one_le_inv_mul₀ hρ_pos]
          exact hgt_y.le
        exact Function.mem_support.mp hy (hχ_zero _ hge)
      let Fseq : ℕ → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun N p =>
        (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) p.1 * χρ p.2 * monoY k γ p.2) • v₀
      have hFseq_cd : ∀ N, ContDiff ℝ ∞ (Fseq N) := fun N =>
        ((((unipBump (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity)).contDiff_normed.comp contDiff_fst).mul
          (hχρ_cd.comp contDiff_snd)).mul ((contDiff_monoY k γ).comp contDiff_snd)).smul contDiff_const
      have hFseq_supp : ∀ N, HasCompactSupport (Fseq N) := fun N =>
        HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall 0 (1 / (N + 1 : ℝ))).prod (isCompact_closedBall 0 ρ)) fun p hp =>
          ⟨by
            have hts : tsupport (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity)) =
                Metric.closedBall 0 (1 / (N + 1 : ℝ)) := (unipBump _ _ _).tsupport_normed_eq
            rw [← hts]
            exact subset_tsupport (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity))
              (fun h0 => Function.mem_support.mp hp (by dsimp only [Fseq]; rw [h0, zero_mul, zero_mul, zero_smul])),
           hχρ_tsupp (subset_tsupport χρ
              (fun h0 => Function.mem_support.mp hp (by dsimp only [Fseq]; rw [h0, mul_zero, zero_mul, zero_smul])))⟩
      have hTF_lim : Tendsto (fun N : ℕ => -(T (Fseq N))) atTop (𝓝 (-(Λ k γ v₀))) := by
        refine Tendsto.neg ?_
        have heq_val : ∀ N : ℕ, T (Fseq N) =
            Λ k γ (∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ •
              (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀)) := fun N => by
          rw [hT_repr (Fseq N) (hFseq_cd N) (hFseq_supp N)]
          have hsingle : ∑ j' ∈ Finset.range (m + 1), ((j'.factorial : ℝ)⁻¹ : ℂ) *
              ∑ α' : Fin j' → NormIdx blk c, Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' (Fseq N) x) =
              ((k.factorial : ℝ)⁻¹ : ℂ) *
              ∑ α' : Fin k → NormIdx blk c, Λ k α' (∫ x, (psiTan blk c x)⁻¹ • partY k α' (Fseq N) x) := by
            refine Finset.sum_eq_single k (fun j' hj' hne_j => ?_) (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hnot)
            have hj'm : j' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            rcases lt_or_gt_of_ne hne_j with hlt | hgt_j
            · have hsum0 : ∑ α' : Fin j' → NormIdx blk c,
                  Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' (Fseq N) x) = 0 := by
                refine Finset.sum_eq_zero fun α' _ => ?_
                have hpy0 : ∀ x, partY j' α' (Fseq N) x = 0 := fun x => by
                  unfold partY
                  have hev : (fun y => Fseq N (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)]
                      fun y => monoY k γ y • (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀) := by
                    filter_upwards [Metric.ball_mem_nhds (0 : NormIdx blk c → ℝ) (div_pos hρ_pos two_pos)] with y hy
                    dsimp only [Fseq]; rw [hχρ_one y (Metric.ball_subset_closedBall hy), mul_one, mul_comm, mul_smul]
                  rw [(hev.iteratedFDeriv ℝ j').eq_of_nhds]
                  have hz := iteratedFDeriv_monoY_comp_smul_lt k γ contDiff_id rfl
                    (contDiff_const (c := unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀)) hlt
                  change iteratedFDeriv ℝ j' (fun y => monoY k γ (id y) •
                    (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀)) 0 _ = 0
                  rw [hz]; rfl
                simp [hpy0]
              rw [hsum0, mul_zero]
            · have hsum0 : ∑ α' : Fin j' → NormIdx blk c,
                  Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' (Fseq N) x) = 0 := by
                refine Finset.sum_eq_zero fun α' _ => ?_
                rw [hgt j' hgt_j hj'm α']; rfl
              rw [hsum0, mul_zero]
          rw [hsingle, Finset.mul_sum]
          have hpy : ∀ α' x, partY k α' (Fseq N) x =
              (iteratedFDeriv ℝ k (monoY k γ) 0 (fun q => Pi.single (α' q) (1 : ℝ))) •
                (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀) := fun α' x => by
            unfold partY
            have hev : (fun y => Fseq N (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)]
                fun y => monoY k γ y • (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀) := by
              filter_upwards [Metric.ball_mem_nhds (0 : NormIdx blk c → ℝ) (div_pos hρ_pos two_pos)] with y hy
              dsimp only [Fseq]
              rw [hχρ_one y (Metric.ball_subset_closedBall hy), mul_one, mul_comm, mul_smul]
            rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
            have h1 := iteratedFDeriv_monoY_comp_smul_eq k γ contDiff_id rfl
              (contDiff_const (c := unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀))
              (fun q => Pi.single (α' q) (1 : ℝ))
            simpa [fderiv_id] using h1
          have hstep : ∀ α' : Fin k → NormIdx blk c,
              ((k.factorial : ℝ)⁻¹ : ℂ) * Λ k α' (∫ x, (psiTan blk c x)⁻¹ • partY k α' (Fseq N) x) =
              ((k.factorial : ℝ)⁻¹ : ℂ) *
                ((iteratedFDeriv ℝ k (monoY k γ) 0 (fun q => Pi.single (α' q) (1 : ℝ)) : ℝ) : ℂ) *
                Λ k α' (∫ x, (psiTan blk c x)⁻¹ • (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀)) := by
            intro α'
            simp_rw [hpy α']
            have hpull : (∫ x, (psiTan blk c x)⁻¹ •
                ((iteratedFDeriv ℝ k (monoY k γ) 0 (fun q => Pi.single (α' q) (1 : ℝ))) •
                  (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀))) =
                (iteratedFDeriv ℝ k (monoY k γ) 0 (fun q => Pi.single (α' q) (1 : ℝ))) •
                  ∫ x, (psiTan blk c x)⁻¹ • (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) x • v₀) := by
              rw [← integral_smul]
              refine integral_congr_ae (Eventually.of_forall fun x => smul_comm _ _ _)
            rw [hpull, ← ofReal_smul_eq, map_smul, smul_eq_mul, mul_assoc]
          simp_rw [hstep]
          exact hmono_id γ _
        simp_rw [heq_val]
        refine (Λ k γ).continuous.continuousAt.tendsto.comp ?_
        have hcont0 : ContinuousAt (fun x : TanIdx blk c → ℝ => (psiTan blk c x)⁻¹ • v₀) 0 :=
          ((contDiff_psiTan blk c).continuous.continuousAt.inv₀ (hpsi_ne 0)).smul continuousAt_const
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨r0, hr0_pos, hr0⟩ := Metric.continuousAt_iff.mp hcont0 (η / 2) (by positivity)
        obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / r0)
        refine ⟨N0, fun N hN => ?_⟩
        let ε : ℝ := 1 / (N + 1 : ℝ)
        have hε : 0 < ε := by positivity
        have hε_lt : ε < r0 := by
          have h1 : 1 / r0 < (N + 1 : ℝ) := hN0.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
          have h2 := (div_lt_iff₀ hr0_pos).mp h1
          dsimp only [ε]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]; linarith
        have hrew : (fun x => (psiTan blk c x)⁻¹ • (unipEta (TanIdx blk c) ε hε x • v₀)) =
            fun x => unipEta (TanIdx blk c) ε hε x • ((psiTan blk c x)⁻¹ • v₀) := by
          funext x; rw [smul_comm]
        rw [hrew, dist_eq_norm]
        have hv0_int : v₀ = ∫ x, unipEta (TanIdx blk c) ε hε x • v₀ :=
          ((unipBump (TanIdx blk c) ε hε).integral_normed_smul volume v₀).symm
        have hint1 : Integrable (fun x => unipEta (TanIdx blk c) ε hε x • ((psiTan blk c x)⁻¹ • v₀)) volume :=
          (((unipBump (TanIdx blk c) ε hε).continuous_normed).smul
            (((contDiff_psiTan blk c).continuous.inv₀ hpsi_ne).smul continuous_const)).integrable_of_hasCompactSupport
            ((unipBump (TanIdx blk c) ε hε).hasCompactSupport_normed.smul_right)
        have hint2 : Integrable (fun x => unipEta (TanIdx blk c) ε hε x • v₀) volume :=
          ((unipBump (TanIdx blk c) ε hε).integrable_normed).smul_const v₀
        have hdiff : (∫ x, unipEta (TanIdx blk c) ε hε x • ((psiTan blk c x)⁻¹ • v₀)) - v₀ =
            ∫ x, (unipEta (TanIdx blk c) ε hε x • ((psiTan blk c x)⁻¹ • v₀) - unipEta (TanIdx blk c) ε hε x • v₀) := by
          rw [integral_sub hint1 hint2, ← hv0_int]
        rw [hdiff]
        refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hη)
        have hpt : ∀ x, ‖unipEta (TanIdx blk c) ε hε x • ((psiTan blk c x)⁻¹ • v₀) -
            unipEta (TanIdx blk c) ε hε x • v₀‖ ≤ unipEta (TanIdx blk c) ε hε x * (η / 2) := fun x => by
          rw [← smul_sub, norm_smul,
            Real.norm_of_nonneg (show 0 ≤ unipEta (TanIdx blk c) ε hε x from (unipBump _ _ _).nonneg_normed x)]
          by_cases hx : x ∈ Metric.closedBall (0 : TanIdx blk c → ℝ) ε
          · have hlt := hr0 ((show dist x 0 ≤ ε from hx).trans_lt hε_lt)
            rw [hpsi0, inv_one, one_smul, dist_eq_norm] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le ((unipBump _ _ _).nonneg_normed x)
          · have hts : tsupport (unipEta (TanIdx blk c) ε hε) = Metric.closedBall 0 ε :=
              (unipBump _ _ _).tsupport_normed_eq
            rw [image_eq_zero_of_notMem_tsupport (f := unipEta (TanIdx blk c) ε hε) (by rwa [hts]), zero_mul, zero_mul]
        have hle := integral_mono (hint1.sub hint2).norm
          (((unipBump _ _ _).integrable_normed).mul_const (η / 2)) hpt
        rwa [integral_mul_const, (unipBump _ _ _).integral_normed, one_mul] at hle
      let H_lim : (Fin k → NormIdx blk c) → (TanIdx blk c → ℝ) → E := fun α' x =>
        (psiTan blk c x)⁻¹ •
          ((iteratedFDeriv ℝ k (fun y => monoY k γ (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0 y))
            0 (fun q => Pi.single (α' q) (1 : ℝ))) • σ.act (conjP (x, 0)) v₀)
      have hTF_lim2 : Tendsto (fun N : ℕ => -(T (Fseq N))) atTop
          (𝓝 (∑ β : Fin k → NormIdx blk c,
            (∏ q : Fin k, ((LinearMap.toMatrix' (normDiffOp hab (1 / 2)) (γ q) (β q) : ℝ) : ℂ)) * Λ k β v₀)) := by
        obtain ⟨N_r2, hN_r2⟩ := exists_nat_gt (4 / r₂)
        have hev_eq : ∀ᶠ N in atTop, -(T (Fseq N)) =
            ∑ α' : Fin k → NormIdx blk c, ((k.factorial : ℝ)⁻¹ : ℂ) *
              Λ k α' (∫ x in Metric.ball (0 : TanIdx blk c → ℝ) δ,
                unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, 0)).1) • H_lim α' x) := by
          refine Filter.eventually_atTop.mpr ⟨N_r2, fun N hN => ?_⟩
          have hε_le : 1 / (N + 1 : ℝ) ≤ r₂ / 4 := by
            have h1 : 4 / r₂ < (N + 1 : ℝ) := hN_r2.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
            have h2 := (div_lt_iff₀ hr₂_pos).mp h1
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
            linarith
          have hFK : tsupport (Fseq N) ⊆ Metric.closedBall 0 r₂ := by
            refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
            have h1 : ‖p.1‖ ≤ 1 / (N + 1 : ℝ) := by
              have hts : tsupport (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity)) =
                  Metric.closedBall 0 (1 / (N + 1 : ℝ)) := (unipBump _ _ _).tsupport_normed_eq
              have hm : p.1 ∈ Metric.closedBall 0 (1 / (N + 1 : ℝ)) := by
                rw [← hts]
                exact subset_tsupport (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity))
                  (fun h0 => Function.mem_support.mp hp (by dsimp only [Fseq]; rw [h0, zero_mul, zero_mul, zero_smul]))
              simpa [Metric.mem_closedBall, dist_zero_right] using hm
            have h2 : ‖p.2‖ ≤ ρ := by
              have hm := hχρ_tsupp (subset_tsupport χρ
                (fun h0 => Function.mem_support.mp hp (by dsimp only [Fseq]; rw [h0, mul_zero, zero_mul, zero_smul])))
              simpa [Metric.mem_closedBall, dist_zero_right] using hm
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
            exact max_le (h1.trans (hε_le.trans (by linarith))) (h2.trans ((min_le_left _ _).trans (by linarith)))
          obtain ⟨F', hF'_cd, hF'_supp, hF'_ball, hF'_val, hF'_shift⟩ := hshift_r₂ (Fseq N) (hFseq_cd N) hFK
          have hF'_local : ∀ x ∈ Metric.ball (0 : TanIdx blk c → ℝ) δ,
              ∃ (ψ_y : (NormIdx blk c → ℝ) → (NormIdx blk c → ℝ)) (H_y : (NormIdx blk c → ℝ) → E),
                ContDiff ℝ ∞ ψ_y ∧ ψ_y 0 = 0 ∧ ContDiff ℝ ∞ H_y ∧
                fderiv ℝ ψ_y 0 = fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0 ∧
                H_y 0 = unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, 0)).1) •
                  σ.act (conjP (x, 0)) v₀ ∧
                (fun y => F' (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)] fun y => monoY k γ (ψ_y y) • H_y y := by
            intro x hx
            have hxΩ : (x, (0 : NormIdx blk c → ℝ)) ∈ Ω := hδ_sub (Metric.ball_subset_closedBall hx)
            have hnb_y : {y : NormIdx blk c → ℝ | (x, y) ∈ Ω} ∈ 𝓝 (0 : NormIdx blk c → ℝ) :=
              (hΩ_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxΩ
            obtain ⟨r_y, hr_y_pos, hr_y_sub⟩ := Metric.mem_nhds_iff.mp hnb_y
            let b_y : ContDiffBump (0 : NormIdx blk c → ℝ) := ⟨r_y / 4, r_y / 2, by positivity, by linarith⟩
            let ψ_y : (NormIdx blk c → ℝ) → (NormIdx blk c → ℝ) := fun y => b_y y • (conjPhi (x, y)).2
            let H_y : (NormIdx blk c → ℝ) → E := fun y =>
              b_y y • ((unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, y)).1) *
                χρ ((conjPhi (x, y)).2)) • σ.act (conjP (x, y)) v₀)
            have hψ_y_cd : ContDiff ℝ ∞ ψ_y := by
              refine contDiff_iff_contDiffAt.mpr fun y => ?_
              by_cases hy : y ∈ Metric.ball (0 : NormIdx blk c → ℝ) r_y
              · exact b_y.contDiff.contDiffAt.smul
                  (contDiff_snd.contDiffAt.comp _ ((hconjPhi_cd.contDiffAt (hΩ_open.mem_nhds (hr_y_sub hy))).comp
                    y (contDiff_const.prodMk contDiff_id).contDiffAt))
              · have hy' : y ∈ (Metric.closedBall (0 : NormIdx blk c → ℝ) (r_y / 2))ᶜ := fun hm =>
                  hy (Metric.closedBall_subset_ball (by linarith) hm)
                have hev : ψ_y =ᶠ[𝓝 y] fun _ => 0 := by
                  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
                  have hz' : ¬ dist z 0 ≤ r_y / 2 := hz
                  simp [ψ_y, b_y.zero_of_le_dist (not_le.mp hz').le]
                exact contDiffAt_const.congr_of_eventuallyEq hev
            have hH_y_cd : ContDiff ℝ ∞ H_y := by
              refine contDiff_iff_contDiffAt.mpr fun y => ?_
              by_cases hy : y ∈ Metric.ball (0 : NormIdx blk c → ℝ) r_y
              · have hΩy : (x, y) ∈ Ω := hr_y_sub hy
                have hPhi_at : ContDiffAt ℝ ∞ (fun y' => conjPhi (x, y')) y :=
                  (hconjPhi_cd.contDiffAt (hΩ_open.mem_nhds hΩy)).comp y (contDiff_const.prodMk contDiff_id).contDiffAt
                have hP_at : ContDiffAt ℝ ∞ (fun y' => σ.act (conjP (x, y')) v₀) y :=
                  ((hconjP_act_cd v₀).contDiffAt (hΩ_open.mem_nhds hΩy)).comp y
                    (contDiff_const.prodMk contDiff_id).contDiffAt
                have h1 : ContDiffAt ℝ ∞ (fun y' =>
                    unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, y')).1)) y :=
                  ((unipBump (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity)).contDiff_normed.contDiffAt).comp _
                    (contDiff_fst.contDiffAt.comp _ hPhi_at)
                have h2 : ContDiffAt ℝ ∞ (fun y' => χρ ((conjPhi (x, y')).2)) y :=
                  hχρ_cd.contDiffAt.comp _ (contDiff_snd.contDiffAt.comp _ hPhi_at)
                exact b_y.contDiff.contDiffAt.smul ((h1.mul h2).smul hP_at)
              · have hy' : y ∈ (Metric.closedBall (0 : NormIdx blk c → ℝ) (r_y / 2))ᶜ := fun hm =>
                  hy (Metric.closedBall_subset_ball (by linarith) hm)
                have hev : H_y =ᶠ[𝓝 y] fun _ => 0 := by
                  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy'] with z hz
                  have hz' : ¬ dist z 0 ≤ r_y / 2 := hz
                  simp [H_y, b_y.zero_of_le_dist (not_le.mp hz').le]
                exact contDiffAt_const.congr_of_eventuallyEq hev
            have hb0 : b_y 0 = 1 := b_y.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
            have hψ_y0 : ψ_y 0 = 0 := by simp [ψ_y, hb0, hnorm_zero x hxΩ]
            have hψ_ev : ψ_y =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)] fun y' => (conjPhi (x, y')).2 := by
              filter_upwards [Metric.ball_mem_nhds (0 : NormIdx blk c → ℝ) (by positivity : (0 : ℝ) < r_y / 4)] with y hy
              simp [ψ_y, b_y.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
            have hH0 : H_y 0 = unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, 0)).1) •
                σ.act (conjP (x, 0)) v₀ := by
              dsimp only [H_y]
              rw [hb0, one_smul, hnorm_zero x hxΩ,
                hχρ_one 0 (Metric.mem_closedBall_self (by positivity)), mul_one]
            have hF'_ev : (fun y => F' (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)] fun y => monoY k γ (ψ_y y) • H_y y := by
              filter_upwards [Metric.ball_mem_nhds (0 : NormIdx blk c → ℝ) (by positivity : (0 : ℝ) < r_y / 4)] with y hy
              have hy_ball : y ∈ Metric.ball (0 : NormIdx blk c → ℝ) r_y :=
                Metric.ball_subset_ball (by linarith) hy
              have hby1 : b_y y = 1 := b_y.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
              rw [hF'_val (x, y) (hr_y_sub hy_ball)]
              dsimp only [Fseq, ψ_y, H_y]
              rw [hby1, one_smul, one_smul, ← ofReal_smul_eq, map_smul, ofReal_smul_eq, mul_comm _ (monoY k γ _),
                mul_smul]
            exact ⟨ψ_y, H_y, hψ_y_cd, hψ_y0, hH_y_cd, hψ_ev.fderiv_eq, hH0, hF'_ev⟩
          have hF'_out : ∀ x, x ∉ Metric.ball (0 : TanIdx blk c → ℝ) δ →
              (fun y => F' (x, y)) =ᶠ[𝓝 (0 : NormIdx blk c → ℝ)] fun _ => (0 : E) := by
            intro x hx
            have hnot : (x, (0 : NormIdx blk c → ℝ)) ∉ Metric.ball 0 δ := by
              intro hm
              rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)] at hm
              exact hx (by simpa [Metric.mem_ball, dist_zero_right] using hm)
            have hnot_ts : (x, (0 : NormIdx blk c → ℝ)) ∉ tsupport F' := fun hm => hnot (hF'_ball hm)
            filter_upwards [((isClosed_tsupport F').isOpen_compl.preimage
              (continuous_const.prodMk continuous_id)).mem_nhds hnot_ts] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hTF'_eq : T F' = -(T (Fseq N)) := by
            rw [hT_eq F' hF'_cd hF'_supp, ← hF'_shift, W.equiv (simpleRoot n j₀ (1 / 2)),
              psiInf_simpleRoot_half, neg_one_mul, hT_eq (Fseq N) (hFseq_cd N) (hFseq_supp N)]
          rw [← hTF'_eq, hT_repr F' hF'_cd hF'_supp]
          have hsingle : ∑ j' ∈ Finset.range (m + 1), ((j'.factorial : ℝ)⁻¹ : ℂ) *
              ∑ α' : Fin j' → NormIdx blk c, Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' F' x) =
              ((k.factorial : ℝ)⁻¹ : ℂ) *
              ∑ α' : Fin k → NormIdx blk c, Λ k α' (∫ x, (psiTan blk c x)⁻¹ • partY k α' F' x) := by
            refine Finset.sum_eq_single k (fun j' hj' hne_j => ?_) (fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hnot)
            have hj'm : j' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            rcases lt_or_gt_of_ne hne_j with hlt | hgt_j
            · have hsum0 : ∑ α' : Fin j' → NormIdx blk c,
                  Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' F' x) = 0 := by
                refine Finset.sum_eq_zero fun α' _ => ?_
                have hpy0 : ∀ x, partY j' α' F' x = 0 := fun x => by
                  unfold partY
                  by_cases hx : x ∈ Metric.ball (0 : TanIdx blk c → ℝ) δ
                  · obtain ⟨ψ_y, H_y, hψ_cd, hψ0, hH_cd, _, _, hF'_ev⟩ := hF'_local x hx
                    rw [(hF'_ev.iteratedFDeriv ℝ j').eq_of_nhds,
                      iteratedFDeriv_monoY_comp_smul_lt k γ hψ_cd hψ0 hH_cd hlt]
                    rfl
                  · rw [((hF'_out x hx).iteratedFDeriv ℝ j').eq_of_nhds, iteratedFDeriv_zero_fun_eq]
                    rfl
                simp [hpy0]
              rw [hsum0, mul_zero]
            · have hsum0 : ∑ α' : Fin j' → NormIdx blk c,
                  Λ j' α' (∫ x, (psiTan blk c x)⁻¹ • partY j' α' F' x) = 0 := by
                refine Finset.sum_eq_zero fun α' _ => ?_
                rw [hgt j' hgt_j hj'm α']; rfl
              rw [hsum0, mul_zero]
          rw [hsingle, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          congr 2
          have hint_ball : ∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • partY k α' F' x =
              ∫ x in Metric.ball (0 : TanIdx blk c → ℝ) δ, (psiTan blk c x)⁻¹ • partY k α' F' x := by
            symm
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
            have hpy0 : partY k α' F' x = 0 := by
              unfold partY; rw [((hF'_out x hx).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero_fun_eq]; rfl
            rw [hpy0, smul_zero]
          rw [hint_ball]
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
          obtain ⟨ψ_y, H_y, hψ_cd, hψ0, hH_cd, hψ_fd, hH0, hF'_ev⟩ := hF'_local x hx
          have hpy_eq : partY k α' F' x =
              (unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, 0)).1)) •
                ((iteratedFDeriv ℝ k (fun y => monoY k γ (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0 y))
                  0 (fun q => Pi.single (α' q) (1 : ℝ))) • σ.act (conjP (x, 0)) v₀) := by
            unfold partY
            rw [(hF'_ev.iteratedFDeriv ℝ k).eq_of_nhds,
              iteratedFDeriv_monoY_comp_smul_eq k γ hψ_cd hψ0 hH_cd (fun q => Pi.single (α' q) (1 : ℝ)),
              hψ_fd, hH0, smul_comm]
          rw [hpy_eq, smul_comm]
        have hH_cont : ∀ α' : Fin k → NormIdx blk c, ContinuousOn (H_lim α') (Metric.closedBall 0 δ) := by
          intro α'
          have h1 : ContinuousOn (fun x : TanIdx blk c → ℝ => (psiTan blk c x)⁻¹) (Metric.closedBall 0 δ) :=
            ((contDiff_psiTan blk c).continuous.inv₀ hpsi_ne).continuousOn
          have h2 : ContinuousOn (fun x : TanIdx blk c → ℝ => σ.act (conjP (x, 0)) v₀) (Metric.closedBall 0 δ) :=
            (hconjP_act_cd v₀).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hδ_sub
          have h3 : ContinuousOn (fun x : TanIdx blk c → ℝ =>
              iteratedFDeriv ℝ k (fun y => monoY k γ (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0 y))
                0 (fun q => Pi.single (α' q) (1 : ℝ))) (Metric.closedBall 0 δ) := by
            have heq : (fun x : TanIdx blk c → ℝ =>
                iteratedFDeriv ℝ k (fun y => monoY k γ (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0 y))
                  0 (fun q => Pi.single (α' q) (1 : ℝ))) =
                fun x => ∑ β : Fin k → NormIdx blk c,
                  (∏ q : Fin k, LinearMap.toMatrix'
                    (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0).toLinearMap (γ q) (β q)) *
                  iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ)) := by
              funext x
              exact iteratedFDeriv_monoY_comp_linear k γ (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0)
                (fun q => Pi.single (α' q) (1 : ℝ))
            rw [heq]
            refine continuousOn_finsetSum _ fun β _ => (continuousOn_finsetProd _ fun q _ => ?_).mul continuousOn_const
            have hentry : (fun x : TanIdx blk c → ℝ =>
                LinearMap.toMatrix' (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0).toLinearMap (γ q) (β q)) =
                fun x => (fderiv ℝ (fun y' => (conjPhi (x, y')).2) 0) (Pi.single (β q) (1 : ℝ)) (γ q) := by
              funext x; simp [LinearMap.toMatrix'_apply]
            rw [hentry]
            exact ((continuous_apply (γ q)).comp
              (ContinuousLinearMap.apply ℝ (NormIdx blk c → ℝ) (Pi.single (β q) (1 : ℝ))).continuous).comp_continuousOn
              hfderiv_y_cont
          exact h1.smul (h3.smul h2)
        have hlim_sum : Tendsto (fun N : ℕ =>
            ∑ α' : Fin k → NormIdx blk c, ((k.factorial : ℝ)⁻¹ : ℂ) *
              Λ k α' (∫ x in Metric.ball (0 : TanIdx blk c → ℝ) δ,
                unipEta (TanIdx blk c) (1 / (N + 1 : ℝ)) (by positivity) ((conjPhi (x, 0)).1) • H_lim α' x))
            atTop (𝓝 (∑ α' : Fin k → NormIdx blk c, ((k.factorial : ℝ)⁻¹ : ℂ) * Λ k α' (H_lim α' 0))) := by
          refine tendsto_finsetSum _ fun α' _ => ?_
          exact tendsto_const_nhds.mul ((Λ k α').continuous.continuousAt.tendsto.comp
            (hlim_diffeo (H_lim α') (hH_cont α')))
        have hval_eq : ∑ α' : Fin k → NormIdx blk c, ((k.factorial : ℝ)⁻¹ : ℂ) * Λ k α' (H_lim α' 0) =
            ∑ β : Fin k → NormIdx blk c,
              (∏ q : Fin k, ((LinearMap.toMatrix' (normDiffOp hab (1 / 2)) (γ q) (β q) : ℝ) : ℂ)) * Λ k β v₀ := by
          have hH0_val : ∀ α' : Fin k → NormIdx blk c,
              Λ k α' (H_lim α' 0) =
                ∑ β : Fin k → NormIdx blk c,
                  (∏ q : Fin k, ((LinearMap.toMatrix' (normDiffOp hab (1 / 2)) (γ q) (β q) : ℝ) : ℂ)) *
                    ((iteratedFDeriv ℝ k (monoY k β) 0 (fun q => Pi.single (α' q) (1 : ℝ)) : ℝ) : ℂ) *
                    Λ k α' v₀ := by
            intro α'
            dsimp only [H_lim]
            rw [hpsi0, inv_one, one_smul,
              show (0, (0 : NormIdx blk c → ℝ)) = (0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) from rfl,
              hconjP0, σ.act_one, ContinuousLinearMap.id_apply, hder_norm.fderiv,
              iteratedFDeriv_monoY_comp_linear, ← ofReal_smul_eq, map_smul, smul_eq_mul]
            have hcoe : (normDiffOp hab (1 / 2)).toContinuousLinearMap.toLinearMap = normDiffOp hab (1 / 2) := rfl
            rw [hcoe]
            push_cast
            rw [Finset.sum_mul]
          simp_rw [hH0_val, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← hmono_id β v₀, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => by ring
        rw [← hval_eq]
        exact hlim_sum.congr' (hev_eq.mono fun _ h => h.symm)
      exact tendsto_nhds_unique hTF_lim2 hTF_lim
  obtain ⟨hF_cd, hF_supp, hF_eq⟩ := pullbackChart_compactSupport hblk c f hsupp
  let F0 : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E :=
    fun q => f.1 ((oppGL blk (chartFwd blk c q)).1 * repW blk c)
  have hfeq : f = extChart blk σ c F0 hF_cd hF_supp := by
    apply Subtype.ext; exact hF_eq.symm
  rw [hfeq, ← hT_eq F0 hF_cd hF_supp, hT_repr F0 hF_cd hF_supp]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum0 : ∑ α : Fin j → NormIdx blk c,
      Λ j α (∫ x, (psiTan blk c x)⁻¹ • partY j α F0 x) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have h1 := hΛ_zero (m - j) (Nat.sub_le m j)
    have heq : m - (m - j) = j := by omega
    rw [heq] at h1
    rw [h1 α]
    rfl
  rw [hsum0, mul_zero]

theorem vanish_of_vanish_on_openCell {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (W : ContWhittaker blk σ)
    (hopen : ∀ f : IndSmooth blk σ, tsupport f.1 ⊆ cellSet blk (openCell blk) → W.toLinearMap f = 0) :
    ∀ f : IndSmooth blk σ, W.toLinearMap f = 0 := by
  let wMax : ℕ := cellWeight blk (openCell blk)
  have htop : bruhatOpen blk wMax = cellSet blk (openCell blk) := by
    ext g
    simp only [bruhatOpen, Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc, hg⟩
      by_cases hne : c = openCell blk
      · rwa [hne] at hg
      · exact absurd (cellWeight_lt_of_ne_openCell blk hne) (not_lt.mpr hc)
    · intro hg
      exact ⟨openCell blk, le_rfl, hg⟩
  have hdown : ∀ d : ℕ, d ≤ wMax →
      ∀ f : IndSmooth blk σ, tsupport f.1 ⊆ bruhatOpen blk (wMax - d) → W.toLinearMap f = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ f hf
      rw [Nat.sub_zero, htop] at hf
      exact hopen f hf
    | succ d ih =>
      intro hdw f hf
      let w : ℕ := wMax - (d + 1)
      have hw_succ : w + 1 = wMax - d := by omega
      have hvan : ∀ f' : IndSmooth blk σ, tsupport f'.1 ⊆ bruhatOpen blk (w + 1) → W.toLinearMap f' = 0 := by
        rw [hw_succ]; exact ih (by omega)
      have hts_inv : ∀ (p : Psub blk) (g : GL (Fin n) ℝ), g ∈ tsupport f.1 ↔ p.1 * g ∈ tsupport f.1 := by
        intro p g
        have hsupp_eq : (fun x : GL (Fin n) ℝ => p.1 * x) ⁻¹' Function.support f.1 = Function.support f.1 := by
          ext x
          simp only [Set.mem_preimage, Function.mem_support, f.2.2 p x, ne_eq, σ.act_eq_zero_iff]
        let hhomeo : Homeomorph (GL (Fin n) ℝ) (GL (Fin n) ℝ) := Homeomorph.mulLeft p.1
        have hcl : hhomeo ⁻¹' tsupport f.1 = tsupport f.1 := by
          unfold tsupport
          rw [hhomeo.preimage_closure]
          exact congrArg closure hsupp_eq
        exact (Set.ext_iff.mp hcl g).symm
      have hcov_pt : ∀ k : Ksub n, ∃ U : Set (GL (Fin n) ℝ),
          IsOpen U ∧ k.1 ∈ U ∧ (∀ (p : Psub blk) g, g ∈ U → p.1 * g ∈ U) ∧
          (U = (tsupport f.1)ᶜ ∨ U = bruhatOpen blk (w + 1) ∨
            ∃ (c : CellType blk) (u : Nsub n), cellWeight blk c = w ∧ c ≠ openCell blk ∧
              U = (fun g => g * u.1⁻¹) ⁻¹' chartOpen blk c) := by
        intro k
        by_cases hkts : k.1 ∈ tsupport f.1
        · have hkb : k.1 ∈ bruhatOpen blk w := hf hkts
          simp only [bruhatOpen, Set.mem_iUnion] at hkb
          obtain ⟨c, hcw, hkc⟩ := hkb
          by_cases hgt : w + 1 ≤ cellWeight blk c
          · refine ⟨bruhatOpen blk (w + 1), isOpen_bruhatOpen hblk (w + 1),
              Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hgt, hkc⟩⟩,
              fun p _ hg => bruhatOpen_mul_left_P blk (w + 1) p hg, Or.inr (Or.inl rfl)⟩
          · have hcw_eq : cellWeight blk c = w := by omega
            have hc_ne : c ≠ openCell blk := by
              intro heq; rw [heq] at hcw_eq; dsimp only [w, wMax] at hcw_eq; omega
            obtain ⟨p, u, hpu⟩ := hkc
            refine ⟨(fun g => g * u.1⁻¹) ⁻¹' chartOpen blk c,
              (isOpen_chartOpen blk c).preimage (continuous_id.mul continuous_const),
              by change k.1 * u.1⁻¹ ∈ chartOpen blk c; rw [hpu, mem_chartOpen_iff]; exact ⟨p, 1, by simp⟩,
              fun p' g hg => by
                change (p'.1 * g) * u.1⁻¹ ∈ chartOpen blk c
                rw [mul_assoc]; exact chartOpen_mul_left_P blk c p' hg,
              Or.inr (Or.inr ⟨c, u, hcw_eq, hc_ne, rfl⟩)⟩
        · refine ⟨(tsupport f.1)ᶜ, (isClosed_tsupport f.1).isOpen_compl, hkts,
            fun p g hg hm => hg ((hts_inv p g).mpr hm), Or.inl rfl⟩
      choose V hV_open hV_mem hV_inv hV_type using hcov_pt
      have hcov_K : (Set.univ : Set (Ksub n)) ⊆ ⋃ k : Ksub n, (Subtype.val : Ksub n → GL (Fin n) ℝ) ⁻¹' V k :=
        fun k _ => Set.mem_iUnion.mpr ⟨k, hV_mem k⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
        (fun k => (hV_open k).preimage continuous_subtype_val) hcov_K
      let U : {k // k ∈ s} → Set (GL (Fin n) ℝ) := fun i => V i.1
      have hU_cov : ∀ g : GL (Fin n) ℝ, ∃ i : {k // k ∈ s}, g ∈ U i := by
        intro g
        let ko : Ksub n := ⟨ort g, ort_mem g⟩
        have hmem := hs (Set.mem_univ ko)
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨k, hks, hko⟩ := hmem
        refine ⟨⟨k, hks⟩, ?_⟩
        rw [split_real g]
        exact hV_inv k ⟨tri g, Bsub_le_Psub hblk (tri_mem g)⟩ (ort g) hko
      obtain ⟨Θ, hΘ_cd, hΘ_inv, hΘ_sum, hΘ_supp⟩ := exists_leftP_partition_of_unity hblk U
        (fun i => hV_open i.1) (fun i p g hg => hV_inv i.1 p g hg) hU_cov
      have hf_eq : f = ∑ i : {k // k ∈ s}, indMulLeftP (Θ i) (hΘ_cd i) (hΘ_inv i) f := by
        apply Subtype.ext
        funext g
        simp only [Submodule.coe_sum, Finset.sum_apply, indMulLeftP, ← Finset.sum_smul]
        have h1 : (∑ i : {k // k ∈ s}, (Θ i g : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, hΘ_sum g, Complex.ofReal_one]
        rw [h1, one_smul]
      rw [hf_eq, _root_.map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      let fi : IndSmooth blk σ := indMulLeftP (Θ i) (hΘ_cd i) (hΘ_inv i) f
      have hfi_tsupp : tsupport fi.1 ⊆ U i ∩ tsupport f.1 := by
        refine Set.subset_inter ((tsupport_smul_subset_left _ _).trans ?_) (tsupport_smul_subset_right _ _)
        refine (closure_minimal (fun g hg => subset_tsupport _ (fun h0 => Function.mem_support.mp hg (by simp [h0])))
          (isClosed_tsupport (Θ i))).trans (hΘ_supp i)
      rcases hV_type i.1 with h1 | h2 | ⟨c, u, hcw_eq, hc_ne, h3⟩
      · have hfi0 : fi = 0 := by
          apply Subtype.ext; funext g
          by_contra hne
          have hm := hfi_tsupp (subset_tsupport _ hne)
          have hm1 : g ∈ V i.1 := hm.1
          rw [h1] at hm1
          exact hm1 hm.2
        change W.toLinearMap fi = 0
        rw [hfi0, map_zero]
      · exact hvan fi (hfi_tsupp.trans (Set.inter_subset_left.trans (by change V i.1 ⊆ _; rw [h2])))
      · have hshift_supp : tsupport (indRshift u.1 fi).1 ⊆ chartOpen blk c := by
          have hsub : Function.support (indRshift u.1 fi).1 ⊆ (fun g => g * u.1) ⁻¹' tsupport fi.1 :=
            fun g hg => subset_tsupport _ hg
          refine (closure_minimal hsub ((isClosed_tsupport fi.1).preimage (continuous_id.mul continuous_const))).trans ?_
          intro g hg
          have hgu : g * u.1 ∈ V i.1 := (hfi_tsupp hg).1
          rw [h3] at hgu
          simpa [mul_assoc] using hgu
        have hvan_c : ∀ f' : IndSmooth blk σ, tsupport f'.1 ⊆ bruhatOpen blk (cellWeight blk c + 1) →
            W.toLinearMap f' = 0 := by rwa [hcw_eq]
        have h0 := vanish_on_nonopen_cell hblk hc_ne W hvan_c (indRshift u.1 fi) hshift_supp
        rw [W.equiv u fi] at h0
        have hpsi_ne : psiInf n u ≠ 0 := Complex.exp_ne_zero _
        exact (mul_eq_zero.mp h0).resolve_left hpsi_ne
  intro f
  have h0 := hdown wMax le_rfl f
  rw [Nat.sub_self] at h0
  refine h0 fun g _ => ?_
  obtain ⟨c, p, u, hdec⟩ := parabolic_bruhat_decomp hblk g
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨Nat.zero_le _, p, u, hdec⟩⟩

theorem tanPred_openCell (blk : Fin n → Fin r) (p : OppIdx blk) :
    tanPred blk (openCell blk) p := by
  unfold tanPred
  have hant : Antitone (openCell blk).1 := (eq_openCell_iff_antitone blk (openCell blk)).mp rfl
  have h1 : (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ p.1.1) = blk p.1.1 := by
    have := congrFun (blk_comp_repPerm blk (openCell blk)) ((repPerm blk (openCell blk))⁻¹ p.1.1)
    simpa using this.symm
  have h2 : (openCell blk).1 ((repPerm blk (openCell blk))⁻¹ p.1.2) = blk p.1.2 := by
    have := congrFun (blk_comp_repPerm blk (openCell blk)) ((repPerm blk (openCell blk))⁻¹ p.1.2)
    simpa using this.symm
  by_contra hnot
  have hle : (repPerm blk (openCell blk))⁻¹ p.1.2 ≤ (repPerm blk (openCell blk))⁻¹ p.1.1 := not_lt.mp hnot
  have hble : blk p.1.1 ≤ blk p.1.2 := by rw [← h1, ← h2]; exact hant hle
  exact not_lt_of_ge hble p.2

theorem normIdx_openCell_eq_zero (blk : Fin n → Fin r) (y : NormIdx blk (openCell blk) → ℝ) :
    y = 0 := by
  funext q
  exact absurd (tanPred_openCell blk q.1) ((not_tanPred_iff_normPred blk (openCell blk) q.1).mpr q.2)

theorem chartFwd_openCell_eq_tanEmbed (blk : Fin n → Fin r)
    (q : (TanIdx blk (openCell blk) → ℝ) × (NormIdx blk (openCell blk) → ℝ)) :
    chartFwd blk (openCell blk) q = tanEmbed blk (openCell blk) q.1 := by
  have hy : q.2 = 0 := normIdx_openCell_eq_zero blk q.2
  have hn : normEmbed blk (openCell blk) q.2 = 0 := by
    funext p
    have hnot : ¬ normPred blk (openCell blk) p := fun hm =>
      not_lt_of_gt (tanPred_openCell blk p) hm
    simp [normEmbed, hnot]
  unfold chartFwd sliceFwd
  rw [hn, oppGL_zero, one_mul, oppCoord_oppGL]

theorem tanEmbed_openCell_apply (blk : Fin n → Fin r)
    (x : TanIdx blk (openCell blk) → ℝ) (p : OppIdx blk) :
    tanEmbed blk (openCell blk) x p = x ⟨p, tanPred_openCell blk p⟩ := by
  simp [tanEmbed, tanPred_openCell blk p]

theorem mem_Msub_entry_zero_of_ne {blk : Fin n → Fin r} {m : GL (Fin n) ℝ} (hm : m ∈ Msub blk)
    {i j : Fin n} (hne : blk i ≠ blk j) : (m : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hm.2 hlt
  · exact hm.1 hgt

def uMOpen (blk : Fin n → Fin r) (m : NMsub blk) : Nsub n :=
  ⟨(wP blk)⁻¹ * m.1 * wP blk, by
    refine ⟨?_, fun i => ?_⟩
    · intro a b hab
      change (((repW blk (openCell blk))⁻¹ * m.1 * repW blk (openCell blk) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) a b = 0
      rw [conj_repW_inv_apply]
      by_cases hblk_eq : blk (repPerm blk (openCell blk) a) = blk (repPerm blk (openCell blk) b)
      · have hc_eq : (openCell blk).1 a = (openCell blk).1 b := by
          have h1 := congrFun (blk_comp_repPerm blk (openCell blk)) a
          have h2 := congrFun (blk_comp_repPerm blk (openCell blk)) b
          dsimp only [Function.comp_apply] at h1 h2
          rw [← h1, ← h2, hblk_eq]
        have hlt : repPerm blk (openCell blk) b < repPerm blk (openCell blk) a :=
          (repPerm_mono_block blk (openCell blk) hc_eq.symm).mpr hab
        exact m.2.1.1 hlt
      · exact mem_Msub_entry_zero_of_ne m.2.2 hblk_eq
    · change (((repW blk (openCell blk))⁻¹ * m.1 * repW blk (openCell blk) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i i = 1
      rw [conj_repW_inv_apply]
      exact m.2.1.2 _⟩

theorem psiInf_uMOpen_eq_psiM {blk : Fin n → Fin r} (hblk : Monotone blk) (m : NMsub blk) :
    psiInf n (uMOpen blk m) = psiM blk m := by
  unfold psiM psiInf
  change Complex.exp _ = Complex.exp _
  congr 1
  congr 1
  congr 1
  unfold superDiagSum
  let π := repPerm blk (openCell blk)
  have hblk_π : ∀ i : Fin n, blk (π i) = (openCell blk).1 i := fun i =>
    congrFun (blk_comp_repPerm blk (openCell blk)) i
  have hant : Antitone (openCell blk).1 := (eq_openCell_iff_antitone blk (openCell blk)).mp rfl
  have hπ_inv : ∀ t : Fin n, π⁻¹ (π t) = t := fun t => by simp [Equiv.Perm.inv_def]
  have hπ_app : ∀ t : Fin n, π (π⁻¹ t) = t := fun t => by simp [Equiv.Perm.inv_def]
  let S₁ : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun j : Fin (n - 1) => (openCell blk).1 ⟨j.val, by omega⟩ = (openCell blk).1 ⟨j.val + 1, by omega⟩
  let S₂ : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i : Fin (n - 1) => blk ⟨i.val, by omega⟩ = blk ⟨i.val + 1, by omega⟩
  have hLHS : ∑ j : Fin (n - 1), ((uMOpen blk m).1 : Matrix (Fin n) (Fin n) ℝ) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ =
      ∑ j ∈ S₁, (m.1 : Matrix (Fin n) (Fin n) ℝ) (π ⟨j.val, by omega⟩) (π ⟨j.val + 1, by omega⟩) := by
    have hrew : ∀ j : Fin (n - 1),
        ((uMOpen blk m).1 : Matrix (Fin n) (Fin n) ℝ) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ =
        (m.1 : Matrix (Fin n) (Fin n) ℝ) (π ⟨j.val, by omega⟩) (π ⟨j.val + 1, by omega⟩) := fun j =>
      conj_repW_inv_apply blk (openCell blk) m.1 _ _
    simp_rw [hrew]
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun j : Fin (n - 1) => (openCell blk).1 ⟨j.val, by omega⟩ = (openCell blk).1 ⟨j.val + 1, by omega⟩) Finset.univ)]
    intro j _ hj
    have hne : (openCell blk).1 ⟨j.val, by omega⟩ ≠ (openCell blk).1 ⟨j.val + 1, by omega⟩ := by
      simpa [S₁] using hj
    exact mem_Msub_entry_zero_of_ne m.2.2 (by rwa [hblk_π, hblk_π])
  have hRHS : ∑ i : Fin (n - 1), (m.1 : Matrix (Fin n) (Fin n) ℝ) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
      ∑ i ∈ S₂, (m.1 : Matrix (Fin n) (Fin n) ℝ) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun i : Fin (n - 1) => blk ⟨i.val, by omega⟩ = blk ⟨i.val + 1, by omega⟩) Finset.univ)]
    intro i _ hi
    have hne : blk ⟨i.val, by omega⟩ ≠ blk ⟨i.val + 1, by omega⟩ := by simpa [S₂] using hi
    exact mem_Msub_entry_zero_of_ne m.2.2 hne
  rw [hLHS, hRHS]
  have hsucc_π : ∀ j ∈ S₁, (π ⟨j.val + 1, by omega⟩).val = (π ⟨j.val, by omega⟩).val + 1 := by
    intro j hj
    have heq : (openCell blk).1 ⟨j.val, by omega⟩ = (openCell blk).1 ⟨j.val + 1, by omega⟩ :=
      (Finset.mem_filter.mp hj).2
    have hlt : π ⟨j.val, by omega⟩ < π ⟨j.val + 1, by omega⟩ :=
      (repPerm_mono_block blk (openCell blk) heq).mpr (by simp [Fin.lt_def])
    by_contra hne
    have hgt : (π ⟨j.val, by omega⟩).val + 1 < (π ⟨j.val + 1, by omega⟩).val := by omega
    let k : Fin n := ⟨(π ⟨j.val, by omega⟩).val + 1, by omega⟩
    have hle1 : π ⟨j.val, by omega⟩ ≤ k := by simp [Fin.le_def, k]
    have hle2 : k ≤ π ⟨j.val + 1, by omega⟩ := by simp [Fin.le_def, k]; omega
    have hbk : blk k = blk (π ⟨j.val, by omega⟩) := by
      have h1 := hblk hle1
      have h2 := hblk hle2
      have h3 : blk (π ⟨j.val, by omega⟩) = blk (π ⟨j.val + 1, by omega⟩) := by rw [hblk_π, hblk_π, heq]
      exact le_antisymm (h3 ▸ h2) h1
    have hlt1 : π⁻¹ (π ⟨j.val, by omega⟩) < π⁻¹ k :=
      (repPerm_symm_mono_block blk (openCell blk) hbk.symm).mpr (by simp [Fin.lt_def, k])
    have hlt2 : π⁻¹ k < π⁻¹ (π ⟨j.val + 1, by omega⟩) :=
      (repPerm_symm_mono_block blk (openCell blk) (by rw [hbk, hblk_π, hblk_π, heq])).mpr
        (by simp [Fin.lt_def, k]; omega)
    rw [hπ_inv] at hlt1 hlt2
    simp only [Fin.lt_def] at hlt1 hlt2
    omega
  have hsucc_inv : ∀ i ∈ S₂, (π⁻¹ ⟨i.val + 1, by omega⟩).val = (π⁻¹ ⟨i.val, by omega⟩).val + 1 := by
    intro i hi
    have heq : blk ⟨i.val, by omega⟩ = blk ⟨i.val + 1, by omega⟩ := (Finset.mem_filter.mp hi).2
    have hlt : π⁻¹ ⟨i.val, by omega⟩ < π⁻¹ ⟨i.val + 1, by omega⟩ :=
      (repPerm_symm_mono_block blk (openCell blk) heq).mpr (by simp [Fin.lt_def])
    by_contra hne
    have hgt : (π⁻¹ ⟨i.val, by omega⟩).val + 1 < (π⁻¹ ⟨i.val + 1, by omega⟩).val := by omega
    let k : Fin n := ⟨(π⁻¹ ⟨i.val, by omega⟩).val + 1, by omega⟩
    have hle1 : π⁻¹ ⟨i.val, by omega⟩ ≤ k := by simp [Fin.le_def, k]
    have hle2 : k ≤ π⁻¹ ⟨i.val + 1, by omega⟩ := by simp [Fin.le_def, k]; omega
    have hca : (openCell blk).1 (π⁻¹ ⟨i.val, by omega⟩) = blk ⟨i.val, by omega⟩ := by
      rw [← hblk_π, hπ_app]
    have hcb : (openCell blk).1 (π⁻¹ ⟨i.val + 1, by omega⟩) = blk ⟨i.val + 1, by omega⟩ := by
      rw [← hblk_π, hπ_app]
    have hck : (openCell blk).1 k = (openCell blk).1 (π⁻¹ ⟨i.val, by omega⟩) := by
      have h1 := hant hle1
      have h2 := hant hle2
      have h3 : (openCell blk).1 (π⁻¹ ⟨i.val, by omega⟩) = (openCell blk).1 (π⁻¹ ⟨i.val + 1, by omega⟩) := by
        rw [hca, hcb, heq]
      exact le_antisymm h1 (h3.symm ▸ h2)
    have hlt1 : π (π⁻¹ ⟨i.val, by omega⟩) < π k :=
      (repPerm_mono_block blk (openCell blk) hck.symm).mpr (by simp [Fin.lt_def, k])
    have hlt2 : π k < π (π⁻¹ ⟨i.val + 1, by omega⟩) :=
      (repPerm_mono_block blk (openCell blk) (by rw [hck, hca, hcb, heq])).mpr
        (by simp [Fin.lt_def, k]; omega)
    rw [hπ_app] at hlt1 hlt2
    simp only [Fin.lt_def] at hlt1 hlt2
    omega
  refine Finset.sum_nbij' (fun j => if hj : j ∈ S₁ then ⟨(π ⟨j.val, by omega⟩).val, by
      have := hsucc_π j hj; have := (π ⟨j.val + 1, by omega⟩).isLt; omega⟩ else j)
    (fun i => if hi : i ∈ S₂ then ⟨(π⁻¹ ⟨i.val, by omega⟩).val, by
      have := hsucc_inv i hi; have := (π⁻¹ ⟨i.val + 1, by omega⟩).isLt; omega⟩ else i)
    (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_)
  · simp only [hj, ↓reduceDIte, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt2 : (π ⟨j.val, by omega⟩).val + 1 < n := by
      have := hsucc_π j hj; have := (π ⟨j.val + 1, by omega⟩).isLt; omega
    have h1 : (⟨(π ⟨j.val, by omega⟩).val, by omega⟩ : Fin n) = π ⟨j.val, by omega⟩ := Fin.ext rfl
    have h2 : (⟨(π ⟨j.val, by omega⟩).val + 1, hlt2⟩ : Fin n) = π ⟨j.val + 1, by omega⟩ :=
      Fin.ext (hsucc_π j hj).symm
    rw [h1, h2, hblk_π, hblk_π]
    exact (Finset.mem_filter.mp hj).2
  · simp only [hi, ↓reduceDIte, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt2 : (π⁻¹ ⟨i.val, by omega⟩).val + 1 < n := by
      have := hsucc_inv i hi; have := (π⁻¹ ⟨i.val + 1, by omega⟩).isLt; omega
    have h1 : (⟨(π⁻¹ ⟨i.val, by omega⟩).val, by omega⟩ : Fin n) = π⁻¹ ⟨i.val, by omega⟩ := Fin.ext rfl
    have h2 : (⟨(π⁻¹ ⟨i.val, by omega⟩).val + 1, hlt2⟩ : Fin n) = π⁻¹ ⟨i.val + 1, by omega⟩ :=
      Fin.ext (hsucc_inv i hi).symm
    rw [h1, h2, ← hblk_π, ← hblk_π, hπ_app, hπ_app]
    exact (Finset.mem_filter.mp hi).2
  · have hlt2 : (π ⟨j.val, by omega⟩).val + 1 < n := by
      have := hsucc_π j hj; have := (π ⟨j.val + 1, by omega⟩).isLt; omega
    have him : (⟨(π ⟨j.val, by omega⟩).val, by omega⟩ : Fin (n - 1)) ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (⟨(π ⟨j.val, by omega⟩).val, by omega⟩ : Fin n) = π ⟨j.val, by omega⟩ := Fin.ext rfl
      have h2 : (⟨(π ⟨j.val, by omega⟩).val + 1, hlt2⟩ : Fin n) = π ⟨j.val + 1, by omega⟩ :=
        Fin.ext (hsucc_π j hj).symm
      rw [h1, h2, hblk_π, hblk_π]; exact (Finset.mem_filter.mp hj).2
    simp only [hj, him, ↓reduceDIte]
    apply Fin.ext
    have h1 : (⟨(π ⟨j.val, by omega⟩).val, by omega⟩ : Fin n) = π ⟨j.val, by omega⟩ := Fin.ext rfl
    simp only [h1, hπ_inv]
  · have hlt2 : (π⁻¹ ⟨i.val, by omega⟩).val + 1 < n := by
      have := hsucc_inv i hi; have := (π⁻¹ ⟨i.val + 1, by omega⟩).isLt; omega
    have him : (⟨(π⁻¹ ⟨i.val, by omega⟩).val, by omega⟩ : Fin (n - 1)) ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (⟨(π⁻¹ ⟨i.val, by omega⟩).val, by omega⟩ : Fin n) = π⁻¹ ⟨i.val, by omega⟩ := Fin.ext rfl
      have h2 : (⟨(π⁻¹ ⟨i.val, by omega⟩).val + 1, hlt2⟩ : Fin n) = π⁻¹ ⟨i.val + 1, by omega⟩ :=
        Fin.ext (hsucc_inv i hi).symm
      rw [h1, h2, ← hblk_π, ← hblk_π, hπ_app, hπ_app]
      exact (Finset.mem_filter.mp hi).2
    simp only [hi, him, ↓reduceDIte]
    apply Fin.ext
    have h1 : (⟨(π⁻¹ ⟨i.val, by omega⟩).val, by omega⟩ : Fin n) = π⁻¹ ⟨i.val, by omega⟩ := Fin.ext rfl
    simp only [h1, hπ_app]
  · simp only [hj, ↓reduceDIte]
    have hlt2 : (π ⟨j.val, by omega⟩).val + 1 < n := by
      have := hsucc_π j hj; have := (π ⟨j.val + 1, by omega⟩).isLt; omega
    have h1 : (⟨(π ⟨j.val, by omega⟩).val, by omega⟩ : Fin n) = π ⟨j.val, by omega⟩ := Fin.ext rfl
    have h2 : (⟨(π ⟨j.val, by omega⟩).val + 1, hlt2⟩ : Fin n) = π ⟨j.val + 1, by omega⟩ :=
      Fin.ext (hsucc_π j hj).symm
    rw [h1, h2]

theorem conjM_mem_oppNP (blk : Fin n → Fin r) (m : Msub blk) (y : oppNPsub blk) :
    m.1⁻¹ * y.1 * m.1 ∈ oppNPsub blk := by
  have hm_inv : m.1⁻¹ ∈ Msub blk := (Msub blk).inv_mem m.2
  refine ⟨?_, fun i j hij => ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hm_inv.2.mul y.2.1).mul m.2.2
  · rw [Units.val_mul, Units.val_mul]
    have h1 : (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (y.1 : Matrix (Fin n) (Fin n) ℝ) *
        (m.1 : Matrix (Fin n) (Fin n) ℝ)) i j =
        ∑ k : Fin n, ∑ l : Fin n,
          (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k *
            (y.1 : Matrix (Fin n) (Fin n) ℝ) k l) * (m.1 : Matrix (Fin n) (Fin n) ℝ) l j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1]
    have hrew : ∀ k l : Fin n,
        (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k *
          (y.1 : Matrix (Fin n) (Fin n) ℝ) k l) * (m.1 : Matrix (Fin n) (Fin n) ℝ) l j =
        if k = l then (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k) *
          (m.1 : Matrix (Fin n) (Fin n) ℝ) l j else 0 := by
      intro k l
      by_cases hki : blk k = blk i
      · by_cases hlj : blk l = blk j
        · have hkl : blk k = blk l := hki.trans (hij.trans hlj.symm)
          rw [y.2.2 k l hkl]
          split_ifs <;> simp
        · rw [mem_Msub_entry_zero_of_ne m.2 hlj, mul_zero]
          split_ifs <;> simp
      · rw [mem_Msub_entry_zero_of_ne hm_inv (Ne.symm hki), zero_mul, zero_mul]
        split_ifs <;> simp
    simp_rw [hrew]
    have hsum : ∑ k : Fin n, ∑ l : Fin n,
        (if k = l then (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k) *
          (m.1 : Matrix (Fin n) (Fin n) ℝ) l j else 0) =
        ∑ k : Fin n, (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k) *
          (m.1 : Matrix (Fin n) (Fin n) ℝ) k j := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hsum, ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]

def conjM (blk : Fin n → Fin r) (m : Msub blk) :
    (TanIdx blk (openCell blk) → ℝ) →ₗ[ℝ] (TanIdx blk (openCell blk) → ℝ) where
  toFun x q := ∑ k : Fin n, ∑ l : Fin n,
    if h : blk l < blk k then
      (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) q.1.1.1 k) *
        x ⟨⟨(k, l), h⟩, tanPred_openCell blk ⟨(k, l), h⟩⟩ *
        ((m.1 : Matrix (Fin n) (Fin n) ℝ) l q.1.1.2)
    else 0
  map_add' x y := by
    funext q
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  map_smul' a x := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring

theorem conjM_oppGL (blk : Fin n → Fin r) (m : Msub blk) (x : TanIdx blk (openCell blk) → ℝ) :
    (oppGL blk (tanEmbed blk (openCell blk) (conjM blk m x))).1 =
      m.1⁻¹ * (oppGL blk (tanEmbed blk (openCell blk) x)).1 * m.1 := by
  have hmem := conjM_mem_oppNP blk m (oppGL blk (tanEmbed blk (openCell blk) x))
  let y' : oppNPsub blk := ⟨m.1⁻¹ * (oppGL blk (tanEmbed blk (openCell blk) x)).1 * m.1, hmem⟩
  suffices h : tanEmbed blk (openCell blk) (conjM blk m x) = oppCoord blk y' by
    rw [h, oppGL_oppCoord]
  funext p
  rw [tanEmbed_openCell_apply]
  change conjM blk m x ⟨p, tanPred_openCell blk p⟩ =
    ((m.1⁻¹ * (oppGL blk (tanEmbed blk (openCell blk) x)).1 * m.1 : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2
  rw [Units.val_mul, Units.val_mul]
  have hmat : (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      ((oppGL blk (tanEmbed blk (openCell blk) x)).1 : Matrix (Fin n) (Fin n) ℝ) *
      (m.1 : Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2 =
      ∑ k : Fin n, ∑ l : Fin n,
        (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) p.1.1 k) *
          oppMat blk (tanEmbed blk (openCell blk) x) k l *
          ((m.1 : Matrix (Fin n) (Fin n) ℝ) l p.1.2) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hmat]
  unfold conjM
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hm_inv : m.1⁻¹ ∈ Msub blk := (Msub blk).inv_mem m.2
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : blk l < blk k
  · simp only [hkl, ↓reduceDIte]
    have hne : k ≠ l := fun e => (ne_of_lt hkl) (congrArg blk e.symm)
    simp only [oppMat, Matrix.of_apply, hne, ↓reduceIte, hkl, ↓reduceDIte, tanEmbed_openCell_apply]
  · simp only [hkl, ↓reduceDIte]
    by_cases hki : blk k = blk p.1.1
    · by_cases hlj : blk l = blk p.1.2
      · exfalso; exact hkl (hlj.symm ▸ hki.symm ▸ p.2)
      · rw [mem_Msub_entry_zero_of_ne m.2 hlj, mul_zero]
    · rw [mem_Msub_entry_zero_of_ne hm_inv (Ne.symm hki), zero_mul, zero_mul]

theorem conjM_one (blk : Fin n → Fin r) : conjM blk (1 : Msub blk) = LinearMap.id := by
  apply LinearMap.ext; intro x; funext q
  have h := conjM_oppGL blk 1 x
  simp only [OneMemClass.coe_one, inv_one, one_mul, mul_one] at h
  have hc := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) q.1.1.1 q.1.1.2) h
  have h1 : ((oppGL blk (tanEmbed blk (openCell blk) (conjM blk 1 x))).1 : Matrix (Fin n) (Fin n) ℝ)
      q.1.1.1 q.1.1.2 = conjM blk 1 x q := by
    have := congrFun (oppCoord_oppGL blk (tanEmbed blk (openCell blk) (conjM blk 1 x))) q.1
    rw [tanEmbed_openCell_apply] at this
    exact this
  have h2 : ((oppGL blk (tanEmbed blk (openCell blk) x)).1 : Matrix (Fin n) (Fin n) ℝ)
      q.1.1.1 q.1.1.2 = x q := by
    have := congrFun (oppCoord_oppGL blk (tanEmbed blk (openCell blk) x)) q.1
    rw [tanEmbed_openCell_apply] at this
    exact this
  rw [LinearMap.id_apply, ← h1, ← h2, hc]

theorem conjM_mul (blk : Fin n → Fin r) (m₁ m₂ : Msub blk) :
    conjM blk (m₁ * m₂) = (conjM blk m₂).comp (conjM blk m₁) := by
  apply LinearMap.ext; intro x; funext q
  have h1 := conjM_oppGL blk (m₁ * m₂) x
  have h2 := conjM_oppGL blk m₂ (conjM blk m₁ x)
  rw [conjM_oppGL blk m₁ x] at h2
  have heq : (oppGL blk (tanEmbed blk (openCell blk) (conjM blk (m₁ * m₂) x))).1 =
      (oppGL blk (tanEmbed blk (openCell blk) (conjM blk m₂ (conjM blk m₁ x)))).1 := by
    rw [h1, h2, Subgroup.coe_mul, _root_.mul_inv_rev]; group
  have hc := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) q.1.1.1 q.1.1.2) heq
  have ha : ((oppGL blk (tanEmbed blk (openCell blk) (conjM blk (m₁ * m₂) x))).1 : Matrix (Fin n) (Fin n) ℝ)
      q.1.1.1 q.1.1.2 = conjM blk (m₁ * m₂) x q := by
    have := congrFun (oppCoord_oppGL blk (tanEmbed blk (openCell blk) (conjM blk (m₁ * m₂) x))) q.1
    rw [tanEmbed_openCell_apply] at this
    exact this
  have hb : ((oppGL blk (tanEmbed blk (openCell blk) (conjM blk m₂ (conjM blk m₁ x)))).1 : Matrix (Fin n) (Fin n) ℝ)
      q.1.1.1 q.1.1.2 = conjM blk m₂ (conjM blk m₁ x) q := by
    have := congrFun (oppCoord_oppGL blk (tanEmbed blk (openCell blk) (conjM blk m₂ (conjM blk m₁ x)))) q.1
    rw [tanEmbed_openCell_apply] at this
    exact this
  rw [LinearMap.comp_apply, ← ha, ← hb, hc]

theorem conjM_bijective (blk : Fin n → Fin r) (m : Msub blk) :
    Function.Bijective (conjM blk m) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨conjM blk m⁻¹, fun x => ?_, fun x => ?_⟩
  · have h := congrArg (fun L => L x) (conjM_mul blk m m⁻¹)
    rw [mul_inv_cancel, conjM_one] at h
    exact h.symm
  · have h := congrArg (fun L => L x) (conjM_mul blk m⁻¹ m)
    rw [inv_mul_cancel, conjM_one] at h
    exact h.symm

theorem conjM_det (blk : Fin n → Fin r) (m : NMsub blk) :
    LinearMap.det (conjM blk ⟨m.1, m.2.2⟩) = 1 := by
  let S : Matrix (TanIdx blk (openCell blk)) (TanIdx blk (openCell blk)) ℝ :=
    LinearMap.toMatrix' (conjM blk ⟨m.1, m.2.2⟩)
  have hS_apply : ∀ q₁ q₂ : TanIdx blk (openCell blk),
      S q₁ q₂ = (((m.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) q₁.1.1.1 q₂.1.1.1) *
        ((m.1 : Matrix (Fin n) (Fin n) ℝ) q₂.1.1.2 q₁.1.1.2) := by
    intro q₁ q₂
    change conjM blk ⟨m.1, m.2.2⟩ (Pi.single q₂ (1 : ℝ)) q₁ = _
    unfold conjM
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single q₂.1.1.1]
    · rw [Finset.sum_eq_single q₂.1.1.2]
      · simp [q₂.1.2]
      · intro l _ hl
        split_ifs with h
        · have hne : (⟨⟨(q₂.1.1.1, l), h⟩, tanPred_openCell blk ⟨(q₂.1.1.1, l), h⟩⟩ :
              TanIdx blk (openCell blk)) ≠ q₂ := fun e => hl (congrArg (fun t => t.1.1.2) e)
          simp [Pi.single_eq_of_ne hne]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with h
      · have hne : (⟨⟨(k, l), h⟩, tanPred_openCell blk ⟨(k, l), h⟩⟩ :
            TanIdx blk (openCell blk)) ≠ q₂ := fun e => hk (congrArg (fun t => t.1.1.1) e)
        simp [Pi.single_eq_of_ne hne]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm_inv_N : m.1⁻¹ ∈ Nsub n := (Nsub n).inv_mem m.2.1
  let key : TanIdx blk (openCell blk) → ℕ := fun q => q.1.1.1.val + (n - 1 - q.1.1.2.val)
  have htri : S.BlockTriangular key := by
    intro q₁ q₂ hlt
    rw [hS_apply]
    have hlt' : q₂.1.1.1.val + (n - 1 - q₂.1.1.2.val) < q₁.1.1.1.val + (n - 1 - q₁.1.1.2.val) := hlt
    have hnot : ¬ (q₁.1.1.1.val ≤ q₂.1.1.1.val ∧ q₂.1.1.2.val ≤ q₁.1.1.2.val) := by
      have := q₁.1.1.2.isLt; have := q₂.1.1.2.isLt; omega
    by_cases h1 : q₂.1.1.1 < q₁.1.1.1
    · rw [hm_inv_N.1 h1, zero_mul]
    · have h2 : q₁.1.1.2 < q₂.1.1.2 := by
        rw [Fin.lt_def] at h1 ⊢; omega
      rw [m.2.1.1 h2, mul_zero]
  have hdiag : ∀ q₁ q₂ : TanIdx blk (openCell blk), key q₁ = key q₂ → S q₁ q₂ = if q₁ = q₂ then 1 else 0 := by
    intro q₁ q₂ heq
    rw [hS_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp [hm_inv_N.2, m.2.1.2]
    · simp only [hq, ↓reduceIte]
      have hne_pair : q₁.1.1.1 ≠ q₂.1.1.1 ∨ q₂.1.1.2 ≠ q₁.1.1.2 := by
        by_contra hboth
        push Not at hboth
        apply hq
        exact Subtype.ext (Subtype.ext (Prod.ext hboth.1 hboth.2.symm))
      have h12 : q₂.1.1.1 < q₁.1.1.1 ∨ q₁.1.1.2 < q₂.1.1.2 := by
        have hk : q₁.1.1.1.val + (n - 1 - q₁.1.1.2.val) = q₂.1.1.1.val + (n - 1 - q₂.1.1.2.val) := heq
        have := q₁.1.1.2.isLt; have := q₂.1.1.2.isLt
        rcases hne_pair with hne1 | hne2
        · have hne1' : q₁.1.1.1.val ≠ q₂.1.1.1.val := fun e => hne1 (Fin.ext e)
          by_cases hlt1 : q₂.1.1.1.val < q₁.1.1.1.val
          · exact Or.inl (Fin.lt_def.mpr hlt1)
          · exact Or.inr (Fin.lt_def.mpr (by omega))
        · have hne2' : q₂.1.1.2.val ≠ q₁.1.1.2.val := fun e => hne2 (Fin.ext e)
          by_cases hlt2 : q₁.1.1.2.val < q₂.1.1.2.val
          · exact Or.inr (Fin.lt_def.mpr hlt2)
          · exact Or.inl (Fin.lt_def.mpr (by omega))
      rcases h12 with h1 | h2
      · rw [hm_inv_N.1 h1, zero_mul]
      · rw [m.2.1.1 h2, mul_zero]
  rw [← LinearMap.det_toMatrix']
  exact det_eq_one_of_blockUnitriangular key S htri hdiag

theorem conjM_measurePreserving (blk : Fin n → Fin r) (m : NMsub blk) :
    MeasurePreserving (conjM blk ⟨m.1, m.2.2⟩) volume volume := by
  let L : (TanIdx blk (openCell blk) → ℝ) →L[ℝ] (TanIdx blk (openCell blk) → ℝ) :=
    (conjM blk ⟨m.1, m.2.2⟩).toContinuousLinearMap
  refine measurePreserving_of_bijective_abs_det_one (conjM_bijective blk ⟨m.1, m.2.2⟩) L.contDiff fun x => ?_
  have hfd : fderiv ℝ (conjM blk ⟨m.1, m.2.2⟩) x = L := L.hasFDerivAt.fderiv
  rw [hfd]
  change |LinearMap.det (conjM blk ⟨m.1, m.2.2⟩)| = 1
  rw [conjM_det blk m, abs_one]

theorem psiTan_conjM (blk : Fin n → Fin r) (m : NMsub blk) (x : TanIdx blk (openCell blk) → ℝ) :
    psiTan blk (openCell blk) (conjM blk ⟨m.1, m.2.2⟩ x) = psiTan blk (openCell blk) x := by
  unfold psiTan
  have hu : uTan blk (openCell blk) (conjM blk ⟨m.1, m.2.2⟩ x) =
      (uMOpen blk m)⁻¹ * uTan blk (openCell blk) x * uMOpen blk m := by
    apply Subtype.ext
    simp only [uTan, uMOpen, oppNPTanGL, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [conjM_oppGL blk ⟨m.1, m.2.2⟩ x]
    change (wP blk)⁻¹ * (m.1⁻¹ * (oppGL blk (tanEmbed blk (openCell blk) x)).1 * m.1) * wP blk = _
    unfold wP
    group
  rw [hu, map_mul, map_mul, map_inv]
  have hne : psiInf n (uMOpen blk m) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hne]

theorem cmNorm_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (f : Ksub n → E) :
    cmNorm m₁ f ≤ cmNorm m₂ f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    fun _ _ _ => Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _

def ContWhittakerSpace (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) : Submodule ℂ (IndSmooth blk σ →ₗ[ℂ] ℂ) where
  carrier := {W | (∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f : IndSmooth blk σ, ‖W f‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1)) ∧
    ∀ (u : Nsub n) (f : IndSmooth blk σ), W (indRshift u.1 f) = psiInf n u * W f}
  add_mem' {W₁ W₂} h₁ h₂ := by
    obtain ⟨⟨m₁, C₁, hC₁, hb₁⟩, he₁⟩ := h₁
    obtain ⟨⟨m₂, C₂, hC₂, hb₂⟩, he₂⟩ := h₂
    refine ⟨⟨max m₁ m₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun f => ?_⟩, fun u f => ?_⟩
    · refine (norm_add_le _ _).trans ?_
      have hle1 := (hb₁ f).trans (mul_le_mul_of_nonneg_left (cmNorm_mono (le_max_left m₁ m₂) _) hC₁)
      have hle2 := (hb₂ f).trans (mul_le_mul_of_nonneg_left (cmNorm_mono (le_max_right m₁ m₂) _) hC₂)
      linarith
    · simp [LinearMap.add_apply, he₁ u f, he₂ u f, mul_add]
  zero_mem' := ⟨⟨0, 0, le_rfl, fun _ => by simp⟩, fun _ _ => by simp⟩
  smul_mem' a {W} hW := by
    obtain ⟨⟨m, C, hC, hb⟩, he⟩ := hW
    refine ⟨⟨m, ‖a‖ * C, mul_nonneg (norm_nonneg a) hC, fun f => ?_⟩, fun u f => ?_⟩
    · simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb f) (norm_nonneg a)
    · simp only [LinearMap.smul_apply, smul_eq_mul, he u f]; ring

def ContFiberWhittakerSpace (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) : Submodule ℂ (E →L[ℂ] ℂ) where
  carrier := {Λ | ∀ (m : NMsub blk) (v : E),
    Λ (σ.act ⟨m.1, Msub_le_Psub blk m.2.2⟩ v) = psiM blk m * Λ v}
  add_mem' {Λ₁ Λ₂} h₁ h₂ m v := by
    simp [h₁ m v, h₂ m v, mul_add]
  zero_mem' m v := by simp
  smul_mem' a {Λ} hΛ m v := by
    simp only [_root_.smul_apply, smul_eq_mul, hΛ m v]; ring

def ContWhittaker.toSpace {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (W : ContWhittaker blk σ) : ContWhittakerSpace blk σ :=
  ⟨W.toLinearMap, ⟨W.order, W.bound⟩, W.equiv⟩

noncomputable def toContWhittaker {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (W : ContWhittakerSpace blk σ) : ContWhittaker blk σ where
  toLinearMap := W.1
  order := W.2.1.choose
  bound := W.2.1.choose_spec
  equiv := W.2.2

theorem openCell_fiber_functional_exists {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (W : ContWhittaker blk σ) :
    ∃ Λ : ContFiberWhittakerSpace blk σ,
      ∀ (F : (TanIdx blk (openCell blk) → ℝ) × (NormIdx blk (openCell blk) → ℝ) → E)
        (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F),
        W.toLinearMap (extChart blk σ (openCell blk) F hF_cd hF_supp) =
          Λ.1 (∫ x : TanIdx blk (openCell blk) → ℝ, (psiTan blk (openCell blk) x)⁻¹ • F (x, 0)) := by
  let c := openCell blk
  let m : ℕ := W.order
  obtain ⟨CW, hCW, hW_bd⟩ := W.bound
  classical
  let T : ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E) → ℂ := fun F =>
    if h : ContDiff ℝ ∞ F ∧ HasCompactSupport F then W.toLinearMap (extChart blk σ c F h.1 h.2) else 0
  have hT_eq : ∀ F (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F),
      T F = W.toLinearMap (extChart blk σ c F hF_cd hF_supp) := fun F h1 h2 => by
    simp only [T, h1, h2, and_self, ↓reduceDIte]
  have hT_add : ∀ F G, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ G → HasCompactSupport G →
      T (F + G) = T F + T G := fun F G hFc hFs hGc hGs => by
    rw [hT_eq (F + G) (hFc.add hGc) (hFs.add hGs), hT_eq F hFc hFs, hT_eq G hGc hGs, ← map_add]
    congr 1; apply Subtype.ext; funext g
    by_cases hg : g ∈ chartOpen blk c
    · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
      let q := chartInv blk c (oppCoord blk y)
      have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
        rw [chartFwd_chartInv, oppGL_oppCoord]
      rw [hgy]
      change extChartFun blk σ c (F + G) _ = extChartFun blk σ c F _ + extChartFun blk σ c G _
      rw [extChartFun_apply, extChartFun_apply, extChartFun_apply, Pi.add_apply, map_add]
    · change extChartFun blk σ c (F + G) g = extChartFun blk σ c F g + extChartFun blk σ c G g
      simp [extChartFun, hg]
  have hT_smul : ∀ (a : ℂ) F, ContDiff ℝ ∞ F → HasCompactSupport F → T (a • F) = a * T F :=
    fun a F hFc hFs => by
      rw [hT_eq (a • F) (hFc.const_smul a) hFs.smul_left, hT_eq F hFc hFs, ← smul_eq_mul, ← map_smul]
      congr 1; apply Subtype.ext; funext g
      by_cases hg : g ∈ chartOpen blk c
      · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
        let q := chartInv blk c (oppCoord blk y)
        have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
          rw [chartFwd_chartInv, oppGL_oppCoord]
        rw [hgy]
        change extChartFun blk σ c (a • F) _ = a • extChartFun blk σ c F _
        rw [extChartFun_apply, extChartFun_apply, Pi.smul_apply, map_smul]
      · change extChartFun blk σ c (a • F) g = a • extChartFun blk σ c F g
        simp [extChartFun, hg]
  have hT_cont : ∀ K : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)), IsCompact K →
      ∃ C ≥ 0, ∀ F, ContDiff ℝ ∞ F → tsupport F ⊆ K → ‖T F‖ ≤ C * euclidCmNorm m F := by
    intro K hK
    obtain ⟨CK, hCK, hcm⟩ := cmNorm_extChart_le blk σ c m K hK
    refine ⟨CW * CK, mul_nonneg hCW hCK, fun F hFc hFK => ?_⟩
    have hFs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport F).trans hFK)
    rw [hT_eq F hFc hFs]
    exact (hW_bd _).trans ((mul_le_mul_of_nonneg_left (hcm F hFc hFK) hCW).trans_eq (mul_assoc _ _ _).symm)
  have hT_tan_eqv : ∀ F, ContDiff ℝ ∞ F → HasCompactSupport F → ∀ a : TanIdx blk c → ℝ,
      T (fun q => F (oppNPTanMul blk c q.1 a, q.2)) = psiTan blk c a * T F := by
    intro F hFc hFs a
    let sh : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) :=
      fun q => (oppNPTanMul blk c q.1 a, q.2)
    have hsh_cd : ContDiff ℝ ∞ sh :=
      ((contDiff_oppNPTanMul blk c).comp (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd
    have hsh_inv : ∀ q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ),
        (oppNPTanMul blk c (oppNPTanMul blk c q.1 a) (oppNPTanInv blk c a), q.2) = q := fun q => by
      refine Prod.ext ?_ rfl
      change (oppNPTanUnipotent blk c).mul ((oppNPTanUnipotent blk c).mul q.1 a) ((oppNPTanUnipotent blk c).inv a) = q.1
      rw [(oppNPTanUnipotent blk c).mul_assoc, (oppNPTanUnipotent blk c).mul_inv, (oppNPTanUnipotent blk c).mul_zero]
    have hFs' : HasCompactSupport (F ∘ sh) := by
      let K' : Set ((TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)) :=
        (fun q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) => (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2)) '' tsupport F
      have hK' : IsCompact K' :=
        hFs.image (((contDiff_oppNPTanMul blk c).comp (contDiff_fst.prodMk contDiff_const)).continuous.prodMk continuous_snd)
      refine HasCompactSupport.of_support_subset_isCompact hK' fun q hq => ?_
      refine ⟨sh q, subset_tsupport F (Function.mem_support.mp hq), hsh_inv q⟩
    change T (F ∘ sh) = psiTan blk c a * T F
    rw [hT_eq (F ∘ sh) (hFc.comp hsh_cd) hFs', hT_eq F hFc hFs]
    unfold psiTan
    rw [← W.equiv (uTan blk c a)]
    congr 1; apply Subtype.ext; funext g
    have hmul_uTan : ∀ (p : Psub blk) (q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)),
        (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (uTan blk c a).1 =
        p.1 * (oppGL blk (chartFwd blk c (sh q))).1 * repW blk c := fun p q => by
      have h1 : (oppGL blk (chartFwd blk c q)).1 * (oppNPTanGL blk c a).1 =
          (oppGL blk (chartFwd blk c (sh q))).1 := by
        unfold chartFwd sliceFwd oppNPTanGL sh
        rw [oppGL_oppCoord, oppGL_oppCoord, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc]
        congr 1
        rw [← Subgroup.coe_mul, ← oppGL_oppCoord blk (oppGL blk (tanEmbed blk c q.1) * oppGL blk (tanEmbed blk c a))]
        change (oppGL blk (oppNPMul blk (tanEmbed blk c q.1) (tanEmbed blk c a))).1 = _
        rw [← tanEmbed_oppNPTanMul]
      calc (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (uTan blk c a).1
          = p.1 * ((oppGL blk (chartFwd blk c q)).1 * (oppNPTanGL blk c a).1) * repW blk c := by
              unfold uTan; group
        _ = p.1 * (oppGL blk (chartFwd blk c (sh q))).1 * repW blk c := by rw [h1]
    by_cases hg : g ∈ chartOpen blk c
    · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
      let q := chartInv blk c (oppCoord blk y)
      have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
        rw [chartFwd_chartInv, oppGL_oppCoord]
      rw [hgy]
      change extChartFun blk σ c (F ∘ sh) _ = extChartFun blk σ c F _
      rw [hmul_uTan p q, extChartFun_apply, extChartFun_apply]; rfl
    · have hgu : g * (uTan blk c a).1 ∉ chartOpen blk c := by
        intro hm
        obtain ⟨p, y, hpy⟩ := (mem_chartOpen_iff blk c _).mp hm
        let q := chartInv blk c (oppCoord blk y)
        have hgy : g * (uTan blk c a).1 = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
          rw [hpy, chartFwd_chartInv, oppGL_oppCoord]
        have hg_eq : g = p.1 * (oppGL blk (chartFwd blk c (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2))).1 *
            repW blk c := by
          have h1 := hmul_uTan p (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2)
          have hsh2 : sh (oppNPTanMul blk c q.1 (oppNPTanInv blk c a), q.2) = q := by
            refine Prod.ext ?_ rfl
            change (oppNPTanUnipotent blk c).mul ((oppNPTanUnipotent blk c).mul q.1 ((oppNPTanUnipotent blk c).inv a)) a = q.1
            rw [(oppNPTanUnipotent blk c).mul_assoc, (oppNPTanUnipotent blk c).inv_mul, (oppNPTanUnipotent blk c).mul_zero]
          rw [hsh2, ← hgy] at h1
          exact mul_right_cancel h1.symm
        exact hg ((mem_chartOpen_iff blk c g).mpr ⟨p, oppGL blk _, hg_eq⟩)
      change extChartFun blk σ c (F ∘ sh) g = extChartFun blk σ c F (g * (uTan blk c a).1)
      simp [extChartFun, hg, hgu]
  have h1_supp : HasCompactSupport (fun _ : NormIdx blk c → ℝ => (1 : ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_singleton fun y _ =>
      Set.mem_singleton_iff.mpr (normIdx_openCell_eq_zero blk y)
  obtain ⟨Λ, hΛ⟩ := exists_slice_functional c m (fun _ => 1) contDiff_const h1_supp
    T hT_add hT_smul hT_cont hT_tan_eqv 0 Fin.elim0
  have hΛ_eq : ∀ (F : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E)
      (hF_cd : ContDiff ℝ ∞ F) (hF_supp : HasCompactSupport F),
      W.toLinearMap (extChart blk σ c F hF_cd hF_supp) =
        Λ (∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • F (x, 0)) := by
    intro F hF_cd hF_supp
    have hh_cd : ContDiff ℝ ∞ (fun x : TanIdx blk c → ℝ => F (x, 0)) :=
      hF_cd.comp (contDiff_id.prodMk contDiff_const)
    have hh_supp : HasCompactSupport (fun x : TanIdx blk c → ℝ => F (x, 0)) :=
      HasCompactSupport.of_support_subset_isCompact (hF_supp.image continuous_fst) fun x hx =>
        ⟨(x, 0), subset_tsupport F (Function.mem_support.mp hx), rfl⟩
    have hF_constY : F = fun p => (1 * monoY 0 Fin.elim0 p.2) • F (p.1, 0) := by
      funext ⟨x, y⟩
      have hy0 : y = 0 := normIdx_openCell_eq_zero blk y
      simp [hy0, monoY]
    rw [← hT_eq F hF_cd hF_supp]
    conv_lhs => rw [hF_constY]
    exact hΛ (fun x => F (x, 0)) hh_cd hh_supp
  have hpsi_ne : ∀ x, psiTan blk c x ≠ 0 := fun x h0 => by
    have := psiTan_norm blk c x; rw [h0, norm_zero] at this; norm_num at this
  have hΛ_mem : Λ ∈ ContFiberWhittakerSpace blk σ := by
    intro mM v
    let Fv : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun p =>
      unipPhi (psiTan blk c) 1 zero_lt_one p.1 • v
    have hFv_cd : ContDiff ℝ ∞ Fv :=
      ((contDiff_unipPhi (contDiff_psiTan blk c) 1 zero_lt_one).comp contDiff_fst).smul contDiff_const
    have hFv_supp : HasCompactSupport Fv :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall 0 1).prod isCompact_singleton) fun p hp =>
        ⟨tsupport_unipPhi_subset (psiTan blk c) 1 zero_lt_one
          (subset_tsupport (unipPhi (psiTan blk c) 1 zero_lt_one)
            (fun h0 => Function.mem_support.mp hp (by dsimp only [Fv]; rw [h0, zero_smul]))),
         Set.mem_singleton_iff.mpr (normIdx_openCell_eq_zero blk p.2)⟩
    let Lconj : (TanIdx blk c → ℝ) →L[ℝ] (TanIdx blk c → ℝ) :=
      (conjM blk ⟨mM.1, mM.2.2⟩).toContinuousLinearMap
    let Fv' : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun p =>
      σ.act ⟨mM.1, Msub_le_Psub blk mM.2.2⟩ (Fv (Lconj p.1, 0))
    have hFv'_cd : ContDiff ℝ ∞ Fv' :=
      ((σ.act ⟨mM.1, Msub_le_Psub blk mM.2.2⟩).restrictScalars ℝ).contDiff.comp
        (hFv_cd.comp ((Lconj.contDiff.comp contDiff_fst).prodMk contDiff_const))
    have hFv'_supp : HasCompactSupport Fv' := by
      let LconjInv : (TanIdx blk c → ℝ) →L[ℝ] (TanIdx blk c → ℝ) :=
        (conjM blk (⟨mM.1, mM.2.2⟩ : Msub blk)⁻¹).toContinuousLinearMap
      have hK : IsCompact ((LconjInv '' Metric.closedBall 0 1) ×ˢ ({0} : Set (NormIdx blk c → ℝ))) :=
        ((isCompact_closedBall 0 1).image LconjInv.continuous).prod isCompact_singleton
      refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ⟨?_, Set.mem_singleton_iff.mpr (normIdx_openCell_eq_zero blk p.2)⟩
      have hne0 : Fv (Lconj p.1, 0) ≠ 0 := fun h0 => Function.mem_support.mp hp (by dsimp only [Fv']; rw [h0, map_zero])
      have hmem1 : Lconj p.1 ∈ Metric.closedBall (0 : TanIdx blk c → ℝ) 1 :=
        tsupport_unipPhi_subset (psiTan blk c) 1 zero_lt_one
          (subset_tsupport (unipPhi (psiTan blk c) 1 zero_lt_one) (fun h0 => hne0 (by dsimp only [Fv]; rw [h0, zero_smul])))
      refine ⟨Lconj p.1, hmem1, ?_⟩
      have h := congrArg (fun L => L p.1) (conjM_mul blk ⟨mM.1, mM.2.2⟩ (⟨mM.1, mM.2.2⟩ : Msub blk)⁻¹)
      rw [mul_inv_cancel, conjM_one] at h
      exact h.symm
    have hshift : indRshift (uMOpen blk mM).1 (extChart blk σ c Fv hFv_cd hFv_supp) =
        extChart blk σ c Fv' hFv'_cd hFv'_supp := by
      apply Subtype.ext; funext g
      have hmul_uM : ∀ (p : Psub blk) (q : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ)),
          (p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c) * (uMOpen blk mM).1 =
          (p * ⟨mM.1, Msub_le_Psub blk mM.2.2⟩).1 *
            (oppGL blk (chartFwd blk c (Lconj q.1, 0))).1 * repW blk c := fun p q => by
        rw [chartFwd_openCell_eq_tanEmbed blk q, chartFwd_openCell_eq_tanEmbed blk (Lconj q.1, 0)]
        change (p.1 * (oppGL blk (tanEmbed blk (openCell blk) q.1)).1 * wP blk) * ((wP blk)⁻¹ * mM.1 * wP blk) =
          (p.1 * mM.1) * (oppGL blk (tanEmbed blk (openCell blk) (conjM blk ⟨mM.1, mM.2.2⟩ q.1))).1 * wP blk
        rw [conjM_oppGL blk ⟨mM.1, mM.2.2⟩ q.1]
        group
      by_cases hg : g ∈ chartOpen blk c
      · obtain ⟨p, y, rfl⟩ := (mem_chartOpen_iff blk c g).mp hg
        let q := chartInv blk c (oppCoord blk y)
        have hgy : p.1 * y.1 * repW blk c = p.1 * (oppGL blk (chartFwd blk c q)).1 * repW blk c := by
          rw [chartFwd_chartInv, oppGL_oppCoord]
        rw [hgy]
        change extChartFun blk σ c Fv _ = extChartFun blk σ c Fv' _
        rw [hmul_uM p q, extChartFun_apply, extChartFun_apply, σ.act_mul]
        rfl
      · have hgu : g * (uMOpen blk mM).1 ∉ chartOpen blk c := by
          intro hm
          obtain ⟨p, y, hpy⟩ := (mem_chartOpen_iff blk c _).mp hm
          have hinv_y : mM.1 * y.1 * mM.1⁻¹ ∈ oppNPsub blk := by
            have := conjM_mem_oppNP blk (⟨mM.1, mM.2.2⟩ : Msub blk)⁻¹ y
            simpa only [Subgroup.coe_inv, inv_inv] using this
          have hg_eq : g = (p * ⟨mM.1, Msub_le_Psub blk mM.2.2⟩⁻¹).1 *
              (⟨mM.1 * y.1 * mM.1⁻¹, hinv_y⟩ : oppNPsub blk).1 * repW blk c := by
            have h1 : g = (g * (uMOpen blk mM).1) * (uMOpen blk mM).1⁻¹ := by group
            rw [h1, hpy]
            simp only [uMOpen, Subgroup.coe_mul, Subgroup.coe_inv]
            change p.1 * y.1 * wP blk * ((wP blk)⁻¹ * mM.1 * wP blk)⁻¹ = (p.1 * mM.1⁻¹) * (mM.1 * y.1 * mM.1⁻¹) * wP blk
            group
          exact hg ((mem_chartOpen_iff blk c g).mpr ⟨_, _, hg_eq⟩)
        change extChartFun blk σ c Fv (g * (uMOpen blk mM).1) = extChartFun blk σ c Fv' g
        simp [extChartFun, hg, hgu]
    have hW_eq := congrArg W.toLinearMap hshift
    rw [W.equiv (uMOpen blk mM), psiInf_uMOpen_eq_psiM hblk mM,
      hΛ_eq Fv hFv_cd hFv_supp, hΛ_eq Fv' hFv'_cd hFv'_supp] at hW_eq
    have hint_v : ∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • Fv (x, 0) = v := by
      have heq : (fun x => (psiTan blk c x)⁻¹ • Fv (x, 0)) =
          fun x => unipEta (TanIdx blk c) 1 zero_lt_one x • v := by
        funext x; dsimp only [Fv]; unfold unipPhi
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hpsi_ne x), one_mul, ofReal_smul_eq]
      rw [heq]
      exact (unipBump (TanIdx blk c) 1 zero_lt_one).integral_normed_smul volume v
    have hint_mv : ∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • Fv' (x, 0) =
        σ.act ⟨mM.1, Msub_le_Psub blk mM.2.2⟩ v := by
      have hpull : (fun x : TanIdx blk c → ℝ => (psiTan blk c x)⁻¹ • Fv' (x, 0)) =
          fun x => σ.act ⟨mM.1, Msub_le_Psub blk mM.2.2⟩ ((psiTan blk c (Lconj x))⁻¹ • Fv (Lconj x, 0)) := by
        funext x
        have hpsi_eq : psiTan blk c x = psiTan blk c (Lconj x) := (psiTan_conjM blk mM x).symm
        dsimp only [Fv']
        rw [hpsi_eq, ← map_smul]
      rw [hpull]
      have hint_base : Integrable (fun z : TanIdx blk c → ℝ => (psiTan blk c z)⁻¹ • Fv (z, 0)) volume := by
        have heq : (fun z => (psiTan blk c z)⁻¹ • Fv (z, 0)) =
            fun z => unipEta (TanIdx blk c) 1 zero_lt_one z • v := by
          funext z; dsimp only [Fv]; unfold unipPhi
          rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hpsi_ne z), one_mul, ofReal_smul_eq]
        rw [heq]
        exact ((unipBump (TanIdx blk c) 1 zero_lt_one).integrable_normed).smul_const v
      let LconjInv : (TanIdx blk c → ℝ) →L[ℝ] (TanIdx blk c → ℝ) :=
        (conjM blk (⟨mM.1, mM.2.2⟩ : Msub blk)⁻¹).toContinuousLinearMap
      let eConj : (TanIdx blk c → ℝ) ≃ᵐ (TanIdx blk c → ℝ) :=
        { toFun := Lconj
          invFun := LconjInv
          left_inv := fun x => by
            have h := congrArg (fun L => L x) (conjM_mul blk ⟨mM.1, mM.2.2⟩ (⟨mM.1, mM.2.2⟩ : Msub blk)⁻¹)
            rw [mul_inv_cancel, conjM_one] at h
            exact h.symm
          right_inv := fun x => by
            have h := congrArg (fun L => L x) (conjM_mul blk (⟨mM.1, mM.2.2⟩ : Msub blk)⁻¹ ⟨mM.1, mM.2.2⟩)
            rw [inv_mul_cancel, conjM_one] at h
            exact h.symm
          measurable_toFun := Lconj.continuous.measurable
          measurable_invFun := LconjInv.continuous.measurable }
      have hmp_e : MeasurePreserving eConj volume volume := conjM_measurePreserving blk mM
      have hint_comp : Integrable (fun x : TanIdx blk c → ℝ => (psiTan blk c (Lconj x))⁻¹ • Fv (Lconj x, 0)) volume :=
        (hmp_e.integrable_comp_emb eConj.measurableEmbedding).mpr hint_base
      rw [ContinuousLinearMap.integral_comp_comm (σ.act ⟨mM.1, Msub_le_Psub blk mM.2.2⟩) hint_comp]
      congr 1
      change ∫ x : TanIdx blk c → ℝ, (psiTan blk c (eConj x))⁻¹ • Fv (eConj x, 0) = v
      rw [hmp_e.integral_comp' (g := fun z => (psiTan blk c z)⁻¹ • Fv (z, 0))]
      exact hint_v
    rw [hint_v, hint_mv] at hW_eq
    exact hW_eq.symm
  exact ⟨⟨Λ, hΛ_mem⟩, hΛ_eq⟩

noncomputable def openCellFiberMap {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) :
    ContWhittakerSpace blk σ →ₗ[ℂ] ContFiberWhittakerSpace blk σ where
  toFun W := (openCell_fiber_functional_exists hblk (toContWhittaker W)).choose
  map_add' W₁ W₂ := by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    let c := openCell blk
    let Fv : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun p =>
      unipPhi (psiTan blk c) 1 zero_lt_one p.1 • v
    have hFv_cd : ContDiff ℝ ∞ Fv :=
      ((contDiff_unipPhi (contDiff_psiTan blk c) 1 zero_lt_one).comp contDiff_fst).smul contDiff_const
    have hFv_supp : HasCompactSupport Fv :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall 0 1).prod isCompact_singleton) fun p hp =>
        ⟨tsupport_unipPhi_subset (psiTan blk c) 1 zero_lt_one
          (subset_tsupport (unipPhi (psiTan blk c) 1 zero_lt_one)
            (fun h0 => Function.mem_support.mp hp (by dsimp only [Fv]; rw [h0, zero_smul]))),
         Set.mem_singleton_iff.mpr (normIdx_openCell_eq_zero blk p.2)⟩
    have hpsi_ne : ∀ x, psiTan blk c x ≠ 0 := fun x h0 => by
      have := psiTan_norm blk c x; rw [h0, norm_zero] at this; norm_num at this
    have hint_v : ∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • Fv (x, 0) = v := by
      have heq : (fun x => (psiTan blk c x)⁻¹ • Fv (x, 0)) =
          fun x => unipEta (TanIdx blk c) 1 zero_lt_one x • v := by
        funext x; dsimp only [Fv]; unfold unipPhi
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hpsi_ne x), one_mul, ofReal_smul_eq]
      rw [heq]; exact (unipBump (TanIdx blk c) 1 zero_lt_one).integral_normed_smul volume v
    have h12 := (openCell_fiber_functional_exists hblk (toContWhittaker (W₁ + W₂))).choose_spec Fv hFv_cd hFv_supp
    have h1 := (openCell_fiber_functional_exists hblk (toContWhittaker W₁)).choose_spec Fv hFv_cd hFv_supp
    have h2 := (openCell_fiber_functional_exists hblk (toContWhittaker W₂)).choose_spec Fv hFv_cd hFv_supp
    rw [hint_v] at h12 h1 h2
    change (openCell_fiber_functional_exists hblk (toContWhittaker (W₁ + W₂))).choose.1 v =
      (openCell_fiber_functional_exists hblk (toContWhittaker W₁)).choose.1 v +
      (openCell_fiber_functional_exists hblk (toContWhittaker W₂)).choose.1 v
    rw [← h12, ← h1, ← h2]
    rfl
  map_smul' a W := by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro v
    let c := openCell blk
    let Fv : (TanIdx blk c → ℝ) × (NormIdx blk c → ℝ) → E := fun p =>
      unipPhi (psiTan blk c) 1 zero_lt_one p.1 • v
    have hFv_cd : ContDiff ℝ ∞ Fv :=
      ((contDiff_unipPhi (contDiff_psiTan blk c) 1 zero_lt_one).comp contDiff_fst).smul contDiff_const
    have hFv_supp : HasCompactSupport Fv :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall 0 1).prod isCompact_singleton) fun p hp =>
        ⟨tsupport_unipPhi_subset (psiTan blk c) 1 zero_lt_one
          (subset_tsupport (unipPhi (psiTan blk c) 1 zero_lt_one)
            (fun h0 => Function.mem_support.mp hp (by dsimp only [Fv]; rw [h0, zero_smul]))),
         Set.mem_singleton_iff.mpr (normIdx_openCell_eq_zero blk p.2)⟩
    have hpsi_ne : ∀ x, psiTan blk c x ≠ 0 := fun x h0 => by
      have := psiTan_norm blk c x; rw [h0, norm_zero] at this; norm_num at this
    have hint_v : ∫ x : TanIdx blk c → ℝ, (psiTan blk c x)⁻¹ • Fv (x, 0) = v := by
      have heq : (fun x => (psiTan blk c x)⁻¹ • Fv (x, 0)) =
          fun x => unipEta (TanIdx blk c) 1 zero_lt_one x • v := by
        funext x; dsimp only [Fv]; unfold unipPhi
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (hpsi_ne x), one_mul, ofReal_smul_eq]
      rw [heq]; exact (unipBump (TanIdx blk c) 1 zero_lt_one).integral_normed_smul volume v
    have ha := (openCell_fiber_functional_exists hblk (toContWhittaker (a • W))).choose_spec Fv hFv_cd hFv_supp
    have h1 := (openCell_fiber_functional_exists hblk (toContWhittaker W)).choose_spec Fv hFv_cd hFv_supp
    rw [hint_v] at ha h1
    change (openCell_fiber_functional_exists hblk (toContWhittaker (a • W))).choose.1 v =
      a * (openCell_fiber_functional_exists hblk (toContWhittaker W)).choose.1 v
    rw [← ha, ← h1]
    rfl

theorem openCellFiberMap_injective {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) :
    Function.Injective (openCellFiberMap hblk σ) := by
  rw [injective_iff_map_eq_zero]
  intro W hW0
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change (toContWhittaker W).toLinearMap f = 0
  refine vanish_of_vanish_on_openCell hblk (toContWhittaker W) (fun g hg => ?_) f
  rw [openCell_eq_chartOpen blk] at hg
  obtain ⟨hG_cd, hG_supp, hG_eq⟩ := pullbackChart_compactSupport hblk (openCell blk) g hg
  have hgeq : g = extChart blk σ (openCell blk)
      (fun q => g.1 ((oppGL blk (chartFwd blk (openCell blk) q)).1 * repW blk (openCell blk))) hG_cd hG_supp := by
    apply Subtype.ext; exact hG_eq.symm
  rw [hgeq]
  have hspec := (openCell_fiber_functional_exists hblk (toContWhittaker W)).choose_spec
    (fun q => g.1 ((oppGL blk (chartFwd blk (openCell blk) q)).1 * repW blk (openCell blk))) hG_cd hG_supp
  rw [hspec]
  have hzero : (openCell_fiber_functional_exists hblk (toContWhittaker W)).choose.1 = 0 :=
    congrArg Subtype.val hW0
  rw [hzero]
  rfl

theorem parabolic_whittaker_rank_le {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) :
    Module.rank ℂ (ContWhittakerSpace blk σ) ≤ Module.rank ℂ (ContFiberWhittakerSpace blk σ) :=
  LinearMap.rank_le_of_injective (openCellFiberMap hblk σ) (openCellFiberMap_injective hblk σ)

theorem parabolic_whittaker_finrank_le_one {blk : Fin n → Fin r} (hblk : Monotone blk) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E)
    (hfin : Module.rank ℂ (ContFiberWhittakerSpace blk σ) ≤ 1) :
    Module.rank ℂ (ContWhittakerSpace blk σ) ≤ 1 ∧ Module.finrank ℂ (ContWhittakerSpace blk σ) ≤ 1 := by
  have hr : Module.rank ℂ (ContWhittakerSpace blk σ) ≤ 1 :=
    (parabolic_whittaker_rank_le hblk σ).trans hfin
  refine ⟨hr, ?_⟩
  have h1 : (1 : Cardinal) < Cardinal.aleph0 := by norm_num
  have hle := Cardinal.toNat_le_toNat hr h1
  rwa [map_one] at hle

end ParabolicInduction

section ArchSpecializations

variable {n r : ℕ}

theorem rank_le_one_of_linearDependent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : ∀ x y : V, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0) :
    Module.rank ℂ V ≤ 1 := by
  by_cases h0 : ∀ v : V, v = 0
  · rw [rank_zero_iff_forall_zero.mpr h0]
    exact zero_le_one
  · push Not at h0
    obtain ⟨v₀, hv₀⟩ := h0
    have hle : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ {v₀} := by
      intro v _
      obtain ⟨a, b, hab, hlin⟩ := h v₀ v
      have hb : b ≠ 0 := by
        intro hb0
        subst hb0
        rw [zero_smul, add_zero] at hlin
        rcases hab with ha | h0'
        · exact hv₀ ((smul_eq_zero.mp hlin).resolve_left ha)
        · exact h0' rfl
      have hbv : b • v = (-a) • v₀ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hlin
      have hv_eq : v = (-(a / b)) • v₀ := by
        calc v = b⁻¹ • (b • v) := (inv_smul_smul₀ hb v).symm
          _ = b⁻¹ • ((-a) • v₀) := by rw [hbv]
          _ = (-(a / b)) • v₀ := by rw [smul_smul]; congr 1; ring
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc Module.rank ℂ V = Module.rank ℂ (⊤ : Submodule ℂ V) := (rank_top ℂ V).symm
      _ ≤ Module.rank ℂ (Submodule.span ℂ ({v₀} : Set V)) := Submodule.rank_mono hle
      _ ≤ 1 := (rank_span_le ({v₀} : Set V)).trans (by simp)

theorem linearDependent_of_rank_le_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hr : Module.rank ℂ V ≤ 1) (x y : V) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := by
  have hnot : ¬ LinearIndependent ℂ (![x, y] : Fin 2 → V) := by
    intro hli
    have h1 := hli.cardinal_lift_le_rank
    have h2 := Cardinal.lift_le.{0}.mpr hr
    have h3 := h1.trans h2
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_one] at h3
    norm_num at h3
  obtain ⟨g, hsum, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨g 0, g 1, ?_, ?_⟩
  · fin_cases i
    · exact Or.inl hgi
    · exact Or.inr hgi
  · simpa [Fin.sum_univ_two] using hsum

theorem rank_clm_complex_self : Module.rank ℂ (ℂ →L[ℂ] ℂ) = 1 := by
  let e : (ℂ →L[ℂ] ℂ) ≃ₗ[ℂ] ℂ :=
    { toFun := fun L => L 1
      map_add' := fun L₁ L₂ => rfl
      map_smul' := fun c L => rfl
      invFun := fun c => c • ContinuousLinearMap.id ℂ ℂ
      left_inv := fun L => by
        apply ContinuousLinearMap.ext
        intro z
        change L 1 * z = L z
        have h := L.map_smul z (1 : ℂ)
        simpa [smul_eq_mul, mul_comm] using h.symm
      right_inv := fun c => by simp }
  rw [e.rank_eq, Module.rank_self]

def realSgn (x : ℝ) : ℂ := if 0 < x then 1 else -1

theorem realSgn_one : realSgn 1 = 1 := by simp [realSgn]

theorem realSgn_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    realSgn (x * y) = realSgn x * realSgn y := by
  unfold realSgn
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
    simp [hxy, not_lt.mpr hx.le, not_lt.mpr hy.le]
  · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
    simp [not_lt.mpr hxy.le, not_lt.mpr hx.le, hy]
  · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
    simp [not_lt.mpr hxy.le, hx, not_lt.mpr hy.le]
  · have hxy : 0 < x * y := mul_pos hx hy
    simp [hxy, hx, hy]

theorem contDiffOn_abs_rpow (s : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ => |x| ^ s) {x : ℝ | x ≠ 0} := by
  intro x hx
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · have hev : (fun y : ℝ => |y| ^ s) =ᶠ[𝓝 x] fun y : ℝ => (-y) ^ s := by
      filter_upwards [isOpen_Iio.mem_nhds hxlt] with y hy
      rw [abs_of_neg hy]
    have hcd : ContDiffAt ℝ ∞ (fun y : ℝ => (-y) ^ s) x :=
      (Real.contDiffAt_rpow_const_of_ne (by linarith : -x ≠ 0)).comp x contDiff_neg.contDiffAt
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun y : ℝ => |y| ^ s) =ᶠ[𝓝 x] fun y : ℝ => y ^ s := by
      filter_upwards [isOpen_Ioi.mem_nhds hxgt] with y hy
      rw [abs_of_pos hy]
    have hcd : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ s) x :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt hxgt)
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

theorem contDiffOn_abs_rpow_complex (s : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ => ((|x| ^ s : ℝ) : ℂ)) {x : ℝ | x ≠ 0} :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_abs_rpow s)

theorem contDiffOn_realSgn : ContDiffOn ℝ ∞ realSgn {x : ℝ | x ≠ 0} := by
  intro x hx
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · have hev : realSgn =ᶠ[𝓝 x] fun _ : ℝ => (-1 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hxlt] with y hy
      simp [realSgn, not_lt.mpr (Set.mem_Iio.mp hy).le]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : realSgn =ᶠ[𝓝 x] fun _ : ℝ => (1 : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxgt] with y hy
      simp [realSgn, Set.mem_Ioi.mp hy]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

theorem borel_diag_ne_zero (p : Psub (borelBlk n)) (i : Fin n) :
    (p.1 : Matrix (Fin n) (Fin n) ℝ) i i ≠ 0 := by
  have hdet : (p.1 : Matrix (Fin n) (Fin n) ℝ).det =
      ∏ j : Fin n, (p.1 : Matrix (Fin n) (Fin n) ℝ) j j :=
    Matrix.det_of_isUpperTriangular p.2
  have hne : (p.1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp p.1.isUnit |>.ne_zero
  rw [hdet] at hne
  exact Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)

theorem borel_mul_diag (p₁ p₂ : Psub (borelBlk n)) (i : Fin n) :
    ((p₁ * p₂).1 : Matrix (Fin n) (Fin n) ℝ) i i =
      (p₁.1 : Matrix (Fin n) (Fin n) ℝ) i i * (p₂.1 : Matrix (Fin n) (Fin n) ℝ) i i := by
  rw [Subgroup.coe_mul, Units.val_mul]
  exact upper_mul_diag p₁.2 p₂.2 i

theorem borel_NP_diag (u : NPsub (borelBlk n)) (i : Fin n) :
    (u.1 : Matrix (Fin n) (Fin n) ℝ) i i = 1 := by
  simpa using u.2.2 i i rfl

def charFiberRep (blk : Fin n → Fin r) (χ : Psub blk →* ℂ)
    (hNP : ∀ u : NPsub blk, χ ⟨u.1, NPsub_le_Psub blk u.2⟩ = 1)
    (hcont : Continuous χ)
    (hsmooth : ∀ {s : Set (Automorphic.Arch.Mat n)} {p : Automorphic.Arch.Mat n → Psub blk},
      IsOpen s →
      (∀ i j : Fin n, ContDiffOn ℝ ∞ (fun M => ((p M).1 : Matrix (Fin n) (Fin n) ℝ) i j) s) →
      ContDiffOn ℝ ∞ (fun M => χ (p M)) s) :
    SmoothFiberRep blk ℂ where
  act p := χ p • ContinuousLinearMap.id ℂ ℂ
  act_one := by rw [χ.map_one, one_smul]
  act_mul p₁ p₂ := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_id', Pi.smul_apply, Function.comp_apply, id_eq,
      smul_eq_mul, χ.map_mul]
    ring
  act_NP u := by rw [hNP u, one_smul]
  act_smoothOn {s} {p} {v} hs hp hv := by
    change ContDiffOn ℝ ∞ (fun M => χ (p M) • v M) s
    exact (hsmooth hs hp).smul hv
  act_deriv_bound m {s} {p} hs hp K hK hKs := by
    let g : Automorphic.Arch.Mat n → ℂ := fun M => χ (p M)
    have hg : ContDiffOn ℝ ∞ g s := hsmooth hs hp
    have hbd_each : ∀ i : Fin (m + 1), ∃ B ≥ 0, ∀ M ∈ K,
        ‖iteratedFDerivWithin ℝ i.val g s M‖ ≤ B := fun i => by
      have hc := hg.continuousOn_iteratedFDerivWithin (m := i.val) (by simp) hs.uniqueDiffOn
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKs)
      exact ⟨max B 0, le_max_right _ _, fun M hM => (hB M hM).trans (le_max_left _ _)⟩
    choose B hB_nn hB_bd using hbd_each
    let Bsum : ℝ := ∑ i : Fin (m + 1), B i
    have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun i _ => hB_nn i
    refine ⟨(2 : ℝ) ^ m * Bsum, by positivity, fun v hv d hdm M hM => ?_⟩
    have hMs : M ∈ s := hKs hM
    change ‖iteratedFDeriv ℝ d (fun M' => g M' • v M') M‖ ≤ _
    rw [← iteratedFDerivWithin_of_isOpen d hs hMs]
    have hle := norm_iteratedFDerivWithin_smul_le hg hv hs.uniqueDiffOn hMs (n := d) (by simp)
    refine hle.trans ?_
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (d.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i g s M‖ *
          ‖iteratedFDerivWithin ℝ (d - i) v s M‖ ≤
        ((2 : ℝ) ^ m * Bsum) * ‖iteratedFDeriv ℝ (d - i) v M‖ := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have him : i ≤ m := hid.trans hdm
      rw [iteratedFDerivWithin_of_isOpen (d - i) hs hMs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hch : (d.choose i : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : d.choose i ≤ 2 ^ d := by
          rw [← Nat.sum_range_choose d]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        have h2 : 2 ^ d ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hdm
        exact_mod_cast h1.trans h2
      have hgi : ‖iteratedFDerivWithin ℝ i g s M‖ ≤ Bsum :=
        (hB_bd ⟨i, Nat.lt_succ_of_le him⟩ M hM).trans
          (Finset.single_le_sum (f := B) (fun j _ => hB_nn j) (Finset.mem_univ _))
      exact mul_le_mul hch hgi (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrefl : ∑ i ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ (d - i) v M‖ =
        ∑ j ∈ Finset.range (d + 1), ‖iteratedFDeriv ℝ j v M‖ :=
      (Finset.sum_congr rfl fun j _ =>
        (congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ (k - j) v M‖) (Nat.add_sub_cancel d 1)).symm).trans
        (Finset.sum_range_reflect (fun j => ‖iteratedFDeriv ℝ j v M‖) (d + 1))
    rw [hrefl]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hdm)) (fun _ _ _ => norm_nonneg _)
  act_continuous_orbit v := by
    change Continuous (fun p : Psub blk => χ p * v)
    exact hcont.mul continuous_const

theorem borel_fiber_rank_le_one (σ : SmoothFiberRep (borelBlk n) ℂ) :
    Module.rank ℂ (ContFiberWhittakerSpace (borelBlk n) σ) ≤ 1 :=
  (Submodule.rank_le _).trans_eq rank_clm_complex_self

theorem borel_principalSeries_whittaker_dim_le_one (σ : SmoothFiberRep (borelBlk n) ℂ) :
    Module.rank ℂ (ContWhittakerSpace (borelBlk n) σ) ≤ 1 ∧
      Module.finrank ℂ (ContWhittakerSpace (borelBlk n) σ) ≤ 1 :=
  parabolic_whittaker_finrank_le_one (monotone_borelBlk n) σ (borel_fiber_rank_le_one σ)

def borelChar (s : Fin n → ℝ) (e : Fin n → ℕ) : Psub (borelBlk n) →* ℂ where
  toFun p := ∏ i : Fin n,
    (((|(p.1 : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s i) : ℝ) : ℂ) *
      (realSgn ((p.1 : Matrix (Fin n) (Fin n) ℝ) i i)) ^ (e i))
  map_one' := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp [realSgn_one]
  map_mul' p₁ p₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [borel_mul_diag p₁ p₂ i, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Complex.ofReal_mul, realSgn_mul (borel_diag_ne_zero p₁ i) (borel_diag_ne_zero p₂ i),
      mul_pow]
    ring

def borelCharFiberRep (s : Fin n → ℝ) (e : Fin n → ℕ) : SmoothFiberRep (borelBlk n) ℂ :=
  charFiberRep (borelBlk n) (borelChar s e)
    (fun u => by
      change ∏ i : Fin n, _ = 1
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : (u.1 : Matrix (Fin n) (Fin n) ℝ) i i = 1 := borel_NP_diag u i
      simp [hi, realSgn_one])
    (by
      change Continuous (fun p : Psub (borelBlk n) => ∏ i : Fin n, _)
      refine continuous_finsetProd Finset.univ fun i _ => ?_
      have hdiag : Continuous (fun p : Psub (borelBlk n) => (p.1 : Matrix (Fin n) (Fin n) ℝ) i i) :=
        (Units.continuous_val.comp continuous_subtype_val).matrix_elem i i
      have h1 : Continuous (fun p : Psub (borelBlk n) =>
          ((|(p.1 : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s i) : ℝ) : ℂ)) :=
        (contDiffOn_abs_rpow_complex (s i)).continuousOn.comp_continuous hdiag
          (fun p => borel_diag_ne_zero p i)
      have h2 : Continuous (fun p : Psub (borelBlk n) =>
          (realSgn ((p.1 : Matrix (Fin n) (Fin n) ℝ) i i)) ^ (e i)) :=
        (contDiffOn_realSgn.continuousOn.comp_continuous hdiag
          (fun p => borel_diag_ne_zero p i)).pow (e i)
      exact h1.mul h2)
    (fun {U} {p} _ hp => by
      change ContDiffOn ℝ ∞ (fun M => ∏ i : Fin n, _) U
      refine contDiffOn_prod fun i _ => ?_
      have h1 : ContDiffOn ℝ ∞ (fun M =>
          ((|((p M).1 : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s i) : ℝ) : ℂ)) U :=
        (contDiffOn_abs_rpow_complex (s i)).comp (hp i i) (fun M _ => borel_diag_ne_zero (p M) i)
      have h2 : ContDiffOn ℝ ∞ (fun M =>
          (realSgn (((p M).1 : Matrix (Fin n) (Fin n) ℝ) i i)) ^ (e i)) U :=
        (contDiffOn_realSgn.comp (hp i i) (fun M _ => borel_diag_ne_zero (p M) i)).pow (e i)
      exact h1.mul h2)

end ArchSpecializations

section SelfDualCorollary

open UnitaryGKModule

variable {K 𝔤 M : Type*} [Group K] [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem exists_unique_orth_decomp (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (x : M) :
    ∃! u : M, u ∈ U ∧ x - u ∈ orth U := by
  let E : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : K => m.kAct k x)
  have : FiniteDimensional ℂ E := m.kFinite x
  have hEK : m.IsKSubmodule E := by
    intro k y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | mem y₀ hy₀ =>
      obtain ⟨k', rfl⟩ := hy₀
      rw [← m.kAct_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact E.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact E.smul_mem c ih
  have hxE : x ∈ E := Submodule.subset_span ⟨1, m.kAct_one x⟩
  obtain ⟨F, hEF, hF⟩ := m.exists_saturated_of_admissible hadm E hEK
  obtain ⟨u, hu, w, hw, hx_eq⟩ := m.saturated_inter_decomp hF hU.1 (hEF hxE)
  have hxw : x - u = w := by rw [hx_eq]; abel
  have hxuO : x - u ∈ orth U := by rw [hxw]; exact hw.2
  refine ⟨u, ⟨hu.2, hxuO⟩, fun u' ⟨hu'U, hu'O⟩ => ?_⟩
  have hdiffU : u' - u ∈ U := U.sub_mem hu'U hu.2
  have hdiffO : u' - u ∈ orth U := by
    have : u' - u = (x - u) - (x - u') := by abel
    rw [this]
    exact (orth U).sub_mem hxuO hu'O
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (mem_orth.mp hdiffO _ hdiffU))

noncomputable def orthProjGK (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) : M →ₗ[ℂ] M where
  toFun x := (exists_unique_orth_decomp m hadm U hU x).choose
  map_add' x y := by
    have hx := (exists_unique_orth_decomp m hadm U hU x).choose_spec.1
    have hy := (exists_unique_orth_decomp m hadm U hU y).choose_spec.1
    refine (exists_unique_orth_decomp m hadm U hU (x + y)).unique
      (exists_unique_orth_decomp m hadm U hU (x + y)).choose_spec.1 ⟨U.add_mem hx.1 hy.1, ?_⟩
    have : (x + y) - ((exists_unique_orth_decomp m hadm U hU x).choose +
        (exists_unique_orth_decomp m hadm U hU y).choose) =
        (x - (exists_unique_orth_decomp m hadm U hU x).choose) +
        (y - (exists_unique_orth_decomp m hadm U hU y).choose) := by abel
    rw [this]
    exact (orth U).add_mem hx.2 hy.2
  map_smul' c x := by
    have hx := (exists_unique_orth_decomp m hadm U hU x).choose_spec.1
    refine (exists_unique_orth_decomp m hadm U hU (c • x)).unique
      (exists_unique_orth_decomp m hadm U hU (c • x)).choose_spec.1 ⟨U.smul_mem c hx.1, ?_⟩
    change c • x - c • (exists_unique_orth_decomp m hadm U hU x).choose ∈ orth U
    rw [← smul_sub]
    exact (orth U).smul_mem c hx.2

theorem orthProjGK_mem (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (x : M) :
    orthProjGK m hadm U hU x ∈ U :=
  (exists_unique_orth_decomp m hadm U hU x).choose_spec.1.1

theorem orthProjGK_sub_mem_orth (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (x : M) :
    x - orthProjGK m hadm U hU x ∈ orth U :=
  (exists_unique_orth_decomp m hadm U hU x).choose_spec.1.2

theorem orthProjGK_eq_of_decomp (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) {x u : M} (huU : u ∈ U) (huO : x - u ∈ orth U) :
    orthProjGK m hadm U hU x = u :=
  (exists_unique_orth_decomp m hadm U hU x).unique
    (exists_unique_orth_decomp m hadm U hU x).choose_spec.1 ⟨huU, huO⟩

theorem orthProjGK_eq_self_of_mem (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) {u : M} (hu : u ∈ U) :
    orthProjGK m hadm U hU u = u :=
  orthProjGK_eq_of_decomp m hadm U hU hu (by rw [sub_self]; exact (orth U).zero_mem)

theorem orthProjGK_idempotent (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (x : M) :
    orthProjGK m hadm U hU (orthProjGK m hadm U hU x) = orthProjGK m hadm U hU x :=
  orthProjGK_eq_self_of_mem m hadm U hU (orthProjGK_mem m hadm U hU x)

theorem orthProjGK_selfAdjoint (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (x y : M) :
    ⟪orthProjGK m hadm U hU x, y⟫_ℂ = ⟪x, orthProjGK m hadm U hU y⟫_ℂ := by
  let P := orthProjGK m hadm U hU
  have hx : x = P x + (x - P x) := by abel
  have hy : y = P y + (y - P y) := by abel
  have h1 : ⟪P x, y - P y⟫_ℂ = 0 :=
    mem_orth.mp (orthProjGK_sub_mem_orth m hadm U hU y) (P x) (orthProjGK_mem m hadm U hU x)
  have h2 : ⟪x - P x, P y⟫_ℂ = 0 := by
    rw [← inner_conj_symm, mem_orth.mp (orthProjGK_sub_mem_orth m hadm U hU x) (P y)
      (orthProjGK_mem m hadm U hU y), map_zero]
  calc ⟪P x, y⟫_ℂ = ⟪P x, P y + (y - P y)⟫_ℂ := by rw [← hy]
    _ = ⟪P x, P y⟫_ℂ + ⟪P x, y - P y⟫_ℂ := inner_add_right _ _ _
    _ = ⟪P x, P y⟫_ℂ := by rw [h1, add_zero]
    _ = ⟪P x, P y⟫_ℂ + ⟪x - P x, P y⟫_ℂ := by rw [h2, add_zero]
    _ = ⟪P x + (x - P x), P y⟫_ℂ := (inner_add_left _ _ _).symm
    _ = ⟪x, P y⟫_ℂ := by rw [← hx]

theorem orthProjGK_kAct (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (k : K) (x : M) :
    orthProjGK m hadm U hU (m.kAct k x) = m.kAct k (orthProjGK m hadm U hU x) := by
  refine orthProjGK_eq_of_decomp m hadm U hU (hU.1 k _ (orthProjGK_mem m hadm U hU x)) ?_
  rw [← map_sub]
  exact (m.isKSubmodule_orth hU.1) k _ (orthProjGK_sub_mem_orth m hadm U hU x)

theorem orthProjGK_gAct (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (U : Submodule ℂ M) (hU : m.IsGKSubmodule U) (X : 𝔤) (x : M) :
    orthProjGK m hadm U hU (m.gAct X x) = m.gAct X (orthProjGK m hadm U hU x) := by
  refine orthProjGK_eq_of_decomp m hadm U hU (hU.2 X _ (orthProjGK_mem m hadm U hU x)) ?_
  rw [← map_sub]
  exact (m.isGKSubmodule_orth hU).2 X _ (orthProjGK_sub_mem_orth m hadm U hU x)

theorem orthProjGK_mem_of_saturated (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    {F U : Submodule ℂ M} (hF : m.IsSaturatedKSpace F) (hU : m.IsGKSubmodule U)
    {x : M} (hx : x ∈ F) : orthProjGK m hadm U hU x ∈ F := by
  obtain ⟨u, hu, w, hw, hx_eq⟩ := m.saturated_inter_decomp hF hU.1 hx
  have hxw : x - u = w := by rw [hx_eq]; abel
  have heq : orthProjGK m hadm U hU x = u :=
    orthProjGK_eq_of_decomp m hadm U hU hu.2 (by rw [hxw]; exact hw.2)
  rw [heq]
  exact hu.1

theorem unique_generic_irred_submodule (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (Whitt : Submodule ℂ (M →ₗ[ℂ] ℂ)) (hWhitt : Module.rank ℂ Whitt ≤ 1)
    (W : M →ₗ[ℂ] ℂ)
    {U₁ U₂ : Submodule ℂ M} (hU₁ : m.IsGKIrreducible U₁) (hU₂ : m.IsGKIrreducible U₂)
    (hW₁ : W.comp (orthProjGK m hadm U₁ hU₁.1) ∈ Whitt)
    (hW₂ : W.comp (orthProjGK m hadm U₂ hU₂.1) ∈ Whitt)
    (hne₁ : ∃ u₁ ∈ U₁, W u₁ ≠ 0) (hne₂ : ∃ u₂ ∈ U₂, W u₂ ≠ 0) :
    U₁ = U₂ := by
  by_contra hne
  let P₁ := orthProjGK m hadm U₁ hU₁.1
  let P₂ := orthProjGK m hadm U₂ hU₂.1
  have hinf : U₁ ⊓ U₂ = ⊥ := by
    rcases hU₁.2.2 (U₁ ⊓ U₂) (m.isGKSubmodule_inf hU₁.1 hU₂.1) inf_le_left with hbot | htop
    · exact hbot
    · have hle : U₁ ≤ U₂ := le_inf_iff.mp htop.ge |>.2
      rcases hU₂.2.2 U₁ hU₁.1 hle with hbot1 | heq12
      · exact absurd hbot1 hU₁.2.1
      · exact absurd heq12 hne
  obtain ⟨u₁, hu₁U, hWu₁⟩ := hne₁
  obtain ⟨u₂, hu₂U, hWu₂⟩ := hne₂
  obtain ⟨a, b, hab, hlin⟩ := linearDependent_of_rank_le_one hWhitt
    ⟨W.comp P₁, hW₁⟩ ⟨W.comp P₂, hW₂⟩
  have hlin_apply : ∀ x : M, a * W (P₁ x) + b * W (P₂ x) = 0 := fun x => by
    have := LinearMap.congr_fun (congrArg Subtype.val hlin) x
    simpa [smul_eq_mul] using this
  have hb : b ≠ 0 := by
    intro hb0
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb0)
    have h1 := hlin_apply u₁
    rw [hb0, zero_mul, add_zero, orthProjGK_eq_self_of_mem m hadm U₁ hU₁.1 hu₁U] at h1
    exact hWu₁ ((mul_eq_zero.mp h1).resolve_left ha)
  have ha : a ≠ 0 := by
    intro ha0
    have h2 := hlin_apply u₂
    rw [ha0, zero_mul, zero_add, orthProjGK_eq_self_of_mem m hadm U₂ hU₂.1 hu₂U] at h2
    exact hWu₂ ((mul_eq_zero.mp h2).resolve_left hb)
  have hWP₁P₂ : ∀ x : M, W (P₁ (P₂ x)) = W (P₁ x) := fun x => by
    have h1 := hlin_apply (P₂ x)
    rw [orthProjGK_idempotent m hadm U₂ hU₂.1 x] at h1
    have h2 := hlin_apply x
    have hsub : a * W (P₁ (P₂ x)) = a * W (P₁ x) := by linear_combination h1 - h2
    exact mul_left_cancel₀ ha hsub
  let E : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : K => m.kAct k u₁)
  have : FiniteDimensional ℂ E := m.kFinite u₁
  have hEK : m.IsKSubmodule E := by
    intro k y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | mem y₀ hy₀ =>
      obtain ⟨k', rfl⟩ := hy₀
      rw [← m.kAct_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact E.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact E.smul_mem c ih
  have hu₁E : u₁ ∈ E := Submodule.subset_span ⟨1, m.kAct_one u₁⟩
  obtain ⟨F, hEF, hF⟩ := m.exists_saturated_of_admissible hadm E hEK
  have : FiniteDimensional ℂ F := hF.2.1
  have : FiniteDimensional ℂ ↥(F ⊓ U₁) := Submodule.finiteDimensional_of_le inf_le_left
  have hu₁_ne : u₁ ≠ 0 := fun h0 => hWu₁ (by rw [h0, map_zero])
  have : Nontrivial ↥(F ⊓ U₁) := ⟨⟨⟨u₁, hEF hu₁E, hu₁U⟩, 0, fun h => hu₁_ne (congrArg Subtype.val h)⟩⟩
  let T : Module.End ℂ ↥(F ⊓ U₁) :=
    { toFun := fun x =>
        ⟨P₁ (P₂ x.1),
         orthProjGK_mem_of_saturated m hadm hF hU₁.1
           (orthProjGK_mem_of_saturated m hadm hF hU₂.1 x.2.1),
         orthProjGK_mem m hadm U₁ hU₁.1 _⟩
      map_add' := fun x y => by ext; simp [map_add]
      map_smul' := fun c x => by ext; simp [map_smul] }
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
  have hv₀_eq : P₁ (P₂ v₀.1) = μ • v₀.1 := by
    have hmem : v₀ ∈ LinearMap.ker (T - μ • 1) := by
      rw [← Module.End.eigenspace_def]
      exact hv₀.1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hmem
    exact congrArg Subtype.val hmem
  have hv₀_ne : v₀.1 ≠ 0 := fun h0 => hv₀.2 (Subtype.ext h0)
  let Kμ : Submodule ℂ M :=
    { carrier := {u | u ∈ U₁ ∧ P₁ (P₂ u) = μ • u}
      add_mem' := fun {x y} hx hy => ⟨U₁.add_mem hx.1 hy.1, by rw [map_add, map_add, hx.2, hy.2, smul_add]⟩
      zero_mem' := ⟨U₁.zero_mem, by simp⟩
      smul_mem' := fun c {x} hx => ⟨U₁.smul_mem c hx.1, by rw [map_smul, map_smul, hx.2, smul_comm]⟩ }
  have hKμ_le : Kμ ≤ U₁ := fun _ hx => hx.1
  have hKμ_GK : m.IsGKSubmodule Kμ := by
    refine ⟨fun k x hx => ⟨hU₁.1.1 k x hx.1, ?_⟩, fun X x hx => ⟨hU₁.1.2 X x hx.1, ?_⟩⟩
    · rw [orthProjGK_kAct m hadm U₂ hU₂.1, orthProjGK_kAct m hadm U₁ hU₁.1, hx.2, map_smul]
    · rw [orthProjGK_gAct m hadm U₂ hU₂.1, orthProjGK_gAct m hadm U₁ hU₁.1, hx.2, map_smul]
  have hKμ_ne : Kμ ≠ ⊥ := fun hbot => by
    have hv₀_mem : v₀.1 ∈ Kμ := ⟨v₀.2.2, hv₀_eq⟩
    rw [hbot, Submodule.mem_bot] at hv₀_mem
    exact hv₀_ne hv₀_mem
  have hKμ_eq : Kμ = U₁ := (hU₁.2.2 Kμ hKμ_GK hKμ_le).resolve_left hKμ_ne
  have hP₁P₂_all : ∀ u ∈ U₁, P₁ (P₂ u) = μ • u := fun u hu => by
    rw [← hKμ_eq] at hu
    exact hu.2
  have hμ1 : μ = 1 := by
    have h1 := hWP₁P₂ u₁
    rw [hP₁P₂_all u₁ hu₁U, map_smul, smul_eq_mul,
      orthProjGK_eq_self_of_mem m hadm U₁ hU₁.1 hu₁U] at h1
    exact mul_right_cancel₀ hWu₁ (by simpa using h1)
  have hv₀_fix : P₁ (P₂ v₀.1) = v₀.1 := by rw [hv₀_eq, hμ1, one_smul]
  have hinner1 : ⟪P₂ v₀.1, v₀.1⟫_ℂ = ⟪v₀.1, v₀.1⟫_ℂ := by
    calc ⟪P₂ v₀.1, v₀.1⟫_ℂ = ⟪P₂ v₀.1, P₁ v₀.1⟫_ℂ := by
          rw [orthProjGK_eq_self_of_mem m hadm U₁ hU₁.1 v₀.2.2]
      _ = ⟪P₁ (P₂ v₀.1), v₀.1⟫_ℂ := (orthProjGK_selfAdjoint m hadm U₁ hU₁.1 (P₂ v₀.1) v₀.1).symm
      _ = ⟪v₀.1, v₀.1⟫_ℂ := by rw [hv₀_fix]
  have hinner2 : ⟪v₀.1, P₂ v₀.1⟫_ℂ = ⟪v₀.1, v₀.1⟫_ℂ := by
    rw [← inner_conj_symm, hinner1, inner_conj_symm]
  have hinner3 : ⟪P₂ v₀.1, P₂ v₀.1⟫_ℂ = ⟪v₀.1, v₀.1⟫_ℂ := by
    rw [orthProjGK_selfAdjoint m hadm U₂ hU₂.1, orthProjGK_idempotent m hadm U₂ hU₂.1, hinner2]
  have hdiff0 : ⟪v₀.1 - P₂ v₀.1, v₀.1 - P₂ v₀.1⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner1, hinner2, hinner3]
    ring
  have hv₀_eq_P₂ : v₀.1 = P₂ v₀.1 := sub_eq_zero.mp (inner_self_eq_zero.mp hdiff0)
  have hv₀_in_inf : v₀.1 ∈ U₁ ⊓ U₂ := ⟨v₀.2.2, hv₀_eq_P₂ ▸ orthProjGK_mem m hadm U₂ hU₂.1 v₀.1⟩
  rw [hinf, Submodule.mem_bot] at hv₀_in_inf
  exact hv₀_ne hv₀_in_inf

structure AntiunitaryGKInvolution (m : UnitaryGKModule K 𝔤 M) where
  toFun : M → M
  map_add' : ∀ x y : M, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : ℂ) (x : M), toFun (c • x) = star c • toFun x
  involutive : ∀ x : M, toFun (toFun x) = x
  inner_map : ∀ x y : M, ⟪toFun x, toFun y⟫_ℂ = star ⟪x, y⟫_ℂ
  kAct_map : ∀ (k : K) (x : M), toFun (m.kAct k x) = m.kAct k (toFun x)
  gAct_map : ∀ (X : 𝔤) (x : M), toFun (m.gAct X x) = m.gAct X (toFun x)

theorem AntiunitaryGKInvolution.map_zero {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) : J.toFun 0 = 0 := by
  simpa using J.map_smul' 0 0

def AntiunitaryGKInvolution.mapSubmodule {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) (U : Submodule ℂ M) : Submodule ℂ M where
  carrier := {y | J.toFun y ∈ U}
  add_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, J.map_add']; exact U.add_mem hx hy
  zero_mem' := by rw [Set.mem_ofPred_eq, J.map_zero]; exact U.zero_mem
  smul_mem' c {x} hx := by rw [Set.mem_ofPred_eq, J.map_smul']; exact U.smul_mem (star c) hx

theorem AntiunitaryGKInvolution.mem_mapSubmodule {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) (U : Submodule ℂ M) (y : M) :
    y ∈ J.mapSubmodule U ↔ J.toFun y ∈ U := Iff.rfl

theorem AntiunitaryGKInvolution.map_mem_mapSubmodule {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) {U : Submodule ℂ M} {x : M} (hx : x ∈ U) :
    J.toFun x ∈ J.mapSubmodule U := by
  rw [J.mem_mapSubmodule, J.involutive]
  exact hx

theorem AntiunitaryGKInvolution.mapSubmodule_involutive {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) (U : Submodule ℂ M) :
    J.mapSubmodule (J.mapSubmodule U) = U := by
  ext x
  simp [J.mem_mapSubmodule, J.involutive]

theorem AntiunitaryGKInvolution.mapSubmodule_isGK {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) {U : Submodule ℂ M} (hU : m.IsGKSubmodule U) :
    m.IsGKSubmodule (J.mapSubmodule U) :=
  ⟨fun k x hx => by rw [J.mem_mapSubmodule, J.kAct_map]; exact hU.1 k _ hx,
   fun X x hx => by rw [J.mem_mapSubmodule, J.gAct_map]; exact hU.2 X _ hx⟩

theorem AntiunitaryGKInvolution.mapSubmodule_isGKIrreducible {m : UnitaryGKModule K 𝔤 M}
    (J : AntiunitaryGKInvolution m) {U : Submodule ℂ M} (hU : m.IsGKIrreducible U) :
    m.IsGKIrreducible (J.mapSubmodule U) := by
  refine ⟨J.mapSubmodule_isGK hU.1, ?_, fun A hAGK hAU => ?_⟩
  · intro hbot
    apply hU.2.1
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hJx : J.toFun x ∈ J.mapSubmodule U := J.map_mem_mapSubmodule hx
    rw [hbot, Submodule.mem_bot] at hJx
    have := congrArg J.toFun hJx
    rwa [J.involutive, J.map_zero] at this
  · have hJA_le : J.mapSubmodule A ≤ U := fun x hx => by
      have hJx := hAU hx
      rwa [J.mem_mapSubmodule, J.involutive] at hJx
    rcases hU.2.2 (J.mapSubmodule A) (J.mapSubmodule_isGK hAGK) hJA_le with hbot | htop
    · left
      rw [← J.mapSubmodule_involutive A, hbot, Submodule.eq_bot_iff]
      intro x hx
      rw [J.mem_mapSubmodule, Submodule.mem_bot] at hx
      have := congrArg J.toFun hx
      rwa [J.involutive, J.map_zero] at this
    · right
      rw [← J.mapSubmodule_involutive A, htop]

theorem selfDual_generic_summand_of_involution (m : UnitaryGKModule K 𝔤 M)
    (hadm : m.IsKAdmissible) (J : AntiunitaryGKInvolution m)
    (Whitt : Submodule ℂ (M →ₗ[ℂ] ℂ)) (hWhitt : Module.rank ℂ Whitt ≤ 1)
    (W : M →ₗ[ℂ] ℂ)
    {M₀ : Submodule ℂ M} (hM₀ : m.IsGKIrreducible M₀)
    (hW₀ : W.comp (orthProjGK m hadm M₀ hM₀.1) ∈ Whitt)
    (hWJ₀ : W.comp (orthProjGK m hadm (J.mapSubmodule M₀) (J.mapSubmodule_isGK hM₀.1)) ∈ Whitt)
    (hne₀ : ∃ u ∈ M₀, W u ≠ 0)
    (hneJ : ∃ v ∈ J.mapSubmodule M₀, W v ≠ 0) :
    J.mapSubmodule M₀ = M₀ :=
  (unique_generic_irred_submodule m hadm Whitt hWhitt W hM₀
    (J.mapSubmodule_isGKIrreducible hM₀) hW₀ hWJ₀ hne₀ hneJ).symm

end SelfDualCorollary

section SignAlignment

variable {n r : ℕ}

def sAltSign (i : Fin n) : ℝ := (-1 : ℝ) ^ i.val

theorem sAltSign_mul_self (i : Fin n) : sAltSign i * sAltSign i = 1 := by
  unfold sAltSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem sAltSign_eq_one_or_neg_one (i : Fin n) : sAltSign i = 1 ∨ sAltSign i = -1 := by
  unfold sAltSign
  exact neg_one_pow_eq_or ℝ i.val

def sAltMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal sAltSign

theorem sAltMat_mul_self (n : ℕ) : sAltMat n * sAltMat n = 1 := by
  unfold sAltMat
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [sAltSign_mul_self]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

def sAlt (n : ℕ) : GL (Fin n) ℝ where
  val := sAltMat n
  inv := sAltMat n
  val_inv := sAltMat_mul_self n
  inv_val := sAltMat_mul_self n

theorem sAlt_mul_self (n : ℕ) : sAlt n * sAlt n = 1 :=
  Units.ext (sAltMat_mul_self n)

theorem sAlt_inv (n : ℕ) : (sAlt n)⁻¹ = sAlt n := rfl

theorem sAlt_mem_Ksub (n : ℕ) : sAlt n ∈ Ksub n := by
  change (sAltMat n)ᵀ * sAltMat n = 1
  unfold sAltMat
  rw [Matrix.diagonal_transpose]
  exact sAltMat_mul_self n

def sAltK (n : ℕ) : Ksub n := ⟨sAlt n, sAlt_mem_Ksub n⟩

theorem sAlt_conj_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ((sAlt n : Matrix (Fin n) (Fin n) ℝ) * A * (sAlt n : Matrix (Fin n) (Fin n) ℝ)) i j =
      sAltSign i * A i j * sAltSign j := by
  change (Matrix.diagonal (sAltSign (n := n)) * A * Matrix.diagonal (sAltSign (n := n))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

def conjSAlt (n : ℕ) : Nsub n →* Nsub n where
  toFun u :=
    ⟨sAlt n * u.1 * sAlt n,
     ⟨fun i j hij => by
       rw [Units.val_mul, Units.val_mul, sAlt_conj_apply, u.2.1 hij, mul_zero, zero_mul],
      fun i => by
       rw [Units.val_mul, Units.val_mul, sAlt_conj_apply, u.2.2 i, mul_one, sAltSign_mul_self]⟩⟩
  map_one' := by apply Subtype.ext; simp [sAlt_mul_self]
  map_mul' a b := by
    apply Subtype.ext
    change sAlt n * (a.1 * b.1) * sAlt n = (sAlt n * a.1 * sAlt n) * (sAlt n * b.1 * sAlt n)
    calc sAlt n * (a.1 * b.1) * sAlt n
        = sAlt n * a.1 * 1 * b.1 * sAlt n := by group
      _ = sAlt n * a.1 * (sAlt n * sAlt n) * b.1 * sAlt n := by rw [sAlt_mul_self]
      _ = (sAlt n * a.1 * sAlt n) * (sAlt n * b.1 * sAlt n) := by group

theorem conjSAlt_involutive (n : ℕ) (u : Nsub n) : conjSAlt n (conjSAlt n u) = u := by
  apply Subtype.ext
  change sAlt n * (sAlt n * u.1 * sAlt n) * sAlt n = u.1
  calc sAlt n * (sAlt n * u.1 * sAlt n) * sAlt n
      = (sAlt n * sAlt n) * u.1 * (sAlt n * sAlt n) := by group
    _ = u.1 := by rw [sAlt_mul_self, one_mul, mul_one]

theorem superDiagSum_conjSAlt (n : ℕ) (u : Nsub n) :
    superDiagSum ((conjSAlt n u).1 : Matrix (Fin n) (Fin n) ℝ) =
      -superDiagSum (u.1 : Matrix (Fin n) (Fin n) ℝ) := by
  unfold superDiagSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let i₀ : Fin n := ⟨j.val, by omega⟩
  let i₁ : Fin n := ⟨j.val + 1, by omega⟩
  change ((sAlt n : Matrix (Fin n) (Fin n) ℝ) * (u.1 : Matrix (Fin n) (Fin n) ℝ) *
      (sAlt n : Matrix (Fin n) (Fin n) ℝ)) i₀ i₁ = -((u.1 : Matrix (Fin n) (Fin n) ℝ) i₀ i₁)
  rw [sAlt_conj_apply]
  have hsign : sAltSign i₀ * sAltSign i₁ = -1 := by
    unfold sAltSign
    change (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ (j.val + 1) = -1
    rw [pow_succ]
    have h1 : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := sAltSign_mul_self i₀
    linarith
  calc sAltSign i₀ * (u.1 : Matrix (Fin n) (Fin n) ℝ) i₀ i₁ * sAltSign i₁
      = (sAltSign i₀ * sAltSign i₁) * (u.1 : Matrix (Fin n) (Fin n) ℝ) i₀ i₁ := by ring
    _ = -((u.1 : Matrix (Fin n) (Fin n) ℝ) i₀ i₁) := by rw [hsign]; ring

def psiInfNeg (n : ℕ) : Nsub n →* ℂ where
  toFun u := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
    (superDiagSum (u.1 : Matrix (Fin n) (Fin n) ℝ) : ℂ))
  map_one' := by
    change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (superDiagSum (1 : Matrix (Fin n) (Fin n) ℝ) : ℂ)) = 1
    rw [superDiagSum_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  map_mul' a b := by
    change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (superDiagSum ((a.1 * b.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) : ℂ)) = _
    rw [superDiagSum_mul a.2 b.2, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem psiInf_conjSAlt (n : ℕ) (u : Nsub n) :
    psiInf n (conjSAlt n u) = psiInfNeg n u := by
  change Complex.exp (2 * Real.pi * Complex.I *
      (superDiagSum ((conjSAlt n u).1 : Matrix (Fin n) (Fin n) ℝ) : ℂ)) =
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (superDiagSum (u.1 : Matrix (Fin n) (Fin n) ℝ) : ℂ))
  rw [superDiagSum_conjSAlt, Complex.ofReal_neg]
  congr 1
  ring

theorem psiInfNeg_conjSAlt (n : ℕ) (u : Nsub n) :
    psiInfNeg n (conjSAlt n u) = psiInf n u := by
  rw [← psiInf_conjSAlt, conjSAlt_involutive]

theorem psiInfNeg_eq_psiR {m : ℕ} (u : Nsub (m + 1)) :
    psiInfNeg (m + 1) u =
      Selberg.Automorphic.Arch.psiR (-(2 * (Real.pi : ℂ) * Complex.I))
        (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      (superDiagSum (u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℂ)) =
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
      ∑ i : Fin m, (((u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.castSucc i.succ : ℝ) : ℂ))
  congr 2
  unfold superDiagSum
  rw [Complex.ofReal_sum]
  rfl

theorem psiInfNeg_eq_doubleSum (n : ℕ) (u : Nsub n) :
    psiInfNeg n u =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i : Fin n, ∑ j : Fin n,
          if j.val = i.val + 1 then ((u.1 : Matrix (Fin n) (Fin n) ℝ) i j : ℂ) else 0) := by
  cases n with
  | zero =>
    change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (superDiagSum _ : ℂ)) = _
    simp [superDiagSum]
  | succ m =>
    rw [psiInfNeg_eq_psiR]
    unfold Selberg.Automorphic.Arch.psiR
    congr 2
    symm
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (m + 1),
        (if j.val = (Fin.last m).val + 1 then
          ((u.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (Fin.last m) j : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : j.val ≠ m + 1 := by omega
      simp [hj]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i.succ]
    · simp
    · intro j _ hj
      have hne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i.succ) hi

theorem AdK_sAltK_skewBasis (p : SkewIdx n) :
    AdK (sAltK n) (skewBasis n p) = (sAltSign p.1.1 * sAltSign p.1.2) • skewBasis n p := by
  apply Subtype.ext
  ext i j
  change ((((sAlt n)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (skewBasis n p).1 *
      (sAlt n : Matrix (Fin n) (Fin n) ℝ)) i j =
    (sAltSign p.1.1 * sAltSign p.1.2) * (skewBasis n p).1 i j
  rw [sAlt_inv, sAlt_conj_apply]
  change sAltSign i * (Matrix.single p.1.1 p.1.2 (1 : ℝ) - Matrix.single p.1.2 p.1.1 (1 : ℝ)) i j *
      sAltSign j =
    (sAltSign p.1.1 * sAltSign p.1.2) *
      (Matrix.single p.1.1 p.1.2 (1 : ℝ) - Matrix.single p.1.2 p.1.1 (1 : ℝ)) i j
  simp only [Matrix.sub_apply, Matrix.single_apply]
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨rfl, rfl⟩; ring
  · rcases h1 with ⟨rfl, rfl⟩; ring
  · rcases h2 with ⟨rfl, rfl⟩; ring
  · ring

theorem lieK_skewBasis_rTrK_sAltK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : SkewIdx n) (f : Ksub n → E) :
    lieK (skewBasis n p) (rTrK (sAltK n) f) =
      ((sAltSign p.1.1 * sAltSign p.1.2 : ℝ) : ℂ) • rTrK (sAltK n) (lieK (skewBasis n p) f) := by
  funext k
  let ε : ℝ := sAltSign p.1.1 * sAltSign p.1.2
  have hε : ε = 1 ∨ ε = -1 := by
    rcases sAltSign_eq_one_or_neg_one p.1.1 with h1 | h1 <;>
    rcases sAltSign_eq_one_or_neg_one p.1.2 with h2 | h2
    · left; dsimp only [ε]; rw [h1, h2]; norm_num
    · right; dsimp only [ε]; rw [h1, h2]; norm_num
    · right; dsimp only [ε]; rw [h1, h2]; norm_num
    · left; dsimp only [ε]; rw [h1, h2]; norm_num
  have hcurve : (fun t : ℝ => rTrK (sAltK n) f (k * expK (t • skewBasis n p))) =
      fun t : ℝ => f ((k * sAltK n) * expK ((ε * t) • skewBasis n p)) := by
    funext t
    change f (k * expK (t • skewBasis n p) * sAltK n) = _
    rw [mul_expK_comm, AdK_sAltK_skewBasis, smul_smul, mul_comm t ε]
  change deriv (fun t : ℝ => rTrK (sAltK n) f (k * expK (t • skewBasis n p))) 0 =
    (ε : ℂ) • lieK (skewBasis n p) f (k * sAltK n)
  rw [hcurve]
  rcases hε with h1 | hm1
  · rw [h1]
    simp only [one_mul, Complex.ofReal_one, one_smul]
    rfl
  · rw [hm1]
    have hneg : (fun t : ℝ => f ((k * sAltK n) * expK ((-1 * t) • skewBasis n p))) =
        fun t : ℝ => (fun s : ℝ => f ((k * sAltK n) * expK (s • skewBasis n p))) (-t) := by
      funext t; simp
    rw [hneg, deriv_comp_neg (f := fun s : ℝ => f ((k * sAltK n) * expK (s • skewBasis n p))) (x := 0),
      neg_zero]
    change -lieK (skewBasis n p) f (k * sAltK n) = ((-1 : ℝ) : ℂ) • lieK (skewBasis n p) f (k * sAltK n)
    simp

theorem lieKw_basisWord_rTrK_sAltK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ {d : ℕ} (w : Fin d → SkewIdx n) (f : Ksub n → E),
      lieKw (basisWord w) (rTrK (sAltK n) f) =
        (∏ q : Fin d, ((sAltSign (w q).1.1 * sAltSign (w q).1.2 : ℝ) : ℂ)) •
          rTrK (sAltK n) (lieKw (basisWord w) f) := by
  intro d
  induction d with
  | zero =>
    intro w f
    simp [basisWord, lieKw_nil]
  | succ m ih =>
    intro w f
    have hbw : basisWord w = skewBasis n (w 0) :: basisWord (fun q : Fin m => w q.succ) := by
      unfold basisWord
      exact List.ofFn_succ
    rw [hbw, lieKw_cons, lieKw_cons, ih (fun q : Fin m => w q.succ) f,
      lieK_smul_fun, lieK_skewBasis_rTrK_sAltK, smul_smul, Fin.prod_univ_succ, mul_comm]

theorem cmNorm_rTrK_sAltK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (f : Ksub n → E) :
    cmNorm m (rTrK (sAltK n) f) = cmNorm m f := by
  unfold cmNorm
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ => ?_
  rw [lieKw_basisWord_rTrK_sAltK w f]
  have hnorm_prod : ‖∏ q : Fin d, ((sAltSign (w q).1.1 * sAltSign (w q).1.2 : ℝ) : ℂ)‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun q _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rcases sAltSign_eq_one_or_neg_one (w q).1.1 with h1 | h1 <;>
    rcases sAltSign_eq_one_or_neg_one (w q).1.2 with h2 | h2 <;>
    simp [h1, h2]
  have hpt : ∀ k : Ksub n,
      ‖((∏ q : Fin d, ((sAltSign (w q).1.1 * sAltSign (w q).1.2 : ℝ) : ℂ)) •
          rTrK (sAltK n) (lieKw (basisWord w) f)) k‖ =
        ‖lieKw (basisWord w) f (k * sAltK n)‖ := fun k => by
    rw [Pi.smul_apply, norm_smul, hnorm_prod, one_mul]
    rfl
  simp_rw [hpt]
  exact (Equiv.mulRight (sAltK n)).surjective.iSup_comp (fun k : Ksub n => ‖lieKw (basisWord w) f k‖)

theorem indRshift_one {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (f : IndSmooth blk σ) :
    indRshift (1 : GL (Fin n) ℝ) f = f := by
  apply Subtype.ext; funext g; exact congrArg f.1 (mul_one g)

theorem indRshift_mul {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (g₁ g₂ : GL (Fin n) ℝ) (f : IndSmooth blk σ) :
    indRshift g₁ (indRshift g₂ f) = indRshift (g₁ * g₂) f := by
  apply Subtype.ext; funext x; exact congrArg f.1 (mul_assoc x g₁ g₂)

theorem indRshift_sAlt_cmNorm {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (m : ℕ) (f : IndSmooth blk σ) :
    cmNorm m (fun k : Ksub n => (indRshift (sAlt n) f).1 k.1) =
      cmNorm m (fun k : Ksub n => f.1 k.1) :=
  cmNorm_rTrK_sAltK m (fun k : Ksub n => f.1 k.1)

structure ContWhittakerNeg (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) where
  toLinearMap : IndSmooth blk σ →ₗ[ℂ] ℂ
  order : ℕ
  bound : ∃ C ≥ 0, ∀ f : IndSmooth blk σ,
    ‖toLinearMap f‖ ≤ C * cmNorm order (fun k : Ksub n => f.1 k.1)
  equiv : ∀ (u : Nsub n) (f : IndSmooth blk σ),
    toLinearMap (indRshift u.1 f) = psiInfNeg n u * toLinearMap f

def ContWhittakerSpaceNeg (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) : Submodule ℂ (IndSmooth blk σ →ₗ[ℂ] ℂ) where
  carrier := {W |
    (∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : IndSmooth blk σ,
      ‖W f‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1)) ∧
    (∀ (u : Nsub n) (f : IndSmooth blk σ), W (indRshift u.1 f) = psiInfNeg n u * W f)}
  add_mem' {W₁ W₂} h₁ h₂ := by
    refine ⟨?_, fun u f => ?_⟩
    · obtain ⟨m₁, C₁, hC₁, hb₁⟩ := h₁.1
      obtain ⟨m₂, C₂, hC₂, hb₂⟩ := h₂.1
      refine ⟨max m₁ m₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun f => ?_⟩
      calc ‖(W₁ + W₂) f‖ = ‖W₁ f + W₂ f‖ := rfl
        _ ≤ ‖W₁ f‖ + ‖W₂ f‖ := norm_add_le _ _
        _ ≤ C₁ * cmNorm m₁ (fun k : Ksub n => f.1 k.1) +
            C₂ * cmNorm m₂ (fun k : Ksub n => f.1 k.1) := add_le_add (hb₁ f) (hb₂ f)
        _ ≤ C₁ * cmNorm (max m₁ m₂) (fun k : Ksub n => f.1 k.1) +
            C₂ * cmNorm (max m₁ m₂) (fun k : Ksub n => f.1 k.1) :=
          add_le_add (mul_le_mul_of_nonneg_left (cmNorm_mono (le_max_left m₁ m₂) _) hC₁)
            (mul_le_mul_of_nonneg_left (cmNorm_mono (le_max_right m₁ m₂) _) hC₂)
        _ = (C₁ + C₂) * cmNorm (max m₁ m₂) (fun k : Ksub n => f.1 k.1) := (add_mul _ _ _).symm
    · simp [h₁.2 u f, h₂.2 u f, mul_add]
  zero_mem' := ⟨⟨0, 0, le_rfl, fun _ => by simp⟩, fun _ _ => by simp⟩
  smul_mem' a {W} hW := by
    refine ⟨?_, fun u f => ?_⟩
    · obtain ⟨m, C, hC, hb⟩ := hW.1
      refine ⟨m, ‖a‖ * C, mul_nonneg (norm_nonneg a) hC, fun f => ?_⟩
      calc ‖(a • W) f‖ = ‖a‖ * ‖W f‖ := norm_smul a (W f)
        _ ≤ ‖a‖ * (C * cmNorm m (fun k : Ksub n => f.1 k.1)) :=
          mul_le_mul_of_nonneg_left (hb f) (norm_nonneg a)
        _ = (‖a‖ * C) * cmNorm m (fun k : Ksub n => f.1 k.1) := (mul_assoc _ _ _).symm
    · simp only [LinearMap.smul_apply, smul_eq_mul, hW.2 u f]; ring

def ContWhittakerNeg.toSpace {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (W : ContWhittakerNeg blk σ) : ContWhittakerSpaceNeg blk σ :=
  ⟨W.toLinearMap, ⟨W.order, W.bound⟩, W.equiv⟩

noncomputable def toContWhittakerNeg {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {σ : SmoothFiberRep blk E} (W : ContWhittakerSpaceNeg blk σ) : ContWhittakerNeg blk σ where
  toLinearMap := W.1
  order := W.2.1.choose
  bound := W.2.1.choose_spec
  equiv := W.2.2

def indRshiftLM {blk : Fin n → Fin r} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) (g : GL (Fin n) ℝ) :
    IndSmooth blk σ →ₗ[ℂ] IndSmooth blk σ where
  toFun := indRshift g
  map_add' _ _ := by apply Subtype.ext; funext _; rfl
  map_smul' _ _ := by apply Subtype.ext; funext _; rfl

def contWhittakerNegEquiv (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) :
    ContWhittakerSpaceNeg blk σ ≃ₗ[ℂ] ContWhittakerSpace blk σ where
  toFun W :=
    ⟨W.1.comp (indRshiftLM σ (sAlt n)),
     ⟨by
        obtain ⟨m, C, hC, hb⟩ := W.2.1
        refine ⟨m, C, hC, fun f => ?_⟩
        change ‖W.1 (indRshift (sAlt n) f)‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1)
        rw [← indRshift_sAlt_cmNorm m f]
        exact hb (indRshift (sAlt n) f),
      fun u f => by
        change W.1 (indRshift (sAlt n) (indRshift u.1 f)) = psiInf n u * W.1 (indRshift (sAlt n) f)
        have hcomm : indRshift (sAlt n) (indRshift u.1 f) =
            indRshift (conjSAlt n u).1 (indRshift (sAlt n) f) := by
          rw [indRshift_mul, indRshift_mul]
          congr 1
          change sAlt n * u.1 = (sAlt n * u.1 * sAlt n) * sAlt n
          calc sAlt n * u.1 = sAlt n * u.1 * 1 := (mul_one _).symm
            _ = sAlt n * u.1 * (sAlt n * sAlt n) := by rw [sAlt_mul_self]
            _ = (sAlt n * u.1 * sAlt n) * sAlt n := by group
        rw [hcomm, W.2.2 (conjSAlt n u) (indRshift (sAlt n) f), psiInfNeg_conjSAlt]⟩⟩
  map_add' W₁ W₂ := by apply Subtype.ext; ext f; rfl
  map_smul' a W := by apply Subtype.ext; ext f; rfl
  invFun W :=
    ⟨W.1.comp (indRshiftLM σ (sAlt n)),
     ⟨by
        obtain ⟨m, C, hC, hb⟩ := W.2.1
        refine ⟨m, C, hC, fun f => ?_⟩
        change ‖W.1 (indRshift (sAlt n) f)‖ ≤ C * cmNorm m (fun k : Ksub n => f.1 k.1)
        rw [← indRshift_sAlt_cmNorm m f]
        exact hb (indRshift (sAlt n) f),
      fun u f => by
        change W.1 (indRshift (sAlt n) (indRshift u.1 f)) = psiInfNeg n u * W.1 (indRshift (sAlt n) f)
        have hcomm : indRshift (sAlt n) (indRshift u.1 f) =
            indRshift (conjSAlt n u).1 (indRshift (sAlt n) f) := by
          rw [indRshift_mul, indRshift_mul]
          congr 1
          change sAlt n * u.1 = (sAlt n * u.1 * sAlt n) * sAlt n
          calc sAlt n * u.1 = sAlt n * u.1 * 1 := (mul_one _).symm
            _ = sAlt n * u.1 * (sAlt n * sAlt n) := by rw [sAlt_mul_self]
            _ = (sAlt n * u.1 * sAlt n) * sAlt n := by group
        rw [hcomm, W.2.2 (conjSAlt n u) (indRshift (sAlt n) f), psiInf_conjSAlt]⟩⟩
  left_inv W := by
    apply Subtype.ext; ext f
    change W.1 (indRshift (sAlt n) (indRshift (sAlt n) f)) = W.1 f
    rw [indRshift_mul, sAlt_mul_self, indRshift_one]
  right_inv W := by
    apply Subtype.ext; ext f
    change W.1 (indRshift (sAlt n) (indRshift (sAlt n) f)) = W.1 f
    rw [indRshift_mul, sAlt_mul_self, indRshift_one]

theorem contWhittakerSpaceNeg_rank_eq (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) :
    Module.rank ℂ (ContWhittakerSpaceNeg blk σ) = Module.rank ℂ (ContWhittakerSpace blk σ) :=
  (contWhittakerNegEquiv blk σ).rank_eq

theorem contWhittakerSpaceNeg_finrank_eq (blk : Fin n → Fin r) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (σ : SmoothFiberRep blk E) :
    Module.finrank ℂ (ContWhittakerSpaceNeg blk σ) = Module.finrank ℂ (ContWhittakerSpace blk σ) :=
  (contWhittakerNegEquiv blk σ).finrank_eq

end SignAlignment

end Selberg.Induction.ArchBruhat
