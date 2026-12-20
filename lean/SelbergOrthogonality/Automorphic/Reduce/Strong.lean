module

public import SelbergDefinitions.Automorphic.Reduce.Strong
public import SelbergOrthogonality.Automorphic.Reduce.Idele
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Set Matrix
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce

open Selberg

variable {n : ℕ}

theorem mem_Kf_iff {g : GL (Fin n) FiniteAdeles} :
    g ∈ Kf n ↔ ∀ i j, (g : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles ∧
      ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles := by
  constructor
  · intro h i j
    exact ⟨fun v => (h v).1 i j, fun v => (h v).2 i j⟩
  · intro h v
    exact ⟨fun i j => (h i j).1 v, fun i j => (h i j).2 v⟩

theorem isOpen_Kf : IsOpen (Kf n : Set (GL (Fin n) FiniteAdeles)) := by
  have : (Kf n : Set (GL (Fin n) FiniteAdeles)) = ⋂ i, ⋂ j,
      ((fun g : GL (Fin n) FiniteAdeles => (g : Matrix (Fin n) (Fin n) FiniteAdeles) i j) ⁻¹'
        intAdeles ∩
      (fun g : GL (Fin n) FiniteAdeles =>
        ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j) ⁻¹'
        intAdeles) := by
    ext g
    simp only [SetLike.mem_coe, mem_Kf_iff, mem_iInter, mem_inter_iff, mem_preimage]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine IsOpen.inter ?_ ?_
  · exact isOpen_intAdeles.preimage
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val (M := Matrix (Fin n) (Fin n) FiniteAdeles))))
  · exact isOpen_intAdeles.preimage
      ((continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) FiniteAdeles))))

def ratGL (n : ℕ) : GL (Fin n) ℚ →* GL (Fin n) FiniteAdeles :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles)

theorem mem_closure_ratGL {c : GL (Fin n) FiniteAdeles}
    (hc : c ∈ closure (Set.range (ratGL n))) :
    ∃ γ : GL (Fin n) ℚ, ∃ k ∈ Kf n, c = ratGL n γ * k := by
  have hopen : IsOpen ((fun x : GL (Fin n) FiniteAdeles => c⁻¹ * x) ⁻¹' (Kf n : Set _)) :=
    isOpen_Kf.preimage (continuous_const.mul continuous_id)
  obtain ⟨_, hx, γ, rfl⟩ := mem_closure_iff.mp hc _ hopen (by simp [one_mem])
  refine ⟨γ, (c⁻¹ * ratGL n γ)⁻¹, inv_mem hx, ?_⟩
  group

def transvUnit {R : Type*} [CommRing R] (i j : Fin n) (hij : i ≠ j) (a : R) :
    GL (Fin n) R where
  val := transvection i j a
  inv := transvection i j (-a)
  val_inv := by
    have h := transvection_mul_transvection_same (R := R) i j hij a (-a)
    rw [add_neg_cancel, transvection_zero] at h
    exact h
  inv_val := by
    have h := transvection_mul_transvection_same (R := R) i j hij (-a) a
    rw [neg_add_cancel, transvection_zero] at h
    exact h

abbrev transvGL (i j : Fin n) (hij : i ≠ j) (a : FiniteAdeles) : GL (Fin n) FiniteAdeles :=
  transvUnit i j hij a

theorem continuous_transvGL (i j : Fin n) (hij : i ≠ j) : Continuous (transvGL i j hij) := by
  rw [Units.continuous_iff]
  constructor
  · change Continuous fun a : FiniteAdeles =>
      (1 : Matrix (Fin n) (Fin n) FiniteAdeles) + single i j a
    refine continuous_const.add ?_
    refine continuous_pi fun k => continuous_pi fun l => ?_
    simp only [single_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  · change Continuous fun a : FiniteAdeles =>
      (1 : Matrix (Fin n) (Fin n) FiniteAdeles) + single i j (-a)
    refine continuous_const.add ?_
    refine continuous_pi fun k => continuous_pi fun l => ?_
    simp only [single_apply]
    split_ifs
    · exact continuous_neg
    · exact continuous_const

theorem transvGL_algebraMap (i j : Fin n) (hij : i ≠ j) (q : ℚ) :
    transvGL i j hij (algebraMap ℚ FiniteAdeles q) = ratGL n (transvUnit i j hij q) := by
  refine Units.ext ?_
  funext k l
  simp only [transvGL, transvUnit, ratGL, Matrix.GeneralLinearGroup.map_apply, transvection,
    Matrix.add_apply, single_apply, one_apply]
  split_ifs <;> simp_all

theorem transvGL_mem_closure (i j : Fin n) (hij : i ≠ j) (a : FiniteAdeles) :
    transvGL i j hij a ∈ closure (Set.range (ratGL n)) := by
  have hd := denseRange_algebraMap_finiteAdeles
  have h1 : transvGL i j hij a ∈ closure (transvGL i j hij '' Set.range (algebraMap ℚ FiniteAdeles)) :=
    map_mem_closure (continuous_transvGL i j hij) (hd a) (fun x hx => mem_image_of_mem _ hx)
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact ⟨_, (transvGL_algebraMap i j hij q).symm⟩

def diagGL {R : Type*} [CommRing R] (d : Fin n → Rˣ) : GL (Fin n) R where
  val := diagonal fun i => (d i : R)
  inv := diagonal fun i => ((d i)⁻¹ : Rˣ)
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

theorem diagGL_mul {R : Type*} [CommRing R] (d d' : Fin n → Rˣ) :
    diagGL d * diagGL d' = diagGL (d * d') := by
  refine Units.ext ?_
  simp [diagGL, diagonal_mul_diagonal]

theorem diagGL_one {R : Type*} [CommRing R] : diagGL (1 : Fin n → Rˣ) = 1 := by
  refine Units.ext ?_
  simp [diagGL]

theorem diagGL_inv {R : Type*} [CommRing R] (d : Fin n → Rˣ) : (diagGL d)⁻¹ = diagGL d⁻¹ := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, diagGL_mul, inv_mul_cancel, diagGL_one]

theorem exists_diagGL {R : Type*} [CommRing R] (g : GL (Fin n) R)
    (h : ∀ i j, i ≠ j → (g : Matrix (Fin n) (Fin n) R) i j = 0) : ∃ d : Fin n → Rˣ, g = diagGL d := by
  have hg : (g : Matrix (Fin n) (Fin n) R) = diagonal fun i => (g : Matrix (Fin n) (Fin n) R) i i := by
    funext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [h i j hij, hij]
  have h1 : ∀ i j, (g : Matrix (Fin n) (Fin n) R) i i *
      ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
    intro i j
    have := congrFun (congrFun g.mul_inv i) j
    rw [hg] at this
    simpa [diagonal_mul] using this
  have h2 : ∀ i, ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i i *
      (g : Matrix (Fin n) (Fin n) R) i i = 1 := by
    intro i
    rw [mul_comm]; simpa using h1 i i
  refine ⟨fun i => ⟨(g : Matrix (Fin n) (Fin n) R) i i,
    ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i i, by simpa using h1 i i, h2 i⟩, ?_⟩
  refine Units.ext ?_
  simpa [diagGL] using hg

def transvSet (n : ℕ) : Set (GL (Fin n) FiniteAdeles) :=
  {g | ∃ i j : Fin n, ∃ hij : i ≠ j, ∃ a, g = transvGL i j hij a}

def Tgrp (n : ℕ) : Subgroup (GL (Fin n) FiniteAdeles) := Subgroup.closure (transvSet n)

theorem diag_conj_transv (d : Fin n → FiniteAdelesˣ) (i j : Fin n) (hij : i ≠ j)
    (a : FiniteAdeles) :
    diagGL d * transvGL i j hij a * (diagGL d)⁻¹ =
      transvGL i j hij ((d i : FiniteAdeles) * a * ((d j)⁻¹ : FiniteAdelesˣ)) := by
  rw [diagGL_inv]
  refine Units.ext ?_
  funext k l
  simp only [diagGL, transvGL, transvUnit, Units.val_mul, transvection, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_apply, diagonal_mul, mul_diagonal, single_apply, Pi.inv_apply]
  by_cases hk : k = l
  · subst hk
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl; simp [hk]
      · simp [hk, hjl]
    · simp [hik, hk]

theorem diag_conj_mem_Tgrp (d : Fin n → FiniteAdelesˣ) {t : GL (Fin n) FiniteAdeles}
    (ht : t ∈ Tgrp n) : diagGL d * t * (diagGL d)⁻¹ ∈ Tgrp n := by
  induction ht using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, a, rfl⟩ := hx
    rw [diag_conj_transv]
    exact Subgroup.subset_closure ⟨i, j, hij, _, rfl⟩
  | one => simp
  | mul x y _ _ hx hy =>
    have : diagGL d * (x * y) * (diagGL d)⁻¹ =
        (diagGL d * x * (diagGL d)⁻¹) * (diagGL d * y * (diagGL d)⁻¹) := by group
    rw [this]; exact mul_mem hx hy
  | inv x _ hx =>
    have : diagGL d * x⁻¹ * (diagGL d)⁻¹ = (diagGL d * x * (diagGL d)⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hx

def Wgrp (n : ℕ) : Subgroup (GL (Fin n) FiniteAdeles) where
  carrier := {g | ∃ t ∈ Tgrp n, ∃ d : Fin n → FiniteAdelesˣ, g = t * diagGL d}
  one_mem' := ⟨1, one_mem _, 1, by rw [diagGL_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨t, ht, d, rfl⟩ ⟨t', ht', d', rfl⟩
    refine ⟨t * (diagGL d * t' * (diagGL d)⁻¹), mul_mem ht (diag_conj_mem_Tgrp d ht'), d * d', ?_⟩
    rw [← diagGL_mul]; group
  inv_mem' := by
    rintro _ ⟨t, ht, d, rfl⟩
    refine ⟨diagGL d⁻¹ * t⁻¹ * (diagGL d⁻¹)⁻¹, diag_conj_mem_Tgrp _ (inv_mem ht), d⁻¹, ?_⟩
    rw [← diagGL_inv]; group

theorem Tgrp_le_Wgrp : Tgrp n ≤ Wgrp n := fun t ht => ⟨t, ht, 1, by rw [diagGL_one, mul_one]⟩

theorem diagGL_mem_Wgrp (d : Fin n → FiniteAdelesˣ) : diagGL d ∈ Wgrp n :=
  ⟨1, one_mem _, d, by rw [one_mul]⟩

open Classical in
def singleAt (v : Place) (c : Loc v) : FiniteAdeles :=
  ⟨Function.update (fun w : Place => (0 : Loc w)) v c,
    (Set.finite_singleton v).eventually_cofinite_notMem.mono fun w hw => by
      rw [Function.update_of_ne hw]; exact zero_mem _⟩

theorem singleAt_self (v : Place) (c : Loc v) : singleAt v c v = c := by
  classical
  change Function.update (fun w : Place => (0 : Loc w)) v c v = c
  exact Function.update_self _ _ _

theorem singleAt_of_ne {v w : Place} (h : w ≠ v) (c : Loc v) : singleAt v c w = 0 := by
  classical
  change Function.update (fun w : Place => (0 : Loc w)) v c w = 0
  exact Function.update_of_ne h _ _

theorem loc_transvGL (i j : Fin n) (hij : i ≠ j) (a : FiniteAdeles) (w : Place) :
    loc w ((transvGL i j hij a : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) =
      transvection i j (a w) := by
  funext k l
  simp only [loc_apply, transvGL, transvUnit, transvection, Matrix.add_apply, single_apply, one_apply]
  split_ifs <;> rfl

theorem cutGL_singleton_of (v : Place) (x : GL (Fin n) FiniteAdeles)
    (h : ∀ w, w ≠ v → loc w (x : Matrix (Fin n) (Fin n) FiniteAdeles) = 1) : cutGL {v} x = x := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [loc_cutGL]
  by_cases hw : w = v
  · subst hw; simp
  · simp [hw, h w hw]

theorem det_loc_ne_zero (v : Place) (g : GL (Fin n) FiniteAdeles) :
    (loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles)).det ≠ 0 := by
  have h : loc v ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) *
      loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 := by
    rw [← loc_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, loc_one]
  exact (Matrix.isUnit_det_of_left_inverse h).ne_zero

theorem cutGL_singleton_mem_Wgrp (v : Place) (g : GL (Fin n) FiniteAdeles) :
    cutGL {v} g ∈ Wgrp n := by
  suffices H : ∀ M : Matrix (Fin n) (Fin n) (Loc v), M.det ≠ 0 →
      ∀ g : GL (Fin n) FiniteAdeles, loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles) = M →
        cutGL {v} g ∈ Wgrp n from H _ (det_loc_ne_zero v g) g rfl
  intro M hM
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ g : GL (Fin n) FiniteAdeles, loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles) = M →
      cutGL {v} g ∈ Wgrp n) M hM ?_ ?_ ?_
  · intro D _ g hg
    obtain ⟨d, hd⟩ := exists_diagGL (cutGL {v} g) fun i j hij => by
      refine FiniteAdeleRing.ext ℚ fun w => ?_
      have := congrFun (congrFun (loc_cutGL {v} g w) i) j
      rw [loc_apply] at this
      rw [this]
      by_cases hw : w ∈ ({v} : Set Place)
      · rw [ite_eq_left hw]
        rw [Set.mem_singleton_iff] at hw
        subst hw
        rw [hg, diagonal_apply_ne _ hij]; rfl
      · rw [ite_eq_right hw, one_apply_ne hij]; rfl
    rw [hd]; exact diagGL_mem_Wgrp d
  · intro t g hg
    have h1 : cutGL {v} g = cutGL {v} (transvGL t.i t.j t.hij (singleAt v t.c)) := by
      refine cutGL_singleton_eq v _ _ ?_
      rw [hg, loc_transvGL, singleAt_self]; rfl
    rw [h1, cutGL_singleton_of]
    · exact Tgrp_le_Wgrp (Subgroup.subset_closure ⟨t.i, t.j, t.hij, _, rfl⟩)
    · intro w hw
      rw [loc_transvGL, singleAt_of_ne hw, transvection_zero]
  · intro A B hA hB PA PB g hg
    set uA := ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA)).unit
    set uB := ((Matrix.isUnit_iff_isUnit_det B).mpr (Ne.isUnit hB)).unit
    have h1 : cutGL {v} g = cutGL {v} (liftGL v uA * liftGL v uB) := by
      refine cutGL_singleton_eq v _ _ ?_
      rw [hg, Units.val_mul, loc_mul, loc_liftGL_self, loc_liftGL_self]; rfl
    rw [h1, map_mul]
    exact mul_mem (PA _ (loc_liftGL_self v uA)) (PB _ (loc_liftGL_self v uB))

theorem cutGL_empty (g : GL (Fin n) FiniteAdeles) : cutGL ∅ g = 1 := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [loc_cutGL]; simp [loc_one]

theorem cutGL_insert (v : Place) (S : Set Place) (hv : v ∉ S) (g : GL (Fin n) FiniteAdeles) :
    cutGL (insert v S) g = cutGL {v} g * cutGL S g := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [Units.val_mul, loc_mul, loc_cutGL, loc_cutGL, loc_cutGL]
  by_cases hw : w = v
  · subst hw; simp [hv]
  · rw [ite_eq_right (show w ∉ ({v} : Set Place) from hw), one_mul]
    by_cases hS : w ∈ S
    · rw [ite_eq_left (Set.mem_insert_of_mem _ hS), ite_eq_left hS]
    · rw [ite_eq_right (by simp [hw, hS]), ite_eq_right hS]

theorem cutGL_finset_mem_Wgrp (S : Finset Place) (g : GL (Fin n) FiniteAdeles) :
    cutGL (S : Set Place) g ∈ Wgrp n := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty, cutGL_empty]; exact one_mem _
  | insert v S hvS ih =>
    rw [Finset.coe_insert, cutGL_insert v _ (by simpa using hvS)]
    exact mul_mem (cutGL_singleton_mem_Wgrp v g) ih

theorem Tgrp_le_closure : (Tgrp n : Set (GL (Fin n) FiniteAdeles)) ⊆
    ((ratGL n).range.topologicalClosure : Set (GL (Fin n) FiniteAdeles)) := by
  have : Tgrp n ≤ (ratGL n).range.topologicalClosure := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, j, hij, a, rfl⟩
    have h := transvGL_mem_closure i j hij a
    rwa [← MonoidHom.coe_range] at h
  exact this

theorem mem_closure_of_mem_topologicalClosure {c : GL (Fin n) FiniteAdeles}
    (hc : c ∈ (ratGL n).range.topologicalClosure) :
    ∃ γ : GL (Fin n) ℚ, ∃ k ∈ Kf n, c = ratGL n γ * k := by
  refine mem_closure_ratGL ?_
  rw [← MonoidHom.coe_range]
  exact hc

theorem cutGL_compl_mem_Kf (g : GL (Fin n) FiniteAdeles) (S : Set Place)
    (hS : ∀ v, v ∉ S → IsIntMat (loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
      IsIntMat (loc v ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles))) :
    cutGL Sᶜ g ∈ Kf n := by
  intro v
  rw [← map_inv, loc_cutGL, loc_cutGL]
  by_cases hv : v ∈ Sᶜ
  · rw [ite_eq_left hv, ite_eq_left hv]; exact hS v hv
  · rw [ite_eq_right hv, ite_eq_right hv]; exact ⟨isIntMat_one v, isIntMat_one v⟩

theorem strong_approximation (g : GL (Fin n) FiniteAdeles) :
    ∃ γ : GL (Fin n) ℚ, ∃ k ∈ Kf n, g = ratGL n γ * k := by
  have hev : ∀ᶠ v in cofinite, IsIntMat (loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
      IsIntMat (loc v ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) :=
    (eventually_isIntMat_loc _).and (eventually_isIntMat_loc _)
  have hfin := Filter.eventually_cofinite.mp hev
  set S := hfin.toFinset
  have hk0 : cutGL (S : Set Place)ᶜ g ∈ Kf n := by
    refine cutGL_compl_mem_Kf g _ fun v hv => ?_
    by_contra h
    exact hv (by simpa [S] using h)
  obtain ⟨t, ht, d, htd⟩ := cutGL_finset_mem_Wgrp S g
  have hdec : ∀ i, ∃ q : ℚ, q ≠ 0 ∧ ∃ u : FiniteAdeles, (∀ v : Place, Valued.v (u v) = 1) ∧
      (d i : FiniteAdeles) = algebraMap ℚ FiniteAdeles q * u :=
    fun i => exists_rat_mul_intUnit (d i).isUnit
  choose q hq u hu hdu using hdec
  have huU : ∀ i, IsUnit (u i) := by
    intro i
    have : u i = algebraMap ℚ FiniteAdeles (q i)⁻¹ * d i := by
      rw [hdu i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hq i), map_one, one_mul]
    rw [this]
    exact ((Ne.isUnit (inv_ne_zero (hq i))).map _).mul (d i).isUnit
  set uU : Fin n → FiniteAdelesˣ := fun i => (huU i).unit
  set qU : Fin n → ℚˣ := fun i => Units.mk0 (q i) (hq i)
  have hdiag : diagGL d = ratGL n (diagGL qU) * diagGL uU := by
    refine Units.ext ?_
    simp only [diagGL, ratGL, Units.val_mul]
    simp [uU, qU, hdu]
  have huK : diagGL uU ∈ Kf n := by
    intro v
    rw [diagGL_inv]
    constructor
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [loc_apply, diagGL, diagonal_apply_eq]
        rw [mem_adicCompletionIntegers]
        exact (hu i v).le
      · simp only [loc_apply, diagGL, diagonal_apply_ne _ hij]; exact zero_mem _
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [loc_apply, diagGL, diagonal_apply_eq]
        rw [mem_adicCompletionIntegers]
        have h1 : ((uU i)⁻¹ : FiniteAdelesˣ) * (u i) = 1 := by
          simp [uU]
        have h2 := congrArg (fun x : FiniteAdeles => Valued.v (x v)) h1
        simp only [finiteAdeles_mul_apply, Valuation.map_mul, hu i v, mul_one] at h2
        rw [Pi.inv_apply]
        exact (h2.trans (Valuation.map_one _)).le
      · simp only [loc_apply, diagGL, diagonal_apply_ne _ hij]; exact zero_mem _
  have htc : t * ratGL n (diagGL qU) ∈ (ratGL n).range.topologicalClosure :=
    mul_mem (Tgrp_le_closure ht)
      ((ratGL n).range.le_topologicalClosure ⟨_, rfl⟩)
  obtain ⟨γ, κ, hκ, hγ⟩ := mem_closure_of_mem_topologicalClosure htc
  refine ⟨γ, κ * diagGL uU * cutGL (S : Set Place)ᶜ g, mul_mem (mul_mem hκ huK) hk0, ?_⟩
  calc g = cutGL (S : Set Place) g * cutGL (S : Set Place)ᶜ g := (cutGL_mul_cutGL_compl _ g).symm
    _ = t * ratGL n (diagGL qU) * diagGL uU * cutGL (S : Set Place)ᶜ g := by
        rw [htd, hdiag]; group
    _ = _ := by rw [hγ]; group

end Selberg.Automorphic.Reduce
