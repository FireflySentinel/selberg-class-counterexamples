module

public import SelbergOrthogonality.Automorphic.HC.RealJ
public import SelbergOrthogonality.Automorphic.HC.PolyInj
public import Mathlib.Algebra.FreeAlgebra

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped ContDiff

namespace Selberg.Automorphic.HC

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

abbrev FA (n : ℕ) := FreeAlgebra ℚ (Fin n × Fin n)

def rP (n : ℕ) : FA n →ₐ[ℚ] Module.End ℚ (Pol n) := FreeAlgebra.lift ℚ fun p => Lop p.1 p.2

def rS (n a : ℕ) : FA n →ₐ[ℚ] Module.End ℂ (SS n a) := FreeAlgebra.lift ℚ fun p => Dop a p.1 p.2

theorem rP_ι (p : Fin n × Fin n) : rP n (FreeAlgebra.ι ℚ p) = Lop p.1 p.2 :=
  FreeAlgebra.lift_ι_apply _ _

theorem rS_ι (a : ℕ) (p : Fin n × Fin n) : rS n a (FreeAlgebra.ι ℚ p) = Dop a p.1 p.2 :=
  FreeAlgebra.lift_ι_apply _ _

def opL (i j : Fin n) : Op n := ∑ k, Finsupp.single [(k, j)] (X (k, i))

theorem actP_sum {ι : Type*} (s : Finset ι) (O : ι → Op n) (p : Pol n) :
    actP (∑ k ∈ s, O k) p = ∑ k ∈ s, actP (O k) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [actP_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, actP_add, ih]

theorem act_sum {ι : Type*} (s : Finset ι) (O : ι → Op n) (F : Mat n → ℂ) (y : Mat n) :
    act (∑ k ∈ s, O k) F y = ∑ k ∈ s, act (O k) F y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, act_add, ih]

theorem actP_opL (i j : Fin n) (p : Pol n) : actP (opL i j) p = Lop i j p := by
  rw [opL, actP_sum, Lop_apply]
  simp [actP_single, pdW_cons, pdW_nil]

theorem act_opL (i j : Fin n) (F : Mat n → ℂ) (y : Mat n) :
    act (opL i j) F y = ∑ k, (y k i : ℂ) * fderiv ℝ F y (bv (k, j)) := by
  rw [opL, act_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_single, dW_cons, dW_nil]
  simp [ev, crd_apply]

theorem realFun_add' (φ ψ : Fn n) (h : GL (Fin n) FiniteAdeles) (y : Mat n) :
    realFun (φ + ψ) h y = realFun φ h y + realFun ψ h y := by
  unfold realFun
  split_ifs <;> simp

theorem realFun_smul' (c : ℂ) (φ : Fn n) (h : GL (Fin n) FiniteAdeles) (y : Mat n) :
    realFun (c • φ) h y = c * realFun φ h y := by
  unfold realFun
  split_ifs <;> simp

theorem realFun_Dop (a : ℕ) (i j : Fin n) (φ : SS n a) (h : GL (Fin n) FiniteAdeles) {y : Mat n}
    (hy : y ∈ unitSet n) :
    realFun (Dop a i j φ : Fn n) h y = ∑ k, (y k i : ℂ) * fderiv ℝ (realFun φ h) y (bv (k, j)) := by
  have hy' : IsUnit (Matrix.of y) := hy
  have e1 : realFun (Dop a i j φ : Fn n) h y = (Dop a i j φ : Fn n) (hy'.unit, h) := by
    unfold realFun
    rw [dite_eq_left hy']
  rw [e1, Dop_apply, φ.2.1.lieDeriv_eq]
  have e2 : toPi ((hy'.unit : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = y := by
    rw [IsUnit.unit_spec]; rfl
  have e3 : toPi (((hy'.unit : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Matrix.single i j (1 : ℝ)) =
      ∑ k, y k i • bv (k, j) := by
    rw [IsUnit.unit_spec]
    ext k' l
    by_cases hl : l = j
    · subst hl
      simp [toPi, bv, Finset.sum_apply]
    · simp [toPi, bv, Finset.sum_apply, hl]
  simp only [e2, e3, map_sum, map_smul, Complex.real_smul]

theorem op_exists (a : ℕ) (x : FA n) : ∃ O : Op n, (∀ p, rP n x p = actP O p) ∧
    ∀ (φ : SS n a) (h : GL (Fin n) FiniteAdeles), ∀ y ∈ unitSet n,
      realFun (rS n a x φ : Fn n) h y = act O (realFun φ h) y := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨Finsupp.single [] (C r), fun p => ?_, fun φ h y _ => ?_⟩
    · rw [actP_single, pdW_nil, AlgHom.commutes, Module.algebraMap_end_apply, smul_eq_C_mul]
    · rw [act_single, dW_nil, AlgHom.commutes, Module.algebraMap_end_apply,
        Submodule.coe_smul_of_tower]
      rw [show (r • (φ : Fn n)) = (r : ℂ) • (φ : Fn n) from by
        funext g; simp [Rat.smul_def, Rat.cast_def]]
      rw [realFun_smul']
      simp [ev]
  | grade1 p =>
    refine ⟨opL p.1 p.2, fun q => ?_, fun φ h y hy => ?_⟩
    · rw [rP_ι, actP_opL]
    · rw [rS_ι, act_opL, realFun_Dop a _ _ φ h hy]
  | mul x z hx hz =>
    obtain ⟨O1, h1, s1⟩ := hx
    obtain ⟨O2, h2, s2⟩ := hz
    refine ⟨comp O1 O2, fun p => ?_, fun φ h y hy => ?_⟩
    · rw [map_mul, Module.End.mul_apply, h2, h1, actP_comp]
    · rw [map_mul, Module.End.mul_apply, s1 _ h y hy,
        act_congr isOpen_unitSet (s2 φ h) O1 y hy,
        act_comp isOpen_unitSet ((realSmooth_iff.mp φ.2.1) h) O1 O2 y hy]
  | add x z hx hz =>
    obtain ⟨O1, h1, s1⟩ := hx
    obtain ⟨O2, h2, s2⟩ := hz
    refine ⟨O1 + O2, fun p => ?_, fun φ h y hy => ?_⟩
    · rw [map_add, LinearMap.add_apply, h1, h2, actP_add]
    · rw [map_add, LinearMap.add_apply, Submodule.coe_add, realFun_add', s1 φ h y hy,
        s2 φ h y hy, act_add]

theorem transfer (a : ℕ) {x : FA n} (hx : rP n x = 0) : rS n a x = 0 := by
  obtain ⟨O, hP, hS⟩ := op_exists a x
  have hO : ∀ p, actP O p = 0 := fun p => by rw [← hP, hx, LinearMap.zero_apply]
  refine LinearMap.ext fun φ => Subtype.ext (funext fun g => ?_)
  have h1 := hS φ g.2 (toPi g.1) (toPi_mem g.1)
  rw [act_eq_zero isOpen_unitSet ((realSmooth_iff.mp φ.2.1) g.2) O hO _ (toPi_mem g.1),
    realFun_toPi] at h1
  exact h1

theorem glRel_Dop (a : ℕ) : GlRel (Dop (n := n) a) := by
  intro i j k l
  set x : FA n := FreeAlgebra.ι ℚ (i, j) * FreeAlgebra.ι ℚ (k, l) -
    FreeAlgebra.ι ℚ (k, l) * FreeAlgebra.ι ℚ (i, j) -
    ((if j = k then FreeAlgebra.ι ℚ (i, l) else 0) - (if l = i then FreeAlgebra.ι ℚ (k, j) else 0))
  have hP : rP n x = 0 := by
    have h := glRel_Lop (n := n) i j k l
    simp only [x, map_sub, map_mul, rP_ι]
    rw [h]
    split_ifs <;> simp [rP_ι]
  have hS := transfer a hP
  simp only [x, map_sub, map_mul, rS_ι] at hS
  rw [sub_eq_zero] at hS
  rw [hS]
  split_ifs <;> simp [rS_ι]

theorem gelfand_S (a : ℕ) {m : ℕ} {σ : Fin m → Fin n} (hσ : StrictMono σ) (c : ℕ) {J : ℕ}
    (hJ : m < J) :
    newt m (gtr (shiftE (fun i j => Dop (n := n) a (σ i) (σ j)) (c : Module.End ℂ (SS n a))) univ) J
      = 0 := by
  set x : FA n := newt m (gtr (shiftE (fun i j => FreeAlgebra.ι ℚ (σ i, σ j)) (c : FA n)) univ) J
  have key : ∀ {R : Type} [Ring R] [Algebra ℚ R] (f : FA n →ₐ[ℚ] R),
      f x = newt m (gtr (shiftE (fun i j => f (FreeAlgebra.ι ℚ (σ i, σ j))) (c : R)) univ) J := by
    intro R _ _ f
    rw [map_newt]
    congr 1
    funext r
    rw [show f (gtr _ univ r) = f.toRingHom (gtr _ univ r) from rfl, map_gtr, map_shiftE]
    simp
  have hP : rP n x = 0 := by
    rw [key (rP n)]
    simp only [rP_ι]
    exact gelfand_poly hσ c hJ
  have hS := transfer a hP
  have h2 := key (R := Module.End ℂ (SS n a)) (rS n a)
  simp only [rS_ι] at h2
  rw [← h2]
  exact hS

end Selberg.Automorphic.HC
