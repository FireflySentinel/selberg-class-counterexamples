module

public import SelbergDefinitions.Automorphic.Reduce.Local
public import SelbergOrthogonality.Automorphic.Reduce.Dense

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Set
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce

open Selberg

variable {n : ℕ}

@[simp] theorem evalAt_apply (v : Place) (x : FiniteAdeles) : evalAt v x = x v := rfl

theorem loc_apply (v : Place) (A : Matrix (Fin n) (Fin n) FiniteAdeles) (i j : Fin n) :
    loc v A i j = A i j v := rfl

theorem loc_mul (v : Place) (A B : Matrix (Fin n) (Fin n) FiniteAdeles) :
    loc v (A * B) = loc v A * loc v B := Matrix.map_mul

theorem loc_one (v : Place) : loc v (1 : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem matrix_ext_loc {A B : Matrix (Fin n) (Fin n) FiniteAdeles} (h : ∀ v, loc v A = loc v B) :
    A = B := by
  funext i j
  exact FiniteAdeleRing.ext ℚ fun v => congrFun (congrFun (h v) i) j

theorem localComponent_eq_loc (v : Place) (g : GL (Fin n) FiniteAdeles) :
    localComponent v g = loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles) := rfl

theorem isIntMat_one (v : Place) : IsIntMat (1 : Matrix (Fin n) (Fin n) (Loc v)) := by
  intro i j
  by_cases h : i = j
  · subst h; simp [one_mem]
  · simp [Matrix.one_apply_ne h, zero_mem]

theorem eventually_isIntMat_loc (A : Matrix (Fin n) (Fin n) FiniteAdeles) :
    ∀ᶠ v in cofinite, IsIntMat (loc v A) := by
  have h : ∀ i j, ∀ᶠ v in cofinite, (A i j) v ∈ v.adicCompletionIntegers ℚ :=
    fun i j => (A i j).2
  simp only [IsIntMat, loc_apply]
  rw [eventually_all]
  intro i
  rw [eventually_all]
  exact h i

open Classical in
def cutMat (S : Set Place) (A : Matrix (Fin n) (Fin n) FiniteAdeles) :
    Matrix (Fin n) (Fin n) FiniteAdeles :=
  ofLocal (fun v => if v ∈ S then loc v A else 1)
    ((eventually_isIntMat_loc A).mono fun v hv => by
      split_ifs
      · exact hv
      · exact isIntMat_one v)

open Classical in
theorem loc_cutMat (S : Set Place) (A : Matrix (Fin n) (Fin n) FiniteAdeles) (v : Place) :
    loc v (cutMat S A) = if v ∈ S then loc v A else 1 := rfl

def cutHom (S : Set Place) : Matrix (Fin n) (Fin n) FiniteAdeles →* Matrix (Fin n) (Fin n) FiniteAdeles where
  toFun := cutMat S
  map_one' := matrix_ext_loc fun v => by
    rw [loc_cutMat, loc_one]; split_ifs <;> rfl
  map_mul' A B := matrix_ext_loc fun v => by
    rw [loc_mul, loc_cutMat, loc_cutMat, loc_cutMat, loc_mul]
    split_ifs <;> simp

def cutGL (S : Set Place) : GL (Fin n) FiniteAdeles →* GL (Fin n) FiniteAdeles :=
  Units.map (cutHom S)

open Classical in
theorem loc_cutGL (S : Set Place) (g : GL (Fin n) FiniteAdeles) (v : Place) :
    loc v ((cutGL S g : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) =
      if v ∈ S then loc v g else 1 := rfl

theorem cutGL_mul_cutGL_compl (S : Set Place) (g : GL (Fin n) FiniteAdeles) :
    cutGL S g * cutGL Sᶜ g = g := by
  ext1
  refine matrix_ext_loc fun v => ?_
  rw [Units.val_mul, loc_mul, loc_cutGL, loc_cutGL]
  by_cases h : v ∈ S <;> simp [h]

open Classical in
theorem loc_liftMat (v : Place) (M : Matrix (Fin n) (Fin n) (Loc v)) (w : Place) :
    loc w (liftMat v M) =
      Function.update (fun w : Place => (1 : Matrix (Fin n) (Fin n) (Loc w))) v M w := rfl

theorem loc_liftMat_self (v : Place) (M : Matrix (Fin n) (Fin n) (Loc v)) :
    loc v (liftMat v M) = M := by
  classical
  rw [loc_liftMat, Function.update_self]

theorem loc_liftMat_of_ne {v w : Place} (h : w ≠ v) (M : Matrix (Fin n) (Fin n) (Loc v)) :
    loc w (liftMat v M) = 1 := by
  classical
  rw [loc_liftMat, Function.update_of_ne h]

theorem loc_liftGL_self (v : Place) (M : GL (Fin n) (Loc v)) :
    loc v ((liftGL v M : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) = M :=
  loc_liftMat_self v (M : Matrix (Fin n) (Fin n) (Loc v))

theorem cutGL_singleton_eq (v : Place) (g h : GL (Fin n) FiniteAdeles)
    (hgh : loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles) = loc v h) :
    cutGL {v} g = cutGL {v} h := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [loc_cutGL, loc_cutGL]
  by_cases hw : w = v
  · subst hw; simp [hgh]
  · simp [hw]

end Selberg.Automorphic.Reduce
