module

public import SelbergDefinitions.Induction.Real
public import SelbergDefinitions.Statement.Representation
public import SelbergOrthogonality.Induction.Hecke
public import SelbergOrthogonality.Automorphic.Reduce.HCCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ContDiff
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
open Selberg.Automorphic.Measure

namespace Selberg.Induction

variable {n : ℕ}

theorem tri_mem (g : RealG n) : tri g ∈ Bsub n := (Classical.epsilon_spec (exists_iwasawa g)).1

def ort (g : RealG n) : RealG n := (Classical.epsilon_spec (exists_iwasawa g)).2.choose

theorem ort_mem (g : RealG n) : ort g ∈ Ksub n :=
  (Classical.epsilon_spec (exists_iwasawa g)).2.choose_spec.1

theorem split_real (g : RealG n) : g = tri g * ort g :=
  (Classical.epsilon_spec (exists_iwasawa g)).2.choose_spec.2

theorem split_eq {g b k : RealG n} (hb : b ∈ Bsub n) (hk : k ∈ Ksub n)
    (he : g = b * k) : tri g = b ∧ ort g = k := by
  have e : b⁻¹ * tri g = k * (ort g)⁻¹ := by
    calc b⁻¹ * tri g = b⁻¹ * (tri g * ort g) * (ort g)⁻¹ := by group
      _ = k * (ort g)⁻¹ := by rw [← split_real, he]; group
  have e1 := eq_one_of_mem_B_K ((Bsub n).mul_mem ((Bsub n).inv_mem hb) (tri_mem g))
    (e.symm ▸ (Ksub n).mul_mem hk ((Ksub n).inv_mem (ort_mem g)))
  exact ⟨(inv_mul_eq_one.mp e1).symm, (mul_inv_eq_one.mp (e.symm.trans e1)).symm⟩

theorem tri_entry (g : RealG n) (i j : Fin n) :
    (tri g : RM n) i j = ∑ a, (g : RM n) i a * (ort g : RM n) j a := by
  have h : (tri g : RM n) = (g : RM n) * (ort g : RM n)ᵀ := by
    have he := congrArg (fun x : RealG n => (x : RM n)) (split_real g)
    change (g : RM n) = (tri g : RM n) * (ort g : RM n) at he
    rw [he, Matrix.mul_assoc, mul_eq_one_comm.mp (ort_mem g), Matrix.mul_one]
  rw [h, Matrix.mul_apply]
  rfl

theorem tri_sq (g : RealG n) (i : Fin n) :
    (tri g : RM n) i i ^ 2 = (∑ a, (g : RM n) i a ^ 2) -
      ∑ a ∈ Ioi i, (tri g : RM n) i a ^ 2 := by
  have h : (g : RM n) * (g : RM n)ᵀ = (tri g : RM n) * (tri g : RM n)ᵀ := by
    have he := congrArg (fun x : RealG n => (x : RM n)) (split_real g)
    change (g : RM n) = (tri g : RM n) * (ort g : RM n) at he
    rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ort g : RM n),
      mul_eq_one_comm.mp (ort_mem g), Matrix.one_mul]
  have h' := congrArg (fun x : RM n => x i i) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at h'
  rw [h', eq_sub_iff_add_eq, ← sum_insert (f := fun a => (tri g : RM n) i a ^ 2) (by simp : i ∉ Ioi i)]
  exact sum_subset (subset_univ _) fun a _ ha => by
    have hlt : a < i := by simpa using ha
    rw [(tri_mem g).1 hlt]; simp

theorem ort_entry (g : RealG n) (i l : Fin n) :
    (ort g : RM n) i l = ((g : RM n) i l -
      ∑ j ∈ Ioi i, (tri g : RM n) i j * (ort g : RM n) j l) / (tri g : RM n) i i := by
  rw [eq_div_iff ((tri_mem g).2 i).ne', mul_comm, eq_sub_iff_add_eq,
    ← sum_insert (f := fun a => (tri g : RM n) i a * (ort g : RM n) a l) (by simp : i ∉ Ioi i)]
  have he : (g : RM n) = (tri g : RM n) * (ort g : RM n) :=
    congrArg (fun x : RealG n => (x : RM n)) (split_real g)
  rw [he, Matrix.mul_apply]
  exact sum_subset (subset_univ _) fun a _ ha => by
    have hlt : a < i := by simpa using ha
    rw [(tri_mem g).1 hlt, zero_mul]

open Classical in
def asGL (M : Fin n → Fin n → ℝ) : RealG n :=
  if h : IsUnit (Matrix.of M) then h.unit else 1

theorem asGL_entry (i a : Fin n) : ContDiffOn ℝ ∞ (fun M => (asGL M : RM n) i a) (unitSet n) := by
  refine (show ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ => M i a) (unitSet n)
    by fun_prop).congr ?_
  intro M hM
  have h : IsUnit (Matrix.of M) := hM
  rw [asGL, dite_eq_left h]
  rfl

theorem iw_smooth (i : Fin n) :
    ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : RM n) i i) (unitSet n) ∧
    ∀ l, ContDiffOn ℝ ∞ (fun M => (ort (asGL M) : RM n) i l) (unitSet n) := by
  induction i using WellFounded.induction (wellFounded_gt : WellFounded ((· > ·) : Fin n → Fin n → Prop)) with
  | h i ih =>
    have ho (j : Fin n) (hj : j ∈ Ioi i) :
        ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : RM n) i j) (unitSet n) := by
      simp_rw [tri_entry]
      exact ContDiffOn.sum fun a _ => (asGL_entry i a).mul ((ih j (mem_Ioi.mp hj)).2 a)
    have hd : ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : RM n) i i ^ 2) (unitSet n) := by
      simp_rw [tri_sq]
      exact (ContDiffOn.sum fun a _ => (asGL_entry i a).pow 2).sub
        (ContDiffOn.sum fun j hj => (ho j hj).pow 2)
    have ht := hd.sqrt (fun M _ => pow_ne_zero _ ((tri_mem (asGL M)).2 i).ne')
    have ht' : ContDiffOn ℝ ∞ (fun M => (tri (asGL M) : RM n) i i) (unitSet n) :=
      ht.congr fun M _ => (Real.sqrt_sq ((tri_mem (asGL M)).2 i).le).symm
    refine ⟨ht', fun l => ?_⟩
    simp_rw [ort_entry _ i l]
    exact ((asGL_entry i l).sub (ContDiffOn.sum fun j hj =>
      (ho j hj).mul ((ih j (mem_Ioi.mp hj)).2 l))).div ht' fun M _ => ((tri_mem (asGL M)).2 i).ne'

end Selberg.Induction
