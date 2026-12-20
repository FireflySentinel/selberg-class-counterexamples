module

public import SelbergOrthogonality.Induction.Exhaust
public import SelbergOrthogonality.Automorphic.Local.Char
public import SelbergOrthogonality.Automorphic.JPSS.KirillovBad

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

theorem std_cont (p : ℕ) [Fact p.Prime] : Continuous (stdChar p) := by
  suffices h : IsLocallyConstant (stdChar p) from h.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  have hh := (stdChar_std (p := p) (y-x)).mpr hy.le
  calc
    stdChar p y = stdChar p (y-x+x) := by rw [sub_add_cancel]
    _ = stdChar p x := by rw [AddChar.map_add_eq_mul,hh,one_mul]

def subSum (g : G p n) := superSum (g.val)ᵀ

theorem subSum_cont : Continuous (subSum (p := p) (n := n)) := by
  unfold subSum superSum
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  split
  · simp only [transpose_apply]
    fun_prop
  exact continuous_const

theorem subSum_mul {a b : G p n} (ha : a ∈ N p n) (hb : b ∈ N p n) :
    subSum (a*b) = subSum a + subSum b := by
  unfold subSum superSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.val = i.val + 1
  · have hne : i ≠ j := by omega
    simp only [h,↓reduceIte,transpose_apply,Units.val_mul,Matrix.mul_apply]
    rw [← add_sum_erase _ _ (mem_univ i),sum_eq_single_of_mem j (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
      (mem_N.mp hb).2,(mem_N.mp ha).2,one_mul,mul_one]
    intro k hk hkj
    have hki := (mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [(mem_N.mp hb).1 (show k < i by omega),mul_zero]
    rw [(mem_N.mp ha).1 hgt,zero_mul]
  simp [h]

def psi (p n : ℕ) [Fact p.Prime] : N p n →* ℂ where
  toFun g := stdChar p (subSum g.val)
  map_one' := by simp [subSum,superSum_one]
  map_mul' a b := by
    rw [Subgroup.coe_mul,subSum_mul a.property b.property,AddChar.map_add_eq_mul]

theorem psi_cont : Continuous (psi p n) :=
  (std_cont p).comp (subSum_cont.comp continuous_subtype_val)

theorem psi_cell {u : N p n} (h : cell u.val) : psi p n u = 1 := by
  apply (stdChar_std _).mpr
  unfold subSum superSum
  refine norm_sum_le' _ _ zero_le_one fun i _ => norm_sum_le' _ _ zero_le_one fun j _ => ?_
  split
  · exact (h (show i < j by omega)).trans (q_lt p).le
  simp

theorem orbit_local {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) {f : Fun p n}
    (hf : f ∈ cyclic (vector a)) : IsLocallyConstant fun g => R g f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨h,rfl⟩
    have hc : Continuous fun y : G p n => (x*h)⁻¹ * (y*h) := by fun_prop
    have hh : (x*h)⁻¹ * (x*h) ∈ K p n := by rw [inv_mul_cancel]; exact Subgroup.one_mem _
    filter_upwards [((JPSS.isOpen_congr 0).preimage hc).mem_nhds hh] with y hy
    funext z
    rw [← R_mul,← R_mul,R_apply,R_apply,← vector_right ha (z * (x*h))
      (show (x*h)⁻¹*(y*h) ∈ K p n from hy)]
    simp only [mul_assoc,mul_inv_cancel_left]
  · simp
  · intro f g _ _ h k
    filter_upwards [h,k] with y hy hz
    rw [map_add,map_add,hy,hz]
  · intro c f _ h
    filter_upwards [h] with y hy
    rw [map_smul,map_smul,hy]

theorem eval_cont {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) {f : Fun p n}
    (hf : f ∈ cyclic (vector a)) : Continuous f := by
  have h := (orbit_local ha hf).continuous
  simpa only [Function.comp_def,R_apply,one_mul] using (continuous_apply (1 : G p n)).comp h

end Selberg.Induction.PadicModel
