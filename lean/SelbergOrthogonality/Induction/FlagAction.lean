module

public import SelbergOrthogonality.Induction.Pivot

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

def shear (x : Fin n → ℚ_[p]) : G p (n+1) := lowGL x 1 one_ne_zero

theorem shear_mem {x : Fin n → ℚ_[p]} (h : ∀ i, ‖x i‖ ≤ 1) : shear x ∈ K p (n+1) :=
  lowGL_mem_K one_ne_zero h norm_one

theorem shear_val (x : Fin n → ℚ_[p]) : (shear x).val = blk 1 0 x 1 := rfl

theorem shear_mul (x y : Fin n → ℚ_[p]) : shear x * shear y = shear (x+y) := by
  apply Units.ext
  simp [shear_val,Local.blk_mul]

theorem shear_inv (x : Fin n → ℚ_[p]) : (shear x)⁻¹ = shear (-x) := by
  apply Units.ext
  change blk 1 0 (-(1⁻¹ • x)) 1⁻¹ = _
  simp [shear_val]

def slide (x : Fin (n+1) → Fin p) : G p (n+1) :=
  shear (fun j => -((x j.castSucc).val : ℚ_[p]))

theorem slide_mem (x : Fin (n+1) → Fin p) : slide x ∈ K p (n+1) := by
  apply shear_mem
  intro i
  rw [norm_neg]
  exact_mod_cast Padic.norm_int_le_one (((x i.castSucc).val : ℕ) : ℤ)

theorem slide_row (x : Fin (n+1) → Fin p) (y : G p (n+1)) (r : Fin (n+1)) :
    ((y * slide x)⁻¹).val (Fin.last n) r = (rowVec (Fin.last n) x ᵥ* (y⁻¹).val) r := by
  rw [_root_.mul_inv_rev,Units.val_mul,slide,shear_inv,shear_val,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  induction i using Fin.lastCases with
  | last => simp [rowVec]
  | cast i => simp [rowVec,Fin.castSucc_ne_last]

theorem pivot_slide {i : Fin (n+1)} {y : G p (n+1)} (hy : y ∈ K p (n+1))
    (hf : Focus y⁻¹ i (Fin.last n)) (x : Fin (n+1) → Fin p) :
    pivot (Fin.last n) (y * slide x) = firstNonzero i (rowCode y⁻¹ i (Fin.last n) x) := by
  have he (j : ℕ) : j ≤ (pivot (Fin.last n) (y * slide x)).val ↔
      j ≤ (firstNonzero i (rowCode y⁻¹ i (Fin.last n) x)).val := by
    rw [pivot_test _ ((K p _).mul_mem hy (slide_mem x)),first_test]
    simp_rw [slide_row]
    have hr (r : Fin (n+1)) := vec_small (mem_K_iff.mp hy).2 zero_le_one
      (rowVec_bound (Fin.last n) x) r
    constructor
    · intro h
      have hle : j ≤ i.val := by
        by_contra! hi
        have hh := (near_norm (row_focus hf x)).mp (h i hi)
        rw [hf.1] at hh
        exact (q_lt p).not_ge hh
      refine ⟨hle,fun r hlt => ?_⟩
      rw [rowCode,ite_eq_right (show r ≠ i by omega),digit_zero (hr r)]
      exact h r hlt
    · rintro ⟨hle,h⟩ r hr'
      have hh := h r hr'
      rwa [rowCode,ite_eq_right (show r ≠ i by omega),digit_zero (hr r)] at hh
  exact Fin.ext (le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl))

def Profile (p : ℕ) [Fact p.Prime] (a : Fin (n+1) → ℂ) : Submodule ℂ (Fin (n+1) → ℂ) where
  carrier := {h | ∃ f ∈ cyclic (p := p) (vector a), ∀ k ∈ K p (n+1), f k = h (pivot (Fin.last n) k)}
  zero_mem' := ⟨0, Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨f,hf,h⟩ ⟨g,hg,r⟩
    exact ⟨f+g,Submodule.add_mem _ hf hg,fun k hk => by rw [Pi.add_apply,h k hk,r k hk]; rfl⟩
  smul_mem' := by
    rintro c x ⟨f,hf,h⟩
    exact ⟨c • f,Submodule.smul_mem _ _ hf,fun k hk => by rw [Pi.smul_apply,h k hk]; rfl⟩

theorem profile_step {a : Fin (n+1) → ℂ} (ha : ∀ i, a i ≠ 0)
    (h : Fin (n+1) → ℂ) (hh : h ∈ Profile p a) : flagShift p a h ∈ Profile p a := by
  obtain ⟨f,hf,hfk⟩ := hh
  have hl := transforms_cyclic (vector_left ha) hf
  let l := Fin.last n
  refine ⟨∑ x : Fin (n+1) → Fin p, R (T p l * slide x) f,
    Submodule.sum_mem _ fun _ _ => cyclic_R _ _ hf,fun k hk => ?_⟩
  obtain ⟨i,d,y,hy,he⟩ := T_decomp l hk
  obtain ⟨h1,h2⟩ := T_pivot hk hy he
  have hu : uGL {i} d ∈ B p (n+1) := uM_upper _ _
  have hv := value_unit a hu (uGL_mem_K _ _)
  change _ = a (pivot l k) * ∑ x : Fin (n+1) → Fin p, h (firstNonzero (pivot l k) x)
  rw [pivot_eq hk h1,Finset.sum_apply]
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (row_injective ((K p _).inv_mem hy) h2))
  rw [← Equiv.sum_comp e (fun x => h (firstNonzero i x)),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [R_apply,← mul_assoc,he,mul_assoc _ y,
    hl _ ((B p _).mul_mem hu (T_upper p i)),value_mul ha hu (T_upper p i),hv,one_mul,
    T_value,hfk _ ((K p _).mul_mem hy (slide_mem x)),pivot_slide hy h2]
  rfl

def UnitaryData (p : ℕ) {n : ℕ} (a : Fin n → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i : Fin n, ‖a i‖ * (p : ℝ) ^ (n - i.val) = c

omit [Fact p.Prime] in
theorem UnitaryData.nz {a : Fin n → ℂ} (hu : UnitaryData p a) (i : Fin n) : a i ≠ 0 := by
  obtain ⟨c,hc,h⟩ := hu
  intro e
  have hi := h i
  rw [e,norm_zero,zero_mul] at hi
  exact hc.ne hi

theorem profile_top {a : Fin (n+1) → ℂ} (hu : UnitaryData p a) : Profile p a = ⊤ := by
  have hn := hu.nz
  obtain ⟨c,hc,h⟩ := hu
  refine flag_cyclic (Fact.out : p.Prime).one_lt _ c hc ?_ _ (shift_tail a) _
    ⟨vector a,mem_cyclic _,fun _ hk => vector_K hn hk⟩ (profile_step hn)
  intro i
  simpa using h i

theorem tail_vector {a : Fin (n+1) → ℂ} (hu : UnitaryData p a) :
    ∃ f ∈ cyclic (p := p) (vector a), ∀ k ∈ K p (n+1),
      f k = if ∀ i : Fin n, ‖(k⁻¹).val (Fin.last n) i.castSucc‖ ≤ q p then 1 else 0 := by
  have ha : flagTail (n+1) n ∈ Profile p a := by rw [profile_top hu]; exact Submodule.mem_top
  obtain ⟨f,hf,he⟩ := ha
  refine ⟨f,hf,fun k hk => ?_⟩
  rw [he k hk,flagTail]
  apply if_congr _ rfl rfl
  rw [pivot_test _ hk]
  refine ⟨fun h i => h i.castSucc i.isLt,fun h r hr => ?_⟩
  exact h ⟨r.val,hr⟩

end Selberg.Induction.PadicModel
