module

public import SelbergOrthogonality.Induction.Digit

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

def T (p : ℕ) [Fact p.Prime] (i : Fin n) : G p n := pN (ind {i})

theorem T_matrix (p : ℕ) [Fact p.Prime] (i : Fin n) :
    (T p i).val = diagonal (fun j => if j = i then (p : ℚ_[p]) else 1) := by
  rw [T,coe_pN_ind]
  congr 1
  funext j
  by_cases h : j = i <;> simp [ind,h]

theorem T_upper (p : ℕ) [Fact p.Prime] (i : Fin n) : T p i ∈ B p n := by
  change (T p i).val.IsUpperTriangular
  rw [T_matrix]
  exact blockTriangular_diagonal _

theorem T_value (a : Fin n → ℂ) (i : Fin n) : value a (T p i) = a i := by
  unfold value
  rw [T_matrix,Fintype.prod_eq_single i]
  · simp
  intro j h
  simp [h,Padic.valuation_one]

theorem T_decomp (l : Fin n) {k : G p n} (hk : k ∈ K p n) :
    ∃ (i : Fin n) (d : Pos {i} → Fin p) (y : G p n), y ∈ K p n ∧
      k * T p l = uGL {i} d * T p i * y := by
  have hh : Integral (k * T p l).val :=
    ((mem_K_iff.mp hk).1).mul (integral_pN_ind _)
  have hi : Integral ((p : ℚ_[p]) • ((k * T p l)⁻¹).val) := by
    rw [_root_.mul_inv_rev,Units.val_mul,← smul_mul_assoc]
    exact (integral_p_pN_inv _).mul (mem_K_iff.mp hk).2
  have hd : ‖(k * T p l).val.det‖ = ‖(p : ℚ_[p])‖ ^ 1 := by
    rw [T,Units.val_mul,det_mul,norm_mul,norm_det_K hk,norm_det_pN,card_singleton,one_mul]
  obtain ⟨⟨⟨s,hs⟩,d⟩,h,-⟩ := RS.cosetReps_local _ hh hi hd
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
  exact ⟨i,d,_,h,(mul_inv_cancel_left _ _).symm⟩

def Leads (k : G p n) (l i : Fin n) : Prop :=
  ‖(k⁻¹).val l i‖ = 1 ∧ ∀ r, r < i → ‖(k⁻¹).val l r‖ ≤ q p

theorem T_pivot {l i : Fin n} {k y : G p n} {d : Pos {i} → Fin p}
    (hk : k ∈ K p n) (hy : y ∈ K p n) (he : k * T p l = uGL {i} d * T p i * y) :
    Leads k l i ∧ Focus y⁻¹ i l := by
  have eq : k⁻¹ * uGL {i} d * T p i = T p l * y⁻¹ := by
    calc
      _ = k⁻¹ * (uGL {i} d * T p i * y) * y⁻¹ := by group
      _ = _ := by rw [← he]; group
  have hcol {r : Fin n} (hr : r ≤ i) (s : Fin n) :
      (k⁻¹).val s r * (if r = i then (p : ℚ_[p]) else 1) =
        (if s = l then (p : ℚ_[p]) else 1) * (y⁻¹).val s r := by
    have e := congrArg (fun z : G p n => z.val s r) eq
    simp only [Units.val_mul,T_matrix,Matrix.mul_diagonal,Matrix.diagonal_mul,coe_uGL] at e
    have e' : ((k⁻¹).val * uM {i} d) s r = (k⁻¹).val s r := by
      rw [Matrix.mul_apply,Fintype.sum_eq_single r]
      · simp [uM]
      intro j hj
      have h : ¬ (j < r ∧ j ∈ ({i} : Finset _) ∧ r ∉ ({i} : Finset _)) := by
        simp; omega
      rw [uM,of_apply,ite_eq_right hj,dite_eq_right h,mul_zero]
    rwa [e'] at e
  have hf : Focus y⁻¹ i l := by
    apply focus_norm ((K p n).inv_mem hy)
    intro s hs
    have h := hcol (le_refl i) s
    rw [ite_eq_left rfl,ite_eq_right hs,one_mul] at h
    rw [← h,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mem_K_iff.mp hk).2 _ _)
  refine ⟨⟨?_,fun r hr => ?_⟩,hf⟩
  · have h := hcol (le_refl i) l
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_comm] at h
    rw [mul_left_cancel₀ p_ne_zero' h]
    exact hf.1
  · have h := hcol hr.le l
    rw [ite_eq_right hr.ne,ite_eq_left rfl,mul_one] at h
    rw [h,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mem_K_iff.mp hy).2 _ _)

theorem hasLead (l : Fin n) {k : G p n} (hk : k ∈ K p n) : ∃ i, Leads k l i := by
  obtain ⟨i,d,y,hy,he⟩ := T_decomp l hk
  exact ⟨i,(T_pivot hk hy he).1⟩

def pivot (l : Fin n) (k : G p n) : Fin n := by
  classical
  exact if hk : k ∈ K p n then (hasLead l hk).choose else l

theorem pivot_spec (l : Fin n) {k : G p n} (hk : k ∈ K p n) : Leads k l (pivot l k) := by
  rw [pivot,dite_eq_left hk]
  exact (hasLead l hk).choose_spec

theorem pivot_test (l : Fin n) {k : G p n} (hk : k ∈ K p n) (j : ℕ) :
    j ≤ (pivot l k).val ↔ ∀ r : Fin n, r.val < j → ‖(k⁻¹).val l r‖ ≤ q p := by
  have h := pivot_spec l hk
  constructor
  · intro hj r hr
    exact h.2 _ (Fin.lt_def.mpr (hr.trans_le hj))
  · intro hj
    by_contra! hn
    exact (q_lt p).not_ge (h.1 ▸ hj _ hn)

theorem pivot_eq {l i : Fin n} {k : G p n} (hk : k ∈ K p n) (h : Leads k l i) :
    pivot l k = i := by
  have hle := (pivot_test l hk i.val).mpr (fun r hr => h.2 _ (Fin.lt_def.mpr hr))
  have hge : ¬ i < pivot l k := fun h' => (q_lt p).not_ge
    (h.1 ▸ (pivot_spec l hk).2 i h')
  exact le_antisymm (not_lt.mp hge) (Fin.le_def.mpr hle)

end Selberg.Induction.PadicModel
