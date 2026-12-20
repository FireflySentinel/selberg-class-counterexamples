module

public import SelbergOrthogonality.Induction.Lift
public import SelbergOrthogonality.Induction.Coinvariants

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

def bounded (b : Fin n → Fin n → ℝ) (M : Mat p n) := ∀ i j, ‖M i j‖ ≤ b i j

def box (p : ℕ) [Fact p.Prime] (b : Fin n → Fin n → ℝ) : Set (G p n) :=
  {g | bounded b g.val ∧ bounded b (g⁻¹).val}

theorem compact_box (b : Fin n → Fin n → ℝ) : IsCompact (box p b) := by
  let S : Set (Mat p n) := {M | bounded b M}
  have hs : IsCompact S := by
    have hr : IsCompact (Set.univ.pi fun i => Set.univ.pi fun j =>
        Metric.closedBall (0 : ℚ_[p]) (b i j)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    simpa [S,bounded,Set.pi,Metric.mem_closedBall] using! hr
  have ht := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hs.prod (hs.image MulOpposite.continuous_op))
  convert ht using 1
  ext g
  change _ ↔ g.val ∈ S ∧ MulOpposite.op (g⁻¹).val ∈ MulOpposite.op '' S
  refine and_congr Iff.rfl ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨x,hx,he⟩
  exact MulOpposite.op_injective he ▸ hx

theorem compact_K : IsCompact (K p n : Set (G p n)) := by
  have e : (K p n : Set (G p n)) = box p (fun _ _ : Fin n => 1) := by
    ext g
    exact mem_K_iff
  rw [e]
  exact compact_box _

theorem closed_N : IsClosed (N p n : Set (G p n)) := by
  have he : (N p n : Set (G p n)) =
      (⋂ i, ⋂ j, ⋂ (_ : i < j), {g : G p n | g.val i j = 0}) ∩
        ⋂ i, {g : G p n | g.val i i = 1} := by
    ext g
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe,mem_N]
  have h (i j : Fin n) : Continuous fun g : G p n => g.val i j :=
    by fun_prop
  rw [he]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (h i j) continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq (h i i) continuous_const)

def radii (R : ℝ) (i j : Fin n) := R ^ ((i.val : ℤ) - (j.val : ℤ))

theorem bounded_mul {R : ℝ} (hR : 1 ≤ R) {A B : Mat p n}
    (ha : bounded (radii R) A) (hb : bounded (radii R) B) : bounded (radii R) (A * B) := by
  have hr := zero_lt_one.trans_le hR
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_le' _ _ (zpow_pos hr _).le fun k _ => ?_
  rw [norm_mul]
  apply (mul_le_mul (ha i k) (hb k j) (norm_nonneg _) (zpow_pos hr _).le).trans
  unfold radii
  rw [← zpow_add₀ hr.ne',sub_add_sub_cancel]

theorem bounded_one {R : ℝ} (hR : 1 ≤ R) : bounded (radii R) (1 : Mat p n) := by
  intro i j
  rcases eq_or_ne i j with rfl | h
  · simp [radii]
  rw [Matrix.one_apply_ne h,norm_zero]
  exact (zpow_pos (zero_lt_one.trans_le hR) _).le

def nBox (p n : ℕ) [Fact p.Prime] (R : ℝ) (hR : 1 ≤ R) : Subgroup (N p n) where
  carrier := Subtype.val ⁻¹' box p (radii R)
  one_mem' := by
    change (1 : G p n) ∈ box p (radii R)
    simp only [box,Set.mem_ofPred_eq,inv_one,Units.val_one]
    exact ⟨bounded_one hR,bounded_one hR⟩
  mul_mem' := by
    intro a b ha hb
    change a.val * b.val ∈ box p (radii R)
    simp only [box,Set.mem_ofPred_eq,Units.val_mul,_root_.mul_inv_rev]
    exact ⟨bounded_mul hR ha.1 hb.1,bounded_mul hR hb.2 ha.2⟩
  inv_mem' := by
    intro a ha
    change a.val⁻¹ ∈ box p (radii R)
    simp only [box,Set.mem_ofPred_eq,inv_inv]
    exact ⟨ha.2,ha.1⟩

theorem bounded_of_N {R : ℝ} (hR : 1 ≤ R) {g : G p n} (hg : g ∈ N p n)
    (h : ∀ i j, ‖g.val i j‖ ≤ R) : bounded (radii R) g.val := by
  intro i j
  have hr := zero_lt_one.trans_le hR
  rcases lt_trichotomy i j with h' | rfl | h'
  · rw [(mem_N.mp hg).1 h',norm_zero]
    exact (zpow_pos hr _).le
  · simp [(mem_N.mp hg).2,radii]
  · apply (h i j).trans
    exact (zpow_one R).symm.le.trans (zpow_le_zpow_right₀ hR (by omega))

theorem exhaustible_N : Exhaustible (N p n) := by
  classical
  intro T
  let m (x : N p n) (i j : Fin n) :=
    ‖x.val.val i j‖ + ‖(x.val⁻¹).val i j‖
  have h0 (x : N p n) (i j : Fin n) : 0 ≤ m x i j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let R := 1 + ∑ x ∈ T, ∑ i, ∑ j, m x i j
  have hR : 1 ≤ R := le_add_of_nonneg_right (sum_nonneg fun x _ =>
    sum_nonneg fun i _ => sum_nonneg fun j _ => h0 x i j)
  refine ⟨nBox p n R hR,isCompact_iff_compactSpace.mp
    (closed_N.isClosedEmbedding_subtypeVal.isCompact_preimage (compact_box (radii R))),?_⟩
  intro x hx
  have h (i j : Fin n) : m x i j ≤ R := by
    refine (single_le_sum (f := m x i) (fun k _ => h0 x i k) (mem_univ j)).trans ?_
    refine (single_le_sum (f := fun i => ∑ j, m x i j)
      (fun k _ => sum_nonneg fun j _ => h0 x k j) (mem_univ i)).trans ?_
    refine (single_le_sum (f := fun x => ∑ i, ∑ j, m x i j)
      (fun y _ => sum_nonneg fun i _ => sum_nonneg fun j _ => h0 y i j) hx).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  exact ⟨bounded_of_N hR x.property fun i j =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (h i j),
    bounded_of_N hR ((N p n).inv_mem x.property) fun i j =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h i j)⟩

end Selberg.Induction.PadicModel
