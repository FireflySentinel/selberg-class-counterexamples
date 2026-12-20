module

public import SelbergOrthogonality.Induction.Cosets

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

def sliced (p : ℕ) [Fact p.Prime] (a : Fin (n+1) → ℂ) : Submodule ℂ (Fun p n) where
  carrier := {f | ∃ F ∈ cyclic (vector a), Slice f F}
  zero_mem' := ⟨0,Submodule.zero_mem _,fun A x => by simp⟩
  add_mem' := by
    rintro f g ⟨F,hF,hf⟩ ⟨H,hH,hg⟩
    refine ⟨F+H,Submodule.add_mem _ hF hH,fun A x => ?_⟩
    rw [Pi.add_apply,hf,hg,Pi.add_apply]
    split <;> simp
  smul_mem' := by
    rintro c f ⟨F,hF,hf⟩
    refine ⟨c • F,Submodule.smul_mem _ _ hF,fun A x => ?_⟩
    rw [Pi.smul_apply,hf,Pi.smul_apply]
    split <;> simp

theorem scale_to_integral (g : G p n) :
    ∃ b ∈ B p n, (∀ A, A * b = b * A) ∧ Integral ((b*g)⁻¹).val := by
  obtain ⟨C,_,hc⟩ := exists_entry_bound g
  refine ⟨pD (fun _ => -(C : ℤ)),blockTriangular_diagonal _,?_,?_⟩
  · intro A
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,coe_pD,← smul_one_eq_diagonal,Matrix.mul_smul,
      mul_one,Matrix.smul_mul,one_mul]
  intro i j
  rw [_root_.mul_inv_rev,Units.val_mul,coe_pD_inv,Matrix.mul_diagonal,norm_mul,neg_neg,
    Padic.norm_p_zpow,_root_.zpow_neg,mul_inv_le_iff₀ (zpow_pos (zero_lt_one.trans (one_lt_p (p := p))) _),
    one_mul]
  exact hc i j

theorem lift_slices {a : Fin (n+1) → ℂ} (hu : UnitaryData p a) :
    cyclic (p := p) (vector (cut a)) ≤ sliced p a := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,rfl⟩
  obtain ⟨b,hb,hc,hi⟩ := scale_to_integral g
  obtain ⟨F,hF,hf⟩ := base_slice hu
  have hr : R (b*g) (vector (cut a)) ∈ sliced p a := slice_R hF hf hi
  have hv : value (cut a) b ≠ 0 := prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu.cut.nz i)
  have he : R (b*g) (vector (cut a)) = value (cut a) b • R g (vector (cut a)) := by
    funext A
    rw [R_apply,← mul_assoc,hc,mul_assoc,vector_left hu.cut.nz _ hb]
    rfl
  rw [he] at hr
  change R g (vector (cut a)) ∈ sliced p a
  simpa only [inv_smul_smul₀ hv] using (sliced p a).smul_mem (value (cut a) b)⁻¹ hr

def N (p n : ℕ) [Fact p.Prime] : Subgroup (G p n) where
  carrier := {g | trGL g ∈ JPSS.unipSub ℚ_[p] n}
  one_mem' := by
    change trGL (1 : G p n) ∈ JPSS.unipSub ℚ_[p] n
    rw [show trGL (1 : G p n) = 1 from Units.ext (by simp [trGL])]
    exact Subgroup.one_mem _
  mul_mem' := by
    intro a b ha hb
    change trGL (a*b) ∈ JPSS.unipSub ℚ_[p] n
    rw [(gelfand_trGL n).mul]
    exact Subgroup.mul_mem _ hb ha
  inv_mem' := by
    intro a ha
    exact (JPSS.unipSub ℚ_[p] n).inv_mem ha

theorem mem_N {g : G p n} : g ∈ N p n ↔
    (∀ ⦃i j⦄, i < j → g.val i j = 0) ∧ ∀ i, g.val i i = 1 := by
  change trGL g ∈ JPSS.unipSub ℚ_[p] n ↔ _
  rw [JPSS.mem_unipSub]
  exact ⟨fun h => ⟨fun {_ _} e => h.1 e,h.2⟩,fun h => ⟨fun {_ _} e => h.1 e,h.2⟩⟩

theorem unip_layer {g : G p (n+1)} (hg : g ∈ N p (n+1)) :
    ∃ A ∈ N p n, ∃ x, g = Local.emb A * shear x := by
  let M : Mat p n := Matrix.of fun i j => g.val i.castSucc j.castSucc
  have h := mem_N.mp hg
  have hi : M.IsLowerTriangular := by
    intro i j hij
    exact h.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hd : ∀ i, M i i = 1 := fun _ => h.2 _
  have hu : IsUnit M.det := by
    rw [det_of_isLowerTriangular M hi]
    simp [hd]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hu.ne_zero,mem_N.mpr ⟨fun _ _ he =>
    h.1 (Fin.castSucc_lt_castSucc_iff.mpr he),hd⟩,
    fun i => g.val (Fin.last n) i.castSucc,?_⟩
  apply Units.ext
  rw [layer_val]
  refine Local.blk_ext (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_
  · rw [blk_cc]; rfl
  · rw [blk_cl]; exact h.1 (Fin.castSucc_lt_last i)
  · rw [blk_lc]
  · rw [blk_ll,h.2]

def cell (g : G p n) := ∀ ⦃i j⦄, j < i → ‖g.val i j‖ ≤ q p

theorem cell_layer (A : G p n) (x : Row p n) : cell (Local.emb A * shear x) ↔ cell A ∧ tiny x := by
  simp only [cell,layer_val]
  refine ⟨fun h => ⟨fun i j hij => ?_,fun j => ?_⟩,?_⟩
  · simpa using h (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · simpa using h (Fin.castSucc_lt_last j)
  rintro ⟨ha,hx⟩ i j hij
  induction j using Fin.lastCases with
  | last => exact ((Fin.le_last i).not_gt hij).elim
  | cast j =>
    induction i using Fin.lastCases with
    | last => rw [blk_lc]; exact hx j
    | cast i => rw [blk_cc]; exact ha (Fin.castSucc_lt_castSucc_iff.mp hij)

open scoped Classical in
theorem cell_vector {a : Fin n → ℂ} (hu : UnitaryData p a) :
    ∃ f ∈ cyclic (p := p) (vector a), ∀ g ∈ N p n, f g = if cell g then 1 else 0 := by
  induction n with
  | zero =>
    refine ⟨vector a,mem_cyclic _,fun g _ => ?_⟩
    have he : g = 1 := Units.ext (by ext i; exact i.elim0)
    have h : cell g := fun {i} => i.elim0
    rw [ite_eq_left h,he,vector_K hu.nz (K p _).one_mem]
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih hu.cut
    obtain ⟨F,hF,hs⟩ := lift_slices hu hf
    refine ⟨F,hF,fun g hg => ?_⟩
    obtain ⟨A,hA,x,rfl⟩ := unip_layer hg
    rw [hs,he A hA]
    simp only [cell_layer]
    split_ifs <;> grind

end Selberg.Induction.PadicModel
