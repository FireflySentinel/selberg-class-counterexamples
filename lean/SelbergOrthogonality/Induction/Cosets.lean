module

public import SelbergOrthogonality.Induction.Slice
public import SelbergOrthogonality.Automorphic.Cusp.Spherical

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

abbrev Row (p n : ℕ) [Fact p.Prime] := Fin n → ℚ_[p]

theorem compact_tiny : IsCompact {x : Row p n | tiny x} := by
  have h : IsCompact (Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℚ_[p]) (q p)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  simpa [Set.pi,Metric.mem_closedBall,tiny] using h

theorem open_tiny : IsOpen {x : Row p n | tiny x} := by
  have h : {x : Row p n | tiny x} = ⋂ i : Fin n, {x : Row p n | ‖x i‖ < 1} := by
    ext x
    simp [tiny,small]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

def coset (g : G p n) (t : Row p n) := {x : Row p n | tiny ((x-t) ᵥ* g.val)}

theorem coset_self (g : G p n) (t : Row p n) : t ∈ coset g t := by
  simp [coset,tiny_zero]

theorem coset_small {g : G p n} (hg : Integral (g⁻¹).val) {x t : Row p n}
    (ht : tiny t) (hx : x ∈ coset g t) : tiny x := by
  have hh : tiny (x-t) := by
    simpa only [vecMul_vecMul,Units.mul_inv,vecMul_one,tiny] using
      vec_small hg (q_pos p).le (show tiny ((x-t) ᵥ* g.val) from hx)
  simpa using tiny_sub hh (tiny_sub tiny_zero ht)

theorem coset_subset {g : G p n} {x t s : Row p n} (ht : x ∈ coset g t)
    (hs : x ∈ coset g s) : coset g t ⊆ coset g s := by
  intro y hy
  have h : tiny (((y-t) ᵥ* g.val) - (((x-t) ᵥ* g.val) - ((x-s) ᵥ* g.val))) :=
    tiny_sub hy (tiny_sub ht hs)
  rw [← sub_vecMul,← sub_vecMul,show y-t-(x-t-(x-s)) = y-s by abel] at h
  exact h

theorem coset_cover (g : G p n) : ∃ T : Finset (Row p n), (∀ t ∈ T, tiny t) ∧
    ∀ x, tiny x → ∃! t, t ∈ T ∧ x ∈ coset g t := by
  classical
  let S := Set.range (fun t : {t : Row p n // tiny t} => coset g t.val)
  have hp (U : S) : ∃ t : Row p n, tiny t ∧ U.val = coset g t := by
    obtain ⟨t,ht⟩ := U.property
    exact ⟨t.val,t.property,ht.symm⟩
  choose r hr he using hp
  have ho (U : S) : IsOpen U.val := by
    rw [he]
    exact open_tiny.preimage ((continuous_id.sub continuous_const).matrix_vecMul continuous_const)
  obtain ⟨T,hT⟩ := compact_tiny.elim_finite_subcover (fun U : S => U.val) ho
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨coset g x,⟨⟨x,hx⟩,rfl⟩⟩,coset_self _ _⟩)
  refine ⟨T.image r,fun t ht => ?_,fun x hx => ?_⟩
  · obtain ⟨U,_,rfl⟩ := mem_image.mp ht
    exact hr U
  · obtain ⟨U,hU,hxU⟩ := Set.mem_iUnion₂.mp (hT hx)
    rw [he] at hxU
    refine ⟨r U,⟨mem_image_of_mem _ hU,hxU⟩,fun s hs => ?_⟩
    obtain ⟨V,_,rfl⟩ := mem_image.mp hs.1
    apply congrArg r
    apply Subtype.ext
    rw [he,he]
    exact Set.Subset.antisymm (coset_subset hs.2 hxU) (coset_subset hxU hs.2)

theorem shear_move (A g : G p n) (x t : Row p n) :
    (Local.emb A * shear x) * (shear (-t) * Local.emb g) =
    Local.emb (A*g) * shear ((x-t) ᵥ* g.val) := by
  rw [← mul_assoc,mul_assoc _ (shear x),shear_mul,← sub_eq_add_neg]
  apply Units.ext
  rw [layer_val,Units.val_mul,layer_val,coe_emb,embM,Local.blk_mul]
  simp

theorem slice_R {a : Fin (n+1) → ℂ} {F : Fun p (n+1)} {f : Fun p n}
    (hF : F ∈ cyclic (vector a)) (hf : Slice f F) {g : G p n} (hg : Integral (g⁻¹).val) :
    ∃ H ∈ cyclic (vector a), Slice (R g f) H := by
  classical
  obtain ⟨T,ht,hT⟩ := coset_cover g
  refine ⟨∑ t ∈ T, R (shear (-t) * Local.emb g) F,
    Submodule.sum_mem _ fun _ _ => cyclic_R _ _ hF,fun A x => ?_⟩
  rw [Finset.sum_apply]
  unfold Slice at hf
  simp only [R_apply,shear_move,hf]
  by_cases hx : tiny x
  · obtain ⟨t,⟨h1,h2⟩,h3⟩ := hT x hx
    change tiny ((x-t) ᵥ* g.val) at h2
    rw [ite_eq_left hx,sum_eq_single_of_mem t h1,ite_eq_left (show tiny _ from h2)]
    intro s hs hst
    rw [ite_eq_right (show ¬ tiny ((x-s) ᵥ* g.val) from fun h => hst (h3 s ⟨hs,h⟩))]
  rw [ite_eq_right hx]
  refine sum_eq_zero fun t h => ?_
  rw [ite_eq_right (show ¬ tiny ((x-t) ᵥ* g.val) from fun he => hx (coset_small hg (ht t h) he))]

end Selberg.Induction.PadicModel
