module

public import SelbergOrthogonality.Induction.Real
public import SelbergOrthogonality.Automorphic.Cusp.ExactPoly
public import SelbergOrthogonality.Automorphic.Cusp.Irred
public import SelbergOrthogonality.Automorphic.Reduce.AutClosure

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Induction

variable {n : ℕ}

theorem kspan_smooth {φ : Fn n} (hφ : RealSmooth φ) {ψ : Fn n} (hψ : ψ ∈ kspan φ) :
    RealSmooth ψ := by
  induction hψ using Submodule.span_induction with
  | zero => exact realSmooth_zero
  | mem _ h => obtain ⟨k,_,rfl⟩ := h; exact realSmooth_rightReal hφ k
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul a _ _ hx => exact hx.smul a

theorem smooth_iff {φ : Fn n} :
    SmoothFinite φ ↔ RealSmooth φ ∧ (∃ U : Subgroup (FinG n), IsOpen (U : Set (FinG n)) ∧
      ∀ h ∈ U, rightFinite h φ = φ) ∧ FiniteDimensional ℂ (kspan φ) := by
  unfold SmoothFinite RealSmooth FinG kspan
  constructor <;> intro h <;> exact ⟨fun x => by convert h.1 x, h.2⟩

def finiteSpace (n : ℕ) : Submodule ℂ (Fn n) where
  carrier := {φ | SmoothFinite φ}
  zero_mem' := smooth_iff.mpr ⟨realSmooth_zero, ⟨⊤, by simp, fun _ _ => rfl⟩,
    (isAutomorphicForm_zero (n := n)).kFinite⟩
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨hx, ⟨U,hU,hu⟩, hf⟩ := smooth_iff.mp hφ
    obtain ⟨hy, ⟨V,hV,hv⟩, hg⟩ := smooth_iff.mp hψ
    refine smooth_iff.mpr ⟨hx.add hy, ⟨U ⊓ V,hU.inter hV,fun h hh => ?_⟩,
      Submodule.finiteDimensional_of_le (S₂ := kspan φ ⊔ kspan ψ) ?_⟩
    · rw [rightFinite_add, hu h hh.1, hv h hh.2]
    · rw [kspan, Submodule.span_le]
      rintro _ ⟨k,hk,rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨k,hk,rfl⟩)
        (Submodule.subset_span ⟨k,hk,rfl⟩)
  smul_mem' c φ hφ := by
    obtain ⟨hx, ⟨U,hU,hu⟩,hf⟩ := smooth_iff.mp hφ
    refine smooth_iff.mpr ⟨hx.smul c, ⟨U,hU,fun h hh => ?_⟩,
      Submodule.finiteDimensional_of_le (S₂ := kspan φ) ?_⟩
    · rw [rightFinite_smul, hu h hh]
    · rw [kspan, Submodule.span_le]
      rintro _ ⟨k,hk,rfl⟩
      exact (kspan φ).smul_mem c (Submodule.subset_span ⟨k,hk,rfl⟩)

end Selberg.Induction
