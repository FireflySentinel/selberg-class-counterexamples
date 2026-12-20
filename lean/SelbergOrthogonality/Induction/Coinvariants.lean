module

public import SelbergOrthogonality.Induction.LocalBase

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {H V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [Module ℂ V]

def Exhaustible (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∀ S : Finset H, ∃ K : Subgroup H, CompactSpace K ∧ ∀ x ∈ S, x ∈ K

theorem twisted_average (ψ : H →* ℂ) (hψ : Continuous ψ)
    (ρ : H → V → V) (f : V →ₗ[ℂ] H → ℂ) (hc : ∀ v, Continuous (f v))
    (ht : ∀ h v x, f (ρ h v) x = f v (x*h)) (u : V)
    (hu : f u 1 = 1) (hp : ∀ x : H, 0 ≤ (ψ x * f u x⁻¹).re)
    (K : Subgroup H) [CompactSpace K] :
    ∃ A : V →ₗ[ℂ] ℂ, A u ≠ 0 ∧ ∀ h ∈ K, ∀ v, A (ρ h v) = ψ h * A v := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let F : V → K → ℂ := fun v x => ψ x.val * f v x.val⁻¹
  have c (v : V) : Continuous (F v) :=
    (hψ.comp continuous_subtype_val).mul ((hc v).comp continuous_subtype_val.inv)
  have i (v : V) : Integrable (F v) μ :=
    (c v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : V →ₗ[ℂ] ℂ := {
    toFun := fun v => ∫ x, F v x ∂μ
    map_add' := by
      intro v w
      rw [← integral_add (i v) (i w)]
      simp [F,mul_add]
    map_smul' := by
      intro z v
      simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      simp [F,mul_left_comm] }
  refine ⟨A,?_,fun h hh v => ?_⟩
  · have h1 : (F u 1).re ≠ 0 := by simp [F,hu]
    have cr : Continuous fun x => (F u x).re := Complex.continuous_re.comp (c u)
    have hpos := cr.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
      (HasCompactSupport.of_compactSpace _) (fun x => hp x.val) h1
    change 0 < ∫ x, RCLike.re (F u x) ∂μ at hpos
    rw [integral_re (i u)] at hpos
    intro he
    change A u = 0 at he
    change 0 < (A u).re at hpos
    simp [he] at hpos
  · change (∫ x, F (ρ h v) x ∂μ) = ψ h * ∫ x, F v x ∂μ
    rw [← integral_mul_left_eq_self (F (ρ h v)) (⟨h,hh⟩ : K),← integral_const_mul]
    simp [F,ht,mul_assoc]

theorem whittaker_cell (hH : Exhaustible H) (ψ : H →* ℂ) (hψ : Continuous ψ)
    (ρ : H → V → V) (f : V →ₗ[ℂ] H → ℂ) (hc : ∀ v, Continuous (f v))
    (ht : ∀ h v x, f (ρ h v) x = f v (x*h)) (u : V)
    (hu : f u 1 = 1) (hp : ∀ x : H, 0 ≤ (ψ x * f u x⁻¹).re) :
    ∃ A : V →ₗ[ℂ] ℂ, A u ≠ 0 ∧ ∀ h v, A (ρ h v) = ψ h * A v := by
  classical
  let S := {w : V | ∃ h v, w = ρ h v - ψ h • v}
  have hn : u ∉ Submodule.span ℂ S := by
    intro h
    obtain ⟨T,hT,huT⟩ := Submodule.mem_span_finite_of_mem_span h
    have he : ∀ w ∈ T, ∃ h v, w = ρ h v - ψ h • v := fun _ hw => hT hw
    choose! g v hg using he
    obtain ⟨K,hK,hgK⟩ := hH (T.image g)
    let := hK
    obtain ⟨A,hA,hAv⟩ := twisted_average ψ hψ ρ f hc ht u hu hp K
    have hl : Submodule.span ℂ (T : Set V) ≤ LinearMap.ker A := by
      refine Submodule.span_le.mpr fun w hw => ?_
      rw [SetLike.mem_coe,LinearMap.mem_ker,hg w hw,map_sub,map_smul,hAv _ (hgK _ (mem_image_of_mem g hw)),
        smul_eq_mul,sub_self]
    exact hA (hl huT)
  obtain ⟨A,hA,hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨A,hA,fun h v => ?_⟩
  have ht : A (ρ h v - ψ h • v) ∈ (Submodule.span ℂ S).map A :=
    Submodule.mem_map_of_mem (Submodule.subset_span (show ρ h v - ψ h • v ∈ S from ⟨h,v,rfl⟩))
  rwa [hS,Submodule.mem_bot,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at ht

end Selberg.Induction.PadicModel
