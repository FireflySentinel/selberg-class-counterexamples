module

public import New.Seed.Tensor.Duality

@[expose] public section

open Topology

namespace Tensor.Functional

variable {K : Type} [ValuedSeminormedRing K] {P : Type}

noncomputable instance : TopologicalSpace (Functional K P) :=
  .induced (⇑) inferInstance

@[fun_prop] protected theorem continuous_apply (a : TensorClass K P) :
    Continuous fun F : Functional K P => F a :=
  (continuous_apply a).comp continuous_induced_dom

@[fun_prop] theorem continuous_dist (p q : P) : Continuous fun F : Functional K P => F.dist p q :=
  ((Functional.continuous_apply _).log fun F => by simp [comap_ghz]).div_const _

theorem isClosedEmbedding_coe : IsClosedEmbedding ((⇑) : Functional K P → TensorClass K P → ℝ) := by
  refine ⟨DFunLike.coe_injective.isEmbedding_induced, ?_⟩
  convert isClosed_setOf_isAsympMonotone.inter
    (MonoidHom.isClosed_range_coe (Multiplicative (TensorClass K P)) ℝ) using 1
  apply subset_antisymm
  · rintro _ ⟨F, rfl⟩
    exact ⟨F.isAsympMonotone, F.toMonoidHom, rfl⟩
  · rintro _ ⟨obeys, χ, rfl⟩
    exact ⟨⟨AddChar.toMonoidHomEquiv.symm χ, obeys⟩, rfl⟩

theorem exists_apply_le_of_dist_le (a : TensorClass K P) (z : P) (b : P → ℝ) :
    ∃ M, ∀ F : Functional K P, (∀ p, F.dist z p ≤ b p) → F a ≤ M := by
  obtain ⟨x, rel⟩ := a.exists_push_const_rel_scalar_one z
  obtain ⟨Q, c, hc, moved⟩ := exists_le_mul_exp_sum_dist P a
  refine ⟨.exp x * .exp (∑ p : Q, c * b p), fun F near => ?_⟩
  have gathered : F.comap (fun _ => z) a ≤ .exp x := by simpa using F.isAsympMonotone.le_exp rel
  grw [← near, ← gathered]
  simpa using moved F (fun _ => z) id

theorem isCompact_of_dist_le {C : Set (Functional K P)} (hC : IsClosed C) (z : P)
    (h : ∀ p, ∃ b, ∀ F ∈ C, F.dist z p ≤ b) : IsCompact C := by
  choose b hb using h
  choose M bounded using fun a : TensorClass K P => exists_apply_le_of_dist_le a z b
  have box : IsCompact {F : Functional K P | ⇑F ∈ Set.Icc 0 M} :=
    isClosedEmbedding_coe.isCompact_preimage isCompact_Icc
  exact box.of_isClosed_subset hC fun F hF => ⟨F.nonneg, fun a => bounded a F (hb · F hF)⟩

end Tensor.Functional
