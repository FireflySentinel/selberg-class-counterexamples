module

public import Lib.CatZero.Associativity

@[expose] public section

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {K : Set X}

variable (K) in

structure IsFlat : Prop where
  zero_mem : 0 ∈ K
  coneAdd_mem ⦃x y⦄ : x ∈ K → y ∈ K → x ∔ y ∈ K
  additive ⦃z x y⦄ : z ∈ K → x ∈ K → y ∈ K → Splits x y z

theorem IsFlat.adjoin (hK : IsFlat K) {z : X} (hz : ∀ x ∈ K, ∀ y ∈ K, Splits x y z) :
    IsFlat {x ∔ c • z | (x ∈ K) (c : ℝ≥0)} where
  zero_mem := ⟨0, hK.zero_mem, 0, by simp [zero_smul]⟩
  coneAdd_mem := by
    rintro _ _ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    rw [coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy)]
    exact ⟨_, hK.coneAdd_mem hx hy, _, rfl⟩
  additive := by
    rintro _ _ _ ⟨w, hw, r, rfl⟩ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy),
      inner_coneAdd_smul_coneAdd_smul (hz w hw _ _), hx, hy, hK.coneAdd_mem, hK.additive hw hx hy,
      hz x hx y hy, NNReal.coe_add]
    ring

theorem isFlat_range {A : Type*} {P : A → X} (zero_mem : 0 ∈ range P) (add : A → A → A)
    (additive : ∀ a b c, ⟪P a, P (add b c)⟫ = ⟪P a, P b⟫ + ⟪P a, P c⟫) : IsFlat (range P) := by
  have sum (b c) : P b ∔ P c = P (add b c) :=
    (eq_coneAdd_of_inner_eq_add (additive ..) (additive ..) (additive ..)).symm
  exact ⟨zero_mem, by grind, by grind⟩

end CatZeroCone
