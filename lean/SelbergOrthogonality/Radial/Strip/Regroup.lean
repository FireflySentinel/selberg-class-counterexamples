module

public import SelbergOrthogonality.Radial.Sum

@[expose] public section

noncomputable section
open Real Set Finset
namespace Selberg.Radial
open Selberg.Interpolation

variable {D : Levels} {Ps : ℝ}

open Classical in
def bfam (f : Idx D Ps → ℂ) (x : ℕ × ℕ × ℕ) : ℂ :=
  if h : D.Retained (Ps * 2 ^ x.1) x.2.1 x.2.2 then f ⟨some x, h⟩ else 0

def scaleSum (f : Idx D Ps → ℂ) (m : ℕ) : ℂ :=
  ∑ i ∈ range (D.M + 1), ∑ j ∈ range (D.count (Ps * 2 ^ m) i), bfam f (m, i, j)

theorem bfam_zero {f : Idx D Ps → ℂ} {m i j : ℕ} (h : ¬ D.Retained (Ps * 2 ^ m) i j) :
    bfam f (m, i, j) = 0 := by
  unfold bfam
  rw [dite_eq_right h]

theorem hasSum_fiber (f : Idx D Ps → ℂ) (m : ℕ) :
    HasSum (fun p : ℕ × ℕ => bfam f (m, p)) (scaleSum f m) := by
  classical
  set B := ∑ i ∈ range (D.M + 1), D.count (Ps * 2 ^ m) i
  have hcB : ∀ i ∈ range (D.M + 1), D.count (Ps * 2 ^ m) i ≤ B := fun i hi =>
    Finset.single_le_sum (f := fun i => D.count (Ps * 2 ^ m) i) (fun _ _ => Nat.zero_le _) hi
  have hz : ∀ p ∉ range (D.M + 1) ×ˢ range B, bfam f (m, p) = 0 := by
    rintro ⟨i, j⟩ hp
    refine bfam_zero fun h => hp ?_
    have hi : i ∈ range (D.M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)
    exact Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr
      ((retained_lt h).trans_le (hcB i hi))⟩
  have e : scaleSum f m = ∑ p ∈ range (D.M + 1) ×ˢ range B, bfam f (m, p) := ?_
  · rw [e]; exact hasSum_sum_of_ne_finset_zero hz
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr
    ((Finset.mem_range.mp hj).trans_le (hcB i hi))) fun j _ hj => bfam_zero fun h => hj ?_
  exact Finset.mem_range.mpr (retained_lt h)

theorem hasSum_scales {f : Idx D Ps → ℂ} {X : ℂ} (hf : HasSum f X) :
    HasSum (scaleSum f) (X - f (inone D Ps)) := by
  classical
  set F : Option (ℕ × ℕ × ℕ) → ℂ := fun x => if h : valid D Ps x then f ⟨x, h⟩ else 0
  have h1 : HasSum F X := by
    have hc : F ∘ Subtype.val = f := funext fun o => by
      simp only [F, Function.comp_apply, dite_eq_left o.2]
    rw [← (Subtype.val_injective (p := valid D Ps)).hasSum_iff]
    · rw [hc]; exact hf
    · intro x hx
      simp only [F]
      rw [dite_eq_right]
      intro h
      exact hx ⟨⟨x, h⟩, rfl⟩
  set G : Option (ℕ × ℕ × ℕ) → ℂ := fun x => F x - if x = none then f (inone D Ps) else 0
  have h2 : HasSum G (X - f (inone D Ps)) := h1.sub (hasSum_ite_eq none (f (inone D Ps)))
  have h3 : HasSum (G ∘ some) (X - f (inone D Ps)) := by
    rw [(Option.some_injective _).hasSum_iff]
    · exact h2
    · intro x hx
      cases x with
      | none =>
        simp only [G, F]
        rw [dite_eq_left (show valid D Ps none from trivial), ite_eq_left trivial]
        exact sub_self _
      | some y => exact absurd ⟨y, rfl⟩ hx
  have h4 : G ∘ some = bfam f := funext fun x => by
    show F (some x) - (if some x = none then f (inone D Ps) else 0) = bfam f x
    rw [ite_eq_right (Option.some_ne_none x), sub_zero]
    simp only [F, bfam]
    by_cases h : D.Retained (Ps * 2 ^ x.1) x.2.1 x.2.2
    · rw [dite_eq_left (show valid D Ps (some x) from h), dite_eq_left h]
    · rw [dite_eq_right (show ¬ valid D Ps (some x) from h), dite_eq_right h]
  rw [h4] at h3
  exact h3.prod_fiberwise (hasSum_fiber f)

end Selberg.Radial
