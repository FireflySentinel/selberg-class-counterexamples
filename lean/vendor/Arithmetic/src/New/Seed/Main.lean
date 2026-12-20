module

public import New.Seed.VertexReduction.Main
public import New.Seed.Diagonalization.NoVertexReduction

@[expose] public section

namespace PlaneNet

open Tensor

variable {K : Type} [Field K] [NumberField K]

open Filter in

theorem reducesVertices_of_not_hasNonTreeFunctional (h : ¬HasNonTreeFunctional K) {g : ℕ}
    (hg : 2 ≤ g) :
    ∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_reducesVertices_mul h hg),
    eventually_gt_atTop 0] with t round pos l
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact fun V => ⟨0, pos, ![], fun I e 𝒟 _ => ⟨𝒟, fun x => by simp⟩⟩
  | succ l ih =>
    have wide : t ≤ 16 ^ l * t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ' 16, mul_assoc]
    exact round _ wide ih

variable (K) in

theorem hasNonTreeFunctional : HasNonTreeFunctional K := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)

end PlaneNet
