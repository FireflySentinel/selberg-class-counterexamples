module

public import New.Model.Gaussian.Layout.TwistedProduct

@[expose] public section

open Real Gaussian Layout TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)

namespace Tensor.GeodesicFunctional

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] (S T : NonemptyCompacts Plane)

variable {S T} in

theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
  let bit := discreteOn S Bool
  have le := calc exp (F.ghzRateOn (S ⊔ T) * log (card Bool))
    _ ≤ (bit.refineByFibres id T).size F 1 :=
        exp_le_size F fun _ mem _ _ ⟨old, new⟩ => mem.elim old new
    _ ≤ bit.size F 1 * exp ((F.ghzRateOn T - F.ghzRateOn I) * log (card Bool)) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ mem _ _ known => known (left mem)) right
  simpa [bit, size_discreteOn, ← exp_add, ← add_mul, log_pos, ← add_sub_assoc,
    le_sub_iff_add_le] using le

theorem add_ghzRateOn_le_of_concave {Q : NonemptyCompacts Plane}
    (second : ∀ S, F.ghzRateOn (S + Q + Q) + F.ghzRateOn S ≤ 2 * F.ghzRateOn (S + Q)) :
    F.ghzRateOn S + F.ghzRateOn Q ≤ F.ghzRateOn (S + Q) := by
  set V := F.ghzRateOn
  have steps (n : ℕ) (S) : V (S + (n : ℝ) • Q) ≤ V S + n * (V (S + Q) - V S) := by
    induction n generalizing S with
    | zero => simp
    | succ n ih =>
      have split : S + (1 + n : ℝ) • Q ≤ S + Q + (n : ℝ) • Q := by
        grw [add_smul_le, one_smul, add_assoc]
      rw [n.cast_succ, add_comm _ (1 : ℝ)]
      linear_combination F.ghzRateOn_mono split + ih (S + Q) + (n : ℝ) * second S
  obtain ⟨p, hp⟩ := S.nonempty
  have contains (n : ℕ) : n * V Q ≤ V (S + (n : ℝ) • Q) := by
    grw [← F.ghzRateOn_smul Q n.cast_nonneg, ← F.ghzRateOn_singleton_add _ p, singleton_le_iff.2 hp]
  exact le_of_forall_nat_mul_le_add (c := V S) fun n => by linarith [steps n S, contains n]

theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T := by
  set V := F.ghzRateOn
  induction T using induction_of_isClosed generalizing S with
  | closed => simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S => isClosed_eq (by fun_prop) (by fun_prop)
  | point => simp [V, add_comm S]
  | union T hT T' hT' =>
    set Q := T ⊔ T'
    refine (F.ghzRateOn_add_le S Q).antisymm (F.add_ghzRateOn_le_of_concave S fun S => ?_)
    have submodular : V (S + Q + Q) + V (S + T + T') ≤ V (S + Q + T) + V (S + Q + T') := by
      have left : S + T + T' ≤ S + Q + T := by grw [add_right_comm, show T' ≤ Q from le_sup_right]
      have right : S + T + T' ≤ S + Q + T' := by grw [show T ≤ Q from le_sup_left]
      exact add_sup (S + Q) T T' ▸ F.ghzRateOn_submodular left right
    simp only [hT, hT'] at submodular
    linarith

end Tensor.GeodesicFunctional
