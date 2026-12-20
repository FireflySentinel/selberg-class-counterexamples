module

public import New.Model.Adelic.LocalPairing
public import Mathlib
public import Lib.Probability.Independent
public import Lib.Probability.SampleSpace
public import New.Foundations.RankModule.Continuity
public import Lib.ValuedLattice.RealFiltration.LimitMap
public import New.Foundations.Filtration.FiltrationPairing

@[expose] public section

open Discrete RealFiltration
open ValuedModule (IsDefinableFrom)
open scoped NNReal

namespace AdelicModel

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)

@[simp] theorem height_zero : A.height 0 = 0 := by simp [height, lovasz_zero]

theorem height_smul (t : ℝ≥0) (y : A.M.Filtration) : A.height (t • y) = t * A.height y := by
  rw [height, height, lovasz_smul, mul_neg]

theorem height_localPerm_smul (g : LocalPerm) (y : A.M.Filtration) :
    A.height (g • y) = A.height y := by
  have same (a) : A.boxDeg 0 ((g • y).step a) = A.boxDeg 0 (y.step a) := A.boxDeg_action g
  simp only [height, lovasz, same]

open Finset in

theorem exists_height_truncate_le : ∃ C, ∀ {y : A.M.Filtration} {ρ}, y.HasIntegerJumps ρ →
    ∀ R : ℕ, A.height (y.truncate R) ≤ A.height y + C * (ρ + R) := by
  let χ : A.M.Sub Unit → ℝ := A.boxDeg 0
  obtain ⟨C, le⟩ : ∃ C, ∀ S, χ S ≤ C := A.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.1
  let D := C + |χ ⊤|
  refine ⟨2 * D, fun {y ρ} hy R => ?_⟩
  have near (a) : χ (y.step a) ≤ χ ((y.truncate R).step a) + D := by
    grind [step_truncate, boxDeg_bot, le ⊥, le (y.step a)]
  have cut : (y.truncate R).HasIntegerJumps (ρ + R) := (hy.truncate R).mono le_add_self
  have integrals : lovasz χ y ≤ lovasz χ (y.truncate R) + 2 * D * (ρ + R) := by
    grw [(hy.mono le_self_add).lovasz_eq_sum (R := ρ + R) A.boxDeg_bot,
      cut.lovasz_eq_sum A.boxDeg_bot, sum_le_sum fun j _ => near _]
    simp [sum_add_distrib]
    linarith
  unfold height
  linarith

variable {A} {y y' : A.M.Filtration}

end AdelicModel
