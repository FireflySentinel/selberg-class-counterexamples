module

public import New.Model.Adelic.Main
public import New.ModP.ParabolicBundle.HNFiltration.Basic

@[expose] public section

open Filter ParabolicBundle CatZeroCone
open scoped NNReal

noncomputable section

instance (k : ℕ) : NeZero k.factorial := ⟨k.factorial_ne_zero⟩

theorem NNReal.factorial_pos (k : ℕ) : 0 < (k.factorial : ℝ≥0) := NeZero.pos _

theorem tendsto_factorial_hyperfilter :
    Tendsto (fun k : ℕ => (k.factorial : ℝ)) (hyperfilter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop

namespace ParabolicBundle

open RealFiltration (IsIntegralApproximation)

variable {K : Type} [Field K] {M : RankModule K}

instance : WeightCone K M (Ultrapower M.Filtration) where
  scale k := k.factorial
  scale_pos := NNReal.factorial_pos
  tendsto_scale := tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
  toUltralimit := id
  isConeEmbedding_toUltralimit := ⟨fun _ _ => rfl⟩

variable [Infinite K]

theorem LimitBundleFiltration.fibre_eq_limitFibre
    (ω : LimitBundleFiltration (Ultrapower M.Filtration)) (s : OnePoint K) :
    ω.fibre s = ω.limitFibre s :=
  LimitBundleFiltration.fibre_eq_of_limitFibre_eq rfl

theorem LimitBundleFiltration.norm_fibre
    (ω : LimitBundleFiltration (Ultrapower M.Filtration)) (s : OnePoint K) : ‖ω.fibre s‖ = ‖ω‖ := by
  rw [fibre_eq_limitFibre, norm_limitFibre]

theorem isIntegralApproximation_fibre_hnFiltration {ι : Type} [Fintype ι] (ν : ι ↪ OnePoint K) (s)
    {ξ : ι → Ultrapower M.Filtration} {w R : ι → _}
    (h : ∀ i, IsIntegralApproximation (·.factorial) (ξ i) (w i) (R i)) :
    IsIntegralApproximation (·.factorial) ((hnFiltration ν ξ).fibre s)
      (fun k => (harderNarasimhanFiltration ν (w · k)).fibre s) (∑ i, R i ·) := by
  rw [LimitBundleFiltration.fibre_eq_limitFibre]
  exact isIntegralApproximation_limitFibre ν s (z := ξ) h

end ParabolicBundle

variable {F : Type} [Field F] [NumberField F]

variable (F) in

structure FiltrationCone extends AdelicModel F

instance : CoeSort (FiltrationCone F) (Type 1) := ⟨(Ultrapower ·.M.Filtration)⟩
