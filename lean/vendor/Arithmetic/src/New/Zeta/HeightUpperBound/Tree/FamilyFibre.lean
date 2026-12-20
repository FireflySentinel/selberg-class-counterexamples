module

public import New.ModP.Saturation.HNFamily
public import New.Zeta.HeightUpperBound.QuadrantDiscs
public import New.Zeta.HeightUpperBound.Parameters

@[expose] public section

open Set Discrete CatZeroCone ModP ParabolicBundle FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound.HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] (S : HeightBoundParameters L)

theorem I_notMem : ↑(S.I : L) ∉ range (fourMarkedPoints L) :=
  coe_notMem_range_fourMarkedPoints (mod_cast S.I_sq)

variable {X : FiltrationCone L} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Δ]
  {D : SampleSpace → Δ} {y : Option (Fin 3) → CenteredFamily X Δ}

instance : NeZero S.ϖ := ⟨S.ϖ_pos.ne'⟩

variable (y) in

def fibre : CenteredFamily X Δ := hnFibreInUnit S.ϖ (fourMarkedPoints L) y (S.I : L)

theorem fibre_apply (hD : Uniform D) :
    S.fibre y D = hnFibreInUnit S.ϖ (fourMarkedPoints L) (y · D) (S.I : L) := by
  have pure (E) := isCentered_fibre_hnFiltration S.I_notMem (z := fun v => (S.ϖ • y v) E)
  simp [fibre, CenteredFamily.fibre_hnFiltration_apply_of_isCentered (X := X) _
    (fun g _ => isSymmetryAction_ofConst.fibre (.ofLocalPerm g) ..) hD]

theorem fibre_prod [Nonempty Γ] {x : Option (Fin 3) → CenteredFamily X Γ} :
    S.fibre (fun v => (x v).prod (y v)) = (S.fibre x).prod (S.fibre y) := by
  obtain ⟨E, D, hP⟩ := exists_uniform_pair Γ Δ
  refine CenteredFamily.eq_of_apply_eq (pair E D) ?_
  simp only [S.fibre_apply, hP, hP.fst, hP.snd, CenteredFamily.prod_pair hP, hnFibreInUnit,
    smul_coneAdd S.ϖ]
  rw [FiltrationCone.fibre_hnFiltration_coneAdd S.I_notMem hP.independent
    (fun _ => (CenteredFamily.dependsOnVar _ hP.fst).nnreal_smul _)
    fun _ => (CenteredFamily.dependsOnVar _ hP.snd).nnreal_smul _, smul_coneAdd]

theorem leAlong_fibre [AddCommGroup Γ] {x : Option (Fin 3) → CenteredFamily X Γ} {f : Δ → Γ}
    {δ : Option (Fin 3) → ℝ}
    (h : ∀ v, LeAlong f (x v) (y v) (δ v)) : LeAlong f (S.fibre x) (S.fibre y) (∑ v, δ v) := by
  intro E D hE
  rw [← CenteredFamily.prod_pair hE, ← CenteredFamily.prod_pair (hE.shear f), ← S.fibre_prod]
  grw [S.fibre_apply hE, S.fibre_apply (hE.shear f), dist_hnFibreInUnit_le, ← h _ hE]
  simp only [CenteredFamily.prod_pair, hE, hE.shear f, le_refl]

theorem inner_fibre_one : ⟪S.fibre y, 1⟫ = ∑ v, ⟪y v, 1⟫ :=
  inner_one_eq_sum fun _ hD _ => S.fibre_apply hD ▸ sum_inner_le_inner_hnFibreInUnit

theorem fibre_coneAdd_smul_one (a : Option (Fin 3) → ℝ≥0) :
    S.fibre (fun v => y v ∔ a v • 1) = S.fibre y ∔ (∑ v, a v) • 1 :=
  hnFibreInUnit_coneAdd_smul S.inner_fibre_one.le a

end HeightUpperBound.HeightBoundParameters
