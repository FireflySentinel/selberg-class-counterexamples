module

public import New.Foundations.RankModule.Dimension
public import New.ModP.Family.Lattice
public import New.ModP.SpectralMeasure.Vector

@[expose] public section

open Function Discrete CatZeroCone Matrix ValuedModule MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile} {σ τ : Type} [Fintype σ] [Fintype τ]

local notation "R" => ZMod (p ^ n)

local notation "T" => S.piFiltration n fun _ => DigitProfile.onAllDigits δ

variable (S n δ σ) in

@[ext] structure FamilyBelow where
  family : CenteredFamily W.M.Filtration (σ → R)
  [isSelfAbsorbing : family.IsSelfAbsorbing]
  le : family ≤ T

attribute [instance] FamilyBelow.isSelfAbsorbing

def FamilyBelow.hom (x : FamilyBelow S n δ σ) (y : FamilyBelow S n δ τ) :
    Submodule R (Matrix τ σ R) := AddSubgroup.toZModSubmodule _
  { carrier := {M | LeAlong M.vecMulLinear x.family y.family}
    zero_mem' := LeAlong.zero.congr (by simp)
    add_mem' hM hN := (LeAlong.add hM hN).congr (by simp)
    neg_mem' hM := (LeAlong.neg hM).congr (by simp) }

theorem FamilyBelow.mem_hom_iff {x : FamilyBelow S n δ σ} {y : FamilyBelow S n δ τ}
    {M : Matrix τ σ R} : M ∈ x.hom y ↔ LeAlong M.vecMulLinear.toAddMonoidHom x.family y.family :=
  .rfl

variable (S n δ) in

def SpectralMeasure.characters : ValuedModule R where
  Obj ι _ := FamilyBelow S n δ ι
  hom := FamilyBelow.hom
  mapSup x M y := ⟨x.family.joinAlong y.family M.vecMulLinear.toAddMonoidHom, by
    have top : (T).LeAlong M.vecMulLinear T := S.piFiltration_leAlong _ fun _ _ _ => le_rfl
    exact joinAlong_leAlong (.of_le_left x.le top) y.le⟩
  infComap x M y := ⟨x.family.meetAlong y.family M.vecMulLinear.toAddMonoidHom, meetAlong_le x.le⟩
  val x := ⟪x.family, 1⟫
  nonempty _ _ := ⟨⟨0, zero_le _⟩⟩
  one_mem x := LeAlong.congr le_self (by simp)
  mul_mem hN hM := (LeAlong.trans (FamilyBelow.mem_hom_iff.1 hM) hN).congr (by simp)
  mem_mapSup := joinAlong_leAlong_iff.trans
    (by simp [FamilyBelow.hom, comp_def, funext (vecMulLinear_apply _)])
  mem_infComap := FamilyBelow.mem_hom_iff.trans <| leAlong_meetAlong_iff.trans
    (by simp [FamilyBelow.hom, comp_def, funext (vecMulLinear_apply _)])
  modular x M y := (add_comm ..).trans (mass_meetAlong_add_mass_joinAlong x.family y.family _)
  eq_of_val_le h le := FamilyBelow.ext (eq_of_le_of_inner_one_le (LeAlong.congr h (by simp)) le)

variable {x x' : (S.characters n δ).Sub σ} {y : (S.characters n δ).Sub τ}
  {M : Matrix τ σ (ZMod (p ^ n))}

variable (x) in

def _root_.ValuedModule.Sub.family : CenteredFamily W.M.Filtration (σ → R) := FamilyBelow.family x

instance : x.family.IsSelfAbsorbing := FamilyBelow.isSelfAbsorbing x

theorem family_le : x.family ≤ T := FamilyBelow.le x

theorem family_injective : Injective (Sub.family : (S.characters n δ).Sub σ → _) :=
  fun _ _ => FamilyBelow.ext

theorem exists_family_eq {u : CenteredFamily W.M.Filtration (σ → R)} [u.IsSelfAbsorbing]
    (le : u ≤ T) : ∃ x : (S.characters n δ).Sub σ, x.family = u := ⟨FamilyBelow.mk u le, rfl⟩

theorem mem_hom_iff_leAlong : M ∈ x.hom y ↔ LeAlong M.vecMulLinear x.family y.family :=
  .rfl

theorem le_iff_family_le : x ≤ x' ↔ x.family ≤ x'.family := by
  classical
  rw [← Sub.one_mem_hom_iff_le, mem_hom_iff_leAlong]
  exact ⟨(·.congr (by simp)), (·.congr (by simp))⟩

instance (ι) [Fintype ι] : BoundedOrder ((S.characters n δ).Sub ι) where
  top := FamilyBelow.mk _ le_self
  le_top _ := le_iff_family_le.2 family_le
  bot := FamilyBelow.mk 0 (zero_le _)
  bot_le _ := le_iff_family_le.2 (zero_le _)

theorem val_eq : val x = ⟪x.family, 1⟫ := rfl

theorem family_bot : (⊥ : (S.characters n δ).Sub σ).family = 0 := rfl

theorem family_top : (⊤ : (S.characters n δ).Sub σ).family = T := rfl

theorem family_map_eq_comap (hM : IsBalanced M.vecMulLinear.toAddMonoidHom) :
    (x.map M).family = x.family.comap _ hM :=
  restrict_eq_comap (x := x.family) hM

attribute [irreducible] Sub.family SpectralMeasure.characters

end ModP
