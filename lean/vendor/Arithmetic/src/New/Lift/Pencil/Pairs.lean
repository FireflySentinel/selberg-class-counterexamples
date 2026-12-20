module

public import New.Lift.Pencil.Profiles

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP DigitProfile ParabolicBundle
  MeasureTheory LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone.IsPencilProfile

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F}
  {s : OnePoint (𝓞 F)} {y : A} {t ε : ℝ≥0} (ha : IsPencilProfile a c)
include ha

theorem isCondition_of_absorbsTranslation {e b : κ → DigitProfile}
    (compact : IsCompactlySupported e)
    (absorbs : A.AbsorbsTranslation e (line s ∘ W) (A.reduce y))
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) {β}
    (le : β + ε * profileNorm e ≤ profileInner c e + ha.gapIntegral b) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s β y ε := by
  let C := Sum.elim e (0 : κ → _)
  have top : A.AbsorbsTranslation C (taylorCoordsAt s ∘ W) (A.reduce y) :=
    absorbs.of_forall_eq (Sum.rec (fun x _ => ⟨x, rfl, rfl⟩) (by simp [C]))
  have value : (linearPolynomialCoords κ).ForcesLocalParabolicDegree (Sum.elim a c) C
      (profileInner c e + ha.gapIntegral b) := ha.forcesLocalParabolicDegree gap
  have norm_eq : profileNorm C = profileNorm e := by simp [C, profileNorm]
  exact ⟨C, _, compact.sumElim (compact.of_le zero_le), top, value.mono (by simpa [norm_eq])⟩

theorem isCondition_smul_of_eq_one {e : κ → DigitProfile}
    (compact : IsCompactlySupported e) (one : ∀ x, (a x).IsSupportedIn (e x))
    (absorbs : A.AbsorbsTranslation e (line s ∘ W) (A.reduce y)) {β}
    (le : β + t * (ε * profileNorm e) ≤ t * profileMass c + ha.gapWeight t) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s β (t • y) ε := by
  have scaled : A.AbsorbsTranslation (t • e) (line s ∘ W) (A.reduce (t • y)) :=
    A.isConeEmbedding_reduce.map_smul .. ▸ absorbs.smul t
  let b := onAllDigits (.ramp t)
  have gap (x i μ) (ne : a x i μ ≠ c x i μ) : b i μ ≤ (t • e) x i μ ∧ b i μ ≤ μ := by
    simp [b, one x (ha.ne_zero ne), Profile.ramp, (ha.pos_of_ne ne).le]
  have mass_eq : profileInner c e = profileMass c :=
    profileInner_eq_profileMass fun x => (one x).of_le (ha.le x)
  refine ha.isCondition_of_absorbsTranslation (compact.smul t) scaled gap ?_
  rwa [profileNorm_smul, profileInner_smul_right, mass_eq, mul_left_comm]

end FiltrationCone.IsPencilProfile
