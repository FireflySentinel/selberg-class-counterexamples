module

public import New.Lift.DigitPoint.ParabolicDegree
public import New.ModP.DigitProfile.Window

@[expose] public section

open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  {a c : κ → DigitProfile}

namespace FiltrationCone

section TaylorCoords

omit [NumberField F]

export SpectralMeasure (linearPolynomialCoords)

abbrev taylorCoordsAt (s : OnePoint (𝓞 F)) : (κ ⊕ κ → 𝓞 F) ≃ₗ[𝓞 F] κ ⊕ κ → 𝓞 F :=
  (linearPolynomialCoords κ).chart s

abbrev line (s : OnePoint (𝓞 F)) : (κ ⊕ κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F :=
  .funLeft _ _ .inl ∘ₗ (taylorCoordsAt s).toLinearMap

end TaylorCoords

variable (a c) in

structure IsPencilProfile : Prop where
  compact : IsCompactlySupported a
  interlaced : ∀ x, Interlaced (a x) (c x)

namespace IsPencilProfile

variable (h : IsPencilProfile a c)
include h

section

omit [Fintype κ]

theorem le : c ≤ a := fun x => (h.interlaced x).le

theorem compact_right : IsCompactlySupported c := h.compact.of_le h.le

theorem ne_zero {x i μ} (ne : a x i μ ≠ c x i μ) : a x i μ ≠ 0 :=
  (((h.interlaced x).le i μ).lt_of_ne' ne).ne_bot

theorem pos_of_ne {x i μ} (ne : a x i μ ≠ c x i μ) : 0 < μ :=
  let ⟨pos, inside⟩ := h.compact
  let ⟨_, lo_lt, _⟩ := (inside x).mem_box (h.ne_zero ne)
  pos.trans lo_lt

end

theorem isCompactlySupported : IsCompactlySupported (Sum.elim a c) :=
  h.compact.sumElim h.compact_right

def gapIntegral : (κ → DigitProfile) →ₗ[ℝ≥0] ℝ where
  toFun b := profileInner a b - profileInner c b
  map_add' b b' := by
    rw [profileInner_add_right h.compact, profileInner_add_right h.compact_right]
    ring
  map_smul' t b := by simp [profileInner_smul_right, NNReal.smul_def, mul_sub]

theorem gapIntegral_one : h.gapIntegral 1 = profileMass a - profileMass c := rfl

theorem gapIntegral_mono {b b' : κ → DigitProfile}
    (le : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ b' x i μ) : h.gapIntegral b ≤ h.gapIntegral b' :=
  profileInner_sub_le_sub h.compact h.le le

abbrev gapWeight (t : ℝ≥0) : ℝ := h.gapIntegral fun _ => onAllDigits (.ramp t)

theorem mul_profileMass_le_add_gapWeight {t : ℝ≥0} (below : ∀ x i μ, a x i μ ≠ c x i μ → t ≤ μ) :
    t * profileMass a ≤ t * profileMass c + h.gapWeight t := by
  have le : h.gapIntegral (t • 1) ≤ h.gapWeight t := h.gapIntegral_mono fun x i μ ne => by
    simp [Profile.ramp, ← NNReal.coe_le_coe, below x i μ ne]
  rwa [map_smul, gapIntegral_one, smul_sub, sub_le_iff_le_add'] at le

theorem orbitDegreeBound_le_gapWeight {t : ℝ≥0}
    (above : ∀ x i μ, a x i μ ≠ c x i μ → μ ≤ t) :
    (linearPolynomialCoords κ).orbitDegreeBound (Sum.elim a c) ≤ h.gapWeight t := by
  obtain @⟨n, l, T, pos, inside⟩ := h.isCompactlySupported
  calc
    _ = h.gapWeight T.toNNReal := by
      rw [SpectralMeasure.PolynomialCoords.orbitDegreeBound_eq (ω := onAllDigits (.ramp _))
        fun x => (inside x).ramp_eq pos]
      simp [gapWeight, gapIntegral, profileInner, logInner_smul_right]
    _ ≤ h.gapWeight t := h.gapIntegral_mono fun x i μ ne => by
      simp [Profile.ramp, Real.toNNReal_le_iff_le_coe.2 (above x i μ ne)]

theorem forcesLocalParabolicDegree {e b : κ → DigitProfile}
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) :
    (linearPolynomialCoords κ).ForcesLocalParabolicDegree (Sum.elim a c) (Sum.elim e 0)
      (profileInner c e + h.gapIntegral b) := by
  obtain ⟨t, bounded⟩ := exists_le_smul_one b
  let low (x) := e x ⊓ onAllDigits (.ramp t)
  let high (x) := (e x).excessOver (.ramp t)
  have split : e = low + high := funext fun x => (inf_add_excessOver ..).symm
  have small : (linearPolynomialCoords κ).HasSmallGaps (Sum.elim low 0) :=
    .linear fun x i μ pos => by simp [low, Profile.ramp, pos.le]
  have le (x i μ) (ne : a x i μ ≠ c x i μ) : b x i μ ≤ low x i μ := by
    simpa [low, Profile.ramp, gap x i μ ne, Real.le_toNNReal_iff_coe_le (h.pos_of_ne ne).le]
      using bounded x i μ
  have value := calc profileInner c e + h.gapIntegral b
    _ ≤ profileInner c e + (profileInner a low - profileInner c low) :=
        add_le_add_right (h.gapIntegral_mono le) _
    _ = profileInner a low + profileInner c high := by
        rw [split, profileInner_add_right h.compact_right]
        ring
    _ = profileInner (Sum.elim a c) (Sum.elim low 0) +
        profileInner (Sum.elim a c) (Sum.elim 0 high) := by simp
  refine ⟨Sum.elim low 0, Sum.elim 0 high, ?_, small, .linear fun _ => zero_le, value⟩
  ext1 (x | x) <;> simp [split]

end IsPencilProfile

variable {t : ℝ≥0}

variable (a c t) in

def cutBelow (x : κ) : DigitProfile :=
  Profile.indicator 1 (Set.Ioi t) measurableSet_Ioi • a x +
    Profile.indicator 1 (Set.Iic t) measurableSet_Iic • c x

section Cut

omit [Fintype κ]

theorem cutBelow_apply (x i μ) : cutBelow a c t x i μ = if t < μ then a x i μ else c x i μ := by
  cases lt_or_ge (t : ℝ) μ <;> simp [cutBelow, *]

theorem lt_and_ne_of_cutBelow_ne {x i μ} (ne : cutBelow a c t x i μ ≠ c x i μ) :
    t < μ ∧ a x i μ ≠ c x i μ := by grind [cutBelow_apply]

theorem cutBelow_mem_Icc (le : c ≤ a) : cutBelow a c t ∈ Set.Icc c a := by
  constructor <;> intro x i μ <;> grind [cutBelow_apply, le x i μ]

end Cut

theorem HasFullNorm.tendsto_digitPoint_cutBelow {V} (h : A.HasFullNorm a V) (le : c ≤ a)
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → t < μ) :
    Tendsto (fun s => A.digitPoint (cutBelow a c s) V) (𝓝[>] t) (𝓝 (A.digitPoint a V)) := by
  refine h.tendsto_digitPoint (fun _ => (cutBelow_mem_Icc le).2) le_rfl
    (.of_forall fun μ x i => ?_)
  obtain eq | ne := eq_or_ne (a x i μ) (c x i μ)
  · simp [cutBelow_apply, eq]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [NNReal.continuous_coe.continuousWithinAt.eventually_lt_const (gap x i μ ne)]
      with s lt using by simp [cutBelow_apply, lt]

end FiltrationCone
