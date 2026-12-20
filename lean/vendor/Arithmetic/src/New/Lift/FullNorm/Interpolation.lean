module

public import New.Lift.FullNorm.Rules

@[expose] public section

open NumberField Discrete CatZeroCone ModP ParabolicBundle DigitProfile MeasureTheory
  SpectralMeasure
open FiltrationCone Set
open scoped NNReal RealInnerProductSpace

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ} {a C : κ → DigitProfile}

namespace ModP.SpectralMeasure.PolynomialCoords

variable (P a) in

structure IsInterlacedWithSmallGaps : Prop where
  interlacedWithSmallGaps : P.IsChain Interlaced a
  hasSmallGaps : P.HasSmallGaps a

variable (P a C) in

def IsDegreeBalancedBy : Prop :=
  ∃ (ω : DigitProfile) (d : P.β → ℕ), (∀ x j μ, a x j μ ≠ 0 → μ ≤ ω j μ) ∧
    ∀ x, C (P.coord x) = (x.2 + d x.1 : ℝ≥0) • ω

omit [Fintype κ] in

theorem IsDegreeBalancedBy.rises (h : P.IsDegreeBalancedBy a C) : P.IsChain (· ≤ ·) C := fun i => by
  obtain ⟨ω, d, -, eq⟩ := h
  rw [eq, eq]
  exact smul_le_smul_of_nonneg_right (by simp) zero_le

theorem IsDegreeBalancedBy.forcesLocalParabolicDegree (h : P.IsDegreeBalancedBy a C)
    (compact : IsCompactlySupported a) :
    P.ForcesLocalParabolicDegree a (C ∘ P.rev) (P.orbitDegreeBound a + profileInner a C) := by
  obtain ⟨ω, d, le_step, eq⟩ := h
  obtain @⟨n, l, T, pos, inside⟩ := id compact
  let ω' := ω ⊓ onAllDigits (.ramp T.toNNReal)
  let low (x) := (P.order (P.rev x) : ℝ≥0) • ω'
  let D (x) :=
    (P.order x : ℝ≥0) • ω.excessOver (.ramp T.toNNReal) + (d (P.coord.symm x).1 : ℝ≥0) • ω
  have split : C = low ∘ P.rev + D := by
    ext1 x
    obtain ⟨x, rfl⟩ := P.coord.surjective x
    simp [eq, low, ω', D, ← add_assoc, ← smul_add, inf_add_excessOver, add_smul]
  have gaps : P.HasSmallGaps low := fun i j μ pos => by
    simp [low, ω', Fin.rev_castSucc, Fin.rev_succ, -Fin.val_rev, add_mul, Profile.ramp, pos.le]
  have D_rises : P.IsChain (· ≤ ·) D := fun i =>
    add_le_add (smul_le_smul_of_nonneg_right (by simp) zero_le) (by simp)
  have linear (x j μ) (ne : a x j μ ≠ 0) : (ω' j μ : ℝ) = μ := by
    simpa [ω', (inside x).ramp_eq pos j μ ne] using le_step x j μ ne
  have degree_eq : P.orbitDegreeBound a = profileInner a low - profileInner a (low ∘ P.rev) := by
    simp [orbitDegreeBound_eq linear, low, Function.comp_def]
  refine ⟨low, D, funext fun x => by simp [split], gaps, D_rises, ?_⟩
  rw [degree_eq, split, profileInner_add_right compact]
  linarith

end ModP.SpectralMeasure.PolynomialCoords

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → κ → 𝓞 F} {s : 𝓞 F}

theorem fibre_hnFiltration_eq_coneAdd
    (full : ∀ t : 𝓞 F, A.HasFullNorm a (P.chart t ∘ W)) (ha : P.IsInterlacedWithSmallGaps a)
    (hC : P.IsDegreeBalancedBy a C) (compact : IsCompactlySupported C) {u : A}
    (absorbs : A.AbsorbsTranslation C W (A.reduce u))
    (le : ⟪A.digitPoint a (P.chart s ∘ W), u⟫ ≤ profileInner a C) {ι : Type} [Fintype ι]
    {node : ι → 𝓞 F} {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) : letI ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
    (hnFiltration ν (·.elim u (ζ <| node ·))).fibre (s : F) = u ∔ (Fintype.card ι : ℝ≥0) • ζ s := by
  let ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
  let y (v : Option ι) := v.elim u (ζ <| node ·)
  set m := Fintype.card ι
  let d := P.orbitDegreeBound a
  let b (v : Option ι) := v.elim (d + profileInner a C) fun _ => profileInner a a
  have reversed : A.AbsorbsTranslation (C ∘ P.rev) (P.chart .infty ∘ W) (A.reduce u) :=
    absorbs.comp (P.chart .infty).toLinearMap (by simp [Pi.single_apply])
  have tests : ∀ v, IsLocalDegreeCondition P a W (v.elim .infty (node ·)) (b v) (y v)
    | none => by
      have contact : P.ForcesLocalParabolicDegree a (C ∘ P.rev) (d + profileInner a C) :=
        hC.forcesLocalParabolicDegree (full s).isCompactlySupported
      exact ⟨C ∘ P.rev, _, compact.comp P.rev, reversed, by simpa [b, y]⟩
    | some i =>
      (full (node i)).isLocalDegreeCondition_digitPoint ha.hasSmallGaps
  have norm_eq (t) : ‖ζ t‖ = profileNorm a := (full t).norm_eq
  let h := (hnFiltration ν y).fibre (s : F)
  have gain := calc ⟪ζ s, u⟫ + m * ‖ζ s‖ ^ 2
    _ ≤ profileInner a C + m * profileInner a a := by grw [le, (full s).norm_sq_eq]
    _ = ∑ v, b v - d := by simp [b, m, add_assoc]
    _ ≤ ⟪ζ s, h⟫ :=
      (full s).le_inner_fibre_hnFiltration integral off ha.interlacedWithSmallGaps tests
  have near : dist h u ≤ m * ‖ζ s‖ := by
    simpa [m, norm_eq] using dist_fibre_hnFiltration_elim_le (ζ <| node ·) (s : F) ν u
  exact eq_coneAdd_smul_of_dist_le near gain

theorem HasFullNorm.fibre_hnFiltration_eq_digitPoint {γ} (full : A.HasFullNorm (fun _ => γ) W)
    (le : ∀ x, a x ≤ γ) (C_le : ∀ x, C x ≤ γ) (ha : P.IsInterlacedWithSmallGaps a)
    (hC : P.IsDegreeBalancedBy a C) {ι : Type} [Fintype ι] {node : ι → 𝓞 F}
    {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) :
    (hnFiltration ν (fun v => A.digitPoint (v.elim C fun _ => a)
      (P.chart (v.elim 0 node : 𝓞 F) ∘ W))).fibre (s : F) =
      A.digitPoint (C + (Fintype.card ι : ℝ≥0) • a) (P.chart s ∘ W) := by
  let u := A.digitPoint C W
  let ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
  set m := (Fintype.card ι : ℝ≥0)
  have shifted (t : 𝓞 F) : A.digitPoint C (P.chart t ∘ W) = u :=
    A.digitPoint_linearMap full.dependsOnFinite (P.chart (.some t)).isUnit_det'.ne_zero
      (P.le_of_chart_ne_zero t hC.rises)
  have data : ∀ v : Option ι, A.digitPoint (v.elim C fun _ => a)
      (P.chart (v.elim 0 node : 𝓞 F) ∘ W) = v.elim u fun i => ζ (node i)
    | none => shifted _
    | some _ => rfl
  have full_a (t : 𝓞 F) : A.HasFullNorm a (P.chart t ∘ W) := (full.chart_comp _).of_le le
  have full_C : A.HasFullNorm C W := full.of_le C_le
  have sum_le (x) : C x + m • a x ≤ (1 + m) • γ := by grw [C_le, le, add_smul, one_smul]
  have full_sum : A.HasFullNorm (C + m • a) (P.chart s ∘ W) :=
    (full.chart_comp _).of_le_smul sum_le
  have product : ⟪ζ s, u⟫ = profileInner a C :=
    shifted s ▸ (full.chart_comp _).inner_digitPoint_of_le le C_le
  simp only [data]
  calc _ = u ∔ m • ζ s := fibre_hnFiltration_eq_coneAdd full_a ha hC full_C.isCompactlySupported
        full_C.absorbsTranslation product.le integral off
    _ = _ := by rw [full_sum.digitPoint_add, A.digitPoint_smul, shifted]

end FiltrationCone
