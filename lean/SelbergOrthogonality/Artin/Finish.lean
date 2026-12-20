module

public import SelbergOrthogonality.Artin.RH
public import SelbergOrthogonality.Artin.TwistsData
public import SelbergOrthogonality.TwistPrimitive.MovingMain
public import SelbergOrthogonality.Artin.MovingAvoid

@[expose] public section

noncomputable section

open MeasureTheory

namespace Selberg.Artin

theorem exists_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ] {κ : Type*}
    [Countable κ] {p : κ → Ω → Prop} (h : ∀ k, ∀ᵐ y ∂μ, p k y) : ∃ y, ∀ k, p k y :=
  (ae_all_iff.mpr h).exists

instance : Countable PrimChar := primChar_inj.countable

theorem ae_cube {ι : Type*} [Countable ι] :
    ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), y ∈ Explicit.cube ι := by
  rw [ae_iff]
  have e : {y | ¬ y ∈ Explicit.cube ι} = ⋃ i, Function.eval i ⁻¹' {t : ℝ | 1 < |t|} := by
    ext y; simp [Explicit.cube]
  rw [e]
  refine measure_iUnion_null fun i => ?_
  rw [(measurePreserving_eval_infinitePi (fun _ : ι => unif) i).measure_preimage
    (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet, unif_apply]
  have : Set.Icc (-1 : ℝ) 1 ∩ {t : ℝ | 1 < |t|} = ∅ := by
    ext t
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact absurd (abs_le.2 ⟨h1, h2⟩) (not_le.2 h3)
    · intro h
      exact h.elim
  rw [this, measure_empty, mul_zero]

theorem exists_point {ι : Type} [Countable ι] [DecidableEq ι] {α : Type*}
    (τ : (ι → ℝ) → α) (Fc : α → Coeff) (X : PrimChar → Prop) (Q : PrimChar → (ι → ℝ) → Prop)
    (hQ : ∀ χ, X χ → ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), Q χ y)
    (H : ∀ χ, X χ → Explicit.Moving ι)
    (hH : ∀ χ (hχ : X χ), ∀ y ∈ Explicit.cube ι, (H χ hχ).F y = twist (Fc (τ y)) χ) :
    ∃ y ∈ Explicit.cube ι, ∀ χ, X χ → Q χ y ∧ PrimitiveFunction (twist (Fc (τ y)) χ) := by
  have hp : ∀ χ : PrimChar, ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif),
      y ∈ Explicit.cube ι ∧ ∀ hχ : X χ, Q χ y ∧ PrimitiveFunction (twist (Fc (τ y)) χ) := by
    intro χ
    by_cases hχ : X χ
    · filter_upwards [ae_cube, hQ χ hχ, Explicit.Moving.ae_primitive (H χ hχ)] with y hy hq hP
      exact ⟨hy, fun _ => ⟨hq, hH χ hχ y hy ▸ hP⟩⟩
    · filter_upwards [ae_cube] with y hy
      exact ⟨hy, fun h => absurd h hχ⟩
  obtain ⟨y, hy⟩ := exists_of_ae hp
  exact ⟨y, (hy PrimChar.one).1, fun χ hχ => (hy χ).2 hχ⟩

theorem exists_primitive {ι : Type} [Countable ι] [DecidableEq ι] {α : Type*}
    (τ : (ι → ℝ) → α) (good : α → Prop) (hgood : ∀ y ∈ Explicit.cube ι, good (τ y))
    (Fc : α → Coeff) (X : PrimChar → Prop) (Q : PrimChar → α → Prop)
    (hQ : ∀ χ, X χ → ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), Q χ (τ y))
    (H : ∀ χ, X χ → Explicit.Moving ι)
    (hH : ∀ χ (hχ : X χ), ∀ y ∈ Explicit.cube ι, (H χ hχ).F y = twist (Fc (τ y)) χ) :
    ∃ a, good a ∧ ∀ χ, X χ → Q χ a ∧ PrimitiveFunction (twist (Fc a) χ) := by
  obtain ⟨y, hy, h⟩ := exists_point τ Fc X (fun χ y => Q χ (τ y)) hQ H hH
  exact ⟨τ y, hgood y hy, h⟩

theorem exists_primitive3 {ι : Type} [Countable ι] [DecidableEq ι] {α : Type*}
    (τ : (ι → ℝ) → α) (good : α → Prop) (hgood : ∀ y ∈ Explicit.cube ι, good (τ y))
    (Fc : α → Coeff) (X : PrimChar → Prop) (H : ∀ χ, X χ → Explicit.Moving ι)
    (hH : ∀ χ (hχ : X χ), ∀ y ∈ Explicit.cube ι, (H χ hχ).F y = twist (Fc (τ y)) χ) :
    ∃ a : Fin 3 → α, (∀ i, good (a i)) ∧
      (∀ i j, i ≠ j → ∀ χ, X χ → twist (Fc (a i)) χ ≠ twist (Fc (a j)) χ) ∧
      ∀ i χ, X χ → PrimitiveFunction (twist (Fc (a i)) χ) := by
  obtain ⟨y₁, hy₁, h₁⟩ := exists_point τ Fc X (fun _ _ => True)
    (fun _ _ => ae_of_all _ fun _ => trivial) H hH
  obtain ⟨y₂, hy₂, h₂⟩ := exists_point τ Fc X
    (fun χ y => ∀ hχ : X χ, y ∈ Explicit.cube ι → (H χ hχ).F y ≠ (H χ hχ).F y₁)
    (fun χ hχ => by
      filter_upwards [Explicit.Moving.ae_ne_at (H χ hχ) hy₁] with y hy
      exact fun _ => hy) H hH
  obtain ⟨y₃, hy₃, h₃⟩ := exists_point τ Fc X
    (fun χ y => ∀ hχ : X χ, y ∈ Explicit.cube ι →
      (H χ hχ).F y ≠ (H χ hχ).F y₁ ∧ (H χ hχ).F y ≠ (H χ hχ).F y₂)
    (fun χ hχ => by
      filter_upwards [Explicit.Moving.ae_ne_at (H χ hχ) hy₁,
        Explicit.Moving.ae_ne_at (H χ hχ) hy₂] with y h1 h2
      exact fun _ hy => ⟨h1 hy, h2 hy⟩) H hH
  have d21 : ∀ χ, X χ → twist (Fc (τ y₂)) χ ≠ twist (Fc (τ y₁)) χ := fun χ hχ => by
    rw [← hH χ hχ y₂ hy₂, ← hH χ hχ y₁ hy₁]
    exact (h₂ χ hχ).1 hχ hy₂
  have d31 : ∀ χ, X χ → twist (Fc (τ y₃)) χ ≠ twist (Fc (τ y₁)) χ := fun χ hχ => by
    rw [← hH χ hχ y₃ hy₃, ← hH χ hχ y₁ hy₁]
    exact ((h₃ χ hχ).1 hχ hy₃).1
  have d32 : ∀ χ, X χ → twist (Fc (τ y₃)) χ ≠ twist (Fc (τ y₂)) χ := fun χ hχ => by
    rw [← hH χ hχ y₃ hy₃, ← hH χ hχ y₂ hy₂]
    exact ((h₃ χ hχ).1 hχ hy₃).2
  refine ⟨![τ y₁, τ y₂, τ y₃], fun i => ?_, fun i j hij χ hχ => ?_, fun i χ hχ => ?_⟩
  · fin_cases i
    · exact hgood y₁ hy₁
    · exact hgood y₂ hy₂
    · exact hgood y₃ hy₃
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact (d21 χ hχ).symm
    · exact (d31 χ hχ).symm
    · exact d21 χ hχ
    · exact (d32 χ hχ).symm
    · exact d31 χ hχ
    · exact d32 χ hχ
  · fin_cases i
    · exact (h₁ χ hχ).2
    · exact (h₂ χ hχ).2
    · exact (h₃ χ hχ).2

theorem rh_theorem_of (h : RankinSelbergInput)
    (h5 : ∀ d (hd : 5 ≤ d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : ℕ → ℝ,
      RHData d L (fun χ => χ.q = 1) ((rhTypes d hd).Fc τ) ((rhTypes d hd).alp τ) ∧
        ∀ χ : PrimChar, χ.q = 1 → PrimitiveFunction (twist ((rhTypes d hd).Fc τ) χ))
    (h9 : ∀ d (hd : 9 ≤ d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : ℕ → ℝ,
      RHData d L (fun _ => True) ((rhTypes d (by omega)).Fc τ) ((rhTypes d (by omega)).alp τ) ∧
        ∀ χ : PrimChar, PrimitiveFunction (twist ((rhTypes d (by omega)).Fc τ) χ)) :
    RHTheorem := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨L₀, hL⟩ := h5 d hd
    refine ⟨L₀, fun L hL' => ?_⟩
    obtain ⟨τ, hD, hP⟩ := hL L hL'
    exact rhConclusion_of_data h (by omega) (X := fun χ => χ.q = 1) rfl hD hP
  · obtain ⟨L₀, hL⟩ := h9 d hd
    refine ⟨L₀, fun L hL' => ?_⟩
    obtain ⟨τ, hD, hP⟩ := hL L hL'
    exact rhConclusion_of_data h (by omega) trivial hD fun χ _ => hP χ

theorem twists_theorem_of (h : RankinSelbergInput)
    (hT : ∀ d (hd : 11 ≤ d), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ τ : Fin 3 → ℕ → ℝ,
      (∀ i, ArtinGood d L hd (τ i)) ∧
        (∀ i j, i ≠ j → ∀ χ : PrimChar,
          twist ((artinTypes d hd).Fc (τ i)) χ ≠ twist ((artinTypes d hd).Fc (τ j)) χ) ∧
        ∀ i (χ : PrimChar), PrimitiveFunction (twist ((artinTypes d hd).Fc (τ i)) χ)) :
    Selberg.TwistsData := by
  intro d hd
  obtain ⟨L₀, hL⟩ := hT d hd
  refine ⟨L₀, fun L hL' => ?_⟩
  obtain ⟨τ, hG, hdist, hP⟩ := hL L hL'
  obtain ⟨hR, hA, hS⟩ := twistsData_of hd hG
  exact Automorphic.twists_of h (by omega) (fun i => twLP hd L (τ i)) hR hdist
    (fun i χ => ⟨hP i χ, hA i χ⟩) hS

end Selberg.Artin
