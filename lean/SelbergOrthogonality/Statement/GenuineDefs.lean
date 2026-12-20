module

public import SelbergDefinitions.Statement.GenuineDefs
public import SelbergDefinitions.Statement.Representation
public import SelbergOrthogonality.Induction.SmoothDual
public import SelbergOrthogonality.Induction.PadicTempered
public import SelbergOrthogonality.Induction.ArchTempered
public import SelbergOrthogonality.Induction.ArchCasimir
public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.RS.KirillovP
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section

open Finset Matrix Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
open Selberg.Automorphic.RS Selberg.Automorphic.Local Selberg.Automorphic.Measure

namespace Selberg

variable {n : ℕ}

section SelfDual

end SelfDual

section Tempered

theorem memLp_XiPadicQuot {p : ℕ} [Fact p.Prime]
    [MeasurableSpace (Selberg.Induction.PadicModel.G p n ⧸ Selberg.Induction.PadicModel.Z p n)]
    [BorelSpace (Selberg.Induction.PadicModel.G p n ⧸ Selberg.Induction.PadicModel.Z p n)]
    (ν : Measure (Selberg.Induction.PadicModel.G p n ⧸ Selberg.Induction.PadicModel.Z p n))
    [IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (Selberg.Induction.PadicModel.XiPadicQuot p n) (ENNReal.ofReal (2 + ε)) ν := by
  have hmeas : AEStronglyMeasurable (Selberg.Induction.PadicModel.XiPadicQuot p n) ν :=
    Selberg.Induction.PadicModel.XiPadicQuot_continuous.aestronglyMeasurable
  have hp0 : ENNReal.ofReal (2 + ε) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hptop : ENNReal.ofReal (2 + ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hptop hmeas).mpr ?_
  rw [ENNReal.toReal_ofReal (by linarith)]
  have hint := (Selberg.Induction.PadicModel.XiPadicQuot_integrable (p := p) (n := n) ν hε).2
  have heq :
      (fun x => ‖Selberg.Induction.PadicModel.XiPadicQuot p n x‖ₑ ^ (2 + ε)) =
      fun x => ‖(Selberg.Induction.PadicModel.XiPadicQuot p n x) ^ (2 + ε)‖ₑ := by
    funext x
    have hpos := Selberg.Induction.PadicModel.XiPadicQuot_pos (p := p) (n := n) x
    rw [Real.enorm_eq_ofReal hpos.le, Real.enorm_eq_ofReal (Real.rpow_nonneg hpos.le _),
      ENNReal.ofReal_rpow_of_pos hpos]
  rw [heq]
  exact hint

theorem isLocallyConstant_vFinite_iota (π : AdmissibleRepresentation n) (v : Place) (φ : π.V) :
    IsLocallyConstant fun g : Selberg.Induction.PadicModel.G (pr v) n =>
      Selberg.Induction.vFinite π (iota v g) φ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  obtain ⟨U, hUo, hU⟩ := (π.smooth φ.1 φ.2).2.1
  have hc : Continuous fun g : Selberg.Induction.PadicModel.G (pr v) n => iota v (g₀⁻¹ * g) :=
    (continuous_liftGL_ofP v).comp (continuous_const.mul continuous_id)
  have hmem : iota v (g₀⁻¹ * g₀) ∈ (U : Set (GL (Fin n) FiniteAdeles)) := by
    rw [inv_mul_cancel, map_one]
    exact U.one_mem
  filter_upwards [(hUo.preimage hc).mem_nhds hmem] with g hg
  apply Subtype.ext
  change rightFinite (iota v g) φ.1 = rightFinite (iota v g₀) φ.1
  have hmul : g = g₀ * (g₀⁻¹ * g) := by group
  rw [hmul, map_mul, ← rightFinite_rightFinite, hU _ hg]

theorem isPadicTemperedAt_of_bound (π : AdmissibleRepresentation n) (H : π.V → π.V → ℂ)
    (v : Place)
    (hZ : ∀ (φ₁ φ₂ : π.V) (z : Selberg.Induction.PadicModel.G (pr v) n),
      z ∈ Selberg.Induction.PadicModel.Z (pr v) n →
      ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        ‖H (Selberg.Induction.vFinite π (iota v (z * g)) φ₁) φ₂‖ =
          ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖)
    (hBd : ∀ φ₁ φ₂ : π.V, ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖ ≤
          C * Selberg.Induction.PadicModel.XiPadic (pr v) n g) :
    IsPadicTemperedAt π H v := by
  intro φ₁ φ₂
  obtain ⟨C, hC0, hC⟩ := hBd φ₁ φ₂
  refine ⟨⟨C, hC0, hC⟩, ?_⟩
  let F : Selberg.Induction.PadicModel.G (pr v) n ⧸
      Selberg.Induction.PadicModel.Z (pr v) n → ℝ :=
    Quotient.lift (fun g => ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖) fun a b hab => by
      have hmem : a⁻¹ * b ∈ Selberg.Induction.PadicModel.Z (pr v) n :=
        QuotientGroup.leftRel_apply.mp hab
      obtain ⟨c, hc⟩ := hmem
      have hba : b = (a⁻¹ * b) * a := by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * Selberg.Induction.PadicModel.scalarGL c := by rw [← hc]
          _ = Selberg.Induction.PadicModel.scalarGL c * a :=
              (Selberg.Induction.PadicModel.scalarGL_comm c a).symm
          _ = (a⁻¹ * b) * a := by rw [hc]
      rw [hba, hZ φ₁ φ₂ (a⁻¹ * b) ⟨c, hc⟩ a]
  have hF_cont : Continuous F := by
    refine Continuous.quotient_lift ?_ _
    exact ((isLocallyConstant_vFinite_iota π v φ₁).comp fun ψ => ‖H ψ φ₂‖).continuous
  refine ⟨F, fun _ => rfl, ?_⟩
  intro _ _ ν _ _ ε hε
  have hXi := (memLp_XiPadicQuot (p := pr v) (n := n) ν hε).const_mul C
  refine hXi.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change ‖‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖‖ ≤
    C * Selberg.Induction.PadicModel.XiPadic (pr v) n g
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hC g

theorem isArchTempered_of_hilbert (π : AdmissibleRepresentation n) (H : π.V → π.V → ℂ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι : π.V →ₗ[ℂ] E) (ρ : GL (Fin n) ℝ → E ≃ₗᵢ[ℂ] E)
    (hH : ∀ φ ψ : π.V, @inner ℂ E _ (ι ψ) (ι φ) = H φ ψ)
    (h1 : ∀ x : E, ρ 1 x = x)
    (hmul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (x : E), ρ (g₁ * g₂) x = ρ g₁ (ρ g₂ x))
    (hcont : ∀ x : E, Continuous fun g : GL (Fin n) ℝ => ρ g x)
    (hK : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V),
      ρ k (ι φ) = ι (Selberg.Induction.vReal π k hk φ))
    (hLie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V),
      HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) (ι φ))
        (ι (Selberg.Induction.vLie π X φ)) 0)
    (hFin : ∀ (h : GL (Fin n) FiniteAdeles) (g : GL (Fin n) ℝ) (φ ψ : π.V),
      @inner ℂ E _ (ι (Selberg.Induction.vFinite π h ψ))
        (ρ g (ι (Selberg.Induction.vFinite π h φ))) =
      @inner ℂ E _ (ι ψ) (ρ g (ι φ)))
    (hZ : ∀ (φ₁ φ₂ : π.V) (z : GL (Fin n) ℝ),
      z ∈ Selberg.Induction.ArchModel.centerGL n →
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E _ (ι φ₂) (ρ (z * g) (ι φ₁))‖ = ‖@inner ℂ E _ (ι φ₂) (ρ g (ι φ₁))‖)
    (hBd : ∀ φ₁ φ₂ : π.V, ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E _ (ι φ₂) (ρ g (ι φ₁))‖ ≤ C * Selberg.Induction.ArchModel.XiR n g) :
    IsArchTempered π H := by
  refine ⟨E, inferInstance, inferInstance, inferInstance, ι, ρ,
    hH, h1, hmul, hcont, hK, hLie, hFin, fun φ₁ φ₂ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hBd φ₁ φ₂
  refine ⟨⟨C, hC0, hC⟩, ?_⟩
  let F : GL (Fin n) ℝ ⧸ Selberg.Induction.ArchModel.centerGL n → ℝ :=
    Quotient.lift (fun g => ‖@inner ℂ E _ (ι φ₂) (ρ g (ι φ₁))‖) fun a b hab => by
      have hmem : a⁻¹ * b ∈ Selberg.Induction.ArchModel.centerGL n :=
        QuotientGroup.leftRel_apply.mp hab
      obtain ⟨c, hc0, hcz⟩ := hmem
      have hba : b = (a⁻¹ * b) * a := by
        calc b = a * (a⁻¹ * b) := by group
          _ = (a⁻¹ * b) * a := (Selberg.Induction.ArchModel.scal_comm hcz a).symm
      rw [hba, hZ φ₁ φ₂ (a⁻¹ * b) ⟨c, hc0, hcz⟩ a]
  have hF_cont : Continuous F := by
    refine Continuous.quotient_lift ?_ _
    exact (continuous_const.inner (hcont (ι φ₁))).norm
  refine ⟨F, fun _ => rfl, ?_⟩
  intro μ _ ε hε
  have hXi := (Selberg.Induction.ArchModel.memLp_XiRQuot (n := n) μ hε).const_mul C
  refine hXi.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change ‖‖@inner ℂ E _ (ι φ₂) (ρ g (ι φ₁))‖‖ ≤ C * Selberg.Induction.ArchModel.XiR n g
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hC g

theorem isArchTempered_of_preHilbert (π : AdmissibleRepresentation n) (H : π.V → π.V → ℂ)
    (E₀ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    (ι₀ : π.V →ₗ[ℂ] E₀) (ρ₀ : GL (Fin n) ℝ → E₀ →ₗ[ℂ] E₀)
    (hH : ∀ φ ψ : π.V, @inner ℂ E₀ _ (ι₀ ψ) (ι₀ φ) = H φ ψ)
    (h1 : ∀ x : E₀, ρ₀ 1 x = x)
    (hmul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (x : E₀), ρ₀ (g₁ * g₂) x = ρ₀ g₁ (ρ₀ g₂ x))
    (hnorm : ∀ (g : GL (Fin n) ℝ) (x : E₀), ‖ρ₀ g x‖ = ‖x‖)
    (hcont : ∀ x : E₀, Continuous fun g : GL (Fin n) ℝ => ρ₀ g x)
    (hK : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V),
      ρ₀ k (ι₀ φ) = ι₀ (Selberg.Induction.vReal π k hk φ))
    (hLie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V),
      HasDerivAt (fun t : ℝ => ρ₀ (expGL (t • X)) (ι₀ φ))
        (ι₀ (Selberg.Induction.vLie π X φ)) 0)
    (hFin : ∀ (h : GL (Fin n) FiniteAdeles) (g : GL (Fin n) ℝ) (φ ψ : π.V),
      @inner ℂ E₀ _ (ι₀ (Selberg.Induction.vFinite π h ψ))
        (ρ₀ g (ι₀ (Selberg.Induction.vFinite π h φ))) =
      @inner ℂ E₀ _ (ι₀ ψ) (ρ₀ g (ι₀ φ)))
    (hZ : ∀ (φ₁ φ₂ : π.V) (z : GL (Fin n) ℝ),
      z ∈ Selberg.Induction.ArchModel.centerGL n →
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ (z * g) (ι₀ φ₁))‖ =
          ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁))‖)
    (hBd : ∀ φ₁ φ₂ : π.V, ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁))‖ ≤ C * Selberg.Induction.ArchModel.XiR n g) :
    IsArchTempered π H := by
  let E := UniformSpace.Completion E₀
  let toC : E₀ →ₗᵢ[ℂ] E := UniformSpace.Completion.toComplₗᵢ
  let u₀ : GL (Fin n) ℝ → (E₀ →ₗᵢ[ℂ] E₀) := fun g =>
    { toLinearMap := ρ₀ g
      norm_map' := hnorm g }
  let u : GL (Fin n) ℝ → (E →ₗᵢ[ℂ] E) := fun g => (u₀ g).completion
  have hu_coe : ∀ (g : GL (Fin n) ℝ) (x : E₀), u g (toC x) = toC (ρ₀ g x) := fun g x =>
    LinearIsometry.completion_apply_coe (u₀ g) x
  have hu_one : ∀ y : E, u 1 y = y := fun y =>
    UniformSpace.Completion.induction_on y (isClosed_eq (u 1).continuous continuous_id)
      fun x => by rw [show (x : E) = toC x from rfl, hu_coe, h1]
  have hu_mul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (y : E), u (g₁ * g₂) y = u g₁ (u g₂ y) := fun g₁ g₂ y =>
    UniformSpace.Completion.induction_on y
      (isClosed_eq (u (g₁ * g₂)).continuous ((u g₁).continuous.comp (u g₂).continuous))
      fun x => by rw [show (x : E) = toC x from rfl, hu_coe, hu_coe, hu_coe, hmul]
  let ρ : GL (Fin n) ℝ → E ≃ₗᵢ[ℂ] E := fun g =>
    { toLinearEquiv :=
        { toFun := u g
          invFun := u g⁻¹
          left_inv := fun y => by rw [← hu_mul, inv_mul_cancel, hu_one]
          right_inv := fun y => by rw [← hu_mul, mul_inv_cancel, hu_one]
          map_add' := (u g).map_add
          map_smul' := (u g).map_smul }
      norm_map' := (u g).norm_map }
  let ι : π.V →ₗ[ℂ] E := toC.toLinearMap.comp ι₀
  have hρ_coe : ∀ (g : GL (Fin n) ℝ) (x : E₀), ρ g (toC x) = toC (ρ₀ g x) := hu_coe
  have hinner_eq : ∀ (g : GL (Fin n) ℝ) (φ₁ φ₂ : π.V),
      @inner ℂ E _ (ι φ₂) (ρ g (ι φ₁)) = @inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁)) := by
    intro g φ₁ φ₂
    change @inner ℂ E _ (toC (ι₀ φ₂)) (ρ g (toC (ι₀ φ₁))) = _
    rw [hρ_coe, toC.inner_map_map]
  refine isArchTempered_of_hilbert π H E ι ρ
    (fun φ ψ => by
      change @inner ℂ E _ (toC (ι₀ ψ)) (toC (ι₀ φ)) = H φ ψ
      rw [toC.inner_map_map, hH])
    hu_one hu_mul ?_
    (fun k hk φ => by
      change ρ k (toC (ι₀ φ)) = toC (ι₀ (Selberg.Induction.vReal π k hk φ))
      rw [hρ_coe, hK])
    (fun X φ => by
      have heq : (fun t : ℝ => ρ (expGL (t • X)) (ι φ)) =
          toC.toContinuousLinearMap ∘ fun t : ℝ => ρ₀ (expGL (t • X)) (ι₀ φ) := by
        funext t
        exact hρ_coe _ _
      rw [heq]
      exact (toC.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hLie X φ))
    (fun h g φ ψ => by rw [hinner_eq, hinner_eq, hFin])
    (fun φ₁ φ₂ z hz g => by rw [hinner_eq, hinner_eq, hZ φ₁ φ₂ z hz g])
    (fun φ₁ φ₂ => by
      obtain ⟨C, hC0, hC⟩ := hBd φ₁ φ₂
      exact ⟨C, hC0, fun g => by rw [hinner_eq]; exact hC g⟩)
  intro y
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ :=
    Metric.mem_closure_iff.mp (UniformSpace.Completion.denseRange_coe y) (ε / 3) hε3
  have hx₀' : ‖y - toC x₀‖ < ε / 3 := by
    change ‖y - (x₀ : E)‖ < ε / 3
    rwa [← dist_eq_norm]
  have hc₀ : Continuous fun g : GL (Fin n) ℝ => ρ g (toC x₀) := by
    have heq : (fun g : GL (Fin n) ℝ => ρ g (toC x₀)) = fun g => toC (ρ₀ g x₀) :=
      funext fun g => hρ_coe g x₀
    rw [heq]
    exact toC.continuous.comp (hcont x₀)
  filter_upwards [Metric.continuousAt_iff'.mp hc₀.continuousAt (ε / 3) hε3] with g hg
  rw [dist_eq_norm]
  have hmid : ‖ρ g (toC x₀) - ρ g₀ (toC x₀)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hg
  have h1' : ‖ρ g (y - toC x₀)‖ = ‖y - toC x₀‖ := (ρ g).norm_map _
  have h2' : ‖ρ g₀ (toC x₀ - y)‖ = ‖y - toC x₀‖ := by
    rw [(ρ g₀).norm_map, norm_sub_rev]
  have hdecomp : ρ g y - ρ g₀ y =
      ρ g (y - toC x₀) + (ρ g (toC x₀) - ρ g₀ (toC x₀)) + ρ g₀ (toC x₀ - y) := by
    rw [map_sub, map_sub]
    abel
  rw [hdecomp]
  calc ‖ρ g (y - toC x₀) + (ρ g (toC x₀) - ρ g₀ (toC x₀)) + ρ g₀ (toC x₀ - y)‖
      ≤ ‖ρ g (y - toC x₀) + (ρ g (toC x₀) - ρ g₀ (toC x₀))‖ + ‖ρ g₀ (toC x₀ - y)‖ :=
        norm_add_le _ _
    _ ≤ (‖ρ g (y - toC x₀)‖ + ‖ρ g (toC x₀) - ρ g₀ (toC x₀)‖) + ‖ρ g₀ (toC x₀ - y)‖ := by
        gcongr
        exact norm_add_le _ _
    _ = ‖y - toC x₀‖ + ‖ρ g (toC x₀) - ρ g₀ (toC x₀)‖ + ‖y - toC x₀‖ := by
        rw [h1', h2']
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

theorem genuineEverywhereTempered_of_preHilbert (π : AdmissibleRepresentation n)
    (H : π.V → π.V → ℂ) (hH : IsUnitaryHermitian π H)
    (hPadicZ : ∀ (v : Place) (φ₁ φ₂ : π.V) (z : Selberg.Induction.PadicModel.G (pr v) n),
      z ∈ Selberg.Induction.PadicModel.Z (pr v) n →
      ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        ‖H (Selberg.Induction.vFinite π (iota v (z * g)) φ₁) φ₂‖ =
          ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖)
    (hPadicBd : ∀ (v : Place) (φ₁ φ₂ : π.V), ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖ ≤
          C * Selberg.Induction.PadicModel.XiPadic (pr v) n g)
    (E₀ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    (ι₀ : π.V →ₗ[ℂ] E₀) (ρ₀ : GL (Fin n) ℝ → E₀ →ₗ[ℂ] E₀)
    (hHE : ∀ φ ψ : π.V, @inner ℂ E₀ _ (ι₀ ψ) (ι₀ φ) = H φ ψ)
    (h1 : ∀ x : E₀, ρ₀ 1 x = x)
    (hmul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (x : E₀), ρ₀ (g₁ * g₂) x = ρ₀ g₁ (ρ₀ g₂ x))
    (hnorm : ∀ (g : GL (Fin n) ℝ) (x : E₀), ‖ρ₀ g x‖ = ‖x‖)
    (hcont : ∀ x : E₀, Continuous fun g : GL (Fin n) ℝ => ρ₀ g x)
    (hK : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V),
      ρ₀ k (ι₀ φ) = ι₀ (Selberg.Induction.vReal π k hk φ))
    (hLie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V),
      HasDerivAt (fun t : ℝ => ρ₀ (expGL (t • X)) (ι₀ φ))
        (ι₀ (Selberg.Induction.vLie π X φ)) 0)
    (hFin : ∀ (h : GL (Fin n) FiniteAdeles) (g : GL (Fin n) ℝ) (φ ψ : π.V),
      @inner ℂ E₀ _ (ι₀ (Selberg.Induction.vFinite π h ψ))
        (ρ₀ g (ι₀ (Selberg.Induction.vFinite π h φ))) =
      @inner ℂ E₀ _ (ι₀ ψ) (ρ₀ g (ι₀ φ)))
    (hArchZ : ∀ (φ₁ φ₂ : π.V) (z : GL (Fin n) ℝ),
      z ∈ Selberg.Induction.ArchModel.centerGL n →
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ (z * g) (ι₀ φ₁))‖ =
          ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁))‖)
    (hArchBd : ∀ φ₁ φ₂ : π.V, ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁))‖ ≤ C * Selberg.Induction.ArchModel.XiR n g) :
    GenuineEverywhereTempered π :=
  ⟨H, hH, fun v => isPadicTemperedAt_of_bound π H v (hPadicZ v) (hPadicBd v),
    isArchTempered_of_preHilbert π H E₀ ι₀ ρ₀ hHE h1 hmul hnorm hcont hK hLie hFin hArchZ hArchBd⟩

theorem isUnitaryHermitian_of_preHilbert (π : AdmissibleRepresentation n)
    (E₀ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    (ι₀ : π.V →ₗ[ℂ] E₀) (ρ₀ : GL (Fin n) ℝ → E₀ →ₗ[ℂ] E₀)
    (hker : ∀ φ : π.V, ι₀ φ = 0 ↔ φ.1 ∈ π.W)
    (h1 : ∀ x : E₀, ρ₀ 1 x = x)
    (hnorm : ∀ (g : GL (Fin n) ℝ) (x : E₀), ‖ρ₀ g x‖ = ‖x‖)
    (hFin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      @inner ℂ E₀ _ (ι₀ (Selberg.Induction.vFinite π h ψ))
        (ι₀ (Selberg.Induction.vFinite π h φ)) =
      @inner ℂ E₀ _ (ι₀ ψ) (ι₀ φ))
    (hK : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V),
      ρ₀ k (ι₀ φ) = ι₀ (Selberg.Induction.vReal π k hk φ))
    (hLie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V),
      HasDerivAt (fun t : ℝ => ρ₀ (expGL (t • X)) (ι₀ φ))
        (ι₀ (Selberg.Induction.vLie π X φ)) 0) :
    IsUnitaryHermitian π (fun φ ψ => @inner ℂ E₀ _ (ι₀ ψ) (ι₀ φ)) where
  add_left φ₁ φ₂ ψ := by rw [map_add, inner_add_right]
  smul_left c φ ψ := by rw [map_smul, inner_smul_right]
  conj_symm φ ψ := by rw [inner_conj_symm]
  vanish_left φ ψ hφ := by rw [(hker φ).mpr hφ, inner_zero_right]
  pos_def φ hφ := by
    change 0 < RCLike.re (@inner ℂ E₀ _ (ι₀ φ) (ι₀ φ))
    rw [inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 => hφ ((hker φ).mp h0))
  inv_finite := hFin
  inv_real k hk φ ψ := by
    let uk : E₀ →ₗᵢ[ℂ] E₀ := ⟨ρ₀ k, hnorm k⟩
    rw [← hK k hk φ, ← hK k hk ψ]
    exact uk.inner_map_map (ι₀ ψ) (ι₀ φ)
  skew_lie X φ ψ := by
    have hconst : (fun t : ℝ =>
        @inner ℂ E₀ _ (ρ₀ (expGL (t • X)) (ι₀ ψ)) (ρ₀ (expGL (t • X)) (ι₀ φ))) =
        fun _ => @inner ℂ E₀ _ (ι₀ ψ) (ι₀ φ) := by
      funext t
      let ut : E₀ →ₗᵢ[ℂ] E₀ := ⟨ρ₀ (expGL (t • X)), hnorm (expGL (t • X))⟩
      exact ut.inner_map_map (ι₀ ψ) (ι₀ φ)
    have hd1 : HasDerivAt (fun t : ℝ =>
        @inner ℂ E₀ _ (ρ₀ (expGL (t • X)) (ι₀ ψ)) (ρ₀ (expGL (t • X)) (ι₀ φ))) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 _
    have hd2 := (hLie X ψ).inner ℂ (hLie X φ)
    rw [zero_smul, Selberg.Automorphic.Arch.expGL_zero, h1, h1] at hd2
    exact hd2.unique hd1

theorem genuineEverywhereTempered_of_inner_preHilbert (π : AdmissibleRepresentation n)
    (E₀ : Type) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    (ι₀ : π.V →ₗ[ℂ] E₀) (ρ₀ : GL (Fin n) ℝ → E₀ →ₗ[ℂ] E₀)
    (hker : ∀ φ : π.V, ι₀ φ = 0 ↔ φ.1 ∈ π.W)
    (h1 : ∀ x : E₀, ρ₀ 1 x = x)
    (hmul : ∀ (g₁ g₂ : GL (Fin n) ℝ) (x : E₀), ρ₀ (g₁ * g₂) x = ρ₀ g₁ (ρ₀ g₂ x))
    (hnorm : ∀ (g : GL (Fin n) ℝ) (x : E₀), ‖ρ₀ g x‖ = ‖x‖)
    (hcont : ∀ x : E₀, Continuous fun g : GL (Fin n) ℝ => ρ₀ g x)
    (hK : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V),
      ρ₀ k (ι₀ φ) = ι₀ (Selberg.Induction.vReal π k hk φ))
    (hLie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V),
      HasDerivAt (fun t : ℝ => ρ₀ (expGL (t • X)) (ι₀ φ))
        (ι₀ (Selberg.Induction.vLie π X φ)) 0)
    (hFin : ∀ (h : GL (Fin n) FiniteAdeles) (g : GL (Fin n) ℝ) (φ ψ : π.V),
      @inner ℂ E₀ _ (ι₀ (Selberg.Induction.vFinite π h ψ))
        (ρ₀ g (ι₀ (Selberg.Induction.vFinite π h φ))) =
      @inner ℂ E₀ _ (ι₀ ψ) (ρ₀ g (ι₀ φ)))
    (hPadicZ : ∀ (v : Place) (φ₁ φ₂ : π.V) (z : Selberg.Induction.PadicModel.G (pr v) n),
      z ∈ Selberg.Induction.PadicModel.Z (pr v) n →
      ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ι₀ (Selberg.Induction.vFinite π (iota v (z * g)) φ₁))‖ =
          ‖@inner ℂ E₀ _ (ι₀ φ₂) (ι₀ (Selberg.Induction.vFinite π (iota v g) φ₁))‖)
    (hPadicBd : ∀ (v : Place) (φ₁ φ₂ : π.V), ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ι₀ (Selberg.Induction.vFinite π (iota v g) φ₁))‖ ≤
          C * Selberg.Induction.PadicModel.XiPadic (pr v) n g)
    (hArchZ : ∀ (φ₁ φ₂ : π.V) (z : GL (Fin n) ℝ),
      z ∈ Selberg.Induction.ArchModel.centerGL n →
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ (z * g) (ι₀ φ₁))‖ =
          ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁))‖)
    (hArchBd : ∀ φ₁ φ₂ : π.V, ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E₀ _ (ι₀ φ₂) (ρ₀ g (ι₀ φ₁))‖ ≤ C * Selberg.Induction.ArchModel.XiR n g) :
    GenuineEverywhereTempered π :=
  genuineEverywhereTempered_of_preHilbert π (fun φ ψ => @inner ℂ E₀ _ (ι₀ ψ) (ι₀ φ))
    (isUnitaryHermitian_of_preHilbert π E₀ ι₀ ρ₀ hker h1 hnorm
      (fun h φ ψ => by simpa [h1] using hFin h 1 φ ψ) hK hLie)
    hPadicZ hPadicBd E₀ ι₀ ρ₀ (fun _ _ => rfl) h1 hmul hnorm hcont hK hLie hFin hArchZ hArchBd

end Tempered

section Generic

theorem isUnipReal_expGL_single_lt {i j : Fin n} (hij : i < j) (t : ℝ) :
    IsUnipReal ((expGL (t • Matrix.single i j (1 : ℝ)) : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) := by
  rw [Selberg.Induction.ArchModel.expGL_single_ne hij.ne t]
  refine ⟨fun a => ?_, fun a b hba => ?_⟩
  · have hnot : ¬ (i = a ∧ j = a) := by
      rintro ⟨rfl, h⟩
      exact hij.ne h.symm
    simp [hnot]
  · have hne : a ≠ b := hba.ne'
    have hnot : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact (lt_trans hij hba).false
    simp [Matrix.one_apply_ne hne, hnot]

theorem psiReal_expGL_single_lt (ε : ℂ) {i j : Fin n} (hij : i < j) (t : ℝ) :
    psiReal ε ((expGL (t • Matrix.single i j (1 : ℝ)) : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
      Complex.exp (ε * if j.val = i.val + 1 then (t : ℂ) else 0) := by
  rw [Selberg.Induction.ArchModel.expGL_single_ne hij.ne t]
  unfold psiReal
  congr 2
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases h : j.val = i.val + 1
      · simp [h, hij.ne]
      · simp [h]
    · intro b _ hbj
      by_cases h : b.val = i.val + 1
      · have hne : i ≠ b := by
          intro he
          subst he
          omega
        simp [h, Matrix.one_apply_ne hne, Ne.symm hbj]
      · simp [h]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : b.val = a.val + 1
    · have hne : a ≠ b := by
        intro he
        subst he
        omega
      simp [h, Matrix.one_apply_ne hne, Ne.symm hai]
    · simp [h]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem archR_single_lt_one {ε : ℂ} {f : GL (Fin n) ℝ → ℂ} (hf : IsArchWhittakerFn ε f)
    {i j : Fin n} (hij : i < j) :
    Selberg.Automorphic.Arch.R (Matrix.single i j (1 : ℝ)) f 1 =
      (if j.val = i.val + 1 then ε * f 1 else 0) := by
  unfold Selberg.Automorphic.Arch.R
  have hfun : (fun t : ℝ => f (1 * expGL (t • Matrix.single i j (1 : ℝ)))) =
      fun t : ℝ => Complex.exp (ε * if j.val = i.val + 1 then (t : ℂ) else 0) * f 1 := by
    funext t
    rw [one_mul, ← mul_one (expGL (t • Matrix.single i j (1 : ℝ))),
      hf _ 1 (isUnipReal_expGL_single_lt hij t), psiReal_expGL_single_lt ε hij t]
  rw [hfun]
  by_cases h : j.val = i.val + 1
  · simp only [h, ↓reduceIte]
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (ε * (t : ℂ)) * f 1) (ε * f 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ε * (t : ℂ)) ε 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul ε
      simpa using h1.cexp.mul_const (f 1)
    exact hd.deriv
  · simp only [h, ↓reduceIte, mul_zero, Complex.exp_zero, one_mul, deriv_const]

theorem isArchGeneric_of_whittakerModel (π : AdmissibleRepresentation n)
    (W : π.V →ₗ[ℂ] (GL (Fin n) ℝ → ℂ))
    (hW0 : ∀ φ : π.V, φ.1 ∈ π.W → W φ = 0)
    (hNe : ∃ φ : π.V, φ.1 ∉ π.W ∧ W φ 1 ≠ 0)
    (hSm : ∀ φ : π.V, Selberg.Automorphic.Arch.Smooth (W φ))
    (hWh : ∀ φ : π.V, IsArchWhittakerFn archWhitChar (W φ))
    (hK : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V) (g : GL (Fin n) ℝ),
      W (Selberg.Induction.vReal π k hk φ) g = W φ (g * k))
    (hLie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V) (g : GL (Fin n) ℝ),
      W (Selberg.Induction.vLie π X φ) g = Selberg.Automorphic.Arch.R X (W φ) g) :
    IsArchGeneric π := by
  let Λ : π.V →ₗ[ℂ] ℂ :=
    { toFun := fun φ => W φ 1
      map_add' := fun φ₁ φ₂ => by rw [map_add]; rfl
      map_smul' := fun c φ => by rw [map_smul]; rfl }
  refine ⟨Λ, W, fun _ => rfl, hW0, hNe, hSm, hWh, hK, hLie, ?_, ?_⟩
  · intro i j hij hji φ
    change W (Selberg.Induction.vLie π (Matrix.single i j (1 : ℝ)) φ) 1 = archWhitChar * W φ 1
    rw [hLie, archR_single_lt_one (hWh φ) hij, ite_eq_left hji]
  · intro i j hij hgt φ
    change W (Selberg.Induction.vLie π (Matrix.single i j (1 : ℝ)) φ) 1 = 0
    have hne : j.val ≠ i.val + 1 := by omega
    rw [hLie, archR_single_lt_one (hWh φ) hij, ite_eq_right hne]

end Generic

section RegularAlgebraic

def HasInfinitesimalChar (π : AdmissibleRepresentation n) (μ : Multiset ℂ) : Prop :=
  Multiset.card μ = n ∧
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ π.V,
    casimir k φ - Selberg.Induction.ArchModel.hcScalar n k μ • φ ∈ π.W

theorem length_flatMap_weights (A : List WeilBlock) :
    (A.flatMap WeilBlock.weights).length = (A.map WeilBlock.dim).sum := by
  induction A with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp [WeilBlock.weights, WeilBlock.dim, ih] <;> omega

end RegularAlgebraic

section Summary

def GenuineRepProps (π : AdmissibleRepresentation n) : Prop :=
  GenuineSelfDual π ∧
  π.TrivialCentralCharacter ∧
  GenuineEverywhereTempered π ∧
  GenuineLocallyGeneric π ∧
  GenuineRegularAlgebraic π

end Summary

end Selberg
