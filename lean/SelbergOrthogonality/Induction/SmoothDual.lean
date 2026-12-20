module

public import SelbergOrthogonality.Induction.Compact
public import SelbergDefinitions.Induction.SmoothDual
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory
open scoped Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Induction

variable {n : ℕ}

theorem isOrthogonal_one : IsOrthogonal (1 : GL (Fin n) ℝ) := (Ksub n).one_mem

theorem isOrthogonal_inv {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) : IsOrthogonal k⁻¹ :=
  (Ksub n).inv_mem hk

theorem isOrthogonal_mul' {k₁ k₂ : GL (Fin n) ℝ} (h₁ : IsOrthogonal k₁) (h₂ : IsOrthogonal k₂) :
    IsOrthogonal (k₁ * k₂) :=
  (Ksub n).mul_mem h₁ h₂

def toKsub (k : OrthogonalElement n) : Ksub n := ⟨k.1, k.2⟩

theorem rightReal_one (φ : Fn n) : rightReal (1 : GL (Fin n) ℝ) φ = φ := by
  funext g
  simp [rightReal]

def dualFinite {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (h : GL (Fin n) FiniteAdeles) : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) where
  toFun Λ :=
    { toFun := fun φ => Λ ⟨rightFinite h⁻¹ φ.1, hV.1 φ.1 φ.2 h⁻¹⟩
      map_add' := fun φ ψ => by
        have e : (⟨rightFinite h⁻¹ (φ + ψ).1, hV.1 (φ + ψ).1 (φ + ψ).2 h⁻¹⟩ : V) =
            ⟨rightFinite h⁻¹ φ.1, hV.1 φ.1 φ.2 h⁻¹⟩ +
            ⟨rightFinite h⁻¹ ψ.1, hV.1 ψ.1 ψ.2 h⁻¹⟩ := Subtype.ext rfl
        rw [e, map_add]
      map_smul' := fun c φ => by
        have e : (⟨rightFinite h⁻¹ (c • φ).1, hV.1 (c • φ).1 (c • φ).2 h⁻¹⟩ : V) =
            c • ⟨rightFinite h⁻¹ φ.1, hV.1 φ.1 φ.2 h⁻¹⟩ := Subtype.ext rfl
        rw [e, map_smul, RingHom.id_apply] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dualReal {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) where
  toFun Λ :=
    { toFun := fun φ => Λ ⟨rightReal k⁻¹ φ.1, hV.2.1 φ.1 φ.2 k⁻¹ (isOrthogonal_inv hk)⟩
      map_add' := fun φ ψ => by
        have e : (⟨rightReal k⁻¹ (φ + ψ).1, hV.2.1 (φ + ψ).1 (φ + ψ).2 k⁻¹ (isOrthogonal_inv hk)⟩ : V) =
            ⟨rightReal k⁻¹ φ.1, hV.2.1 φ.1 φ.2 k⁻¹ (isOrthogonal_inv hk)⟩ +
            ⟨rightReal k⁻¹ ψ.1, hV.2.1 ψ.1 ψ.2 k⁻¹ (isOrthogonal_inv hk)⟩ := Subtype.ext rfl
        rw [e, map_add]
      map_smul' := fun c φ => by
        have e : (⟨rightReal k⁻¹ (c • φ).1, hV.2.1 (c • φ).1 (c • φ).2 k⁻¹ (isOrthogonal_inv hk)⟩ : V) =
            c • ⟨rightReal k⁻¹ φ.1, hV.2.1 φ.1 φ.2 k⁻¹ (isOrthogonal_inv hk)⟩ := Subtype.ext rfl
        rw [e, map_smul, RingHom.id_apply] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dualLie {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hS : ∀ φ ∈ V, LieSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) where
  toFun Λ :=
    { toFun := fun φ => -Λ ⟨lieDeriv X φ.1, hV.2.2 φ.1 φ.2 X⟩
      map_add' := fun φ ψ => by
        have e : (⟨lieDeriv X (φ + ψ).1, hV.2.2 (φ + ψ).1 (φ + ψ).2 X⟩ : V) =
            ⟨lieDeriv X φ.1, hV.2.2 φ.1 φ.2 X⟩ + ⟨lieDeriv X ψ.1, hV.2.2 ψ.1 ψ.2 X⟩ :=
          Subtype.ext (lieDeriv_add (hS φ.1 φ.2) (hS ψ.1 ψ.2))
        rw [e, map_add, neg_add]
      map_smul' := fun c φ => by
        have e : (⟨lieDeriv X (c • φ).1, hV.2.2 (c • φ).1 (c • φ).2 X⟩ : V) =
            c • ⟨lieDeriv X φ.1, hV.2.2 φ.1 φ.2 X⟩ :=
          Subtype.ext (lieDeriv_smul X c φ.1)
        rw [e, map_smul, RingHom.id_apply, smul_neg] }
  map_add' Λ₁ Λ₂ := by
    ext φ
    simp
    ring
  map_smul' c Λ := by
    ext φ
    simp

theorem dualFinite_apply {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (h : GL (Fin n) FiniteAdeles) (Λ : V →ₗ[ℂ] ℂ) (φ : V) :
    dualFinite hV h Λ φ = Λ ⟨rightFinite h⁻¹ φ.1, hV.1 φ.1 φ.2 h⁻¹⟩ := rfl

theorem dualReal_apply {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (Λ : V →ₗ[ℂ] ℂ) (φ : V) :
    dualReal hV k hk Λ φ = Λ ⟨rightReal k⁻¹ φ.1, hV.2.1 φ.1 φ.2 k⁻¹ (isOrthogonal_inv hk)⟩ := rfl

theorem dualLie_apply {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hS : ∀ φ ∈ V, LieSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ) (Λ : V →ₗ[ℂ] ℂ) (φ : V) :
    dualLie hV hS X Λ φ = -Λ ⟨lieDeriv X φ.1, hV.2.2 φ.1 φ.2 X⟩ := rfl

theorem dualFinite_mul {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (h₁ h₂ : GL (Fin n) FiniteAdeles) (Λ : V →ₗ[ℂ] ℂ) :
    dualFinite hV (h₁ * h₂) Λ = dualFinite hV h₁ (dualFinite hV h₂ Λ) := by
  ext φ
  simp only [dualFinite_apply]
  congr 1
  apply Subtype.ext
  change rightFinite (h₁ * h₂)⁻¹ φ.1 = rightFinite h₂⁻¹ (rightFinite h₁⁻¹ φ.1)
  rw [mul_inv_rev, rightFinite_rightFinite]

theorem dualReal_one {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V) (Λ : V →ₗ[ℂ] ℂ) :
    dualReal hV 1 isOrthogonal_one Λ = Λ := by
  ext φ
  rw [dualReal_apply]
  congr 1
  exact Subtype.ext (by simp [rightReal_one])

theorem dualReal_mul {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    {k₁ k₂ : GL (Fin n) ℝ} (h₁ : IsOrthogonal k₁) (h₂ : IsOrthogonal k₂) (Λ : V →ₗ[ℂ] ℂ) :
    dualReal hV (k₁ * k₂) (isOrthogonal_mul' h₁ h₂) Λ =
      dualReal hV k₁ h₁ (dualReal hV k₂ h₂ Λ) := by
  ext φ
  simp only [dualReal_apply]
  congr 1
  apply Subtype.ext
  change rightReal (k₁ * k₂)⁻¹ φ.1 = rightReal k₂⁻¹ (rightReal k₁⁻¹ φ.1)
  rw [mul_inv_rev, rightReal_rightReal]

theorem dualFinite_dualReal {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (h : GL (Fin n) FiniteAdeles) {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) (Λ : V →ₗ[ℂ] ℂ) :
    dualFinite hV h (dualReal hV k hk Λ) = dualReal hV k hk (dualFinite hV h Λ) := by
  ext φ
  simp only [dualFinite_apply, dualReal_apply]
  congr 1

theorem dualFinite_dualLie {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hS : ∀ φ ∈ V, LieSmooth φ) (h : GL (Fin n) FiniteAdeles)
    (X : Matrix (Fin n) (Fin n) ℝ) (Λ : V →ₗ[ℂ] ℂ) :
    dualFinite hV h (dualLie hV hS X Λ) = dualLie hV hS X (dualFinite hV h Λ) := by
  ext φ
  simp only [dualFinite_apply, dualLie_apply]
  congr 2

theorem dualReal_dualLie {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hR : ∀ φ ∈ V, RealSmooth φ) {k : GL (Fin n) ℝ} (hk : IsOrthogonal k)
    (X : Matrix (Fin n) (Fin n) ℝ) (Λ : V →ₗ[ℂ] ℂ) :
    dualReal hV k hk (dualLie hV (fun φ hφ => (hR φ hφ).lieSmooth) X Λ) =
      ∑ e : Cusp.Idx n,
        (((k : Matrix (Fin n) (Fin n) ℝ) * X *
            ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) e.1 e.2 : ℂ) •
          dualLie hV (fun φ hφ => (hR φ hφ).lieSmooth) (Eb e) (dualReal hV k hk Λ) := by
  set Y : Matrix (Fin n) (Fin n) ℝ :=
    (k : Matrix (Fin n) (Fin n) ℝ) * X * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  ext φ
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, dualReal_apply, dualLie_apply, smul_eq_mul]
  have hconj : ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y *
      (((k⁻¹)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = X := by
    rw [inv_inv]
    simp only [Y, ← Matrix.mul_assoc]
    have h1 : ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (k : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h1 : lieDeriv X (rightReal k⁻¹ φ.1) = rightReal k⁻¹ (lieDeriv Y φ.1) := by
    have hrl := rightReal_lieDeriv k⁻¹ Y φ.1
    rw [hconj] at hrl
    exact hrl.symm
  have h2 : rightReal k⁻¹ (lieDeriv Y φ.1) =
      ∑ e : Cusp.Idx n, ((Y e.1 e.2 : ℝ) : ℂ) • rightReal k⁻¹ (lieDeriv (Eb e) φ.1) := by
    rw [lieDeriv_expand' (hR φ.1 φ.2) Y, rightReal_sum]
    refine Finset.sum_congr rfl fun e _ => rfl
  have h3 : (⟨lieDeriv X (rightReal k⁻¹ φ.1),
      hV.2.2 _ (hV.2.1 φ.1 φ.2 k⁻¹ (isOrthogonal_inv hk)) X⟩ : V) =
      ∑ e : Cusp.Idx n, ((Y e.1 e.2 : ℝ) : ℂ) •
        (⟨rightReal k⁻¹ (lieDeriv (Eb e) φ.1),
          hV.2.1 _ (hV.2.2 φ.1 φ.2 (Eb e)) k⁻¹ (isOrthogonal_inv hk)⟩ : V) := by
    apply Subtype.ext
    change lieDeriv X (rightReal k⁻¹ φ.1) = _
    rw [h1, h2, Submodule.coe_sum]
    rfl
  rw [h3, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, mul_neg]

def dualKspan {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V) (Λ : V →ₗ[ℂ] ℂ) :
    Submodule ℂ (V →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {μ : V →ₗ[ℂ] ℂ | ∃ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k),
    μ = dualReal hV k hk Λ}

theorem mem_dualKspan {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V) (Λ : V →ₗ[ℂ] ℂ) :
    Λ ∈ dualKspan hV Λ :=
  Submodule.subset_span ⟨1, isOrthogonal_one, (dualReal_one hV Λ).symm⟩

theorem dualReal_mem_dualKspan {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    {Λ : V →ₗ[ℂ] ℂ} {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) {μ : V →ₗ[ℂ] ℂ}
    (hμ : μ ∈ dualKspan hV Λ) : dualReal hV k hk μ ∈ dualKspan hV Λ := by
  induction hμ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [← dualReal_mul hV hk hj]
    exact Submodule.subset_span ⟨k * j, isOrthogonal_mul' hk hj, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem dualRealFun_eq_dualReal {V : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) (Λ : V →ₗ[ℂ] ℂ) :
    dualRealFun k Λ = (dualReal hV k hk Λ : V → ℂ) := by
  funext φ
  simp [dualRealFun, hV.2.1 φ.1 φ.2 k⁻¹ (isOrthogonal_inv hk), dualReal_apply]

theorem mem_smoothDual_iff {V W : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (Λ : V →ₗ[ℂ] ℂ) :
    Λ ∈ SmoothDual V W ↔
      (∀ φ : V, φ.1 ∈ W → Λ φ = 0) ∧
      (∃ U : Subgroup (GL (Fin n) FiniteAdeles),
        IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
        ∀ u ∈ U, dualFinite hV u Λ = Λ) ∧
      FiniteDimensional ℂ (dualKspan hV Λ) := by
  let coeL : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun μ => (μ : V → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcoe_inj : Function.Injective coeL := fun μ₁ μ₂ h => LinearMap.ext fun φ => congrFun h φ
  have hmap : (dualKspan hV Λ).map coeL =
      Submodule.span ℂ {f : V → ℂ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ f = dualRealFun k Λ} := by
    rw [dualKspan, Submodule.map_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨μ, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, (dualRealFun_eq_dualReal hV hk Λ).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨dualReal hV k hk Λ, ⟨k, hk, rfl⟩, (dualRealFun_eq_dualReal hV hk Λ).symm⟩
  constructor
  · rintro ⟨hW, ⟨U, hUo, hu⟩, hK⟩
    refine ⟨hW, ⟨U, hUo, fun u hmem => LinearMap.ext fun φ =>
      hu u hmem φ (hV.1 φ.1 φ.2 u⁻¹)⟩, ?_⟩
    have : FiniteDimensional ℂ ((dualKspan hV Λ).map coeL) := hmap ▸ hK
    have e := LinearEquiv.ofInjective (coeL.comp (dualKspan hV Λ).subtype)
      (hcoe_inj.comp Subtype.val_injective)
    have hr : LinearMap.range (coeL.comp (dualKspan hV Λ).subtype) = (dualKspan hV Λ).map coeL := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have : FiniteDimensional ℂ (LinearMap.range (coeL.comp (dualKspan hV Λ).subtype)) := hr ▸ ‹_›
    exact e.symm.finiteDimensional
  · rintro ⟨hW, ⟨U, hUo, hu⟩, hK⟩
    refine ⟨hW, ⟨U, hUo, fun u hmem φ hφ => ?_⟩, ?_⟩
    · exact LinearMap.congr_fun (hu u hmem) φ
    · rw [← hmap]
      exact inferInstance

theorem dualFinite_mem_smoothDual {V W : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hW : IsStable W) (h : GL (Fin n) FiniteAdeles) {Λ : V →ₗ[ℂ] ℂ}
    (hΛ : Λ ∈ SmoothDual V W) : dualFinite hV h Λ ∈ SmoothDual V W := by
  rw [mem_smoothDual_iff hV] at hΛ ⊢
  obtain ⟨hΛW, ⟨U, hUo, hu⟩, hK⟩ := hΛ
  refine ⟨fun φ hφ => hΛW _ (hW.1 φ.1 hφ h⁻¹), ?_, ?_⟩
  · refine ⟨U.comap (MulAut.conj h⁻¹).toMonoidHom,
      hUo.preimage (show Continuous (fun x : GL (Fin n) FiniteAdeles => h⁻¹ * x * (h⁻¹)⁻¹) by
        fun_prop), fun u hmem => ?_⟩
    change h⁻¹ * u * (h⁻¹)⁻¹ ∈ U at hmem
    rw [inv_inv] at hmem
    rw [← dualFinite_mul, show u * h = h * (h⁻¹ * u * h) by group, dualFinite_mul, hu _ hmem]
  · refine Submodule.finiteDimensional_of_le (S₂ := (dualKspan hV Λ).map (dualFinite hV h)) ?_
    rw [dualKspan, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [← dualFinite_dualReal hV h hk]
    exact ⟨dualReal hV k hk Λ, Submodule.subset_span ⟨k, hk, rfl⟩, rfl⟩

theorem dualReal_mem_smoothDual {V W : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hW : IsStable W) {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) {Λ : V →ₗ[ℂ] ℂ}
    (hΛ : Λ ∈ SmoothDual V W) : dualReal hV k hk Λ ∈ SmoothDual V W := by
  rw [mem_smoothDual_iff hV] at hΛ ⊢
  obtain ⟨hΛW, ⟨U, hUo, hu⟩, hK⟩ := hΛ
  refine ⟨fun φ hφ => hΛW _ (hW.2.1 φ.1 hφ k⁻¹ (isOrthogonal_inv hk)),
    ⟨U, hUo, fun u hmem => by rw [dualFinite_dualReal, hu u hmem]⟩, ?_⟩
  refine Submodule.finiteDimensional_of_le (S₂ := dualKspan hV Λ) ?_
  rw [dualKspan, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [← dualReal_mul hV hj hk]
  exact Submodule.subset_span ⟨j * k, isOrthogonal_mul' hj hk, rfl⟩

theorem dualLie_mem_smoothDual {V W : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hW : IsStable W) (hR : ∀ φ ∈ V, RealSmooth φ) (X : Matrix (Fin n) (Fin n) ℝ)
    {Λ : V →ₗ[ℂ] ℂ} (hΛ : Λ ∈ SmoothDual V W) :
    dualLie hV (fun φ hφ => (hR φ hφ).lieSmooth) X Λ ∈ SmoothDual V W := by
  rw [mem_smoothDual_iff hV] at hΛ ⊢
  obtain ⟨hΛW, ⟨U, hUo, hu⟩, hK⟩ := hΛ
  refine ⟨fun φ hφ => by rw [dualLie_apply, hΛW _ (hW.2.2 φ.1 hφ X), neg_zero],
    ⟨U, hUo, fun u hmem => by rw [dualFinite_dualLie, hu u hmem]⟩, ?_⟩
  refine Submodule.finiteDimensional_of_le
    (S₂ := ⨆ e : Cusp.Idx n,
      (dualKspan hV Λ).map (dualLie hV (fun φ hφ => (hR φ hφ).lieSmooth) (Eb e))) ?_
  rw [dualKspan, Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  rw [dualReal_dualLie hV hR hk X Λ]
  refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem e ?_)
  exact ⟨dualReal hV k hk Λ, Submodule.subset_span ⟨k, hk, rfl⟩, rfl⟩

theorem dualKspan_le_smoothDual {V W : Submodule ℂ (AdelicGL n → ℂ)} (hV : IsStable V)
    (hW : IsStable W) {Λ : V →ₗ[ℂ] ℂ} (hΛ : Λ ∈ SmoothDual V W) :
    dualKspan hV Λ ≤ SmoothDual V W := by
  rw [dualKspan, Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  exact dualReal_mem_smoothDual hV hW hk hΛ

theorem repRealSmooth (π : AdmissibleRepresentation n)
    {φ : AdelicGL n → ℂ} (hφ : φ ∈ π.V) : RealSmooth φ :=
  (smooth_iff.mp (π.smooth φ hφ)).1

theorem repLieSmooth (π : AdmissibleRepresentation n)
    {φ : AdelicGL n → ℂ} (hφ : φ ∈ π.V) : LieSmooth φ :=
  (repRealSmooth π hφ).lieSmooth

def smoothDualFinite (π : AdmissibleRepresentation n) (h : GL (Fin n) FiniteAdeles) :
    SmoothDual π.V π.W →ₗ[ℂ] SmoothDual π.V π.W :=
  (dualFinite π.stableV h).restrict fun _ hΛ =>
    dualFinite_mem_smoothDual π.stableV π.stableW h hΛ

def smoothDualReal (π : AdmissibleRepresentation n) (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) :
    SmoothDual π.V π.W →ₗ[ℂ] SmoothDual π.V π.W :=
  (dualReal π.stableV k hk).restrict fun _ hΛ =>
    dualReal_mem_smoothDual π.stableV π.stableW hk hΛ

def smoothDualLie (π : AdmissibleRepresentation n) (X : Matrix (Fin n) (Fin n) ℝ) :
    SmoothDual π.V π.W →ₗ[ℂ] SmoothDual π.V π.W :=
  (dualLie π.stableV (fun _ hφ => repLieSmooth π hφ) X).restrict fun _ hΛ =>
    dualLie_mem_smoothDual π.stableV π.stableW (fun _ hφ => repRealSmooth π hφ) X hΛ

theorem genuineSelfDual_iff_maps (π : AdmissibleRepresentation n) :
    GenuineSelfDual π ↔
      ∃ Φ : (π.V ⧸ π.W.comap π.V.subtype) ≃ₗ[ℂ] SmoothDual π.V π.W,
        (∀ h x, Φ (quotFinite π h x) = smoothDualFinite π h (Φ x)) ∧
        (∀ k hk x, Φ (quotReal π k hk x) = smoothDualReal π k hk (Φ x)) ∧
        (∀ X x, Φ (quotLie π X x) = smoothDualLie π X (Φ x)) := by
  constructor
  · rintro ⟨Φ, hF, hR, hL⟩
    refine ⟨Φ, fun h x => Subtype.ext (LinearMap.ext fun φ => ?_),
      fun k hk x => Subtype.ext (LinearMap.ext fun φ => ?_),
      fun X x => Subtype.ext (LinearMap.ext fun φ => ?_)⟩
    · exact hF h x φ
    · exact hR k hk x φ
    · exact hL X x φ
  · rintro ⟨Φ, hF, hR, hL⟩
    exact ⟨Φ, fun h x φ => congrArg (fun Λ : SmoothDual π.V π.W => Λ.1 φ) (hF h x),
      fun k hk x φ => congrArg (fun Λ : SmoothDual π.V π.W => Λ.1 φ) (hR k hk x),
      fun X x φ => congrArg (fun Λ : SmoothDual π.V π.W => Λ.1 φ) (hL X x)⟩

section CompactRep

theorem haarK_inv_integral {f : Ksub n → ℂ} (hf : Continuous f) :
    ∫ k : Ksub n, f k⁻¹ ∂haarK n = ∫ k : Ksub n, f k ∂haarK n := by
  have h1 : (haarK n).map (fun k : Ksub n => k⁻¹) = haarK n := Measure.inv_eq_self (haarK n)
  conv_rhs => rw [← h1]
  rw [MeasureTheory.integral_map (continuous_inv (G := Ksub n)).measurable.aemeasurable
    hf.aestronglyMeasurable]

theorem haarK_integrable {f : Ksub n → ℂ} (hf : Continuous f) :
    Integrable f (haarK n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem haarK_integrable_mul {f g : Ksub n → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun k : Ksub n => f k * g k) (haarK n) :=
  haarK_integrable (hf.mul hg)

theorem eq_of_forall_dual {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {x y : M} (h : ∀ α : Module.Dual ℂ M, α x = α y) : x = y := by
  let b := Module.finBasis ℂ M
  apply b.repr.injective
  ext i
  exact h (b.coord i)

def ContRep {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) : Prop :=
  ∀ (x : M) (α : Module.Dual ℂ M), Continuous (fun k : Ksub n => α (ρ k x))

def InvSub {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) (S : Submodule ℂ M) : Prop :=
  ∀ k : Ksub n, ∀ s ∈ S, ρ k s ∈ S

def IsIrredRep {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) : Prop :=
  Nontrivial M ∧ ∀ S : Submodule ℂ M, InvSub ρ S → S = ⊥ ∨ S = ⊤

def restrictRep {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} {S : Submodule ℂ M} (hS : InvSub ρ S) :
    Ksub n →* Module.End ℂ S where
  toFun k := (ρ k).restrict (hS k)
  map_one' := by
    ext ⟨s, hs⟩
    exact congrArg (fun f : Module.End ℂ M => f s) ρ.map_one
  map_mul' k₁ k₂ := by
    ext ⟨s, hs⟩
    exact congrArg (fun f : Module.End ℂ M => f s) (ρ.map_mul k₁ k₂)

theorem contRep_restrict {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) {S : Submodule ℂ M} (hS : InvSub ρ S) :
    ContRep (restrictRep hS) := by
  intro x α
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let β : Module.Dual ℂ M := α.comp (Submodule.projectionOnto S T hST)
  have heq : (fun k : Ksub n => α (restrictRep hS k x)) = fun k : Ksub n => β (ρ k x.1) := by
    funext k
    change α (restrictRep hS k x) = α (Submodule.projectionOnto S T hST (ρ k x.1))
    congr 1
    exact (Submodule.projectionOnto_apply_left hST ⟨ρ k x.1, hS k x.1 x.2⟩).symm
  rw [heq]
  exact hρ x.1 β

def dualRep {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) : Ksub n →* Module.End ℂ (Module.Dual ℂ M) where
  toFun k := (ρ k⁻¹).dualMap
  map_one' := by
    ext α x
    simp [LinearMap.dualMap_apply]
  map_mul' k₁ k₂ := by
    ext α x
    simp [LinearMap.dualMap_apply, mul_inv_rev]

theorem contRep_dualRep {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) : ContRep (dualRep ρ) := by
  intro α β
  obtain ⟨x, hx⟩ := (Module.evalEquiv ℂ M).surjective β
  have heq : (fun k : Ksub n => β (dualRep ρ k α)) = fun k : Ksub n => α (ρ k⁻¹ x) := by
    funext k
    rw [← hx]
    rfl
  rw [heq]
  exact (hρ x α).comp continuous_inv

theorem isIrredRep_dualRep {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hI : IsIrredRep ρ) : IsIrredRep (dualRep ρ) := by
  have : Nontrivial M := hI.1
  have hnt : Nontrivial (Module.Dual ℂ M) := by
    rw [← Module.finrank_pos_iff (R := ℂ), Subspace.dual_finrank_eq, Module.finrank_pos_iff]
    exact hI.1
  refine ⟨hnt, fun S hS => ?_⟩
  let ann : Submodule ℂ M :=
    { carrier := {x | ∀ α ∈ S, α x = 0}
      zero_mem' := fun α _ => map_zero α
      add_mem' := fun hx hy α hα => by rw [map_add, hx α hα, hy α hα, add_zero]
      smul_mem' := fun c x hx α hα => by rw [map_smul, hx α hα, smul_zero] }
  have hann : InvSub ρ ann := by
    intro k x hx α hα
    have hα' : dualRep ρ k⁻¹ α ∈ S := hS k⁻¹ α hα
    have := hx (dualRep ρ k⁻¹ α) hα'
    simpa [dualRep, LinearMap.dualMap_apply] using this
  rcases hI.2 ann hann with hbot | htop
  · right
    by_contra hne
    have hqnt : Nontrivial (Module.Dual ℂ M ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hne
    have hqpos : 0 < Module.finrank ℂ (Module.Dual ℂ M ⧸ S) :=
      (Module.finrank_pos_iff (R := ℂ)).mpr hqnt
    let bQ := Module.finBasis ℂ (Module.Dual ℂ M ⧸ S)
    let i₀ : Fin (Module.finrank ℂ (Module.Dual ℂ M ⧸ S)) := ⟨0, hqpos⟩
    let β : Module.Dual ℂ (Module.Dual ℂ M) := (bQ.coord i₀).comp S.mkQ
    have hβS : ∀ α ∈ S, β α = 0 := fun α hα => by
      change bQ.coord i₀ (Submodule.Quotient.mk α) = 0
      rw [(Submodule.Quotient.mk_eq_zero S).mpr hα, map_zero]
    obtain ⟨α₀, hα₀⟩ := Submodule.Quotient.mk_surjective S (bQ i₀)
    have hβα₀ : β α₀ = 1 := by
      change bQ.coord i₀ (Submodule.Quotient.mk α₀) = 1
      rw [hα₀, Module.Basis.coord_apply, bQ.repr_self, Finsupp.single_eq_same]
    obtain ⟨x, hx⟩ := (Module.evalEquiv ℂ M).surjective β
    have hxann : x ∈ ann := fun α hα => by
      have := hβS α hα
      rwa [← hx] at this
    rw [hbot, Submodule.mem_bot] at hxann
    subst hxann
    have h0 : β α₀ = 0 := by
      rw [← hx, map_zero, LinearMap.zero_apply]
    exact one_ne_zero (hβα₀.symm.trans h0)
  · left
    rw [eq_bot_iff]
    intro α hα
    rw [Submodule.mem_bot]
    ext x
    have hx : x ∈ ann := htop ▸ Submodule.mem_top
    exact hx α hα

def charRep {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) (k : Ksub n) : ℂ :=
  LinearMap.trace ℂ M (ρ k)

theorem continuous_charRep {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) : Continuous (charRep ρ) := by
  let b := Module.finBasis ℂ M
  have heq : charRep ρ = fun k => ∑ i, b.coord i (ρ k (b i)) := by
    funext k
    unfold charRep
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  rw [heq]
  exact continuous_finsetSum _ fun i _ => hρ (b i) (b.coord i)

theorem charRep_conj {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) (h k : Ksub n) :
    charRep ρ (h * k * h⁻¹) = charRep ρ k := by
  unfold charRep
  rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm, ← mul_assoc, ← ρ.map_mul, inv_mul_cancel,
    ρ.map_one, one_mul]

theorem charRep_dualRep {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) (k : Ksub n) :
    charRep (dualRep ρ) k = charRep ρ k⁻¹ := by
  let b := Module.finBasis ℂ M
  unfold charRep
  rw [LinearMap.trace_eq_matrix_trace ℂ b.dualBasis, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, dualRep, MonoidHom.coe_mk,
    OneHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.dualBasis_repr, LinearMap.dualMap_apply]
  conv_lhs => rw [← b.sum_repr (ρ k⁻¹ (b i))]
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [hne.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

def projKernel {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) (k : Ksub n) : ℂ :=
  (Module.finrank ℂ M : ℂ) * charRep ρ k⁻¹

theorem continuous_projKernel {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) : Continuous (projKernel ρ) :=
  continuous_const.mul ((continuous_charRep hρ).comp continuous_inv)

theorem projKernel_dualRep {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Ksub n →* Module.End ℂ M) (k : Ksub n) :
    projKernel (dualRep ρ) k = projKernel ρ k⁻¹ := by
  unfold projKernel
  rw [Subspace.dual_finrank_eq, charRep_dualRep, inv_inv]

def avgOp {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {f : Ksub n → ℂ} (hf : Continuous f) {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) :
    Module.End ℂ M where
  toFun x :=
    let b := Module.finBasis ℂ M
    ∑ i, (∫ k : Ksub n, f k * b.repr (ρ k x) i ∂haarK n) • b i
  map_add' x y := by
    let b := Module.finBasis ℂ M
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    have heq : (fun k : Ksub n => f k * b.repr (ρ k (x + y)) i) =
        fun k => f k * b.repr (ρ k x) i + f k * b.repr (ρ k y) i := by
      funext k
      rw [map_add, map_add, Finsupp.add_apply, mul_add]
    have hx : Integrable (fun k : Ksub n => f k * b.repr (ρ k x) i) (haarK n) :=
      haarK_integrable (hf.mul (hρ x (b.coord i)))
    have hy : Integrable (fun k : Ksub n => f k * b.repr (ρ k y) i) (haarK n) :=
      haarK_integrable (hf.mul (hρ y (b.coord i)))
    rw [heq]
    exact integral_add hx hy
  map_smul' c x := by
    let b := Module.finBasis ℂ M
    dsimp only
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    have heq : (fun k : Ksub n => f k * b.repr (ρ k (c • x)) i) =
        fun k => c * (f k * b.repr (ρ k x) i) := by
      funext k
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring
    rw [heq, integral_const_mul]

theorem alpha_avgOp {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {f : Ksub n → ℂ} (hf : Continuous f) {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ)
    (α : Module.Dual ℂ M) (x : M) :
    α (avgOp hf hρ x) = ∫ k : Ksub n, f k * α (ρ k x) ∂haarK n := by
  let b := Module.finBasis ℂ M
  change α (∑ i, (∫ k : Ksub n, f k * b.repr (ρ k x) i ∂haarK n) • b i) = _
  rw [map_sum]
  have h1 : ∀ i, α ((∫ k : Ksub n, f k * b.repr (ρ k x) i ∂haarK n) • b i) =
      ∫ k : Ksub n, f k * b.repr (ρ k x) i * α (b i) ∂haarK n := fun i => by
    rw [map_smul, smul_eq_mul, ← integral_mul_const]
  simp_rw [h1]
  have hint : ∀ i ∈ Finset.univ,
      Integrable (fun k : Ksub n => f k * b.repr (ρ k x) i * α (b i)) (haarK n) := fun i _ =>
    haarK_integrable ((hf.mul (hρ x (b.coord i))).mul continuous_const)
  rw [← integral_finsetSum Finset.univ hint]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  have hexp : α (ρ k x) = ∑ i, b.repr (ρ k x) i * α (b i) := by
    conv_lhs => rw [← b.sum_repr (ρ k x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem avgOp_intertwine {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [FiniteDimensional ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [FiniteDimensional ℂ M₂]
    {f : Ksub n → ℂ} (hf : Continuous f)
    {ρ₁ : Ksub n →* Module.End ℂ M₁} (hρ₁ : ContRep ρ₁)
    {ρ₂ : Ksub n →* Module.End ℂ M₂} (hρ₂ : ContRep ρ₂)
    (T : M₁ →ₗ[ℂ] M₂) (hT : ∀ k : Ksub n, T.comp (ρ₁ k) = (ρ₂ k).comp T) (x : M₁) :
    T (avgOp hf hρ₁ x) = avgOp hf hρ₂ (T x) := by
  refine eq_of_forall_dual fun α => ?_
  change (α.comp T) (avgOp hf hρ₁ x) = α (avgOp hf hρ₂ (T x))
  rw [alpha_avgOp hf hρ₁ (α.comp T) x, alpha_avgOp hf hρ₂ α (T x)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have hk := LinearMap.congr_fun (hT k) x
  exact congrArg (fun z => f k * α z) hk

def homRep {W M : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
    (ρW : Ksub n →* Module.End ℂ W) (ρM : Ksub n →* Module.End ℂ M) :
    Ksub n →* Module.End ℂ (W →ₗ[ℂ] M) where
  toFun k :=
    { toFun := fun A => (ρM k).comp (A.comp (ρW k⁻¹))
      map_add' := fun A B => by ext w; simp
      map_smul' := fun c A => by ext w; simp }
  map_one' := by
    ext A w
    simp
  map_mul' k₁ k₂ := by
    ext A w
    simp [mul_inv_rev]

def homEquiv {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] :
    (W →ₗ[ℂ] M) ≃ₗ[ℂ] (Fin (Module.finrank ℂ M) × Fin (Module.finrank ℂ W) → ℂ) :=
  let bW := Module.finBasis ℂ W
  let bM := Module.finBasis ℂ M
  { toFun := fun A p => bM.coord p.1 (A (bW p.2))
    map_add' := fun A B => by funext p; simp
    map_smul' := fun c A => by funext p; simp
    invFun := fun c => ∑ p : Fin (Module.finrank ℂ M) × Fin (Module.finrank ℂ W),
      c p • (bW.coord p.2).smulRight (bM p.1)
    left_inv := fun A => by
      apply bW.ext
      intro j
      dsimp only
      rw [LinearMap.sum_apply, Fintype.sum_prod_type]
      simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply]
      have h1 : ∀ i, ∑ j', bM.repr (A (bW j')) i • (bW.repr (bW j) j' • bM i) =
          bM.repr (A (bW j)) i • bM i := fun i => by
        rw [Finset.sum_eq_single j]
        · simp [bW.repr_self]
        · intro j' _ hne
          rw [bW.repr_self, Finsupp.single_eq_of_ne hne, zero_smul, smul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      exact bM.sum_repr (A (bW j))
    right_inv := fun c => by
      funext ⟨i, j⟩
      dsimp only
      rw [LinearMap.sum_apply, map_sum, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [bW.repr_self, bM.repr_self]
        · intro j' _ hne
          simp [bW.repr_self, Finsupp.single_eq_of_ne hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro i' _ hne
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [bM.repr_self, Finsupp.single_eq_of_ne hne.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi }

def homBasis {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] :
    Module.Basis (Fin (Module.finrank ℂ M) × Fin (Module.finrank ℂ W)) ℂ (W →ₗ[ℂ] M) :=
  Module.Basis.ofEquivFun homEquiv

theorem contRep_homRep {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hρM : ContRep ρM) :
    ContRep (homRep ρW ρM) := by
  let bW := Module.finBasis ℂ W
  let bM := Module.finBasis ℂ M
  let bH := homBasis (W := W) (M := M)
  intro A α
  have heq : (fun k : Ksub n => α (homRep ρW ρM k A)) =
      fun k => ∑ p : Fin (Module.finrank ℂ M) × Fin (Module.finrank ℂ W),
        (∑ l : Fin (Module.finrank ℂ W),
          bW.coord l (ρW k⁻¹ (bW p.2)) * bM.coord p.1 (ρM k (A (bW l)))) * α (bH p) := by
    funext k
    conv_lhs => rw [← bH.sum_repr (homRep ρW ρM k A)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    change bM.coord p.1 (ρM k (A (ρW k⁻¹ (bW p.2)))) = _
    conv_lhs => rw [← bW.sum_repr (ρW k⁻¹ (bW p.2))]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
    rfl
  rw [heq]
  refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ (hρM (A (bW l)) (bM.coord p.1))
  exact (hρW (bW p.2) (bW.coord l)).comp continuous_inv

theorem exists_compl_invSub {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) {S : Submodule ℂ M} (hS : InvSub ρ S) :
    ∃ T : Submodule ℂ M, InvSub ρ T ∧ IsCompl S T := by
  obtain ⟨T₀, hST₀⟩ := Submodule.exists_isCompl S
  let p₀ : Module.End ℂ M := S.subtype.comp (Submodule.projectionOnto S T₀ hST₀)
  let p : Module.End ℂ M :=
    avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const (contRep_homRep hρ hρ) p₀
  have hp_eval : ∀ (α : Module.Dual ℂ M) (x : M),
      α (p x) = ∫ k : Ksub n, α (ρ k (p₀ (ρ k⁻¹ x))) ∂haarK n := by
    intro α x
    let ev : Module.Dual ℂ (Module.End ℂ M) :=
      { toFun := fun A => α (A x)
        map_add' := fun A B => by simp
        map_smul' := fun c A => by simp }
    have h := alpha_avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const
      (contRep_homRep hρ hρ) ev p₀
    simpa [p, ev, homRep] using h
  have hp_mem : ∀ x : M, p x ∈ S := by
    intro x
    by_contra hxS
    let q := S.mkQ
    have hq0 : q (p x) ≠ 0 := by
      intro h0
      exact hxS ((Submodule.Quotient.mk_eq_zero S).mp h0)
    let bQ := Module.finBasis ℂ (M ⧸ S)
    obtain ⟨i, hi⟩ : ∃ i, bQ.repr (q (p x)) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq0
      apply bQ.repr.injective
      ext i
      rw [map_zero, Finsupp.zero_apply]
      exact hall i
    let α : Module.Dual ℂ M := (bQ.coord i).comp q
    have hαS : ∀ s ∈ S, α s = 0 := fun s hs => by
      simp [α, q, (Submodule.Quotient.mk_eq_zero S).mpr hs]
    have h0 : α (p x) = 0 := by
      rw [hp_eval α x]
      have hz : (fun k : Ksub n => α (ρ k (p₀ (ρ k⁻¹ x)))) = fun _ => 0 := by
        funext k
        exact hαS _ (hS k _ (Submodule.projectionOnto S T₀ hST₀ (ρ k⁻¹ x)).2)
      rw [hz, integral_zero]
    exact hi h0
  have hp_fix : ∀ s ∈ S, p s = s := by
    intro s hs
    refine eq_of_forall_dual fun α => ?_
    rw [hp_eval α s]
    have hc : (fun k : Ksub n => α (ρ k (p₀ (ρ k⁻¹ s)))) = fun _ => α s := by
      funext k
      have hk : p₀ (ρ k⁻¹ s) = ρ k⁻¹ s := by
        change (Submodule.projectionOnto S T₀ hST₀ (ρ k⁻¹ s)).1 = ρ k⁻¹ s
        exact congrArg Subtype.val
          (Submodule.projectionOnto_apply_left hST₀ ⟨ρ k⁻¹ s, hS k⁻¹ s hs⟩)
      rw [hk]
      have hm : ρ k (ρ k⁻¹ s) = s := by
        change (ρ k * ρ k⁻¹) s = s
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [hm]
    rw [hc, integral_const, probReal_univ, one_smul]
  have hp_comm : ∀ (h : Ksub n) (x : M), p (ρ h x) = ρ h (p x) := by
    intro h x
    refine eq_of_forall_dual fun α => ?_
    change α (p (ρ h x)) = (α.comp (ρ h)) (p x)
    rw [hp_eval α (ρ h x), hp_eval (α.comp (ρ h)) x]
    rw [← integral_mul_left_eq_self (μ := haarK n)
      (fun k : Ksub n => α (ρ k (p₀ (ρ k⁻¹ (ρ h x))))) h]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    have h1 : ρ (h * k)⁻¹ (ρ h x) = ρ k⁻¹ x := by
      change (ρ (h * k)⁻¹ * ρ h) x = ρ k⁻¹ x
      rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : ρ (h * k) (p₀ (ρ k⁻¹ x)) = ρ h (ρ k (p₀ (ρ k⁻¹ x))) := by
      rw [map_mul]
      rfl
    rw [h1, h2]
    rfl
  refine ⟨LinearMap.ker p, ?_, ?_⟩
  · intro k x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hp_comm, hx, map_zero]
  · rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      have h1 : p x = x := hp_fix x hx.1
      have h2 : p x = 0 := hx.2
      rw [← h1, h2]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have heq : x = p x + (x - p x) := by abel
      rw [heq]
      refine Submodule.add_mem_sup (hp_mem x) ?_
      rw [LinearMap.mem_ker, map_sub, hp_fix (p x) (hp_mem x), sub_self]

theorem irred_map_subtype {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} {S₀ : Submodule ℂ M} (hS₀ : InvSub ρ S₀)
    {U : Submodule ℂ S₀} (hinv : InvSub (restrictRep hS₀) U)
    (hirr : IsIrredRep (restrictRep hinv)) :
    ∃ hinv' : InvSub ρ (U.map S₀.subtype), IsIrredRep (restrictRep hinv') := by
  have hinv' : InvSub ρ (U.map S₀.subtype) := by
    intro k x hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨restrictRep hS₀ k s, hinv k s hs, rfl⟩
  refine ⟨hinv', ?_⟩
  let e : U ≃ₗ[ℂ] ↥(U.map S₀.subtype) :=
    LinearEquiv.ofInjective (S₀.subtype.comp U.subtype)
      (Subtype.val_injective.comp Subtype.val_injective) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])
  refine ⟨e.nontrivial_congr.mp hirr.1, fun W hW => ?_⟩
  have hW' : InvSub (restrictRep hinv) (W.comap e.toLinearMap) := fun k s hs => hW k (e s) hs
  rcases hirr.2 (W.comap e.toLinearMap) hW' with hb | ht
  · left
    rw [eq_bot_iff]
    intro x hx
    have : e.symm x ∈ W.comap e.toLinearMap := by simpa using hx
    rw [hb, Submodule.mem_bot] at this
    exact (e.symm.map_eq_zero_iff).mp this
  · right
    rw [eq_top_iff]
    intro x _
    have : e.symm x ∈ W.comap e.toLinearMap := by rw [ht]; exact Submodule.mem_top
    simpa using this

theorem exists_irred_iSup_aux :
    ∀ (d : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (ρ : Ksub n →* Module.End ℂ M), ContRep ρ → Module.finrank ℂ M ≤ d →
      ∃ (m : ℕ) (S : Fin m → Submodule ℂ M),
        (∀ i, ∃ hS : InvSub ρ (S i), IsIrredRep (restrictRep hS)) ∧
        ⨆ i, S i = ⊤ := by
  intro d
  induction d with
  | zero =>
    intro M _ _ _ ρ _ hd
    have h0 : Module.finrank ℂ M = 0 := Nat.le_zero.mp hd
    have : Subsingleton M := (Module.finrank_zero_iff (R := ℂ)).mp h0
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro M _ _ _ ρ hρ hd
    by_cases h0 : Module.finrank ℂ M = 0
    · exact ih ρ hρ (by omega)
    · have hnt : Nontrivial M := (Module.finrank_pos_iff (R := ℂ)).mp (Nat.pos_of_ne_zero h0)
      by_cases hirr : IsIrredRep ρ
      · refine ⟨1, fun _ => ⊤, fun _ => ⟨fun _ _ _ => Submodule.mem_top, ?_⟩, by simp⟩
        refine ⟨⟨⟨(exists_pair_ne M).choose, Submodule.mem_top⟩,
            ⟨(exists_pair_ne M).choose_spec.choose, Submodule.mem_top⟩,
            fun h => (exists_pair_ne M).choose_spec.choose_spec (congrArg Subtype.val h)⟩,
          fun U hU => ?_⟩
        let U' : Submodule ℂ M := U.map (⊤ : Submodule ℂ M).subtype
        have hU' : InvSub ρ U' := by
          intro k x hx
          obtain ⟨⟨u, hu⟩, huU, rfl⟩ := hx
          exact ⟨⟨ρ k u, Submodule.mem_top⟩, hU k ⟨u, hu⟩ huU, rfl⟩
        rcases hirr.2 U' hU' with hbot | htop
        · left
          rw [eq_bot_iff]
          intro x hx
          have : x.1 ∈ U' := ⟨x, hx, rfl⟩
          rw [hbot, Submodule.mem_bot] at this
          exact Subtype.ext this
        · right
          rw [eq_top_iff]
          intro x _
          have : x.1 ∈ U' := by rw [htop]; exact Submodule.mem_top
          obtain ⟨y, hy, hyx⟩ := this
          rwa [Subtype.ext hyx.symm]
      · have hex : ∃ S₀ : Submodule ℂ M, InvSub ρ S₀ ∧ S₀ ≠ ⊥ ∧ S₀ ≠ ⊤ := by
          by_contra hall
          apply hirr
          refine ⟨hnt, fun S hS => ?_⟩
          by_contra hne
          push Not at hne
          exact hall ⟨S, hS, hne.1, hne.2⟩
        obtain ⟨S₀, hS₀, hSbot, hStop⟩ := hex
        obtain ⟨T₀, hT₀, hST⟩ := exists_compl_invSub hρ hS₀
        have hTbot : T₀ ≠ ⊥ := fun hT => hStop (by simpa [hT] using hST.sup_eq_top)
        have hsum := Submodule.finrank_add_eq_of_isCompl hST
        have hSpos : 0 < Module.finrank ℂ S₀ :=
          (Module.finrank_pos_iff (R := ℂ)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hSbot)
        have hTpos : 0 < Module.finrank ℂ T₀ :=
          (Module.finrank_pos_iff (R := ℂ)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hTbot)
        obtain ⟨m₁, S₁, hI₁, hsup₁⟩ := ih (restrictRep hS₀) (contRep_restrict hρ hS₀) (by omega)
        obtain ⟨m₂, S₂, hI₂, hsup₂⟩ := ih (restrictRep hT₀) (contRep_restrict hρ hT₀) (by omega)
        let F : Fin (m₁ + m₂) → Submodule ℂ M :=
          Fin.addCases (fun i => (S₁ i).map S₀.subtype) (fun j => (S₂ j).map T₀.subtype)
        refine ⟨m₁ + m₂, F, ?_, ?_⟩
        · intro idx
          refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · have hF : F (Fin.castAdd m₂ i) = (S₁ i).map S₀.subtype := Fin.addCases_left i
            rw [hF]
            obtain ⟨hinv, hirr₁⟩ := hI₁ i
            exact irred_map_subtype hS₀ hinv hirr₁
          · have hF : F (Fin.natAdd m₁ j) = (S₂ j).map T₀.subtype := Fin.addCases_right j
            rw [hF]
            obtain ⟨hinv, hirr₂⟩ := hI₂ j
            exact irred_map_subtype hT₀ hinv hirr₂
        · rw [eq_top_iff, ← hST.sup_eq_top]
          refine sup_le ?_ ?_
          · intro x hx
            have h1 : (⟨x, hx⟩ : S₀) ∈ ⨆ i, S₁ i := by rw [hsup₁]; exact Submodule.mem_top
            have h2 : x ∈ (⨆ i, S₁ i).map S₀.subtype := ⟨⟨x, hx⟩, h1, rfl⟩
            rw [Submodule.map_iSup] at h2
            have hle : (⨆ i, (S₁ i).map S₀.subtype) ≤ ⨆ idx, F idx :=
              iSup_le fun i => le_iSup_of_le (Fin.castAdd m₂ i) (by simp only [F, Fin.addCases_left]; exact le_rfl)
            exact hle h2
          · intro x hx
            have h1 : (⟨x, hx⟩ : T₀) ∈ ⨆ j, S₂ j := by rw [hsup₂]; exact Submodule.mem_top
            have h2 : x ∈ (⨆ j, S₂ j).map T₀.subtype := ⟨⟨x, hx⟩, h1, rfl⟩
            rw [Submodule.map_iSup] at h2
            have hle : (⨆ j, (S₂ j).map T₀.subtype) ≤ ⨆ idx, F idx :=
              iSup_le fun j => le_iSup_of_le (Fin.natAdd m₁ j) (by simp only [F, Fin.addCases_right]; exact le_rfl)
            exact hle h2

theorem exists_irred_iSup {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hρ : ContRep ρ) :
    ∃ (m : ℕ) (S : Fin m → Submodule ℂ M),
      (∀ i, ∃ hS : InvSub ρ (S i), IsIrredRep (restrictRep hS)) ∧
      ⨆ i, S i = ⊤ :=
  exists_irred_iSup_aux (Module.finrank ℂ M) ρ hρ le_rfl

theorem schur_zero_or_bijective {W M : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup M] [Module ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hW : IsIrredRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hM : IsIrredRep ρM)
    (T : W →ₗ[ℂ] M) (hT : ∀ k : Ksub n, T.comp (ρW k) = (ρM k).comp T) :
    T = 0 ∨ Function.Bijective T := by
  have hker : InvSub ρW (LinearMap.ker T) := fun k w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    have := LinearMap.congr_fun (hT k) w
    change T (ρW k w) = ρM k (T w) at this
    rw [this, hw, map_zero]
  have hran : InvSub ρM (LinearMap.range T) := fun k m hm => by
    obtain ⟨w, rfl⟩ := hm
    have := LinearMap.congr_fun (hT k) w
    change T (ρW k w) = ρM k (T w) at this
    exact ⟨ρW k w, this⟩
  rcases hW.2 (LinearMap.ker T) hker with hkbot | hktop
  · right
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hkbot
    rcases hM.2 (LinearMap.range T) hran with hrbot | hrtop
    · exfalso
      obtain ⟨w₁, w₂, hne⟩ := hW.1.exists_pair_ne
      have h1 : T (w₁ - w₂) ∈ LinearMap.range T := ⟨w₁ - w₂, rfl⟩
      rw [hrbot, Submodule.mem_bot] at h1
      exact hne (sub_eq_zero.mp (hinj (h1.trans (map_zero T).symm)))
    · exact ⟨hinj, LinearMap.range_eq_top.mp hrtop⟩
  · left
    ext w
    have : w ∈ LinearMap.ker T := hktop ▸ Submodule.mem_top
    exact this

theorem schur_end {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M} (hI : IsIrredRep ρ)
    (T : Module.End ℂ M) (hT : ∀ k : Ksub n, T.comp (ρ k) = (ρ k).comp T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have : Nontrivial M := hI.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let S := LinearMap.ker (T - μ • LinearMap.id)
  have hS : InvSub ρ S := fun k x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    have hc := LinearMap.congr_fun (hT k) x
    change T (ρ k x) = ρ k (T x) at hc
    rw [hc, sub_eq_zero.mp hx, map_smul, sub_self]
  have hSne : S ≠ ⊥ := by
    intro hb
    apply hv.2
    have hvS : v ∈ S := by
      rw [LinearMap.mem_ker]
      simp [hv.apply_eq_smul]
    rwa [hb, Submodule.mem_bot] at hvS
  have hStop : S = ⊤ := (hI.2 S hS).resolve_left hSne
  refine ⟨μ, ?_⟩
  ext x
  have hx : x ∈ S := hStop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hx
  exact sub_eq_zero.mp hx

theorem trace_idempotent {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (P : Module.End ℂ M) (hP : P.comp P = P) :
    LinearMap.trace ℂ M P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨y, rfl⟩, hx⟩
      rw [Submodule.mem_bot]
      have h1 := LinearMap.congr_fun hP y
      exact h1.symm.trans hx
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have heq : x = P x + (x - P x) := by abel
      rw [heq]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hPx : P (P x) = P x := LinearMap.congr_fun hP x
      rw [hPx, sub_self]
  let b₁ := Module.finBasis ℂ (LinearMap.range P)
  let b₂ := Module.finBasis ℂ (LinearMap.ker P)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b := (b₁.prod b₂).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have h1 : ∀ i, b.repr (P (b (Sum.inl i))) (Sum.inl i) = 1 := fun i => by
    have hbi : b (Sum.inl i) = (b₁ i).1 := by
      simp [b, e]
    have hPb : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]
      obtain ⟨y, hy⟩ := (b₁ i).2
      rw [← hy]
      exact LinearMap.congr_fun hP y
    rw [hPb, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, b.repr (P (b (Sum.inr j))) (Sum.inr j) = 0 := fun j => by
    have hbj : b (Sum.inr j) = (b₂ j).1 := by
      simp [b, e]
    have hPb : P (b (Sum.inr j)) = 0 := by
      rw [hbj]
      exact (b₂ j).2
    rw [hPb, map_zero, Finsupp.zero_apply]
  simp [h1, h2]

theorem trace_conjAvg {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hρM : ContRep ρM) :
    LinearMap.trace ℂ (W →ₗ[ℂ] M)
        (avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const (contRep_homRep hρW hρM)) =
      ∫ k : Ksub n, charRep ρW k⁻¹ * charRep ρM k ∂haarK n := by
  let bW := Module.finBasis ℂ W
  let bM := Module.finBasis ℂ M
  let bH := homBasis (W := W) (M := M)
  rw [LinearMap.trace_eq_matrix_trace ℂ bH, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ p : Fin (Module.finrank ℂ M) × Fin (Module.finrank ℂ W),
      bH.repr (avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const
        (contRep_homRep hρW hρM) (bH p)) p =
      ∫ k : Ksub n, bW.coord p.2 (ρW k⁻¹ (bW p.2)) * bM.coord p.1 (ρM k (bM p.1)) ∂haarK n := by
    intro ⟨i, j⟩
    have ha := alpha_avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const
      (contRep_homRep hρW hρM) (bH.coord (i, j)) (bH (i, j))
    change bH.coord (i, j) _ = _
    rw [ha]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [one_mul]
    have hbH : bH (i, j) = (bW.coord j).smulRight (bM i) := by
      apply bH.repr.injective
      ext ⟨i', j'⟩
      rw [bH.repr_self]
      change Finsupp.single (i, j) (1 : ℂ) (i', j') =
        bM.coord i' (((bW.coord j).smulRight (bM i)) (bW j'))
      rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply, bW.repr_self, bM.repr_self]
      by_cases hi : i = i' <;> by_cases hj : j = j'
      · subst hi; subst hj; simp
      · subst hi
        have hne : (i, j) ≠ (i, j') := fun h => hj (congrArg Prod.snd h)
        simp [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne hj]
      · subst hj
        have hne : (i, j) ≠ (i', j) := fun h => hi (congrArg Prod.fst h)
        simp [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hi)]
      · have hne : (i, j) ≠ (i', j') := fun h => hi (congrArg Prod.fst h)
        simp [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hi)]
    change bM.coord i (ρM k (bH (i, j) (ρW k⁻¹ (bW j)))) = _
    rw [hbH, LinearMap.smulRight_apply, map_smul, map_smul, smul_eq_mul]
  simp_rw [hterm]
  have hint : ∀ p : Fin (Module.finrank ℂ M) × Fin (Module.finrank ℂ W), p ∈ Finset.univ →
      Integrable (fun k : Ksub n =>
        bW.coord p.2 (ρW k⁻¹ (bW p.2)) * bM.coord p.1 (ρM k (bM p.1))) (haarK n) := fun p _ =>
    haarK_integrable (((hρW (bW p.2) (bW.coord p.2)).comp continuous_inv).mul
      (hρM (bM p.1) (bM.coord p.1)))
  rw [← integral_finsetSum Finset.univ hint]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [Fintype.sum_prod_type]
  have hcW : charRep ρW k⁻¹ = ∑ j, bW.coord j (ρW k⁻¹ (bW j)) := by
    unfold charRep
    rw [LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; rfl
  have hcM : charRep ρM k = ∑ i, bM.coord i (ρM k (bM i)) := by
    unfold charRep
    rw [LinearMap.trace_eq_matrix_trace ℂ bM, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; rfl
  rw [hcW, hcM, Finset.sum_mul_sum, Finset.sum_comm]

theorem avgOp_projKernel_comm {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hρM : ContRep ρM) (h : Ksub n) :
    (avgOp (continuous_projKernel hρW) hρM).comp (ρM h) =
      (ρM h).comp (avgOp (continuous_projKernel hρW) hρM) := by
  ext x
  refine eq_of_forall_dual fun α => ?_
  change α (avgOp (continuous_projKernel hρW) hρM (ρM h x)) =
    (α.comp (ρM h)) (avgOp (continuous_projKernel hρW) hρM x)
  rw [alpha_avgOp, alpha_avgOp]
  calc ∫ k : Ksub n, projKernel ρW k * α (ρM k (ρM h x)) ∂haarK n
      = ∫ k : Ksub n, projKernel ρW ((k * h) * h⁻¹) * α (ρM (k * h) x) ∂haarK n := by
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        dsimp only
        rw [mul_inv_cancel_right, map_mul]
        rfl
    _ = ∫ u : Ksub n, projKernel ρW (u * h⁻¹) * α (ρM u x) ∂haarK n :=
        integral_mul_right_eq_self (μ := haarK n)
          (fun u : Ksub n => projKernel ρW (u * h⁻¹) * α (ρM u x)) h
    _ = ∫ k : Ksub n, projKernel ρW ((h * k) * h⁻¹) * α (ρM (h * k) x) ∂haarK n :=
        (integral_mul_left_eq_self (μ := haarK n)
          (fun u : Ksub n => projKernel ρW (u * h⁻¹) * α (ρM u x)) h).symm
    _ = ∫ k : Ksub n, projKernel ρW k * α (ρM h (ρM k x)) ∂haarK n := by
        refine integral_congr_ae (Eventually.of_forall fun k => ?_)
        dsimp only
        have hc : projKernel ρW (h * k * h⁻¹) = projKernel ρW k := by
          unfold projKernel
          rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, charRep_conj]
        rw [hc, map_mul]
        rfl

theorem trace_avgOp_projKernel {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hρM : ContRep ρM) :
    LinearMap.trace ℂ M (avgOp (continuous_projKernel hρW) hρM) =
      (Module.finrank ℂ W : ℂ) * ∫ k : Ksub n, charRep ρW k⁻¹ * charRep ρM k ∂haarK n := by
  let bM := Module.finBasis ℂ M
  rw [LinearMap.trace_eq_matrix_trace ℂ bM, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ i, bM.repr (avgOp (continuous_projKernel hρW) hρM (bM i)) i =
      ∫ k : Ksub n, projKernel ρW k * bM.coord i (ρM k (bM i)) ∂haarK n := fun i =>
    alpha_avgOp (continuous_projKernel hρW) hρM (bM.coord i) (bM i)
  simp_rw [hterm]
  have hint : ∀ i ∈ Finset.univ,
      Integrable (fun k : Ksub n => projKernel ρW k * bM.coord i (ρM k (bM i))) (haarK n) :=
    fun i _ => haarK_integrable ((continuous_projKernel hρW).mul (hρM (bM i) (bM.coord i)))
  rw [← integral_finsetSum Finset.univ hint]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  have hcM : charRep ρM k = ∑ i, bM.coord i (ρM k (bM i)) := by
    unfold charRep
    rw [LinearMap.trace_eq_matrix_trace ℂ bM, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; rfl
  rw [hcM, ← Finset.mul_sum]
  unfold projKernel
  ring

theorem avgOp_projKernel_irred {W M : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hρM : ContRep ρM) (hIM : IsIrredRep ρM) :
    avgOp (continuous_projKernel hρW) hρM = LinearMap.id ∨
      avgOp (continuous_projKernel hρW) hρM = 0 := by
  obtain ⟨c, hc⟩ := schur_end hIM (avgOp (continuous_projKernel hρW) hρM)
    (avgOp_projKernel_comm hρW hρM)
  let Ψ : Module.End ℂ (W →ₗ[ℂ] M) :=
    avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const (contRep_homRep hρW hρM)
  have hΨ_eval : ∀ (A : W →ₗ[ℂ] M) (w : W) (α : Module.Dual ℂ M),
      α (Ψ A w) = ∫ k : Ksub n, α (ρM k (A (ρW k⁻¹ w))) ∂haarK n := by
    intro A w α
    let ev : Module.Dual ℂ (W →ₗ[ℂ] M) :=
      { toFun := fun B => α (B w)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have h := alpha_avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const
      (contRep_homRep hρW hρM) ev A
    simpa [Ψ, ev, homRep] using h
  have hΨ_inv : ∀ (A : W →ₗ[ℂ] M) (h : Ksub n), (Ψ A).comp (ρW h) = (ρM h).comp (Ψ A) := by
    intro A h
    ext w
    refine eq_of_forall_dual fun α => ?_
    change α (Ψ A (ρW h w)) = (α.comp (ρM h)) (Ψ A w)
    rw [hΨ_eval A (ρW h w) α, hΨ_eval A w (α.comp (ρM h))]
    rw [← integral_mul_left_eq_self (μ := haarK n)
      (fun k : Ksub n => α (ρM k (A (ρW k⁻¹ (ρW h w))))) h]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    have h1 : ρW (h * k)⁻¹ (ρW h w) = ρW k⁻¹ w := by
      change (ρW (h * k)⁻¹ * ρW h) w = ρW k⁻¹ w
      rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : ρM (h * k) (A (ρW k⁻¹ w)) = ρM h (ρM k (A (ρW k⁻¹ w))) := by
      rw [map_mul]
      rfl
    rw [h1, h2]
    rfl
  have hΨ_fix : ∀ A : W →ₗ[ℂ] M, (∀ k : Ksub n, A.comp (ρW k) = (ρM k).comp A) → Ψ A = A := by
    intro A hA
    ext w
    refine eq_of_forall_dual fun α => ?_
    rw [hΨ_eval A w α]
    have hc1 : (fun k : Ksub n => α (ρM k (A (ρW k⁻¹ w)))) = fun _ => α (A w) := by
      funext k
      have hk := LinearMap.congr_fun (hA k⁻¹) w
      change A (ρW k⁻¹ w) = ρM k⁻¹ (A w) at hk
      rw [hk]
      have hm : ρM k (ρM k⁻¹ (A w)) = A w := by
        change (ρM k * ρM k⁻¹) (A w) = A w
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [hm]
    rw [hc1, integral_const, probReal_univ, one_smul]
  have hΨ_idem : Ψ.comp Ψ = Ψ := by
    ext A w
    exact congrArg (fun f : W →ₗ[ℂ] M => f w) (hΨ_fix (Ψ A) (hΨ_inv A))
  have htr : c * (Module.finrank ℂ M : ℂ) =
      (Module.finrank ℂ W : ℂ) * (Module.finrank ℂ (LinearMap.range Ψ) : ℂ) := by
    have h1 := trace_avgOp_projKernel hρW hρM
    rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm,
      ← trace_conjAvg hρW hρM, trace_idempotent Ψ hΨ_idem] at h1
    rw [mul_comm] at h1
    exact h1
  have hMpos : (Module.finrank ℂ M : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Module.finrank_pos_iff (R := ℂ)).mpr hIM.1).ne'
  by_cases hr : LinearMap.range Ψ = ⊥
  · right
    have hr0 : Module.finrank ℂ (LinearMap.range Ψ) = 0 := by rw [hr]; exact finrank_bot ℂ _
    rw [hr0, Nat.cast_zero, mul_zero] at htr
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hMpos
    rw [hc, hc0, zero_smul]
  · left
    obtain ⟨T, hTmem, hTne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
    obtain ⟨A, rfl⟩ := hTmem
    have hTbij : Function.Bijective (Ψ A) :=
      (schur_zero_or_bijective hIW hIM (Ψ A) (hΨ_inv A)).resolve_left hTne
    let e : W ≃ₗ[ℂ] M := LinearEquiv.ofBijective (Ψ A) hTbij
    have hdim : Module.finrank ℂ W = Module.finrank ℂ M := e.finrank_eq
    have hspan : LinearMap.range Ψ = Submodule.span ℂ {Ψ A} := by
      apply le_antisymm
      · rintro _ ⟨B, rfl⟩
        have hcomp : ∀ k : Ksub n,
            (e.symm.toLinearMap.comp (Ψ B)).comp (ρW k) =
              (ρW k).comp (e.symm.toLinearMap.comp (Ψ B)) := by
          intro k
          ext w
          apply e.injective
          change Ψ A (e.symm (Ψ B (ρW k w))) = Ψ A (ρW k (e.symm (Ψ B w)))
          rw [show Ψ A (e.symm (Ψ B (ρW k w))) = Ψ B (ρW k w) from e.apply_symm_apply _]
          have h1 := LinearMap.congr_fun (hΨ_inv B k) w
          have h2 := LinearMap.congr_fun (hΨ_inv A k) (e.symm (Ψ B w))
          change Ψ B (ρW k w) = ρM k (Ψ B w) at h1
          change Ψ A (ρW k (e.symm (Ψ B w))) = ρM k (Ψ A (e.symm (Ψ B w))) at h2
          rw [h1, h2, show Ψ A (e.symm (Ψ B w)) = Ψ B w from e.apply_symm_apply _]
        obtain ⟨a, ha⟩ := schur_end hIW (e.symm.toLinearMap.comp (Ψ B)) hcomp
        have hBeq : Ψ B = a • Ψ A := by
          ext w
          have hw := LinearMap.congr_fun ha w
          change e.symm (Ψ B w) = a • w at hw
          have := congrArg e hw
          simpa [e] using this
        rw [hBeq]
        exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨A, rfl⟩
    have hr1 : Module.finrank ℂ (LinearMap.range Ψ) = 1 := by
      rw [hspan, finrank_span_singleton hTne]
    rw [hr1, Nat.cast_one, mul_one, hdim] at htr
    have hc1 : c = 1 := mul_right_cancel₀ hMpos (htr.trans (one_mul _).symm)
    rw [hc, hc1, one_smul]

theorem avgOp_projKernel_self {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW) :
    avgOp (continuous_projKernel hρW) hρW = LinearMap.id := by
  rcases avgOp_projKernel_irred hρW hIW hρW hIW with h1 | h0
  · exact h1
  · exfalso
    have htr := trace_avgOp_projKernel hρW hρW
    rw [h0, map_zero] at htr
    let Ψ : Module.End ℂ (W →ₗ[ℂ] W) :=
      avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const (contRep_homRep hρW hρW)
    have hΨ_id : Ψ LinearMap.id = LinearMap.id := by
      ext w
      refine eq_of_forall_dual fun α => ?_
      let ev : Module.Dual ℂ (W →ₗ[ℂ] W) :=
        { toFun := fun B => α (B w)
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      have h := alpha_avgOp (f := fun _ : Ksub n => (1 : ℂ)) continuous_const
        (contRep_homRep hρW hρW) ev LinearMap.id
      change α (Ψ LinearMap.id w) = _
      have hev : (fun k : Ksub n => (1 : ℂ) * ev (homRep ρW ρW k LinearMap.id)) =
          fun _ => α w := by
        funext k
        rw [one_mul]
        change α (ρW k (ρW k⁻¹ w)) = α w
        have hm : ρW k (ρW k⁻¹ w) = w := by
          change (ρW k * ρW k⁻¹) w = w
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [hm]
      rw [show α (Ψ LinearMap.id w) = ev (Ψ LinearMap.id) from rfl, h, hev,
        integral_const, probReal_univ, one_smul]
      rfl
    have hΨ_inv : ∀ (A : W →ₗ[ℂ] W) (h : Ksub n), (Ψ A).comp (ρW h) = (ρW h).comp (Ψ A) := by
      intro A h
      ext w
      refine eq_of_forall_dual fun α => ?_
      let ev1 : Module.Dual ℂ (W →ₗ[ℂ] W) :=
        { toFun := fun B => α (B (ρW h w))
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      let ev2 : Module.Dual ℂ (W →ₗ[ℂ] W) :=
        { toFun := fun B => α (ρW h (B w))
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      change ev1 (Ψ A) = ev2 (Ψ A)
      rw [alpha_avgOp _ _ ev1 A, alpha_avgOp _ _ ev2 A]
      rw [← integral_mul_left_eq_self (μ := haarK n)
        (fun k : Ksub n => (1 : ℂ) * ev1 (homRep ρW ρW k A)) h]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [one_mul, ev1, ev2, LinearMap.coe_mk, AddHom.coe_mk, homRep, MonoidHom.coe_mk,
        OneHom.coe_mk, LinearMap.comp_apply]
      have h1 : ρW (h * k)⁻¹ (ρW h w) = ρW k⁻¹ w := by
        change (ρW (h * k)⁻¹ * ρW h) w = ρW k⁻¹ w
        rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      have h2 : ρW (h * k) (A (ρW k⁻¹ w)) = ρW h (ρW k (A (ρW k⁻¹ w))) := by
        rw [map_mul]
        rfl
      rw [h1, h2]
    have hΨ_idem : Ψ.comp Ψ = Ψ := by
      ext A w
      refine eq_of_forall_dual fun α => ?_
      let ev : Module.Dual ℂ (W →ₗ[ℂ] W) :=
        { toFun := fun B => α (B w)
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      change ev (Ψ (Ψ A)) = ev (Ψ A)
      rw [alpha_avgOp _ _ ev (Ψ A)]
      have hc1 : (fun k : Ksub n => (1 : ℂ) * ev (homRep ρW ρW k (Ψ A))) =
          fun _ => ev (Ψ A) := by
        funext k
        rw [one_mul]
        change α (ρW k (Ψ A (ρW k⁻¹ w))) = α (Ψ A w)
        have hk := LinearMap.congr_fun (hΨ_inv A k⁻¹) w
        change Ψ A (ρW k⁻¹ w) = ρW k⁻¹ (Ψ A w) at hk
        rw [hk]
        have hm : ρW k (ρW k⁻¹ (Ψ A w)) = Ψ A w := by
          change (ρW k * ρW k⁻¹) (Ψ A w) = Ψ A w
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [hm]
      rw [hc1, integral_const, probReal_univ, one_smul]
    rw [← trace_conjAvg hρW hρW, trace_idempotent Ψ hΨ_idem] at htr
    have hWpos : 0 < Module.finrank ℂ W := (Module.finrank_pos_iff (R := ℂ)).mpr hIW.1
    have hRpos : 0 < Module.finrank ℂ (LinearMap.range Ψ) := by
      rw [Module.finrank_pos_iff (R := ℂ)]
      have hid0 : (LinearMap.id : Module.End ℂ W) ≠ 0 := by
        obtain ⟨w₁, w₂, hne⟩ := hIW.1.exists_pair_ne
        intro h0'
        exact hne (sub_eq_zero.mp (by simpa using LinearMap.congr_fun h0' (w₁ - w₂)))
      exact ⟨⟨LinearMap.id, ⟨LinearMap.id, hΨ_id⟩⟩, 0, fun h => hid0 (congrArg Subtype.val h)⟩
    have hmul : (Module.finrank ℂ W : ℂ) * (Module.finrank ℂ (LinearMap.range Ψ) : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hWpos.ne') (Nat.cast_ne_zero.mpr hRpos.ne')
    exact hmul htr.symm

theorem avgOp_projKernel_idem {W M : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW)
    {ρM : Ksub n →* Module.End ℂ M} (hρM : ContRep ρM) :
    (avgOp (continuous_projKernel hρW) hρM).comp (avgOp (continuous_projKernel hρW) hρM) =
      avgOp (continuous_projKernel hρW) hρM := by
  obtain ⟨m, S, hS, hsup⟩ := exists_irred_iSup hρM
  let P := avgOp (continuous_projKernel hρW) hρM
  have hker : LinearMap.ker (P.comp P - P) = ⊤ := by
    rw [eq_top_iff, ← hsup]
    refine iSup_le fun i => ?_
    obtain ⟨hinv, hirr⟩ := hS i
    have hint : ∀ k : Ksub n,
        (S i).subtype.comp (restrictRep hinv k) = (ρM k).comp (S i).subtype :=
      fun _ => rfl
    have hrest : ∀ s : S i, P s.1 = (avgOp (continuous_projKernel hρW)
        (contRep_restrict hρM hinv) s).1 := fun s =>
      (avgOp_intertwine (continuous_projKernel hρW) (contRep_restrict hρM hinv) hρM
        (S i).subtype hint s).symm
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    let s : S i := ⟨x, hx⟩
    change P (P s.1) = P s.1
    rw [hrest s]
    rcases avgOp_projKernel_irred hρW hIW (contRep_restrict hρM hinv) hirr with h1 | h0
    · rw [h1, LinearMap.id_apply, hrest s, h1, LinearMap.id_apply]
    · rw [h0, LinearMap.zero_apply, Submodule.coe_zero, map_zero]
  ext x
  have hx : x ∈ LinearMap.ker (P.comp P - P) := hker ▸ Submodule.mem_top
  exact sub_eq_zero.mp hx

end CompactRep

section PointEval

def evalFinset {X : Type*} (M : Submodule ℂ (X → ℂ)) (S : Finset X) :
    M →ₗ[ℂ] (S → ℂ) where
  toFun φ x := φ.1 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_eval_inj_aux {X : Type*} (M : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ M] :
    ∀ k : ℕ, ∀ S : Finset X, Module.finrank ℂ (LinearMap.ker (evalFinset M S)) ≤ k →
      ∃ T : Finset X, LinearMap.ker (evalFinset M T) = ⊥ := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    refine ⟨S, ?_⟩
    exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hS)
  | succ k ih =>
    intro S hS
    by_cases hbot : LinearMap.ker (evalFinset M S) = ⊥
    · exact ⟨S, hbot⟩
    · obtain ⟨φ, hφker, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hnefun : φ.1 ≠ 0 := fun h => hφne (Subtype.ext h)
      obtain ⟨x, hx⟩ : ∃ x : X, φ.1 x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnefun (funext hall)
      let S' := insert x S
      have hle : LinearMap.ker (evalFinset M S') ≤ LinearMap.ker (evalFinset M S) := by
        intro ψ hψ
        rw [LinearMap.mem_ker] at hψ ⊢
        funext y
        exact congrFun hψ ⟨y.1, Finset.mem_insert_of_mem y.2⟩
      have hlt : LinearMap.ker (evalFinset M S') < LinearMap.ker (evalFinset M S) := by
        refine lt_of_le_of_ne hle fun heq => hx ?_
        have hφ' : φ ∈ LinearMap.ker (evalFinset M S') := heq ▸ hφker
        exact congrFun hφ' ⟨x, Finset.mem_insert_self x S⟩
      have hfr : Module.finrank ℂ (LinearMap.ker (evalFinset M S')) <
          Module.finrank ℂ (LinearMap.ker (evalFinset M S)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      exact ih S' (by omega)

theorem exists_eval_inj {X : Type*} (M : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ M] :
    ∃ S : Finset X, Function.Injective (evalFinset M S) := by
  obtain ⟨S, hS⟩ := exists_eval_inj_aux M (Module.finrank ℂ (LinearMap.ker (evalFinset M ∅))) ∅ le_rfl
  exact ⟨S, LinearMap.ker_eq_bot.mp hS⟩

theorem contRep_of_eval_continuous {X : Type*} (M : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ M]
    {ρ : Ksub n →* Module.End ℂ M}
    (hcont : ∀ (φ : M) (x : X), Continuous (fun k : Ksub n => (ρ k φ).1 x)) :
    ContRep ρ := by
  obtain ⟨S, hS⟩ := exists_eval_inj M
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (evalFinset M S)
    (LinearMap.ker_eq_bot.mpr hS)
  intro φ α
  let f : (S → ℂ) →ₗ[ℂ] ℂ := α.comp L
  have hfcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have heq : (fun k : Ksub n => α (ρ k φ)) = fun k => f (evalFinset M S (ρ k φ)) := by
    funext k
    change α (ρ k φ) = α (L (evalFinset M S (ρ k φ)))
    have hLk : L (evalFinset M S (ρ k φ)) = ρ k φ := LinearMap.congr_fun hL (ρ k φ)
    rw [hLk]
  rw [heq]
  exact hfcont.comp (continuous_pi fun x => hcont φ x.1)

end PointEval

section ConvK

def kspanRep (φ : Fn n) : Ksub n →* Module.End ℂ (kspan φ) where
  toFun k :=
    { toFun := fun ψ => ⟨rightReal k.1 ψ.1, rightReal_kspan k.2 ψ.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  map_one' := by
    apply LinearMap.ext
    intro ψ
    exact Subtype.ext (rightReal_one ψ.1)
  map_mul' k₁ k₂ := by
    apply LinearMap.ext
    intro ψ
    exact Subtype.ext (rightReal_rightReal k₂.1 k₁.1 ψ.1).symm

theorem contRep_kspanRep {φ : Fn n} (hR : RealSmooth φ) [FiniteDimensional ℂ (kspan φ)] :
    ContRep (kspanRep φ) := by
  refine contRep_of_eval_continuous (kspan φ) fun ψ g => ?_
  have hψ : RealSmooth ψ.1 := kspan_smooth hR ψ.2
  have hc : Continuous fun y : GL (Fin n) ℝ => ψ.1 (y, g.2) := hψ.continuous g.2
  have hm : Continuous fun k : Ksub n => g.1 * (k : GL (Fin n) ℝ) :=
    continuous_const.mul continuous_subtype_val
  exact hc.comp hm

def convK (f : Ksub n → ℂ) (φ : Fn n) : Fn n :=
  fun g => ∫ k : Ksub n, f k * φ (g.1 * k.1, g.2) ∂haarK n

theorem convK_eq_avgOp {f : Ksub n → ℂ} (hf : Continuous f) {φ : Fn n} (hR : RealSmooth φ)
    [FiniteDimensional ℂ (kspan φ)] :
    convK f φ = (avgOp hf (contRep_kspanRep hR) ⟨φ, mem_kspan⟩).1 := by
  funext g
  let ev : Module.Dual ℂ (kspan φ) :=
    { toFun := fun ψ => ψ.1 g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := alpha_avgOp hf (contRep_kspanRep hR) ev ⟨φ, mem_kspan⟩
  exact h.symm

theorem convK_mem_kspan {f : Ksub n → ℂ} (hf : Continuous f) {φ : Fn n} (hR : RealSmooth φ)
    [FiniteDimensional ℂ (kspan φ)] : convK f φ ∈ kspan φ := by
  rw [convK_eq_avgOp hf hR]
  exact (avgOp hf (contRep_kspanRep hR) ⟨φ, mem_kspan⟩).2

theorem kspan_le_of_stable {V : Submodule ℂ (Fn n)} (hV : IsStable V) {φ : Fn n} (hφ : φ ∈ V) :
    kspan φ ≤ V := by
  rw [kspan, Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  exact hV.2.1 φ hφ k hk

theorem convK_mem_V (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f)
    {φ : Fn n} (hφ : φ ∈ π.V) : convK f φ ∈ π.V := by
  have : FiniteDimensional ℂ (kspan φ) := (smooth_iff.mp (π.smooth φ hφ)).2.2
  exact kspan_le_of_stable π.stableV hφ (convK_mem_kspan hf (repRealSmooth π hφ))

theorem convK_mem_W (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f)
    {φ : Fn n} (hφV : φ ∈ π.V) (hφW : φ ∈ π.W) : convK f φ ∈ π.W := by
  have : FiniteDimensional ℂ (kspan φ) := (smooth_iff.mp (π.smooth φ hφV)).2.2
  exact kspan_le_of_stable π.stableW hφW (convK_mem_kspan hf (repRealSmooth π hφV))

theorem convK_add {f : Ksub n → ℂ} (hf : Continuous f) {φ ψ : Fn n}
    (hφ : RealSmooth φ) (hψ : RealSmooth ψ) :
    convK f (φ + ψ) = convK f φ + convK f ψ := by
  funext g
  simp only [convK, Pi.add_apply, mul_add]
  exact integral_add
    (haarK_integrable_mul hf ((hφ.continuous g.2).comp (continuous_const.mul continuous_subtype_val)))
    (haarK_integrable_mul hf ((hψ.continuous g.2).comp (continuous_const.mul continuous_subtype_val)))

theorem convK_smul {f : Ksub n → ℂ} (c : ℂ) (φ : Fn n) :
    convK f (c • φ) = c • convK f φ := by
  funext g
  simp only [convK, Pi.smul_apply, smul_eq_mul]
  have heq : (fun k : Ksub n => f k * (c * φ (g.1 * k.1, g.2))) =
      fun k => c * (f k * φ (g.1 * k.1, g.2)) := by
    funext k
    ring
  rw [heq, integral_const_mul]

theorem convK_rightFinite (f : Ksub n → ℂ) (h : GL (Fin n) FiniteAdeles) (φ : Fn n) :
    convK f (rightFinite h φ) = rightFinite h (convK f φ) := rfl

theorem continuous_dualReal_eval (π : AdmissibleRepresentation n) (Λ : π.V →ₗ[ℂ] ℂ) (φ : π.V) :
    Continuous (fun k : Ksub n => Λ ⟨rightReal k.1 φ.1, π.stableV.2.1 φ.1 φ.2 k.1 k.2⟩) := by
  have : FiniteDimensional ℂ (kspan φ.1) := (smooth_iff.mp (π.smooth φ.1 φ.2)).2.2
  have hle : kspan φ.1 ≤ π.V := kspan_le_of_stable π.stableV φ.2
  let α : Module.Dual ℂ (kspan φ.1) :=
    { toFun := fun ψ => Λ ⟨ψ.1, hle ψ.2⟩
      map_add' := fun ψ₁ ψ₂ => map_add Λ ⟨ψ₁.1, hle ψ₁.2⟩ ⟨ψ₂.1, hle ψ₂.2⟩
      map_smul' := fun c ψ => by
        change Λ (c • ⟨ψ.1, hle ψ.2⟩) = c • Λ ⟨ψ.1, hle ψ.2⟩
        exact map_smul Λ c ⟨ψ.1, hle ψ.2⟩ }
  exact contRep_kspanRep (repRealSmooth π φ.2) ⟨φ.1, mem_kspan⟩ α

theorem linear_convK (π : AdmissibleRepresentation n) (Λ : π.V →ₗ[ℂ] ℂ)
    {f : Ksub n → ℂ} (hf : Continuous f) (φ : π.V) :
    Λ ⟨convK f φ.1, convK_mem_V π hf φ.2⟩ =
      ∫ k : Ksub n, f k * Λ ⟨rightReal k.1 φ.1, π.stableV.2.1 φ.1 φ.2 k.1 k.2⟩ ∂haarK n := by
  have : FiniteDimensional ℂ (kspan φ.1) := (smooth_iff.mp (π.smooth φ.1 φ.2)).2.2
  have hle : kspan φ.1 ≤ π.V := kspan_le_of_stable π.stableV φ.2
  let α : Module.Dual ℂ (kspan φ.1) :=
    { toFun := fun ψ => Λ ⟨ψ.1, hle ψ.2⟩
      map_add' := fun ψ₁ ψ₂ => map_add Λ ⟨ψ₁.1, hle ψ₁.2⟩ ⟨ψ₂.1, hle ψ₂.2⟩
      map_smul' := fun c ψ => by
        change Λ (c • ⟨ψ.1, hle ψ.2⟩) = c • Λ ⟨ψ.1, hle ψ.2⟩
        exact map_smul Λ c ⟨ψ.1, hle ψ.2⟩ }
  have heq : (⟨convK f φ.1, convK_mem_V π hf φ.2⟩ : π.V) =
      ⟨(avgOp hf (contRep_kspanRep (repRealSmooth π φ.2)) ⟨φ.1, mem_kspan⟩).1,
        hle (avgOp hf (contRep_kspanRep (repRealSmooth π φ.2)) ⟨φ.1, mem_kspan⟩).2⟩ :=
    Subtype.ext (convK_eq_avgOp hf (repRealSmooth π φ.2))
  rw [heq]
  exact alpha_avgOp hf (contRep_kspanRep (repRealSmooth π φ.2)) α ⟨φ.1, mem_kspan⟩

theorem convK_projKernel_idem (π : AdmissibleRepresentation n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW)
    {φ : Fn n} (hφ : φ ∈ π.V) :
    convK (projKernel ρW) (convK (projKernel ρW) φ) = convK (projKernel ρW) φ := by
  have : FiniteDimensional ℂ (kspan φ) := (smooth_iff.mp (π.smooth φ hφ)).2.2
  have hR : RealSmooth φ := repRealSmooth π hφ
  have h1 : convK (projKernel ρW) φ =
      (avgOp (continuous_projKernel hρW) (contRep_kspanRep hR) ⟨φ, mem_kspan⟩).1 :=
    convK_eq_avgOp (continuous_projKernel hρW) hR
  set ψ : kspan φ := avgOp (continuous_projKernel hρW) (contRep_kspanRep hR) ⟨φ, mem_kspan⟩
  have h2 : convK (projKernel ρW) ψ.1 =
      (avgOp (continuous_projKernel hρW) (contRep_kspanRep hR) ψ).1 := by
    funext g
    let ev : Module.Dual ℂ (kspan φ) :=
      { toFun := fun η => η.1 g
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (alpha_avgOp (continuous_projKernel hρW) (contRep_kspanRep hR) ev ψ).symm
  rw [h1, h2]
  exact congrArg Subtype.val
    (LinearMap.congr_fun (avgOp_projKernel_idem hρW hIW (contRep_kspanRep hR)) ⟨φ, mem_kspan⟩)

theorem convK_projKernel_mem_matrixCoeffSpan
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) :
    ∃ E : Submodule ℂ (OrthogonalElement n → ℂ), FiniteDimensional ℂ E ∧
      ∀ φ : Fn n, RealSmooth φ → ∀ g : AdelicGL n,
        (fun h : OrthogonalElement n => rightReal h.1 (convK (projKernel ρW) φ) g) ∈ E := by
  let b := Module.finBasis ℂ W
  let gen : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W) → OrthogonalElement n → ℂ :=
    fun p h => b.coord p.2 (ρW (toKsub h) (b p.1))
  let E : Submodule ℂ (OrthogonalElement n → ℂ) := Submodule.span ℂ (Set.range gen)
  have hEfd : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range gen)
  refine ⟨E, hEfd, fun φ hR g => ?_⟩
  have hfun : (fun h : OrthogonalElement n => rightReal h.1 (convK (projKernel ρW) φ) g) =
      ∑ p : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W),
        ((Module.finrank ℂ W : ℂ) *
          ∫ k' : Ksub n, b.coord p.1 (ρW k'⁻¹ (b p.2)) * φ (g.1 * k'.1, g.2) ∂haarK n) •
          gen p := by
    funext h
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, convK, rightReal]
    have hshift :
        ∫ k : Ksub n, projKernel ρW k * φ ((g.1 * h.1) * k.1, g.2) ∂haarK n =
        ∫ k' : Ksub n, projKernel ρW ((toKsub h)⁻¹ * k') * φ (g.1 * k'.1, g.2) ∂haarK n := by
      have hmul := integral_mul_left_eq_self (μ := haarK n)
        (fun k' : Ksub n => projKernel ρW ((toKsub h)⁻¹ * k') * φ (g.1 * k'.1, g.2)) (toKsub h)
      rw [← hmul]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [inv_mul_cancel_left]
      congr 2
      exact Prod.ext (mul_assoc g.1 h.1 k.1) rfl
    rw [hshift]
    have hexpand : ∀ k' : Ksub n,
        projKernel ρW ((toKsub h)⁻¹ * k') * φ (g.1 * k'.1, g.2) =
        ∑ p : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W),
          ((Module.finrank ℂ W : ℂ) * (b.coord p.1 (ρW k'⁻¹ (b p.2)) * φ (g.1 * k'.1, g.2))) *
            gen p h := by
      intro k'
      unfold projKernel charRep
      rw [mul_inv_rev, inv_inv, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, map_mul, Module.End.mul_apply]
      have hrow : ∀ i, b.repr (ρW k'⁻¹ (ρW (toKsub h) (b i))) i =
          ∑ j, b.coord j (ρW (toKsub h) (b i)) * b.coord i (ρW k'⁻¹ (b j)) := fun i => by
        conv_lhs => rw [← b.sum_repr (ρW (toKsub h) (b i))]
        rw [map_sum, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rfl
      simp_rw [hrow]
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [gen]
      ring
    simp_rw [hexpand]
    have hint : ∀ p ∈ Finset.univ,
        Integrable (fun k' : Ksub n =>
          ((Module.finrank ℂ W : ℂ) * (b.coord p.1 (ρW k'⁻¹ (b p.2)) * φ (g.1 * k'.1, g.2))) *
            gen p h) (haarK n) := fun p _ =>
      haarK_integrable ((continuous_const.mul
        (((hρW (b p.2) (b.coord p.1)).comp continuous_inv).mul
          ((hR.continuous g.2).comp (continuous_const.mul continuous_subtype_val)))).mul
        continuous_const)
    rw [integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_mul_const, integral_const_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self p))

def vConvK (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f) :
    π.V →ₗ[ℂ] π.V where
  toFun φ := ⟨convK f φ.1, convK_mem_V π hf φ.2⟩
  map_add' φ ψ := Subtype.ext (convK_add hf (repRealSmooth π φ.2) (repRealSmooth π ψ.2))
  map_smul' c φ := Subtype.ext (convK_smul c φ.1)

def quotConvK (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f) :
    (π.V ⧸ π.W.comap π.V.subtype) →ₗ[ℂ] (π.V ⧸ π.W.comap π.V.subtype) :=
  (π.W.comap π.V.subtype).mapQ (π.W.comap π.V.subtype) (vConvK π hf)
    fun φ hφ => convK_mem_W π hf φ.2 hφ

def dualKspanRep (π : AdmissibleRepresentation n) (Λ : SmoothDual π.V π.W) :
    Ksub n →* Module.End ℂ (dualKspan π.stableV Λ.1) where
  toFun k :=
    { toFun := fun μ => ⟨dualReal π.stableV k.1 k.2 μ.1, dualReal_mem_dualKspan π.stableV k.2 μ.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  map_one' := by
    apply LinearMap.ext
    intro μ
    exact Subtype.ext (dualReal_one π.stableV μ.1)
  map_mul' k₁ k₂ := by
    apply LinearMap.ext
    intro μ
    exact Subtype.ext (dualReal_mul π.stableV k₁.2 k₂.2 μ.1)

theorem contRep_dualKspanRep (π : AdmissibleRepresentation n) (Λ : SmoothDual π.V π.W)
    [FiniteDimensional ℂ (dualKspan π.stableV Λ.1)] :
    ContRep (dualKspanRep π Λ) := by
  let coeL : (π.V →ₗ[ℂ] ℂ) →ₗ[ℂ] (π.V → ℂ) :=
    { toFun := fun μ => (μ : π.V → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcoe_inj : Function.Injective coeL := fun _ _ h => LinearMap.ext fun φ => congrFun h φ
  let F := (dualKspan π.stableV Λ.1).map coeL
  have : FiniteDimensional ℂ F := inferInstance
  let e : dualKspan π.stableV Λ.1 ≃ₗ[ℂ] F :=
    LinearEquiv.ofInjective (coeL.comp (dualKspan π.stableV Λ.1).subtype)
      (hcoe_inj.comp Subtype.val_injective) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])
  let ρF : Ksub n →* Module.End ℂ F :=
    { toFun := fun k => (e.toLinearMap.comp (dualKspanRep π Λ k)).comp e.symm.toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun k₁ k₂ => by ext x; simp }
  have hF : ContRep ρF := by
    refine contRep_of_eval_continuous F fun x φ => ?_
    have heq : (fun k : Ksub n => (ρF k x).1 φ) =
        fun k => (e.symm x).1 ⟨rightReal k.1⁻¹ φ.1,
          π.stableV.2.1 φ.1 φ.2 k.1⁻¹ (isOrthogonal_inv k.2)⟩ := by
      funext k
      rfl
    rw [heq]
    exact (continuous_dualReal_eval π (e.symm x).1 φ).comp continuous_inv
  intro μ α
  have heq : (fun k : Ksub n => α (dualKspanRep π Λ k μ)) =
      fun k => (α.comp e.symm.toLinearMap) (ρF k (e μ)) := by
    funext k
    simp [ρF]
  rw [heq]
  exact hF (e μ) (α.comp e.symm.toLinearMap)

def dualConvK (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f) :
    SmoothDual π.V π.W →ₗ[ℂ] SmoothDual π.V π.W where
  toFun Λ :=
    ⟨{ toFun := fun φ => ∫ k : Ksub n, f k * dualReal π.stableV k.1 k.2 Λ.1 φ ∂haarK n
       map_add' := fun φ ψ => by
         have heq : (fun k : Ksub n => f k * dualReal π.stableV k.1 k.2 Λ.1 (φ + ψ)) =
             fun k => f k * dualReal π.stableV k.1 k.2 Λ.1 φ +
               f k * dualReal π.stableV k.1 k.2 Λ.1 ψ := by
           funext k
           rw [map_add, mul_add]
         rw [heq]
         exact integral_add
           (haarK_integrable_mul hf ((continuous_dualReal_eval π Λ.1 φ).comp continuous_inv))
           (haarK_integrable_mul hf ((continuous_dualReal_eval π Λ.1 ψ).comp continuous_inv))
       map_smul' := fun c φ => by
         have heq : (fun k : Ksub n => f k * dualReal π.stableV k.1 k.2 Λ.1 (c • φ)) =
             fun k => c * (f k * dualReal π.stableV k.1 k.2 Λ.1 φ) := by
           funext k
           rw [map_smul, smul_eq_mul]
           ring
         rw [heq, integral_const_mul, RingHom.id_apply, smul_eq_mul] }, by
      have : FiniteDimensional ℂ (dualKspan π.stableV Λ.1) :=
        ((mem_smoothDual_iff π.stableV Λ.1).mp Λ.2).2.2
      have hmem : (avgOp hf (contRep_dualKspanRep π Λ) ⟨Λ.1, mem_dualKspan π.stableV Λ.1⟩).1 ∈
          SmoothDual π.V π.W :=
        dualKspan_le_smoothDual π.stableV π.stableW Λ.2
          (avgOp hf (contRep_dualKspanRep π Λ) ⟨Λ.1, mem_dualKspan π.stableV Λ.1⟩).2
      have heq : (avgOp hf (contRep_dualKspanRep π Λ) ⟨Λ.1, mem_dualKspan π.stableV Λ.1⟩).1 =
          { toFun := fun φ => ∫ k : Ksub n, f k * dualReal π.stableV k.1 k.2 Λ.1 φ ∂haarK n
            map_add' := fun φ ψ => by
              have h1 : (fun k : Ksub n => f k * dualReal π.stableV k.1 k.2 Λ.1 (φ + ψ)) =
                  fun k => f k * dualReal π.stableV k.1 k.2 Λ.1 φ +
                    f k * dualReal π.stableV k.1 k.2 Λ.1 ψ := by
                funext k; rw [map_add, mul_add]
              rw [h1]
              exact integral_add
                (haarK_integrable_mul hf ((continuous_dualReal_eval π Λ.1 φ).comp continuous_inv))
                (haarK_integrable_mul hf ((continuous_dualReal_eval π Λ.1 ψ).comp continuous_inv))
            map_smul' := fun c φ => by
              have h1 : (fun k : Ksub n => f k * dualReal π.stableV k.1 k.2 Λ.1 (c • φ)) =
                  fun k => c * (f k * dualReal π.stableV k.1 k.2 Λ.1 φ) := by
                funext k; rw [map_smul, smul_eq_mul]; ring
              rw [h1, integral_const_mul, RingHom.id_apply, smul_eq_mul] } := by
        ext φ
        let ev : Module.Dual ℂ (dualKspan π.stableV Λ.1) :=
          { toFun := fun μ => μ.1 φ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact alpha_avgOp hf (contRep_dualKspanRep π Λ) ev ⟨Λ.1, mem_dualKspan π.stableV Λ.1⟩
      exact heq ▸ hmem⟩
  map_add' Λ₁ Λ₂ := by
    apply Subtype.ext
    ext φ
    have heq : (fun k : Ksub n => f k * dualReal π.stableV k.1 k.2 (Λ₁ + Λ₂).1 φ) =
        fun k => f k * dualReal π.stableV k.1 k.2 Λ₁.1 φ +
          f k * dualReal π.stableV k.1 k.2 Λ₂.1 φ := by
      funext k
      change f k * (dualReal π.stableV k.1 k.2 (Λ₁.1 + Λ₂.1) φ) = _
      rw [map_add, LinearMap.add_apply, mul_add]
    change ∫ k : Ksub n, f k * dualReal π.stableV k.1 k.2 (Λ₁ + Λ₂).1 φ ∂haarK n = _
    rw [heq]
    exact integral_add
      (haarK_integrable_mul hf ((continuous_dualReal_eval π Λ₁.1 φ).comp continuous_inv))
      (haarK_integrable_mul hf ((continuous_dualReal_eval π Λ₂.1 φ).comp continuous_inv))
  map_smul' c Λ := by
    apply Subtype.ext
    ext φ
    have heq : (fun k : Ksub n => f k * dualReal π.stableV k.1 k.2 (c • Λ).1 φ) =
        fun k => c * (f k * dualReal π.stableV k.1 k.2 Λ.1 φ) := by
      funext k
      change f k * (dualReal π.stableV k.1 k.2 (c • Λ.1) φ) = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    change ∫ k : Ksub n, f k * dualReal π.stableV k.1 k.2 (c • Λ).1 φ ∂haarK n = _
    rw [heq, integral_const_mul]
    rfl

theorem dualConvK_apply (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f)
    (Λ : SmoothDual π.V π.W) (φ : π.V) :
    (dualConvK π hf Λ).1 φ =
      ∫ k : Ksub n, f k * dualReal π.stableV k.1 k.2 Λ.1 φ ∂haarK n := rfl

theorem dualConvK_adjoint (π : AdmissibleRepresentation n) {f : Ksub n → ℂ} (hf : Continuous f)
    (Λ : SmoothDual π.V π.W) (φ : π.V) :
    (dualConvK π (hf.comp continuous_inv) Λ).1 φ = Λ.1 (vConvK π hf φ) := by
  change (∫ k : Ksub n, f k⁻¹ * Λ.1 ⟨rightReal k.1⁻¹ φ.1,
      π.stableV.2.1 φ.1 φ.2 k.1⁻¹ (isOrthogonal_inv k.2)⟩ ∂haarK n) =
    Λ.1 ⟨convK f φ.1, convK_mem_V π hf φ.2⟩
  rw [linear_convK π Λ.1 hf φ]
  have hc : Continuous fun k : Ksub n =>
      f k * Λ.1 ⟨rightReal k.1 φ.1, π.stableV.2.1 φ.1 φ.2 k.1 k.2⟩ :=
    hf.mul (continuous_dualReal_eval π Λ.1 φ)
  exact haarK_inv_integral hc

end ConvK

section AvgU

theorem finite_quotient_of_isOpen {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] (K : Subgroup H) (hK : IsOpen (K : Set H)) :
    Finite (H ⧸ K) := by
  classical
  have hopen : ∀ u : H, IsOpen ((fun x : H => u⁻¹ * x) ⁻¹' (K : Set H)) :=
    fun u => hK.preimage (continuous_const.mul continuous_id)
  have hcov : (Set.univ : Set H) ⊆ ⋃ u : H, (fun x : H => u⁻¹ * x) ⁻¹' (K : Set H) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, by simp [K.one_mem]⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hsurj : Set.univ ⊆ (QuotientGroup.mk : H → H ⧸ K) '' (T : Set H) := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, huT, hux⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    refine ⟨u, huT, ?_⟩
    rw [QuotientGroup.eq]
    exact hux
  exact Set.finite_univ_iff.mp ((T.finite_toSet.image _).subset hsurj)

theorem compactOfLeKf (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n) :
    CompactSpace U :=
  isCompact_iff_compactSpace.mp
    (Cusp.isCompact_Kf.of_isClosed_subset (U.isClosed_of_isOpen hUo) hUK)

@[instance_reducible]
def fintypeQuot (U U₀ : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (hU₀ : IsOpen (U₀ : Set (FinG n))) : Fintype (U ⧸ U₀.subgroupOf U) := by
  letI := compactOfLeKf U hUo hUK
  have : Finite (U ⧸ U₀.subgroupOf U) :=
    finite_quotient_of_isOpen (U₀.subgroupOf U) (hU₀.preimage continuous_subtype_val)
  exact Fintype.ofFinite (U ⧸ U₀.subgroupOf U)

def avgUWith (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (φ : π.V) (U₀ : Subgroup (FinG n)) (hU₀ : IsOpen (U₀ : Set (FinG n)))
    (hfix : ∀ u ∈ U₀, rightFinite u φ.1 = φ.1) : π.V :=
  letI := fintypeQuot U U₀ hUo hUK hU₀
  let f : (U ⧸ U₀.subgroupOf U) → π.V := fun q =>
    Quotient.liftOn' q (fun u : U => vFinite π u.1 φ) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have hab' : (a⁻¹ * b).1 ∈ U₀ := hab
      apply Subtype.ext
      change rightFinite a.1 φ.1 = rightFinite b.1 φ.1
      have he : b.1 = a.1 * (a⁻¹ * b).1 := by simp
      rw [he, ← rightFinite_rightFinite, hfix _ hab'])
  ((Fintype.card (U ⧸ U₀.subgroupOf U) : ℂ)⁻¹) • ∑ q : U ⧸ U₀.subgroupOf U, f q

theorem avgUWith_eq_of_le (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (φ : π.V) {U₁ U₂ : Subgroup (FinG n)} (hle : U₁ ≤ U₂)
    (hU₁ : IsOpen (U₁ : Set (FinG n))) (hU₂ : IsOpen (U₂ : Set (FinG n)))
    (hfix₁ : ∀ u ∈ U₁, rightFinite u φ.1 = φ.1)
    (hfix₂ : ∀ u ∈ U₂, rightFinite u φ.1 = φ.1) :
    avgUWith π U hUo hUK φ U₁ hU₁ hfix₁ = avgUWith π U hUo hUK φ U₂ hU₂ hfix₂ := by
  classical
  let H₁ : Subgroup U := U₁.subgroupOf U
  let H₂ : Subgroup U := U₂.subgroupOf U
  have hHle : H₁ ≤ H₂ := fun x hx => hle hx
  let : Fintype (U ⧸ H₁) := fintypeQuot U U₁ hUo hUK hU₁
  let : Fintype (U ⧸ H₂) := fintypeQuot U U₂ hUo hUK hU₂
  let p : (U ⧸ H₁) → (U ⧸ H₂) := fun q =>
    Quotient.liftOn' q (fun u : U => (u : U ⧸ H₂)) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      exact QuotientGroup.eq.mpr (hHle hab))
  let f₁ : (U ⧸ H₁) → π.V := fun q =>
    Quotient.liftOn' q (fun u : U => vFinite π u.1 φ) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have hab' : (a⁻¹ * b).1 ∈ U₁ := hab
      apply Subtype.ext
      change rightFinite a.1 φ.1 = rightFinite b.1 φ.1
      have he : b.1 = a.1 * (a⁻¹ * b).1 := by simp
      rw [he, ← rightFinite_rightFinite, hfix₁ _ hab'])
  let f₂ : (U ⧸ H₂) → π.V := fun q =>
    Quotient.liftOn' q (fun u : U => vFinite π u.1 φ) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have hab' : (a⁻¹ * b).1 ∈ U₂ := hab
      apply Subtype.ext
      change rightFinite a.1 φ.1 = rightFinite b.1 φ.1
      have he : b.1 = a.1 * (a⁻¹ * b).1 := by simp
      rw [he, ← rightFinite_rightFinite, hfix₂ _ hab'])
  have hf : ∀ q₁ : U ⧸ H₁, f₁ q₁ = f₂ (p q₁) := fun q₁ =>
    Quotient.inductionOn' q₁ fun _ => rfl
  let fib : (U ⧸ H₂) → Finset (U ⧸ H₁) := fun q₂ => Finset.univ.filter fun q₁ => p q₁ = q₂
  have hfib_card : ∀ q₂ : U ⧸ H₂, (fib q₂).card = (fib ((1 : U) : U ⧸ H₂)).card := by
    intro q₂
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q₂
    let L : (U ⧸ H₁) → (U ⧸ H₁) := fun q₁ =>
      Quotient.liftOn' q₁ (fun x : U => ((u * x : U) : U ⧸ H₁)) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hab)
    have hL_inj : Function.Injective L := by
      intro q₁ q₁' h
      refine Quotient.inductionOn₂' q₁ q₁' (fun a b h => ?_) h
      change ((u * a : U) : U ⧸ H₁) = ((u * b : U) : U ⧸ H₁) at h
      rw [QuotientGroup.eq] at h
      change (a : U ⧸ H₁) = (b : U ⧸ H₁)
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using h
    refine (Finset.card_nbij L ?_ ?_ ?_).symm
    · intro q₁ hq₁
      simp only [Finset.mem_coe, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢
      refine Quotient.inductionOn' q₁ (fun x hx => ?_) hq₁
      change ((u * x : U) : U ⧸ H₂) = (u : U ⧸ H₂)
      rw [QuotientGroup.eq]
      have hx' : x ∈ H₂ := by
        have := QuotientGroup.eq.mp hx
        simpa using this
      simpa [mul_assoc] using H₂.inv_mem hx'
    · exact fun a _ b _ h => hL_inj h
    · intro q₁' hq₁'
      simp only [Finset.mem_coe, fib, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁'
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₁'
      refine ⟨((u⁻¹ * y : U) : U ⧸ H₁), ?_, ?_⟩
      · simp only [Finset.mem_coe, fib, Finset.mem_filter, Finset.mem_univ, true_and]
        change ((u⁻¹ * y : U) : U ⧸ H₂) = ((1 : U) : U ⧸ H₂)
        rw [QuotientGroup.eq]
        have hy : u⁻¹ * y ∈ H₂ := by
          have := QuotientGroup.eq.mp hq₁'
          simpa using H₂.inv_mem this
        simpa using H₂.inv_mem hy
      · change ((u * (u⁻¹ * y) : U) : U ⧸ H₁) = (y : U ⧸ H₁)
        rw [mul_inv_cancel_left]
  set m : ℕ := (fib ((1 : U) : U ⧸ H₂)).card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨((1 : U) : U ⧸ H₁), by simp [fib, p]⟩
  have hcard : Fintype.card (U ⧸ H₁) = Fintype.card (U ⧸ H₂) * m := by
    calc Fintype.card (U ⧸ H₁) = (Finset.univ : Finset (U ⧸ H₁)).card := rfl
      _ = ∑ q₂ : U ⧸ H₂, (fib q₂).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := p) (t := Finset.univ)
            fun _ _ => Finset.mem_univ _]
      _ = ∑ _q₂ : U ⧸ H₂, m := Finset.sum_congr rfl fun q₂ _ => hfib_card q₂
      _ = Fintype.card (U ⧸ H₂) * m := by simp
  have hsum : ∑ q₁ : U ⧸ H₁, f₁ q₁ = (m : ℂ) • ∑ q₂ : U ⧸ H₂, f₂ q₂ := by
    calc ∑ q₁ : U ⧸ H₁, f₁ q₁
        = ∑ q₂ : U ⧸ H₂, ∑ q₁ ∈ fib q₂, f₁ q₁ :=
          (Finset.sum_fiberwise_of_maps_to (g := p) (fun _ _ => Finset.mem_univ _) f₁).symm
      _ = ∑ q₂ : U ⧸ H₂, ∑ _q₁ ∈ fib q₂, f₂ q₂ := by
          refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ hq₁ => ?_
          rw [hf q₁, (Finset.mem_filter.mp hq₁).2]
      _ = ∑ q₂ : U ⧸ H₂, (m : ℂ) • f₂ q₂ := by
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_const, hfib_card q₂, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = (m : ℂ) • ∑ q₂ : U ⧸ H₂, f₂ q₂ := (Finset.smul_sum).symm
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  change ((Fintype.card (U ⧸ H₁) : ℂ)⁻¹) • ∑ q₁ : U ⧸ H₁, f₁ q₁ =
    ((Fintype.card (U ⧸ H₂) : ℂ)⁻¹) • ∑ q₂ : U ⧸ H₂, f₂ q₂
  rw [hcard, hsum, Nat.cast_mul, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hm0, mul_one]

theorem avgUWith_indep (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (φ : π.V) {U₁ U₂ : Subgroup (FinG n)}
    (hU₁ : IsOpen (U₁ : Set (FinG n))) (hU₂ : IsOpen (U₂ : Set (FinG n)))
    (hfix₁ : ∀ u ∈ U₁, rightFinite u φ.1 = φ.1)
    (hfix₂ : ∀ u ∈ U₂, rightFinite u φ.1 = φ.1) :
    avgUWith π U hUo hUK φ U₁ hU₁ hfix₁ = avgUWith π U hUo hUK φ U₂ hU₂ hfix₂ := by
  have h1 := avgUWith_eq_of_le π U hUo hUK φ (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
    (hU₁.inter hU₂) hU₁ (fun u hu => hfix₁ u hu.1) hfix₁
  have h2 := avgUWith_eq_of_le π U hUo hUK φ (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
    (hU₁.inter hU₂) hU₂ (fun u hu => hfix₁ u hu.1) hfix₂
  exact h1.symm.trans h2

def avgUFun (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (φ : π.V) : π.V :=
  let h := (π.smooth φ.1 φ.2).2.1
  avgUWith π U hUo hUK φ h.choose h.choose_spec.1 h.choose_spec.2

theorem avgUFun_eq (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (φ : π.V) {U₀ : Subgroup (FinG n)} (hU₀ : IsOpen (U₀ : Set (FinG n)))
    (hfix : ∀ u ∈ U₀, rightFinite u φ.1 = φ.1) :
    avgUFun π U hUo hUK φ = avgUWith π U hUo hUK φ U₀ hU₀ hfix :=
  avgUWith_indep π U hUo hUK φ (π.smooth φ.1 φ.2).2.1.choose_spec.1 hU₀
    (π.smooth φ.1 φ.2).2.1.choose_spec.2 hfix

def avgU (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n) :
    π.V →ₗ[ℂ] π.V where
  toFun := avgUFun π U hUo hUK
  map_add' φ ψ := by
    obtain ⟨U₁, hU₁, hfix₁⟩ := (π.smooth φ.1 φ.2).2.1
    obtain ⟨U₂, hU₂, hfix₂⟩ := (π.smooth ψ.1 ψ.2).2.1
    have hfix12 : ∀ u ∈ U₁ ⊓ U₂, rightFinite u (φ + ψ).1 = (φ + ψ).1 := fun u hu => by
      change rightFinite u (φ.1 + ψ.1) = φ.1 + ψ.1
      rw [rightFinite_add, hfix₁ u hu.1, hfix₂ u hu.2]
    rw [avgUFun_eq π U hUo hUK (φ + ψ) (U₀ := U₁ ⊓ U₂) (hU₁.inter hU₂) hfix12,
      avgUFun_eq π U hUo hUK φ (U₀ := U₁ ⊓ U₂) (hU₁.inter hU₂) (fun u hu => hfix₁ u hu.1),
      avgUFun_eq π U hUo hUK ψ (U₀ := U₁ ⊓ U₂) (hU₁.inter hU₂) (fun u hu => hfix₂ u hu.2)]
    unfold avgUWith
    dsimp only
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Quotient.inductionOn' q fun u => ?_
    exact map_add (vFinite π u.1) φ ψ
  map_smul' c φ := by
    obtain ⟨U₁, hU₁, hfix₁⟩ := (π.smooth φ.1 φ.2).2.1
    have hfixc : ∀ u ∈ U₁, rightFinite u (c • φ).1 = (c • φ).1 := fun u hu => by
      change rightFinite u (c • φ.1) = c • φ.1
      rw [rightFinite_smul, hfix₁ u hu]
    rw [avgUFun_eq π U hUo hUK (c • φ) (U₀ := U₁) hU₁ hfixc,
      avgUFun_eq π U hUo hUK φ (U₀ := U₁) hU₁ hfix₁, RingHom.id_apply]
    unfold avgUWith
    dsimp only
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Quotient.inductionOn' q fun u => ?_
    exact map_smul (vFinite π u.1) c φ

theorem avgU_mem_W (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {φ : π.V} (hφ : φ.1 ∈ π.W) : (avgU π U hUo hUK φ).1 ∈ π.W := by
  obtain ⟨U₀, hU₀, hfix⟩ := (π.smooth φ.1 φ.2).2.1
  change (avgUFun π U hUo hUK φ).1 ∈ π.W
  rw [avgUFun_eq π U hUo hUK φ hU₀ hfix]
  unfold avgUWith
  dsimp only
  rw [Submodule.coe_smul_of_tower, Submodule.coe_sum]
  refine π.W.smul_mem _ (π.W.sum_mem fun q _ => ?_)
  refine Quotient.inductionOn' q fun u => ?_
  exact π.stableW.1 φ.1 hφ u.1

theorem rightFinite_avgU (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    (φ : π.V) {u : FinG n} (hu : u ∈ U) :
    rightFinite u (avgU π U hUo hUK φ).1 = (avgU π U hUo hUK φ).1 := by
  obtain ⟨U₀, hU₀, hfix⟩ := (π.smooth φ.1 φ.2).2.1
  change rightFinite u (avgUFun π U hUo hUK φ).1 = (avgUFun π U hUo hUK φ).1
  rw [avgUFun_eq π U hUo hUK φ hU₀ hfix]
  change (vFinite π u (avgUWith π U hUo hUK φ U₀ hU₀ hfix)).1 =
    (avgUWith π U hUo hUK φ U₀ hU₀ hfix).1
  apply congrArg Subtype.val
  unfold avgUWith
  dsimp only
  let H : Subgroup U := U₀.subgroupOf U
  let : Fintype (U ⧸ H) := fintypeQuot U U₀ hUo hUK hU₀
  rw [map_smul, map_sum]
  congr 1
  let u' : U := ⟨u, hu⟩
  let e : (U ⧸ H) ≃ (U ⧸ H) :=
    { toFun := fun q => Quotient.liftOn' q (fun x : U => ((u' * x : U) : U ⧸ H)) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hab)
      invFun := fun q => Quotient.liftOn' q (fun x : U => ((u'⁻¹ * x : U) : U ⧸ H)) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hab)
      left_inv := fun q => Quotient.inductionOn' q fun x => by
        change ((u'⁻¹ * (u' * x) : U) : U ⧸ H) = (x : U ⧸ H)
        rw [inv_mul_cancel_left]
      right_inv := fun q => Quotient.inductionOn' q fun x => by
        change ((u' * (u'⁻¹ * x) : U) : U ⧸ H) = (x : U ⧸ H)
        rw [mul_inv_cancel_left] }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Quotient.inductionOn' q fun x => ?_
  apply Subtype.ext
  change rightFinite u (rightFinite (u'⁻¹ * x).1 φ.1) = rightFinite x.1 φ.1
  rw [rightFinite_rightFinite]
  have hux : u * (u'⁻¹ * x).1 = x.1 := by
    change u'.1 * (u'⁻¹.1 * x.1) = x.1
    rw [← mul_assoc]
    have h1 : u'.1 * u'⁻¹.1 = 1 := mul_inv_cancel u'.1
    rw [h1, one_mul]
  rw [hux]

theorem avgU_of_fixed (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {φ : π.V} (hfix : ∀ u ∈ U, rightFinite u φ.1 = φ.1) :
    avgU π U hUo hUK φ = φ := by
  change avgUFun π U hUo hUK φ = φ
  rw [avgUFun_eq π U hUo hUK φ hUo hfix]
  unfold avgUWith
  dsimp only
  let H : Subgroup U := U.subgroupOf U
  have hHtop : H = ⊤ := eq_top_iff.mpr fun x _ => x.2
  let : Fintype (U ⧸ H) := fintypeQuot U U hUo hUK hUo
  have hsub : Subsingleton (U ⧸ H) := by
    refine ⟨fun a b => ?_⟩
    refine Quotient.inductionOn₂' a b fun x y => ?_
    change (x : U ⧸ H) = (y : U ⧸ H)
    rw [QuotientGroup.eq, hHtop]
    exact Subgroup.mem_top _
  have hcard : Fintype.card (U ⧸ H) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨((1 : U) : U ⧸ H), fun q => Subsingleton.elim q _⟩
  have hsum : (∑ q : U ⧸ H, Quotient.liftOn' q (fun u : U => vFinite π u.1 φ) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have hab' : (a⁻¹ * b).1 ∈ U := hab
      apply Subtype.ext
      change rightFinite a.1 φ.1 = rightFinite b.1 φ.1
      have he : b.1 = a.1 * (a⁻¹ * b).1 := by simp
      rw [he, ← rightFinite_rightFinite, hfix _ hab'])) = φ := by
    rw [Finset.sum_eq_single ((1 : U) : U ⧸ H)]
    · apply Subtype.ext
      exact rightFinite_one φ.1
    · intro q _ hne
      exact absurd (Subsingleton.elim q _) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcard, hsum]
  simp

theorem avgU_vConvK (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {f : Ksub n → ℂ} (hf : Continuous f) (φ : π.V) :
    avgU π U hUo hUK (vConvK π hf φ) = vConvK π hf (avgU π U hUo hUK φ) := by
  obtain ⟨U₀, hU₀, hfix⟩ := (π.smooth φ.1 φ.2).2.1
  have hfix' : ∀ u ∈ U₀, rightFinite u (vConvK π hf φ).1 = (vConvK π hf φ).1 := fun u hu => by
    change rightFinite u (convK f φ.1) = convK f φ.1
    rw [← convK_rightFinite, hfix u hu]
  change avgUFun π U hUo hUK (vConvK π hf φ) = vConvK π hf (avgUFun π U hUo hUK φ)
  rw [avgUFun_eq π U hUo hUK (vConvK π hf φ) hU₀ hfix',
    avgUFun_eq π U hUo hUK φ hU₀ hfix]
  unfold avgUWith
  dsimp only
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Quotient.inductionOn' q fun u => ?_
  apply Subtype.ext
  exact (convK_rightFinite f u.1 φ.1).symm

theorem dual_avgU (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {Λ : π.V →ₗ[ℂ] ℂ} (hΛ : ∀ u ∈ U, dualFinite π.stableV u Λ = Λ) (φ : π.V) :
    Λ (avgU π U hUo hUK φ) = Λ φ := by
  obtain ⟨U₀, hU₀, hfix⟩ := (π.smooth φ.1 φ.2).2.1
  change Λ (avgUFun π U hUo hUK φ) = Λ φ
  rw [avgUFun_eq π U hUo hUK φ hU₀ hfix]
  unfold avgUWith
  dsimp only
  let H : Subgroup U := U₀.subgroupOf U
  let : Fintype (U ⧸ H) := fintypeQuot U U₀ hUo hUK hU₀
  have hcard_pos : 0 < Fintype.card (U ⧸ H) :=
    Fintype.card_pos_iff.mpr ⟨((1 : U) : U ⧸ H)⟩
  rw [map_smul, map_sum]
  have hterm : ∀ q : U ⧸ H,
      Λ (Quotient.liftOn' q (fun u : U => vFinite π u.1 φ) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab
        have hab' : (a⁻¹ * b).1 ∈ U₀ := hab
        apply Subtype.ext
        change rightFinite a.1 φ.1 = rightFinite b.1 φ.1
        have he : b.1 = a.1 * (a⁻¹ * b).1 := by simp
        rw [he, ← rightFinite_rightFinite, hfix _ hab'])) = Λ φ := by
    intro q
    refine Quotient.inductionOn' q fun u => ?_
    have hu := LinearMap.congr_fun (hΛ u.1⁻¹ (U.inv_mem u.2)) φ
    rw [dualFinite_apply, inv_inv] at hu
    exact hu
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne'), one_mul]

def quotAvgU (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n) :
    (π.V ⧸ π.W.comap π.V.subtype) →ₗ[ℂ] (π.V ⧸ π.W.comap π.V.subtype) :=
  (π.W.comap π.V.subtype).mapQ (π.W.comap π.V.subtype) (avgU π U hUo hUK)
    fun _ hφ => avgU_mem_W π U hUo hUK hφ

end AvgU

section MainCriterion

def qIso (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) :
    Submodule ℂ (π.V ⧸ π.W.comap π.V.subtype) where
  carrier := {x | quotAvgU π U hUo hUK x = x ∧
    quotConvK π (continuous_projKernel hρW) x = x}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' {x y} hx hy := ⟨by rw [map_add, hx.1, hy.1], by rw [map_add, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨by rw [map_smul, hx.1], by rw [map_smul, hx.2]⟩

def dIso (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n))
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) :
    Submodule ℂ (SmoothDual π.V π.W) where
  carrier := {Λ | (∀ u ∈ U, dualFinite π.stableV u Λ.1 = Λ.1) ∧
    dualConvK π (continuous_projKernel hρW) Λ = Λ}
  zero_mem' := ⟨fun _ _ => map_zero _, map_zero _⟩
  add_mem' {Λ₁ Λ₂} h₁ h₂ :=
    ⟨fun u hu => by
      change dualFinite π.stableV u (Λ₁.1 + Λ₂.1) = Λ₁.1 + Λ₂.1
      rw [map_add, h₁.1 u hu, h₂.1 u hu],
    by rw [map_add, h₁.2, h₂.2]⟩
  smul_mem' c Λ hΛ :=
    ⟨fun u hu => by
      change dualFinite π.stableV u (c • Λ.1) = c • Λ.1
      rw [map_smul, hΛ.1 u hu],
    by rw [map_smul, hΛ.2]⟩

theorem finiteDimensional_qIso (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW) :
    FiniteDimensional ℂ (qIso π U hUo hUK hρW) := by
  obtain ⟨E, hEfd, hE⟩ := convK_projKernel_mem_matrixCoeffSpan hρW
  obtain ⟨B, hBfd, hB⟩ := π.admissible U hUo E hEfd
  let vIso : Submodule ℂ π.V :=
    { carrier := {φ | (∀ u ∈ U, rightFinite u φ.1 = φ.1) ∧
        vConvK π (continuous_projKernel hρW) φ = φ}
      zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
      add_mem' := fun {φ ψ} hφ hψ =>
        ⟨fun u hu => by
          change rightFinite u (φ.1 + ψ.1) = φ.1 + ψ.1
          rw [rightFinite_add, hφ.1 u hu, hψ.1 u hu],
        by rw [map_add, hφ.2, hψ.2]⟩
      smul_mem' := fun c φ hφ =>
        ⟨fun u hu => by
          change rightFinite u (c • φ.1) = c • φ.1
          rw [rightFinite_smul, hφ.1 u hu],
        by rw [map_smul, hφ.2]⟩ }
  have hvIso_le : vIso.map π.V.subtype ≤ B := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine hB φ.1 φ.2 hφ.1 fun g => ?_
    have hfix : convK (projKernel ρW) φ.1 = φ.1 := congrArg Subtype.val hφ.2
    rw [← hfix]
    exact hE φ.1 (repRealSmooth π φ.2) g
  have : FiniteDimensional ℂ (vIso.map π.V.subtype) := Submodule.finiteDimensional_of_le hvIso_le
  have ev := LinearEquiv.ofInjective (π.V.subtype.comp vIso.subtype)
    (Subtype.val_injective.comp Subtype.val_injective)
  have hrv : LinearMap.range (π.V.subtype.comp vIso.subtype) = vIso.map π.V.subtype := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have : FiniteDimensional ℂ (LinearMap.range (π.V.subtype.comp vIso.subtype)) := hrv ▸ ‹_›
  have : FiniteDimensional ℂ vIso := ev.symm.finiteDimensional
  let qmap : vIso →ₗ[ℂ] qIso π U hUo hUK hρW :=
    { toFun := fun φ =>
        ⟨Submodule.Quotient.mk φ.1,
          ⟨congrArg Submodule.Quotient.mk (avgU_of_fixed π U hUo hUK φ.2.1),
           congrArg Submodule.Quotient.mk φ.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective qmap := by
    rintro ⟨x, hxU, hxK⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    let ψ : π.V := avgU π U hUo hUK (vConvK π (continuous_projKernel hρW) φ)
    have hψU : ∀ u ∈ U, rightFinite u ψ.1 = ψ.1 := fun u hu =>
      rightFinite_avgU π U hUo hUK _ hu
    have hψK : vConvK π (continuous_projKernel hρW) ψ = ψ := by
      dsimp only [ψ]
      rw [← avgU_vConvK]
      congr 1
      apply Subtype.ext
      exact convK_projKernel_idem π hρW hIW φ.2
    refine ⟨⟨ψ, hψU, hψK⟩, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (avgU π U hUo hUK (vConvK π (continuous_projKernel hρW) φ)) =
      Submodule.Quotient.mk φ
    change quotAvgU π U hUo hUK (quotConvK π (continuous_projKernel hρW)
      (Submodule.Quotient.mk φ)) = Submodule.Quotient.mk φ
    rw [hxK, hxU]
  exact Module.Finite.of_surjective qmap hsurj

theorem finrank_dIso_dual_le_qIso (π : AdmissibleRepresentation n)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW) :
    FiniteDimensional ℂ (dIso π U (contRep_dualRep hρW)) ∧
      Module.finrank ℂ (dIso π U (contRep_dualRep hρW)) ≤
        Module.finrank ℂ (qIso π U hUo hUK hρW) := by
  have : FiniteDimensional ℂ (qIso π U hUo hUK hρW) :=
    finiteDimensional_qIso π U hUo hUK hρW hIW
  let res : dIso π U (contRep_dualRep hρW) →ₗ[ℂ] Module.Dual ℂ (qIso π U hUo hUK hρW) :=
    { toFun := fun Λ =>
        ((π.W.comap π.V.subtype).liftQ Λ.1.1 fun φ hφ =>
          ((mem_smoothDual_iff π.stableV Λ.1.1).mp Λ.1.2).1 φ hφ).comp
          (qIso π U hUo hUK hρW).subtype
      map_add' := fun Λ₁ Λ₂ => by
        apply LinearMap.ext
        rintro ⟨x, hx⟩
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl
      map_smul' := fun c Λ => by
        apply LinearMap.ext
        rintro ⟨x, hx⟩
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl }
  have hinj : Function.Injective res := by
    intro Λ₁ Λ₂ hres
    rw [← sub_eq_zero]
    have hΛ : res (Λ₁ - Λ₂) = 0 := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Λ₁.1.1 φ - Λ₂.1.1 φ = 0
      exact sub_eq_zero.mpr (LinearMap.congr_fun hres ⟨Submodule.Quotient.mk φ, hx⟩)
    set Λ := Λ₁ - Λ₂
    apply Subtype.ext
    apply Subtype.ext
    ext φ
    let ψ : π.V := avgU π U hUo hUK (vConvK π (continuous_projKernel hρW) φ)
    have hψmem : (Submodule.Quotient.mk ψ : π.V ⧸ π.W.comap π.V.subtype) ∈
        qIso π U hUo hUK hρW := by
      refine ⟨?_, ?_⟩
      · change Submodule.Quotient.mk (avgU π U hUo hUK ψ) = Submodule.Quotient.mk ψ
        congr 1
        exact avgU_of_fixed π U hUo hUK fun u hu => rightFinite_avgU π U hUo hUK _ hu
      · change Submodule.Quotient.mk (vConvK π (continuous_projKernel hρW) ψ) =
          Submodule.Quotient.mk ψ
        congr 1
        dsimp only [ψ]
        rw [← avgU_vConvK]
        congr 1
        apply Subtype.ext
        exact convK_projKernel_idem π hρW hIW φ.2
    have h0 : Λ.1.1 ψ = 0 := by
      have := LinearMap.congr_fun hΛ ⟨Submodule.Quotient.mk ψ, hψmem⟩
      exact this
    have h1 : Λ.1.1 ψ = Λ.1.1 (vConvK π (continuous_projKernel hρW) φ) :=
      dual_avgU π U hUo hUK Λ.2.1 _
    have h2 : Λ.1.1 (vConvK π (continuous_projKernel hρW) φ) =
        (dualConvK π (continuous_projKernel (contRep_dualRep hρW)) Λ.1).1 φ := by
      rw [← dualConvK_adjoint π (continuous_projKernel hρW) Λ.1 φ]
      congr 1
      apply congrArg Subtype.val
      apply Subtype.ext
      ext η
      rw [dualConvK_apply, dualConvK_apply]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      dsimp only
      congr 1
      exact (projKernel_dualRep ρW k).symm
    have h3 : (dualConvK π (continuous_projKernel (contRep_dualRep hρW)) Λ.1).1 φ = Λ.1.1 φ :=
      congrArg (fun μ : SmoothDual π.V π.W => μ.1 φ) Λ.2.2
    rw [← h3, ← h2, ← h1, h0]
    rfl
  have : FiniteDimensional ℂ (Module.Dual ℂ (qIso π U hUo hUK hρW)) := inferInstance
  have hfd : FiniteDimensional ℂ (dIso π U (contRep_dualRep hρW)) :=
    FiniteDimensional.of_injective res hinj
  refine ⟨hfd, ?_⟩
  calc Module.finrank ℂ (dIso π U (contRep_dualRep hρW))
      ≤ Module.finrank ℂ (Module.Dual ℂ (qIso π U hUo hUK hρW)) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank ℂ (qIso π U hUo hUK hρW) := Subspace.dual_finrank_eq

theorem pairing_mem_smoothDual (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    (φ : π.V) : B φ ∈ SmoothDual π.V π.W := by
  rw [mem_smoothDual_iff π.stableV]
  obtain ⟨U, hUo, hfix⟩ := (π.smooth φ.1 φ.2).2.1
  have : FiniteDimensional ℂ (kspan φ.1) := (smooth_iff.mp (π.smooth φ.1 φ.2)).2.2
  refine ⟨fun ψ hψ => hW_right φ ψ hψ, ⟨U, hUo, fun u hu => ?_⟩, ?_⟩
  · ext ψ
    rw [dualFinite_apply]
    have h1 : vFinite π u φ = φ := Subtype.ext (hfix u hu)
    have h2 : vFinite π u ⟨rightFinite u⁻¹ ψ.1, π.stableV.1 ψ.1 ψ.2 u⁻¹⟩ = ψ := by
      apply Subtype.ext
      change rightFinite u (rightFinite u⁻¹ ψ.1) = ψ.1
      rw [rightFinite_rightFinite, mul_inv_cancel, rightFinite_one]
    calc B φ ⟨rightFinite u⁻¹ ψ.1, π.stableV.1 ψ.1 ψ.2 u⁻¹⟩
        = B (vFinite π u φ) (vFinite π u ⟨rightFinite u⁻¹ ψ.1, π.stableV.1 ψ.1 ψ.2 u⁻¹⟩) :=
          (hfin u φ _).symm
      _ = B φ ψ := by rw [h1, h2]
  · have hle : kspan φ.1 ≤ π.V := kspan_le_of_stable π.stableV φ.2
    let fB : kspan φ.1 →ₗ[ℂ] (π.V →ₗ[ℂ] ℂ) :=
      { toFun := fun η => B ⟨η.1, hle η.2⟩
        map_add' := fun η₁ η₂ => map_add B ⟨η₁.1, hle η₁.2⟩ ⟨η₂.1, hle η₂.2⟩
        map_smul' := fun c η => by
          change B (c • ⟨η.1, hle η.2⟩) = c • B ⟨η.1, hle η.2⟩
          exact map_smul B c ⟨η.1, hle η.2⟩ }
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range fB) ?_
    rw [dualKspan, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨⟨rightReal k φ.1, Submodule.subset_span ⟨k, hk, rfl⟩⟩, ?_⟩
    ext ψ
    rw [dualReal_apply]
    have h2 : vReal π k hk ⟨rightReal k⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k⁻¹ (isOrthogonal_inv hk)⟩ = ψ := by
      apply Subtype.ext
      change rightReal k (rightReal k⁻¹ ψ.1) = ψ.1
      rw [rightReal_rightReal, mul_inv_cancel, rightReal_one]
    calc B ⟨rightReal k φ.1, hle (Submodule.subset_span ⟨k, hk, rfl⟩)⟩ ψ
        = B (vReal π k hk φ) (vReal π k hk
            ⟨rightReal k⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k⁻¹ (isOrthogonal_inv hk)⟩) := by
          rw [h2]; rfl
      _ = B φ ⟨rightReal k⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k⁻¹ (isOrthogonal_inv hk)⟩ :=
          hreal k hk φ _

def pairingToSmoothDual (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ) :
    (π.V ⧸ π.W.comap π.V.subtype) →ₗ[ℂ] SmoothDual π.V π.W :=
  let Ψ : π.V →ₗ[ℂ] SmoothDual π.V π.W :=
    { toFun := fun φ => ⟨B φ, pairing_mem_smoothDual π B hW_right hfin hreal φ⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext (map_add B φ₁ φ₂)
      map_smul' := fun c φ => Subtype.ext (map_smul B c φ) }
  (π.W.comap π.V.subtype).liftQ Ψ fun φ hφ => Subtype.ext (LinearMap.ext fun ψ => hW_left φ ψ hφ)

theorem pairingToSmoothDual_finite (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    (h : GL (Fin n) FiniteAdeles) (x : π.V ⧸ π.W.comap π.V.subtype) :
    pairingToSmoothDual π B hW_left hW_right hfin hreal (quotFinite π h x) =
      smoothDualFinite π h (pairingToSmoothDual π B hW_left hW_right hfin hreal x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply Subtype.ext
  ext ψ
  change B (vFinite π h φ) ψ =
    B φ ⟨rightFinite h⁻¹ ψ.1, π.stableV.1 ψ.1 ψ.2 h⁻¹⟩
  have h2 : vFinite π h ⟨rightFinite h⁻¹ ψ.1, π.stableV.1 ψ.1 ψ.2 h⁻¹⟩ = ψ := by
    apply Subtype.ext
    change rightFinite h (rightFinite h⁻¹ ψ.1) = ψ.1
    rw [rightFinite_rightFinite, mul_inv_cancel, rightFinite_one]
  conv_lhs => rw [← h2]
  exact hfin h φ _

theorem pairingToSmoothDual_real (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (x : π.V ⧸ π.W.comap π.V.subtype) :
    pairingToSmoothDual π B hW_left hW_right hfin hreal (quotReal π k hk x) =
      smoothDualReal π k hk (pairingToSmoothDual π B hW_left hW_right hfin hreal x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply Subtype.ext
  ext ψ
  change B (vReal π k hk φ) ψ =
    B φ ⟨rightReal k⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k⁻¹ (isOrthogonal_inv hk)⟩
  have h2 : vReal π k hk ⟨rightReal k⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k⁻¹ (isOrthogonal_inv hk)⟩ = ψ := by
    apply Subtype.ext
    change rightReal k (rightReal k⁻¹ ψ.1) = ψ.1
    rw [rightReal_rightReal, mul_inv_cancel, rightReal_one]
  conv_lhs => rw [← h2]
  exact hreal k hk φ _

theorem pairingToSmoothDual_lie (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    (hlie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ ψ : π.V),
      B (vLie π X φ) ψ + B φ (vLie π X ψ) = 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : π.V ⧸ π.W.comap π.V.subtype) :
    pairingToSmoothDual π B hW_left hW_right hfin hreal (quotLie π X x) =
      smoothDualLie π X (pairingToSmoothDual π B hW_left hW_right hfin hreal x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply Subtype.ext
  ext ψ
  change B (vLie π X φ) ψ = -B φ (vLie π X ψ)
  exact eq_neg_of_add_eq_zero_left (hlie X φ ψ)

theorem pairingToSmoothDual_injective (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hnd_left : ∀ φ : π.V, φ.1 ∉ π.W → ∃ ψ : π.V, B φ ψ ≠ 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ) :
    Function.Injective (pairingToSmoothDual π B hW_left hW_right hfin hreal) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  by_contra hφW
  obtain ⟨ψ, hψ⟩ := hnd_left φ hφW
  apply hψ
  exact congrArg (fun μ : SmoothDual π.V π.W => μ.1 ψ) hx

theorem pairingToSmoothDual_convK (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    {f : Ksub n → ℂ} (hf : Continuous f) (x : π.V ⧸ π.W.comap π.V.subtype) :
    pairingToSmoothDual π B hW_left hW_right hfin hreal (quotConvK π hf x) =
      dualConvK π hf (pairingToSmoothDual π B hW_left hW_right hfin hreal x) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply Subtype.ext
  ext ψ
  let Lψ : π.V →ₗ[ℂ] ℂ := B.flip ψ
  change Lψ ⟨convK f φ.1, convK_mem_V π hf φ.2⟩ =
    ∫ k : Ksub n, f k * dualReal π.stableV k.1 k.2 (B φ) ψ ∂haarK n
  rw [linear_convK π Lψ hf φ]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  congr 1
  change B (vReal π k.1 k.2 φ) ψ =
    B φ ⟨rightReal k.1⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k.1⁻¹ (isOrthogonal_inv k.2)⟩
  have h2 : vReal π k.1 k.2
      ⟨rightReal k.1⁻¹ ψ.1, π.stableV.2.1 ψ.1 ψ.2 k.1⁻¹ (isOrthogonal_inv k.2)⟩ = ψ := by
    apply Subtype.ext
    change rightReal k.1 (rightReal k.1⁻¹ ψ.1) = ψ.1
    rw [rightReal_rightReal, mul_inv_cancel, rightReal_one]
  conv_lhs => rw [← h2]
  exact hreal k.1 k.2 φ _

theorem surjective_of_rank_cycle {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
    [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
    [AddCommGroup A₂] [Module ℂ A₂] [FiniteDimensional ℂ A₂]
    [AddCommGroup B₂] [Module ℂ B₂] [FiniteDimensional ℂ B₂]
    (f₁ : A₁ → B₁) (hf₁_add : ∀ x y, f₁ (x + y) = f₁ x + f₁ y)
    (hf₁_smul : ∀ (c : ℂ) x, f₁ (c • x) = c • f₁ x) (hf₁_inj : Function.Injective f₁)
    (f₂ : A₂ → B₂) (hf₂_add : ∀ x y, f₂ (x + y) = f₂ x + f₂ y)
    (hf₂_smul : ∀ (c : ℂ) x, f₂ (c • x) = c • f₂ x) (hf₂_inj : Function.Injective f₂)
    (hB₁ : Module.finrank ℂ B₁ ≤ Module.finrank ℂ A₂)
    (hB₂ : Module.finrank ℂ B₂ ≤ Module.finrank ℂ A₁) :
    Function.Surjective f₁ := by
  let T₁ : A₁ →ₗ[ℂ] B₁ := ⟨⟨f₁, hf₁_add⟩, hf₁_smul⟩
  let T₂ : A₂ →ₗ[ℂ] B₂ := ⟨⟨f₂, hf₂_add⟩, hf₂_smul⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := T₁) hf₁_inj
  have h2 := LinearMap.finrank_le_finrank_of_injective (f := T₂) hf₂_inj
  have heq : Module.finrank ℂ A₁ = Module.finrank ℂ B₁ := by omega
  have hrt : LinearMap.range T₁ = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj (f := T₁) hf₁_inj).trans heq)
  exact LinearMap.range_eq_top.mp hrt

theorem pairingToSmoothDual_mem_range_of_dIso (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hnd_left : ∀ φ : π.V, φ.1 ∉ π.W → ∃ ψ : π.V, B φ ψ ≠ 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    (U : Subgroup (FinG n)) (hUo : IsOpen (U : Set (FinG n))) (hUK : U ≤ Kf n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρW : Ksub n →* Module.End ℂ W} (hρW : ContRep ρW) (hIW : IsIrredRep ρW)
    {Λ : SmoothDual π.V π.W} (hΛ : Λ ∈ dIso π U hρW) :
    Λ ∈ LinearMap.range (pairingToSmoothDual π B hW_left hW_right hfin hreal) := by
  let Φ := pairingToSmoothDual π B hW_left hW_right hfin hreal
  have hΦinj : Function.Injective Φ :=
    pairingToSmoothDual_injective π B hW_left hW_right hnd_left hfin hreal
  have hmap : ∀ {W' : Type} [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
      {ρ' : Ksub n →* Module.End ℂ W'} (hρ' : ContRep ρ'),
      ∀ x ∈ qIso π U hUo hUK hρ', Φ x ∈ dIso π U hρ' := by
    intro W' _ _ _ ρ' hρ' x hx
    refine ⟨fun u hu => ?_, ?_⟩
    · have hfix : quotFinite π u x = x := by
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [← hx.1]
        change Submodule.Quotient.mk (vFinite π u (avgU π U hUo hUK φ)) =
          Submodule.Quotient.mk (avgU π U hUo hUK φ)
        congr 1
        exact Subtype.ext (rightFinite_avgU π U hUo hUK φ hu)
      have hf := pairingToSmoothDual_finite π B hW_left hW_right hfin hreal u x
      rw [hfix] at hf
      exact (congrArg Subtype.val hf).symm
    · rw [← pairingToSmoothDual_convK π B hW_left hW_right hfin hreal
        (continuous_projKernel hρ') x, hx.2]
  obtain ⟨hfd_dual, hrank_dual⟩ := finrank_dIso_dual_le_qIso π U hUo hUK hρW hIW
  obtain ⟨hfd_bidual, hrank_bidual⟩ :=
    finrank_dIso_dual_le_qIso π U hUo hUK (contRep_dualRep hρW) (isIrredRep_dualRep hIW)
  have hbidual_eq : dIso π U (contRep_dualRep (contRep_dualRep hρW)) = dIso π U hρW := by
    ext μ
    change ((∀ u ∈ U, dualFinite π.stableV u μ.1 = μ.1) ∧
        dualConvK π (continuous_projKernel (contRep_dualRep (contRep_dualRep hρW))) μ = μ) ↔
      ((∀ u ∈ U, dualFinite π.stableV u μ.1 = μ.1) ∧
        dualConvK π (continuous_projKernel hρW) μ = μ)
    have hk : projKernel (dualRep (dualRep ρW)) = projKernel ρW := by
      funext k
      rw [projKernel_dualRep, projKernel_dualRep, inv_inv]
    have hd : dualConvK π (continuous_projKernel (contRep_dualRep (contRep_dualRep hρW))) μ =
        dualConvK π (continuous_projKernel hρW) μ := by
      apply Subtype.ext
      ext φ
      rw [dualConvK_apply, dualConvK_apply, hk]
    rw [hd]
  let ebidual := LinearEquiv.ofEq _ _ hbidual_eq
  have : FiniteDimensional ℂ (dIso π U (contRep_dualRep hρW)) := hfd_dual
  have : FiniteDimensional ℂ (dIso π U hρW) :=
    @Module.Finite.equiv _ _ _ _ _ _ _ _ hfd_bidual ebidual
  have : FiniteDimensional ℂ (qIso π U hUo hUK hρW) :=
    finiteDimensional_qIso π U hUo hUK hρW hIW
  have : FiniteDimensional ℂ (qIso π U hUo hUK (contRep_dualRep hρW)) :=
    finiteDimensional_qIso π U hUo hUK (contRep_dualRep hρW) (isIrredRep_dualRep hIW)
  let f₁ : qIso π U hUo hUK hρW → dIso π U hρW := fun x => ⟨Φ x.1, hmap hρW x.1 x.2⟩
  let f₂ : qIso π U hUo hUK (contRep_dualRep hρW) → dIso π U (contRep_dualRep hρW) :=
    fun x => ⟨Φ x.1, hmap (contRep_dualRep hρW) x.1 x.2⟩
  have hB₁ : Module.finrank ℂ (dIso π U hρW) ≤
      Module.finrank ℂ (qIso π U hUo hUK (contRep_dualRep hρW)) := by
    rw [← ebidual.finrank_eq]
    exact hrank_bidual
  have hTsurj : Function.Surjective f₁ :=
    surjective_of_rank_cycle
      f₁ (fun x y => Subtype.ext (map_add Φ x.1 y.1))
      (fun c x => Subtype.ext (map_smul Φ c x.1))
      (fun x y h => Subtype.ext (hΦinj (congrArg Subtype.val h)))
      f₂ (fun x y => Subtype.ext (map_add Φ x.1 y.1))
      (fun c x => Subtype.ext (map_smul Φ c x.1))
      (fun x y h => Subtype.ext (hΦinj (congrArg Subtype.val h)))
      hB₁ hrank_dual
  obtain ⟨x, hx⟩ := hTsurj ⟨Λ, hΛ⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩

theorem pairingToSmoothDual_surjective (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hnd_left : ∀ φ : π.V, φ.1 ∉ π.W → ∃ ψ : π.V, B φ ψ ≠ 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ) :
    Function.Surjective (pairingToSmoothDual π B hW_left hW_right hfin hreal) := by
  let Φ := pairingToSmoothDual π B hW_left hW_right hfin hreal
  intro Λ
  obtain ⟨_, ⟨U₁, hU₁o, hU₁fix⟩, hKfd⟩ := (mem_smoothDual_iff π.stableV Λ.1).mp Λ.2
  have : FiniteDimensional ℂ (dualKspan π.stableV Λ.1) := hKfd
  let U : Subgroup (FinG n) := U₁ ⊓ Kf n
  have hUo : IsOpen (U : Set (FinG n)) := hU₁o.inter isOpen_Kf
  have hUK : U ≤ Kf n := inf_le_right
  have hUfix_span : ∀ μ ∈ dualKspan π.stableV Λ.1, ∀ u ∈ U, dualFinite π.stableV u μ = μ := by
    intro μ hμ u hu
    induction hμ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      rw [dualFinite_dualReal, hU₁fix u hu.1]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  have hρF : ContRep (dualKspanRep π Λ) := contRep_dualKspanRep π Λ
  obtain ⟨m, S, hS, hsup⟩ := exists_irred_iSup hρF
  let inc : dualKspan π.stableV Λ.1 →ₗ[ℂ] SmoothDual π.V π.W :=
    { toFun := fun μ => ⟨μ.1, dualKspan_le_smoothDual π.stableV π.stableW Λ.2 μ.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : (⊤ : Submodule ℂ (dualKspan π.stableV Λ.1)) ≤ (LinearMap.range Φ).comap inc := by
    rw [← hsup]
    refine iSup_le fun i => ?_
    obtain ⟨hinv, hirr⟩ := hS i
    have hρS : ContRep (restrictRep hinv) := contRep_restrict hρF hinv
    intro μ hμS
    refine pairingToSmoothDual_mem_range_of_dIso π B hW_left hW_right hnd_left hfin hreal
      U hUo hUK hρS hirr ⟨hUfix_span μ.1 μ.2, ?_⟩
    apply Subtype.ext
    ext φ
    let s : S i := ⟨μ, hμS⟩
    have hself := LinearMap.congr_fun (avgOp_projKernel_self hρS hirr) s
    let ev : Module.Dual ℂ (S i) :=
      { toFun := fun t => t.1.1 φ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have ha := alpha_avgOp (continuous_projKernel hρS) hρS ev s
    rw [hself] at ha
    exact ha.symm
  have hmem : (⟨Λ.1, mem_dualKspan π.stableV Λ.1⟩ : dualKspan π.stableV Λ.1) ∈
      (LinearMap.range Φ).comap inc := hle Submodule.mem_top
  exact hmem

theorem genuineSelfDual_of_pairing (π : AdmissibleRepresentation n)
    (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hW_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → B φ ψ = 0)
    (hW_right : ∀ φ ψ : π.V, ψ.1 ∈ π.W → B φ ψ = 0)
    (hnd_left : ∀ φ : π.V, φ.1 ∉ π.W → ∃ ψ : π.V, B φ ψ ≠ 0)
    (hfin : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
      B (vFinite π h φ) (vFinite π h ψ) = B φ ψ)
    (hreal : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
      B (vReal π k hk φ) (vReal π k hk ψ) = B φ ψ)
    (hlie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ ψ : π.V),
      B (vLie π X φ) ψ + B φ (vLie π X ψ) = 0) :
    GenuineSelfDual π := by
  let Φ₀ := pairingToSmoothDual π B hW_left hW_right hfin hreal
  have hbij : Function.Bijective Φ₀ :=
    ⟨pairingToSmoothDual_injective π B hW_left hW_right hnd_left hfin hreal,
     pairingToSmoothDual_surjective π B hW_left hW_right hnd_left hfin hreal⟩
  refine (genuineSelfDual_iff_maps π).mpr ⟨LinearEquiv.ofBijective Φ₀ hbij,
    pairingToSmoothDual_finite π B hW_left hW_right hfin hreal,
    pairingToSmoothDual_real π B hW_left hW_right hfin hreal,
    pairingToSmoothDual_lie π B hW_left hW_right hfin hreal hlie⟩

end MainCriterion

end Selberg.Induction
