module

public import SelbergOrthogonality.Induction.ArchKFinite
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open MeasureTheory Measure Filter Topology Finset Matrix Set
open scoped InnerProductSpace
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Automorphic.Reduce
open Selberg.Automorphic.Cusp Selberg.Induction.ArchKFinite

namespace Selberg.Induction.ArchAnalyticVec

section Admissibility

theorem finiteDimensional_of_isKIrreducible {K 𝔤 M : Type*} [Group K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (m : UnitaryGKModule K 𝔤 M) {S : Submodule ℂ M} (hS : m.IsKIrreducible S) :
    FiniteDimensional ℂ S := by
  have hne : ∃ v₀ ∈ S, v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hS.2.1 ((Submodule.eq_bot_iff S).mpr h)
  obtain ⟨v₀, hv₀S, hv₀ne⟩ := hne
  let W : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : K => m.kAct k v₀)
  have hWfin : FiniteDimensional ℂ W := m.kFinite v₀
  have hWK : m.IsKSubmodule W := by
    intro k y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | mem y₀ hy₀ =>
      obtain ⟨k', rfl⟩ := hy₀
      rw [← m.kAct_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
  have hWS : W ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hS.1 k v₀ hv₀S
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hv₀W : v₀ ∈ W := Submodule.subset_span ⟨1, m.kAct_one v₀⟩
    rw [hbot, Submodule.mem_bot] at hv₀W
    exact hv₀ne hv₀W
  have hWeq : W = S := (hS.2.2 W hWK hWS).resolve_left hWne
  exact hWeq ▸ hWfin

end Admissibility

section UnitaryExtension

abbrev ComplH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  UniformSpace.Completion H

def toComplLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →ₗ[ℂ] ComplH H :=
  (UniformSpace.Completion.toComplL : H →L[ℂ] ComplH H).toLinearMap

theorem extendUnitary_norm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) (x : H) :
    ‖((toComplLM H).comp T) x‖ = ‖toComplLM H x‖ := by
  change ‖((T x : H) : ComplH H)‖ = ‖(x : ComplH H)‖
  rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := congrArg Complex.re (hT x x)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    norm_cast at h1
  nlinarith [norm_nonneg (T x), norm_nonneg x]

def extendUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ComplH H →L[ℂ] ComplH H :=
  (((toComplLM H).comp T).extendOfIsometry (e := toComplLM H)
    UniformSpace.Completion.denseRange_coe (extendUnitary_norm_eq T hT)).toContinuousLinearMap

theorem extendUnitary_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) (x : H) :
    extendUnitary T hT (x : ComplH H) = (T x : ComplH H) :=
  LinearMap.extendOfIsometry_eq ((toComplLM H).comp T) (e := toComplLM H)
    UniformSpace.Completion.denseRange_coe (extendUnitary_norm_eq T hT) x

theorem extendUnitary_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) (x y : ComplH H) :
    ⟪extendUnitary T hT x, extendUnitary T hT y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_eq
      ((UniformSpace.Completion.continuous_inner).comp
        (((extendUnitary T hT).continuous.comp continuous_fst).prodMk
          ((extendUnitary T hT).continuous.comp continuous_snd)))
      UniformSpace.Completion.continuous_inner
  · rw [extendUnitary_coe, extendUnitary_coe,
      UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe, hT]

theorem extendUnitary_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) (x : ComplH H) :
    ‖extendUnitary T hT x‖ = ‖x‖ := by
  have hsq : ‖extendUnitary T hT x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := congrArg Complex.re (extendUnitary_inner T hT x x)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    norm_cast at h1
  nlinarith [norm_nonneg (extendUnitary T hT x), norm_nonneg x]

theorem extendUnitary_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hT : ∀ x y : H, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ)
    (S : ComplH H →L[ℂ] ComplH H) (hS : ∀ x : H, S (x : ComplH H) = (T x : ComplH H)) :
    S = extendUnitary T hT := by
  apply ContinuousLinearMap.ext
  intro x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq S.continuous (extendUnitary T hT).continuous) fun a => ?_
  rw [hS a, extendUnitary_coe]

theorem extendUnitary_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (h1 : ∀ x y : H, ⟪(LinearMap.id : H →ₗ[ℂ] H) x, (LinearMap.id : H →ₗ[ℂ] H) y⟫_ℂ = ⟪x, y⟫_ℂ) :
    extendUnitary LinearMap.id h1 = ContinuousLinearMap.id ℂ (ComplH H) :=
  (extendUnitary_unique LinearMap.id h1 (ContinuousLinearMap.id ℂ (ComplH H)) fun _ => rfl).symm

theorem extendUnitary_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →ₗ[ℂ] H)
    (h₁ : ∀ x y : H, ⟪T₁ x, T₁ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (h₂ : ∀ x y : H, ⟪T₂ x, T₂ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (h₁₂ : ∀ x y : H, ⟪(T₁.comp T₂) x, (T₁.comp T₂) y⟫_ℂ = ⟪x, y⟫_ℂ) :
    extendUnitary (T₁.comp T₂) h₁₂ = (extendUnitary T₁ h₁).comp (extendUnitary T₂ h₂) := by
  symm
  refine extendUnitary_unique (T₁.comp T₂) h₁₂ _ fun x => ?_
  rw [ContinuousLinearMap.comp_apply, extendUnitary_coe, extendUnitary_coe]
  rfl

def closureInCompl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (U : Submodule ℂ M) : Submodule ℂ (ComplH H) :=
  (U.map ((toComplLM H).comp M.subtype)).topologicalClosure

theorem isClosed_closureInCompl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (U : Submodule ℂ M) :
    IsClosed (closureInCompl U : Set (ComplH H)) :=
  Submodule.isClosed_topologicalClosure _

instance hasOrthogonalProjection_closureInCompl {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (U : Submodule ℂ M) :
    (closureInCompl U).HasOrthogonalProjection := by
  have : CompleteSpace (closureInCompl U) := (isClosed_closureInCompl U).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (closureInCompl U)

theorem toCompl_mem_closureInCompl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} {U : Submodule ℂ M} {u : M} (hu : u ∈ U) :
    (u.1 : ComplH H) ∈ closureInCompl U :=
  Submodule.le_topologicalClosure _ ⟨u, hu, rfl⟩

theorem starProjection_closure_eq_of_decomp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (U : Submodule ℂ M) {u w : M}
    (hu : u ∈ U) (hw : ∀ y ∈ U, ⟪y.1, w.1⟫_ℂ = 0) :
    (closureInCompl U).starProjection ((u.1 + w.1 : H) : ComplH H) = (u.1 : ComplH H) := by
  refine (closureInCompl U).eq_starProjection_of_mem_orthogonal (toCompl_mem_closureInCompl hu) ?_
  rw [UniformSpace.Completion.coe_add, add_sub_cancel_left]
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hzero : ∀ y ∈ U.map ((toComplLM H).comp M.subtype), ⟪y, (w.1 : ComplH H)⟫_ℂ = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    change ⟪(v.1 : ComplH H), (w.1 : ComplH H)⟫_ℂ = 0
    rw [UniformSpace.Completion.inner_coe]
    exact hw v hv
  have hcl : IsClosed {z : ComplH H | ⟪z, (w.1 : ComplH H)⟫_ℂ = 0} :=
    isClosed_eq ((UniformSpace.Completion.continuous_inner).comp
      (continuous_id.prodMk continuous_const)) continuous_const
  exact closure_minimal hzero hcl hx

theorem starProjection_comm_of_invariant {Hbar : Type*}
    [NormedAddCommGroup Hbar] [InnerProductSpace ℂ Hbar] [CompleteSpace Hbar]
    (W : Submodule ℂ Hbar) [W.HasOrthogonalProjection]
    {G : Type*} [Group G] (ρBar : G → Hbar →L[ℂ] Hbar)
    (hρ_one : ρBar 1 = ContinuousLinearMap.id ℂ Hbar)
    (hρ_mul : ∀ g₁ g₂ : G, ρBar (g₁ * g₂) = (ρBar g₁).comp (ρBar g₂))
    (hρ_inner : ∀ (g : G) (x y : Hbar), ⟪ρBar g x, ρBar g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hW_inv : ∀ (g : G) (x : Hbar), x ∈ W → ρBar g x ∈ W) :
    ∀ (g : G) (x : Hbar), W.starProjection (ρBar g x) = ρBar g (W.starProjection x) := by
  have hW_orth : ∀ (g : G) (y : Hbar), y ∈ Wᗮ → ρBar g y ∈ Wᗮ := by
    intro g y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro u hu
    have hginv : ρBar g⁻¹ u ∈ W := hW_inv g⁻¹ u hu
    have hcancel : ρBar g (ρBar g⁻¹ u) = u := by
      have := congrArg (fun L : Hbar →L[ℂ] Hbar => L u) (hρ_mul g g⁻¹)
      rw [mul_inv_cancel, hρ_one] at this
      exact this.symm
    calc ⟪u, ρBar g y⟫_ℂ = ⟪ρBar g (ρBar g⁻¹ u), ρBar g y⟫_ℂ := by rw [hcancel]
      _ = ⟪ρBar g⁻¹ u, y⟫_ℂ := hρ_inner g _ _
      _ = 0 := hy _ hginv
  intro g x
  refine W.eq_starProjection_of_mem_orthogonal (hW_inv g _ (W.starProjection_apply_mem x)) ?_
  rw [← map_sub]
  exact hW_orth g _ (W.sub_starProjection_mem_orthogonal x)

end UnitaryExtension

section PolarDecomposition

theorem expGL_add_smul {n : ℕ} (a b : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    expGL ((a + b) • X) = expGL (a • X) * expGL (b • X) := by
  apply Units.ext
  rw [Units.val_mul, expGL_val, expGL_val, expGL_val, add_smul]
  exact Matrix.exp_add_of_commute (a • X) (b • X)
    (Commute.smul_right (Commute.smul_left (Commute.refl X) a) b)

theorem polar_decomposition {n : ℕ} (g : GL (Fin n) ℝ) :
    ∃ (k : Ksub n) (S : Matrix (Fin n) (Fin n) ℝ), Sᵀ = S ∧ g = k.1 * expGL S := by
  let G : Matrix (Fin n) (Fin n) ℝ := g
  let A : Matrix (Fin n) (Fin n) ℝ := Gᵀ * G
  have hA : A.IsHermitian := by
    change (Gᵀ * G)ᴴ = Gᵀ * G
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hμ_pos : ∀ i : Fin n, 0 < hA.eigenvalues i := fun i => by
    let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv_norm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 : hA.eigenvectorBasis i = 0 := by
        ext j; exact congrFun h0 j
      rw [hv0, norm_zero] at hv_norm
      norm_num at hv_norm
    have hGv_ne : G *ᵥ v ≠ 0 := by
      intro h0
      have h1 : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ (G *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      exact hv_ne h1.symm
    have hμ_eq : hA.eigenvalues i = ∑ j : Fin n, (G *ᵥ v) j ^ 2 := by
      have h1 := hA.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial] at h1
      rw [h1]
      change dotProduct v ((Gᵀ * G) *ᵥ v) = ∑ j : Fin n, (G *ᵥ v) j ^ 2
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    rw [hμ_eq]
    have hex : ∃ j : Fin n, (G *ᵥ v) j ≠ 0 := Function.ne_iff.mp hGv_ne
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    have h1 := hA.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hU_orth' : U * Uᵀ = 1 := by
    have h1 := hA.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  let uGL : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨U, Uᵀ, hU_orth', hU_orth⟩
  let d : Fin n → ℝ := fun i => (1 / 2 : ℝ) * Real.log (hA.eigenvalues i)
  let S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
  have hS_symm : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hexpS : (expGL S : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i => Real.exp (d i)) * Uᵀ := by
    rw [expGL_val]
    have hS_conj : S = (uGL : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        ((uGL⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [hS_conj, Matrix.exp_units_conj uGL (Matrix.diagonal d), Matrix.exp_diagonal,
      Pi.exp_def, ← Real.exp_eq_exp_ℝ]
    rfl
  have hexpS_sq : (expGL S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (expGL S : Matrix (Fin n) (Fin n) ℝ) =
      Gᵀ * G := by
    have hexpS_symm : (expGL S : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        (expGL S : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hexpS, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hexpS_symm, hexpS]
    calc (U * Matrix.diagonal (fun i => Real.exp (d i)) * Uᵀ) *
            (U * Matrix.diagonal (fun i => Real.exp (d i)) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.exp (d i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.exp (d i)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.exp (d i)) *
            Matrix.diagonal (fun i => Real.exp (d i))) * Uᵀ := by
          rw [hU_orth, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag : (fun i => Real.exp (d i) * Real.exp (d i)) = hA.eigenvalues := by
            funext i
            rw [← Real.exp_add]
            have hd2 : d i + d i = Real.log (hA.eigenvalues i) := by dsimp only [d]; ring
            rw [hd2, Real.exp_log (hμ_pos i)]
          rw [hdiag]
      _ = A := by
          have hspec := hA.spectral_theorem
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec.symm
  let kGL : GL (Fin n) ℝ := g * (expGL S)⁻¹
  have hk_orth : kGL ∈ Ksub n := by
    change (kGL : Matrix (Fin n) (Fin n) ℝ)ᵀ * (kGL : Matrix (Fin n) (Fin n) ℝ) = 1
    have hk_val : (kGL : Matrix (Fin n) (Fin n) ℝ) =
        G * (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := rfl
    rw [hk_val, Matrix.transpose_mul]
    calc (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ * Gᵀ *
            (G * (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
        = (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Gᵀ * G) *
            (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((expGL S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (expGL S : Matrix (Fin n) (Fin n) ℝ)) *
            (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
          rw [← hexpS_sq]
      _ = ((expGL S : Matrix (Fin n) (Fin n) ℝ) *
            (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))ᵀ *
            ((expGL S : Matrix (Fin n) (Fin n) ℝ) *
            (((expGL S)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]
  exact ⟨⟨kGL, hk_orth⟩, S, hS_symm, by dsimp only [kGL]; group⟩

end PolarDecomposition

section TaylorAnalyticContinuation

theorem taylor_integral_remainder_1d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f : ℕ → ℝ → E) (hf : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (t₀ t : ℝ) :
    ∀ N : ℕ,
      f 0 t = (∑ k ∈ Finset.range (N + 1), (((t - t₀) ^ k / (k.factorial : ℝ)) • f k t₀)) +
        ∫ s in t₀..t, (((t - s) ^ N / (N.factorial : ℝ)) • f (N + 1) s) := by
  have hcont : ∀ k, Continuous (f k) := fun k => continuous_iff_continuousAt.mpr fun s =>
    (hf k s).continuousAt
  intro N
  induction N with
  | zero =>
    change f 0 t = (∑ k ∈ Finset.range 1, (((t - t₀) ^ k / (k.factorial : ℝ)) • f k t₀)) +
      ∫ s in t₀..t, (((t - s) ^ 0 / ((0 : ℕ).factorial : ℝ)) • f 1 s)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
      (fun s _ => hf 0 s) ((hcont 1).intervalIntegrable t₀ t)
    rw [hftc]
    abel
  | succ N ih =>
    let g : ℝ → E := fun s => -(((t - s) ^ (N + 1) / ((N + 1).factorial : ℝ)) • f (N + 1) s)
    have hg_deriv : ∀ s, HasDerivAt g
        ((((t - s) ^ N / (N.factorial : ℝ)) • f (N + 1) s) -
          (((t - s) ^ (N + 1) / ((N + 1).factorial : ℝ)) • f (N + 2) s)) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => t - x) (-1 : ℝ) s := by
        simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
      have h2 : HasDerivAt (fun x : ℝ => (t - x) ^ (N + 1))
          (((N + 1 : ℕ) : ℝ) * (t - s) ^ N * (-1 : ℝ)) s :=
        (hasDerivAt_pow (N + 1) (t - s)).comp s h1
      have h3 : HasDerivAt (fun x : ℝ => -((t - x) ^ (N + 1) / ((N + 1).factorial : ℝ)))
          ((t - s) ^ N / (N.factorial : ℝ)) s := by
        have h3' := (h2.div_const ((N + 1).factorial : ℝ)).neg
        convert h3' using 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      have hprod := h3.smul (hf (N + 1) s)
      have heq_g : g = fun x => (-((t - x) ^ (N + 1) / ((N + 1).factorial : ℝ))) • f (N + 1) x := by
        funext x; simp [g]
      rw [heq_g]
      convert hprod using 1
      simp only [neg_smul]
      abel
    have h_int_a : IntervalIntegrable
        (fun s => ((t - s) ^ N / (N.factorial : ℝ)) • f (N + 1) s) volume t₀ t :=
      (((continuous_const.sub continuous_id).pow N).div_const _ |>.smul (hcont (N + 1))).intervalIntegrable t₀ t
    have h_int_b : IntervalIntegrable
        (fun s => ((t - s) ^ (N + 1) / ((N + 1).factorial : ℝ)) • f (N + 2) s) volume t₀ t :=
      (((continuous_const.sub continuous_id).pow (N + 1)).div_const _ |>.smul (hcont (N + 2))).intervalIntegrable t₀ t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
      (fun s _ => hg_deriv s) (h_int_a.sub h_int_b)
    rw [intervalIntegral.integral_sub h_int_a h_int_b] at hftc
    have hgt : g t = 0 := by simp [g]
    have hstep : ∫ s in t₀..t, (((t - s) ^ N / (N.factorial : ℝ)) • f (N + 1) s) =
        (((t - t₀) ^ (N + 1) / ((N + 1).factorial : ℝ)) • f (N + 1) t₀) +
        ∫ s in t₀..t, (((t - s) ^ (N + 1) / ((N + 1).factorial : ℝ)) • f (N + 2) s) := by
      have h1 : g t - g t₀ = (((t - t₀) ^ (N + 1) / ((N + 1).factorial : ℝ)) • f (N + 1) t₀) := by
        rw [hgt]; simp [g]
      rw [h1] at hftc
      exact eq_add_of_sub_eq hftc
    rw [ih, hstep, ← add_assoc, ← Finset.sum_range_succ]

theorem vanish_on_ball_of_taylor_bound
    (φ : ℕ → ℝ → ℂ) (hφ : ∀ k t, HasDerivAt (φ k) (φ (k + 1) t) t)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbd : ∀ k t, ‖φ k t‖ ≤ B * C ^ k * (k.factorial : ℝ))
    {t₀ : ℝ} (h0 : ∀ k, φ k t₀ = 0)
    {t : ℝ} (ht : |t - t₀| * (C + 1) ≤ 1 / 2) :
    φ 0 t = 0 := by
  have hle : ∀ N : ℕ, ‖φ 0 t‖ ≤ B * ((N + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := fun N => by
    have htay := taylor_integral_remainder_1d φ hφ t₀ t N
    have hsum0 : ∑ k ∈ Finset.range (N + 1), (((t - t₀) ^ k / (k.factorial : ℝ)) • φ k t₀) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [h0 k, smul_zero]
    rw [hsum0, zero_add] at htay
    rw [htay]
    have hC1 : C ≤ C + 1 := by linarith
    have hbound_int : ∀ s ∈ Set.uIoc t₀ t,
        ‖((t - s) ^ N / (N.factorial : ℝ)) • φ (N + 1) s‖ ≤
          (|t - t₀| ^ N / (N.factorial : ℝ)) * (B * C ^ (N + 1) * ((N + 1).factorial : ℝ)) := by
      intro s hs
      have hts : |t - s| ≤ |t - t₀| := by
        rw [Set.mem_uIoc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (a := (N.factorial : ℝ)) (Nat.cast_nonneg _)]
      have h1 : |t - s| ^ N / (N.factorial : ℝ) ≤ |t - t₀| ^ N / (N.factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hts N) (Nat.cast_nonneg _)
      exact mul_le_mul h1 (hbd (N + 1) s) (norm_nonneg _) (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
    refine hint.trans ?_
    have hfac : ((N + 1).factorial : ℝ) / (N.factorial : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : (N.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hpow : |t - t₀| ^ (N + 1) * C ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hC) ?_ (N + 1)
      calc |t - t₀| * C ≤ |t - t₀| * (C + 1) := mul_le_mul_of_nonneg_left hC1 (abs_nonneg _)
        _ ≤ 1 / 2 := ht
    calc |t - t₀| ^ N / (N.factorial : ℝ) * (B * C ^ (N + 1) * ((N + 1).factorial : ℝ)) * |t - t₀|
        = B * (((N + 1).factorial : ℝ) / (N.factorial : ℝ)) *
            (|t - t₀| ^ (N + 1) * C ^ (N + 1)) := by rw [pow_succ]; ring
      _ = B * ((N + 1 : ℕ) : ℝ) * (|t - t₀| ^ (N + 1) * C ^ (N + 1)) := by rw [hfac]
      _ ≤ B * ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = B * ((N + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by
          rw [one_div, inv_pow, div_eq_mul_inv]
  have htend : Tendsto (fun N : ℕ => B * ((N + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ 1 / (2 : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun N : ℕ => B * (((N + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1))) atTop (𝓝 (B * 0)) :=
      tendsto_const_nhds.mul (by simpa [pow_one] using h2)
    simpa [mul_div_assoc] using h3
  have hle0 : ‖φ 0 t‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hle)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

theorem analytic_vanish_everywhere
    (φ : ℕ → ℝ → ℂ) (hφ : ∀ k t, HasDerivAt (φ k) (φ (k + 1) t) t)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbd : ∀ k t, ‖φ k t‖ ≤ B * C ^ k * (k.factorial : ℝ))
    (h0 : ∀ k, φ k 0 = 0) :
    ∀ t : ℝ, φ 0 t = 0 := by
  let δ : ℝ := 1 / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hstep_deriv : ∀ {a b : ℝ}, (∀ s ∈ Set.Ioo a b, φ 0 s = 0) →
      ∀ k s, s ∈ Set.Ioo a b → φ k s = 0 := by
    intro a b hzero k
    induction k with
    | zero => exact hzero
    | succ k ih =>
      intro s hs
      have hev : φ k =ᶠ[𝓝 s] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) ih
      have hd0 : HasDerivAt (φ k) 0 s := (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev
      exact (hφ k s).unique hd0
  have hind : ∀ m : ℕ, ∀ t ∈ Set.Ioo (-(δ + (m : ℝ) * (δ / 2))) (δ + (m : ℝ) * (δ / 2)),
      φ 0 t = 0 := by
    intro m
    induction m with
    | zero =>
      intro t ht
      have ht' : -δ < t ∧ t < δ := by simpa using ht
      have h1 : |t - 0| * (C + 1) ≤ 1 / 2 := by
        rw [sub_zero]
        have habs : |t| ≤ δ := abs_le.mpr ⟨ht'.1.le, ht'.2.le⟩
        calc |t| * (C + 1) ≤ δ * (C + 1) := mul_le_mul_of_nonneg_right habs (by linarith)
          _ = 1 / 2 := by dsimp only [δ]; field_simp
      exact vanish_on_ball_of_taylor_bound φ hφ hC hB hbd h0 h1
    | succ m ih =>
      let R : ℝ := δ + (m : ℝ) * (δ / 2)
      have hR_ge : δ ≤ R := by dsimp only [R]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hR_succ : δ + ((m + 1 : ℕ) : ℝ) * (δ / 2) = R + δ / 2 := by
        dsimp only [R]; push_cast; ring
      intro t ht
      rw [hR_succ] at ht
      by_cases hin : -R < t ∧ t < R
      · exact ih t hin
      · rcases le_or_gt R t with hge | hlt
        · let t₀ : ℝ := R - δ / 2
          have ht₀_mem : t₀ ∈ Set.Ioo (-R) R := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
          have ht₀_zero : ∀ k, φ k t₀ = 0 := fun k => hstep_deriv ih k t₀ ht₀_mem
          have hdist : |t - t₀| * (C + 1) ≤ 1 / 2 := by
            have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith [ht.2]⟩
            calc |t - t₀| * (C + 1) ≤ δ * (C + 1) := mul_le_mul_of_nonneg_right habs (by linarith)
              _ = 1 / 2 := by dsimp only [δ]; field_simp
          exact vanish_on_ball_of_taylor_bound φ hφ hC hB hbd ht₀_zero hdist
        · have hle : t ≤ -R := by
            by_contra h
            exact hin ⟨not_le.mp h, hlt⟩
          let t₀ : ℝ := -(R - δ / 2)
          have ht₀_mem : t₀ ∈ Set.Ioo (-R) R := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
          have ht₀_zero : ∀ k, φ k t₀ = 0 := fun k => hstep_deriv ih k t₀ ht₀_mem
          have hdist : |t - t₀| * (C + 1) ≤ 1 / 2 := by
            have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by dsimp only [t₀]; linarith [ht.1], by dsimp only [t₀]; linarith⟩
            calc |t - t₀| * (C + 1) ≤ δ * (C + 1) := mul_le_mul_of_nonneg_right habs (by linarith)
              _ = 1 / 2 := by dsimp only [δ]; field_simp
          exact vanish_on_ball_of_taylor_bound φ hφ hC hB hbd ht₀_zero hdist
  intro t
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / (δ / 2))
  have hlt : |t| < δ + (m : ℝ) * (δ / 2) := by
    have h1 : |t| < (m : ℝ) * (δ / 2) := (div_lt_iff₀ (by positivity)).mp hm
    linarith
  exact hind m t (abs_lt.mp hlt)

end TaylorAnalyticContinuation

section ScalarCasimirAnalytic

abbrev MatG (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Emat {n : ℕ} (p : Fin n × Fin n) : MatG n := Matrix.single p.1 p.2 (1 : ℝ)

def Pmat {n : ℕ} (a b : Fin n) : MatG n :=
  (1 / 2 : ℝ) • (Matrix.single a b (1 : ℝ) + Matrix.single b a (1 : ℝ))

def Kmat {n : ℕ} (a b : Fin n) : MatG n :=
  (1 / 2 : ℝ) • (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ))

theorem Kmat_skew {n : ℕ} (a b : Fin n) : (Kmat a b)ᵀ = -Kmat a b := by
  unfold Kmat
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single,
    Matrix.transpose_single, ← smul_neg, neg_sub]

theorem Emat_eq_Pmat_add_Kmat {n : ℕ} (r s : Fin n) :
    Emat (r, s) = Pmat r s + Kmat r s := by
  unfold Emat Pmat Kmat
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Emat_swap_eq_Pmat_sub_Kmat {n : ℕ} (r s : Fin n) :
    Emat (s, r) = Pmat r s - Kmat r s := by
  unfold Emat Pmat Kmat
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Pmat_comm {n : ℕ} (r s : Fin n) : Pmat s r = Pmat r s := by
  unfold Pmat
  rw [add_comm]

theorem Kmat_anticomm {n : ℕ} (r s : Fin n) : Kmat s r = -Kmat r s := by
  unfold Kmat
  rw [← smul_neg, neg_sub]

theorem single_one_mul_single_one {n : ℕ} (a b r s : Fin n) :
    Matrix.single a b (1 : ℝ) * Matrix.single r s (1 : ℝ) =
      if b = r then Matrix.single a s (1 : ℝ) else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  split_ifs with hbr
  · subst hbr
    rw [Finset.sum_eq_single b]
    · simp only [Matrix.single_apply]
      split_ifs <;> simp_all
    · intro k _ hkb
      simp [Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hbr
    · simp
    · simp
    · simp

theorem bracket_Kmat_Emat {n : ℕ} (a b r s : Fin n) :
    Kmat a b * Emat (r, s) - Emat (r, s) * Kmat a b =
      (1 / 2 : ℝ) • (if b = r then Emat (a, s) else 0) +
      (-(1 / 2 : ℝ)) • (if a = r then Emat (b, s) else 0) +
      (-(1 / 2 : ℝ)) • (if s = a then Emat (r, b) else 0) +
      (1 / 2 : ℝ) • (if s = b then Emat (r, a) else 0) := by
  unfold Kmat Emat
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub,
    single_one_mul_single_one, single_one_mul_single_one,
    single_one_mul_single_one, single_one_mul_single_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem mat_eq_sum_Emat {n : ℕ} (X : MatG n) :
    X = ∑ r : Fin n, ∑ s : Fin n, X r s • Emat (r, s) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Emat, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro r _ hri
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

def lieWord {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (lie : MatG n → M →ₗ[ℂ] M) : List (Fin n × Fin n) → M →ₗ[ℂ] M
  | [] => LinearMap.id
  | p :: l => (lie (Emat p)).comp (lieWord lie l)

theorem lieWord_append {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (lie : MatG n → M →ₗ[ℂ] M) :
    ∀ (l₁ l₂ : List (Fin n × Fin n)) (v : M),
      lieWord lie (l₁ ++ l₂) v = lieWord lie l₁ (lieWord lie l₂ v)
  | [], _, _ => rfl
  | p :: l₁, l₂, v => by
    change lie (Emat p) (lieWord lie (l₁ ++ l₂) v) = lie (Emat p) (lieWord lie l₁ (lieWord lie l₂ v))
    rw [lieWord_append lie l₁ l₂ v]

theorem lie_smul_of_hasDerivAt {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    (c : ℝ) (X : MatG n) (u : M) :
    lie (c • X) u = (c : ℂ) • lie X u := by
  have h1 : HasDerivAt (fun t : ℝ => ρ (expGL (t • (c • X))) u.1) (lie (c • X) u).1 0 :=
    hderiv (c • X) u
  have h2 : HasDerivAt (fun t : ℝ => ρ (expGL ((t * c) • X)) u.1) (c • (lie X u).1) 0 := by
    have hmul : HasDerivAt (fun t : ℝ => t * c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    have hcomp := (hderiv X u).scomp_of_eq (0 : ℝ) hmul (zero_mul c).symm
    simpa [Function.comp_def] using hcomp
  have heq : (fun t : ℝ => ρ (expGL (t • (c • X))) u.1) =
      fun t : ℝ => ρ (expGL ((t * c) • X)) u.1 := by
    funext t; rw [smul_smul]
  rw [heq] at h1
  apply Subtype.ext
  exact (h1.unique h2).trans (ofReal_smul_eq c (lie X u).1).symm

theorem casimir_energy_identity {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (lie : MatG n → M →ₗ[ℂ] M)
    (lie_add : ∀ X Y u, lie (X + Y) u = lie X u + lie Y u)
    (lie_smul : ∀ (c : ℝ) X u, lie (c • X) u = (c : ℂ) • lie X u)
    (lie_skew : ∀ X (u v : M), ⟪(lie X u).1, v.1⟫_ℂ = -⟪u.1, (lie X v).1⟫_ℂ)
    {lam₂ : ℂ}
    (hcas : ∀ u : M, ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) u) = lam₂ • u)
    (v : M) :
    ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2 =
      -lam₂.re * ‖v.1‖ ^ 2 + 2 * ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Kmat r s) v).1‖ ^ 2 := by
  have lie_neg : ∀ X u, lie (-X) u = -(lie X u) := fun X u => by
    have h := lie_smul (-1 : ℝ) X u
    simpa using h
  have lie_sub : ∀ X Y u, lie (X - Y) u = lie X u - lie Y u := fun X Y u => by
    rw [sub_eq_add_neg, lie_add, lie_neg, sub_eq_add_neg]
  have hcas_split : ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) v) =
      (∑ r : Fin n, ∑ s : Fin n, lie (Pmat r s) (lie (Pmat r s) v)) -
      (∑ r : Fin n, ∑ s : Fin n, lie (Kmat r s) (lie (Kmat r s) v)) := by
    have hterm : ∀ r s : Fin n,
        lie (Emat (r, s)) (lie (Emat (s, r)) v) =
          (lie (Pmat r s) (lie (Pmat r s) v) - lie (Kmat r s) (lie (Kmat r s) v)) +
          (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v)) := fun r s => by
      rw [Emat_eq_Pmat_add_Kmat, Emat_swap_eq_Pmat_sub_Kmat, lie_sub, lie_add, map_sub, map_sub]
      abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ r : Fin n, ∑ s : Fin n,
        (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v)) = 0 := by
      have hswap : ∑ r : Fin n, ∑ s : Fin n,
          (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v)) =
          -(∑ r : Fin n, ∑ s : Fin n,
          (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v))) := by
        calc ∑ r : Fin n, ∑ s : Fin n,
              (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v))
            = ∑ s : Fin n, ∑ r : Fin n,
              (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v)) :=
              Finset.sum_comm
          _ = ∑ s : Fin n, ∑ r : Fin n,
              -(lie (Kmat s r) (lie (Pmat s r) v) - lie (Pmat s r) (lie (Kmat s r) v)) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
              rw [Pmat_comm s r, Kmat_anticomm s r, lie_neg, lie_neg, map_neg]
              abel
          _ = -(∑ s : Fin n, ∑ r : Fin n,
              (lie (Kmat s r) (lie (Pmat s r) v) - lie (Pmat s r) (lie (Kmat s r) v))) := by
              simp only [Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) • (∑ r : Fin n, ∑ s : Fin n,
          (lie (Kmat r s) (lie (Pmat r s) v) - lie (Pmat r s) (lie (Kmat r s) v))) = 0 := by
        rw [two_smul]
        nth_rw 2 [hswap]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    simp_rw [Finset.sum_sub_distrib] at hcross
    rw [hcross, add_zero]
  have hinner_sq : ∀ X : MatG n,
      ⟪(lie X (lie X v)).1, v.1⟫_ℂ = -((‖(lie X v).1‖ ^ 2 : ℝ) : ℂ) := fun X => by
    rw [lie_skew X (lie X v) v, inner_self_eq_norm_sq_to_K]
    simp
  have hinner_cas : ⟪(lam₂ • v).1, v.1⟫_ℂ =
      -((∑ r : Fin n, ∑ s : Fin n, ‖(lie (Pmat r s) v).1‖ ^ 2 : ℝ) : ℂ) +
      ((∑ r : Fin n, ∑ s : Fin n, ‖(lie (Kmat r s) v).1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hcas v, hcas_split]
    simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
      inner_sub_left, sum_inner, hinner_sq, Finset.sum_neg_distrib,
      Complex.ofReal_sum, sub_neg_eq_add]
  have hre : lam₂.re * ‖v.1‖ ^ 2 =
      -(∑ r : Fin n, ∑ s : Fin n, ‖(lie (Pmat r s) v).1‖ ^ 2) +
      (∑ r : Fin n, ∑ s : Fin n, ‖(lie (Kmat r s) v).1‖ ^ 2) := by
    have h1 := congrArg Complex.re hinner_cas
    have hlhs : (⟪(lam₂ • v).1, v.1⟫_ℂ).re = lam₂.re * ‖v.1‖ ^ 2 := by
      change (⟪lam₂ • v.1, v.1⟫_ℂ).re = _
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      change (starRingEnd ℂ lam₂ * ((‖v.1‖ : ℂ) ^ 2)).re = _
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hlhs, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  have hpar : ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2 =
      (∑ r : Fin n, ∑ s : Fin n, ‖(lie (Pmat r s) v).1‖ ^ 2) +
      (∑ r : Fin n, ∑ s : Fin n, ‖(lie (Kmat r s) v).1‖ ^ 2) := by
    have h2 : 2 * ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2 =
        2 * ((∑ r : Fin n, ∑ s : Fin n, ‖(lie (Pmat r s) v).1‖ ^ 2) +
          (∑ r : Fin n, ∑ s : Fin n, ‖(lie (Kmat r s) v).1‖ ^ 2)) := by
      have hswapE : ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (s, r)) v).1‖ ^ 2 =
          ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2 :=
        Finset.sum_comm
      have hsum2 : 2 * ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2 =
          ∑ r : Fin n, ∑ s : Fin n,
            (‖(lie (Emat (r, s)) v).1‖ ^ 2 + ‖(lie (Emat (s, r)) v).1‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib]
        rw [hswapE]
        ring
      rw [hsum2]
      have hpt : ∀ r s : Fin n,
          ‖(lie (Emat (r, s)) v).1‖ ^ 2 + ‖(lie (Emat (s, r)) v).1‖ ^ 2 =
            2 * (‖(lie (Pmat r s) v).1‖ ^ 2 + ‖(lie (Kmat r s) v).1‖ ^ 2) := fun r s => by
        rw [Emat_eq_Pmat_add_Kmat, Emat_swap_eq_Pmat_sub_Kmat, lie_add, lie_sub]
        change ‖(lie (Pmat r s) v).1 + (lie (Kmat r s) v).1‖ ^ 2 +
            ‖(lie (Pmat r s) v).1 - (lie (Kmat r s) v).1‖ ^ 2 = _
        have hp := parallelogram_law_with_norm ℂ (lie (Pmat r s) v).1 (lie (Kmat r s) v).1
        linarith [sq (‖(lie (Pmat r s) v).1 + (lie (Kmat r s) v).1‖),
          sq (‖(lie (Pmat r s) v).1 - (lie (Kmat r s) v).1‖),
          sq (‖(lie (Pmat r s) v).1‖), sq (‖(lie (Kmat r s) v).1‖)]
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    linarith
  linarith

theorem lie_skew_mem_of_finDim_KSubmodule {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (ρ_one : ρ 1 = LinearMap.id)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hM_K : ∀ (k : Ksub n) (u : M), ρ k.1 u.1 ∈ M)
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    {V₀ : Submodule ℂ M} [FiniteDimensional ℂ V₀]
    (hV₀_K : ∀ (k : Ksub n) (w : M), w ∈ V₀ → (⟨ρ k.1 w.1, hM_K k w⟩ : M) ∈ V₀)
    {X : MatG n} (hX : Xᵀ = -X) {w : M} (hw : w ∈ V₀) :
    lie X w ∈ V₀ := by
  let V₀H : Submodule ℂ H := V₀.map M.subtype
  have : FiniteDimensional ℂ V₀H := Module.Finite.map V₀ M.subtype
  have hclosed : IsClosed (V₀H : Set H) := Submodule.closed_of_finiteDimensional V₀H
  have hcurve : ∀ t : ℝ, ρ (expGL (t • X)) w.1 ∈ V₀H := fun t => by
    let kt : Ksub n := ⟨expGL (t • X), isOrthogonal_expGL hX t⟩
    exact ⟨⟨ρ kt.1 w.1, hM_K kt w⟩, hV₀_K kt w hw, rfl⟩
  have h0val : ρ (expGL ((0 : ℝ) • X)) w.1 = w.1 := by
    rw [zero_smul, Automorphic.Arch.expGL_zero, ρ_one]; rfl
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (ρ (expGL (t • X)) w.1 - w.1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (lie X w).1) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero).mp (hderiv X w)
    simpa only [zero_add, h0val] using h0
  have hmem_slope : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t⁻¹ • (ρ (expGL (t • X)) w.1 - w.1) ∈ (V₀H : Set H) := by
    refine Eventually.of_forall fun t => ?_
    have hsub : ρ (expGL (t • X)) w.1 - w.1 ∈ V₀H := V₀H.sub_mem (hcurve t) ⟨w, hw, rfl⟩
    have hsm := V₀H.smul_mem ((t⁻¹ : ℝ) : ℂ) hsub
    rwa [ofReal_smul_eq] at hsm
  have hlim : (lie X w).1 ∈ (V₀H : Set H) := hclosed.mem_of_tendsto htend hmem_slope
  obtain ⟨z, hzV₀, hzeq⟩ := hlim
  have : z = lie X w := Subtype.ext hzeq
  exact this ▸ hzV₀

theorem nelson_word_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (ρ_one : ρ 1 = LinearMap.id)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hM_K : ∀ (k : Ksub n) (u : M), ρ k.1 u.1 ∈ M)
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    (lie_add : ∀ X Y u, lie (X + Y) u = lie X u + lie Y u)
    (lie_skew : ∀ X (u v : M), ⟪(lie X u).1, v.1⟫_ℂ = -⟪u.1, (lie X v).1⟫_ℂ)
    (lie_bracket : ∀ X Y (u : M), lie (X * Y - Y * X) u = lie X (lie Y u) - lie Y (lie X u))
    {lam₂ : ℂ}
    (hcas : ∀ u : M, ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) u) = lam₂ • u)
    {V₀ : Submodule ℂ M} [FiniteDimensional ℂ V₀]
    (hV₀_K : ∀ (k : Ksub n) (w : M), w ∈ V₀ → (⟨ρ k.1 w.1, hM_K k w⟩ : M) ∈ V₀) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (m : ℕ) (l : List (Fin n × Fin n)), l.length = m →
      ∀ w ∈ V₀, ‖(lieWord lie l w).1‖ ≤ A ^ m * (m.factorial : ℝ) * ‖w.1‖ := by
  have lie_smul : ∀ (c : ℝ) X u, lie (c • X) u = (c : ℂ) • lie X u :=
    lie_smul_of_hasDerivAt ρ M lie hderiv
  have lie_zero : ∀ u : M, lie 0 u = 0 := fun u => by
    have h := lie_smul 0 0 u
    simpa using h
  have hK_pres : ∀ (a b : Fin n) (w : M), w ∈ V₀ → lie (Kmat a b) w ∈ V₀ := fun a b w hw =>
    lie_skew_mem_of_finDim_KSubmodule ρ ρ_one M lie hM_K hderiv hV₀_K (Kmat_skew a b) hw
  have hK_bd_each : ∀ p : Fin n × Fin n, ∃ C ≥ 0, ∀ w ∈ V₀, ‖(lie (Kmat p.1 p.2) w).1‖ ≤ C * ‖w.1‖ :=
    fun p => by
      let L : V₀ →ₗ[ℂ] H := M.subtype.comp ((lie (Kmat p.1 p.2)).comp V₀.subtype)
      have hcont : Continuous L := L.continuous_of_finiteDimensional
      let Lc : V₀ →L[ℂ] H := ⟨L, hcont⟩
      refine ⟨‖Lc‖, norm_nonneg Lc, fun w hw => ?_⟩
      exact Lc.le_opNorm ⟨w, hw⟩
  choose Cab hCab_nn hCab_bd using hK_bd_each
  let C₀ : ℝ := ∑ p : Fin n × Fin n, Cab p
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun p _ => hCab_nn p
  have hK_bd : ∀ (a b : Fin n) (w : M), w ∈ V₀ → ‖(lie (Kmat a b) w).1‖ ≤ C₀ * ‖w.1‖ :=
    fun a b w hw =>
      (hCab_bd (a, b) w hw).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := Cab) (fun p _ => hCab_nn p) (Finset.mem_univ (a, b)))
          (norm_nonneg _))
  let A : ℝ := ‖lam₂‖ + 1 + 2 * (n : ℝ) * (C₀ + 2)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have h1 : 0 ≤ ‖lam₂‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * (n : ℝ) * (C₀ + 2) := by positivity
    linarith
  refine ⟨A, hA1, fun m => ?_⟩
  induction m with
  | zero =>
    intro l hl w _
    cases l with
    | nil => simp [lieWord]
    | cons _ _ => simp at hl
  | succ m ih =>
    let Bm : ℝ := A ^ m * (m.factorial : ℝ)
    have hBm_nn : 0 ≤ Bm := by positivity
    have hcomm_term : ∀ (a b : Fin n) (p : Fin n × Fin n) (l₁ l₂ : List (Fin n × Fin n))
        (hlen : l₁.length + l₂.length + 1 = m) (w : M) (hw : w ∈ V₀),
        ‖(lieWord lie l₁ (lie (Kmat a b * Emat p - Emat p * Kmat a b) (lieWord lie l₂ w))).1‖ ≤
          2 * Bm * ‖w.1‖ := by
      intro a b p l₁ l₂ hlen w hw
      have hhalf : ∀ (cond : Prop) [Decidable cond] (q : Fin n × Fin n) (c : ℝ),
          |c| = 1 / 2 →
          ‖(lieWord lie l₁ (lie (c • (if cond then Emat q else 0)) (lieWord lie l₂ w))).1‖ ≤
            (1 / 2 : ℝ) * (Bm * ‖w.1‖) := by
        intro cond _ q c hc
        by_cases hcond : cond
        · rw [ite_eq_left hcond, lie_smul, map_smul]
          change ‖(c : ℂ) • (lieWord lie l₁ (lie (Emat q) (lieWord lie l₂ w))).1‖ ≤ _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hc]
          have hword : lieWord lie l₁ (lie (Emat q) (lieWord lie l₂ w)) =
              lieWord lie (l₁ ++ q :: l₂) w := by
            rw [lieWord_append]; rfl
          rw [hword]
          have hlen' : (l₁ ++ q :: l₂).length = m := by simp; omega
          exact mul_le_mul_of_nonneg_left (ih (l₁ ++ q :: l₂) hlen' w hw) (by norm_num)
        · rw [ite_eq_right hcond, smul_zero, lie_zero, map_zero, Submodule.coe_zero, norm_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg hBm_nn (norm_nonneg _))
      rw [bracket_Kmat_Emat a b p.1 p.2, lie_add, lie_add, lie_add, map_add, map_add, map_add]
      change ‖((lieWord lie l₁ _).1 + (lieWord lie l₁ _).1 + (lieWord lie l₁ _).1) + (lieWord lie l₁ _).1‖ ≤ _
      have ht1 := hhalf (b = p.1) (a, p.2) (1 / 2) (by norm_num)
      have ht2 := hhalf (a = p.1) (b, p.2) (-(1 / 2)) (by norm_num)
      have ht3 := hhalf (p.2 = a) (p.1, b) (-(1 / 2)) (by norm_num)
      have ht4 := hhalf (p.2 = b) (p.1, a) (1 / 2) (by norm_num)
      have htri : ∀ x₁ x₂ x₃ x₄ : H,
          ‖((x₁ + x₂) + x₃) + x₄‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ := fun x₁ x₂ x₃ x₄ => by
        linarith [norm_add_le ((x₁ + x₂) + x₃) x₄, norm_add_le (x₁ + x₂) x₃, norm_add_le x₁ x₂]
      refine (htri _ _ _ _).trans ?_
      linarith [ht1, ht2, ht3, ht4]
    have hK_word : ∀ (a b : Fin n) (l₂ : List (Fin n × Fin n)) (l₁ : List (Fin n × Fin n)),
        l₁.length + l₂.length = m → ∀ w ∈ V₀,
        ‖(lieWord lie l₁ (lie (Kmat a b) (lieWord lie l₂ w))).1‖ ≤
          (C₀ + 2 * (l₂.length : ℝ)) * Bm * ‖w.1‖ := by
      intro a b l₂
      induction l₂ with
      | nil =>
        intro l₁ hlen w hw
        have hlen' : l₁.length = m := by simpa using hlen
        have hKw : lie (Kmat a b) w ∈ V₀ := hK_pres a b w hw
        change ‖(lieWord lie l₁ (lie (Kmat a b) w)).1‖ ≤ _
        calc ‖(lieWord lie l₁ (lie (Kmat a b) w)).1‖
            ≤ Bm * ‖(lie (Kmat a b) w).1‖ := ih l₁ hlen' _ hKw
          _ ≤ Bm * (C₀ * ‖w.1‖) := mul_le_mul_of_nonneg_left (hK_bd a b w hw) hBm_nn
          _ = (C₀ + 2 * (0 : ℕ)) * Bm * ‖w.1‖ := by simp; ring
      | cons p l₂' ihl =>
        intro l₁ hlen w hw
        have hlen_c : l₁.length + l₂'.length + 1 = m := by simp at hlen; omega
        have hlen_next : (l₁ ++ [p]).length + l₂'.length = m := by simp; omega
        have hbr : lie (Kmat a b) (lie (Emat p) (lieWord lie l₂' w)) =
            lie (Kmat a b * Emat p - Emat p * Kmat a b) (lieWord lie l₂' w) +
            lie (Emat p) (lie (Kmat a b) (lieWord lie l₂' w)) := by
          rw [lie_bracket (Kmat a b) (Emat p) (lieWord lie l₂' w)]
          abel
        change ‖(lieWord lie l₁ (lie (Kmat a b) (lie (Emat p) (lieWord lie l₂' w)))).1‖ ≤ _
        rw [hbr, map_add, Submodule.coe_add]
        have hword2 : lieWord lie l₁ (lie (Emat p) (lie (Kmat a b) (lieWord lie l₂' w))) =
            lieWord lie (l₁ ++ [p]) (lie (Kmat a b) (lieWord lie l₂' w)) := by
          rw [lieWord_append]; rfl
        rw [hword2]
        have h1 := hcomm_term a b p l₁ l₂' hlen_c w hw
        have h2 := ihl (l₁ ++ [p]) hlen_next w hw
        calc ‖(lieWord lie l₁ (lie (Kmat a b * Emat p - Emat p * Kmat a b) (lieWord lie l₂' w))).1 +
                (lieWord lie (l₁ ++ [p]) (lie (Kmat a b) (lieWord lie l₂' w))).1‖
            ≤ ‖(lieWord lie l₁ (lie (Kmat a b * Emat p - Emat p * Kmat a b) (lieWord lie l₂' w))).1‖ +
                ‖(lieWord lie (l₁ ++ [p]) (lie (Kmat a b) (lieWord lie l₂' w))).1‖ := norm_add_le _ _
          _ ≤ 2 * Bm * ‖w.1‖ + (C₀ + 2 * (l₂'.length : ℝ)) * Bm * ‖w.1‖ := add_le_add h1 h2
          _ = (C₀ + 2 * (((p :: l₂').length : ℕ) : ℝ)) * Bm * ‖w.1‖ := by simp; ring
    intro l hl w hw
    cases l with
    | nil => simp at hl
    | cons p l' =>
      have hl' : l'.length = m := by simp at hl; exact hl
      let v : M := lieWord lie l' w
      have hv_bd : ‖v.1‖ ≤ Bm * ‖w.1‖ := ih l' hl' w hw
      have hKv_bd : ∀ a b : Fin n, ‖(lie (Kmat a b) v).1‖ ≤ (C₀ + 2 * (m : ℝ)) * Bm * ‖w.1‖ :=
        fun a b => by
          have := hK_word a b l' [] (by simp [hl']) w hw
          simpa [lieWord, hl'] using this
      have hcas_v := casimir_energy_identity lie lie_add lie_smul lie_skew hcas v
      have hterm_le : ‖(lie (Emat p) v).1‖ ^ 2 ≤
          ∑ r : Fin n, ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2 := by
        have hinner : ‖(lie (Emat (p.1, p.2)) v).1‖ ^ 2 ≤
            ∑ s : Fin n, ‖(lie (Emat (p.1, s)) v).1‖ ^ 2 :=
          Finset.single_le_sum (f := fun s => ‖(lie (Emat (p.1, s)) v).1‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2)
        exact hinner.trans (Finset.single_le_sum
          (f := fun r => ∑ s : Fin n, ‖(lie (Emat (r, s)) v).1‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p.1))
      have hKsum_le : ∑ a : Fin n, ∑ b : Fin n, ‖(lie (Kmat a b) v).1‖ ^ 2 ≤
          (n : ℝ) ^ 2 * ((C₀ + 2 * (m : ℝ)) * Bm * ‖w.1‖) ^ 2 := by
        calc ∑ a : Fin n, ∑ b : Fin n, ‖(lie (Kmat a b) v).1‖ ^ 2
            ≤ ∑ _a : Fin n, ∑ _b : Fin n, ((C₀ + 2 * (m : ℝ)) * Bm * ‖w.1‖) ^ 2 :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hKv_bd a b) 2
          _ = (n : ℝ) ^ 2 * ((C₀ + 2 * (m : ℝ)) * Bm * ‖w.1‖) ^ 2 := by
              simp [sq]; ring
      have hre_le : -lam₂.re ≤ ‖lam₂‖ := (neg_le_abs lam₂.re).trans (Complex.abs_re_le_norm lam₂)
      have hsq_bound : ‖(lie (Emat p) v).1‖ ^ 2 ≤ (A * ((m + 1 : ℕ) : ℝ) * Bm * ‖w.1‖) ^ 2 := by
        have h1 : ‖(lie (Emat p) v).1‖ ^ 2 ≤
            (‖lam₂‖ + 2 * (n : ℝ) ^ 2 * (C₀ + 2 * (m : ℝ)) ^ 2) * (Bm * ‖w.1‖) ^ 2 := by
          calc ‖(lie (Emat p) v).1‖ ^ 2
              ≤ -lam₂.re * ‖v.1‖ ^ 2 + 2 * ∑ a : Fin n, ∑ b : Fin n, ‖(lie (Kmat a b) v).1‖ ^ 2 := by
                rw [← hcas_v]; exact hterm_le
            _ ≤ ‖lam₂‖ * (Bm * ‖w.1‖) ^ 2 +
                2 * ((n : ℝ) ^ 2 * ((C₀ + 2 * (m : ℝ)) * Bm * ‖w.1‖) ^ 2) := by
                refine add_le_add ?_ (mul_le_mul_of_nonneg_left hKsum_le (by norm_num))
                calc -lam₂.re * ‖v.1‖ ^ 2 ≤ ‖lam₂‖ * ‖v.1‖ ^ 2 :=
                      mul_le_mul_of_nonneg_right hre_le (sq_nonneg _)
                  _ ≤ ‖lam₂‖ * (Bm * ‖w.1‖) ^ 2 :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_bd 2) (norm_nonneg _)
            _ = (‖lam₂‖ + 2 * (n : ℝ) ^ 2 * (C₀ + 2 * (m : ℝ)) ^ 2) * (Bm * ‖w.1‖) ^ 2 := by ring
        have hcoef : ‖lam₂‖ + 2 * (n : ℝ) ^ 2 * (C₀ + 2 * (m : ℝ)) ^ 2 ≤
            (A * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          have hCm : C₀ + 2 * (m : ℝ) ≤ (C₀ + 2) * ((m + 1 : ℕ) : ℝ) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have hlam : ‖lam₂‖ ≤ ((‖lam₂‖ + 1) * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
            have h1' : ‖lam₂‖ ≤ (‖lam₂‖ + 1) ^ 2 := by nlinarith [norm_nonneg lam₂]
            have hm1sq : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
            have h2' : (‖lam₂‖ + 1) ^ 2 ≤ ((‖lam₂‖ + 1) * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [mul_pow]; nlinarith [sq_nonneg (‖lam₂‖ + 1)]
            exact h1'.trans h2'
          have hK2 : 2 * (n : ℝ) ^ 2 * (C₀ + 2 * (m : ℝ)) ^ 2 ≤
              (2 * (n : ℝ) * (C₀ + 2) * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
            have h1' : (C₀ + 2 * (m : ℝ)) ^ 2 ≤ ((C₀ + 2) * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hCm 2
            nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((C₀ + 2) * ((m + 1 : ℕ) : ℝ))]
          have hAeq : A * ((m + 1 : ℕ) : ℝ) =
              (‖lam₂‖ + 1) * ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) * (C₀ + 2) * ((m + 1 : ℕ) : ℝ) := by
            dsimp only [A]; ring
          rw [hAeq]
          have ha_nn : 0 ≤ (‖lam₂‖ + 1) * ((m + 1 : ℕ) : ℝ) := by positivity
          have hb_nn : 0 ≤ 2 * (n : ℝ) * (C₀ + 2) * ((m + 1 : ℕ) : ℝ) := by positivity
          nlinarith [hlam, hK2, mul_nonneg ha_nn hb_nn]
        calc ‖(lie (Emat p) v).1‖ ^ 2
            ≤ (‖lam₂‖ + 2 * (n : ℝ) ^ 2 * (C₀ + 2 * (m : ℝ)) ^ 2) * (Bm * ‖w.1‖) ^ 2 := h1
          _ ≤ (A * ((m + 1 : ℕ) : ℝ)) ^ 2 * (Bm * ‖w.1‖) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ = (A * ((m + 1 : ℕ) : ℝ) * Bm * ‖w.1‖) ^ 2 := by ring
      have hroot : ‖(lie (Emat p) v).1‖ ≤ A * ((m + 1 : ℕ) : ℝ) * Bm * ‖w.1‖ := by
        nlinarith [norm_nonneg (lie (Emat p) v).1, show 0 ≤ A * ((m + 1 : ℕ) : ℝ) * Bm * ‖w.1‖ by positivity]
      change ‖(lie (Emat p) v).1‖ ≤ A ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖w.1‖
      refine hroot.trans_eq ?_
      dsimp only [Bm]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring

theorem nelson_power_bound {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (ρ_one : ρ 1 = LinearMap.id)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hM_K : ∀ (k : Ksub n) (u : M), ρ k.1 u.1 ∈ M)
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    (lie_add : ∀ X Y u, lie (X + Y) u = lie X u + lie Y u)
    (lie_skew : ∀ X (u v : M), ⟪(lie X u).1, v.1⟫_ℂ = -⟪u.1, (lie X v).1⟫_ℂ)
    (lie_bracket : ∀ X Y (u : M), lie (X * Y - Y * X) u = lie X (lie Y u) - lie Y (lie X u))
    {lam₂ : ℂ}
    (hcas : ∀ u : M, ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) u) = lam₂ • u)
    {V₀ : Submodule ℂ M} [FiniteDimensional ℂ V₀]
    (hV₀_K : ∀ (k : Ksub n) (w : M), w ∈ V₀ → (⟨ρ k.1 w.1, hM_K k w⟩ : M) ∈ V₀)
    (X : MatG n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (w : M), w ∈ V₀ →
      ‖(((lie X)^[k] w) : M).1‖ ≤ C ^ k * (k.factorial : ℝ) * ‖w.1‖ := by
  have lie_smul : ∀ (c : ℝ) Y u, lie (c • Y) u = (c : ℂ) • lie Y u :=
    lie_smul_of_hasDerivAt ρ M lie hderiv
  have lie_sum : ∀ (s : Finset (Fin n)) (f : Fin n → MatG n) (u : M),
      lie (∑ i ∈ s, f i) u = ∑ i ∈ s, lie (f i) u := by
    intro s f u
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h := lie_smul 0 0 u
      simpa using h
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lie_add, ih]
  obtain ⟨A, hA1, hword⟩ := nelson_word_bound ρ ρ_one M lie hM_K hderiv lie_add lie_skew
    lie_bracket hcas hV₀_K
  let MX : ℝ := ∑ r : Fin n, ∑ s : Fin n, |X r s|
  have hMX_nn : 0 ≤ MX := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have haux : ∀ (k : ℕ) (l : List (Fin n × Fin n)) (w : M), w ∈ V₀ →
      ‖(lieWord lie l ((lie X)^[k] w)).1‖ ≤
        MX ^ k * A ^ (l.length + k) * ((l.length + k).factorial : ℝ) * ‖w.1‖ := by
    intro k
    induction k with
    | zero =>
      intro l w hw
      simpa using hword l.length l rfl w hw
    | succ k ih =>
      intro l w hw
      rw [Function.iterate_succ_apply']
      let vk : M := (lie X)^[k] w
      have hXeq : lie X vk =
          ∑ r : Fin n, ∑ s : Fin n, (X r s : ℂ) • lie (Emat (r, s)) vk := by
        have h1 : lie X vk = lie (∑ r : Fin n, ∑ s : Fin n, X r s • Emat (r, s)) vk :=
          congrArg (fun Y : MatG n => lie Y vk) (mat_eq_sum_Emat X)
        rw [h1, lie_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [lie_sum]
        refine Finset.sum_congr rfl fun s _ => lie_smul (X r s) (Emat (r, s)) vk
      change ‖(lieWord lie l (lie X vk)).1‖ ≤ _
      rw [hXeq, _root_.map_sum]
      simp_rw [_root_.map_sum, map_smul]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      calc ‖∑ r : Fin n, ∑ s : Fin n, (X r s : ℂ) • (lieWord lie l (lie (Emat (r, s)) vk)).1‖
          ≤ ∑ r : Fin n, ∑ s : Fin n,
              ‖(X r s : ℂ) • (lieWord lie l (lie (Emat (r, s)) vk)).1‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ r : Fin n, ∑ s : Fin n,
              |X r s| * (MX ^ k * A ^ (l.length + (k + 1)) * ((l.length + (k + 1)).factorial : ℝ) * ‖w.1‖) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            have hstep : lieWord lie l (lie (Emat (r, s)) vk) =
                lieWord lie (l ++ [(r, s)]) vk := by
              rw [lieWord_append]; rfl
            rw [hstep]
            have hbd := ih (l ++ [(r, s)]) w hw
            have hlen : (l ++ [(r, s)]).length + k = l.length + (k + 1) := by simp; omega
            rw [hlen] at hbd
            exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = MX ^ (k + 1) * A ^ (l.length + (k + 1)) * ((l.length + (k + 1)).factorial : ℝ) * ‖w.1‖ := by
            simp_rw [← Finset.sum_mul]
            rw [pow_succ']
            ring
  refine ⟨MX * A, mul_nonneg hMX_nn (by linarith), fun k w hw => ?_⟩
  have h0 := haux k [] w hw
  simp only [lieWord, LinearMap.id_apply, List.length_nil, zero_add] at h0
  simpa [mul_pow, mul_assoc] using h0

theorem exp_invariance_of_scalar_casimir {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (ρ_one : ρ 1 = LinearMap.id)
    (ρ_mul : ∀ g₁ g₂ : GL (Fin n) ℝ, ρ (g₁ * g₂) = (ρ g₁).comp (ρ g₂))
    (ρ_inner : ∀ (g : GL (Fin n) ℝ) (x y : H), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hM_K : ∀ (k : Ksub n) (u : M), ρ k.1 u.1 ∈ M)
    (hM_kFinite : ∀ u : M, FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : Ksub n => (⟨ρ k.1 u.1, hM_K k u⟩ : M))))
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    (lie_add : ∀ X Y u, lie (X + Y) u = lie X u + lie Y u)
    (lie_skew : ∀ X (u v : M), ⟪(lie X u).1, v.1⟫_ℂ = -⟪u.1, (lie X v).1⟫_ℂ)
    (lie_bracket : ∀ X Y (u : M), lie (X * Y - Y * X) u = lie X (lie Y u) - lie Y (lie X u))
    {lam₂ : ℂ}
    (hcas : ∀ u : M, ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) u) = lam₂ • u)
    {U : Submodule ℂ M}
    (hU_lie : ∀ (X : MatG n) (u : M), u ∈ U → lie X u ∈ U)
    (X : MatG n) (t : ℝ) (u : M) (hu : u ∈ U) :
    extendUnitary (ρ (expGL (t • X))) (ρ_inner (expGL (t • X))) (u.1 : ComplH H) ∈
      closureInCompl U := by
  let V₀ : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : Ksub n => (⟨ρ k.1 u.1, hM_K k u⟩ : M))
  have : FiniteDimensional ℂ V₀ := hM_kFinite u
  have hV₀_K : ∀ (k : Ksub n) (w : M), w ∈ V₀ → (⟨ρ k.1 w.1, hM_K k w⟩ : M) ∈ V₀ := by
    intro k w hw
    induction hw using Submodule.span_induction with
    | zero =>
      have h0 : (⟨ρ k.1 (0 : M).1, hM_K k 0⟩ : M) = 0 := by ext; simp
      rw [h0]; exact V₀.zero_mem
    | mem y hy =>
      obtain ⟨k', rfl⟩ := hy
      have heq : (⟨ρ k.1 (ρ k'.1 u.1), hM_K k ⟨ρ k'.1 u.1, hM_K k' u⟩⟩ : M) =
          ⟨ρ (k * k').1 u.1, hM_K (k * k') u⟩ := by
        ext; exact (LinearMap.congr_fun (ρ_mul k.1 k'.1) u.1).symm
      rw [heq]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add x y _ _ ih1 ih2 =>
      have heq : (⟨ρ k.1 (x + y).1, hM_K k (x + y)⟩ : M) =
          ⟨ρ k.1 x.1, hM_K k x⟩ + ⟨ρ k.1 y.1, hM_K k y⟩ := by ext; simp [map_add]
      rw [heq]; exact V₀.add_mem ih1 ih2
    | smul c x _ ih =>
      have heq : (⟨ρ k.1 (c • x).1, hM_K k (c • x)⟩ : M) =
          c • ⟨ρ k.1 x.1, hM_K k x⟩ := by ext; simp [map_smul]
      rw [heq]; exact V₀.smul_mem c ih
  have huV₀ : u ∈ V₀ := by
    have h1 : (⟨ρ (1 : Ksub n).1 u.1, hM_K 1 u⟩ : M) = u := by
      ext; change ρ 1 u.1 = u.1; rw [ρ_one]; rfl
    rw [← h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  obtain ⟨C, hC_nn, hpow_bd⟩ := nelson_power_bound ρ ρ_one M lie hM_K hderiv lie_add lie_skew
    lie_bracket hcas hV₀_K X
  have hiter_mem : ∀ k : ℕ, (lie X)^[k] u ∈ U := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih => rw [Function.iterate_succ_apply']; exact hU_lie X _ ih
  rw [← (closureInCompl U).orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro w_orth hw_orth
  let φ : ℕ → ℝ → ℂ := fun k s =>
    ⟪w_orth, extendUnitary (ρ (expGL (s • X))) (ρ_inner (expGL (s • X))) (((lie X)^[k] u).1 : ComplH H)⟫_ℂ
  have hφ_deriv : ∀ k s, HasDerivAt (φ k) (φ (k + 1) s) s := by
    intro k s
    let uk : M := (lie X)^[k] u
    let L : H →L[ℝ] ℂ :=
      ((innerSL ℂ w_orth).restrictScalars ℝ).comp
        (((extendUnitary (ρ (expGL (s • X))) (ρ_inner (expGL (s • X)))).restrictScalars ℝ).comp
          ((UniformSpace.Completion.toComplL : H →L[ℂ] ComplH H).restrictScalars ℝ))
    have hfun : φ k = fun r : ℝ => L (ρ (expGL ((r - s) • X)) uk.1) := by
      funext r
      change ⟪w_orth, extendUnitary (ρ (expGL (r • X))) (ρ_inner (expGL (r • X))) (uk.1 : ComplH H)⟫_ℂ =
        ⟪w_orth, extendUnitary (ρ (expGL (s • X))) (ρ_inner (expGL (s • X)))
          ((ρ (expGL ((r - s) • X)) uk.1 : H) : ComplH H)⟫_ℂ
      congr 1
      rw [extendUnitary_coe, extendUnitary_coe]
      congr 1
      have hmul : expGL (r • X) = expGL (s • X) * expGL ((r - s) • X) := by
        rw [← expGL_add_smul, add_sub_cancel]
      rw [hmul, ρ_mul]
      rfl
    have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := by
      simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s s)
    have hcomp1 : HasDerivAt (fun r : ℝ => ρ (expGL ((r - s) • X)) uk.1) (lie X uk).1 s := by
      have h := (hderiv X uk).scomp_of_eq s hsub (sub_self s).symm
      simpa [Function.comp_def] using h
    have hcomp2 : HasDerivAt (fun r : ℝ => L (ρ (expGL ((r - s) • X)) uk.1)) (L (lie X uk).1) s :=
      L.hasFDerivAt.comp_hasDerivAt s hcomp1
    rw [hfun]
    have hval : L (lie X uk).1 = φ (k + 1) s := by
      change ⟪w_orth, extendUnitary (ρ (expGL (s • X))) (ρ_inner (expGL (s • X))) ((lie X uk).1 : ComplH H)⟫_ℂ = _
      dsimp only [φ, uk]
      rw [Function.iterate_succ_apply']
    rwa [hval] at hcomp2
  have hφ_bd : ∀ k s, ‖φ k s‖ ≤ (‖w_orth‖ * ‖u.1‖) * C ^ k * (k.factorial : ℝ) := fun k s => by
    calc ‖φ k s‖
        ≤ ‖w_orth‖ * ‖extendUnitary (ρ (expGL (s • X))) (ρ_inner (expGL (s • X)))
            (((lie X)^[k] u).1 : ComplH H)‖ := norm_inner_le_norm _ _
      _ = ‖w_orth‖ * ‖(((lie X)^[k] u) : M).1‖ := by
            rw [extendUnitary_norm, UniformSpace.Completion.norm_coe]
      _ ≤ ‖w_orth‖ * (C ^ k * (k.factorial : ℝ) * ‖u.1‖) :=
            mul_le_mul_of_nonneg_left (hpow_bd k u huV₀) (norm_nonneg _)
      _ = (‖w_orth‖ * ‖u.1‖) * C ^ k * (k.factorial : ℝ) := by ring
  have hφ_0 : ∀ k, φ k 0 = 0 := fun k => by
    dsimp only [φ]
    rw [zero_smul, Automorphic.Arch.expGL_zero, extendUnitary_coe, ρ_one, LinearMap.id_apply,
      ← inner_conj_symm,
      (Submodule.mem_orthogonal (closureInCompl U) w_orth).mp hw_orth _ (toCompl_mem_closureInCompl (hiter_mem k)),
      map_zero]
  have hvan := analytic_vanish_everywhere φ hφ_deriv hC_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hφ_bd hφ_0 t
  simpa [φ] using hvan

theorem closureInCompl_gl_invariant_of_scalar_casimir {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (ρ_one : ρ 1 = LinearMap.id)
    (ρ_mul : ∀ g₁ g₂ : GL (Fin n) ℝ, ρ (g₁ * g₂) = (ρ g₁).comp (ρ g₂))
    (ρ_inner : ∀ (g : GL (Fin n) ℝ) (x y : H), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hM_K : ∀ (k : Ksub n) (u : M), ρ k.1 u.1 ∈ M)
    (hM_kFinite : ∀ u : M, FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : Ksub n => (⟨ρ k.1 u.1, hM_K k u⟩ : M))))
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    (lie_add : ∀ X Y u, lie (X + Y) u = lie X u + lie Y u)
    (lie_skew : ∀ X (u v : M), ⟪(lie X u).1, v.1⟫_ℂ = -⟪u.1, (lie X v).1⟫_ℂ)
    (lie_bracket : ∀ X Y (u : M), lie (X * Y - Y * X) u = lie X (lie Y u) - lie Y (lie X u))
    {lam₂ : ℂ}
    (hcas : ∀ u : M, ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) u) = lam₂ • u)
    {U : Submodule ℂ M}
    (hU_K : ∀ (k : Ksub n) (u : M), u ∈ U → (⟨ρ k.1 u.1, hM_K k u⟩ : M) ∈ U)
    (hU_lie : ∀ (X : MatG n) (u : M), u ∈ U → lie X u ∈ U)
    (ρBar : GL (Fin n) ℝ → ComplH H →L[ℂ] ComplH H)
    (hρBar : ∀ (g : GL (Fin n) ℝ) (x : H), ρBar g (x : ComplH H) = (ρ g x : ComplH H)) :
    ∀ (g : GL (Fin n) ℝ) (x : ComplH H), x ∈ closureInCompl U → ρBar g x ∈ closureInCompl U := by
  have hρBar_eq : ∀ g : GL (Fin n) ℝ, ρBar g = extendUnitary (ρ g) (ρ_inner g) := fun g =>
    extendUnitary_unique (ρ g) (ρ_inner g) (ρBar g) (hρBar g)
  have hρBar_mul : ∀ g₁ g₂ : GL (Fin n) ℝ, ρBar (g₁ * g₂) = (ρBar g₁).comp (ρBar g₂) := fun g₁ g₂ => by
    rw [hρBar_eq, hρBar_eq, hρBar_eq]
    have h1 := extendUnitary_comp (ρ g₁) (ρ g₂) (ρ_inner g₁) (ρ_inner g₂) (by
      intro x y; change ⟪ρ g₁ (ρ g₂ x), ρ g₁ (ρ g₂ y)⟫_ℂ = ⟪x, y⟫_ℂ
      rw [ρ_inner g₁, ρ_inner g₂])
    have heq : ρ (g₁ * g₂) = (ρ g₁).comp (ρ g₂) := ρ_mul g₁ g₂
    rw [← h1]
    exact extendUnitary_unique _ _ _ fun x => by rw [extendUnitary_coe, heq]
  have hK_inv : ∀ (k : Ksub n) (x : ComplH H), x ∈ closureInCompl U → ρBar k.1 x ∈ closureInCompl U := by
    intro k x hx
    have hpre : (U.map ((toComplLM H).comp M.subtype) : Set (ComplH H)) ⊆
        (ρBar k.1) ⁻¹' (closureInCompl U : Set (ComplH H)) := by
      rintro _ ⟨u, hu, rfl⟩
      change ρBar k.1 (u.1 : ComplH H) ∈ closureInCompl U
      rw [hρBar k.1 u.1]
      exact toCompl_mem_closureInCompl (hU_K k u hu)
    exact closure_minimal hpre ((isClosed_closureInCompl U).preimage (ρBar k.1).continuous) hx
  have hexp_inv : ∀ (X : MatG n) (x : ComplH H), x ∈ closureInCompl U →
      ρBar (expGL X) x ∈ closureInCompl U := by
    intro X x hx
    have hpre : (U.map ((toComplLM H).comp M.subtype) : Set (ComplH H)) ⊆
        (ρBar (expGL X)) ⁻¹' (closureInCompl U : Set (ComplH H)) := by
      rintro _ ⟨u, hu, rfl⟩
      change ρBar (expGL X) (u.1 : ComplH H) ∈ closureInCompl U
      rw [hρBar_eq]
      have h1 := exp_invariance_of_scalar_casimir ρ ρ_one ρ_mul ρ_inner M lie hM_K hM_kFinite
        hderiv lie_add lie_skew lie_bracket hcas hU_lie X 1 u hu
      simpa only [one_smul] using h1
    exact closure_minimal hpre ((isClosed_closureInCompl U).preimage (ρBar (expGL X)).continuous) hx
  intro g x hx
  obtain ⟨k, S, _, rfl⟩ := polar_decomposition g
  rw [hρBar_mul, ContinuousLinearMap.comp_apply]
  exact hK_inv k _ (hexp_inv S x hx)

theorem orthProj_comm_of_scalar_casimir {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : GL (Fin n) ℝ → H →ₗ[ℂ] H)
    (ρ_one : ρ 1 = LinearMap.id)
    (ρ_mul : ∀ g₁ g₂ : GL (Fin n) ℝ, ρ (g₁ * g₂) = (ρ g₁).comp (ρ g₂))
    (ρ_inner : ∀ (g : GL (Fin n) ℝ) (x y : H), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (M : Submodule ℂ H) (lie : MatG n → M →ₗ[ℂ] M)
    (hM_K : ∀ (k : Ksub n) (u : M), ρ k.1 u.1 ∈ M)
    (hM_kFinite : ∀ u : M, FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : Ksub n => (⟨ρ k.1 u.1, hM_K k u⟩ : M))))
    (hderiv : ∀ (X : MatG n) (u : M), HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) u.1) (lie X u).1 0)
    (lie_add : ∀ X Y u, lie (X + Y) u = lie X u + lie Y u)
    (lie_skew : ∀ X (u v : M), ⟪(lie X u).1, v.1⟫_ℂ = -⟪u.1, (lie X v).1⟫_ℂ)
    (lie_bracket : ∀ X Y (u : M), lie (X * Y - Y * X) u = lie X (lie Y u) - lie Y (lie X u))
    {lam₂ : ℂ}
    (hcas : ∀ u : M, ∑ r : Fin n, ∑ s : Fin n, lie (Emat (r, s)) (lie (Emat (s, r)) u) = lam₂ • u)
    {U : Submodule ℂ M}
    (hU_K : ∀ (k : Ksub n) (u : M), u ∈ U → (⟨ρ k.1 u.1, hM_K k u⟩ : M) ∈ U)
    (hU_lie : ∀ (X : MatG n) (u : M), u ∈ U → lie X u ∈ U)
    (ρBar : GL (Fin n) ℝ → ComplH H →L[ℂ] ComplH H)
    (hρBar : ∀ (g : GL (Fin n) ℝ) (x : H), ρBar g (x : ComplH H) = (ρ g x : ComplH H)) :
    (∀ (g : GL (Fin n) ℝ) (x : ComplH H), x ∈ closureInCompl U → ρBar g x ∈ closureInCompl U) ∧
    (∀ (g : GL (Fin n) ℝ) (x : ComplH H),
      (closureInCompl U).starProjection (ρBar g x) =
        ρBar g ((closureInCompl U).starProjection x)) := by
  have hinv := closureInCompl_gl_invariant_of_scalar_casimir ρ ρ_one ρ_mul ρ_inner M lie hM_K
    hM_kFinite hderiv lie_add lie_skew lie_bracket hcas hU_K hU_lie ρBar hρBar
  have hρBar_eq : ∀ g : GL (Fin n) ℝ, ρBar g = extendUnitary (ρ g) (ρ_inner g) := fun g =>
    extendUnitary_unique (ρ g) (ρ_inner g) (ρBar g) (hρBar g)
  have hρBar_one : ρBar 1 = ContinuousLinearMap.id ℂ (ComplH H) := by
    rw [hρBar_eq]
    have h := extendUnitary_one (H := H) (fun x y => rfl)
    rw [← h]
    exact extendUnitary_unique _ _ _ fun x => by rw [extendUnitary_coe, ρ_one]
  have hρBar_mul : ∀ g₁ g₂ : GL (Fin n) ℝ, ρBar (g₁ * g₂) = (ρBar g₁).comp (ρBar g₂) := fun g₁ g₂ => by
    rw [hρBar_eq, hρBar_eq, hρBar_eq]
    have h1 := extendUnitary_comp (ρ g₁) (ρ g₂) (ρ_inner g₁) (ρ_inner g₂) (by
      intro x y; change ⟪ρ g₁ (ρ g₂ x), ρ g₁ (ρ g₂ y)⟫_ℂ = ⟪x, y⟫_ℂ
      rw [ρ_inner g₁, ρ_inner g₂])
    rw [← h1]
    exact extendUnitary_unique _ _ _ fun x => by rw [extendUnitary_coe, ρ_mul]
  have hρBar_inner : ∀ (g : GL (Fin n) ℝ) (x y : ComplH H), ⟪ρBar g x, ρBar g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    fun g x y => by rw [hρBar_eq]; exact extendUnitary_inner (ρ g) (ρ_inner g) x y
  exact ⟨hinv, starProjection_comm_of_invariant (closureInCompl U) ρBar hρBar_one hρBar_mul
    hρBar_inner hinv⟩

end ScalarCasimirAnalytic

section KFiniteClosure

theorem hasOrthogonalProjection_of_isKAdmissible {K 𝔤 M : Type*} [Group K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    {U : Submodule ℂ M} (hU : m.IsKSubmodule U) : U.HasOrthogonalProjection where
  exists_orthogonal v := by
    let E := Submodule.span ℂ (Set.range fun k : K => m.kAct k v)
    have hEK : m.IsKSubmodule E := by
      intro k y hy
      induction hy using Submodule.span_induction with
      | zero => rw [map_zero]; exact E.zero_mem
      | mem y₀ hy₀ =>
        obtain ⟨k', rfl⟩ := hy₀
        rw [← m.kAct_mul]
        exact Submodule.subset_span ⟨k * k', rfl⟩
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact E.add_mem ih₁ ih₂
      | smul c _ _ ih => rw [map_smul]; exact E.smul_mem c ih
    have hvE : v ∈ E := Submodule.subset_span ⟨1, m.kAct_one v⟩
    have : FiniteDimensional ℂ E := m.kFinite v
    obtain ⟨F, hEF, hF⟩ := m.exists_saturated_of_admissible hadm E hEK
    obtain ⟨u, hu, w, hw, hv⟩ := m.saturated_inter_decomp hF hU (hEF hvE)
    refine ⟨u, hu.2, ?_⟩
    rw [hv, add_sub_cancel_left]
    exact hw.2

theorem starProjection_closureInCompl_coe {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (U : Submodule ℂ M) [U.HasOrthogonalProjection] (v : M) :
    (closureInCompl U).starProjection (v.1 : ComplH H) =
      ((U.starProjection v).1 : ComplH H) := by
  have hsplit : v = U.starProjection v + (v - U.starProjection v) := by abel
  conv_lhs => rw [hsplit]
  exact starProjection_closure_eq_of_decomp U (U.starProjection_apply_mem v)
    (UnitaryGKModule.mem_orth.mp (U.sub_starProjection_mem_orthogonal v))

theorem finDim_kSubspace_le_closureInCompl_implies_le {n : ℕ} {𝔤 H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (m : UnitaryGKModule (Ksub n) 𝔤 M)
    (hadm : m.IsKAdmissible)
    (ρK : Ksub n → ComplH H →L[ℂ] ComplH H)
    (hρK_one : ρK 1 = ContinuousLinearMap.id ℂ (ComplH H))
    (hρK_mul : ∀ k₁ k₂ : Ksub n, ρK (k₁ * k₂) = (ρK k₁).comp (ρK k₂))
    (hρK_inner : ∀ (k : Ksub n) (x y : ComplH H), ⟪ρK k x, ρK k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hρK_compat : ∀ (k : Ksub n) (u : M), ρK k (u.1 : ComplH H) = ((m.kAct k u).1 : ComplH H))
    {U : Submodule ℂ M} (hU : m.IsKSubmodule U)
    (V : Submodule ℂ (ComplH H)) [FiniteDimensional ℂ V]
    (hV_K : ∀ (k : Ksub n) (x : ComplH H), x ∈ V → ρK k x ∈ V)
    (hV_le : V ≤ closureInCompl U) :
    V ≤ U.map ((toComplLM H).comp M.subtype) := by
  let ιM : M →ₗ[ℂ] ComplH H := (toComplLM H).comp M.subtype
  have hιM_inj : Function.Injective ιM :=
    (UniformSpace.Completion.coe_injective H).comp Subtype.val_injective
  let Uimg : Submodule ℂ (ComplH H) := U.map ιM
  suffices h : ∀ d : ℕ, ∀ V : Submodule ℂ (ComplH H), [FiniteDimensional ℂ V] →
      (∀ (k : Ksub n) (x : ComplH H), x ∈ V → ρK k x ∈ V) →
      V ≤ closureInCompl U → Module.finrank ℂ V ≤ d → V ≤ Uimg from
    h (Module.finrank ℂ V) V hV_K hV_le le_rfl
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hd
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    rw [hbot]; exact bot_le
  | succ d ih =>
    intro V _ hVK hVle hd
    by_cases hVbot : V = ⊥
    · rw [hVbot]; exact bot_le
    · have hex : ∃ r : ℕ, ∃ S : Submodule ℂ (ComplH H),
          S ≤ V ∧ S ≠ ⊥ ∧ (∀ (k : Ksub n) (x : ComplH H), x ∈ S → ρK k x ∈ S) ∧
          Module.finrank ℂ S = r :=
        ⟨Module.finrank ℂ V, V, le_rfl, hVbot, hVK, rfl⟩
      classical
      let r₀ := Nat.find hex
      obtain ⟨S, hSV, hSne, hSK, hSdim⟩ := Nat.find_spec hex
      have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSV
      have hS_closed : IsClosed (S : Set (ComplH H)) := Submodule.closed_of_finiteDimensional S
      have : CompleteSpace S := hS_closed.completeSpace_coe
      have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
      have hS_irr : ∀ A : Submodule ℂ (ComplH H),
          (∀ (k : Ksub n) (x : ComplH H), x ∈ A → ρK k x ∈ A) → A ≤ S → A = ⊥ ∨ A = S := by
        intro A hAK hAS
        by_cases hAbot : A = ⊥
        · exact Or.inl hAbot
        · right
          have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le hAS
          have hge : r₀ ≤ Module.finrank ℂ A :=
            Nat.find_min' hex ⟨A, hAS.trans hSV, hAbot, hAK, rfl⟩
          have hleA : Module.finrank ℂ A ≤ Module.finrank ℂ S := Submodule.finrank_mono hAS
          exact Submodule.eq_of_le_of_finrank_eq hAS (le_antisymm hleA (hSdim.symm ▸ hge))
      have hS_comm : ∀ (k : Ksub n) (x : ComplH H), S.starProjection (ρK k x) = ρK k (S.starProjection x) :=
        starProjection_comm_of_invariant S ρK hρK_one hρK_mul hρK_inner hSK
      have hex_u0 : ∃ u₀ ∈ U, S.starProjection (u₀.1 : ComplH H) ≠ 0 := by
        by_contra h
        push Not at h
        have hzero_img : ∀ x ∈ Uimg, S.starProjection x = 0 := by
          rintro _ ⟨u, hu, rfl⟩; exact h u hu
        have hzero_cl : ∀ x ∈ closureInCompl U, S.starProjection x = 0 :=
          fun x hx => closure_minimal hzero_img
            (isClosed_eq S.starProjection.continuous continuous_const) hx
        have hSbot : S = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro s hs
          have h1 := hzero_cl s (hVle (hSV hs))
          rwa [S.starProjection_eq_self_iff.mpr hs] at h1
        exact hSne hSbot
      obtain ⟨u₀, hu₀U, hu₀proj⟩ := hex_u0
      let E₀ : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : Ksub n => m.kAct k u₀)
      have : FiniteDimensional ℂ E₀ := m.kFinite u₀
      have hE₀K : m.IsKSubmodule E₀ := by
        intro k y hy
        induction hy using Submodule.span_induction with
        | zero => simp
        | mem y₀ hy₀ =>
          obtain ⟨k', rfl⟩ := hy₀
          rw [← m.kAct_mul]
          exact Submodule.subset_span ⟨k * k', rfl⟩
        | add _ _ _ _ ih1 ih2 => rw [map_add]; exact E₀.add_mem ih1 ih2
        | smul c _ _ ih => rw [map_smul]; exact E₀.smul_mem c ih
      have hu₀E₀ : u₀ ∈ E₀ := Submodule.subset_span ⟨1, m.kAct_one u₀⟩
      obtain ⟨L, hL, hLdec⟩ := m.exists_fin_k_irred_decomp E₀ hE₀K
      have hfold_zero : ∀ L' : List (Submodule ℂ M),
          (∀ T ∈ L', ∀ y ∈ T, S.starProjection (y.1 : ComplH H) = 0) →
          ∀ y ∈ L'.foldr (· ⊔ ·) ⊥, S.starProjection (y.1 : ComplH H) = 0 := by
        intro L'
        induction L' with
        | nil =>
          intro _ y hy
          simp only [List.foldr_nil, Submodule.mem_bot] at hy
          subst hy; simp
        | cons T L'' ihL =>
          intro hT y hy
          simp only [List.foldr_cons] at hy
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
          rw [Submodule.coe_add, UniformSpace.Completion.coe_add, map_add,
            hT T (List.mem_cons_self ..) a ha,
            ihL (fun T' hT' => hT T' (List.mem_cons_of_mem _ hT')) b hb, add_zero]
      have hex_Si : ∃ Si ∈ L, ∃ y₀ ∈ Si, S.starProjection (y₀.1 : ComplH H) ≠ 0 := by
        by_contra h
        push Not at h
        exact hu₀proj (hfold_zero L h u₀ (hLdec ▸ hu₀E₀))
      obtain ⟨Si, hSiL, y₀, hy₀Si, hy₀proj⟩ := hex_Si
      have hSi_irr : m.IsKIrreducible Si := (hL Si hSiL).1
      have : FiniteDimensional ℂ Si := finiteDimensional_of_isKIrreducible m hSi_irr
      let φ : Si →ₗ[ℂ] S :=
        S.orthogonalProjectionOnto.toLinearMap.comp (ιM.comp Si.subtype)
      have hφ_equiv : ∀ (k : Ksub n) (y : Si),
          (φ ⟨m.kAct k y.1, hSi_irr.1 k y.1 y.2⟩).1 = ρK k (φ y).1 := fun k y => by
        change S.starProjection ((m.kAct k y.1).1 : ComplH H) = ρK k (S.starProjection (y.1 : ComplH H))
        rw [← hρK_compat k y.1, hS_comm k (y.1 : ComplH H)]
      have hφ_ne : φ ⟨y₀, hy₀Si⟩ ≠ 0 := fun h0 => hy₀proj (congrArg Subtype.val h0)
      have hφ_inj : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot]
        let Kφ : Submodule ℂ M := (LinearMap.ker φ).map Si.subtype
        have hKφ_le : Kφ ≤ Si := Submodule.map_subtype_le Si _
        have hKφ_K : m.IsKSubmodule Kφ := by
          intro k y hy
          obtain ⟨z, hz, rfl⟩ := hy
          refine ⟨⟨m.kAct k z.1, hSi_irr.1 k z.1 z.2⟩, ?_, rfl⟩
          change φ ⟨m.kAct k z.1, hSi_irr.1 k z.1 z.2⟩ = 0
          apply Subtype.ext
          rw [hφ_equiv k z, show (φ z).1 = 0 from congrArg Subtype.val (LinearMap.mem_ker.mp hz),
            map_zero]
          rfl
        rcases hSi_irr.2.2 Kφ hKφ_K hKφ_le with hbot | htop
        · rw [Submodule.eq_bot_iff]
          intro z hz
          have hzM : z.1 ∈ Kφ := ⟨z, hz, rfl⟩
          rw [hbot, Submodule.mem_bot] at hzM
          exact Subtype.ext hzM
        · exfalso
          have hmem : y₀ ∈ Kφ := htop.symm ▸ hy₀Si
          obtain ⟨z, hz, hzeq⟩ := hmem
          have hz' : z = ⟨y₀, hy₀Si⟩ := Subtype.ext hzeq
          exact hφ_ne (hz' ▸ LinearMap.mem_ker.mp hz)
      have hφ_surj : Function.Surjective φ := by
        rw [← LinearMap.range_eq_top]
        let Rφ : Submodule ℂ (ComplH H) := (LinearMap.range φ).map S.subtype
        have hRφ_le : Rφ ≤ S := Submodule.map_subtype_le S _
        have hRφ_K : ∀ (k : Ksub n) (x : ComplH H), x ∈ Rφ → ρK k x ∈ Rφ := by
          intro k x hx
          obtain ⟨z, ⟨y, rfl⟩, rfl⟩ := hx
          refine ⟨φ ⟨m.kAct k y.1, hSi_irr.1 k y.1 y.2⟩, ⟨_, rfl⟩, hφ_equiv k y⟩
        have hRφ_ne : Rφ ≠ ⊥ := by
          intro hbot
          have hmem : (φ ⟨y₀, hy₀Si⟩).1 ∈ Rφ := ⟨φ ⟨y₀, hy₀Si⟩, ⟨_, rfl⟩, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hφ_ne (Subtype.ext hmem)
        have hRφ_eq : Rφ = S := (hS_irr Rφ hRφ_K hRφ_le).resolve_left hRφ_ne
        rw [Submodule.eq_top_iff']
        intro s
        have hs : s.1 ∈ Rφ := hRφ_eq.symm ▸ s.2
        obtain ⟨z, hz, hzeq⟩ := hs
        have : z = s := Subtype.ext hzeq
        exact this ▸ hz
      let e : Si ≃ₗ[ℂ] S := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
      obtain ⟨F, hSiF, hF⟩ := m.exists_saturated_of_admissible hadm Si hSi_irr.1
      have : FiniteDimensional ℂ F := hF.2.1
      have hS_orth_F : ∀ s ∈ S, ∀ w ∈ UnitaryGKModule.orth F, ⟪s, (w.1 : ComplH H)⟫_ℂ = 0 := by
        intro s hs w hw
        let Ew : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : Ksub n => m.kAct k w)
        have : FiniteDimensional ℂ Ew := m.kFinite w
        have hEwK : m.IsKSubmodule Ew := by
          intro k y hy
          induction hy using Submodule.span_induction with
          | zero => simp
          | mem y₀ hy₀ =>
            obtain ⟨k', rfl⟩ := hy₀
            rw [← m.kAct_mul]
            exact Submodule.subset_span ⟨k * k', rfl⟩
          | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Ew.add_mem ih1 ih2
          | smul c _ _ ih => rw [map_smul]; exact Ew.smul_mem c ih
        have hEw_orth : Ew ≤ UnitaryGKModule.orth F := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact (m.isKSubmodule_orth hF.1) k w hw
        have hwEw : w ∈ Ew := Submodule.subset_span ⟨1, m.kAct_one w⟩
        let EwBar : Submodule ℂ (ComplH H) := Ew.map ιM
        have : FiniteDimensional ℂ EwBar := Module.Finite.map Ew ιM
        have hEwBar_closed : IsClosed (EwBar : Set (ComplH H)) :=
          Submodule.closed_of_finiteDimensional EwBar
        have : CompleteSpace EwBar := hEwBar_closed.completeSpace_coe
        have : EwBar.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace EwBar
        have hEwBar_K : ∀ (k : Ksub n) (x : ComplH H), x ∈ EwBar → ρK k x ∈ EwBar := by
          intro k x hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact ⟨m.kAct k y, hEwK k y hy, (hρK_compat k y).symm⟩
        have hEwBar_comm : ∀ (k : Ksub n) (x : ComplH H),
            EwBar.starProjection (ρK k x) = ρK k (EwBar.starProjection x) :=
          starProjection_comm_of_invariant EwBar ρK hρK_one hρK_mul hρK_inner hEwBar_K
        let ιwLM : Ew →ₗ[ℂ] EwBar :=
          { toFun := fun y => ⟨ιM y.1, ⟨y.1, y.2, rfl⟩⟩
            map_add' := fun _ _ => by apply Subtype.ext; exact map_add ιM _ _
            map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul ιM _ _ }
        let ιw : Ew ≃ₗ[ℂ] EwBar :=
          LinearEquiv.ofBijective ιwLM
            ⟨fun y₁ y₂ h => Subtype.ext (hιM_inj (congrArg Subtype.val h)),
             fun ⟨x, ⟨y, hy, hyx⟩⟩ => ⟨⟨y, hy⟩, Subtype.ext hyx⟩⟩
        let f : F →ₗ[ℂ] UnitaryGKModule.orth F :=
          { toFun := fun x =>
              let ySi : Si := ⟨UnitaryGKModule.finProj Si x.1, UnitaryGKModule.finProj_mem Si x.1⟩
              let zEw : Ew := ιw.symm (EwBar.orthogonalProjectionOnto (e ySi).1)
              ⟨zEw.1, hEw_orth zEw.2⟩
            map_add' := fun x₁ x₂ => by
              apply Subtype.ext
              dsimp only
              have h1 : (⟨UnitaryGKModule.finProj Si (x₁ + x₂).1, UnitaryGKModule.finProj_mem Si (x₁ + x₂).1⟩ : Si) =
                  ⟨UnitaryGKModule.finProj Si x₁.1, UnitaryGKModule.finProj_mem Si x₁.1⟩ +
                  ⟨UnitaryGKModule.finProj Si x₂.1, UnitaryGKModule.finProj_mem Si x₂.1⟩ := by
                apply Subtype.ext; exact map_add (UnitaryGKModule.finProj Si) x₁.1 x₂.1
              rw [h1, map_add, Submodule.coe_add, map_add, map_add, Submodule.coe_add]
              rfl
            map_smul' := fun c x => by
              apply Subtype.ext
              dsimp only
              have h1 : (⟨UnitaryGKModule.finProj Si (c • x).1, UnitaryGKModule.finProj_mem Si (c • x).1⟩ : Si) =
                  c • ⟨UnitaryGKModule.finProj Si x.1, UnitaryGKModule.finProj_mem Si x.1⟩ := by
                apply Subtype.ext; exact map_smul (UnitaryGKModule.finProj Si) c x.1
              rw [h1, map_smul, SetLike.val_smul, map_smul, map_smul, RingHom.id_apply, SetLike.val_smul]
              rfl }
        have hf_equiv : ∀ (k : Ksub n) (x : F) (hx : m.kAct k x.1 ∈ F),
            (f ⟨m.kAct k x.1, hx⟩).1 = m.kAct k (f x).1 := fun k x hx => by
          apply hιM_inj
          change ιM (ιw.symm (EwBar.orthogonalProjectionOnto
            (e ⟨UnitaryGKModule.finProj Si (m.kAct k x.1), _⟩).1)).1 =
            ιM (m.kAct k (ιw.symm (EwBar.orthogonalProjectionOnto
            (e ⟨UnitaryGKModule.finProj Si x.1, _⟩).1)).1)
          have hιw_apply : ∀ z : EwBar, ιM (ιw.symm z).1 = z.1 := fun z =>
            congrArg Subtype.val (ιw.apply_symm_apply z)
          have hproj_k : (⟨UnitaryGKModule.finProj Si (m.kAct k x.1),
              UnitaryGKModule.finProj_mem Si (m.kAct k x.1)⟩ : Si) =
              ⟨m.kAct k (UnitaryGKModule.finProj Si x.1),
                hSi_irr.1 k _ (UnitaryGKModule.finProj_mem Si x.1)⟩ := by
            apply Subtype.ext; exact m.finProj_kAct Si hSi_irr.1 k x.1
          have hιM_k : ∀ u : M, ιM (m.kAct k u) = ρK k (ιM u) := fun u => (hρK_compat k u).symm
          rw [hιw_apply, hproj_k, hιM_k, hιw_apply]
          change EwBar.starProjection (φ ⟨m.kAct k (UnitaryGKModule.finProj Si x.1), _⟩).1 =
            ρK k (EwBar.starProjection (φ ⟨UnitaryGKModule.finProj Si x.1, _⟩).1)
          rw [hφ_equiv k ⟨UnitaryGKModule.finProj Si x.1, UnitaryGKModule.finProj_mem Si x.1⟩,
            hEwBar_comm k]
        have hf0 : f = 0 := hF.2.2 f hf_equiv
        obtain ⟨y, hy⟩ := e.surjective ⟨s, hs⟩
        have hyF : y.1 ∈ F := hSiF y.2
        have hfy0 : (f ⟨y.1, hyF⟩).1 = 0 := congrArg Subtype.val (LinearMap.congr_fun hf0 ⟨y.1, hyF⟩)
        have hproj_y : (⟨UnitaryGKModule.finProj Si y.1, UnitaryGKModule.finProj_mem Si y.1⟩ : Si) = y := by
          apply Subtype.ext; exact UnitaryGKModule.finProj_eq_self_of_mem Si y.2
        have hz0 : EwBar.orthogonalProjectionOnto (e y).1 = 0 := by
          apply ιw.symm.injective
          rw [map_zero]
          apply Subtype.ext
          change (ιw.symm (EwBar.orthogonalProjectionOnto (e y).1)).1 = 0
          rw [← hproj_y]
          exact hfy0
        have hs_eq : (e y).1 = s := congrArg Subtype.val hy
        have hstar0 : EwBar.starProjection s = 0 := by
          rw [← hs_eq]
          exact congrArg Subtype.val hz0
        have hw_bar : (w.1 : ComplH H) ∈ EwBar := ⟨w, hwEw, rfl⟩
        have horth := EwBar.starProjection_inner_eq_zero s (w.1 : ComplH H) hw_bar
        rwa [hstar0, sub_zero] at horth
      have hS_le_Uimg : S ≤ Uimg := by
        intro s hs
        let FUimg : Submodule ℂ (ComplH H) := (F ⊓ U).map ιM
        have : FiniteDimensional ℂ ↥(F ⊓ U) := Submodule.finiteDimensional_of_le inf_le_left
        have : FiniteDimensional ℂ FUimg := Module.Finite.map (F ⊓ U) ιM
        have hFU_closed : IsClosed (FUimg : Set (ComplH H)) :=
          Submodule.closed_of_finiteDimensional FUimg
        have hs_cl : s ∈ closure (FUimg : Set (ComplH H)) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hs_clU : s ∈ closure (Uimg : Set (ComplH H)) := hVle (hSV hs)
          obtain ⟨y, ⟨u, huU, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hs_clU ε hε
          let u₁ : M := UnitaryGKModule.finProj F u
          let u₂ : M := u - u₁
          have hu₁F : u₁ ∈ F := UnitaryGKModule.finProj_mem F u
          have hu₁U : u₁ ∈ U := m.finProj_mem_of_saturated hF hU huU
          have hu₂O : u₂ ∈ UnitaryGKModule.orth F := UnitaryGKModule.sub_finProj_mem_orth F u
          have horth1 : ⟪ιM u₁, ιM u₂⟫_ℂ = 0 := by
            change ⟪(u₁.1 : ComplH H), (u₂.1 : ComplH H)⟫_ℂ = 0
            rw [UniformSpace.Completion.inner_coe]
            exact UnitaryGKModule.mem_orth.mp hu₂O u₁ hu₁F
          have horth2 : ⟪s, ιM u₂⟫_ℂ = 0 := hS_orth_F s hs u₂ hu₂O
          have horth_diff : ⟪s - ιM u₁, ιM u₂⟫_ℂ = 0 := by
            rw [inner_sub_left, horth2, horth1, sub_self]
          have hsplit : s - ιM u = (s - ιM u₁) - ιM u₂ := by
            have hu_eq : ιM u = ιM u₁ + ιM u₂ := by
              rw [← map_add]; congr 1; dsimp only [u₂]; abel
            rw [hu_eq]; abel
          have hpyth : ‖s - ιM u₁‖ ^ 2 ≤ ‖s - ιM u‖ ^ 2 := by
            have h1 : ⟪(s - ιM u₁) - ιM u₂, (s - ιM u₁) - ιM u₂⟫_ℂ =
                ⟪s - ιM u₁, s - ιM u₁⟫_ℂ + ⟪ιM u₂, ιM u₂⟫_ℂ := by
              let a : ComplH H := s - ιM u₁
              let b : ComplH H := ιM u₂
              have hab : ⟪a, b⟫_ℂ = 0 := horth_diff
              have hba : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
              change ⟪a - b, a - b⟫_ℂ = ⟪a, a⟫_ℂ + ⟪b, b⟫_ℂ
              rw [inner_sub_left a b (a - b), inner_sub_right a a b, inner_sub_right b a b, hab, hba]
              ring
            have h2 := congrArg Complex.re h1
            rw [← hsplit, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
              inner_self_eq_norm_sq_to_K] at h2
            change ((‖s - ιM u‖ : ℂ) ^ 2).re = (((‖s - ιM u₁‖ : ℂ) ^ 2) + ((‖ιM u₂‖ : ℂ) ^ 2)).re at h2
            rw [Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
              Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re] at h2
            nlinarith [sq_nonneg ‖ιM u₂‖]
          have hle_dist : dist s (ιM u₁) ≤ dist s (ιM u) := by
            rw [dist_eq_norm, dist_eq_norm]
            nlinarith [norm_nonneg (s - ιM u₁), norm_nonneg (s - ιM u)]
          exact ⟨ιM u₁, ⟨u₁, ⟨hu₁F, hu₁U⟩, rfl⟩, lt_of_le_of_lt hle_dist hdist⟩
        have hs_mem : s ∈ (FUimg : Set (ComplH H)) := by rwa [hFU_closed.closure_eq] at hs_cl
        obtain ⟨u, hu, rfl⟩ := hs_mem
        exact ⟨u, hu.2, rfl⟩
      let V' : Submodule ℂ (ComplH H) := V ⊓ Sᗮ
      have : FiniteDimensional ℂ V' := Submodule.finiteDimensional_of_le inf_le_left
      have hV'K : ∀ (k : Ksub n) (x : ComplH H), x ∈ V' → ρK k x ∈ V' := by
        intro k x hx
        refine ⟨hVK k x hx.1, ?_⟩
        change ρK k x ∈ Sᗮ
        rw [Submodule.mem_orthogonal]
        intro s hs
        have hkinv : ρK k⁻¹ s ∈ S := hSK k⁻¹ s hs
        have hcancel : ρK k (ρK k⁻¹ s) = s := by
          have := congrArg (fun L : ComplH H →L[ℂ] ComplH H => L s) (hρK_mul k k⁻¹)
          rw [mul_inv_cancel, hρK_one] at this
          exact this.symm
        calc ⟪s, ρK k x⟫_ℂ = ⟪ρK k (ρK k⁻¹ s), ρK k x⟫_ℂ := by rw [hcancel]
          _ = ⟪ρK k⁻¹ s, x⟫_ℂ := hρK_inner k _ _
          _ = 0 := (Submodule.mem_orthogonal S x).mp hx.2 _ hkinv
      have hV_eq_sup : V = S ⊔ V' := by
        apply le_antisymm
        · intro x hx
          have hpx : S.starProjection x ∈ S := S.starProjection_apply_mem x
          have hsub_V : x - S.starProjection x ∈ V := V.sub_mem hx (hSV hpx)
          have hsub_O : x - S.starProjection x ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
          have hsum : x = S.starProjection x + (x - S.starProjection x) := by abel
          rw [hsum]
          exact Submodule.add_mem_sup hpx ⟨hsub_V, hsub_O⟩
        · exact sup_le hSV inf_le_left
      have hdisj : Disjoint S V' := by
        rw [Submodule.disjoint_def]
        intro x hxS hxV'
        exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal S x).mp hxV'.2 x hxS)
      have hdim_sum : Module.finrank ℂ S + Module.finrank ℂ V' = Module.finrank ℂ V := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq S V'
        rw [← hV_eq_sup, hdisj.eq_bot, finrank_bot, add_zero] at h1
        exact h1.symm
      have hSpos : 0 < Module.finrank ℂ S :=
        Nat.pos_of_ne_zero fun h0 => hSne (Submodule.finrank_eq_zero.mp h0)
      have hV'le : Module.finrank ℂ V' ≤ d := by omega
      have hV'_le_Uimg : V' ≤ Uimg := ih V' hV'K (inf_le_left.trans hVle) hV'le
      rw [hV_eq_sup]
      exact sup_le hS_le_Uimg hV'_le_Uimg

theorem kFinite_mem_closureInCompl_implies_mem {n : ℕ} {𝔤 H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : Submodule ℂ H} (m : UnitaryGKModule (Ksub n) 𝔤 M)
    (hadm : m.IsKAdmissible)
    (ρK : Ksub n → ComplH H →L[ℂ] ComplH H)
    (hρK_one : ρK 1 = ContinuousLinearMap.id ℂ (ComplH H))
    (hρK_mul : ∀ k₁ k₂ : Ksub n, ρK (k₁ * k₂) = (ρK k₁).comp (ρK k₂))
    (hρK_inner : ∀ (k : Ksub n) (x y : ComplH H), ⟪ρK k x, ρK k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hρK_compat : ∀ (k : Ksub n) (u : M), ρK k (u.1 : ComplH H) = ((m.kAct k u).1 : ComplH H))
    {U : Submodule ℂ M} (hU : m.IsKSubmodule U)
    {x : ComplH H} (hx : x ∈ closureInCompl U)
    (hx_kfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Ksub n => ρK k x))) :
    ∃ u ∈ U, (u.1 : ComplH H) = x := by
  let V : Submodule ℂ (ComplH H) := Submodule.span ℂ (Set.range fun k : Ksub n => ρK k x)
  have hVK : ∀ (k : Ksub n) (y : ComplH H), y ∈ V → ρK k y ∈ V := by
    intro k y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | mem y₀ hy₀ =>
      obtain ⟨k', rfl⟩ := hy₀
      have heq : ρK k (ρK k' x) = ρK (k * k') x :=
        (congrArg (fun L : ComplH H →L[ℂ] ComplH H => L x) (hρK_mul k k')).symm
      rw [heq]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact V.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact V.smul_mem c ih
  have hcl_K : ∀ (k : Ksub n) (y : ComplH H), y ∈ closureInCompl U → ρK k y ∈ closureInCompl U := by
    intro k y hy
    have hpre : (U.map ((toComplLM H).comp M.subtype) : Set (ComplH H)) ⊆
        (ρK k) ⁻¹' (closureInCompl U : Set (ComplH H)) := by
      rintro _ ⟨u, hu, rfl⟩
      change ρK k (u.1 : ComplH H) ∈ closureInCompl U
      rw [hρK_compat k u]
      exact toCompl_mem_closureInCompl (hU k u hu)
    exact closure_minimal hpre ((isClosed_closureInCompl U).preimage (ρK k).continuous) hy
  have hV_le : V ≤ closureInCompl U := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hcl_K k x hx
  have hxV : x ∈ V := by
    have h1 : ρK 1 x = x := by rw [hρK_one]; rfl
    rw [← h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hmem := finDim_kSubspace_le_closureInCompl_implies_le m hadm ρK hρK_one hρK_mul
    hρK_inner hρK_compat hU V hVK hV_le hxV
  obtain ⟨u, hu, heq⟩ := hmem
  exact ⟨u, hu, heq⟩

end KFiniteClosure

end Selberg.Induction.ArchAnalyticVec
