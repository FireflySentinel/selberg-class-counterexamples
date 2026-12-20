module

public import SelbergOrthogonality.Automorphic.Cusp.ExactPoly
public import SelbergOrthogonality.Automorphic.Cusp.Scalar
public import SelbergOrthogonality.Automorphic.Cusp.Central
public import SelbergOrthogonality.Automorphic.Cusp.Calculus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Selberg.Automorphic.Reduce

open Selberg Selberg.Automorphic.Cusp

theorem fd_ker_aeval_nat {M : Type*} [AddCommGroup M] [Module ℂ M] (A : Module.End ℂ M)
    (hA : ∀ μ : ℂ, FiniteDimensional ℂ (LinearMap.ker (A - algebraMap ℂ (Module.End ℂ M) μ))) :
    ∀ d : ℕ, ∀ P : ℂ[X], P.natDegree = d → P ≠ 0 →
      FiniteDimensional ℂ (LinearMap.ker (aeval A P)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P hd hP
  by_cases h0 : P.natDegree = 0
  · have hc : P.coeff 0 ≠ 0 := fun h => hP (by rw [eq_C_of_natDegree_eq_zero h0, h, C_0])
    refine Submodule.finiteDimensional_of_le (S₂ := ⊥) fun x hx => ?_
    rw [LinearMap.mem_ker, eq_C_of_natDegree_eq_zero h0, aeval_C, Module.algebraMap_end_apply] at hx
    exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp hx).resolve_left hc)
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P (fun h => h0 (natDegree_eq_of_degree_eq_some h))
    have hPQ : (X - C μ) * (P /ₘ (X - C μ)) = P := mul_divByMonic_eq_iff_isRoot.mpr hμ
    have hQ : P /ₘ (X - C μ) ≠ 0 := fun h => hP (by rw [← hPQ, h, mul_zero])
    have hdeg : (P /ₘ (X - C μ)).natDegree < d := by
      have e : P.natDegree = 1 + (P /ₘ (X - C μ)).natDegree := by
        conv_lhs => rw [← hPQ]
        rw [natDegree_mul (X_sub_C_ne_zero μ) hQ, natDegree_X_sub_C]
      omega
    have := ih _ hdeg _ rfl hQ
    have := hA μ
    rw [← hPQ, map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_eq_comp, LinearMap.ker_comp,
      ← Submodule.fg_iff_finiteDimensional]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker (aeval A (P /ₘ (X - C μ))) ?_ ?_
    · exact (Submodule.fg_iff_finiteDimensional _).mpr
        (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _))
    · exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le inf_le_right)

theorem fd_ker_aeval {M : Type*} [AddCommGroup M] [Module ℂ M] (A : Module.End ℂ M)
    (hA : ∀ μ : ℂ, FiniteDimensional ℂ (LinearMap.ker (A - algebraMap ℂ (Module.End ℂ M) μ)))
    {P : ℂ[X]} (hP : P ≠ 0) : FiniteDimensional ℂ (LinearMap.ker (aeval A P)) :=
  fd_ker_aeval_nat A hA _ P rfl hP

theorem exists_finite_cover {n : ℕ} (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) :
    ∃ T : Finset (GL (Fin n) FiniteAdeles), ∀ k ∈ Kf n, ∃ c ∈ T, c⁻¹ * k ∈ U := by
  obtain ⟨T, hT⟩ := (Cusp.isCompact_Kf (n := n)).elim_finite_subcover
    (fun c : GL (Fin n) FiniteAdeles => (fun k => c⁻¹ * k) ⁻¹' (U : Set (GL (Fin n) FiniteAdeles)))
    (fun c => hU.preimage (continuous_const.mul continuous_id))
    (fun k _ => Set.mem_iUnion.mpr ⟨k, by simp [U.one_mem]⟩)
  refine ⟨T, fun k hk => ?_⟩
  obtain ⟨c, hc, hck⟩ := Set.mem_iUnion₂.mp (hT hk)
  exact ⟨c, hc, hck⟩

theorem single_zero_one : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℝ) = 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

theorem casimir_one_eq (ψ : Fn 1) : casimir 1 ψ = lieDeriv 1 ψ := by
  simp [casimir, List.ofFn_succ, single_zero_one]

theorem eigen_along {φ : Fn 1} (hφ : RealSmooth φ) {μ : ℂ} (he : lieDeriv 1 φ = μ • φ)
    (y : GL (Fin 1) ℝ) (h : GL (Fin 1) FiniteAdeles) (t : ℝ) :
    φ (y * expGL (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)), h) = Complex.exp (μ * t) * φ (y, h) := by
  set G : ℝ → ℂ := fun u => φ (y * expGL (u • (1 : Matrix (Fin 1) (Fin 1) ℝ)), h) with hGdef
  have hG : ∀ u, HasDerivAt G (μ * G u) u := fun u => by
    have := hφ.hasDerivAt_lie 1 y h u
    rw [he, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hL : ∀ u : ℝ, HasDerivAt (fun u : ℝ => -μ * (u : ℂ)) (-μ) u := fun u => by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul (-μ)
  have hH : ∀ u, HasDerivAt (fun u : ℝ => Complex.exp (-μ * (u : ℂ)) * G u) 0 u := fun u => by
    have := ((hL u).cexp).mul (hG u)
    convert this using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun u => (hH u).differentiableAt) (fun u => (hH u).deriv) t 0
  have h0 : G 0 = φ (y, h) := by
    rw [hGdef]
    simp only
    rw [mul_expGL_zero]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, h0] at hc
  calc G t = Complex.exp (μ * t) * (Complex.exp (-μ * t) * G t) := by
        rw [← mul_assoc, ← Complex.exp_add, show μ * (t : ℂ) + -μ * t = 0 by ring, Complex.exp_zero,
          one_mul]
    _ = _ := by rw [hc]

theorem gl1_decomp (y : GL (Fin 1) ℝ) : ∃ s : GL (Fin 1) ℝ, (s = 1 ∨ s = -1) ∧
    ∃ t : ℝ, y = s * expGL (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  set a := (y : Matrix (Fin 1) (Fin 1) ℝ) 0 0 with ha_def
  have ha : a ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).mp y.isUnit
    rw [Matrix.det_unique] at this
    exact this.ne_zero
  have key : ∀ s : GL (Fin 1) ℝ, (s : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * |a| = a →
      y = s * expGL (Real.log |a| • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun s hs => by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_one, expGL_smul_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Real.exp_log (abs_pos.mpr ha)]
    exact hs.symm
  rcases ha.lt_or_gt with h | h
  · refine ⟨-1, Or.inr rfl, _, key _ ?_⟩
    rw [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, abs_of_neg h]
    ring
  · refine ⟨1, Or.inl rfl, _, key _ ?_⟩
    rw [Units.val_one, Matrix.one_apply_eq, abs_of_pos h, one_mul]

theorem eq_zero_of_eigen {U : Subgroup (GL (Fin 1) FiniteAdeles)}
    {T : Finset (GL (Fin 1) FiniteAdeles)} (hT : ∀ k ∈ Kf 1, ∃ c ∈ T, c⁻¹ * k ∈ U) {φ : Fn 1}
    (hφ : IsAutomorphicForm φ) (hU : ∀ u ∈ U, rightFinite u φ = φ) {μ : ℂ}
    (he : lieDeriv 1 φ = μ • φ) (h0 : ∀ c ∈ T, φ (1, c) = 0 ∧ φ (-1, c) = 0) : φ = 0 := by
  funext ⟨x, h⟩
  obtain ⟨γ, k, hk, rfl⟩ := strong_approximation (n := 1) h
  obtain ⟨c, hc, hu⟩ := hT k hk
  have e1 : φ (x, ratGL 1 γ * k) = φ (x, ratGL 1 γ * c) := by
    have := congrFun (hU _ hu) (x, ratGL 1 γ * c)
    simp only [rightFinite] at this
    rw [← this, mul_assoc, mul_inv_cancel_left]
  have e2 : φ (x, ratGL 1 γ * c) =
      φ (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ⁻¹ * x, c) := by
    rw [← hφ.rational γ (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ⁻¹ * x, c)]
    congr 1
    refine Prod.ext ?_ rfl
    show x = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ *
      (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ⁻¹ * x)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  obtain ⟨s, hs, t, ht⟩ := gl1_decomp (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ⁻¹ * x)
  rw [Pi.zero_apply, e1, e2, ht, eigen_along hφ.realSmooth he]
  rcases hs with rfl | rfl
  · rw [(h0 c hc).1, mul_zero]
  · rw [(h0 c hc).2, mul_zero]

theorem hcFinite_one : HCFinite 1 := by
  intro V hA _ hL U hU P₁ P₂ Q hP₁ _ _ S hSV hlev
  have hs : ∀ φ ∈ V, LieSmooth φ := fun φ hφ => (hA φ hφ).realSmooth.lieSmooth
  have hD := vLin_casimir hs hL 1
  let V' : Submodule ℂ (Fn 1) := invSub U ⊓ V
  let Dv : Module.End ℂ V' :=
    { toFun := fun φ => ⟨casimir 1 (φ : Fn 1), fun u hu => by
          rw [← finComm_casimir u 1 (φ : Fn 1), φ.2.1 u hu], hD.mem _ φ.2.2⟩
      map_add' := fun φ ψ => Subtype.ext (hD.add _ φ.2.2 _ ψ.2.2)
      map_smul' := fun c φ => Subtype.ext (hD.smul c _ φ.2.2) }
  have hpow : ∀ (φ : V') (i : ℕ), (((Dv ^ i) φ : V') : Fn 1) = (casimir 1)^[i] (φ : Fn 1) := by
    intro φ i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  have hpoly : ∀ (P : ℂ[X]) (φ : V'),
      polyAct P (casimir 1) (φ : Fn 1) = ((aeval Dv P φ : V') : Fn 1) := by
    intro P φ
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum, LinearMap.sum_apply, Submodule.coe_sum]
    unfold polyAct Polynomial.sum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, Module.algebraMap_end_apply, Submodule.coe_smul, hpow]
  obtain ⟨T, hT⟩ := exists_finite_cover U hU
  let L : V' →ₗ[ℂ] (T × Bool → ℂ) :=
    { toFun := fun φ j => (φ : Fn 1) (cond j.2 1 (-1), j.1.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heig : ∀ μ : ℂ,
      FiniteDimensional ℂ (LinearMap.ker (Dv - algebraMap ℂ (Module.End ℂ V') μ)) := by
    intro μ
    rw [← Submodule.fg_iff_finiteDimensional]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker L (IsNoetherian.noetherian _) ?_
    have hbot : LinearMap.ker (Dv - algebraMap ℂ (Module.End ℂ V') μ) ⊓ LinearMap.ker L = ⊥ := by
      refine eq_bot_iff.mpr fun φ hφ => ?_
      obtain ⟨h1, h2⟩ := hφ
      replace h1 : (Dv - algebraMap ℂ (Module.End ℂ V') μ) φ = 0 := h1
      replace h2 : L φ = 0 := h2
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at h1
      have he : lieDeriv 1 (φ : Fn 1) = μ • (φ : Fn 1) := by
        rw [← casimir_one_eq]
        exact congrArg Subtype.val h1
      have := eq_zero_of_eigen hT (hA _ φ.2.2) φ.2.1 he fun c hc =>
        ⟨congrFun h2 (⟨c, hc⟩, true), congrFun h2 (⟨c, hc⟩, false)⟩
      exact (Submodule.mem_bot ℂ).mpr (Subtype.ext this)
    rw [hbot]
    exact Submodule.fg_bot
  have hker := fd_ker_aeval Dv heig hP₁
  have hle : S ≤ (LinearMap.ker (aeval Dv P₁)).map V'.subtype := fun φ hφ => by
    have hφV' : φ ∈ V' := ⟨(hlev φ hφ).1, hSV hφ⟩
    refine ⟨⟨φ, hφV'⟩, ?_, rfl⟩
    show aeval Dv P₁ ⟨φ, hφV'⟩ = 0
    exact Subtype.ext (by rw [← hpoly]; exact (hlev φ hφ).2.1)
  exact Submodule.finiteDimensional_of_le hle

end Selberg.Automorphic.Reduce
