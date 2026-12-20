module

public import SelbergOrthogonality.Automorphic.Eisenstein.Growth

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped SchwartzMap Matrix FourierTransform
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def congrSet (n L : ℕ) : Set (GL (Fin n) FiniteAdeles) :=
  {u | ∀ i j, algebraMap ℚ FiniteAdeles (L : ℚ)⁻¹ *
      ((u : Matrix (Fin n) (Fin n) FiniteAdeles) i j - (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j)
        ∈ intAdeles ∧
    algebraMap ℚ FiniteAdeles (L : ℚ)⁻¹ *
      (((u⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j -
        (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j) ∈ intAdeles}

lemma isOpen_congrSet (L : ℕ) : IsOpen (congrSet n L) := by
  have hS : IsOpen {y : FiniteAdeles | algebraMap ℚ FiniteAdeles (L : ℚ)⁻¹ * y ∈ intAdeles} :=
    isOpen_intAdeles.preimage (continuous_const.mul continuous_id)
  have e : congrSet n L = ⋂ i, ⋂ j,
      ((fun u : GL (Fin n) FiniteAdeles => (u : Matrix (Fin n) (Fin n) FiniteAdeles) i j -
          (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j) ⁻¹'
        {y | algebraMap ℚ FiniteAdeles (L : ℚ)⁻¹ * y ∈ intAdeles} ∩
      (fun u : GL (Fin n) FiniteAdeles =>
          ((u⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j -
            (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j) ⁻¹'
        {y | algebraMap ℚ FiniteAdeles (L : ℚ)⁻¹ * y ∈ intAdeles}) := by
    ext u
    simp only [congrSet, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine IsOpen.inter (hS.preimage ?_) (hS.preimage ?_)
  · exact (Units.continuous_val.matrix_elem i j).sub continuous_const
  · exact (Units.continuous_coe_inv.matrix_elem i j).sub continuous_const

lemma one_mem_congrSet (L : ℕ) : (1 : GL (Fin n) FiniteAdeles) ∈ congrSet n L := by
  intro i j
  simp only [inv_one, Units.val_one, sub_self, mul_zero]
  exact ⟨zero_mem _, zero_mem _⟩

lemma inv_mem_congrSet {L : ℕ} {u : GL (Fin n) FiniteAdeles} (hu : u ∈ congrSet n L) :
    u⁻¹ ∈ congrSet n L := by
  intro i j
  rw [inv_inv]
  exact ⟨(hu i j).2, (hu i j).1⟩

lemma FinSB.vecMul_congr_of_ne (Φf : FinSB n) {u : GL (Fin n) FiniteAdeles}
    (hu : u ∈ congrSet n (Φf.N * Φf.M)) {x : Fin n → FiniteAdeles} (hx : Φf.Φ x ≠ 0) :
    Φf.Φ (Matrix.vecMul x (u : Matrix (Fin n) (Fin n) FiniteAdeles)) = Φf.Φ x := by
  have hM := Φf.support x hx
  set a := algebraMap ℚ FiniteAdeles
  set y : Fin n → FiniteAdeles := fun j => ∑ i, ((Φf.M : FiniteAdeles) * x i) *
    (a ((Φf.N * Φf.M : ℕ) : ℚ)⁻¹ * ((u : Matrix (Fin n) (Fin n) FiniteAdeles) i j -
      (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j))
  have hy : IsIntVec y := fun j => sum_mem fun i _ => mul_mem (by
    have := hM i
    simpa [Pi.smul_apply, smul_eq_mul] using this) (hu i j).1
  have hNM0 : ((Φf.N * Φf.M : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos Φf.N_pos Φf.M_pos).ne'
  have hNM : (Φf.N : FiniteAdeles) * Φf.M * a ((Φf.N * Φf.M : ℕ) : ℚ)⁻¹ = 1 := by
    rw [← map_natCast a Φf.N, ← map_natCast a Φf.M, ← map_mul, ← map_mul]
    rw [show ((Φf.N : ℚ) * Φf.M * ((Φf.N * Φf.M : ℕ) : ℚ)⁻¹) = 1 by
      push_cast at hNM0 ⊢; exact mul_inv_cancel₀ hNM0]
    exact map_one a
  have hdec : Matrix.vecMul x (u : Matrix (Fin n) (Fin n) FiniteAdeles) =
      x + (Φf.N : FiniteAdeles) • y := by
    have e1 : (u : Matrix (Fin n) (Fin n) FiniteAdeles) =
        1 + ((u : Matrix (Fin n) (Fin n) FiniteAdeles) - 1) := by abel
    rw [e1, Matrix.vecMul_add, Matrix.vecMul_one]
    congr 1
    funext j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, y,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(x i * ((u : Matrix (Fin n) (Fin n) FiniteAdeles) i j -
      (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j))) * hNM
  rw [hdec, Φf.periodic x y hy]

lemma FinSB.vecMul_congr (Φf : FinSB n) {u : GL (Fin n) FiniteAdeles}
    (hu : u ∈ congrSet n (Φf.N * Φf.M)) (x : Fin n → FiniteAdeles) :
    Φf.Φ (Matrix.vecMul x (u : Matrix (Fin n) (Fin n) FiniteAdeles)) = Φf.Φ x := by
  by_cases hx : Φf.Φ x = 0
  · by_contra hne
    have h1 := Φf.vecMul_congr_of_ne (inv_mem_congrSet hu) (Ne.symm (hx ▸ Ne.symm hne))
    have h2 : Matrix.vecMul (Matrix.vecMul x (u : Matrix (Fin n) (Fin n) FiniteAdeles))
        ((u⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) = x := by
      rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.vecMul_one]
    rw [h2, hx] at h1
    exact hne (hx ▸ h1.symm)
  · exact Φf.vecMul_congr_of_ne hu hx

lemma thetaA_congr (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n) {u : GL (Fin n) FiniteAdeles}
    (hu : u ∈ congrSet n (Φf.N * Φf.M)) (t : ℝ) :
    thetaA Φ Φf (g.1, g.2 * u) t = thetaA Φ Φf g t := by
  unfold thetaA
  congr 1 with ξ
  simp only [finPart, Units.val_mul, ← Matrix.vecMul_vecMul, Φf.vecMul_congr hu]

lemma eisenstein_congr (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (g : AdelicGL n)
    {u : GL (Fin n) FiniteAdeles} (hu : u ∈ congrSet n (Φf.N * Φf.M)) :
    eisenstein Φ Φf (g.1, g.2 * u) = eisenstein Φ Φf g ∧
      eisResidue Φ Φf (g.1, g.2 * u) = eisResidue Φ Φf g := by
  by_cases hn : 0 < n
  · obtain ⟨hk, hf, hf₀⟩ := chosenPair_spec hn Φ Φf g
    obtain ⟨h1, h2⟩ := eisenstein_eq_pair hn Φ Φf (g.1, g.2 * u) (chosenPair hn Φ Φf g) hk
      (fun t ht => (hf t ht).trans (thetaA_congr Φ Φf g hu t).symm) hf₀
    refine ⟨h1.trans (funext fun s => ?_), h2.trans ?_⟩
    · simp only [eisenstein, dite_eq_left hn]
    · simp only [eisResidue, dite_eq_left hn]
  · refine ⟨funext fun s => ?_, ?_⟩
    · simp only [eisenstein, dite_eq_right hn]
    · simp only [eisResidue, dite_eq_right hn]

lemma continuous_of_invariant (F : AdelicGL n → ℂ) (L : ℕ)
    (hleft : ∀ γ g, F (rationalPoint γ * g) = F g)
    (hright : ∀ g, ∀ u ∈ congrSet n L, F (g.1, g.2 * u) = F g)
    (hcont : ∀ k ∈ Kf n, Continuous fun h => F (h, k)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨γ, k₀, hk₀, hg₀⟩ := strong_approximation x₀.2
  set Ψ : AdelicGL n → ℂ := fun x =>
    F (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ⁻¹ * x.1, k₀)
  have hΨ : Continuous Ψ := (hcont k₀ hk₀).comp (continuous_const.mul continuous_fst)
  have hnhds : {x : AdelicGL n | x₀.2⁻¹ * x.2 ∈ congrSet n L} ∈ 𝓝 x₀ := by
    refine ((isOpen_congrSet L).preimage
      (continuous_const.mul continuous_snd)).mem_nhds ?_
    show x₀.2⁻¹ * x₀.2 ∈ congrSet n L
    rw [inv_mul_cancel]
    exact one_mem_congrSet L
  refine (hΨ.continuousAt).congr ?_
  filter_upwards [hnhds] with x hx
  have e1 : (x.1, x₀.2 * (x₀.2⁻¹ * x.2)) = x := by
    rw [mul_inv_cancel_left]
  have e2 := hright (x.1, x₀.2) _ hx
  simp only at e2
  rw [e1] at e2
  rw [e2, ← hleft γ⁻¹ (x.1, x₀.2)]
  have e3 : rationalPoint γ⁻¹ * (x.1, x₀.2) =
      (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ⁻¹ * x.1, k₀) := by
    refine Prod.ext rfl ?_
    exact rationalPoint_inv_mul_snd γ (x.1, x₀.2) hg₀
  rw [e3]

lemma term_le_general {G : (Fin n → ℝ) → ℂ} {C : ℝ} {R : ℕ} (hR : 2 * n ≤ R)
    (hC : ∀ y, ‖G y‖ ≤ C * ((1 + ‖y‖) ^ R)⁻¹) (A : Matrix (Fin n) (Fin n) ℝ) {L : ℝ}
    (hA : ∀ x, ‖x‖ ≤ L * ‖Matrix.vecMul x A‖) (b : Fin n → ℝ) (hb : ‖b‖ ≤ 1) {t : ℝ}
    (ht : 0 < t) (m : Fin n → ℤ) :
    ‖G (Matrix.vecMul (t • (intVec m + b)) A)‖ ≤
      C * (2 * max 1 (L / t)) ^ R * weight (intVec m) := by
  have hC0 := C_nonneg hC
  set u := ‖intVec m + b‖
  set x := t • (intVec m + b)
  set μ := max 1 (L / t)
  have hμ1 : 1 ≤ μ := le_max_left _ _
  have hμ2 : L / t ≤ μ := le_max_right _ _
  have hμ0 : 0 < μ := by linarith
  have hx : ‖x‖ = t * u := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hxA : t * u ≤ L * ‖Matrix.vecMul x A‖ := hx ▸ hA x
  have hu0 : 0 ≤ u := norm_nonneg _
  have hmu : ‖intVec m‖ ≤ u + 1 := by
    calc ‖intVec m‖ = ‖(intVec m + b) - b‖ := by rw [add_sub_cancel_right]
      _ ≤ u + ‖b‖ := norm_sub_le _ _
      _ ≤ u + 1 := by linarith
  have hkey : u ≤ μ * ‖Matrix.vecMul x A‖ := by
    have h1 : u ≤ (L / t) * ‖Matrix.vecMul x A‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hμ2 (norm_nonneg _))
  set q := (1 + ‖intVec m‖) / (2 * μ)
  have hm1 : 0 < 1 + ‖intVec m‖ := by positivity
  have hq0 : 0 < q := by positivity
  have hq : q ≤ 1 + ‖Matrix.vecMul x A‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (Matrix.vecMul x A)]
  have hpow : ((1 + ‖Matrix.vecMul x A‖) ^ R)⁻¹ ≤ (q ^ R)⁻¹ :=
    inv_anti₀ (pow_pos hq0 R) (pow_le_pow_left₀ hq0.le hq R)
  have hw : ((1 + ‖intVec m‖) ^ R)⁻¹ ≤ weight (intVec m) := by
    refine le_trans ?_ (inv_pow_le_weight (intVec m))
    exact inv_anti₀ (pow_pos hm1 _) (pow_le_pow_right₀ (by linarith [norm_nonneg (intVec m)]) hR)
  have hqe : (q ^ R)⁻¹ = (2 * μ) ^ R * ((1 + ‖intVec m‖) ^ R)⁻¹ := by
    simp only [q]
    rw [div_pow]
    field_simp
  calc ‖G (Matrix.vecMul x A)‖ ≤ C * ((1 + ‖Matrix.vecMul x A‖) ^ R)⁻¹ := hC _
    _ ≤ C * (q ^ R)⁻¹ := mul_le_mul_of_nonneg_left hpow hC0
    _ = C * (2 * μ) ^ R * ((1 + ‖intVec m‖) ^ R)⁻¹ := by rw [hqe]; ring
    _ ≤ C * (2 * μ) ^ R * weight (intVec m) := mul_le_mul_of_nonneg_left hw (by positivity)

lemma continuousAt_theta_matrix (Φ : 𝓢(Euc n, ℂ)) {c : ℝ} (hc : 0 < c) (b : Fin n → ℝ)
    (hb : ‖b‖ ≤ 1) {t : ℝ} (ht : 0 < t) (h₀ : GL (Fin n) ℝ) :
    ContinuousAt (fun h : GL (Fin n) ℝ => theta (fun x => ofEuc Φ
      (Matrix.vecMul x (c • (h : Matrix (Fin n) (Fin n) ℝ)))) 1 b t) h₀ := by
  obtain ⟨C, hC⟩ := isRapid_ofEuc Φ (2 * n)
  have hC0 := C_nonneg hC
  set V := {h : GL (Fin n) ℝ | realHeight h < realHeight h₀ + 1}
  have hV : IsOpen V := isOpen_lt continuous_realHeight continuous_const
  have hh₀ : h₀ ∈ V := by simp only [V, mem_ofPred_eq]; linarith
  set L₀ := 1 + c⁻¹ * (realHeight h₀ + 1)
  have hL₀ : 0 < L₀ := by
    have := one_le_realHeight h₀
    positivity
  refine (continuousOn_tsum (u := fun m => C * (2 * max 1 (L₀ / t)) ^ (2 * n) *
    weight (intVec m)) (fun m => ?_) ((summable_weight_int (n := n)).mul_left _)
    (fun m h hh => ?_)).continuousAt (hV.mem_nhds hh₀)
  · refine Continuous.continuousOn ?_
    refine continuous_const.mul ?_
    refine (continuous_ofEuc Φ).comp ?_
    exact continuous_const.matrix_vecMul (Units.continuous_val.const_smul c)
  · have hAB : (c • (h : Matrix (Fin n) (Fin n) ℝ)) *
        (c⁻¹ • ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        mul_inv_GL]
    have h1 := term_le_general le_rfl hC (c • (h : Matrix (Fin n) (Fin n) ℝ))
      (norm_le_of_mul_eq_one _ _ hAB) b hb ht m
    rw [Pi.one_apply, one_mul]
    refine h1.trans ?_
    have hLL : 1 + absSum (c⁻¹ • ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ≤ L₀ := by
      rw [absSum_smul, abs_inv, abs_of_pos hc]
      have hm : absSum ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ realHeight h₀ + 1 := by
        have : absSum ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ realHeight h := by
          rw [realHeight_eq]; linarith [absSum_nonneg (h : Matrix (Fin n) (Fin n) ℝ)]
        exact this.trans (le_of_lt hh)
      simp only [L₀]
      gcongr
    have hmax : max 1 ((1 + absSum (c⁻¹ • ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) / t)
        ≤ max 1 (L₀ / t) := max_le_max le_rfl (div_le_div_of_nonneg_right hLL ht.le)
    have hw := (weight_pos (intVec m)).le
    gcongr

lemma _root_.WeakFEPair.f_modif_of_mem_Ioo (P : WeakFEPair ℂ) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) : P.f_modif t = P.f t - (P.ε * ((t ^ (-P.k) : ℝ) : ℂ)) • P.g₀ := by
  have h1 : t ∉ Ioi (1 : ℝ) := fun h => by linarith [mem_Ioi.1 h]
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem h1,
    indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht0, ht1⟩), zero_add]

lemma integrableOn_bound {a σ' k C₁ C₂ : ℝ} (h1 : σ' < a) (h2 : k - σ' < a) :
    IntegrableOn (fun t => (Ioi 1).indicator (fun t => C₁ * t ^ (σ' - a - 1)) t +
      (Ioo 0 1).indicator (fun t => C₂ * t ^ (σ' - k + a - 1)) t) (Ioi 0) := by
  have hi1 : IntegrableOn (fun t : ℝ => C₁ * t ^ (σ' - a - 1)) (Ioi 1) :=
    (integrableOn_Ioi_one_rpow (by linarith)).const_mul _
  have hi2 : IntegrableOn (fun t : ℝ => C₂ * t ^ (σ' - k + a - 1)) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow (by linarith)).const_mul _
  exact Integrable.add (hi1.integrable_indicator measurableSet_Ioi).integrableOn
    (hi2.integrable_indicator measurableSet_Ioo).integrableOn

lemma firstCountableTopology_GL : FirstCountableTopology (GL (Fin n) ℝ) := by
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    (inferInstance : FirstCountableTopology (Fin n → Fin n → ℝ))
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
  exact Units.isInducing_embedProduct.firstCountableTopology

section Fst

variable (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) {k : GL (Fin n) FiniteAdeles}
  (hk : k ∈ Kf n)

include hn hk in
lemma continuousAt_pair_f {t : ℝ} (ht : 0 < t) (h₀ : GL (Fin n) ℝ) :
    ContinuousAt (fun h => ((Setup.ofKf Φf (h, k) hk).pair Φ hn).f t) h₀ := by
  have hc : (0 : ℝ) < ((Φf.N * 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos Φf.N_pos one_pos
  show ContinuousAt (fun h : GL (Fin n) ℝ => ∑ r : Fin n → Fin (Setup.ofKf Φf (h₀, k) hk).K,
    (Setup.ofKf Φf (h₀, k) hk).coeff r * theta (fun x => ofEuc Φ (Matrix.vecMul x
      (((Φf.N * 1 : ℕ) : ℝ) • (h : Matrix (Fin n) (Fin n) ℝ)))) 1
      ((Setup.ofKf Φf (h₀, k) hk).shift r) t) h₀
  exact tendsto_finsetSum _ fun r _ => continuousAt_const.mul
    (continuousAt_theta_matrix Φ hc _ ((Setup.ofKf Φf (h₀, k) hk).shift_norm_le r) ht h₀)

lemma continuousAt_inv_abs_det (h₀ : GL (Fin n) ℝ) :
    ContinuousAt (fun h : GL (Fin n) ℝ =>
      ((|(h : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ)) h₀ :=
  Complex.continuous_ofReal.continuousAt.comp
    ((Units.continuous_val.matrix_det.abs.continuousAt).inv₀
      (abs_ne_zero.2 (det_GL_ne_zero h₀)))

include hn hk in
lemma continuousAt_pair_g₀ (h₀ : GL (Fin n) ℝ) :
    ContinuousAt (fun h => ((Setup.ofKf Φf (h, k) hk).pair Φ hn).g₀) h₀ := by
  have e : (fun h => ((Setup.ofKf Φf (h, k) hk).pair Φ hn).g₀) = fun h : GL (Fin n) ℝ =>
      (∑ r, (Setup.ofKf Φf (h₀, k) hk).coeff r) *
        (((|(h : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ) *
          (((Setup.ofKf Φf (h₀, k) hk).c₀ : ℂ) ^ n)⁻¹ * ∫ v, Φ v) := by
    funext h
    rw [Setup.pair_g₀, Setup.integral_schwartz]
    rfl
  rw [e]
  exact continuousAt_const.mul
    (((continuousAt_inv_abs_det h₀).mul continuousAt_const).mul continuousAt_const)

include hn hk in
theorem continuousAt_eisenstein₀_fst (s : ℂ) (h₀ : GL (Fin n) ℝ) :
    ContinuousAt (fun h => eisenstein₀ Φ Φf (h, k) s) h₀ := by
  set P : GL (Fin n) ℝ → WeakFEPair ℂ := fun h => (Setup.ofKf Φf (h, k) hk).pair Φ hn
  have hE : (fun h => eisenstein₀ Φ Φf (h, k) s) =
      fun h => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℂ) * s - 1) • (P h).f_modif t := by
    funext h
    exact eisenstein₀_eq_pair hn Φ Φf (h, k) (P h) ((Setup.ofKf Φf (h, k) hk).pair_k Φ hn)
      (fun _ ht => (Setup.ofKf Φf (h, k) hk).pair_f Φ hn ht)
      ((Setup.ofKf Φf (h, k) hk).pair_f₀ Φ hn) s
  rw [hE]
  have := firstCountableTopology_GL (n := n)
  set w : ℂ := (n : ℂ) * s
  set a : ℝ := |w.re| + n + 1
  obtain ⟨C, A, hC0, hb⟩ := tail_bounds hn Φ Φf a
  set H₀ := realHeight h₀ + 1
  have hH₀ : 0 ≤ H₀ := by linarith [one_le_realHeight h₀]
  set C' := C * H₀ ^ A
  have hC'0 : 0 ≤ C' := by positivity
  have hV : {h : GL (Fin n) ℝ | realHeight h < H₀} ∈ 𝓝 h₀ :=
    (isOpen_lt continuous_realHeight continuous_const).mem_nhds
      (by simp only [mem_ofPred_eq, H₀]; linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : w.re < a := by have := le_abs_self w.re; linarith
  have h2 : (n : ℝ) - w.re < a := by have := neg_abs_le w.re; linarith
  refine continuousAt_of_dominated (bound := fun t =>
    (Ioi 1).indicator (fun t => C' * t ^ (w.re - a - 1)) t +
      (Ioo 0 1).indicator (fun t => C' * t ^ (w.re - n + a - 1)) t) ?_ ?_
    (integrableOn_bound h1 h2) ?_
  · refine Eventually.of_forall fun h => ?_
    exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
      (continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht))).continuousWithinAt)
        measurableSet_Ioi).smul (P h).hf_modif_int.aestronglyMeasurable
  · filter_upwards [hV] with h hh
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have hHA : C * realHeight h ^ A ≤ C' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [one_le_realHeight h]) hh.le A) hC0
    have hf : ∀ t, 1 < t → ‖(P h).f t - (P h).f₀‖ ≤ C' * t ^ (-a) := fun t ht' =>
      (hb h k hk t ht').1.trans
        (mul_le_mul_of_nonneg_right hHA (Real.rpow_nonneg (by linarith) _))
    have hg : ∀ t, 1 < t → ‖(P h).g t - (P h).g₀‖ ≤ C' * t ^ (-a) := fun t ht' =>
      (hb h k hk t ht').2.trans
        (mul_le_mul_of_nonneg_right hHA (Real.rpow_nonneg (by linarith) _))
    have := (P h).norm_integrand_le w hf hg ht
    rw [show ‖(P h).ε‖ = 1 by rw [show (P h).ε = 1 from rfl, norm_one], one_mul,
      show (P h).k = n from rfl] at this
    exact this
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    suffices hc : ContinuousAt (fun h => (P h).f_modif t) h₀ from
      (continuousAt_const (y := (t : ℂ) ^ (w - 1))).smul hc
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have e : (fun h => (P h).f_modif t) = fun h =>
          (P h).f t - ((1 : ℂ) * ((t ^ (-(n : ℝ)) : ℝ) : ℂ)) • (P h).g₀ :=
        funext fun h => (P h).f_modif_of_mem_Ioo ht ht1
      rw [e]
      exact (continuousAt_pair_f hn Φ Φf hk ht h₀).sub
        ((continuousAt_const (y := (1 : ℂ) * ((t ^ (-(n : ℝ)) : ℝ) : ℂ))).smul
          (continuousAt_pair_g₀ hn Φ Φf hk h₀))
    · have e : (fun h => (P h).f_modif 1) = fun _ => 0 := funext fun h => (P h).f_modif_one
      rw [e]
      exact continuousAt_const
    · have e : (fun h => (P h).f_modif t) = fun h => (P h).f t - Φ 0 * Φf.Φ 0 :=
        funext fun h => by
          rw [(P h).f_modif_of_one_lt ht1, (Setup.ofKf Φf (h, k) hk).pair_f₀ Φ hn]
      rw [e]
      exact (continuousAt_pair_f hn Φ Φf hk ht h₀).sub continuousAt_const

include hn in
theorem continuous_eisResidue_fst :
    Continuous fun h : GL (Fin n) ℝ => eisResidue Φ Φf (h, k) := by
  have e : (fun h : GL (Fin n) ℝ => eisResidue Φ Φf (h, k)) = fun h : GL (Fin n) ℝ =>
      (∫ v, Φ v) * ((|(h : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ) * finMass Φf k / n :=
    funext fun h => eisResidue_eq hn Φ Φf (h, k)
  rw [e]
  refine continuous_iff_continuousAt.2 fun h₀ => ?_
  exact ((continuousAt_const.mul (continuousAt_inv_abs_det h₀)).mul continuousAt_const).div_const _

end Fst

theorem continuous_eisenstein₀ (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (s : ℂ) :
    Continuous fun g : AdelicGL n => eisenstein₀ Φ Φf g s := by
  refine continuous_of_invariant _ (Φf.N * Φf.M) (fun γ g => ?_) (fun g u hu => ?_)
    (fun k hk => continuous_iff_continuousAt.2 fun h₀ =>
      continuousAt_eisenstein₀_fst hn Φ Φf hk s h₀)
  · obtain ⟨h1, h2⟩ := eisenstein_rationalPoint Φ Φf γ g
    simp only [eisenstein₀, h1, h2]
  · obtain ⟨h1, h2⟩ := eisenstein_congr Φ Φf g hu
    simp only [eisenstein₀, h1, h2]

theorem continuous_eisResidue (hn : 0 < n) (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) :
    Continuous fun g : AdelicGL n => eisResidue Φ Φf g :=
  continuous_of_invariant _ (Φf.N * Φf.M) (fun γ g => (eisenstein_rationalPoint Φ Φf γ g).2)
    (fun g _ hu => (eisenstein_congr Φ Φf g hu).2)
    (fun k _ => continuous_eisResidue_fst hn Φ Φf (k := k))

end Selberg.Automorphic.Eisenstein
