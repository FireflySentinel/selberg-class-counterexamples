module

public import SelbergOrthogonality.Automorphic.Eisenstein.Theta

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Asymptotics

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def charE (b : Fin n → ℝ) (m : Fin n → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (dotR (intVec m) b : ℂ))

lemma norm_charE (b : Fin n → ℝ) (m : Fin n → ℤ) : ‖charE b m‖ = 1 := by
  unfold charE
  rw [show 2 * Real.pi * I * (dotR (intVec m) b : ℂ) =
    ((2 * Real.pi * dotR (intVec m) b : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma charE_zero (b : Fin n → ℝ) : charE b 0 = 1 := by
  simp [charE, dotR, intVec]

lemma dotR_inv_smul_smul (x y : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    dotR (t⁻¹ • x) (t • y) = dotR x y := by
  unfold dotR
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

lemma fourierR_comp_inv_smul (F : (Fin n → ℝ) → ℂ) {t : ℝ} (ht : 0 < t) (y : Fin n → ℝ) :
    fourierR (fun x => F (t⁻¹ • x)) y = ((t : ℂ) ^ n) * fourierR F (t • y) := by
  unfold fourierR
  have h : (fun x : Fin n → ℝ => F (t⁻¹ • x) * exp (-(2 * Real.pi * I * (dotR x y : ℂ)))) =
      fun x => (fun u : Fin n → ℝ => F u * exp (-(2 * Real.pi * I * (dotR u (t • y) : ℂ))))
        (t⁻¹ • x) := by
    funext x
    simp only [dotR_inv_smul_smul x y ht.ne']
  rw [h]
  have key := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Fin n → ℝ))
    (fun u : Fin n → ℝ => F u * exp (-(2 * Real.pi * I * (dotR u (t • y) : ℂ)))) ht.le
  rw [Module.finrank_fin_fun, Complex.real_smul] at key
  refine key.trans ?_
  push_cast
  rfl

lemma IsRapid.weight_bound_inv_smul {F : (Fin n → ℝ) → ℂ} (hF : IsRapid F) {t : ℝ} (ht : 0 < t) :
    ∃ C, ∀ x, ‖F (t⁻¹ • x)‖ ≤ C * weight x := by
  obtain ⟨C, hC0, hC⟩ := hF.weight_bound
  refine ⟨C * ((max 1 t) ^ 2) ^ n, fun x => ?_⟩
  have hw : weight (t⁻¹ • x) ≤ ((max 1 t) ^ 2) ^ n * weight x := by
    apply weight_le_of
    intro j
    have := one_add_abs_le_scale (inv_pos.2 ht) (x j)
    rw [inv_inv] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  calc ‖F (t⁻¹ • x)‖ ≤ C * weight (t⁻¹ • x) := hC _
    _ ≤ C * (((max 1 t) ^ 2) ^ n * weight x) := mul_le_mul_of_nonneg_left hw hC0
    _ = C * ((max 1 t) ^ 2) ^ n * weight x := by ring

lemma theta_feq {F : (Fin n → ℝ) → ℂ} (hFc : Continuous F) (hF : IsRapid F)
    (hG : IsRapid (fourierR F)) (b : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    theta F 1 b (1 / t) = ((t : ℂ) ^ n) * theta (fourierR F) (charE b) 0 t := by
  have hsum : Summable fun m : Fin n → ℤ => fourierR (fun x => F (t⁻¹ • x)) (intVec m) := by
    have := (summable_theta_term hG (c := 1) (fun _ => by simp) 0 ht).mul_left ((t : ℂ) ^ n)
    refine this.congr fun m => ?_
    rw [fourierR_comp_inv_smul F ht, add_zero, Pi.one_apply, one_mul]
  have hP := poisson (f := fun x => F (t⁻¹ • x)) (hFc.comp (continuous_const_smul _))
    (hF.weight_bound_inv_smul ht) hsum b
  calc theta F 1 b (1 / t) = ∑' m : Fin n → ℤ, F (t⁻¹ • (b + intVec m)) := by
        unfold theta
        congr 1 with m
        rw [Pi.one_apply, one_mul, one_div, add_comm]
    _ = ∑' m : Fin n → ℤ, fourierR (fun x => F (t⁻¹ • x)) (intVec m) *
          exp (2 * Real.pi * I * (dotR (intVec m) b : ℂ)) := hP.tsum_eq.symm
    _ = ∑' m : Fin n → ℤ, (t : ℂ) ^ n * (charE b m * fourierR F (t • (intVec m + 0))) := by
        congr 1 with m
        rw [fourierR_comp_inv_smul F ht, add_zero, charE]
        ring
    _ = ((t : ℂ) ^ n) * theta (fourierR F) (charE b) 0 t := by
        rw [tsum_mul_left]
        rfl

lemma intVec_zero : intVec (0 : Fin n → ℤ) = 0 := by
  funext j; simp [intVec]

lemma thetaConst_dual (G : (Fin n → ℝ) → ℂ) (b : Fin n → ℝ) :
    thetaConst G (charE b) 0 = G 0 := by
  unfold thetaConst
  rw [tsum_eq_single 0]
  · simp [intVec_zero, charE_zero]
  · intro m hm
    have : intVec m + 0 ≠ 0 := by
      rw [add_zero]
      intro h
      exact hm (intVec_injective (h.trans intVec_zero.symm))
    rw [ite_eq_right this]

open Classical in
lemma thetaConst_one_eq (F : (Fin n → ℝ) → ℂ) (b : Fin n → ℝ) :
    thetaConst F 1 b = if ∃ m : Fin n → ℤ, intVec m + b = 0 then F 0 else 0 := by
  unfold thetaConst
  split_ifs with h
  · obtain ⟨m₀, hm₀⟩ := h
    rw [tsum_eq_single m₀]
    · simp [hm₀]
    · intro m hm
      have : intVec m + b ≠ 0 := by
        intro h'
        exact hm (intVec_injective (add_right_cancel (h'.trans hm₀.symm)))
      simp [this]
  · simp only [not_exists] at h
    simp [h]

structure ThetaData (n : ℕ) where
  F : (Fin n → ℝ) → ℂ
  b : Fin n → ℝ
  cont : Continuous F
  rapid : IsRapid F
  contDual : Continuous (fourierR F)
  rapidDual : IsRapid (fourierR F)

def ThetaData.pair (D : ThetaData n) (hn : 0 < n) : WeakFEPair ℂ where
  f := theta D.F 1 D.b
  g := theta (fourierR D.F) (charE D.b) 0
  k := n
  ε := 1
  f₀ := thetaConst D.F 1 D.b
  g₀ := thetaConst (fourierR D.F) (charE D.b) 0
  hf_int := (continuousOn_theta D.cont D.rapid (fun _ => by simp) D.b).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (continuousOn_theta D.contDual D.rapidDual (fun m => (norm_charE D.b m).le)
    0).locallyIntegrableOn measurableSet_Ioi
  hk := by exact_mod_cast hn
  hε := one_ne_zero
  h_feq := fun x hx => by
    rw [theta_feq D.cont D.rapid D.rapidDual D.b hx, Real.rpow_natCast, one_mul, smul_eq_mul]
    push_cast
    rfl
  hf_top := theta_decay D.rapid (fun _ => by simp) D.b
  hg_top := theta_decay D.rapidDual (fun m => (norm_charE D.b m).le) 0

lemma ThetaData.pair_g₀ (D : ThetaData n) (hn : 0 < n) : (D.pair hn).g₀ = fourierR D.F 0 :=
  thetaConst_dual _ _

end Selberg.Automorphic.Eisenstein
