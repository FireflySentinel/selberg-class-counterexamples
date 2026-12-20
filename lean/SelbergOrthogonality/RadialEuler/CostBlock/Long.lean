module

public import SelbergOrthogonality.RadialEuler.CostBlock.Gram
public import SelbergOrthogonality.ShortPrimes.MeanValue

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Finset
open scoped ComplexConjugate

namespace Selberg.RadialEuler.CostBlock

theorem spConst_nonneg : 0 ≤ spConst :=
  mul_nonneg (Real.exp_pos 2).le (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem kernel_term (L σ t : ℝ) {n : ℕ} (hn : n ≠ 0) (a : ℂ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mellinK L σ (((0 : ℝ) : ℂ) + τ * I) *
      (a * (Real.exp ((Real.log n - L) ^ 2) : ℂ) * (n : ℂ) ^ (-((t + τ : ℝ) : ℂ) * I)) =
    (Real.exp (σ * L) : ℂ) * (a * (n : ℂ) ^ (-((σ : ℂ) + t * I))) := by
  have h1 : ∀ τ : ℝ, mellinK L σ (((0 : ℝ) : ℂ) + τ * I) *
      (a * (Real.exp ((Real.log n - L) ^ 2) : ℂ) * (n : ℂ) ^ (-((t + τ : ℝ) : ℂ) * I)) =
      (a * (Real.exp ((Real.log n - L) ^ 2) : ℂ) * cexp (-((t : ℂ) * I) * (Real.log n : ℝ))) *
        (mellinK L σ (((0 : ℝ) : ℂ) + τ * I) *
          cexp (-(((0 : ℝ) : ℂ) + τ * I) * (Real.log n : ℝ))) := by
    intro τ
    rw [natCast_cpow_eq_exp hn]
    have : cexp (-((t + τ : ℝ) : ℂ) * I * (Real.log n : ℝ)) =
        cexp (-((t : ℂ) * I) * (Real.log n : ℝ)) *
          cexp (-(((0 : ℝ) : ℂ) + τ * I) * (Real.log n : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  simp_rw [h1]
  rw [integral_const_mul, mellin_gauss L σ 0 (Real.log n), natCast_cpow_eq_exp hn]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hE : (Real.exp ((Real.log n - L) ^ 2) : ℂ) * cexp (-((t : ℂ) * I) * (Real.log n : ℝ)) *
      cexp (((-(Real.log n - L) ^ 2 + σ * (L - Real.log n) : ℝ) : ℂ)) =
      (Real.exp (σ * L) : ℂ) * cexp (-((σ : ℂ) + t * I) * (Real.log n : ℝ)) := by
    simp only [Complex.ofReal_exp]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_left_comm (Real.exp (σ * L) : ℂ) a, ← hE]
  field_simp

theorem kernel_rep (L σ t : ℝ) (A : Finset ℕ) (hA : ∀ n ∈ A, n ≠ 0) (a : ℕ → ℂ) :
    (Real.exp (σ * L) : ℂ) * ∑ n ∈ A, a n * (n : ℂ) ^ (-((σ : ℂ) + t * I)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mellinK L σ (((0 : ℝ) : ℂ) + τ * I) *
        ∑ n ∈ A, a n * (Real.exp ((Real.log n - L) ^ 2) : ℂ) *
          (n : ℂ) ^ (-((t + τ : ℝ) : ℂ) * I) := by
  have hint : ∀ n ∈ A, Integrable (fun τ : ℝ => mellinK L σ (((0 : ℝ) : ℂ) + τ * I) *
      (a n * (Real.exp ((Real.log n - L) ^ 2) : ℂ) * (n : ℂ) ^ (-((t + τ : ℝ) : ℂ) * I))) := by
    intro n hn
    have hn0 : 0 < n := Nat.pos_of_ne_zero (hA n hn)
    refine ((integrable_mellinK L σ 0).norm.mul_const
      ‖a n * (Real.exp ((Real.log n - L) ^ 2) : ℂ)‖).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine ((mellinK_differentiable L σ).continuous.comp (by fun_prop)).mul
        (continuous_const.mul (Continuous.const_cpow (by fun_prop)
          (Or.inl (Nat.cast_ne_zero.mpr (hA n hn)))))
    · refine Eventually.of_forall fun τ => ?_
      rw [norm_mul, norm_mul (a n * _), norm_natCast_cpow_of_pos hn0]
      simp
  rw [mul_sum]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hint, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [kernel_term L σ t (hA n hn)]

theorem cs_single {f : ℝ → ℂ} {w : ℝ → ℝ} (hw : ∀ y, 0 < w y) (hwi : Integrable w)
    (hf : Integrable f) (hfw : Integrable (fun y => ‖f y‖ ^ 2 / w y)) :
    ‖∫ y, f y‖ ^ 2 ≤ (∫ y, ‖f y‖ ^ 2 / w y) * ∫ y, w y := by
  have := hm_duality volume ({()} : Finset Unit) f w (fun _ _ => (1 : ℂ))
    (integral_nonneg fun y => (hw y).le)
    (Eventually.of_forall fun y => ⟨(hw y).le, fun _ => hw y⟩) hfw
    (fun _ _ => by simpa using hf) (fun _ _ _ _ => by simpa using Complex.ofRealCLM.integrable_comp hwi)
    (fun _ _ => by
      rw [sum_singleton]
      simp only [map_one, mul_one]
      rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun y => (hw y).le)])
  simpa using this

theorem kernel_cs (L σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (D : ℝ → ℂ) (hD : Continuous D)
    {Bd : ℝ} (hBd : ∀ y, ‖D y‖ ≤ Bd) (t : ℝ) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, mellinK L σ (((0 : ℝ) : ℂ) + τ * I) * D (t + τ)‖ ^ 2 ≤
      Real.exp 1 * ∫ y : ℝ, Real.exp (-(1 / 4) * (y - t) ^ 2) * ‖D y‖ ^ 2 := by
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd 0)
  set f : ℝ → ℂ := fun τ => mellinK L σ (((0 : ℝ) : ℂ) + τ * I) * D (t + τ) with hf
  set w : ℝ → ℝ := fun τ => Real.exp (-(1 / 4) * τ ^ 2) with hw
  have hwpos : ∀ τ, 0 < w τ := fun τ => Real.exp_pos _
  have hK : ∀ τ : ℝ, ‖mellinK L σ (((0 : ℝ) : ℂ) + τ * I)‖ ^ 2 =
      Real.pi * Real.exp (σ ^ 2 / 2) * (w τ * w τ) := by
    intro τ
    rw [norm_mellinK, mul_pow, Real.sq_sqrt Real.pi_pos.le, sq (Real.exp _), ← Real.exp_add, hw]
    simp only
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hfw_eq : ∀ τ : ℝ, ‖f τ‖ ^ 2 / w τ =
      Real.pi * Real.exp (σ ^ 2 / 2) * (w τ * ‖D (t + τ)‖ ^ 2) := by
    intro τ
    simp only [hf]
    rw [norm_mul, mul_pow, hK]
    field_simp [(hwpos τ).ne']
  have hcont : Continuous f :=
    ((mellinK_differentiable L σ).continuous.comp (by fun_prop)).mul
      (hD.comp (continuous_const.add continuous_id))
  have hwi : Integrable w := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hgi : Integrable (fun τ => w τ * ‖D (t + τ)‖ ^ 2) := by
    refine (hwi.mul_const (Bd ^ 2)).mono' ?_ (Eventually.of_forall fun τ => ?_)
    · exact (continuous_iff_continuousAt.mpr fun _ => by
        simp only [hw]; fun_prop).aestronglyMeasurable.mul
        ((hD.comp (continuous_const.add continuous_id)).norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBd _) 2)
        (hwpos τ).le
  have hfi : Integrable f := by
    refine ((integrable_mellinK L σ 0).norm.mul_const Bd).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun τ => ?_)
    simp only [hf]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBd _) (norm_nonneg _)
  have hfwi : Integrable (fun τ => ‖f τ‖ ^ 2 / w τ) := by
    simp_rw [hfw_eq]
    exact hgi.const_mul _
  have hcs := cs_single hwpos hwi hfi hfwi
  have hI : ∫ τ, ‖f τ‖ ^ 2 / w τ = Real.pi * Real.exp (σ ^ 2 / 2) *
      ∫ y : ℝ, Real.exp (-(1 / 4) * (y - t) ^ 2) * ‖D y‖ ^ 2 := by
    simp_rw [hfw_eq]
    rw [integral_const_mul]
    congr 1
    rw [← integral_add_left_eq_self (fun y => Real.exp (-(1 / 4) * (y - t) ^ 2) * ‖D y‖ ^ 2) t]
    congr 1
    funext τ
    simp only [hw, add_sub_cancel_left]
  have hW : ∫ τ, w τ = Real.sqrt (Real.pi / (1 / 4)) := by
    simp only [hw]
    rw [integral_gaussian]
  set J := ∫ y : ℝ, Real.exp (-(1 / 4) * (y - t) ^ 2) * ‖D y‖ ^ 2 with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun y => by positivity
  rw [hI, hW] at hcs
  have hs4 : Real.sqrt (Real.pi / (1 / 4)) = 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / 4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs4] at hcs
  have hsq : Real.sqrt Real.pi ≤ 2 * Real.pi := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [Real.pi_gt_three]
  have he : Real.exp (σ ^ 2 / 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, mul_pow, hc]
  calc (1 / (2 * Real.pi)) ^ 2 * ‖∫ τ, f τ‖ ^ 2
      ≤ (1 / (2 * Real.pi)) ^ 2 * (Real.pi * Real.exp (σ ^ 2 / 2) * J * (2 * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = Real.exp (σ ^ 2 / 2) * J * (Real.sqrt Real.pi / (2 * Real.pi)) := by
        field_simp
    _ ≤ Real.exp 1 * J * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right he hJ0) ?_ (by positivity) (by positivity)
        rw [div_le_one (by positivity)]
        exact hsq
    _ = Real.exp 1 * J := mul_one _

theorem dlong : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ P : ℕ, 1 ≤ P → ∀ (a : ℕ → ℂ) (S : Finset ℤ) (σ t : ℤ → ℝ),
    (∀ j ∈ S, 0 ≤ σ j) → (∀ j ∈ S, σ j ≤ 1) → (∀ j ∈ S, |t j - j| ≤ 1 / 2) →
    ∀ B₀ : ℝ, 1 ≤ B₀ → (∀ j ∈ S, |t j| ≤ B₀) →
    ∑ j ∈ S, ‖(Real.exp (σ j * Real.log P) : ℂ) *
        ∑ n ∈ Ioc P (2 * P), a n * (n : ℂ) ^ (-((σ j : ℂ) + t j * I))‖ ^ 2 ≤
      Cl * (B₀ + P + S.card * Real.exp (-(B₀ ^ 2 / 8)) * P) *
        ∑ n ∈ Ioc P (2 * P), ‖a n‖ ^ 2 := by
  obtain ⟨Cm, hCm⟩ := Selberg.ShortPrimes.mean_value_theorem
  have hsp := spConst_nonneg
  refine ⟨Real.exp 1 * Real.exp 2 * (4 * spConst + 2 * |Cm| * spConst +
    Real.sqrt (8 * Real.pi)), by positivity, ?_⟩
  intro P hP a S σ t hσ0 hσ1 ht B₀ hB₀ htB
  set L := Real.log (P : ℝ) with hL
  set A := Finset.Ioc P (2 * P) with hA
  have hA0 : ∀ n ∈ A, n ≠ 0 := fun n hn => by
    have := (mem_Ioc.mp hn).1
    omega
  have hAcard : (A.card : ℝ) = P := by
    rw [hA, Nat.card_Ioc]
    have : 2 * P - P = P := by omega
    rw [this]
  set b : ℕ → ℂ := fun n => a n * (Real.exp ((Real.log n - L) ^ 2) : ℂ) with hb
  have hbn : ∀ n ∈ A, ‖b n‖ ^ 2 ≤ Real.exp 2 * ‖a n‖ ^ 2 := by
    intro n hn
    have hn1 := (mem_Ioc.mp hn).1
    have hn2 := (mem_Ioc.mp hn).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn1)
    have hl0 : 0 ≤ Real.log n - L := by
      have : (P : ℝ) ≤ n := by exact_mod_cast hn1.le
      linarith [Real.log_le_log hP0 this]
    have hl1 : Real.log n - L ≤ Real.log 2 := by
      rw [hL, ← Real.log_div hn0.ne' hP0.ne']
      refine Real.log_le_log (div_pos hn0 hP0) ?_
      rw [div_le_iff₀ hP0]
      have : (n : ℝ) ≤ 2 * P := by exact_mod_cast hn2
      linarith
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    simp only [hb]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq
      (Real.exp _), ← Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  have hbsum : ∑ n ∈ A, ‖b n‖ ^ 2 ≤ Real.exp 2 * ∑ n ∈ A, ‖a n‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum hbn
  set D : ℝ → ℂ := fun y => ∑ n ∈ A, b n * (n : ℂ) ^ (-(y : ℂ) * I) with hD
  set Bd : ℝ := ∑ n ∈ A, ‖b n‖ with hBd
  have hDb : ∀ y, ‖D y‖ ≤ Bd := by
    intro y
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hA0 n hn))]
    simp
  have hDc : Continuous D := by
    refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (hA0 n hn)))
  have hBd0 : 0 ≤ Bd := sum_nonneg fun _ _ => norm_nonneg _
  have hX : ∀ j ∈ S, ‖(Real.exp (σ j * L) : ℂ) *
      ∑ n ∈ A, a n * (n : ℂ) ^ (-((σ j : ℂ) + t j * I))‖ ^ 2 ≤
      Real.exp 1 * ∫ y : ℝ, Real.exp (-(1 / 4) * (y - t j) ^ 2) * ‖D y‖ ^ 2 := by
    intro j hj
    rw [kernel_rep L (σ j) (t j) A hA0 a]
    exact kernel_cs L (σ j) (hσ0 j hj) (hσ1 j hj) D hDc hDb (t j)
  have hgi : ∀ j ∈ S, Integrable (fun y => Real.exp (-(1 / 4) * (y - t j) ^ 2) * ‖D y‖ ^ 2) := by
    intro j _
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right
      (t j)).mul_const (Bd ^ 2)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hDc.norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hDb _) 2)
        (Real.exp_pos _).le
  set h : ℝ → ℝ := fun y => ∑ j ∈ S, Real.exp (-(1 / 4) * (y - t j) ^ 2) with hh
  have hsum : ∑ j ∈ S, ∫ y : ℝ, Real.exp (-(1 / 4) * (y - t j) ^ 2) * ‖D y‖ ^ 2 =
      ∫ y : ℝ, h y * ‖D y‖ ^ 2 := by
    rw [← integral_finsetSum _ hgi]
    congr 1
    funext y
    simp only [hh, sum_mul]
  have hFi : Integrable (fun y => h y * ‖D y‖ ^ 2) := by
    have := integrable_finsetSum S hgi
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [hh, sum_mul]
  set s := Icc (-(2 * B₀)) (2 * B₀) with hs
  have hsm : MeasurableSet s := measurableSet_Icc
  have hin : ∫ y in s, h y * ‖D y‖ ^ 2 ≤
      spConst * ((4 * B₀ + 2 * |Cm| * P) * ∑ n ∈ A, ‖b n‖ ^ 2) := by
    have h1 : ∫ y in s, h y * ‖D y‖ ^ 2 ≤ ∫ y in s, spConst * ‖D y‖ ^ 2 := by
      refine setIntegral_mono_on hFi.integrableOn ?_ hsm fun y _ => ?_
      · exact (((hDc.norm.pow 2).continuousOn).integrableOn_compact isCompact_Icc).const_mul _
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact spacing_sum S t ht y (round y) (abs_sub_round y)
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hsp
    rw [hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    set c : ℕ → ℂ := fun n => if n ∈ A then b n else 0 with hc
    have hAsub : A ⊆ Icc 1 (2 * P) := fun n hn => by
      have := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, this.2⟩
    have hDc' : ∀ y : ℝ, ∑ n ∈ Icc 1 (2 * P), c n * (n : ℂ) ^ (-(y : ℂ) * I) = D y := by
      intro y
      rw [← sum_subset hAsub (fun n _ hn => by simp [hc, hn])]
      exact sum_congr rfl fun n hn => by simp [hc, hn]
    have hc2 : ∑ n ∈ Icc 1 (2 * P), ‖c n‖ ^ 2 = ∑ n ∈ A, ‖b n‖ ^ 2 := by
      rw [← sum_subset hAsub (fun n _ hn => by simp [hc, hn])]
      exact sum_congr rfl fun n hn => by simp [hc, hn]
    have hc3 : ∑ n ∈ Icc 1 (2 * P), ‖c n‖ ^ 2 * n ≤ 2 * P * ∑ n ∈ A, ‖b n‖ ^ 2 := by
      rw [← sum_subset hAsub (fun n _ hn => by simp [hc, hn]), mul_sum]
      refine sum_le_sum fun n hn => ?_
      simp only [hc, ite_eq_left hn]
      have : (n : ℝ) ≤ 2 * P := by exact_mod_cast (mem_Ioc.mp hn).2
      nlinarith [sq_nonneg ‖b n‖]
    have hmv := hCm (2 * P) c (-(2 * B₀)) (4 * B₀)
    rw [show -(2 * B₀) + 4 * B₀ = 2 * B₀ by ring] at hmv
    simp_rw [hDc'] at hmv
    rw [← sum_mul, hc2] at hmv
    have hmv' := (abs_le.mp hmv).2
    have hcm : Cm * ∑ n ∈ Icc 1 (2 * P), ‖c n‖ ^ 2 * n ≤ |Cm| * (2 * P * ∑ n ∈ A, ‖b n‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cm)
        (sum_nonneg fun _ _ => by positivity)).trans
        (mul_le_mul_of_nonneg_left hc3 (abs_nonneg _))
    nlinarith
  have hout : ∫ y in sᶜ, h y * ‖D y‖ ^ 2 ≤
      Bd ^ 2 * (Real.exp (-(B₀ ^ 2 / 8)) * (S.card * Real.sqrt (8 * Real.pi))) := by
    set G : ℝ → ℝ := fun y => Bd ^ 2 * (Real.exp (-(B₀ ^ 2 / 8)) *
      ∑ j ∈ S, Real.exp (-(1 / 8) * (y - t j) ^ 2)) with hG
    have hGi : Integrable G := by
      refine Integrable.const_mul (Integrable.const_mul (integrable_finsetSum S fun j _ =>
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right (t j)) _) _
    have h1 : ∫ y in sᶜ, h y * ‖D y‖ ^ 2 ≤ ∫ y in sᶜ, G y := by
      refine setIntegral_mono_on hFi.integrableOn hGi.integrableOn hsm.compl fun y hy => ?_
      have hy : 2 * B₀ < |y| := by
        have : ¬ |y| ≤ 2 * B₀ := fun h' => hy (abs_le.mp h')
        exact not_le.mp this
      simp only [hh, hG]
      rw [mul_comm]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDb y) 2) ?_ (by positivity)
        (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h2 : B₀ ≤ |y - t j| := by
        have := abs_sub_abs_le_abs_sub y (t j)
        linarith [htB j hj]
      have h3 : B₀ ^ 2 ≤ (y - t j) ^ 2 := by
        rw [← sq_abs (y - t j)]
        exact pow_le_pow_left₀ (by linarith) h2 2
      nlinarith
    refine h1.trans ((setIntegral_le_integral hGi (Eventually.of_forall fun y => by
      simp only [hG]; positivity)).trans (le_of_eq ?_))
    simp only [hG]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ =>
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right (t j)]
    have : ∀ j ∈ S, ∫ y : ℝ, Real.exp (-(1 / 8) * (y - t j) ^ 2) = Real.sqrt (8 * Real.pi) := by
      intro j _
      rw [integral_sub_right_eq_self (fun y => Real.exp (-(1 / 8) * y ^ 2)) (t j),
        integral_gaussian]
      congr 1
      ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have htot : ∫ y : ℝ, h y * ‖D y‖ ^ 2 ≤ spConst * ((4 * B₀ + 2 * |Cm| * P) *
      ∑ n ∈ A, ‖b n‖ ^ 2) +
      Bd ^ 2 * (Real.exp (-(B₀ ^ 2 / 8)) * (S.card * Real.sqrt (8 * Real.pi))) := by
    rw [← integral_add_compl hsm hFi]
    exact add_le_add hin hout
  have hBd2 : Bd ^ 2 ≤ P * ∑ n ∈ A, ‖b n‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := A) (f := fun n => ‖b n‖)
    rw [hAcard] at this
    exact this
  have hX2 : ∑ j ∈ S, ‖(Real.exp (σ j * L) : ℂ) *
      ∑ n ∈ A, a n * (n : ℂ) ^ (-((σ j : ℂ) + t j * I))‖ ^ 2 ≤
      Real.exp 1 * ∫ y : ℝ, h y * ‖D y‖ ^ 2 := by
    rw [← hsum, mul_sum]
    exact sum_le_sum hX
  set Sb := ∑ n ∈ A, ‖b n‖ ^ 2 with hSb
  set Sa := ∑ n ∈ A, ‖a n‖ ^ 2 with hSa
  have hSb0 : 0 ≤ Sb := sum_nonneg fun _ _ => by positivity
  have hSa0 : 0 ≤ Sa := sum_nonneg fun _ _ => by positivity
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  set E8 := Real.exp (-(B₀ ^ 2 / 8)) with hE8
  have hE80 : 0 ≤ E8 := (Real.exp_pos _).le
  set q := Real.sqrt (8 * Real.pi) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hcard0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hstep : Real.exp 1 * ∫ y : ℝ, h y * ‖D y‖ ^ 2 ≤
      Real.exp 1 * ((4 * spConst + 2 * |Cm| * spConst + q) * (B₀ + P + S.card * E8 * P) * Sb) := by
    refine mul_le_mul_of_nonneg_left (htot.trans ?_) (Real.exp_pos _).le
    have h1 : Bd ^ 2 * (E8 * (S.card * q)) ≤ P * Sb * (E8 * (S.card * q)) :=
      mul_le_mul_of_nonneg_right hBd2 (by positivity)
    refine (add_le_add le_rfl h1).trans ?_
    have hCm0 : 0 ≤ |Cm| := abs_nonneg _
    have e1 : 0 ≤ spConst * Sb * B₀ := by positivity
    have e2 : 0 ≤ |Cm| * spConst * Sb * P := by positivity
    have e3 : 0 ≤ q * Sb * P := by positivity
    have e4 : 0 ≤ q * Sb * B₀ := by positivity
    have e5 : 0 ≤ (4 * spConst + 2 * |Cm| * spConst) * (S.card * E8 * P) * Sb := by positivity
    have e6 : 0 ≤ spConst * Sb * P := by positivity
    have e7 : 0 ≤ |Cm| * spConst * Sb * B₀ := by positivity
    nlinarith
  calc _ ≤ Real.exp 1 * ∫ y : ℝ, h y * ‖D y‖ ^ 2 := hX2
    _ ≤ _ := hstep
    _ ≤ Real.exp 1 * ((4 * spConst + 2 * |Cm| * spConst + q) * (B₀ + P + S.card * E8 * P) *
        (Real.exp 2 * Sa)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbsum (by positivity))
          (Real.exp_pos _).le
    _ = _ := by ring

end Selberg.RadialEuler.CostBlock
