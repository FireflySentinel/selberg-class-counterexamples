module

public import SelbergOrthogonality.RadialEuler.ZetaLindelof
public import SelbergOrthogonality.NearOne.Shift
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set

namespace Selberg.RadialEuler.CostBlock

def mellinK (L x : ℝ) (z : ℂ) : ℂ := (Real.sqrt Real.pi : ℂ) * cexp ((z - x) ^ 2 / 4 + z * L)

def gramTerm (L x u : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    cexp (((-(Real.log n - L) ^ 2 + x * (L - Real.log n) : ℝ) : ℂ) - ((u * Real.log n : ℝ) : ℂ) * I)

def gramD (L x u : ℝ) : ℂ := ∑' n : ℕ, gramTerm L x u n

theorem mellinK_differentiable (L x : ℝ) : Differentiable ℂ (mellinK L x) := by
  unfold mellinK
  fun_prop

theorem norm_mellinK (L x c τ : ℝ) :
    ‖mellinK L x (c + τ * I)‖ =
      Real.sqrt Real.pi * Real.exp (((c - x) ^ 2 - τ ^ 2) / 4 + c * L) := by
  rw [mellinK, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  congr 2
  simp only [div_ofNat_re, add_re, mul_re, sub_re, ofReal_re, I_re, ofReal_im, I_im, sq,
    add_im, mul_im, sub_im]
  ring

theorem norm_mellinK_le (L x c τ : ℝ) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ‖mellinK L x (c + τ * I)‖ ≤
      Real.sqrt Real.pi * Real.exp 1 * Real.exp (c * L) * Real.exp (-(1 / 4) * τ ^ 2) := by
  rw [norm_mellinK, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  nlinarith

theorem integrable_mellinK (L x c : ℝ) :
    Integrable (fun τ : ℝ => mellinK L x (c + τ * I)) := by
  have hg := (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul
    (Real.sqrt Real.pi * Real.exp ((c - x) ^ 2 / 4 + c * L))
  refine hg.mono' ?_ (Eventually.of_forall fun τ => ?_)
  · exact ((mellinK_differentiable L x).continuous.comp (by fun_prop)).aestronglyMeasurable
  · rw [norm_mellinK, mul_assoc, ← Real.exp_add]
    apply le_of_eq
    congr 2
    ring

theorem sqrt_quarter :
    ((Real.pi : ℂ) / -(-1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = 2 * (Real.sqrt Real.pi : ℂ) := by
  have h1 : ((Real.pi : ℂ) / -(-1 / 4 : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]
  push_cast
  ring

theorem mellin_gauss (L x c ℓ : ℝ) :
    ∫ τ : ℝ, mellinK L x (c + τ * I) * cexp (-((c : ℂ) + τ * I) * ℓ) =
      2 * Real.pi * cexp (((-(ℓ - L) ^ 2 + x * (L - ℓ) : ℝ) : ℂ)) := by
  have hpt : ∀ τ : ℝ, mellinK L x (c + τ * I) * cexp (-((c : ℂ) + τ * I) * ℓ) =
      (Real.sqrt Real.pi : ℂ) * cexp ((-1 / 4 : ℂ) * τ ^ 2 +
        (I * ((c - x) / 2 + L - ℓ)) * τ + ((c - x) ^ 2 / 4 + c * (L - ℓ))) := by
    intro τ
    rw [mellinK, mul_assoc, ← Complex.exp_add]
    congr 2
    linear_combination (↑τ ^ 2 / 4 : ℂ) * Complex.I_sq
  simp_rw [hpt]
  rw [integral_const_mul, integral_cexp_quadratic (by norm_num), sqrt_quarter]
  have hs : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have he : ((c - x : ℂ) ^ 2 / 4 + c * (L - ℓ)) -
      (I * ((c - x) / 2 + L - ℓ)) ^ 2 / (4 * (-1 / 4)) =
      (((-(ℓ - L) ^ 2 + x * (L - ℓ) : ℝ) : ℂ)) := by
    push_cast
    linear_combination (((c - x) / 2 + L - ℓ) ^ 2 : ℂ) * Complex.I_sq
  push_cast at he ⊢
  rw [he]
  linear_combination (2 * cexp (-(↑ℓ - ↑L) ^ 2 + ↑x * (↑L - ↑ℓ))) * hs

theorem natCast_cpow_eq_exp {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    (n : ℂ) ^ z = cexp (z * (Real.log n : ℝ)) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm]

theorem gramTerm_eq (L x u c : ℝ) (hc : 0 < c) (n : ℕ) :
    gramTerm L x u n = (1 / (2 * Real.pi)) *
      ∫ τ : ℝ, mellinK L x (c + τ * I) * (n : ℂ) ^ (-((c + τ * I) + u * I)) := by
  by_cases hn : n = 0
  · subst hn
    have : ∀ τ : ℝ, mellinK L x (c + τ * I) * ((0 : ℕ) : ℂ) ^ (-(((c : ℂ) + τ * I) + u * I)) =
        0 := by
      intro τ
      rw [Nat.cast_zero, Complex.zero_cpow, mul_zero]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    simp_rw [this]
    simp [gramTerm]
  · have hpt : ∀ τ : ℝ, mellinK L x (c + τ * I) * (n : ℂ) ^ (-((c + τ * I) + u * I)) =
        (mellinK L x (c + τ * I) * cexp (-((c : ℂ) + τ * I) * (Real.log n : ℝ))) *
          cexp (-(((u * Real.log n : ℝ) : ℂ) * I)) := by
      intro τ
      rw [natCast_cpow_eq_exp hn, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_mul_const, mellin_gauss, gramTerm, ite_eq_right hn]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [sub_eq_add_neg, Complex.exp_add]
    field_simp

theorem summable_rpow_neg {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-c)) := by
  exact Real.summable_nat_rpow.mpr (by linarith)

theorem gramD_eq_integral (L x u : ℝ) {c : ℝ} (hc : 1 < c) :
    gramD L x u = (1 / (2 * Real.pi)) *
      ∫ τ : ℝ, mellinK L x (c + τ * I) * riemannZeta ((c + τ * I) + u * I) := by
  have hc0 : 0 < c := by linarith
  set F : ℕ → ℝ → ℂ := fun n τ => mellinK L x (c + τ * I) * (n : ℂ) ^ (-((c + τ * I) + u * I))
    with hF
  have hnorm : ∀ n τ, ‖F n τ‖ = ‖mellinK L x (c + τ * I)‖ * (n : ℝ) ^ (-c) := by
    intro n τ
    rw [hF, norm_mul, norm_natCast_cpow_of_re_ne_zero n (by simp; linarith)]
    congr 2
    simp
  have hint : ∀ n, Integrable (F n) := by
    intro n
    refine ((integrable_mellinK L x c).norm.mul_const ((n : ℝ) ^ (-c))).mono' ?_
      (Eventually.of_forall fun τ => (hnorm n τ).le)
    refine ((mellinK_differentiable L x).continuous.comp (by fun_prop)).aestronglyMeasurable.mul ?_
    by_cases hn : n = 0
    · subst hn
      have h0 : (fun τ : ℝ => ((0 : ℕ) : ℂ) ^ (-(((c : ℂ) + τ * I) + u * I))) = fun _ => 0 := by
        funext τ
        rw [Nat.cast_zero, Complex.zero_cpow]
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      rw [h0]
      exact aestronglyMeasurable_const
    · exact (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))).aestronglyMeasurable
  have hsum : Summable fun n => ∫ τ, ‖F n τ‖ := by
    simp_rw [hnorm, integral_mul_const]
    exact (summable_rpow_neg hc).mul_left _
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  have h2 : ∀ τ : ℝ, ∑' n, F n τ = mellinK L x (c + τ * I) * riemannZeta ((c + τ * I) + u * I) := by
    intro τ
    rw [hF, tsum_mul_left, zeta_eq_tsum_one_div_nat_cpow (by simp; linarith)]
    congr 1
    refine tsum_congr fun n => ?_
    rw [Complex.cpow_neg, one_div]
  unfold gramD
  simp_rw [gramTerm_eq L x u c hc0]
  rw [tsum_mul_left]
  congr 1
  exact h1.trans (integral_congr_ae (Eventually.of_forall h2))

theorem zeta_line (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ y : ℝ, ‖riemannZeta (σ + y * I)‖ ≤ Z * (1 + |y|) ^ ε := by
  obtain ⟨C, hC⟩ := zeta_lindelof hRH hσ hε
  have hcont : ContinuousOn (fun y : ℝ => riemannZeta (σ + y * I)) (Icc (-1) 1) := by
    intro y _
    refine ((differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)).continuousWithinAt
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hσ1 this
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|C| + |B|, by positivity, fun y => ?_⟩
  have h1 : 1 ≤ (1 + |y|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg y]) hε.le
  by_cases hy : 1 ≤ |y|
  · have := (hC (σ + y * I) (by simp) (by simpa using hy)).1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at this
    have h2 : |y| ^ ε ≤ (1 + |y|) ^ ε :=
      Real.rpow_le_rpow (abs_nonneg y) (by linarith) hε.le
    have h3 : C * |y| ^ ε ≤ |C| * (1 + |y|) ^ ε :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
    nlinarith [abs_nonneg B]
  · rw [not_le] at hy
    have := hB y ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    have h4 : |B| ≤ |B| * (1 + |y|) ^ ε := le_mul_of_one_le_right (abs_nonneg B) h1
    have h5 : |B| * (1 + |y|) ^ ε ≤ (|C| + |B|) * (1 + |y|) ^ ε :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) (by positivity)
    linarith [le_abs_self B]

theorem one_add_abs_add_rpow_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y u : ℝ) :
    (1 + |y + u|) ^ ε ≤ (1 + |y|) * (1 + |u|) ^ ε := by
  have h1 : 1 + |y + u| ≤ (1 + |y|) * (1 + |u|) := by
    nlinarith [abs_add_le y u, abs_nonneg y, abs_nonneg u, mul_nonneg (abs_nonneg y) (abs_nonneg u)]
  calc (1 + |y + u|) ^ ε ≤ ((1 + |y|) * (1 + |u|)) ^ ε :=
        Real.rpow_le_rpow (by positivity) h1 hε0
    _ = (1 + |y|) ^ ε * (1 + |u|) ^ ε := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (1 + |y|) * (1 + |u|) ^ ε := by
        gcongr
        calc (1 + |y|) ^ ε ≤ (1 + |y|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) hε1
          _ = 1 + |y| := Real.rpow_one _

theorem integrable_gauss_lin :
    Integrable (fun y : ℝ => Real.exp (-(1 / 4) * y ^ 2) * (1 + |y|)) := by
  have h1 := integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  have h2 := (integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).norm
  refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
  show _ = _
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

theorem decay_aux (B : ℝ) {l : Filter ℝ} (hl : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (fun y : ℝ => Real.exp (-(1 / 4) * y ^ 2) * (|y| + |B|)) l (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.exp 1 * (r ^ 1 * Real.exp (-r) + |B| * Real.exp (-r)))
      atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |B|)).const_mul (Real.exp 1)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.comp hl)
    (fun y => by positivity) (fun y => ?_)
  simp only [Function.comp_apply, pow_one]
  have hle : Real.exp (-(1 / 4) * y ^ 2) ≤ Real.exp 1 * Real.exp (-|y|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    nlinarith [sq_nonneg (|y| / 2 - 1)]
  calc Real.exp (-(1 / 4) * y ^ 2) * (|y| + |B|) ≤ Real.exp 1 * Real.exp (-|y|) * (|y| + |B|) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = Real.exp 1 * (|y| * Real.exp (-|y|) + |B| * Real.exp (-|y|)) := by ring

theorem verticalIntegral'_eq (F : ℂ → ℂ) (σ : ℝ) :
    VerticalIntegral' F σ = (1 / (2 * Real.pi)) * ∫ t : ℝ, F (σ + t * I) := by
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem gram_residue (L x u : ℝ) :
    RectangleIntegral' (fun z => mellinK L x z * riemannZeta (z + u * I))
      (((3 / 4 : ℝ) : ℂ) + ((-u - 1 / 4 : ℝ) : ℂ) * I) (((5 / 4 : ℝ) : ℂ) + ((-u + 1 / 4 : ℝ) : ℂ) * I) =
      mellinK L x (1 - u * I) := by
  set p : ℂ := 1 - u * I with hp
  have hne : ∀ s : ℂ, s ≠ p → s + u * I ≠ 1 := by
    intro s hs h
    apply hs
    rw [hp, ← h]
    ring
  have z1 : (((3 / 4 : ℝ) : ℂ) + ((-u - 1 / 4 : ℝ) : ℂ) * I).re = 3 / 4 := by simp
  have z2 : (((3 / 4 : ℝ) : ℂ) + ((-u - 1 / 4 : ℝ) : ℂ) * I).im = -u - 1 / 4 := by simp
  have z3 : (((5 / 4 : ℝ) : ℂ) + ((-u + 1 / 4 : ℝ) : ℂ) * I).re = 5 / 4 := by simp
  have z4 : (((5 / 4 : ℝ) : ℂ) + ((-u + 1 / 4 : ℝ) : ℂ) * I).im = -u + 1 / 4 := by simp
  have hpre : p.re = 1 := by simp [hp]
  have hpim : p.im = -u := by simp [hp]
  refine ResidueTheoremOnRectangleWithSimplePole' (p := p) (by rw [z1, z3]; norm_num)
    (by rw [z2, z4]; linarith) ?_ ?_ ?_
  · rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, z1, z2, z3, z4, hpre, hpim]
    simp only [uIoo, mem_Ioo, inf_of_le_left (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4),
      sup_of_le_right (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4),
      inf_of_le_left (by linarith : -u - 1 / 4 ≤ -u + 1 / 4),
      sup_of_le_right (by linarith : -u - 1 / 4 ≤ -u + 1 / 4)]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  · intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((mellinK_differentiable L x) s).mul
      ((differentiableAt_riemannZeta (hne s hs.2)).comp s (by fun_prop))
  · have hK : Tendsto (mellinK L x) (𝓝[≠] p) (𝓝 (mellinK L x p)) :=
      ((mellinK_differentiable L x).continuous.tendsto p).mono_left nhdsWithin_le_nhds
    have h1 : (fun s => mellinK L x s) =O[𝓝[≠] p] (1 : ℂ → ℂ) := hK.isBigO_one ℂ
    have hshift : Tendsto (fun s : ℂ => s + u * I) (𝓝[≠] p) (𝓝 1) := by
      have : Tendsto (fun s : ℂ => s + u * I) (𝓝 p) (𝓝 (p + u * I)) :=
        (continuous_id.add continuous_const).tendsto p
      rw [show p + u * I = 1 by rw [hp]; ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : (fun s : ℂ => riemannZeta (s + u * I) - 1 / (s + u * I - 1)) =O[𝓝[≠] p]
        (1 : ℂ → ℂ) :=
      (isBigO_riemannZeta_sub_one_div (F := ℂ)).comp_tendsto hshift
    have h3 : (fun s => slope (mellinK L x) p s) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
      (hasDerivAt_iff_tendsto_slope.mp ((mellinK_differentiable L x) p).hasDerivAt).isBigO_one ℂ
    have h12 : (fun s => mellinK L x s * (riemannZeta (s + u * I) - 1 / (s + u * I - 1)))
        =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
      (h1.mul h2).congr' EventuallyEq.rfl (Eventually.of_forall fun s => by simp)
    have h4 := h12.add h3
    refine h4.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - p ≠ 0 := sub_ne_zero.mpr hs
    have hs'' : s + u * I - 1 = s - p := by rw [hp]; ring
    simp only [Pi.sub_apply, slope_def_field, hs'']
    field_simp
    ring

theorem gram_line_bound {L x u σ Z ε : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hσ0 : 0 ≤ σ)
    (hσ2 : σ ≤ 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hZ0 : 0 ≤ Z)
    (hZ : ∀ y : ℝ, ‖riemannZeta (σ + y * I)‖ ≤ Z * (1 + |y|) ^ ε) (y : ℝ) :
    ‖mellinK L x (σ + y * I) * riemannZeta ((σ + y * I) + u * I)‖ ≤
      Real.sqrt Real.pi * Real.exp 1 * Real.exp (σ * L) * Z * (1 + |u|) ^ ε *
        (Real.exp (-(1 / 4) * y ^ 2) * (1 + |y|)) := by
  rw [norm_mul]
  have hz : (σ : ℂ) + y * I + u * I = σ + ((y + u : ℝ) : ℂ) * I := by push_cast; ring
  rw [hz]
  have h1 := norm_mellinK_le L x σ y hx0 hx2 hσ0 hσ2
  have h2 := hZ (y + u)
  have h3 := one_add_abs_add_rpow_le hε0 hε1 y u
  calc ‖mellinK L x (σ + y * I)‖ * ‖riemannZeta (σ + ((y + u : ℝ) : ℂ) * I)‖
      ≤ (Real.sqrt Real.pi * Real.exp 1 * Real.exp (σ * L) * Real.exp (-(1 / 4) * y ^ 2)) *
          (Z * ((1 + |y|) * (1 + |u|) ^ ε)) := by
        refine mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hZ0)) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

theorem gram_line_continuous {L x u σ : ℝ} (hσ1 : σ ≠ 1) :
    Continuous fun y : ℝ => mellinK L x (σ + y * I) * riemannZeta ((σ + y * I) + u * I) := by
  refine ((mellinK_differentiable L x).continuous.comp (by fun_prop)).mul ?_
  refine continuous_iff_continuousAt.mpr fun y => ?_
  refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hσ1 this

theorem gram_bound (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ L x u : ℝ, 0 ≤ L → 0 ≤ x → x ≤ 2 →
      ‖gramD L x u‖ ≤ C₁ * Real.exp L * Real.exp (-(1 / 4) * u ^ 2) +
        C₂ * Real.exp ((1 / 2 + ε) * L) * (1 + |u|) ^ ε := by
  set c' : ℝ := 1 / 2 + ε with hc'
  have hc'1 : c' ≠ 1 := by rw [hc']; intro h; linarith
  obtain ⟨Z, hZ0, hZ⟩ := zeta_line hRH (σ := c') (by rw [hc']; linarith) hc'1 hε
  obtain ⟨Z₂, hZ₂0, hZ₂⟩ := zeta_line hRH (σ := 2) (by norm_num) (by norm_num) hε
  obtain ⟨Cl, hCl⟩ := zeta_lindelof hRH (σ₀ := c') (by rw [hc']; linarith) hε
  set I₁ : ℝ := ∫ y : ℝ, Real.exp (-(1 / 4) * y ^ 2) * (1 + |y|) with hI₁
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun y => by positivity
  refine ⟨Real.sqrt Real.pi * Real.exp 1, 1 / (2 * Real.pi) *
    (Real.sqrt Real.pi * Real.exp 1 * Z * I₁), by positivity, by positivity, ?_⟩
  intro L x u hL hx0 hx2
  set F : ℂ → ℂ := fun z => mellinK L x z * riemannZeta (z + u * I) with hF
  have hne : ∀ s : ℂ, s + u * I = 1 → s.re = 1 ∧ s.im = -u := by
    intro s h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, by linarith⟩
  have hlineint : ∀ σ Zσ : ℝ, 0 ≤ σ → σ ≤ 2 → σ ≠ 1 → 0 ≤ Zσ →
      (∀ y : ℝ, ‖riemannZeta (σ + y * I)‖ ≤ Zσ * (1 + |y|) ^ ε) →
      Integrable (fun y : ℝ => F (σ + y * I)) := by
    intro σ Zσ h0 h2 h1 hZσ0 hZσ
    refine (integrable_gauss_lin.const_mul (Real.sqrt Real.pi * Real.exp 1 * Real.exp (σ * L) *
      Zσ * (1 + |u|) ^ ε)).mono' (gram_line_continuous h1).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    exact gram_line_bound hx0 hx2 h0 h2 hε.le (by linarith) hZσ0 hZσ y
  have hhor : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => |y|) l atTop →
      Tendsto (fun y : ℝ => ∫ t in c'..2, F (t + y * I)) l (𝓝 0) := by
    intro l hl
    have hdec := (decay_aux u hl).const_mul
      (Real.sqrt Real.pi * Real.exp 1 * Real.exp (2 * L) * |Cl| * |2 - c'|)
    rw [mul_zero] at hdec
    refine squeeze_zero_norm' ?_ hdec
    filter_upwards [hl.eventually_ge_atTop (|u| + 1)] with y hy
    have hyu : 1 ≤ |y + u| := by
      have := abs_sub_abs_le_abs_sub y (-u)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    have hpt : ∀ t ∈ Set.uIoc c' 2, ‖F (t + y * I)‖ ≤ Real.sqrt Real.pi * Real.exp 1 *
        Real.exp (2 * L) * |Cl| * (Real.exp (-(1 / 4) * y ^ 2) * (|y| + |u|)) := by
      intro t ht
      rw [uIoc_of_le (by rw [hc']; linarith)] at ht
      have ht0 : 0 ≤ t := by linarith [ht.1, hε]
      have hz : (t : ℂ) + y * I + u * I = t + ((y + u : ℝ) : ℂ) * I := by push_cast; ring
      simp only [hF]
      rw [norm_mul, hz]
      have h1 := norm_mellinK_le L x t y hx0 hx2 ht0 ht.2
      have h1' : Real.exp (t * L) ≤ Real.exp (2 * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hL)
      have h2 := (hCl (t + ((y + u : ℝ) : ℂ) * I) (by simp; linarith [ht.1])
        (by simpa using hyu)).1
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] at h2
      have h3 : |y + u| ^ ε ≤ |y| + |u| :=
        calc |y + u| ^ ε ≤ |y + u| ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hyu (by linarith)
          _ = |y + u| := Real.rpow_one _
          _ ≤ |y| + |u| := abs_add_le y u
      have h4 : ‖riemannZeta (t + ((y + u : ℝ) : ℂ) * I)‖ ≤ |Cl| * (|y| + |u|) :=
        h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg Cl)))
      calc ‖mellinK L x (t + y * I)‖ * ‖riemannZeta (t + ((y + u : ℝ) : ℂ) * I)‖
          ≤ (Real.sqrt Real.pi * Real.exp 1 * Real.exp (2 * L) * Real.exp (-(1 / 4) * y ^ 2)) *
              (|Cl| * (|y| + |u|)) := by
            refine mul_le_mul (h1.trans ?_) h4 (norm_nonneg _) (by positivity)
            gcongr
        _ = _ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    calc ‖∫ t in c'..2, F (t + y * I)‖ ≤ _ := this
      _ = _ := by ring
  have hshift := Selberg.NearOne.vertical_shift (G := F) (σ := c') (σ' := 2) (x₁ := 3 / 4)
    (x₂ := 5 / 4) (y₁ := -u - 1 / 4) (y₂ := -u + 1 / 4) (by rw [hc']; linarith) (by norm_num)
    (by norm_num) (by linarith)
    (fun s _ _ hs => by
      have hs1 : s + u * I ≠ 1 := by
        intro h
        obtain ⟨h1, h2⟩ := hne s h
        rcases hs with hs | hs | hs | hs <;> linarith
      exact ((mellinK_differentiable L x) s).mul
        ((differentiableAt_riemannZeta hs1).comp s (by fun_prop)))
    (hhor atBot tendsto_abs_atBot_atTop) (hhor atTop tendsto_abs_atTop_atTop)
    (hlineint c' Z (by rw [hc']; linarith) (by rw [hc']; linarith) hc'1 hZ0 hZ)
    (hlineint 2 Z₂ (by norm_num) le_rfl (by norm_num) hZ₂0 hZ₂)
  have hres := gram_residue L x u
  have hdiff : VerticalIntegral' F 2 - VerticalIntegral' F c' = mellinK L x (1 - u * I) := by
    rw [← hres]
    simp only [VerticalIntegral', RectangleIntegral']
    rw [← smul_sub, hshift]
  have hgram : gramD L x u = VerticalIntegral' F 2 := by
    rw [gramD_eq_integral L x u (c := 2) (by norm_num), verticalIntegral'_eq]
  have hA : ‖mellinK L x (1 - u * I)‖ ≤
      Real.sqrt Real.pi * Real.exp 1 * Real.exp L * Real.exp (-(1 / 4) * u ^ 2) := by
    have := norm_mellinK_le L x 1 (-u) hx0 hx2 (by norm_num) (by norm_num)
    rw [show ((1 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I = 1 - u * I by push_cast; ring] at this
    simpa using this
  have hB : ‖VerticalIntegral' F c'‖ ≤ 1 / (2 * Real.pi) *
      (Real.sqrt Real.pi * Real.exp 1 * Z * I₁) * Real.exp ((1 / 2 + ε) * L) * (1 + |u|) ^ ε := by
    rw [verticalIntegral'_eq, norm_mul]
    have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hπ]
    have hint := norm_integral_le_of_norm_le
      (integrable_gauss_lin.const_mul (Real.sqrt Real.pi * Real.exp 1 * Real.exp (c' * L) *
        Z * (1 + |u|) ^ ε))
      (Eventually.of_forall fun y => gram_line_bound (u := u) hx0 hx2
        (by rw [hc']; linarith) (by rw [hc']; linarith) hε.le (by linarith) hZ0 hZ y)
    rw [integral_const_mul, ← hI₁] at hint
    calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, F (c' + t * I)‖ ≤ 1 / (2 * Real.pi) *
          (Real.sqrt Real.pi * Real.exp 1 * Real.exp (c' * L) * Z * (1 + |u|) ^ ε * I₁) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by rw [hc']; ring
  have : gramD L x u = mellinK L x (1 - u * I) + VerticalIntegral' F c' := by
    rw [hgram, ← hdiff]
    ring
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add hA hB)

end Selberg.RadialEuler.CostBlock
