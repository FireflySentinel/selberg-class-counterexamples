module

public import SelbergOrthogonality.Automorphic.JPSS.Proj
public import SelbergOrthogonality.Automorphic.Measure.Volume
public import SelbergOrthogonality.Automorphic.Measure.Unfold

@[expose] public section

noncomputable section

open Matrix Finset Set MeasureTheory Filter Topology Metric
open scoped ComplexConjugate ENNReal

namespace Selberg.Automorphic.JPSS

open Selberg Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp Selberg.Automorphic.RS
open Selberg.Automorphic.Measure Selberg.Automorphic.RSGlobal

section height

variable {n : ℕ}

theorem abs_det_le (g : GL (Fin n) ℝ) :
    |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ (n.factorial : ℝ) * realHeight g ^ n := by
  have h1 : ∀ i j, AbsoluteValue.abs ((g : Matrix (Fin n) (Fin n) ℝ) i j) ≤ realHeight g :=
    fun i j => by
      have := abs_entry_le_absSum (g : Matrix (Fin n) (Fin n) ℝ) i j
      have h2 := absSum_nonneg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      rw [AbsoluteValue.abs_apply, realHeight_eq]
      linarith
  have := Matrix.det_le h1
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

theorem realHeight_inv (g : GL (Fin n) ℝ) : realHeight g⁻¹ = realHeight g := by
  rw [realHeight_eq, realHeight_eq, inv_inv]
  ring

theorem det_inv_GL (g : GL (Fin n) ℝ) :
    ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = ((g : Matrix (Fin n) (Fin n) ℝ).det)⁻¹ := by
  have h1 : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det *
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem inv_abs_det_le (g : GL (Fin n) ℝ) :
    |(g : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ ≤ (n.factorial : ℝ) * realHeight g ^ n := by
  have := abs_det_le g⁻¹
  rwa [det_inv_GL, abs_inv, realHeight_inv] at this

theorem lintegral_height_all {K : ℕ} (hK : 2 * (n * n) < K) :
    ∫⁻ g, ENNReal.ofReal ((realHeight g ^ K)⁻¹) ∂haarR n < ⊤ := by
  set r := K - n * n with hr
  set c : ℝ := (n.factorial : ℝ) ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  set G : E n → ℝ≥0∞ := fun X =>
    ENNReal.ofReal (c * |(Matrix.of X).det| ^ n * (1 + ‖X‖) ^ (-(r : ℝ))) with hGdef
  set F : E n → ℝ≥0∞ := fun X => ENNReal.ofReal (c * (1 + ‖X‖) ^ (-(r : ℝ))) with hFdef
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp (((continuous_const.mul (continuous_det_E.abs.pow n)).mul
      ((continuous_const.add continuous_norm).rpow_const fun X =>
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg X))))).measurable)
  have hpt : ∀ g : GL (Fin n) ℝ, ENNReal.ofReal ((realHeight g ^ K)⁻¹) ≤ G (ev g) := by
    intro g
    refine ENNReal.ofReal_le_ofReal ?_
    set H := realHeight g
    set D := |(g : Matrix (Fin n) (Fin n) ℝ).det|
    have hH1 := one_le_realHeight g
    have hH0 : 0 < H := by linarith
    have hD0 : 0 < D := abs_pos.mpr (det_ev_ne_zero g)
    have hX := one_add_norm_ev_le g
    have hX0 : 0 < 1 + ‖ev g‖ := by positivity
    have hDn : (D ^ n)⁻¹ ≤ c * H ^ (n * n) := by
      rw [← inv_pow]
      calc D⁻¹ ^ n ≤ ((n.factorial : ℝ) * H ^ n) ^ n :=
            pow_le_pow_left₀ (inv_nonneg.2 hD0.le) (inv_abs_det_le g) n
        _ = c * H ^ (n * n) := by rw [mul_pow, ← pow_mul]
    have hcH : 0 < c * H ^ (n * n) := lt_of_lt_of_le (by positivity) hDn
    have hHnn : (H ^ (n * n))⁻¹ ≤ c * D ^ n := by
      have h1 := inv_le_of_inv_le₀ (pow_pos hD0 n) hDn
      have hc' : 0 < c := pos_of_mul_pos_left hcH (by positivity)
      calc (H ^ (n * n))⁻¹ = c * (c * H ^ (n * n))⁻¹ := by field_simp
        _ ≤ c * D ^ n := mul_le_mul_of_nonneg_left h1 hc0
    have hK' : K = r + n * n := by omega
    have hdet : |(Matrix.of (ev g)).det| = D := by rw [det_ev]
    show (H ^ K)⁻¹ ≤ c * |(Matrix.of (ev g)).det| ^ n * (1 + ‖ev g‖) ^ (-(r : ℝ))
    rw [hdet, Real.rpow_neg hX0.le, Real.rpow_natCast, hK', pow_add, mul_inv]
    calc (H ^ r)⁻¹ * (H ^ (n * n))⁻¹ ≤ ((1 + ‖ev g‖) ^ r)⁻¹ * (c * D ^ n) :=
          mul_le_mul (inv_anti₀ (pow_pos hX0 r) (pow_le_pow_left₀ hX0.le hX r)) hHnn
            (by positivity) (by positivity)
      _ = c * D ^ n * ((1 + ‖ev g‖) ^ r)⁻¹ := by ring
  have hwt : ∀ X, G X * wt X ≤ F X := by
    intro X
    simp only [hGdef, hFdef, wt]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |(Matrix.of X).det| ^ n * (|(Matrix.of X).det| ^ n)⁻¹ ≤ 1 := by
      by_cases h : |(Matrix.of X).det| ^ n = 0
      · rw [h, zero_mul]
        exact zero_le_one
      · rw [mul_inv_cancel₀ h]
    calc c * |(Matrix.of X).det| ^ n * (1 + ‖X‖) ^ (-(r : ℝ)) * (|(Matrix.of X).det| ^ n)⁻¹
        = c * (1 + ‖X‖) ^ (-(r : ℝ)) * (|(Matrix.of X).det| ^ n * (|(Matrix.of X).det| ^ n)⁻¹) := by
          ring
      _ ≤ c * (1 + ‖X‖) ^ (-(r : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0 (by positivity))
      _ = _ := mul_one _
  calc ∫⁻ g, _ ∂haarR n ≤ ∫⁻ g, G (ev g) ∂haarR n := lintegral_mono hpt
    _ = ∫⁻ X, G X ∂(Measure.map ev (haarR n)) := (measurableEmbedding_ev.lintegral_map _).symm
    _ = ∫⁻ X in range ev, G X ∂matHaar n := by rw [haarR, measurableEmbedding_ev.map_comap]
    _ ≤ ∫⁻ X, G X ∂matHaar n := setLIntegral_le_lintegral _ _
    _ = ∫⁻ X, G X * wt X := by
        rw [matHaar, lintegral_withDensity_eq_lintegral_mul _ measurable_wt hG]
        exact lintegral_congr fun X => mul_comm (wt X) (G X)
    _ ≤ ∫⁻ X, F X := lintegral_mono hwt
    _ < ⊤ := by
        have hint := integrable_one_add_norm (E := E n) (μ := volume) (r := r)
          (by rw [finrank_E_eq]; exact_mod_cast (by omega : n * n < r))
        exact (hint.const_mul c).lintegral_lt_top

theorem lintegral_fundA_le {f : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h in fundA n, f h.1 ∂haarA n ≤ ∫⁻ y, f y ∂haarR n := by
  calc ∫⁻ h in fundA n, f h.1 ∂haarA n
      ≤ ∫⁻ h in univ ×ˢ (Kf n : Set (GL (Fin n) FiniteAdeles)), f h.1 ∂haarA n :=
        lintegral_mono_set (prod_mono (subset_univ _) le_rfl)
    _ = ∫⁻ h, f h.1 * 1 ∂((haarR n).prod ((haarF n).restrict (Kf n))) := by
        rw [haarA, ← Measure.prod_restrict, Measure.restrict_univ]
        simp
    _ = (∫⁻ y, f y ∂haarR n) * ∫⁻ _κ, 1 ∂((haarF n).restrict (Kf n)) :=
        lintegral_prod_mul hf.aemeasurable aemeasurable_const
    _ = ∫⁻ y, f y ∂haarR n := by
        rw [lintegral_one, Measure.restrict_apply_univ, haarF_Kf, mul_one]

theorem integrableOn_fundA {E : Type*} [NormedAddCommGroup E] {Φ : AdelicGL n → E}
    (hΦ : AEStronglyMeasurable Φ ((haarA n).restrict (fundA n))) {c : ℝ} {K : ℕ}
    (hK : 2 * (n * n) < K) (hb : ∀ h ∈ fundA n, ‖Φ h‖ ≤ c * (realHeight h.1 ^ K)⁻¹) :
    IntegrableOn Φ (fundA n) (haarA n) := by
  refine ⟨hΦ, ?_⟩
  have hm : Measurable fun y : GL (Fin n) ℝ => ENNReal.ofReal ((realHeight y ^ K)⁻¹) :=
    ENNReal.measurable_ofReal.comp ((continuous_realHeight.pow K).inv₀
      fun y => pow_ne_zero _ (by linarith [one_le_realHeight y])).measurable
  calc ∫⁻ h in fundA n, ‖Φ h‖ₑ ∂haarA n
      ≤ ∫⁻ h in fundA n, ENNReal.ofReal c * ENNReal.ofReal ((realHeight h.1 ^ K)⁻¹) ∂haarA n := by
        refine setLIntegral_mono ((hm.comp measurable_fst).const_mul _) fun h hh => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul']
        · exact ENNReal.ofReal_le_ofReal (hb h hh)
        · have := one_le_realHeight h.1
          positivity
    _ = ENNReal.ofReal c * ∫⁻ h in fundA n, ENNReal.ofReal ((realHeight h.1 ^ K)⁻¹) ∂haarA n :=
        lintegral_const_mul _ (hm.comp measurable_fst)
    _ ≤ ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((realHeight y ^ K)⁻¹) ∂haarR n :=
        mul_le_mul_of_nonneg_left (lintegral_fundA_le hm) zero_le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_height_all hK)

theorem moderate_Kf {φ : AdelicGL n → ℂ} (hφ : IsAutomorphicForm φ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ g : GL (Fin n) ℝ, ∀ κ ∈ Kf n, ‖φ (g, κ)‖ ≤ C * realHeight g ^ N := by
  obtain ⟨U, hUo, hU⟩ := hφ.locallyConstant
  obtain ⟨t, ht⟩ := Cusp.isCompact_Kf.elim_finite_subcover
    (fun i : GL (Fin n) FiniteAdeles => (fun g => i⁻¹ * g) ⁻¹' (U : Set (GL (Fin n) FiniteAdeles)))
    (fun i => hUo.preimage (by fun_prop))
    (fun k _ => mem_iUnion.mpr ⟨k, by
      show k⁻¹ * k ∈ U
      rw [inv_mul_cancel]
      exact U.one_mem⟩)
  choose C N hCN using fun i => hφ.moderate i
  refine ⟨∑ i ∈ t, |C i|, t.sup N, sum_nonneg fun _ _ => abs_nonneg _, fun g κ hκ => ?_⟩
  obtain ⟨i, hi, hki⟩ := mem_iUnion₂.mp (ht hκ)
  have e := congrFun (hU _ hki) (g, i)
  simp only [rightFinite, mul_inv_cancel_left] at e
  rw [e]
  have hH := one_le_realHeight g
  calc ‖φ (g, i)‖ ≤ C i * realHeight g ^ N i := hCN i g
    _ ≤ |C i| * realHeight g ^ t.sup N :=
        mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hH (le_sup hi)) (by positivity) (abs_nonneg _)
    _ ≤ (∑ j ∈ t, |C j|) * realHeight g ^ t.sup N :=
        mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) hi)
          (by positivity)

theorem norm_cexp_log_le {a B : ℝ} (ha : 0 < a) (hB : a + a⁻¹ ≤ B) {z : ℂ} {j : ℕ}
    (hj : |z.re| ≤ j) : ‖Complex.exp (z * (Real.log a : ℂ))‖ ≤ B ^ j := by
  rw [Complex.norm_exp]
  have hre : (z * (Real.log a : ℂ)).re = z.re * Real.log a := by simp [Complex.mul_re]
  rw [hre]
  have hia := inv_pos.2 ha
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hlog : |Real.log a| ≤ Real.log B := by
    rw [abs_le]
    constructor
    · have : Real.log a⁻¹ ≤ Real.log B := Real.log_le_log hia (by linarith)
      rw [Real.log_inv] at this
      linarith
    · exact Real.log_le_log ha (by linarith)
  calc Real.exp (z.re * Real.log a) ≤ Real.exp (j * Real.log B) := by
        refine Real.exp_le_exp.mpr ?_
        calc z.re * Real.log a ≤ |z.re * Real.log a| := le_abs_self _
          _ = |z.re| * |Real.log a| := abs_mul _ _
          _ ≤ j * Real.log B := mul_le_mul hj hlog (abs_nonneg _) (Nat.cast_nonneg j)
    _ = B ^ j := by rw [Real.exp_nat_mul, Real.exp_log hB0]

theorem abs_log_le {a B : ℝ} (ha : 0 < a) (hB : a + a⁻¹ ≤ B) : |Real.log a| ≤ B := by
  have hia := inv_pos.2 ha
  rw [abs_le]
  constructor
  · have := Real.log_le_sub_one_of_pos hia
    rw [Real.log_inv] at this
    linarith
  · have := Real.log_le_sub_one_of_pos ha
    linarith

end height

section jpss

variable {m k : ℕ}

def jpssInt (m k : ℕ) (φ : AdelicGL (m + k) → ℂ) (φ' : AdelicGL m → ℂ) (s : ℂ) : ℂ :=
  ∫ h in fundA m, jproj k φ (iota m k h) * conj (φ' h) *
    Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)) ∂haarA m

theorem differentiable_jpssInt_of (hm : 0 < m) (hk : 0 < k) {φ : Fn (m + k)} (hA : IsSmoothAuto φ)
    (hdec : CuspRapid φ)
    {φ' : AdelicGL m → ℂ} (hφ' : IsAutomorphicForm φ') : Differentiable ℂ (jpssInt m k φ φ') := by
  intro s₀
  set μ := (haarA m).restrict (fundA m) with hμ
  set F0 : AdelicGL m → ℂ := fun h => jproj k φ (iota m k h) * conj (φ' h) with hF0
  set L : AdelicGL m → ℝ := fun h => Real.log (adNorm h) with hL
  have hF0c : Continuous F0 := ((continuous_jproj_of hA).comp (continuous_iota m k)).mul
    (Complex.continuous_conj.comp (continuous_of_isAutomorphicForm hφ'))
  have hLc : Continuous L := continuous_adNorm.log fun h => (adNorm_pos h).ne'
  set j : ℕ := ⌈|s₀.re| + 1 + (k : ℝ) / 2⌉₊ with hjdef
  obtain ⟨C', N', hC'0, hC'⟩ := moderate_Kf hφ'
  set K' := 2 * (m * m) + 1 with hK'
  obtain ⟨Cj, hCj0, hCj⟩ := jproj_bound_of hm hk hA hdec (K' + N' + m * (j + 1))
  set c : ℝ := Cj * C' * (2 * m.factorial) ^ (j + 1) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set bound : AdelicGL m → ℝ := fun h => c * (realHeight h.1 ^ K')⁻¹ with hbound
  set Fs : ℂ → AdelicGL m → ℂ := fun s h => F0 h * Complex.exp ((s - (k : ℂ) / 2) * (L h : ℂ))
    with hFs
  set F' : ℂ → AdelicGL m → ℂ := fun s h =>
    F0 h * (Complex.exp ((s - (k : ℂ) / 2) * (L h : ℂ)) * (L h : ℂ)) with hF'
  have hEc : ∀ s, Continuous fun h => Complex.exp ((s - (k : ℂ) / 2) * (L h : ℂ)) := fun s =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hLc))
  have hFsc : ∀ s, Continuous (Fs s) := fun s => hF0c.mul (hEc s)
  have hF'c : Continuous (F' s₀) := hF0c.mul ((hEc s₀).mul (Complex.continuous_ofReal.comp hLc))
  have hkey : ∀ h ∈ fundA m, ∀ s ∈ ball s₀ 1, ‖Fs s h‖ ≤ bound h ∧ ‖F' s h‖ ≤ bound h := by
    intro h hh s hs
    have hy : h.1 ∈ siegel m := hh.1.1
    have hκ : h.2 ∈ Kf m := hh.2
    have hH1 := one_le_realHeight h.1
    have hH0 : 0 < realHeight h.1 := by linarith
    have ha : adNorm h = |(h.1 : Matrix (Fin m) (Fin m) ℝ).det| := adNorm_of_mem_Kf hκ
    have ha0 : 0 < adNorm h := adNorm_pos h
    set B : ℝ := 2 * m.factorial * realHeight h.1 ^ m with hBdef
    have hB : adNorm h + (adNorm h)⁻¹ ≤ B := by
      rw [ha, hBdef]
      have := abs_det_le h.1
      have := inv_abs_det_le h.1
      linarith
    have hB0 : 0 ≤ B := by positivity
    have hs' : |s.re| ≤ |s₀.re| + 1 := by
      have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      have h2 : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re] at h2
      have := abs_sub_abs_le_abs_sub s.re s₀.re
      linarith
    have hj : |(s - (k : ℂ) / 2).re| ≤ j := by
      have e : (s - (k : ℂ) / 2).re = s.re - (k : ℝ) / 2 := by simp
      rw [e]
      have hk2 : 0 ≤ (k : ℝ) / 2 := by positivity
      calc |s.re - (k : ℝ) / 2| ≤ |s.re| + |(k : ℝ) / 2| := abs_sub _ _
        _ = |s.re| + (k : ℝ) / 2 := by rw [abs_of_nonneg hk2]
        _ ≤ |s₀.re| + 1 + (k : ℝ) / 2 := by linarith
        _ ≤ j := Nat.le_ceil _
    have hE : ‖Complex.exp ((s - (k : ℂ) / 2) * (L h : ℂ))‖ ≤ B ^ j := norm_cexp_log_le ha0 hB hj
    have hLb : ‖(L h : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_log_le ha0 hB
    have hF0b : ‖F0 h‖ ≤ Cj * (realHeight h.1 ^ (K' + N' + m * (j + 1)))⁻¹ *
        (C' * realHeight h.1 ^ N') := by
      show ‖jproj k φ (iota m k h) * conj (φ' h)‖ ≤ _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hCj h.1 hy h.2 hκ) (hC' h.1 h.2 hκ) (norm_nonneg _)
        (mul_nonneg hCj0 (by positivity))
    have hfin : ‖F0 h‖ * B ^ (j + 1) ≤ bound h := by
      calc ‖F0 h‖ * B ^ (j + 1) ≤ (Cj * (realHeight h.1 ^ (K' + N' + m * (j + 1)))⁻¹ *
            (C' * realHeight h.1 ^ N')) * B ^ (j + 1) := mul_le_mul_of_nonneg_right hF0b (by positivity)
        _ = bound h := by
            simp only [hbound, hcdef, hBdef]
            rw [mul_pow, pow_add, pow_add, ← pow_mul]
            field_simp
    have hFsb : ‖Fs s h‖ ≤ ‖F0 h‖ * B ^ j := by
      show ‖F0 h * Complex.exp ((s - (k : ℂ) / 2) * (L h : ℂ))‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hE (norm_nonneg _)
    have hB1 : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : (1 : ℝ) ≤ realHeight h.1 ^ m := one_le_pow₀ hH1
      nlinarith
    refine ⟨hFsb.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.le_succ j))
      (norm_nonneg _)).trans hfin), ?_⟩
    have eF' : ‖F' s h‖ = ‖F0 h‖ * (‖Complex.exp ((s - (k : ℂ) / 2) * (L h : ℂ))‖ * ‖(L h : ℂ)‖) :=
      (norm_mul (F0 h) _).trans (congrArg _ (norm_mul _ _))
    rw [eF']
    refine le_trans ?_ hfin
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hE hLb (norm_nonneg _) (by positivity))
      (norm_nonneg (F0 h))
  have hbc : Continuous bound := by
    have h1 : Continuous fun h : AdelicGL m => realHeight h.1 ^ K' :=
      (continuous_realHeight.comp continuous_fst).pow K'
    exact continuous_const.mul (h1.inv₀ fun h => pow_ne_zero _ (by linarith [one_le_realHeight h.1]))
  have hbint : Integrable bound μ := integrableOn_fundA hbc.aestronglyMeasurable (c := c) (K := K')
    (by omega) fun h _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := one_le_realHeight h.1; positivity)]
  have hFs_int : Integrable (Fs s₀) μ := hbint.mono' (hFsc s₀).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_fundA fun h hh =>
      (hkey h hh s₀ (mem_ball_self one_pos)).1)
  have hderiv : ∀ h s, HasDerivAt (fun s => Fs s h) (F' s h) s := by
    intro h s
    have hd : HasDerivAt (fun s : ℂ => (s - (k : ℂ) / 2) * (L h : ℂ)) (L h : ℂ) s := by
      simpa using ((hasDerivAt_id s).sub_const ((k : ℂ) / 2)).mul_const (L h : ℂ)
    exact hd.cexp.const_mul (F0 h)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := Fs) (F' := F')
    (x₀ := s₀) (s := ball s₀ 1) (bound := bound) (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hFsc s).aestronglyMeasurable) hFs_int
    hF'c.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_fundA fun h hh s hs => (hkey h hh s hs).2) hbint
    (Eventually.of_forall fun h s _ => hderiv h s)
  exact key.2.differentiableAt

theorem jpssInt_unfold (H : Subgroup (GL (Fin m) ℚ)) {φ : AdelicGL (m + k) → ℂ}
    {φ' : AdelicGL m → ℂ} (hφ' : IsAutomorphicForm φ') {Wf : AdelicGL m → ℂ}
    (hexp : ∀ h, (Summable fun c : Cos H => Wf (rep c • h)) →
      HasSum (fun c : Cos H => Wf (rep c • h)) (jproj k φ (iota m k h))) (s : ℂ)
    (hm : StronglyMeasurable fun h => Wf h * conj (φ' h) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)))
    (hint : IntegrableOn (fun h => Wf h * conj (φ' h) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ))) (fundH H) (haarA m)) :
    jpssInt m k φ φ' s = ∫ h in fundH H, Wf h * conj (φ' h) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)) ∂haarA m := by
  obtain ⟨hsum, -, he⟩ := integral_unfold (haarA m) H hm hint
  rw [jpssInt, ← he]
  refine integral_congr_ae ?_
  filter_upwards [hsum] with h hs
  have e1 : ∀ c : Cos H, Wf (rep c • h) * conj (φ' (rep c • h)) *
      Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm (rep c • h)) : ℂ)) =
      Wf (rep c • h) * (conj (φ' h) *
        Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ))) := by
    intro c
    rw [smul_def, hφ'.rational, adNorm_mul, adNorm_rationalPoint, one_mul, mul_assoc]
  simp_rw [e1] at hs ⊢
  by_cases hK : conj (φ' h) * Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)) = 0
  · rw [mul_assoc, hK]
    simp
  · have hs' : Summable fun c : Cos H => Wf (rep c • h) := by
      refine (hs.mul_right (conj (φ' h) *
        Complex.exp ((s - (k : ℂ) / 2) * (Real.log (adNorm h) : ℂ)))⁻¹).congr fun c => ?_
      rw [mul_assoc, mul_inv_cancel₀ hK, mul_one]
    rw [tsum_mul_right, (hexp h hs').tsum_eq, mul_assoc]

theorem norm_pow_le_adNorm {V W : Submodule ℂ (Fn m)} (hVW : IsAutomorphicRep V W) (hm : 2 ≤ m)
    {φ : Fn m} (hφ : φ ∈ V) (hc : IsCuspForm φ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ h : AdelicGL m, ‖φ h‖ ^ (2 * m) ≤ C * dfac (adNorm h) ^ N := by
  obtain ⟨N, hN⟩ := cusp_bound hVW hm hφ hc
  obtain ⟨C, hC0, hC⟩ := hN 0
  refine ⟨C, N, hC0, fun h => ?_⟩
  obtain ⟨γ, hγ, -⟩ := existsUnique_smul_mem_fundA h
  have e1 : φ h = φ (γ • h) := by rw [smul_def, (hVW.1 φ hφ).rational]
  have e2 : adNorm h = adNorm (γ • h) := by
    rw [smul_def, adNorm_mul, adNorm_rationalPoint, one_mul]
  have e3 : adNorm (γ • h) = |(((γ • h).1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det| :=
    adNorm_of_mem_Kf hγ.2
  have hv : (Pi.single ⟨0, by omega⟩ (1 : ℤ) : Fin m → ℤ) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp at this
  have key := hC (γ • h).1 (γ • h).2 hγ.2 _ _ hv hv
  rw [pow_zero, mul_one] at key
  rw [e1, e2, e3]
  have hd : dfac |(((γ • h).1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det| =
      dfac (((γ • h).1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det := by
    simp [dfac, sq_abs]
  rw [hd]
  exact key

end jpss

end Selberg.Automorphic.JPSS
