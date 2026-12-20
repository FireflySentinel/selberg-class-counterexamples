module

public import SelbergDefinitions.Positive.Error
public import SelbergOrthogonality.Positive.Mass
public import SelbergOrthogonality.Positive.Reflect
public import SelbergOrthogonality.Positive.Bump

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter

namespace Selberg.Positive

theorem contOn_param {F : ℝ → ℝ → ℝ} {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Set.Icc a b)) :
    ContinuousOn (fun m => ∫ v in a..b, F m v) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : U → ℝ → ℝ := fun m t => F m (Set.projIcc a b hab t)
  have hg : Continuous (Function.uncurry g) := by
    have h1 : Continuous fun p : U × ℝ => ((p.1 : ℝ), ((Set.projIcc a b hab p.2 : ℝ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    exact hF.comp_continuous h1 (fun p => ⟨p.1.2, (Set.projIcc a b hab p.2).2⟩)
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg a b
  refine this.congr fun m => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  simp [g, Set.projIcc_of_mem hab ht]

theorem tsum_geom_pow {α : ℝ} (hα : 0 < α) (j0 : ℕ) :
    HasSum (fun j : ℕ => ((2:ℝ) ^ (j0 + j)) ^ (-α)) (((2:ℝ) ^ j0) ^ (-α) * (1 - (2:ℝ) ^ (-α))⁻¹) := by
  have hr0 : 0 ≤ (2:ℝ) ^ (-α) := by positivity
  have hr1 : (2:ℝ) ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (((2:ℝ) ^ j0) ^ (-α))
  convert h using 1
  funext j
  rw [pow_add, mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_natCast,
    ← rpow_mul (by norm_num), ← rpow_mul (by norm_num), ← rpow_natCast ((2:ℝ) ^ (-α)),
    ← rpow_mul (by norm_num)]
  ring_nf

theorem Bk_pos (j : ℕ) : 0 < Bk j := by unfold Bk; positivity

theorem Bk_le (j : ℕ) : Bk j ≤ (2:ℝ) ^ j :=
  rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)

theorem Kd_nonneg : 0 ≤ Kd := integral_nonneg fun _ => abs_nonneg _

theorem integrable_abs_deriv_kap0 : Integrable fun u => |deriv kap0 u| :=
  (deriv_kap0_continuous.integrable_of_hasCompactSupport deriv_kap0_hasCompactSupport).abs

theorem int_abs_dkap_le {B : ℝ} (hB : 0 < B) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ m in a..b, |deriv kap0 ((c - m) / B)| / B ≤ Kd := by
  have h1 : ∫ m in a..b, |deriv kap0 ((c - m) / B)| / B =
      B⁻¹ * ∫ m in a..b, (fun u => |deriv kap0 (u / B)|) (c - m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun m _ => ?_
    simp only
    ring
  rw [h1, intervalIntegral.integral_comp_sub_left (fun u => |deriv kap0 (u / B)|) c,
    intervalIntegral.integral_comp_div (fun u => |deriv kap0 u|) hB.ne', smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
  have hle : (c - b) / B ≤ (c - a) / B := div_le_div_of_nonneg_right (by linarith) hB.le
  rw [intervalIntegral.integral_of_le hle]
  exact setIntegral_le_integral integrable_abs_deriv_kap0 (Eventually.of_forall fun _ => abs_nonneg _)

theorem wK_zero_left {c : ℕ → ℝ} {ρ : ℝ → ℝ} (j : ℕ) {x t : ℝ} (hx : 0 < x)
    (ht : t ≤ (2:ℝ) ^ j * x) : wK c ρ j x t = 0 := by
  unfold wK
  have h : sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) (fun m => kap0 ((t / x - m) / Bk j)) =
      sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) (fun _ => 0) := by
    refine sInt_congr (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) fun m hm _ => ?_
    refine kap0_zero fun hv => ?_
    have : t / x ≤ (2:ℝ) ^ j := by rwa [div_le_iff₀ hx]
    have := hv.1
    have : (t / x - m) / Bk j < 0 := div_neg_of_neg_of_pos (by linarith) (Bk_pos j)
    linarith
  rw [h]
  simp [sInt]

theorem wK_zero_right {c : ℕ → ℝ} {ρ : ℝ → ℝ} (j : ℕ) {x t : ℝ} (hx : 0 < x)
    (ht : 3 * (2:ℝ) ^ j * x ≤ t) : wK c ρ j x t = 0 := by
  unfold wK
  have h : sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) (fun m => kap0 ((t / x - m) / Bk j)) =
      sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) (fun _ => 0) := by
    refine sInt_congr (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) fun m _ hm => ?_
    refine kap0_zero fun hv => ?_
    have h3 : 3 * (2:ℝ) ^ j ≤ t / x := by rwa [le_div_iff₀ hx]
    have hm2 : m ≤ 2 * (2:ℝ) ^ j := by rw [pow_succ] at hm; linarith
    have hB := Bk_le j
    have hBp := Bk_pos j
    have : 1 ≤ (t / x - m) / Bk j := by rw [le_div_iff₀ hBp]; linarith
    linarith [hv.2]
  rw [h]
  simp [sInt]

theorem abs_wK_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (j : ℕ) {x : ℝ} (hx : 0 < x)
    (t : ℝ) : |wK c ρ j x t| ≤ 2 * K * (K0 + Kd) * x⁻¹ * ((2:ℝ) ^ j) ^ (-(1/10 : ℝ)) := by
  have hK := h.K_nonneg
  set M : ℝ := (2:ℝ) ^ j
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by linarith
  have hB := Bk_pos j
  have h2M : (2:ℝ) ^ (j + 1) = 2 * M := by rw [pow_succ]; ring
  set φ : ℝ → ℝ := fun m => kap0 ((t / x - m) / Bk j)
  set φ' : ℝ → ℝ := fun m => deriv kap0 ((t / x - m) / Bk j) * (-1 / Bk j)
  have hφ : ∀ m ∈ Set.Icc M (2 * M), HasDerivAt φ (φ' m) m := by
    intro m _
    have h1 : HasDerivAt (fun m : ℝ => (t / x - m) / Bk j) (-1 / Bk j) m := by
      simpa using ((hasDerivAt_id m).const_sub (t / x)).div_const (Bk j)
    exact (hasDerivAt_kap0 _).comp m h1
  have hφ' : ContinuousOn φ' (Set.Icc M (2 * M)) := by
    unfold φ'
    exact ((deriv_kap0_continuous.comp (by fun_prop)).mul continuous_const).continuousOn
  have hS : ∀ s ∈ Set.Icc M (2 * M), |cumul c ρ M s| ≤ K * (2 * M) ^ (4/5 : ℝ) := by
    intro s hs
    refine (h.cum M s hM0.le hs.1).trans ?_
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ (by norm_num)) hK
    exact max_le (by linarith) hs.2
  have hmain := abs_sInt_le h.cont hM0 (by linarith) hφ hφ' hS
  have hvar : ∫ s in M..2 * M, |φ' s| ≤ Kd := by
    have : ∀ s, |φ' s| = |deriv kap0 ((t / x - s) / Bk j)| / Bk j := by
      intro s
      simp only [φ', abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hB]
      ring
    simp only [this]
    exact int_abs_dkap_le hB _ (by linarith)
  have hend : |φ (2 * M)| ≤ K0 := abs_kap0_le _
  have hsInt : |sInt c ρ M (2 * M) φ| ≤ K * (2 * M) ^ (4/5 : ℝ) * (K0 + Kd) := by
    refine hmain.trans ?_
    gcongr
  have hBM : Bk j = M ^ (9/10 : ℝ) := rfl
  unfold wK
  rw [h2M, abs_mul, abs_inv, abs_of_pos (mul_pos hx hB)]
  have hpow : (2 * M) ^ (4/5 : ℝ) / M ^ (9/10 : ℝ) ≤ 2 * M ^ (-(1/10 : ℝ)) := by
    rw [mul_rpow (by norm_num) hM0.le, div_le_iff₀ (by positivity)]
    have h2 : (2:ℝ) ^ (4/5 : ℝ) ≤ 2 := by
      calc (2:ℝ) ^ (4/5 : ℝ) ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have h3 : M ^ (4/5 : ℝ) = M ^ (-(1/10 : ℝ)) * M ^ (9/10 : ℝ) := by
      rw [← rpow_add hM0]; norm_num
    rw [h3]
    have : 0 ≤ M ^ (-(1/10 : ℝ)) * M ^ (9/10 : ℝ) := by positivity
    nlinarith
  have hK0 : 0 ≤ K0 + Kd := add_nonneg K0_nonneg Kd_nonneg
  calc (x * Bk j)⁻¹ * |sInt c ρ M (2 * M) φ| ≤ (x * Bk j)⁻¹ * (K * (2 * M) ^ (4/5 : ℝ) * (K0 + Kd)) := by
        gcongr
    _ = K * (K0 + Kd) * x⁻¹ * ((2 * M) ^ (4/5 : ℝ) / M ^ (9/10 : ℝ)) := by
        rw [hBM, mul_inv]; ring
    _ ≤ K * (K0 + Kd) * x⁻¹ * (2 * M ^ (-(1/10 : ℝ))) := by gcongr
    _ = 2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ)) := by ring

theorem SM.abs_sInt_block_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {M : ℝ}
    (hM : 1 ≤ M) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Set.Icc M (2 * M))) {S : ℝ}
    (hφb : ∀ m, M < m → m ≤ 2 * M → |φ m| ≤ S) :
    |sInt c ρ M (2 * M) φ| ≤ 2 * K * (2 * M) ^ (1 + 1/100 : ℝ) * S := by
  have hK := h.K_nonneg
  have hM0 : 0 < M := by linarith
  have hS : 0 ≤ S := (abs_nonneg _).trans (hφb (2 * M) (by linarith) le_rfl)
  have hρc : ContinuousOn ρ (Set.Icc M (2 * M)) := h.cont.mono fun m hm => hM0.trans_le hm.1
  have hu : Set.uIcc M (2 * M) = Set.Icc M (2 * M) := Set.uIcc_of_le (by linarith)
  have hi1 : IntervalIntegrable (fun m => ρ m * φ m) volume M (2 * M) :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hρc.mul hφc)
  have hi2 : IntervalIntegrable (fun m => |ρ m| * S) volume M (2 * M) :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hρc.abs.mul continuousOn_const)
  refine (abs_sInt_le_abs (by linarith) hi1 hi2 hφb).trans ?_
  have h2M : (2 * M) ^ (1 + 1/100 : ℝ) = (2 * M) * (2 * M) ^ (1/100 : ℝ) := by
    rw [rpow_add (by linarith), rpow_one]
  have hsum : ∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, |c n| * S ≤ (M + 1) * (K * (2 * M) ^ (1/100 : ℝ) * S) := by
    have hb : ∀ n ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, |c n| * S ≤ K * (2 * M) ^ (1/100 : ℝ) * S := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hnP : (n:ℝ) ≤ 2 * M := (Nat.le_floor_iff (by linarith)).mp hn.2
      refine mul_le_mul_of_nonneg_right ((h.coef' n (by omega)).trans ?_) hS
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hnP (by norm_num)) hK
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc := card_Ioc_floor_le hM0.le (by linarith : M ≤ 2 * M)
    have : 0 ≤ K * (2 * M) ^ (1/100 : ℝ) * S := by positivity
    nlinarith
  have hint : ∫ m in M..2 * M, |ρ m| * S ≤ M * (K * (2 * M) ^ (1/100 : ℝ) * S) := by
    calc ∫ m in M..2 * M, |ρ m| * S ≤ ∫ m in M..2 * M, K * (2 * M) ^ (1/100 : ℝ) * S := by
          refine intervalIntegral.integral_mono_on (by linarith) hi2 intervalIntegrable_const ?_
          intro m hm
          have hm1 : 1 ≤ m := hM.trans hm.1
          refine mul_le_mul_of_nonneg_right ((h.dens1' m hm1).trans ?_) hS
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) hm.2 (by norm_num)) hK
      _ = M * (K * (2 * M) ^ (1/100 : ℝ) * S) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h2M]
  have : 0 ≤ K * (2 * M) ^ (1/100 : ℝ) * S := by positivity
  nlinarith

def fpart (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, f t * wK c ρ j x t

theorem abs_fpart_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ}
    (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    |fpart c ρ j f x| ≤ 2 * K * (K0 + Kd) * 3 ^ varpi * x ^ (-1 + varpi) *
      ((2:ℝ) ^ j) ^ (varpi - 1/10) * N0 f := by
  have hK := h.K_nonneg
  set M : ℝ := (2:ℝ) ^ j
  have hM0 : 0 < M := by positivity
  set C' : ℝ := 2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ)) * (3 * M * x) ^ varpi
  have hC' : 0 ≤ C' := by
    have := K0_nonneg; have := Kd_nonneg
    positivity
  have hpt : ∀ t ∈ Set.Ioi (0:ℝ), ‖f t * wK c ρ j x t‖ ≤ C' * (|f t| * t ^ (-varpi)) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt t (M * x) with h1 | h1
    · rw [wK_zero_left j hx h1, abs_zero, mul_zero]; positivity
    rcases le_or_gt (3 * M * x) t with h2 | h2
    · rw [wK_zero_right j hx h2, abs_zero, mul_zero]; positivity
    have hw := abs_wK_le h j hx t
    have h3 : 1 ≤ (3 * M * x) ^ varpi * t ^ (-varpi) := by
      rw [rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact rpow_le_rpow ht0.le h2.le varpi_pos.le
    calc |f t| * |wK c ρ j x t| ≤ |f t| * (2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ ≤ |f t| * (2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) *
            ((3 * M * x) ^ varpi * t ^ (-varpi)) := by
          have : 0 ≤ |f t| * (2 * K * (K0 + Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) := by
            have := K0_nonneg; have := Kd_nonneg; positivity
          nlinarith
      _ = C' * (|f t| * t ^ (-varpi)) := by unfold C'; ring
  have hle : |fpart c ρ j f x| ≤ ∫ t in Set.Ioi 0, C' * (|f t| * t ^ (-varpi)) := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hf.2.const_mul C')
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt))
  rw [MeasureTheory.integral_const_mul] at hle
  refine hle.trans (le_of_eq ?_)
  unfold C' N0
  rw [mul_rpow (by positivity) hx.le, mul_rpow (by norm_num) hM0.le]
  have e1 : x⁻¹ * x ^ varpi = x ^ (-1 + varpi) := by
    rw [rpow_add hx, rpow_neg_one]
  have e2 : M ^ (-(1/10 : ℝ)) * M ^ varpi = M ^ (varpi - 1/10) := by
    rw [← rpow_add hM0]; ring_nf
  rw [← e1, ← e2]
  ring

def AR (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) : ℝ := ampR d Q * (∫ t, jb (kapR d) t) * N0 f

theorem AR_nonneg (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (f : ℝ → ℝ) : 0 ≤ AR d Q f := by
  unfold AR
  have := ampR_nonneg d hQ
  have := N0_nonneg f
  have : 0 ≤ ∫ t, jb (kapR d) t := integral_nonneg fun t => jb_nonneg _ t
  positivity

theorem abs_Rop_mul_le (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ} (hf : N0OK f)
    {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    |Rop d Q f (m * x)| ≤ AR d Q f * x ^ (-varpi) * m ^ (-varpi) := by
  refine (abs_Rop_le d hQ hd hf (mul_pos hm hx)).trans (le_of_eq ?_)
  rw [mul_rpow hm.le hx.le]
  unfold AR
  ring

theorem continuousOn_Rop_mul (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun m => Rop d Q f (m * x)) (Set.Ioi 0) :=
  (continuousOn_Rop d hQ hd hf).comp (continuous_id.mul continuous_const).continuousOn
    fun _ hm => mul_pos hm hx

theorem abs_Ws_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (_hβ0 : 0 ≤ β) (hβ : β < 1/2)
    (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ}
    (hx : 0 < x) :
    |Ws d Q c ρ j0 f x| ≤ AR d Q f * x ^ (-varpi) * (K * (2 + 1 / (1 - β - varpi))) *
      ((2:ℝ) ^ j0) ^ (1 + 1/100 : ℝ) := by
  have hA := AR_nonneg d hQ f
  set P : ℝ := (2:ℝ) ^ j0
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hs : varpi + β < 1 := by have := varpi_lt; linarith
  set G : ℝ → ℝ := fun m => AR d Q f * x ^ (-varpi) * m ^ (-varpi)
  have hGc : ContinuousOn G (Set.Ioi 0) := fun m hm =>
    (continuousAt_const.mul (continuousAt_rpow_const m (-varpi) (Or.inl (ne_of_gt hm)))).continuousWithinAt
  have hGb : ∀ m : ℝ, 0 < m → |G m| ≤ (AR d Q f * x ^ (-varpi)) * m ^ (-varpi) := fun m hm => by
    rw [abs_of_nonneg (by positivity)]
  have hi1 := h.intInt varpi_pos.le hs (continuousOn_Rop_mul d hQ hd hf hx)
    (fun m hm => abs_Rop_mul_le d hQ hd hf hx hm) (by linarith : (0:ℝ) ≤ P)
  have hi2 := h.absInt varpi_pos.le hs hGc hGb (by linarith : (0:ℝ) ≤ P)
  have hmain := abs_sInt_le_abs (c := c) (by linarith : (0:ℝ) ≤ P) hi1 hi2
    (fun m hm _ => abs_Rop_mul_le d hQ hd hf hx hm)
  have hmass := h.mass0 varpi_pos.le hs hP
  unfold Ws
  rw [abs_neg]
  refine hmain.trans ?_
  have e : ∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * G n + ∫ m in (0:ℝ)..P, |ρ m| * G m =
      AR d Q f * x ^ (-varpi) * (∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-varpi) +
        ∫ m in (0:ℝ)..P, |ρ m| * m ^ (-varpi)) := by
    rw [mul_add, mul_sum, ← intervalIntegral.integral_const_mul]
    congr 1
    · exact sum_congr rfl fun n _ => by unfold G; ring
    · exact intervalIntegral.integral_congr fun m _ => by unfold G; ring
  rw [e]
  calc AR d Q f * x ^ (-varpi) * (∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-varpi) +
        ∫ m in (0:ℝ)..P, |ρ m| * m ^ (-varpi))
      ≤ AR d Q f * x ^ (-varpi) * (K * (2 + 1 / (1 - β - varpi)) * P ^ (1 + 1/100 : ℝ)) := by
        gcongr
    _ = _ := by ring

def ARJ (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) : ℝ := ampR d Q * N0 f * ∫ t, jb (kapR d - JJ) t

theorem ARJ_nonneg (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (f : ℝ → ℝ) : 0 ≤ ARJ d Q f := by
  unfold ARJ
  have := ampR_nonneg d hQ
  have := N0_nonneg f
  have : 0 ≤ ∫ t, jb (kapR d - JJ) t := integral_nonneg fun t => jb_nonneg _ t
  positivity

theorem RPoly_zero (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    RPoly d Q f JJ y 0 = (linePoly (coefR d Q f) y 0).re := by
  unfold RPoly
  rw [Finset.sum_eq_single_of_mem 0 (by simp [JJ])]
  · simp
  · intro b _ hb
    rw [zero_pow hb, mul_zero]

theorem Rop_eq_linePoly (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {y : ℝ} (hy : 0 < y) : Rop d Q f y = (linePoly (coefR d Q f) y 0).re := by
  have h := Rop_taylor d hQ hd hf hy (le_refl 0)
  rw [zero_pow (by norm_num [JJ]), mul_zero, zero_mul, add_zero] at h
  rw [← RPoly_zero]
  have := abs_nonpos_iff.mp h
  linarith

theorem smooth_RPoly (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (y b : ℝ) :
    ∫ v in (0:ℝ)..1, kap0 v * RPoly d Q f JJ y (b * v) = (linePoly (coefR d Q f) y 0).re := by
  unfold RPoly
  have e : ∀ v, kap0 v * ∑ j ∈ range JJ, (linePoly (coefR d Q f) y j).re * (b * v) ^ j =
      ∑ j ∈ range JJ, ((linePoly (coefR d Q f) y j).re * b ^ j) * (kap0 v * v ^ j) := by
    intro v
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
    rw [Finset.sum_eq_single_of_mem 0 (by simp [JJ])]
    · rw [pow_zero, mul_one]
      have := kap0_integral
      simp only [pow_zero, mul_one]
      rw [this, mul_one]
    · intro k hk hk0
      rw [kap0_vanish (Nat.one_le_iff_ne_zero.mpr hk0) (Finset.mem_range.mp hk), mul_zero]
  · intro k _
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_const.mul (kap0_contDiff.continuous.mul (continuous_pow k))).continuousOn

theorem abs_inner_le (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) :
    |(∫ v in (0:ℝ)..1, kap0 v * Rop d Q f (y + b * v)) - Rop d Q f y| ≤
      K0 * ARJ d Q f * b ^ JJ * y ^ (-varpi - JJ) := by
  have hd1 : 1 < kapR d := by have : (0:ℝ) ≤ JJ := Nat.cast_nonneg _; linarith
  have hR := continuousOn_Rop d hQ hd1 hf
  have hc1 : ContinuousOn (fun v => kap0 v * Rop d Q f (y + b * v)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine kap0_contDiff.continuous.continuousOn.mul ?_
    refine hR.comp (by fun_prop) fun v hv => ?_
    show 0 < y + b * v
    have := hv.1
    positivity
  have hc2 : ContinuousOn (fun v => kap0 v * RPoly d Q f JJ y (b * v)) (Set.uIcc 0 1) := by
    refine kap0_contDiff.continuous.continuousOn.mul ?_
    unfold RPoly
    fun_prop
  rw [Rop_eq_linePoly d hQ hd hf hy, ← smooth_RPoly d Q f y b,
    ← intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable]
  have hA := ARJ_nonneg d hQ f
  calc |∫ v in (0:ℝ)..1, (kap0 v * Rop d Q f (y + b * v) - kap0 v * RPoly d Q f JJ y (b * v))|
      ≤ ∫ v in (0:ℝ)..1, K0 * ARJ d Q f * b ^ JJ * y ^ (-varpi - JJ) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ intervalIntegrable_const
        refine Eventually.of_forall fun v hv => ?_
        have hv0 : 0 ≤ v := hv.1.le
        have hv1 : v ≤ 1 := hv.2
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        have ht := Rop_taylor d hQ hd hf hy (mul_nonneg hb hv0)
        have hbv : (b * v) ^ JJ ≤ b ^ JJ := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv0 hv1)
        calc |kap0 v| * |Rop d Q f (y + b * v) - RPoly d Q f JJ y (b * v)|
            ≤ K0 * (ampR d Q * N0 f * (∫ t, jb (kapR d - JJ) t) * (b * v) ^ JJ * y ^ (-varpi - JJ)) :=
              mul_le_mul (abs_kap0_le v) ht (abs_nonneg _) K0_nonneg
          _ ≤ K0 * (ampR d Q * N0 f * (∫ t, jb (kapR d - JJ) t) * b ^ JJ * y ^ (-varpi - JJ)) := by
              have := ARJ_nonneg d hQ f
              unfold ARJ at this
              gcongr
              exact K0_nonneg
          _ = K0 * ARJ d Q f * b ^ JJ * y ^ (-varpi - JJ) := by unfold ARJ; ring
    _ = K0 * ARJ d Q f * b ^ JJ * y ^ (-varpi - JJ) := by simp

theorem continuousOn_inner (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {B x : ℝ} (hB : 0 ≤ B) (hx : 0 < x) :
    ContinuousOn (fun m => (∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + B * v) * x)) -
      Rop d Q f (m * x)) (Set.Ioi 0) := by
  refine ContinuousOn.sub ?_ (continuousOn_Rop_mul d hQ hd hf hx)
  refine contOn_param (F := fun m v => kap0 v * Rop d Q f ((m + B * v) * x)) zero_le_one ?_
  refine (kap0_contDiff.continuous.comp continuous_snd).continuousOn.mul ?_
  refine (continuousOn_Rop d hQ hd hf).comp (by fun_prop) fun p hp => ?_
  obtain ⟨h1, h2⟩ := hp
  have h1' : 0 < p.1 := h1
  have : 0 ≤ p.2 := h2.1
  show 0 < (p.1 + B * p.2) * x
  positivity

theorem abs_rpart_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ}
    (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ}
    (hx : 0 < x) :
    |rpart d Q c ρ j f x| ≤ 8 * K * K0 * ARJ d Q f * x ^ (-varpi) * ((2:ℝ) ^ j) ^ (-(5/2 : ℝ)) := by
  have hd1 : 1 < kapR d := by have : (0:ℝ) ≤ JJ := Nat.cast_nonneg _; linarith
  have hK := h.K_nonneg
  have hA := ARJ_nonneg d hQ f
  set M : ℝ := (2:ℝ) ^ j
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by linarith
  have hB := Bk_pos j
  have h2M : (2:ℝ) ^ (j + 1) = 2 * M := by rw [pow_succ]; ring
  set S : ℝ := K0 * ARJ d Q f * (Bk j * x) ^ JJ * (M * x) ^ (-varpi - JJ)
  have hpt : ∀ m, M < m → m ≤ 2 * M →
      |(∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + Bk j * v) * x)) - Rop d Q f (m * x)| ≤ S := by
    intro m hm _
    have hm0 : 0 < m := hM0.trans hm
    have e : ∀ v, (m + Bk j * v) * x = m * x + Bk j * x * v := fun v => by ring
    simp only [e]
    refine (abs_inner_le d hQ hd hf (mul_pos hm0 hx) (by positivity)).trans ?_
    unfold S
    refine mul_le_mul_of_nonneg_left ?_ (by have := K0_nonneg; positivity)
    exact rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_right hm.le hx.le) (by
        have : (0:ℝ) ≤ JJ := Nat.cast_nonneg _
        linarith [varpi_pos])
  have hcont := (continuousOn_inner d hQ hd1 hf hB.le hx).mono
    (fun m (hm : m ∈ Set.Icc M (2 * M)) => (hM0.trans_le hm.1 : (0:ℝ) < m))
  have hmain := h.abs_sInt_block_le hM1 hcont hpt
  unfold rpart
  rw [h2M]
  refine hmain.trans ?_
  have hBM : Bk j = M ^ (9/10 : ℝ) := rfl
  have eS : S = K0 * ARJ d Q f * x ^ (-varpi) * M ^ (-(JJ:ℝ) / 10 - varpi) := by
    unfold S
    rw [hBM, mul_pow, mul_rpow hM0.le hx.le, ← rpow_natCast (M ^ (9/10 : ℝ)), ← rpow_mul hM0.le,
      rpow_sub hx, rpow_sub hM0, rpow_neg hx.le, rpow_neg hM0.le, rpow_natCast, rpow_natCast]
    rw [show -(JJ:ℝ) / 10 - varpi = 9/10 * JJ - JJ - varpi by ring, rpow_sub hM0, rpow_sub hM0,
      rpow_natCast]
    field_simp
  rw [eS]
  have hJJ : (JJ:ℝ) = 40 := by norm_num [JJ]
  rw [hJJ]
  have e2 : (2 * M) ^ (1 + 1/100 : ℝ) = 2 ^ (1 + 1/100 : ℝ) * M ^ (1 + 1/100 : ℝ) :=
    mul_rpow (by norm_num) hM0.le
  have h2 : (2:ℝ) ^ (1 + 1/100 : ℝ) ≤ 4 := by
    calc (2:ℝ) ^ (1 + 1/100 : ℝ) ≤ 2 ^ (2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have e3 : M ^ (1 + 1/100 : ℝ) * M ^ (-(40:ℝ) / 10 - varpi) ≤ M ^ (-(5/2 : ℝ)) := by
    rw [← rpow_add hM0]
    exact rpow_le_rpow_of_exponent_le hM1 (by norm_num [varpi])
  rw [e2]
  have hX : 0 ≤ x ^ (-varpi) := by positivity
  have hK0 := K0_nonneg
  calc 2 * K * (2 ^ (1 + 1/100 : ℝ) * M ^ (1 + 1/100 : ℝ)) *
        (K0 * ARJ d Q f * x ^ (-varpi) * M ^ (-(40:ℝ) / 10 - varpi))
      = 2 * K * 2 ^ (1 + 1/100 : ℝ) * (K0 * ARJ d Q f * x ^ (-varpi)) *
          (M ^ (1 + 1/100 : ℝ) * M ^ (-(40:ℝ) / 10 - varpi)) := by ring
    _ ≤ 2 * K * 4 * (K0 * ARJ d Q f * x ^ (-varpi)) * M ^ (-(5/2 : ℝ)) := by
        gcongr
    _ = 8 * K * K0 * ARJ d Q f * x ^ (-varpi) * M ^ (-(5/2 : ℝ)) := by ring

def Wl (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  fpart c ρ j f x + rpart d Q c ρ j f x

def Et (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j0 : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Ws d Q c ρ j0 f x + ∑' j, Wl d Q c ρ (j0 + j) f x

def cF (K : ℝ) : ℝ := 2 * K * (K0 + Kd) * 3 ^ varpi * (1 - (2:ℝ) ^ (-(1/10 - varpi)))⁻¹

def cR (K : ℝ) : ℝ := 8 * K * K0 * (1 - (2:ℝ) ^ (-(5/2 : ℝ)))⁻¹

theorem geom_inv_pos {α : ℝ} (hα : 0 < α) : 0 < (1 - (2:ℝ) ^ (-α))⁻¹ := by
  have : (2:ℝ) ^ (-α) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have : 0 < 1 - (2:ℝ) ^ (-α) := by linarith
  positivity

theorem cS_nonneg {β K : ℝ} (hK : 0 ≤ K) (hβ : β < 1/2) : 0 ≤ cS β K := by
  unfold cS
  have : 0 < 1 - β - varpi := by have := varpi_lt; linarith
  positivity

theorem tsum_Wl_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ}
    (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ}
    (hx : 0 < x) :
    Summable (fun j => Wl d Q c ρ (j0 + j) f x) ∧
      |∑' j, Wl d Q c ρ (j0 + j) f x| ≤
        cF K * N0 f * x ^ (-1 + varpi) * ((2:ℝ) ^ j0) ^ (-(1/10 - varpi)) +
        cR K * ARJ d Q f * x ^ (-varpi) * ((2:ℝ) ^ j0) ^ (-(5/2 : ℝ)) := by
  have hK := h.K_nonneg
  set a : ℝ := 2 * K * (K0 + Kd) * 3 ^ varpi * x ^ (-1 + varpi) * N0 f
  set b : ℝ := 8 * K * K0 * ARJ d Q f * x ^ (-varpi)
  have hF := (tsum_geom_pow (α := 1/10 - varpi) (by norm_num [varpi]) j0).mul_left a
  have hR := (tsum_geom_pow (α := 5/2) (by norm_num) j0).mul_left b
  have hS := hF.add hR
  have hb : ∀ j, ‖Wl d Q c ρ (j0 + j) f x‖ ≤
      a * ((2:ℝ) ^ (j0 + j)) ^ (-(1/10 - varpi)) + b * ((2:ℝ) ^ (j0 + j)) ^ (-(5/2 : ℝ)) := by
    intro j
    rw [Real.norm_eq_abs, Wl]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_fpart_le h (j0 + j) hf hx).trans (le_of_eq ?_)
      unfold a
      rw [show varpi - 1/10 = -(1/10 - varpi) by ring]
      ring
    · exact (abs_rpart_le h d hQ hd (j0 + j) hf hx).trans (le_of_eq (by unfold b; ring))
  have hsum : Summable (fun j => Wl d Q c ρ (j0 + j) f x) :=
    Summable.of_norm_bounded hS.summable hb
  refine ⟨hsum, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine (hsum.norm.tsum_le_tsum hb hS.summable).trans (le_of_eq ?_)
  rw [hS.tsum_eq]
  unfold a b cF cR
  ring

end Selberg.Positive
