module

public import SelbergOrthogonality.Positive.R0Cut
public import SelbergOrthogonality.Positive.SB
public import SelbergOrthogonality.Positive.SBSA

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Selberg.Positive

section TestFnLemmas

variable {Z N : ℝ} {f f' : ℝ → ℝ}

theorem TestFn.N_nonneg (hf : TestFn Z N f f') : 0 ≤ N :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hf.bound 1 one_pos)

theorem TestFn.eventually_zero (hf : TestFn Z N f f') {x : ℝ} (hxs : x < Z ∨ 4 * Z < x) :
    f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  rcases hxs with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy using hf.supp y (Or.inl hy)
  · filter_upwards [Ioi_mem_nhds h] with y hy using hf.supp y (Or.inr hy)

theorem TestFn.deriv_zero (hf : TestFn Z N f f') {x : ℝ} (hx : 0 < x)
    (hxs : x < Z ∨ 4 * Z < x) : f' x = 0 :=
  (hf.hasDeriv x hx).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hf.eventually_zero hxs))

theorem TestFn.continuous (hf : TestFn Z N f f') (hZ : 0 < Z) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_ge 0 x with hx | hx
  · exact (hf.hasDeriv x hx).continuousAt
  · exact continuousAt_const.congr (hf.eventually_zero (Or.inl (by linarith))).symm

theorem TestFn.abs_deriv_le (hf : TestFn Z N f f') {x : ℝ} (hx : 0 < x) : |f' x| ≤ N / x := by
  have hb := hf.bound x hx
  rw [abs_mul, abs_of_pos hx] at hb
  rw [le_div_iff₀ hx, mul_comm]
  linarith [abs_nonneg (f x)]

theorem TestFn.abs_deriv_le_Z (hf : TestFn Z N f f') (hZ : 0 < Z) {x : ℝ} (hx : 0 < x) :
    |f' x| ≤ N / Z := by
  have hN := div_nonneg hf.N_nonneg hZ.le
  rcases lt_or_ge x Z with h1 | h1
  · rw [hf.deriv_zero hx (Or.inl h1), abs_zero]; exact hN
  exact (hf.abs_deriv_le hx).trans (div_le_div_of_nonneg_left hf.N_nonneg hZ h1)

theorem TestFn.abs_le (hf : TestFn Z N f f') {x : ℝ} (hx : 0 < x) : |f x| ≤ N := by
  linarith [hf.bound x hx, abs_nonneg (x * f' x)]

end TestFnLemmas

section SBTest

variable {Z N : ℝ} {f f' : ℝ → ℝ} {c : ℕ → ℝ} {ρ : ℝ → ℝ}

theorem SB_test (hf : TestFn Z N f f') {y a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hay : a * y < Z) (hby : 4 * Z < b * y) (hy : 0 < y) :
    SB c ρ f y = sInt c ρ a b (fun m => f (m * y)) := by
  unfold SB sInt
  congr 1
  · refine tsum_eq_sum fun n hn => ?_
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with hn | hn
    · have h1 : (n : ℝ) ≤ a := (Nat.cast_le.mpr hn).trans (Nat.floor_le ha.le)
      rw [hf.supp _ (Or.inl (by nlinarith)), mul_zero]
    · have h1 : b < n := (Nat.floor_lt (by linarith)).mp hn
      rw [hf.supp _ (Or.inr (by nlinarith)), mul_zero]
  · rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun m hm => lt_trans ha hm.1) fun m hm => ?_
    have hm0 : (0 : ℝ) < m := hm.1
    have hm1 : ¬ (a < m ∧ m ≤ b) := hm.2
    rw [not_and_or, not_lt, not_le] at hm1
    rcases hm1 with h | h
    · rw [hf.supp _ (Or.inl (by nlinarith)), mul_zero]
    · rw [hf.supp _ (Or.inr (by nlinarith)), mul_zero]

theorem test_hasDerivAt (hf : TestFn Z N f f') {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun m => f (m * y)) (f' (t * y) * y) t :=
  (hf.hasDeriv (t * y) (mul_pos ht hy)).comp t (hasDerivAt_mul_const y)

theorem test_deriv_cont (hf : TestFn Z N f f') {y : ℝ} (hy : 0 < y) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => f' (t * y) * y) (Icc a b) :=
  (hf.cont.comp (continuous_id.mul continuous_const).continuousOn fun _ ht =>
    mul_pos (lt_of_lt_of_le ha ht.1) hy).mul continuousOn_const

theorem test_int_deriv_le (hf : TestFn Z N f f') (hZ : 0 < Z) {y a b : ℝ} (hy : 0 < y)
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, |f' (t * y) * y| ≤ (b - a) * (N * y / Z) := by
  have hc := (test_deriv_cont hf hy ha (b := b)).abs
  have h := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => N * y / Z) volume a b) fun t ht => by
      rw [abs_mul, abs_of_pos hy]
      have := hf.abs_deriv_le_Z hZ (mul_pos (lt_of_lt_of_le ha ht.1) hy)
      calc |f' (t * y)| * y ≤ N / Z * y := mul_le_mul_of_nonneg_right this hy.le
        _ = N * y / Z := by ring
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

theorem abs_sInt_test (hρc : ContinuousOn ρ (Ioi 0)) (hf : TestFn Z N f f') (hZ : 0 < Z)
    {y a b S : ℝ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b) (hby : 4 * Z < b * y) (hS0 : 0 ≤ S)
    (hS : ∀ t ∈ Icc a b, |cumul c ρ a t| ≤ S) :
    |sInt c ρ a b (fun m => f (m * y))| ≤ S * ((b - a) * (N * y / Z)) := by
  refine (abs_sInt_le hρc ha hab (fun t ht => test_hasDerivAt hf hy (lt_of_lt_of_le ha ht.1))
    (test_deriv_cont hf hy ha) hS).trans ?_
  rw [hf.supp _ (Or.inr hby), abs_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (test_int_deriv_le hf hZ hy ha hab) hS0

theorem SB_test_le {ε β K : ℝ} (h : SM c ρ ε β K) (hf : TestFn Z N f f') (hZ : 0 < Z) {y : ℝ}
    (hy : 0 < y) : |SB c ρ f y| ≤ 5 * K * N * max 1 (5 * Z / y) ^ (4 / 5 : ℝ) := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have ha : 0 < Z / (2 * y) := by positivity
  have hab : Z / (2 * y) ≤ 5 * Z / y := by
    rw [div_le_div_iff₀ (by positivity) hy]; nlinarith
  have hay : Z / (2 * y) * y < Z := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hy.ne']; linarith
  have hby : 4 * Z < 5 * Z / y * y := by rw [div_mul_cancel₀ _ hy.ne']; linarith
  have hM : 0 ≤ max 1 (5 * Z / y) ^ (4 / 5 : ℝ) := by positivity
  rw [SB_test hf ha hab hay hby hy]
  refine (abs_sInt_test (S := K * max 1 (5 * Z / y) ^ (4 / 5 : ℝ)) h.cont hf hZ hy ha hab hby
    (by positivity) fun t ht => ?_).trans ?_
  · refine (h.cum _ t ha.le ht.1).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow (by positivity) (max_le_max le_rfl ht.2) (by norm_num)
  · have e : (5 * Z / y - Z / (2 * y)) * (N * y / Z) = 9 / 2 * N := by
      field_simp; ring
    rw [e]
    nlinarith [mul_nonneg hK hM, mul_nonneg (mul_nonneg hK hM) hN]

theorem abs_cumul_small {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1) {a t : ℝ} (ha : 0 < a)
    (hat : a ≤ t) (ht : t < 1) : |cumul c ρ a t| ≤ K / (1 - β) * t ^ (1 - β) := by
  have hK := h.K_nonneg
  have hft : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  have hfa : ⌊a⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  unfold cumul
  rw [hft, hfa, Finset.Ioc_self, Finset.sum_empty, zero_sub, abs_neg]
  have hint : IntervalIntegrable (fun m : ℝ => K * m ^ (-β)) volume a t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  have h1 : ‖∫ m in a..t, ρ m‖ ≤ ∫ m in a..t, K * m ^ (-β) :=
    intervalIntegral.norm_integral_le_of_norm_le hat (Eventually.of_forall fun m hm => by
      rw [Real.norm_eq_abs]
      exact h.dens0 m (lt_trans ha hm.1) (by linarith [hm.2])) hint
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have e : -β + 1 = 1 - β := by ring
  rw [e]
  have h2 : 0 ≤ a ^ (1 - β) := by positivity
  have h3 : 0 < 1 - β := by linarith
  rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv]
  have h4 : K * (t ^ (1 - β) - a ^ (1 - β)) ≤ K * t ^ (1 - β) := by nlinarith
  nlinarith [inv_pos.mpr h3]

theorem SB_test_far {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1) (hf : TestFn Z N f f')
    (hZ : 0 < Z) {y : ℝ} (hy : 5 * Z < y) :
    |SB c ρ f y| ≤ 5 * K * N / (1 - β) * (5 * Z / y) ^ (1 - β) := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have hy0 : 0 < y := by linarith
  have ha : 0 < Z / (2 * y) := by positivity
  have hab : Z / (2 * y) ≤ 5 * Z / y := by
    rw [div_le_div_iff₀ (by positivity) hy0]; nlinarith
  have hay : Z / (2 * y) * y < Z := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hy0.ne']; linarith
  have hby : 4 * Z < 5 * Z / y * y := by rw [div_mul_cancel₀ _ hy0.ne']; linarith
  have hb1 : 5 * Z / y < 1 := by rw [div_lt_one hy0]; exact hy
  have h3 : 0 < 1 - β := by linarith
  have hM : 0 ≤ K / (1 - β) * (5 * Z / y) ^ (1 - β) := by positivity
  rw [SB_test hf ha hab hay hby hy0]
  refine (abs_sInt_test h.cont hf hZ hy0 ha hab hby hM fun t ht => ?_).trans ?_
  · refine (abs_cumul_small h hβ ha ht.1 (lt_of_le_of_lt ht.2 hb1)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 h3.le)
      (by positivity)
  · have e : (5 * Z / y - Z / (2 * y)) * (N * y / Z) = 9 / 2 * N := by
      field_simp; ring
    rw [e]
    have e2 : 5 * K * N / (1 - β) * (5 * Z / y) ^ (1 - β) =
        5 * N * (K / (1 - β) * (5 * Z / y) ^ (1 - β)) := by ring
    rw [e2]
    nlinarith [mul_nonneg hM hN]

theorem mass_le {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, |c n| + ∫ m in a..b, |ρ m| ≤
      K * (2 + 1 / (1 - β)) * max (b ^ (1 - β)) (b ^ (101 / 100 : ℝ)) := by
  have hK := h.K_nonneg
  have hb0 : 0 ≤ b := ha.trans hab
  have h1β : 0 < 1 - β := by linarith
  have hI : IntervalIntegrable (fun m => |ρ m|) volume 0 b := by
    have := h.absInt (s := 0) (C := 1) le_rfl (by linarith) (φ := fun _ => (1:ℝ))
      continuousOn_const (fun m _ => by simp) hb0
    simpa using this
  have h1 : ∫ m in a..b, |ρ m| ≤ ∫ m in (0:ℝ)..b, |ρ m| :=
    intervalIntegral.integral_mono_interval ha hab le_rfl
      (Eventually.of_forall fun m => abs_nonneg _) hI
  have h2 : ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, |c n| ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, |c n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      (fun _ _ _ => abs_nonneg _)
  have hC : 0 ≤ K * (2 + 1 / (1 - β)) := by positivity
  rcases lt_or_ge b 1 with hb1 | hb1
  · have hfl : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.mpr hb1
    rw [hfl, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, zero_add]
    have hint : IntervalIntegrable (fun m : ℝ => K * m ^ (-β)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
    have h3 : ‖∫ m in (0:ℝ)..b, |ρ m|‖ ≤ ∫ m in (0:ℝ)..b, K * m ^ (-β) :=
      intervalIntegral.norm_integral_le_of_norm_le hb0 (Eventually.of_forall fun m hm => by
        rw [Real.norm_eq_abs, abs_abs]
        exact h.dens0 m hm.1 (by linarith [hm.2])) hint
    rw [Real.norm_eq_abs] at h3
    have h4 : ∫ m in (0:ℝ)..b, K * m ^ (-β) = K * (b ^ (1 - β) / (1 - β)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      rw [show -β + 1 = 1 - β by ring, Real.zero_rpow h1β.ne', sub_zero]
    have h5 : K * (b ^ (1 - β) / (1 - β)) ≤ K * (2 + 1 / (1 - β)) * b ^ (1 - β) := by
      have hbp : 0 ≤ b ^ (1 - β) := by positivity
      have e : K * (b ^ (1 - β) / (1 - β)) = K * (1 / (1 - β)) * b ^ (1 - β) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hbp
    calc ∫ m in a..b, |ρ m| ≤ abs (∫ m in (0:ℝ)..b, |ρ m|) := h1.trans (le_abs_self _)
      _ ≤ _ := h3.trans (h4.le.trans h5)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hC
  · have hm := h.mass0 (s := 0) le_rfl (by linarith) hb1
    simp only [Nat.floor_zero, neg_zero, Real.rpow_zero, mul_one, sub_zero] at hm
    have e : (1 + 1 / 100 : ℝ) = 101 / 100 := by norm_num
    rw [e] at hm
    calc ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, |c n| + ∫ m in a..b, |ρ m|
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, |c n| + ∫ m in (0:ℝ)..b, |ρ m| := add_le_add h2 h1
      _ ≤ _ := hm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hC

theorem test_lip (hf : TestFn Z N f f') (hZ : 0 < Z) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |f s - f t| ≤ N / Z * |s - t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Ioi 0)
    (fun u hu => (hf.hasDeriv u hu).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hf.abs_deriv_le_Z hZ hu) (convex_Ioi 0)
    (show t ∈ Ioi (0:ℝ) from ht) (show s ∈ Ioi (0:ℝ) from hs)
  simpa [Real.norm_eq_abs] using this

theorem test_ii (hρc : ContinuousOn ρ (Ioi 0)) (hf : TestFn Z N f f') (hZ : 0 < Z) {a b x : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (fun m => ρ m * f (m * x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (hρc.mono fun m hm => lt_of_lt_of_le ha hm.1).mul
    ((hf.continuous hZ).comp (continuous_id.mul continuous_const)).continuousOn

theorem SB_test_osc {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1) (hf : TestFn Z N f f')
    (hZ : 0 < Z) {X x x' : ℝ} (hX : 0 < X) (hx1 : X ≤ x) (hx2 : x ≤ 2 * X) (hx1' : X ≤ x')
    (hx2' : x' ≤ 2 * X) :
    |SB c ρ f x - SB c ρ f x'| ≤ 5 * N * |x - x'| / X *
      (K * (2 + 1 / (1 - β)) * max ((5 * Z / X) ^ (1 - β)) ((5 * Z / X) ^ (101 / 100 : ℝ))) := by
  have hN := hf.N_nonneg
  have hx0 : 0 < x := by linarith
  have hx0' : 0 < x' := by linarith
  set a := Z / (4 * X) with ha_def
  set b := 5 * Z / X with hb_def
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [ha_def, hb_def, div_le_div_iff₀ (by positivity) hX]; nlinarith
  have hax : ∀ u, u ≤ 2 * X → a * u < Z := fun u hu => by
    have : a * u ≤ a * (2 * X) := mul_le_mul_of_nonneg_left hu ha.le
    have e : a * (2 * X) = Z / 2 := by rw [ha_def]; field_simp; ring
    linarith
  have hbx : ∀ u, X ≤ u → 4 * Z < b * u := fun u hu => by
    have : b * X ≤ b * u := mul_le_mul_of_nonneg_left hu (by positivity)
    have e : b * X = 5 * Z := by rw [hb_def]; field_simp
    linarith
  rw [SB_test hf ha hab (hax x hx2) (hbx x hx1) hx0, SB_test hf ha hab (hax x' hx2') (hbx x' hx1') hx0',
    ← sInt_sub (test_ii h.cont hf hZ ha hab) (test_ii h.cont hf hZ ha hab)]
  set G := 5 * N * |x - x'| / X with hG_def
  have hG0 : 0 ≤ G := by positivity
  have hGi : IntervalIntegrable (fun m => |ρ m| * G) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (h.cont.mono fun m hm => lt_of_lt_of_le ha hm.1).abs.mul continuousOn_const
  have hφG : ∀ m, a < m → m ≤ b → |f (m * x) - f (m * x')| ≤ G := fun m hm1 hm2 => by
    have hm0 : 0 < m := ha.trans hm1
    refine (test_lip hf hZ (mul_pos hm0 hx0) (mul_pos hm0 hx0')).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hm0]
    have hmb : N / Z * (m * |x - x'|) ≤ N / Z * (b * |x - x'|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)) (by positivity)
    refine hmb.trans (le_of_eq ?_)
    rw [hG_def, hb_def]; field_simp
  have hφ : IntervalIntegrable (fun m => ρ m * (f (m * x) - f (m * x'))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (h.cont.mono fun m hm => lt_of_lt_of_le ha hm.1).mul
      ((((hf.continuous hZ).comp (continuous_id.mul continuous_const)).sub
        ((hf.continuous hZ).comp (continuous_id.mul continuous_const))).continuousOn)
  have hS := abs_sInt_le_abs (c := c) hab hφ hGi hφG
  rw [← Finset.sum_mul, intervalIntegral.integral_mul_const, ← add_mul, mul_comm] at hS
  exact hS.trans (mul_le_mul_of_nonneg_left (mass_le h hβ ha.le hab) hG0)

end SBTest

section Interp

theorem Dz_const {L : ℝ} {i : ℕ} (hd : (Gm L i).det ≠ 0) (k x : ℝ) :
    Dz L i (zm L i (fun _ => k)) x = k := by
  have r0 : (0 : ℕ) < JJ := by norm_num [JJ]
  have h := Dz_poly hd (Pi.single (⟨0, r0⟩ : Fin JJ) k : Fin JJ → ℝ) x
  have e : ∀ y : ℝ, ∑ r' : Fin JJ, (Pi.single (⟨0, r0⟩ : Fin JJ) k : Fin JJ → ℝ) r' *
      vv L i y ^ (r' : ℕ) = k := by
    intro y
    rw [Finset.sum_eq_single (⟨0, r0⟩ : Fin JJ)]
    · simp
    · intro r _ hr
      rw [Pi.single_eq_of_ne hr, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e] at h
  exact h

theorem abs_sub_Dz_osc {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) {g : ℝ → ℝ} {S : ℝ}
    (hS0 : 0 ≤ S) {y : ℝ} (hy1 : Xs L i ≤ y) (hy2 : y ≤ Xs L (i + 1))
    (hS : ∀ p ∈ primesIn L i, |g p - g y| ≤ S) :
    |g y - Dz L i (zm L i g) y| ≤ cD * S := by
  have hd := (good_gram hL hg).1
  set h : ℝ → ℝ := fun t => g t - g y
  have hgh : g = h + fun _ => g y := by funext t; simp [h]
  have e : Dz L i (zm L i g) y = Dz L i (zm L i h) y + g y := by
    rw [hgh, zm_add, Dz_add, Dz_const hd]
    simp [h]
  have e2 : g y - Dz L i (zm L i g) y = h y - Dz L i (zm L i h) y := by
    rw [e]; simp [h]
  rw [e2]
  exact abs_sub_Dz_le hL hg hS0 hS hy1 hy2 (by simp [h, hS0])

end Interp

section RpowAlg

theorem rp_sup {X Z : ℝ} (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hXZ : X ^ 2 ≤ Z) :
    (5 * Z / X) ^ (4 / 5 : ℝ) ≤ 5 * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hZ0 : 0 < Z := by linarith
  have e1 : Z ^ (99 / 100 : ℝ) * Z ^ (-(19 / 100) : ℝ) = Z ^ (4 / 5 : ℝ) := by
    rw [← rpow_add hZ0]; norm_num
  have e2 : X ^ (-(26 / 25) : ℝ) * X ^ (6 / 25 : ℝ) = (X ^ (4 / 5 : ℝ))⁻¹ := by
    rw [← rpow_add hX0, ← rpow_neg hX0.le]; norm_num
  have e3 : (5 * Z / X) ^ (4 / 5 : ℝ) = (5:ℝ) ^ (4 / 5 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) *
      (X ^ (6 / 25 : ℝ) * Z ^ (-(19 / 100) : ℝ)) := by
    rw [div_rpow (by positivity) hX0.le, mul_rpow (by norm_num) hZ0.le, div_eq_mul_inv, ← e1, ← e2]
    ring
  have h1 : X ^ (6 / 25 : ℝ) ≤ Z ^ (19 / 100 : ℝ) := by
    have a : X ^ (6 / 25 : ℝ) = (X ^ 2) ^ (3 / 25 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hX0.le]; norm_num
    rw [a]
    exact (rpow_le_rpow (by positivity) hXZ (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le hZ (by norm_num))
  have h2 : X ^ (6 / 25 : ℝ) * Z ^ (-(19 / 100) : ℝ) ≤ 1 := by
    have : Z ^ (19 / 100 : ℝ) * Z ^ (-(19 / 100) : ℝ) = 1 := by rw [← rpow_add hZ0]; simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 : (5:ℝ) ^ (4 / 5 : ℝ) ≤ 5 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  rw [e3]
  have hp : 0 ≤ Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ) := by positivity
  calc (5:ℝ) ^ (4 / 5 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) *
        (X ^ (6 / 25 : ℝ) * Z ^ (-(19 / 100) : ℝ))
      ≤ (5:ℝ) ^ (4 / 5 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 5 * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right h5 hp

theorem rp_osc {X Z : ℝ} (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hXZ : Z ≤ X ^ 2) :
    X ^ (-(3 / 25) : ℝ) * ((5 * Z / X) ^ (99 / 100 : ℝ) + (5 * Z / X) ^ (101 / 100 : ℝ)) ≤
      30 * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hZ0 : 0 < Z := by linarith
  have hp : 0 ≤ Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ) := by positivity
  have t1 : X ^ (-(3 / 25) : ℝ) * (5 * Z / X) ^ (99 / 100 : ℝ) =
      (5:ℝ) ^ (99 / 100 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) * X ^ (-(7 / 100) : ℝ) := by
    rw [div_rpow (by positivity) hX0.le, mul_rpow (by norm_num) hZ0.le,
      div_eq_mul_inv ((5:ℝ) ^ (99 / 100 : ℝ) * Z ^ (99 / 100 : ℝ)), ← rpow_neg hX0.le]
    have : X ^ (-(3 / 25) : ℝ) * X ^ (-(99 / 100) : ℝ) = X ^ (-(26 / 25) : ℝ) * X ^ (-(7 / 100) : ℝ) := by
      rw [← rpow_add hX0, ← rpow_add hX0]; norm_num
    linear_combination (5:ℝ) ^ (99 / 100 : ℝ) * Z ^ (99 / 100 : ℝ) * this
  have t2 : X ^ (-(3 / 25) : ℝ) * (5 * Z / X) ^ (101 / 100 : ℝ) =
      (5:ℝ) ^ (101 / 100 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) *
        (Z ^ (2 / 100 : ℝ) * X ^ (-(9 / 100) : ℝ)) := by
    rw [div_rpow (by positivity) hX0.le, mul_rpow (by norm_num) hZ0.le,
      div_eq_mul_inv ((5:ℝ) ^ (101 / 100 : ℝ) * Z ^ (101 / 100 : ℝ)), ← rpow_neg hX0.le]
    have a : X ^ (-(3 / 25) : ℝ) * X ^ (-(101 / 100) : ℝ) = X ^ (-(26 / 25) : ℝ) * X ^ (-(9 / 100) : ℝ) := by
      rw [← rpow_add hX0, ← rpow_add hX0]; norm_num
    have b : Z ^ (101 / 100 : ℝ) = Z ^ (99 / 100 : ℝ) * Z ^ (2 / 100 : ℝ) := by
      rw [← rpow_add hZ0]; norm_num
    rw [b]
    linear_combination (5:ℝ) ^ (101 / 100 : ℝ) * Z ^ (99 / 100 : ℝ) * Z ^ (2 / 100 : ℝ) * a
  have u1 : X ^ (-(7 / 100) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hX (by norm_num)
  have u2 : Z ^ (2 / 100 : ℝ) * X ^ (-(9 / 100) : ℝ) ≤ 1 := by
    have a : Z ^ (2 / 100 : ℝ) ≤ X ^ (9 / 100 : ℝ) := by
      have : X ^ (4 / 100 : ℝ) = (X ^ 2) ^ (2 / 100 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul hX0.le]; norm_num
      exact (rpow_le_rpow hZ0.le hXZ (by norm_num)).trans
        (this.symm.le.trans (rpow_le_rpow_of_exponent_le hX (by norm_num)))
    have : X ^ (9 / 100 : ℝ) * X ^ (-(9 / 100) : ℝ) = 1 := by rw [← rpow_add hX0]; simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right a (by positivity)
  have v1 : (5:ℝ) ^ (99 / 100 : ℝ) ≤ 5 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have v2 : (5:ℝ) ^ (101 / 100 : ℝ) ≤ 25 := by
    have : (5:ℝ) ^ (101 / 100 : ℝ) ≤ (5:ℝ) ^ (2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : (5:ℝ) ^ (2:ℝ) = 25 := by rw [rpow_two]; norm_num
    linarith
  rw [mul_add, t1, t2]
  have w1 : (5:ℝ) ^ (99 / 100 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) * X ^ (-(7 / 100) : ℝ) ≤
      5 * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) := by
    calc _ ≤ (5:ℝ) ^ (99 / 100 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left u1 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right v1 hp
  have w2 : (5:ℝ) ^ (101 / 100 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) *
      (Z ^ (2 / 100 : ℝ) * X ^ (-(9 / 100) : ℝ)) ≤ 25 * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) := by
    calc _ ≤ (5:ℝ) ^ (101 / 100 : ℝ) * (Z ^ (99 / 100 : ℝ) * X ^ (-(26 / 25) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left u2 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right v2 hp
  linarith

theorem max_rpow_le {b β : ℝ} (hb : 0 < b) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 100) :
    max (b ^ (1 - β)) (b ^ (101 / 100 : ℝ)) ≤ b ^ (99 / 100 : ℝ) + b ^ (101 / 100 : ℝ) := by
  have h1 : 0 ≤ b ^ (99 / 100 : ℝ) := by positivity
  have h2 : 0 ≤ b ^ (101 / 100 : ℝ) := by positivity
  refine max_le ?_ (by linarith)
  rcases le_or_gt b 1 with hb1 | hb1
  · have := rpow_le_rpow_of_exponent_ge hb hb1 (show (99 / 100 : ℝ) ≤ 1 - β by linarith)
    linarith
  · have := rpow_le_rpow_of_exponent_le hb1.le (show 1 - β ≤ (101 / 100 : ℝ) by linarith)
    linarith

end RpowAlg

section Pointwise

variable {Z N : ℝ} {f f' : ℝ → ℝ} {c : ℕ → ℝ} {ρ : ℝ → ℝ}

def CW1 (K β : ℝ) : ℝ := 600 * cD * (K * (2 + 1 / (1 - β)))

theorem SA_sub_D {ε β K : ℝ} (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 100)
    (hf : TestFn Z N f f') (hZ : 1 ≤ Z) {L : ℝ} (hL : 1 < L) {y : ℝ} (hy : L ≤ y)
    (hg : Good L (idx L y)) :
    |SB c ρ f y - Dfun L (SB c ρ f) y| ≤
      CW1 K β * N * (Z ^ (99 / 100 : ℝ) * y ^ (-(26 / 25) : ℝ)) := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have hZ0 : 0 < Z := by linarith
  have hβ1 : β < 1 := by linarith
  have hcD : 0 ≤ cD := by linarith [cD_pos]
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨h1, h2⟩ := idx_spec hL.le hy
  rw [Dfun_of_mem hL.le _ h1 h2]
  have hX1 : 1 ≤ Xs L (idx L y) := one_le_Xs hL.le _
  have hX0 : 0 < Xs L (idx L y) := by linarith
  have hX2 : Xs L (idx L y + 1) ≤ 2 * Xs L (idx L y) := Xs_succ_le hL.le _
  have hy2 : y ≤ 2 * Xs L (idx L y) := h2.le.trans hX2
  have hB0 : 0 ≤ K * (2 + 1 / (1 - β)) := by positivity
  have hKB : K ≤ K * (2 + 1 / (1 - β)) := by
    have : 0 < 1 / (1 - β) := by positivity
    nlinarith
  have hP : 0 ≤ Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ) := by positivity
  have hmain : |SB c ρ f y - Dz L (idx L y) (zm L (idx L y) (SB c ρ f)) y| ≤
      cD * (150 * (K * (2 + 1 / (1 - β))) * N *
        (Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ))) := by
    rcases le_or_gt (Xs L (idx L y) ^ 2) Z with hXZ | hXZ
    · have hXZ' : Xs L (idx L y) ≤ Z := by nlinarith
      have hb1 : 1 ≤ 5 * Z / Xs L (idx L y) := by rw [le_div_iff₀ hX0]; linarith
      have hgt : ∀ t, Xs L (idx L y) ≤ t →
          |SB c ρ f t| ≤ 5 * K * N * (5 * Z / Xs L (idx L y)) ^ (4 / 5 : ℝ) := fun t ht => by
        have ht0 : 0 < t := by linarith
        refine (SB_test_le h hf hZ0 ht0).trans ?_
        have : max 1 (5 * Z / t) ≤ 5 * Z / Xs L (idx L y) :=
          max_le hb1 (div_le_div_of_nonneg_left (by linarith) hX0 ht)
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) this (by norm_num))
          (by positivity)
      have hS0 : 0 ≤ 5 * K * N * (5 * Z / Xs L (idx L y)) ^ (4 / 5 : ℝ) := by positivity
      refine (abs_sub_Dz_le hL hg hS0 (fun p hp => hgt p (mem_primesIn.mp hp).2.1) h1 h2.le
        (hgt y h1)).trans (mul_le_mul_of_nonneg_left ?_ hcD)
      have hr := rp_sup hX1 hZ hXZ
      calc 5 * K * N * (5 * Z / Xs L (idx L y)) ^ (4 / 5 : ℝ)
          ≤ 5 * K * N * (5 * (Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ))) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = 25 * K * (N * (Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ))) := by ring
        _ ≤ 150 * (K * (2 + 1 / (1 - β))) *
              (N * (Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hN hP)
        _ = _ := by ring
    · have hH : Hs L (idx L y) = Xs L (idx L y) ^ (22 / 25 : ℝ) := by
        simp only [Hs, ex88]
      have hS0 : 0 ≤ 5 * N * Hs L (idx L y) / Xs L (idx L y) * (K * (2 + 1 / (1 - β)) *
          max ((5 * Z / Xs L (idx L y)) ^ (1 - β)) ((5 * Z / Xs L (idx L y)) ^ (101 / 100 : ℝ))) := by
        rw [hH]; positivity
      have hosc : ∀ p ∈ primesIn L (idx L y), |SB c ρ f p - SB c ρ f y| ≤
          5 * N * Hs L (idx L y) / Xs L (idx L y) * (K * (2 + 1 / (1 - β)) *
            max ((5 * Z / Xs L (idx L y)) ^ (1 - β)) ((5 * Z / Xs L (idx L y)) ^ (101 / 100 : ℝ))) :=
        fun p hp => by
          obtain ⟨_, hp1, hp2⟩ := mem_primesIn.mp hp
          have hd : |(p:ℝ) - y| ≤ Hs L (idx L y) := by
            rw [Xs_succ] at h2 hp2
            rw [abs_le]; constructor <;> linarith
          refine (SB_test_osc h hβ1 hf hZ0 hX0 hp1 (hp2.le.trans hX2) h1 hy2).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hX0.le
      refine (abs_sub_Dz_osc hL hg hS0 h1 h2.le hosc).trans (mul_le_mul_of_nonneg_left ?_ hcD)
      have hHX : Hs L (idx L y) / Xs L (idx L y) = Xs L (idx L y) ^ (-(3 / 25) : ℝ) := by
        rw [hH, ← rpow_sub_one hX0.ne']; norm_num
      have hM := max_rpow_le (b := 5 * Z / Xs L (idx L y)) (by positivity) hβ0 hβ
      have hr := rp_osc hX1 hZ hXZ.le
      calc 5 * N * Hs L (idx L y) / Xs L (idx L y) * (K * (2 + 1 / (1 - β)) *
            max ((5 * Z / Xs L (idx L y)) ^ (1 - β)) ((5 * Z / Xs L (idx L y)) ^ (101 / 100 : ℝ)))
          = 5 * N * (K * (2 + 1 / (1 - β))) * (Hs L (idx L y) / Xs L (idx L y) *
            max ((5 * Z / Xs L (idx L y)) ^ (1 - β)) ((5 * Z / Xs L (idx L y)) ^ (101 / 100 : ℝ))) := by
            ring
        _ ≤ 5 * N * (K * (2 + 1 / (1 - β))) * (Xs L (idx L y) ^ (-(3 / 25) : ℝ) *
            ((5 * Z / Xs L (idx L y)) ^ (99 / 100 : ℝ) + (5 * Z / Xs L (idx L y)) ^ (101 / 100 : ℝ))) := by
            rw [hHX]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity))
              (by positivity)
        _ ≤ 5 * N * (K * (2 + 1 / (1 - β))) *
            (30 * (Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ))) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = _ := by ring
  refine hmain.trans ?_
  have hy0 : 0 < y := by linarith
  have hXy : Xs L (idx L y) ^ (-(26 / 25) : ℝ) ≤ 4 * y ^ (-(26 / 25) : ℝ) := by
    have a : (y / 2) ^ (-(26 / 25) : ℝ) = y ^ (-(26 / 25) : ℝ) * 2 ^ (26 / 25 : ℝ) := by
      rw [div_rpow hy0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    have b : Xs L (idx L y) ^ (-(26 / 25) : ℝ) ≤ (y / 2) ^ (-(26 / 25) : ℝ) :=
      rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have c2 : (2:ℝ) ^ (26 / 25 : ℝ) ≤ 4 := by
      have : (2:ℝ) ^ (26 / 25 : ℝ) ≤ (2:ℝ) ^ (2:ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have e : (2:ℝ) ^ (2:ℝ) = 4 := by rw [rpow_two]; norm_num
      linarith
    rw [a] at b
    have hyp : 0 ≤ y ^ (-(26 / 25) : ℝ) := by positivity
    nlinarith
  unfold CW1
  have hZp : 0 ≤ Z ^ (99 / 100 : ℝ) := by positivity
  calc cD * (150 * (K * (2 + 1 / (1 - β))) * N *
        (Z ^ (99 / 100 : ℝ) * Xs L (idx L y) ^ (-(26 / 25) : ℝ)))
      = cD * 150 * (K * (2 + 1 / (1 - β))) * N * Z ^ (99 / 100 : ℝ) *
          Xs L (idx L y) ^ (-(26 / 25) : ℝ) := by ring
    _ ≤ cD * 150 * (K * (2 + 1 / (1 - β))) * N * Z ^ (99 / 100 : ℝ) * (4 * y ^ (-(26 / 25) : ℝ)) :=
        mul_le_mul_of_nonneg_left hXy (by positivity)
    _ = _ := by ring

theorem SB_test_decay {ε β K : ℝ} (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hf : TestFn Z N f f') (hZ : 0 < Z) {y : ℝ} (hy : 1 ≤ y) :
    |SB c ρ f y| ≤ 5 * K * N / (1 - β) * (1 + 5 * Z) ^ 2 * y ^ (-(1 - β)) := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have hy0 : 0 < y := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hA : 0 ≤ 5 * K * N / (1 - β) := by positivity
  rcases le_or_gt y (5 * Z) with hy5 | hy5
  · have hyp : (1 + 5 * Z)⁻¹ ≤ y ^ (-(1 - β)) := by
      have : y ^ (1 - β) ≤ 1 + 5 * Z :=
        (rpow_le_self_of_one_le hy (by linarith)).trans (by linarith)
      rw [rpow_neg hy0.le]
      exact inv_anti₀ (by positivity) this
    refine (SB_test_le h hf hZ hy0).trans ?_
    have hm : max 1 (5 * Z / y) ≤ 1 + 5 * Z :=
      max_le (by linarith) ((div_le_self (by linarith) hy).trans (by linarith))
    have h1 : max 1 (5 * Z / y) ^ (4 / 5 : ℝ) ≤ 1 + 5 * Z :=
      (rpow_le_rpow (by positivity) hm (by norm_num)).trans
        (rpow_le_self_of_one_le (by linarith) (by norm_num))
    have h2 : 1 + 5 * Z ≤ (1 + 5 * Z) ^ 2 * y ^ (-(1 - β)) := by
      have e : 1 + 5 * Z = (1 + 5 * Z) ^ 2 * (1 + 5 * Z)⁻¹ := by
        field_simp
      calc 1 + 5 * Z = (1 + 5 * Z) ^ 2 * (1 + 5 * Z)⁻¹ := e
        _ ≤ _ := mul_le_mul_of_nonneg_left hyp (sq_nonneg _)
    have h3 : 5 * K * N ≤ 5 * K * N / (1 - β) := by
      rw [le_div_iff₀ h1β]; nlinarith [mul_nonneg hK hN]
    calc 5 * K * N * max 1 (5 * Z / y) ^ (4 / 5 : ℝ) ≤ 5 * K * N * (1 + 5 * Z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 5 * K * N / (1 - β) * ((1 + 5 * Z) ^ 2 * y ^ (-(1 - β))) :=
          mul_le_mul h3 h2 (by positivity) hA
      _ = _ := by ring
  · refine (SB_test_far h hβ1 hf hZ hy5).trans ?_
    rw [div_rpow (by positivity) hy0.le, div_eq_mul_inv ((5 * Z) ^ (1 - β)), ← rpow_neg hy0.le]
    have : (5 * Z) ^ (1 - β) ≤ (1 + 5 * Z) ^ 2 := by
      calc (5 * Z) ^ (1 - β) ≤ (1 + 5 * Z) ^ (1 - β) :=
            rpow_le_rpow (by positivity) (by linarith) h1β.le
        _ ≤ 1 + 5 * Z := rpow_le_self_of_one_le (by linarith) (by linarith)
        _ ≤ (1 + 5 * Z) ^ 2 := by nlinarith
    calc 5 * K * N / (1 - β) * ((5 * Z) ^ (1 - β) * y ^ (-(1 - β)))
        ≤ 5 * K * N / (1 - β) * ((1 + 5 * Z) ^ 2 * y ^ (-(1 - β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) hA
      _ = _ := by ring

end Pointwise

end Selberg.Positive
