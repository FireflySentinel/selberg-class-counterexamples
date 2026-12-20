module

public import SelbergOrthogonality.TwistContinuation
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Selberg.Positive

theorem locInt_indicator {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) {S : Set ℝ}
    (hS : MeasurableSet S) : LocallyIntegrableOn (S.indicator g) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hc
  exact ((hg.mono hK).integrableOn_compact hc).indicator hS

def lp (j : ℕ) : ℝ → ℂ := (Ioc 0 1).indicator fun t => ((Real.log t : ℝ) : ℂ) ^ j

theorem ind_le {Θ : ℝ → ℂ} (S : Set ℝ) {l : Filter ℝ} : S.indicator Θ =O[l] Θ :=
  Asymptotics.isBigO_of_le l fun t => norm_indicator_le_norm_self (s := S) (f := Θ) (a := t)

theorem lp_locInt (j : ℕ) : LocallyIntegrableOn (lp j) (Ioi 0) :=
  locInt_indicator ((Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_log.mono fun _ hx => (mem_Ioi.mp hx).ne')).pow j) measurableSet_Ioc

theorem lp_top (j : ℕ) (a : ℝ) : lp j =O[atTop] (· ^ (-a)) := by
  refine Asymptotics.IsBigO.congr' (Asymptotics.isBigO_zero _ _) ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with t ht
  rw [lp, indicator_of_notMem fun h => absurd h.2 (not_le.mpr ht)]

theorem lp_bot (j : ℕ) {b : ℝ} (hb : 0 < b) : lp j =O[𝓝[>] 0] (· ^ (-b)) := by
  have h1 : (fun t : ℝ => ((Real.log t : ℝ) : ℂ) ^ j) =O[𝓝[>] 0] (· ^ (-b)) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      rw [pow_zero, norm_one, one_mul, Real.norm_of_nonneg (rpow_nonneg ht.1.le _)]
      exact one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (by linarith)
    · have hj' : (0:ℝ) < j := by exact_mod_cast hj
      have hl := ((isLittleO_log_rpow_nhdsGT_zero (r := -b / j)
        (div_neg_of_neg_of_pos (by linarith) hj')).isBigO).pow j
      refine Asymptotics.isBigO_norm_left.mp ?_
      refine (Asymptotics.isBigO_norm_left.mpr hl).congr' (Eventually.of_forall fun t => ?_) ?_
      · simp only [norm_pow, Complex.norm_real]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change (t ^ (-b / j)) ^ j = t ^ (-b)
        rw [← rpow_mul_natCast (le_of_lt ht), div_mul_cancel₀ _ hj'.ne']
  exact (ind_le _).trans h1

theorem hasMellin_lp (j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasMellin (lp j) w ((-1) ^ j * (j.factorial : ℂ) / w ^ (j + 1)) := by
  induction j generalizing w with
  | zero =>
    have e : lp 0 = (Ioc 0 1).indicator (fun _ => (1:ℂ)) := by
      funext t
      simp only [lp, pow_zero]
    rw [e]
    simpa using hasMellin_one_Ioc hw
  | succ j ih =>
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow (lp_locInt j)
      (lp_top j (w.re + 1)) (by linarith) (lp_bot j (half_pos hw)) (by linarith)
    have he : (fun t : ℝ => Real.log t • lp j t) = lp (j + 1) := by
      funext t
      by_cases ht : t ∈ Ioc (0:ℝ) 1
      · simp only [lp, indicator_of_mem ht, Complex.real_smul, pow_succ]
        ring
      · simp only [lp, indicator_of_notMem ht, smul_zero]
    rw [he] at hconv hder
    have hev : mellin (lp j) =ᶠ[𝓝 w] fun z => (-1) ^ j * (j.factorial : ℂ) / z ^ (j + 1) := by
      filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re).mem_nhds
        (show w ∈ {z : ℂ | 0 < z.re} from hw)] with z hz
      exact (ih hz).2
    have hd : HasDerivAt (fun z : ℂ => (-1) ^ j * (j.factorial : ℂ) / z ^ (j + 1))
        ((-1) ^ (j + 1) * ((j + 1).factorial : ℂ) / w ^ (j + 1 + 1)) w := by
      have h1 := ((hasDerivAt_pow (j + 1) w).inv (pow_ne_zero _ hw0)).const_mul
        ((-1) ^ j * (j.factorial : ℂ))
      convert h1 using 1
      · funext z
        simp only [Pi.inv_apply, div_eq_mul_inv]
      · rw [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        field_simp
        ring
    exact ⟨hconv, hder.unique (hd.congr_of_eventuallyEq hev)⟩

theorem hasMellin_cpow' {f : ℝ → ℂ} {s a v : ℂ} (h : HasMellin f (s + a) v) :
    HasMellin (fun t => (t : ℂ) ^ a • f t) s v :=
  ⟨MellinConvergent.cpow_smul.mpr h.1, (mellin_cpow_smul f s a).trans h.2⟩

theorem hasMellin_inv' {f : ℝ → ℂ} {s v : ℂ} (h : HasMellin f (-s) v) :
    HasMellin (fun t => f t⁻¹) s v := by
  refine ⟨?_, (mellin_comp_inv f s).trans h.2⟩
  have e : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
  have hc := (MellinConvergent.comp_rpow (f := f) (s := s) (a := -1) (by norm_num)).mpr
    (by rw [e]; exact h.1)
  simpa only [rpow_neg_one] using hc

theorem hasMellin_sum' {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ} {s : ℂ} {v : ι → ℂ}
    (h : ∀ i ∈ S, HasMellin (f i) s (v i)) :
    HasMellin (fun t => ∑ i ∈ S, f i t) s (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp only [MellinConvergent, Finset.sum_empty, smul_zero]
      exact integrableOn_zero
    · simp [mellin]
  | insert i S hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := hasMellin_add h1.1 h2.1
    rw [h1.2, h2.2] at h3
    simpa only [Finset.sum_insert hi] using h3

theorem hasMellin_smul' {f : ℝ → ℂ} {s v : ℂ} (h : HasMellin f s v) (c : ℂ) :
    HasMellin (fun t => c • f t) s (c • v) := by
  have h1 := hasMellin_const_smul h.1 c
  rwa [h.2] at h1

theorem hasMellin_add' {f g : ℝ → ℂ} {s v w : ℂ} (hf : HasMellin f s v) (hg : HasMellin g s w) :
    HasMellin (fun t => f t + g t) s (v + w) := by
  have h := hasMellin_add hf.1 hg.1
  rwa [hf.2, hg.2] at h

theorem hasMellin_sub' {f g : ℝ → ℂ} {s v w : ℂ} (hf : HasMellin f s v) (hg : HasMellin g s w) :
    HasMellin (fun t => f t - g t) s (v - w) := by
  have h := hasMellin_sub hf.1 hg.1
  rwa [hf.2, hg.2] at h

theorem theta_top {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hd : ExpDecay (fun t => Θ (t ^ k)))
    (a : ℝ) : Θ =O[atTop] (· ^ (-a)) := by
  have h := (hd.rapid (-a * k)).comp_tendsto (tendsto_rpow_atTop (inv_pos.mpr hk))
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_def]
    rw [rpow_inv_rpow hy.le hk.ne']
  · filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_def]
    rw [← rpow_mul hy.le]
    congr 1
    field_simp

theorem ind_top {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hd : ExpDecay (fun t => Θ (t ^ k)))
    (S : Set ℝ) (a : ℝ) : S.indicator Θ =O[atTop] (· ^ (-a)) :=
  (ind_le S).trans (theta_top hk hd a)

theorem ind_bot {Θ : ℝ → ℂ} {S : Set ℝ} (hS : S ⊆ Ici 1) (b : ℝ) :
    S.indicator Θ =O[𝓝[>] 0] (· ^ (-b)) := by
  refine Asymptotics.IsBigO.congr' (Asymptotics.isBigO_zero _ _) ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [indicator_of_notMem fun h => absurd (hS h) (not_le.mpr ht.2)]

theorem ind_conv {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hc : ContinuousOn Θ (Ioi 0))
    (hd : ExpDecay (fun t => Θ (t ^ k))) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ici 1)
    (z : ℂ) : MellinConvergent (S.indicator Θ) z :=
  mellinConvergent_of_isBigO_rpow (locInt_indicator hc hSm) (ind_top hk hd S (z.re + 1))
    (by linarith) (ind_bot hS (z.re - 1)) (by linarith)

theorem ind_diff {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hc : ContinuousOn Θ (Ioi 0))
    (hd : ExpDecay (fun t => Θ (t ^ k))) {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Ici 1) :
    Differentiable ℂ (mellin (S.indicator Θ)) := fun z =>
  mellin_differentiableAt_of_isBigO_rpow (locInt_indicator hc hSm) (ind_top hk hd S (z.re + 1))
    (by linarith) (ind_bot hS (z.re - 1)) (by linarith)

theorem mellin_Ici_Ioi (Θ : ℝ → ℂ) (z : ℂ) :
    mellin ((Ici 1).indicator Θ) z = mellin ((Ioi 1).indicator Θ) z := by
  rw [mellin, mellin]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1:ℝ))] with t ht _
  have h1 : t ≠ 1 := fun h => ht (mem_singleton_iff.mpr h)
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [indicator_of_notMem (show t ∉ Ici 1 from not_le.mpr h),
      indicator_of_notMem (show t ∉ Ioi 1 from not_lt.mpr h.le)]
  · rw [indicator_of_mem (show t ∈ Ici 1 from h.le), indicator_of_mem (show t ∈ Ioi 1 from h)]

def poleR (c : ℕ → ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range m, (c j : ℂ) * (j.factorial : ℂ) * ((-1) ^ j / (s - 1) ^ (j + 1) - 1 / s ^ (j + 1))

theorem split_eq {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hc : ContinuousOn Θ (Ioi 0))
    (hd : ExpDecay (fun t => Θ (t ^ k))) {m : ℕ} (c : ℕ → ℝ)
    (hsym : ∀ y > 0, Θ y - ((y⁻¹ * ∑ j ∈ Finset.range m, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (Θ y⁻¹ - ((y * ∑ j ∈ Finset.range m, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ)))
    {s : ℂ} (hs : 1 < s.re) :
    mellin Θ s = mellin ((Ioi 1).indicator Θ) s + mellin ((Ioi 1).indicator Θ) (1 - s) +
      poleR c m s := by
  set Θ₁ := (Ioi 1).indicator Θ
  set Ψ₀ : ℝ → ℂ := (Ici 1).indicator fun u : ℝ => (u : ℂ) * Θ u
  have hΨ₀ : Ψ₀ = fun u : ℝ => (u : ℂ) ^ (1 : ℂ) • (Ici 1).indicator Θ u := by
    funext u
    by_cases hu : u ∈ Ici (1:ℝ)
    · simp only [Ψ₀, indicator_of_mem hu, Complex.cpow_one, smul_eq_mul]
    · simp only [Ψ₀, indicator_of_notMem hu, smul_zero]
  have hP : HasMellin Ψ₀ (-s) (mellin Θ₁ (1 - s)) := by
    rw [hΨ₀]
    refine hasMellin_cpow' ⟨ind_conv hk hc hd measurableSet_Ici (subset_refl _) _, ?_⟩
    rw [mellin_Ici_Ioi, show -s + 1 = 1 - s by ring]
  have hs1 : 0 < (s + -1).re := by simp; linarith
  have hs0 : 0 < s.re := by linarith
  let F : ℝ → ℂ := fun t => ((Θ₁ t + ∑ j ∈ Finset.range m, (c j : ℂ) • ((t : ℂ) ^ (-1 : ℂ) • lp j t)) +
    Ψ₀ t⁻¹) - ∑ j ∈ Finset.range m, ((c j : ℂ) * (-1) ^ j) • lp j t
  have hF : HasMellin F s ((mellin Θ₁ s + ∑ j ∈ Finset.range m, (c j : ℂ) •
      ((-1) ^ j * (j.factorial : ℂ) / (s + -1) ^ (j + 1))) + mellin Θ₁ (1 - s) -
      ∑ j ∈ Finset.range m, ((c j : ℂ) * (-1) ^ j) • ((-1) ^ j * (j.factorial : ℂ) / s ^ (j + 1))) :=
    hasMellin_sub' (hasMellin_add' (hasMellin_add'
      ⟨ind_conv hk hc hd measurableSet_Ioi Ioi_subset_Ici_self s, rfl⟩
      (hasMellin_sum' _ fun j _ => hasMellin_smul' (hasMellin_cpow' (hasMellin_lp j hs1)) _))
      (hasMellin_inv' hP))
      (hasMellin_sum' _ fun j _ => hasMellin_smul' (hasMellin_lp j hs0) _)
  have hEq : ∀ t ∈ Ioi (0:ℝ), Θ t = F t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    by_cases h1 : t ≤ 1
    · have hmem : t ∈ Ioc (0:ℝ) 1 := ⟨ht0, h1⟩
      have hinv : t⁻¹ ∈ Ici (1:ℝ) := one_le_inv₀ ht0 |>.mpr h1
      have hsy := hsym t ht0
      simp only [F, Θ₁, Ψ₀, lp, indicator_of_notMem (show t ∉ Ioi (1:ℝ) from not_lt.mpr h1),
        indicator_of_mem hmem, indicator_of_mem hinv, zero_add, Complex.cpow_neg_one, smul_eq_mul]
      rw [Real.log_inv] at hsy
      push_cast at hsy ⊢
      have hc1 : ∑ j ∈ Finset.range m, (c j : ℂ) * ((t : ℂ)⁻¹ * (Real.log t : ℂ) ^ j) =
          (t : ℂ)⁻¹ * ∑ j ∈ Finset.range m, (c j : ℂ) * (Real.log t : ℂ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hc2 : ∑ j ∈ Finset.range m, (c j : ℂ) * (-(Real.log t : ℂ)) ^ j =
          ∑ j ∈ Finset.range m, (c j : ℂ) * (-1) ^ j * (Real.log t : ℂ) ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [neg_pow]; ring
      rw [hc1]
      rw [hc2] at hsy
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hinv' : (t : ℂ)⁻¹ * (t : ℂ) = 1 := inv_mul_cancel₀ ht'
      linear_combination hsy - (∑ j ∈ Finset.range m, (c j : ℂ) * (-1) ^ j * (Real.log t : ℂ) ^ j) * hinv'
    · have hgt : 1 < t := not_le.mp h1
      have hnot : t ∉ Ioc (0:ℝ) 1 := fun h => h1 h.2
      have hinv : t⁻¹ ∉ Ici (1:ℝ) := fun h => absurd (inv_lt_one_of_one_lt₀ hgt) (not_lt.mpr h)
      simp only [F, Θ₁, Ψ₀, lp, indicator_of_mem (show t ∈ Ioi (1:ℝ) from hgt),
        indicator_of_notMem hnot, indicator_of_notMem hinv, smul_zero, Finset.sum_const_zero, add_zero,
        sub_zero]
  have hmel : mellin Θ s = mellin F s := by
    rw [mellin, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hEq t ht]
  have hu (j : ℕ) : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hsum : poleR c m s = ∑ j ∈ Finset.range m, (c j : ℂ) * ((-1) ^ j * (j.factorial : ℂ) /
      (s - 1) ^ (j + 1)) - ∑ j ∈ Finset.range m, (c j : ℂ) * (-1) ^ j *
      ((-1) ^ j * (j.factorial : ℂ) / s ^ (j + 1)) := by
    rw [poleR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((c j : ℂ) * (j.factorial : ℂ) / s ^ (j + 1)) * hu j
  rw [hmel, hF.2, hsum, show s + -1 = s - 1 by ring]
  simp only [smul_eq_mul]
  ring

theorem qg_congr {f g : ℂ → ℂ} (hf : QuadraticGrowth f) (h : ∀ z, f z = g z) :
    QuadraticGrowth g := by
  obtain ⟨C, hC, h1⟩ := hf
  exact ⟨C, hC, fun z => h z ▸ h1 z⟩

theorem qg_of_bound {f : ℂ → ℂ} {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (h : ∀ z, ‖f z‖ ≤ K * Real.exp (c * (1 + ‖z‖) ^ 2)) : QuadraticGrowth f := by
  refine ⟨K + c + 1, by positivity, fun z => (h z).trans ?_⟩
  have h1 : (1:ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  calc K * Real.exp (c * (1 + ‖z‖) ^ 2) ≤ Real.exp K * Real.exp (c * (1 + ‖z‖) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) (Real.exp_pos _).le
    _ = Real.exp (K + c * (1 + ‖z‖) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem qg_const (a : ℂ) : QuadraticGrowth fun _ => a :=
  qg_of_bound (K := ‖a‖) (c := 0) (norm_nonneg _) le_rfl fun z => by simp

theorem qg_id : QuadraticGrowth fun z => z :=
  qg_of_bound (K := 1) (c := 1) zero_le_one zero_le_one fun z => by
    have := Real.add_one_le_exp ((1 + ‖z‖) ^ 2)
    rw [one_mul, one_mul]
    nlinarith [norm_nonneg z]

theorem qg_add {f g : ℂ → ℂ} (hf : QuadraticGrowth f) (hg : QuadraticGrowth g) :
    QuadraticGrowth fun z => f z + g z := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine qg_of_bound (K := 2) (c := C + D) (by norm_num) (by positivity) fun z => ?_
  have hX : 0 ≤ (1 + ‖z‖) ^ 2 := by positivity
  have e1 : Real.exp (C * (1 + ‖z‖) ^ 2) ≤ Real.exp ((C + D) * (1 + ‖z‖) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (D * (1 + ‖z‖) ^ 2) ≤ Real.exp ((C + D) * (1 + ‖z‖) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith [norm_add_le (f z) (g z), h1 z, h2 z]

theorem qg_sub {f g : ℂ → ℂ} (hf : QuadraticGrowth f) (hg : QuadraticGrowth g) :
    QuadraticGrowth fun z => f z - g z :=
  qg_congr (qg_add hf (hg.mul (qg_const (-1)))) fun z => by ring

theorem qg_affine {f : ℂ → ℂ} (hf : QuadraticGrowth f) (a c : ℂ) :
    QuadraticGrowth fun z => f (a * z + c) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C * (1 + ‖a‖ + ‖c‖) ^ 2, by positivity, fun z => (h _).trans (Real.exp_le_exp.mpr ?_)⟩
  have he : 1 + ‖a * z + c‖ ≤ (1 + ‖a‖ + ‖c‖) * (1 + ‖z‖) := by
    have := norm_add_le (a * z) c
    rw [norm_mul] at this
    nlinarith [norm_nonneg a, norm_nonneg c, norm_nonneg z,
      mul_nonneg (norm_nonneg a) (norm_nonneg z), mul_nonneg (norm_nonneg c) (norm_nonneg z)]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hC.le

theorem qg_pow {f : ℂ → ℂ} (hf : QuadraticGrowth f) (n : ℕ) :
    QuadraticGrowth fun z => f z ^ n := by
  induction n with
  | zero => exact qg_congr (qg_const 1) fun z => by simp
  | succ n ih => exact qg_congr (ih.mul hf) fun z => by rw [pow_succ]

theorem qg_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ S, QuadraticGrowth (f i)) :
    QuadraticGrowth fun z => ∑ i ∈ S, f i z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact qg_congr (qg_const 0) fun z => by simp
  | insert i S hi ih =>
    exact qg_congr (qg_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))) fun z => by rw [Finset.sum_insert hi]

theorem ind_growth {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hd : ExpDecay (fun t => Θ (t ^ k)))
    {S : Set ℝ} (hS : S ⊆ Ici 1) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧
      ∀ z : ℂ, ‖mellin (S.indicator Θ) z‖ ≤ K * Real.exp (c * z.re ^ 2) := by
  obtain ⟨b, C, hb, hC, hΘ⟩ := hd
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-(b / 2) * y ^ k⁻¹)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) (inv_pos.mpr hk)
      (half_pos hb)).congr_fun (fun y _ => by simp) measurableSet_Ioi
  set I := ∫ y in Ioi (0:ℝ), Real.exp (-(b / 2) * y ^ k⁻¹)
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun y _ => (Real.exp_pos _).le
  refine ⟨C * I, 2 * k ^ 2 / b, by positivity, by positivity, fun z => ?_⟩
  set σ := z.re
  have hpt : ∀ y ∈ Ioi (0:ℝ), ‖(y : ℂ) ^ (z - 1) • S.indicator Θ y‖ ≤
      C * Real.exp (2 * k ^ 2 / b * σ ^ 2) * Real.exp (-(b / 2) * y ^ k⁻¹) := by
    intro y hy
    have hy0 : (0:ℝ) < y := hy
    by_cases hyS : y ∈ S
    · have hy1 : 1 ≤ y := hS hyS
      have hu1 : 1 ≤ y ^ k⁻¹ := one_le_rpow hy1 (inv_nonneg.mpr hk.le)
      have hu0 : 0 < y ^ k⁻¹ := by linarith
      have hyu : (y ^ k⁻¹) ^ k = y := rpow_inv_rpow hy0.le hk.ne'
      rw [indicator_of_mem hyS, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
        Complex.sub_re, Complex.one_re]
      have hb1 : ‖Θ ((y ^ k⁻¹) ^ k)‖ ≤ C * Real.exp (-b * y ^ k⁻¹) := hΘ (y ^ k⁻¹) hu1
      rw [hyu] at hb1
      have hpow : y ^ (σ - 1) ≤ (y ^ k⁻¹) ^ (k * |σ|) := by
        rw [← rpow_mul hy0.le, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
        exact rpow_le_rpow_of_exponent_le hy1 (by linarith [le_abs_self σ])
      have hexp := rpow_exp_bound hu0 (by positivity : 0 ≤ k * |σ|) (half_pos hb)
      have hsq : (k * |σ|) ^ 2 / (b / 2) = 2 * k ^ 2 / b * σ ^ 2 := by
        rw [mul_pow, sq_abs]
        field_simp
      rw [hsq] at hexp
      have hsplit : Real.exp (-b * y ^ k⁻¹) =
          Real.exp (-(b / 2) * y ^ k⁻¹) * Real.exp (-(b / 2) * y ^ k⁻¹) := by
        rw [← Real.exp_add]
        ring_nf
      calc y ^ (σ - 1) * ‖Θ y‖ ≤ (y ^ k⁻¹) ^ (k * |σ|) * (C * Real.exp (-b * y ^ k⁻¹)) :=
            mul_le_mul hpow hb1 (norm_nonneg _) (by positivity)
        _ = C * ((y ^ k⁻¹) ^ (k * |σ|) * Real.exp (-(b / 2) * y ^ k⁻¹)) *
            Real.exp (-(b / 2) * y ^ k⁻¹) := by
            rw [hsplit]
            ring
        _ ≤ C * Real.exp (2 * k ^ 2 / b * σ ^ 2) * Real.exp (-(b / 2) * y ^ k⁻¹) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC) (Real.exp_pos _).le
    · rw [indicator_of_notMem hyS, smul_zero, norm_zero]
      positivity
  calc ‖mellin (S.indicator Θ) z‖ ≤ ∫ y in Ioi (0:ℝ),
        C * Real.exp (2 * k ^ 2 / b * σ ^ 2) * Real.exp (-(b / 2) * y ^ k⁻¹) :=
        norm_integral_le_of_norm_le (hint.integrable.const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono hpt)
    _ = C * I * Real.exp (2 * k ^ 2 / b * σ ^ 2) := by
        rw [integral_const_mul]
        ring

theorem ind_qg {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hd : ExpDecay (fun t => Θ (t ^ k)))
    {S : Set ℝ} (hS : S ⊆ Ici 1) :
    QuadraticGrowth (mellin (S.indicator Θ)) ∧
      QuadraticGrowth fun z => mellin (S.indicator Θ) (1 - z) := by
  obtain ⟨K, c, hK, hc0, h⟩ := ind_growth hk hd hS
  refine ⟨qg_of_bound hK hc0 fun z => (h z).trans ?_,
    qg_of_bound hK hc0 fun z => (h (1 - z)).trans ?_⟩
  · have hz := Complex.abs_re_le_norm z
    have hsq : z.re ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    gcongr
  · have hz := Complex.abs_re_le_norm z
    have hsq : (1 - z).re ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      rw [← sq_abs, Complex.sub_re, Complex.one_re]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_le] at hz ⊢
      constructor <;> linarith [norm_nonneg z]
    gcongr

def gInv (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2 + 1))⁻¹ / 2

theorem gammaR_inv_eq (s : ℂ) : (Complex.Gammaℝ s)⁻¹ = s * gInv s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [Complex.Gammaℝ_def]
  · rw [Complex.Gammaℝ_def, gInv, Complex.Gamma_add_one _ (div_ne_zero hs0 two_ne_zero), neg_div,
      Complex.cpow_neg, mul_inv, inv_inv, mul_inv]
    have h2 : s * (s / 2)⁻¹ / 2 = 1 := by field_simp
    calc (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ =
        (s * (s / 2)⁻¹ / 2) * ((Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹) := by
          rw [h2, one_mul]
      _ = _ := by ring

theorem gInv_diff : Differentiable ℂ gInv := by
  have h1 : Differentiable ℂ fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) :=
    (differentiable_id.div_const (2:ℂ)).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : Differentiable ℂ fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹ := by
    have := Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.div_const (2:ℂ)).add_const (1:ℂ))
    simpa [Function.comp_def, one_div] using this
  exact (h1.mul h2).div_const 2

theorem gInv_qg : QuadraticGrowth gInv := by
  have h1 : QuadraticGrowth fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) :=
    qg_congr ((cpow_neg_growth Real.pi_pos).scale (-1 / 2)) fun z => by
      congr 1
      ring
  have h2 : QuadraticGrowth fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹ :=
    qg_congr (qg_affine reciprocal_gamma_growth (1 / 2) 1) fun z => by
      congr 2
      ring
  exact qg_congr ((h1.mul h2).mul (qg_const (1 / 2))) fun z => by
    simp only [gInv]
    ring

theorem gammaR_inv_qg : QuadraticGrowth fun s => (Complex.Gammaℝ s)⁻¹ :=
  qg_congr (qg_id.mul gInv_qg) fun z => (gammaR_inv_eq z).symm

def poleArch (d : ℕ) {Q : ℝ} (hQ : 0 < Q) : Archimedean where
  Q := Q * Real.pi ^ (-(d : ℝ) / 2)
  hQ := by positivity
  r := d
  weight := fun _ => 1 / 2
  shift := fun _ => 0
  hw := fun _ => by norm_num
  hs := fun _ => by simp
  root := 1
  hr := by simp

theorem poleArch_degree (d : ℕ) {Q : ℝ} (hQ : 0 < Q) : (poleArch d hQ).degree = d := by
  show 2 * ∑ _j : Fin d, (1 / 2 : ℝ) = d
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem poleArch_factor (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (s : ℂ) :
    (poleArch d hQ).factor s = (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d := by
  have hs : ((Real.pi : ℂ) ^ (-s / 2)) ^ d = ((Real.pi ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ^ s := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_mul_ofReal_nonneg Real.pi_pos.le]
    push_cast
    congr 1
    ring
  show ((Q * Real.pi ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ^ s *
    ∏ _j : Fin d, Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + 0) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_zero, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hQ.le (by positivity), Complex.Gammaℝ_def, mul_pow, hs,
    show ((1 / 2 : ℝ) : ℂ) * s = s / 2 by push_cast; ring]
  ring

theorem poleArch_conj (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (s : ℂ) :
    (poleArch d hQ).factor (conj s) = conj ((poleArch d hQ).factor s) := by
  rw [poleArch_factor, poleArch_factor, map_mul, map_pow, Complex.Gammaℝ_conj,
    Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hQ.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

def poleG (d m : ℕ) (Q : ℝ) (M : ℂ → ℂ) (c : ℕ → ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ (-s) * ((s - 1) ^ m * (M s + M (1 - s)) * (Complex.Gammaℝ s)⁻¹ ^ d +
    ∑ j ∈ Finset.range m, (c j : ℂ) * (j.factorial : ℂ) * ((-1) ^ j * (s - 1) ^ (m - 1 - j) *
      (Complex.Gammaℝ s)⁻¹ ^ d - (s - 1) ^ m * s ^ (d - 1 - j) * gInv s ^ d))

theorem poleG_term {d m j : ℕ} (hj : j < m) (hm : m < d) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (-1) ^ j * (s - 1) ^ (m - 1 - j) * (Complex.Gammaℝ s)⁻¹ ^ d -
        (s - 1) ^ m * s ^ (d - 1 - j) * gInv s ^ d =
      (s - 1) ^ m * (Complex.Gammaℝ s)⁻¹ ^ d * ((-1) ^ j / (s - 1) ^ (j + 1) - 1 / s ^ (j + 1)) := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have em : (s - 1) ^ m = (s - 1) ^ (m - 1 - j) * (s - 1) ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have ed : s ^ d = s ^ (d - 1 - j) * s ^ (j + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [gammaR_inv_eq, mul_pow, ed, em]
  field_simp

theorem poleG_eq {d m : ℕ} (hm : m < d) (Q : ℝ) (M : ℂ → ℂ) (c : ℕ → ℝ) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    poleG d m Q M c s = (s - 1) ^ m *
      ((Q : ℂ) ^ (-s) * (Complex.Gammaℝ s)⁻¹ ^ d * (M s + M (1 - s) + poleR c m s)) := by
  have hsum : ∑ j ∈ Finset.range m, (c j : ℂ) * (j.factorial : ℂ) * ((-1) ^ j *
      (s - 1) ^ (m - 1 - j) * (Complex.Gammaℝ s)⁻¹ ^ d - (s - 1) ^ m * s ^ (d - 1 - j) *
      gInv s ^ d) = (s - 1) ^ m * (Complex.Gammaℝ s)⁻¹ ^ d * poleR c m s := by
    rw [poleR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [poleG_term (Finset.mem_range.mp hj) hm hs0 hs1]
    ring
  rw [poleG, hsum]
  ring

theorem poleR_symm (c : ℕ → ℝ) (m : ℕ) (s : ℂ) : poleR c m (1 - s) = poleR c m s := by
  unfold poleR
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hv : ((-1 : ℂ) ^ (j + 1))⁻¹ = (-1) ^ (j + 1) := by
    rw [← inv_pow, inv_neg_one]
  rw [show (1 : ℂ) - s - 1 = -s by ring, show (1 : ℂ) - s = -(s - 1) by ring, neg_pow s,
    neg_pow (s - 1)]
  simp only [div_eq_mul_inv, mul_inv, hv, one_mul]
  rw [pow_succ]
  linear_combination (-(c j : ℂ) * (j.factorial : ℂ) * (s ^ (j + 1))⁻¹) * hu

theorem lseries_conj {a : ℕ → ℂ} (ha : ∀ n, (a n).im = 0) (s : ℂ) :
    LSeries a (conj s) = conj (LSeries a s) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def, LSeries.term_def]
  split_ifs
  · simp
  · rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
      map_natCast, map_div₀, Complex.conj_eq_iff_im.mpr (ha n)]

theorem norm_one_div_pow_le {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖z‖) (n : ℕ) :
    ‖1 / z ^ n‖ ≤ r⁻¹ ^ n := by
  rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hr hz) n

theorem poleR_strip (c : ℕ → ℝ) (m : ℕ) {σ₁ σ₂ : ℝ} (h1 : 0 < σ₁) (h2 : σ₂ < 1) {s : ℂ}
    (hs1 : σ₁ ≤ s.re) (hs2 : s.re ≤ σ₂) :
    ‖poleR c m s‖ ≤ ∑ j ∈ Finset.range m,
      ‖(c j : ℂ) * (j.factorial : ℂ)‖ * ((1 - σ₂)⁻¹ ^ (j + 1) + σ₁⁻¹ ^ (j + 1)) := by
  have ha : 1 - σ₂ ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := neg_abs_le (s.re - 1)
    linarith
  have hb : σ₁ ≤ ‖s‖ := le_trans hs1 ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  unfold poleR
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · rw [div_eq_mul_one_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_one_div_pow_le (by linarith) ha _
  · exact norm_one_div_pow_le h1 hb _

theorem fe_of_split {a : Coeff} (hre : RealCoeff a) {d m : ℕ} (hm : m < d) {Q : ℝ} (hQ : 0 < Q)
    {M : ℂ → ℂ} (hMd : Differentiable ℂ M) (hMg : QuadraticGrowth M)
    (hMg' : QuadraticGrowth fun s => M (1 - s))
    (hMs : ∀ σ₁ σ₂ : ℝ, ∃ K, ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖M z‖ ≤ K) (c : ℕ → ℝ)
    (hser : ∀ s : ℂ, 1 < s.re → HasSum (fun n => LSeries.term a s n *
      ((Q : ℂ) ^ s * Complex.Gammaℝ s ^ d)) (M s + M (1 - s) + poleR c m s)) :
    ∃ A : Archimedean, A.degree = d ∧ A.root = 1 ∧ ∃ g : ℂ → ℂ, Continuation a A m g ∧
      NearFE d Q m g ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ m * LSeries a s) ∧
      (∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₂ < 1 → ∃ B, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖(Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ m)‖ ≤ B) ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ m) =
        M s + M (1 - s) + poleR c m s := by
  set g := poleG d m Q M c with hg
  have hQ0 : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hkey : ∀ s : ℂ, 0 < s.re → s ≠ 1 → (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d *
      (g s / (s - 1) ^ m) = M s + M (1 - s) + poleR c m s := by
    intro s hs hs1
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs
    have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hQs : (Q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hQ0)
    rw [hg, poleG_eq hm Q M c hs0 hs1, Complex.cpow_neg, inv_pow]
    field_simp
  have hseries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s / (s - 1) ^ m) := by
    intro s hs
    have hs0 : 0 < s.re := by linarith
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    have hs0' : s ≠ 0 := fun h => by simp [h] at hs0
    have hG := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hQs : (Q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hQ0)
    have hK : ((Q : ℂ) ^ s * Complex.Gammaℝ s ^ d) *
        ((Q : ℂ) ^ (-s) * (Complex.Gammaℝ s)⁻¹ ^ d) = 1 := by
      rw [Complex.cpow_neg, inv_pow]
      field_simp
    have hv : g s / (s - 1) ^ m = (M s + M (1 - s) + poleR c m s) *
        ((Q : ℂ) ^ (-s) * (Complex.Gammaℝ s)⁻¹ ^ d) := by
      rw [hg, poleG_eq hm Q M c hs0' hs1,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hs1))]
      ring
    rw [LSeriesHasSum, hv]
    convert (hser s hs).mul_right ((Q : ℂ) ^ (-s) * (Complex.Gammaℝ s)⁻¹ ^ d) using 1
    funext n
    rw [mul_assoc, hK, mul_one]
  have hgs : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ m * LSeries a s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      simp [h] at hs
    rw [(hseries s hs).LSeries_eq]
    field_simp
  have hp (n : ℕ) : Differentiable ℂ fun s : ℂ => (s - 1) ^ n :=
    (differentiable_id.sub_const 1).pow n
  have hGi : Differentiable ℂ fun s => (Complex.Gammaℝ s)⁻¹ := Complex.differentiable_Gammaℝ_inv
  have hQd : Differentiable ℂ fun s : ℂ => (Q : ℂ) ^ (-s) :=
    differentiable_id.neg.const_cpow (.inl hQ0)
  have hM1 : Differentiable ℂ fun s => M (1 - s) :=
    hMd.comp ((differentiable_const 1).sub differentiable_id)
  have hent : Differentiable ℂ g :=
    hQd.mul ((((hp m).mul (hMd.add hM1)).mul (hGi.pow d)).add
      (Differentiable.fun_sum fun j _ => (differentiable_const _).mul
        ((((differentiable_const _).mul (hp _)).mul (hGi.pow d)).sub
          (((hp m).mul (differentiable_id.pow _)).mul (gInv_diff.pow d)))))
  have qp (n : ℕ) : QuadraticGrowth fun s : ℂ => (s - 1) ^ n :=
    qg_pow (qg_congr (qg_affine qg_id 1 (-1)) fun z => by ring) n
  have hord : QuadraticGrowth g :=
    (cpow_neg_growth hQ).mul (qg_add (((qp m).mul (qg_add hMg hMg')).mul (qg_pow gammaR_inv_qg d))
      (qg_sum _ fun j _ => (qg_const _).mul (qg_sub (((qg_const _).mul (qp _)).mul
        (qg_pow gammaR_inv_qg d)) (((qp m).mul (qg_pow qg_id _)).mul (qg_pow gInv_qg d)))))
  have hfe : NearFE d Q m g := by
    intro s hs hs'
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs'
    have h1s : 0 < (1 - s).re := by simp; linarith
    have h1s1 : 1 - s ≠ 1 := fun h => by
      have : s = 0 := by linear_combination -h
      simp [this] at hs
    rw [hkey s hs hs1, hkey (1 - s) h1s h1s1, poleR_symm, sub_sub_cancel]
    ring
  have hconj : ∀ s, g (conj s) = conj (g s) := by
    have hL : ∀ s : ℂ, 1 < s.re → g (conj s) = conj (g s) := by
      intro s hs
      have hs' : 1 < (conj s).re := by simpa using hs
      rw [hgs s hs, hgs _ hs', map_mul, map_pow, map_sub, map_one, lseries_conj hre]
    have e : (fun s => conj (g (conj s))) = fun s => reflect g (1 - s) :=
      funext fun s => by simp [reflect]
    have hR : Differentiable ℂ fun s => conj (g (conj s)) := by
      rw [e]
      exact (reflect_differentiable hent).comp ((differentiable_const 1).sub differentiable_id)
    have hid := entire_identity hent hR (z := 2) (by
      filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
        (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with s hs
      rw [hL s hs, Complex.conj_conj])
    intro s
    have := congrFun hid (conj s)
    rw [this, Complex.conj_conj]
  have hstrip : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₂ < 1 → ∃ B, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖(Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ m)‖ ≤ B := by
    intro σ₁ σ₂ h1 h2
    obtain ⟨K₁, hK₁⟩ := hMs σ₁ σ₂
    obtain ⟨K₂, hK₂⟩ := hMs (1 - σ₂) (1 - σ₁)
    refine ⟨K₁ + K₂ + ∑ j ∈ Finset.range m,
      ‖(c j : ℂ) * (j.factorial : ℂ)‖ * ((1 - σ₂)⁻¹ ^ (j + 1) + σ₁⁻¹ ^ (j + 1)),
      fun s hs1 hs2 => ?_⟩
    have hs : 0 < s.re := lt_of_lt_of_le h1 hs1
    have hne : s ≠ 1 := fun h => by
      rw [h, Complex.one_re] at hs2
      linarith
    rw [hkey s hs hne]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (hK₁ s hs1 hs2) (hK₂ _ ?_ ?_))) (poleR_strip c m h1 h2 hs1 hs2))
    · rw [Complex.sub_re, Complex.one_re]
      linarith
    · rw [Complex.sub_re, Complex.one_re]
      linarith
  refine ⟨poleArch d hQ, poleArch_degree d hQ, rfl, g,
    ⟨hent, hord.finiteOrder, hseries, fun s hs hs' => ?_⟩, hfe, hgs, hstrip, hkey⟩
  have e1 : 1 - conj s = conj (1 - s) := by simp
  have e2 : conj (1 - s) - 1 = conj (1 - s - 1) := by simp
  rw [e1, e2, poleArch_conj, hconj, ← map_pow, ← map_div₀, ← map_mul, Complex.conj_conj,
    poleArch_factor, poleArch_factor]
  change _ = (1 : ℂ) * _
  rw [one_mul]
  exact hfe s hs hs'

theorem theta_data_loc {a : Coeff} (ha : Ramanujan a) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {D k b : ℝ} (hD : 0 < D) (hk : 0 < k) (hb : 0 < b)
    (hgb : ∀ x₀ > 0, ∃ C, 0 ≤ C ∧ ∀ x ≥ x₀, ‖g x‖ ≤ C * Real.exp (-b * x ^ k⁻¹)) :
    ContinuousOn (twistTheta a g D) (Ioi 0) ∧ ExpDecay (fun t : ℝ => twistTheta a g D (t ^ k)) ∧
      ∀ y > 0, Summable fun n : ℕ => a n * (g ((n : ℝ) * y / D) : ℂ) := by
  have hcut : ∀ x₀ > 0, ContinuousOn (fun x => g (max x x₀)) (Ioi 0) ∧
      ∃ C, 0 ≤ C ∧ ∀ x > 0, ‖g (max x x₀)‖ ≤ C * Real.exp (-b * x ^ k⁻¹) := by
    intro x₀ hx₀
    obtain ⟨C, hC, h⟩ := hgb x₀ hx₀
    refine ⟨hg.comp (continuous_id.max continuous_const).continuousOn
      fun x _ => lt_of_lt_of_le hx₀ (le_max_right x x₀), C, hC, fun x hx => (h _ (le_max_right _ _)).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have : x ^ k⁻¹ ≤ (max x x₀) ^ k⁻¹ :=
      Real.rpow_le_rpow hx.le (le_max_left _ _) (inv_nonneg.mpr hk.le)
    nlinarith
  have hterm : ∀ x₀ > 0, ∀ y, x₀ * D ≤ y → ∀ n : ℕ,
      a n * (g (max ((n : ℝ) * y / D) x₀) : ℂ) = a n * (g ((n : ℝ) * y / D) : ℂ) := by
    intro x₀ hx₀ y hy n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hy0 : 0 ≤ y := le_trans (by positivity) hy
      have : x₀ ≤ (n : ℝ) * y / D := by
        rw [le_div_iff₀ hD]
        nlinarith
      rw [max_eq_left this]
  have hagree : ∀ x₀ > 0, ∀ y, x₀ * D ≤ y →
      twistTheta a (fun x => g (max x x₀)) D y = twistTheta a g D y := fun x₀ hx₀ y hy =>
    tsum_congr (hterm x₀ hx₀ y hy)
  refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
  · have hx₀ : 0 < y / 2 / D := by have := mem_Ioi.mp hy; positivity
    obtain ⟨hc, C, hC, hbd⟩ := hcut _ hx₀
    have h := (twistTheta_data ha hc hD hk hb hC hbd).1
    refine ((h.continuousAt (Ioi_mem_nhds (mem_Ioi.mp hy))).congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds (half_lt_self (mem_Ioi.mp hy))] with z hz
    exact hagree _ hx₀ z (by rw [div_mul_cancel₀ _ hD.ne']; exact (mem_Ioi.mp hz).le)
  · have hx₀ : 0 < 1 / D := by positivity
    obtain ⟨hc, C, hC, hbd⟩ := hcut _ hx₀
    obtain ⟨b', C', hb', hC', h⟩ := (twistTheta_data ha hc hD hk hb hC hbd).2.1
    refine ⟨b', C', hb', hC', fun t ht => ?_⟩
    show ‖twistTheta a g D (t ^ k)‖ ≤ _
    rw [← hagree _ hx₀ (t ^ k) (by rw [one_div_mul_cancel hD.ne']; exact Real.one_le_rpow ht hk.le)]
    exact h t ht
  · have hx₀ : 0 < y / D := by have := hy; positivity
    obtain ⟨hc, C, hC, hbd⟩ := hcut _ hx₀
    have h := (twistTheta_data ha hc hD hk hb hC hbd).2.2 y hy
    exact h.congr (hterm _ hx₀ y (by rw [div_mul_cancel₀ _ hD.ne']))

theorem ind_strip {Θ : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hd : ExpDecay (fun t => Θ (t ^ k)))
    {S : Set ℝ} (hS : S ⊆ Ici 1) (σ₁ σ₂ : ℝ) :
    ∃ K, ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖mellin (S.indicator Θ) z‖ ≤ K := by
  obtain ⟨K, c, hK, hc, h⟩ := ind_growth hk hd hS
  refine ⟨K * Real.exp (c * (|σ₁| + |σ₂|) ^ 2), fun z h1 h2 => (h z).trans ?_⟩
  have hsq : z.re ^ 2 ≤ (|σ₁| + |σ₂|) ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le σ₁, abs_nonneg σ₂]) (by linarith [le_abs_self σ₂, abs_nonneg σ₁])
  gcongr

theorem fePole {a : Coeff} (ha : Ramanujan a) (hre : RealCoeff a) {d k : ℕ} (hk : k < d)
    {Q : ℝ} (hQ : 0 < Q) {Φ : ℝ → ℝ} (hΦc : ContinuousOn Φ (Ioi 0)) (hΦ0 : ∀ x > 0, 0 ≤ Φ x)
    (hΦm : ∀ s : ℂ, 0 < s.re → HasMellin (fun x => (Φ x : ℂ)) s (Complex.Gammaℝ s ^ d))
    {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b)
    (hΦb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      ‖Φ x‖ ≤ C * x ^ (-(1 / 2 : ℝ)) * Real.exp (-b * x ^ κ⁻¹)) (c : ℕ → ℝ)
    (hsym : ∀ y > 0, twistTheta a Φ Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (twistTheta a Φ Q y⁻¹ -
        ((y * ∑ j ∈ Finset.range k, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ))) :
    ∃ A : Archimedean, A.degree = d ∧ A.root = 1 ∧ ∃ g : ℂ → ℂ, Continuation a A k g ∧
      NearFE d Q k g ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ k * LSeries a s) ∧
      (∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₂ < 1 → ∃ B, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖(Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ k)‖ ≤ B) ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ k) =
        mellin ((Ioi 1).indicator (twistTheta a Φ Q)) s +
          mellin ((Ioi 1).indicator (twistTheta a Φ Q)) (1 - s) + poleR c k s := by
  have hloc : ∀ x₀ > 0, ∃ C, 0 ≤ C ∧ ∀ x ≥ x₀, ‖Φ x‖ ≤ C * Real.exp (-b * x ^ κ⁻¹) := by
    intro x₀ hx₀
    obtain ⟨C, hC, h⟩ := hΦb
    refine ⟨C * x₀ ^ (-(1 / 2 : ℝ)), by positivity, fun x hx => (h x (lt_of_lt_of_le hx₀ hx)).trans ?_⟩
    have := Real.rpow_le_rpow_of_nonpos hx₀ hx (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    gcongr
  obtain ⟨hcont, hdec, _⟩ := theta_data_loc ha hΦc hQ hκ hb hloc
  obtain ⟨hg1, hg2⟩ := ind_qg hκ hdec (S := Ioi 1) Ioi_subset_Ici_self
  refine fe_of_split hre hk hQ (ind_diff hκ hcont hdec measurableSet_Ioi Ioi_subset_Ici_self)
    hg1 hg2 (ind_strip hκ hdec Ioi_subset_Ici_self) c fun s hs => ?_
  rw [← split_eq hκ hcont hdec c hsym hs]
  exact theta_hasSum_mellin ha hΦ0 hQ hs (hΦm s (by linarith))

end Selberg.Positive
