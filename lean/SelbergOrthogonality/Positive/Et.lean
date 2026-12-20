module

public import SelbergOrthogonality.Positive.Error

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Finset Topology

namespace Selberg.Positive

theorem int_kap_sub (f : ℝ → ℝ) {x B m : ℝ} (hx : 0 < x) (hB : 0 < B) (hm : 0 ≤ m) :
    ∫ t in Ioi 0, f t * kap0 ((t / x - m) / B) =
      x * B * ∫ v in (0:ℝ)..1, kap0 v * f ((m + B * v) * x) := by
  set g : ℝ → ℝ := fun t => f t * kap0 ((t / x - m) / B)
  have h1 : ∫ t in Ioi 0, g t = ∫ t, g t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    simp only [g]
    rw [kap0_zero, mul_zero]
    rintro ⟨hv, -⟩
    apply ht
    have h2 : 0 < t / x - m := by
      by_contra hc
      push Not at hc
      have : (t / x - m) / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hB.le
      linarith
    have h3 : 0 < t / x := by linarith
    exact (div_pos_iff_of_pos_right hx).mp h3
  have hxB : 0 < x * B := mul_pos hx hB
  have h2 : ∫ v, g (x * B * v + m * x) = (x * B)⁻¹ * ∫ t, g t := by
    have e1 := Measure.integral_comp_mul_left (fun t => g (t + m * x)) (x * B)
    have e2 := integral_add_right_eq_self (μ := volume) g (m * x)
    simp only [smul_eq_mul] at e1
    rw [e1, e2, abs_of_pos (inv_pos.mpr hxB)]
  have h3 : ∀ v, g (x * B * v + m * x) = kap0 v * f ((m + B * v) * x) := by
    intro v
    simp only [g]
    have e : ((x * B * v + m * x) / x - m) / B = v := by
      field_simp
      ring
    rw [e, mul_comm]
    congr 2
    ring
  simp_rw [h3] at h2
  have h4 : ∫ v, kap0 v * f ((m + B * v) * x) = ∫ v in (0:ℝ)..1, kap0 v * f ((m + B * v) * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [kap0_zero, zero_mul]
    exact fun h => hv ⟨h.1, h.2.le⟩
  rw [h1, ← h4, h2]
  field_simp

theorem integrableOn_of_bound {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    {p q M : ℝ} (hb : ∀ t, 0 < t → |φ t| ≤ (Icc p q).indicator (fun _ => M) t) :
    IntegrableOn φ (Ioi 0) := by
  have hg : Integrable ((Icc p q).indicator (fun _ : ℝ => M)) (volume.restrict (Ioi 0)) := by
    refine Integrable.restrict ?_
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  refine hg.mono' hφ ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht

theorem exists_bound_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {p q : ℝ} (hp : 0 < p) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc p q, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono fun t ht => lt_of_lt_of_le hp ht.1)
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩

theorem fpart_eq {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ}
    (hfm : Measurable f) (hfc : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    fpart c ρ j f x = sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1))
      (fun m => ∫ v in (0:ℝ)..1, kap0 v * f ((m + Bk j * v) * x)) := by
  set a : ℝ := (2:ℝ) ^ j
  set b : ℝ := (2:ℝ) ^ (j + 1)
  set B := Bk j
  have hB : 0 < B := Bk_pos j
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha0 : 0 < a := by linarith
  have hab : a ≤ b := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hxB : 0 < x * B := mul_pos hx hB
  set κ : ℝ → ℝ → ℝ := fun t m => kap0 ((t / x - m) / B)
  have hκc : Continuous (fun z : ℝ × ℝ => κ z.1 z.2) := by
    simp only [κ]
    exact kap0_contDiff.continuous.comp (by fun_prop)
  have hκ0 : ∀ t m, κ t m ≠ 0 → m * x < t ∧ t < (m + B) * x := by
    intro t m hne
    have hv : (t / x - m) / B ∈ Ioo (0:ℝ) 1 := by
      by_contra hc
      exact hne (kap0_zero hc)
    obtain ⟨h1, h2⟩ := hv
    have h1' : 0 < t / x - m := (div_pos_iff_of_pos_right hB).mp h1
    have h2' : t / x - m < B := by rwa [div_lt_one hB] at h2
    constructor
    · have : m < t / x := by linarith
      rwa [lt_div_iff₀ hx] at this
    · have : t / x < m + B := by linarith
      rwa [div_lt_iff₀ hx] at this
  obtain ⟨Mf, hMf0, hMf⟩ := exists_bound_Icc hfc (p := a * x) (q := (b + B) * x) (mul_pos ha0 hx)
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_bound_Icc h.cont (p := a) (q := b) ha0
  have hK0 := K0_nonneg
  set F : ℝ × ℝ → ℝ := fun z => f z.1 * (ρ z.2 * κ z.1 z.2)
  have hFm : Measurable F := by
    simp only [F]
    exact (hfm.comp measurable_fst).mul ((h.meas.comp measurable_snd).mul hκc.measurable)
  set g1 : ℝ → ℝ := (Icc (a * x) ((b + B) * x)).indicator (fun _ => Mf * Mρ * K0)
  have hFb : ∀ t m, 0 < t → m ∈ Ioc a b → |F (t, m)| ≤ g1 t * 1 := by
    intro t m ht hm
    rw [mul_one]
    by_cases hz : κ t m = 0
    · simp only [F, hz, mul_zero, abs_zero]
      simp only [g1, indicator]
      split_ifs <;> positivity
    · obtain ⟨h1, h2⟩ := hκ0 t m hz
      have htI : t ∈ Icc (a * x) ((b + B) * x) := by
        constructor
        · nlinarith [hm.1]
        · nlinarith [hm.2]
      simp only [g1, indicator_of_mem htI, F, abs_mul]
      have e1 := hMf t htI
      have e2 := hMρ m ⟨hm.1.le, hm.2⟩
      have e3 := abs_kap0_le ((t / x - m) / B)
      calc |f t| * (|ρ m| * |κ t m|) ≤ Mf * (Mρ * K0) := by
            gcongr
      _ = Mf * Mρ * K0 := by ring
  have hg1 : Integrable g1 (volume.restrict (Ioi 0)) := by
    refine Integrable.restrict ?_
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  have hone : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc a b)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact integrable_const 1
  have hFi : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc a b))) := by
    refine (hg1.mul_prod hone).mono' hFm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)]
    exact Eventually.of_forall fun z hz => by
      rw [Real.norm_eq_abs]; exact hFb z.1 z.2 hz.1 hz.2
  have hswap := integral_integral_swap (f := fun t m => F (t, m)) hFi
  have hleft := hFi.integral_prod_left
  have hinner : ∀ t, ∫ m in Ioc a b, F (t, m) = f t * ∫ m in a..b, ρ m * κ t m := by
    intro t
    rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
  have hinner2 : ∀ m, 0 ≤ m → ∫ t in Ioi 0, F (t, m) = ρ m * (x * B *
      ∫ v in (0:ℝ)..1, kap0 v * f ((m + B * v) * x)) := by
    intro m hm
    have e : ∀ t, F (t, m) = ρ m * (f t * kap0 ((t / x - m) / B)) := fun t => by
      simp only [F, κ]; ring
    simp_rw [e]
    rw [integral_const_mul, int_kap_sub f hx hB hm]
  set S := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  have hk : ∀ k ∈ S, IntegrableOn (fun t => f t * κ t k) (Ioi 0) := by
    intro k hk
    have hk1 : (1:ℝ) ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      have h1 : 1 ≤ ⌊a⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ha1).ne'
      exact_mod_cast (h1.trans this.le)
    obtain ⟨Mk, hMk0, hMk⟩ := exists_bound_Icc hfc (p := k * x) (q := (k + B) * x)
      (mul_pos (by linarith) hx)
    refine integrableOn_of_bound ((hfm.mul (hκc.measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable) (p := k * x)
      (q := (k + B) * x) (M := Mk * K0) fun t ht => ?_
    by_cases hz : κ t k = 0
    · simp only [hz, mul_zero, abs_zero]
      simp only [indicator]
      split_ifs <;> positivity
    · obtain ⟨h1, h2⟩ := hκ0 t k hz
      have htI : t ∈ Icc ((k:ℝ) * x) ((k + B) * x) := ⟨h1.le, h2.le⟩
      rw [indicator_of_mem htI, abs_mul]
      exact mul_le_mul (hMk t htI) (abs_kap0_le _) (abs_nonneg _) hMk0
  set Jv : ℝ → ℝ := fun m => ∫ v in (0:ℝ)..1, kap0 v * f ((m + B * v) * x)
  show ∫ t in Ioi 0, f t * ((x * B)⁻¹ * (∑ k ∈ S, c k * κ t k - ∫ m in a..b, ρ m * κ t m)) =
    ∑ k ∈ S, c k * Jv k - ∫ m in a..b, ρ m * Jv m
  have e : ∀ t, f t * ((x * B)⁻¹ * (∑ k ∈ S, c k * κ t k - ∫ m in a..b, ρ m * κ t m)) =
      (x * B)⁻¹ * (∑ k ∈ S, c k * (f t * κ t k)) -
        (x * B)⁻¹ * ∫ m in Ioc a b, F (t, m) := by
    intro t
    rw [hinner t]
    have : ∑ k ∈ S, c k * (f t * κ t k) = f t * ∑ k ∈ S, c k * κ t k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    ring
  simp_rw [e]
  have hA : Integrable (fun t => (x * B)⁻¹ * ∑ k ∈ S, c k * (f t * κ t k))
      (volume.restrict (Ioi 0)) :=
    (integrable_finsetSum S fun k hk' => (hk k hk').const_mul (c k)).const_mul _
  rw [integral_sub hA (hleft.const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum S fun k hk' => (hk k hk').const_mul (c k)]
  have hswap' : ∫ t in Ioi 0, ∫ m in Ioc a b, F (t, m) =
      ∫ m in Ioc a b, ρ m * (x * B * Jv m) := by
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioc fun m hm => ?_
    exact hinner2 m (ha0.le.trans hm.1.le)
  rw [hswap']
  have hsum : ∑ k ∈ S, ∫ t in Ioi 0, c k * (f t * κ t k) = ∑ k ∈ S, c k * (x * B * Jv k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    congr 1
    exact int_kap_sub f hx hB (Nat.cast_nonneg k)
  rw [hsum, intervalIntegral.integral_of_le hab]
  have e2 : ∀ m, ρ m * (x * B * Jv m) = x * B * (ρ m * Jv m) := fun m => by ring
  simp_rw [e2]
  rw [integral_const_mul]
  have e3 : ∀ k ∈ S, (x * B)⁻¹ * (c k * (x * B * Jv k)) = c k * Jv k := fun k _ => by
    field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl e3]
  congr 1
  field_simp

theorem continuousOn_Jv {f : ℝ → ℝ} (hfc : ContinuousOn f (Ioi 0)) {x B a b : ℝ} (hx : 0 < x)
    (hB : 0 ≤ B) (ha : 0 < a) :
    ContinuousOn (fun m => ∫ v in (0:ℝ)..1, kap0 v * f ((m + B * v) * x)) (Icc a b) := by
  refine contOn_param zero_le_one ?_
  refine (kap0_contDiff.continuous.comp continuous_snd).continuousOn.mul ?_
  refine hfc.comp (by fun_prop) fun z hz => ?_
  obtain ⟨h1, h2⟩ := hz
  show 0 < (z.1 + B * z.2) * x
  have : 0 ≤ B * z.2 := mul_nonneg hB h2.1
  have : 0 < z.1 := lt_of_lt_of_le ha h1.1
  positivity

theorem rpart_eq {c : ℕ → ℝ} {ρ : ℝ → ℝ} (d : ℕ) (Q : ℝ) (j : ℕ) {f : ℝ → ℝ}
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y) {x : ℝ} (hx : 0 < x) :
    rpart d Q c ρ j f x = sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1))
      (fun m => -(∫ v in (0:ℝ)..1, kap0 v * f ((m + Bk j * v) * x)) + f (m * x)) := by
  unfold rpart
  refine sInt_congr (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) fun m hm _ => ?_
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm.le
  have hin : ∫ v in (0:ℝ)..1, kap0 v * Rop d Q f ((m + Bk j * v) * x) =
      -∫ v in (0:ℝ)..1, kap0 v * f ((m + Bk j * v) * x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le zero_le_one] at hv
    have : 0 < (m + Bk j * v) * x := by
      have := mul_nonneg (Bk_pos j).le hv.1
      positivity
    rw [hR _ this]
    ring
  rw [hin, hR _ (mul_pos hm0 hx)]
  ring

theorem Wl_eq {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (d : ℕ) (Q : ℝ) (j : ℕ)
    {f : ℝ → ℝ} (hfm : Measurable f) (hfc : ContinuousOn f (Ioi 0))
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y) {x : ℝ} (hx : 0 < x) :
    Wl d Q c ρ j f x = sInt c ρ ((2:ℝ) ^ j) ((2:ℝ) ^ (j + 1)) (fun m => f (m * x)) := by
  have ha : (0:ℝ) < 2 ^ j := by positivity
  have hab : (2:ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hρ : ContinuousOn ρ (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))) :=
    h.cont.mono fun m hm => lt_of_lt_of_le ha hm.1
  have hJ := continuousOn_Jv hfc hx (Bk_pos j).le ha (b := 2 ^ (j + 1))
  have hf' : ContinuousOn (fun m => f (m * x)) (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))) :=
    hfc.comp (by fun_prop) fun m hm => mul_pos (lt_of_lt_of_le ha hm.1) hx
  unfold Wl
  rw [fpart_eq h j hfm hfc hx, rpart_eq d Q j hR hx, ← sInt_add]
  · refine sInt_congr hab fun m _ _ => by ring
  · exact (hρ.mul hJ).intervalIntegrable_of_Icc hab
  · exact (hρ.mul (hJ.neg.add hf')).intervalIntegrable_of_Icc hab

theorem Ws_eq {c : ℕ → ℝ} {ρ : ℝ → ℝ} (d : ℕ) (Q : ℝ) (j0 : ℕ) {f : ℝ → ℝ}
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y) {x : ℝ} (hx : 0 < x) :
    Ws d Q c ρ j0 f x = sInt c ρ 0 ((2:ℝ) ^ j0) (fun m => f (m * x)) := by
  unfold Ws
  rw [← sInt_neg]
  refine sInt_congr (by positivity) fun m hm _ => ?_
  rw [hR _ (mul_pos hm hx), neg_neg]

theorem sInt_split {c : ℕ → ℝ} {ρ : ℝ → ℝ} {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r)
    {φ : ℝ → ℝ} (h1 : IntervalIntegrable (fun m => ρ m * φ m) volume p q)
    (h2 : IntervalIntegrable (fun m => ρ m * φ m) volume q r) :
    sInt c ρ p q φ + sInt c ρ q r φ = sInt c ρ p r φ := by
  unfold sInt
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor hpq) (Nat.floor_le_floor hqr)]
  ring

theorem Et_tendsto {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ}
    (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f)
    (hfm : Measurable f) (hfc : ContinuousOn f (Ioi 0)) (hR : ∀ y, 0 < y → Rop d Q f y = -f y)
    {x : ℝ} (hx : 0 < x)
    (hI : ∀ T, 0 ≤ T → IntervalIntegrable (fun m => ρ m * f (m * x)) volume 0 T) :
    Tendsto (fun J : ℕ => sInt c ρ 0 ((2:ℝ) ^ (j0 + J)) (fun m => f (m * x))) atTop
      (𝓝 (Et d Q c ρ j0 f x)) := by
  have hs := (tsum_Wl_le h d hQ hd j0 hf hx).1
  have ht := (hs.hasSum.tendsto_sum_nat).const_add (Ws d Q c ρ j0 f x)
  unfold Et
  refine ht.congr fun J => ?_
  induction J with
  | zero => simp [Ws_eq d Q j0 hR hx]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Wl_eq h d Q (j0 + J) hfm hfc hR hx,
      show j0 + (J + 1) = j0 + J + 1 by ring]
    have h0 : (0:ℝ) ≤ 2 ^ (j0 + J) := by positivity
    have h1 : (2:ℝ) ^ (j0 + J) ≤ 2 ^ (j0 + J + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    refine sInt_split h0 h1 (hI _ h0) ?_
    exact (hI _ (h0.trans h1)).mono_set (uIcc_subset_uIcc (by simp [h0, h1]) (by simp [h0.trans h1]))

theorem Et_eq_of_tendsto {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ}
    (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f)
    (hfm : Measurable f) (hfc : ContinuousOn f (Ioi 0)) (hR : ∀ y, 0 < y → Rop d Q f y = -f y)
    {x : ℝ} (hx : 0 < x)
    (hI : ∀ T, 0 ≤ T → IntervalIntegrable (fun m => ρ m * f (m * x)) volume 0 T) {S : ℝ}
    (hS : Tendsto (fun T => sInt c ρ 0 T (fun m => f (m * x))) atTop (𝓝 S)) :
    Et d Q c ρ j0 f x = S := by
  have h1 := Et_tendsto h d hQ hd j0 hf hfm hfc hR hx hI
  have h2 : Tendsto (fun J : ℕ => (2:ℝ) ^ (j0 + J)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun n => ⟨n, by omega⟩)
  exact tendsto_nhds_unique h1 (hS.comp h2)

end Selberg.Positive
