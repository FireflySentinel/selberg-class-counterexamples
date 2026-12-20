module

public import SelbergDefinitions.Positive.SB
public import SelbergOrthogonality.Positive.Lin

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal

namespace Selberg.Positive

def ind1 (S : Set ℝ) (y : ℝ) : ℝ≥0∞ := S.indicator (fun _ => (1:ℝ≥0∞)) y

def Gs (c : ℕ → ℝ) (ρ : ℝ → ℝ) (S : Set ℝ) (σ y : ℝ) : ℝ≥0∞ :=
  (∑' n : ℕ, ind1 S (y / n) * ‖c n‖ₑ * ENNReal.ofReal ((n:ℝ) ^ (σ - 1))) +
  ∫⁻ m in Ioi 0, ind1 S (y / m) * ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1))

theorem measurable_ind1 {S : Set ℝ} (hS : MeasurableSet S) : Measurable (ind1 S) :=
  measurable_const.indicator hS

theorem lintegral_comp_mul_pos (g : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, g (a * x) = ENNReal.ofReal a⁻¹ * ∫⁻ y, g y := by
  have h1 := lintegral_map_equiv g (MeasurableEquiv.mulLeft₀ a ha.ne') (μ := volume)
  simp only [MeasurableEquiv.coe_mulLeft₀] at h1
  rw [← h1, Real.map_volume_mul_left ha.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr ha)]
  rfl

theorem lintegral_scale (Y : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (σ : ℝ)
    {m : ℝ} (hm : 0 < m) :
    ∫⁻ x in S, ‖Y (m * x)‖ₑ * ENNReal.ofReal (x ^ (-σ)) =
      ENNReal.ofReal (m ^ (σ - 1)) *
        ∫⁻ y in Ioi 0, ind1 S (y / m) * ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) := by
  set h : ℝ → ℝ≥0∞ := fun y => ind1 S (y / m) * ‖Y y‖ₑ * ENNReal.ofReal ((y / m) ^ (-σ))
  have e1 : ∫⁻ x in S, ‖Y (m * x)‖ₑ * ENNReal.ofReal (x ^ (-σ)) = ∫⁻ x, h (m * x) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    simp only [h, mul_div_cancel_left₀ x hm.ne', ind1]
    by_cases hx : x ∈ S <;> simp [hx]
  have e2 : ∫⁻ y, h y = ∫⁻ y in Ioi 0, h y := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp [hy]
    · have : y / m ∉ S := fun h' => by
        have h0 := hS0 h'
        simp only [mem_Ioi] at h0 hy
        exact hy (by have := (div_pos_iff_of_pos_right hm).mp h0; linarith)
      simp [hy, h, ind1, this]
  rw [e1, lintegral_comp_mul_pos h hm, e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : (0:ℝ) < y := hy
  simp only [h]
  have e3 : (y / m) ^ (-σ) = y ^ (-σ) * m ^ σ := by
    rw [div_rpow hy0.le hm.le, rpow_neg hm.le, div_inv_eq_mul]
  have e4 : m ^ (σ - 1) = m⁻¹ * m ^ σ := by
    rw [rpow_sub hm, rpow_one]; ring
  rw [e3, e4, ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ENNReal.ofReal_mul (by positivity)]
  ring

theorem enorm_SB_le (c : ℕ → ℝ) (ρ : ℝ → ℝ) (Y : ℝ → ℝ) (x : ℝ) :
    ‖SB c ρ Y x‖ₑ ≤ (∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) + ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ := by
  unfold SB
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · exact enorm_tsum_le_tsum_enorm.trans (le_of_eq (by simp only [enorm_mul]))
  · exact (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (by simp only [enorm_mul]))

theorem lintegral_SB_major {c : ℕ → ℝ} {ρ : ℝ → ℝ} (hc0 : c 0 = 0) (hρ : Measurable ρ) {Y : ℝ → ℝ}
    (hY : Measurable Y) {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (σ : ℝ) :
    ∫⁻ x in S, ((∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) +
          ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ) * ENNReal.ofReal (x ^ (-σ)) =
      ∫⁻ y in Ioi 0, ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * Gs c ρ S σ y := by
  set w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (-σ))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  set u : ℝ → ℝ → ℝ≥0∞ := fun m y => ind1 S (y / m) * ‖Y y‖ₑ * w y
  have hu : Measurable (Function.uncurry u) :=
    (((measurable_ind1 hS).comp (measurable_snd.div measurable_fst)).mul
      (hY.comp measurable_snd).enorm).mul (hw.comp measurable_snd)
  have hcn : ∀ n : ℕ, ∫⁻ x in S, ‖c n‖ₑ * ‖Y (n * x)‖ₑ * w x =
      ‖c n‖ₑ * ENNReal.ofReal ((n:ℝ) ^ (σ - 1)) * ∫⁻ y in Ioi 0, u n y := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [hc0]
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      simp only [mul_assoc]
      rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_scale Y hS hS0 σ hn']
  have hρm : ∀ m ∈ Ioi (0:ℝ), ∫⁻ x in S, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ * w x =
      ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1)) * ∫⁻ y in Ioi 0, u m y := by
    intro m hm
    simp only [mul_assoc]
    rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_scale Y hS hS0 σ hm]
  calc ∫⁻ x in S, ((∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) +
          ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ) * w x
      = (∑' n : ℕ, ∫⁻ x in S, ‖c n‖ₑ * ‖Y (n * x)‖ₑ * w x) +
          ∫⁻ m in Ioi 0, ∫⁻ x in S, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ * w x := by
        simp only [add_mul, ← ENNReal.tsum_mul_right]
        rw [lintegral_add_left]
        · congr 1
          · rw [lintegral_tsum (f := fun n x => ‖c n‖ₑ * ‖Y (n * x)‖ₑ * w x) fun n =>
              ((measurable_const.mul (hY.comp (measurable_const.mul measurable_id)).enorm).mul
                hw).aemeasurable]
          · rw [← lintegral_lintegral_swap]
            · refine lintegral_congr fun x => ?_
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
            · exact (((hρ.comp measurable_snd).enorm.mul
                (hY.comp (measurable_snd.mul measurable_fst)).enorm).mul
                (hw.comp measurable_fst)).aemeasurable
        · exact Measurable.tsum fun n => (measurable_const.mul
            (hY.comp (measurable_const.mul measurable_id)).enorm).mul hw
    _ = (∑' n : ℕ, ‖c n‖ₑ * ENNReal.ofReal ((n:ℝ) ^ (σ - 1)) * ∫⁻ y in Ioi 0, u n y) +
          ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1)) * ∫⁻ y in Ioi 0, u m y := by
        rw [setLIntegral_congr_fun measurableSet_Ioi hρm]
        simp only [hcn]
    _ = ∫⁻ y in Ioi 0, ‖Y y‖ₑ * w y * Gs c ρ S σ y := by
        unfold Gs
        simp only [mul_add]
        rw [lintegral_add_left]
        · congr 1
          · simp only [← ENNReal.tsum_mul_left]
            rw [lintegral_tsum]
            · refine tsum_congr fun n => ?_
              rw [← lintegral_const_mul' _ _ (by finiteness)]
              refine lintegral_congr fun y => ?_
              simp only [u]
              ring
            · intro n
              exact ((hY.enorm.mul hw).mul ((((measurable_ind1 hS).comp
                (measurable_id.div_const _)).mul measurable_const).mul measurable_const)).aemeasurable
          · have e : ∀ y, ‖Y y‖ₑ * w y * ∫⁻ m in Ioi 0, ind1 S (y / m) * ‖ρ m‖ₑ *
                ENNReal.ofReal (m ^ (σ - 1)) = ∫⁻ m in Ioi 0, ‖ρ m‖ₑ *
                ENNReal.ofReal (m ^ (σ - 1)) * u m y := fun y => by
              rw [← lintegral_const_mul' _ _ (by finiteness)]
              refine lintegral_congr fun m => ?_
              simp only [u]
              ring
            simp only [e]
            rw [lintegral_lintegral_swap]
            · refine lintegral_congr fun m => ?_
              rw [lintegral_const_mul' _ _ (by finiteness)]
            · exact ((hρ.comp measurable_snd).enorm.mul (ENNReal.measurable_ofReal.comp
                (measurable_snd.pow_const _))).mul (hu.comp measurable_swap) |>.aemeasurable
        · exact (hY.enorm.mul hw).mul (Measurable.tsum fun n =>
            (((measurable_ind1 hS).comp (measurable_id.div_const _)).mul measurable_const).mul
              measurable_const)

theorem sum_rpow_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, (n:ℝ) ^ (s - 1) ≤ (N:ℝ) ^ s / s := by
  induction N with
  | zero => simp [zero_rpow hs0.ne']
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N)]
    set M : ℝ := ((N + 1 : ℕ) : ℝ)
    have hM : 1 ≤ M := by simp [M]
    have hM0 : 0 < M := by linarith
    have hN : (N:ℝ) = M * (1 + (-1 / M)) := by
      simp only [M]; push_cast; field_simp; ring
    have hB := rpow_one_add_le_one_add_mul_self (s := -1 / M) (by
      rw [le_div_iff₀ hM0]; linarith) hs0.le hs1
    have hNs : (N:ℝ) ^ s ≤ M ^ s - s * M ^ (s - 1) := by
      rw [hN, mul_rpow hM0.le (by
        have : 1 / M ≤ 1 := by rw [div_le_one hM0]; exact hM
        have : -1 / M = -(1 / M) := by ring
        linarith)]
      have e : M ^ (s - 1) = M ^ s * M⁻¹ := by rw [rpow_sub_one hM0.ne', div_eq_mul_inv]
      rw [e]
      have hMs := rpow_pos_of_pos hM0 s
      calc M ^ s * (1 + -1 / M) ^ s ≤ M ^ s * (1 + s * (-1 / M)) :=
            mul_le_mul_of_nonneg_left hB hMs.le
        _ = M ^ s - s * (M ^ s * M⁻¹) := by ring
    calc ∑ n ∈ Finset.Ioc 0 N, (n:ℝ) ^ (s - 1) + M ^ (s - 1) ≤ (N:ℝ) ^ s / s + M ^ (s - 1) := by
          linarith
      _ ≤ M ^ s / s := by
          rw [div_add' _ _ _ hs0.ne', div_le_div_iff_of_pos_right hs0]
          linarith

theorem lintegral_Ioc_rpow {r : ℝ} (hr : -1 < r) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ m in Ioc a b, ENNReal.ofReal (m ^ r) = ENNReal.ofReal ((b ^ (r + 1) - a ^ (r + 1)) / (r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl hr)]
  · exact (intervalIntegral.intervalIntegrable_rpow' hr (a := a) (b := b)).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with m hm
    exact rpow_nonneg (ha.trans hm.1.le) _

theorem lintegral_SB_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} (hc0 : c 0 = 0) (hρ : Measurable ρ) {Y : ℝ → ℝ}
    (hY : Measurable Y) {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (σ : ℝ) :
    ∫⁻ x in S, ‖SB c ρ Y x‖ₑ * ENNReal.ofReal (x ^ (-σ)) ≤
      ∫⁻ y in Ioi 0, ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * Gs c ρ S σ y :=
  (lintegral_mono fun x => by gcongr; exact enorm_SB_le c ρ Y x).trans
    (le_of_eq (lintegral_SB_major hc0 hρ hY hS hS0 σ))

def gS (a σ β ε y : ℝ) : ℝ := max ((y / a) ^ (σ - β)) ((y / a) ^ (σ + ε))

def CG (σ β ε : ℝ) : ℝ := 2 / (σ + ε) + 1 / (σ - β)

theorem gS_nonneg (a σ β ε : ℝ) {y : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) : 0 ≤ gS a σ β ε y :=
  le_max_of_le_left (rpow_nonneg (div_nonneg hy ha) _)

theorem Gs_coef_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {σ : ℝ}
    (hs0 : 0 < σ + ε) (hs1 : σ + ε ≤ 1) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (∑' n : ℕ, ind1 (Ioi a) (y / n) * ‖c n‖ₑ * ENNReal.ofReal ((n:ℝ) ^ (σ - 1))) ≤
      ENNReal.ofReal (K / (σ + ε) * (y / a) ^ (σ + ε)) := by
  have hK := h.K_nonneg
  set T := y / a
  have hT : 0 < T := div_pos hy ha
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊T⌋₊)]
  · calc ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, ind1 (Ioi a) (y / n) * ‖c n‖ₑ * ENNReal.ofReal ((n:ℝ) ^ (σ - 1))
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, ENNReal.ofReal (K * (n:ℝ) ^ (σ + ε - 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1:ℝ) ≤ n := by
            have := (Finset.mem_Ioc.mp hn).1
            exact_mod_cast this
          have hn0 : (0:ℝ) < n := by linarith
          have hind : ind1 (Ioi a) (y / n) ≤ 1 := by
            unfold ind1; exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _)
          calc ind1 (Ioi a) (y / n) * ‖c n‖ₑ * ENNReal.ofReal ((n:ℝ) ^ (σ - 1))
              ≤ 1 * ENNReal.ofReal (K * (n:ℝ) ^ ε) * ENNReal.ofReal ((n:ℝ) ^ (σ - 1)) := by
                gcongr
                rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (h.coef n)
            _ = ENNReal.ofReal (K * (n:ℝ) ^ (σ + ε - 1)) := by
                rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [mul_assoc, ← rpow_add hn0]
                ring_nf
      _ = ENNReal.ofReal (K * ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, (n:ℝ) ^ (σ + ε - 1)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
      _ ≤ ENNReal.ofReal (K / (σ + ε) * T ^ (σ + ε)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := sum_rpow_le hs0 hs1 ⌊T⌋₊
          have h2 : (⌊T⌋₊ : ℝ) ^ (σ + ε) ≤ T ^ (σ + ε) :=
            rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hT.le) hs0.le
          calc K * ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, (n:ℝ) ^ (σ + ε - 1) ≤ K * ((⌊T⌋₊ : ℝ) ^ (σ + ε) / (σ + ε)) :=
                mul_le_mul_of_nonneg_left h1 hK
            _ ≤ K * (T ^ (σ + ε) / (σ + ε)) := by gcongr
            _ = K / (σ + ε) * T ^ (σ + ε) := by ring
  · intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp [h.zero]
    · have hT' : T < n := by
        by_contra hc
        push Not at hc
        exact hn (Finset.mem_Ioc.mpr ⟨hpos, Nat.le_floor hc⟩)
      have hn0 : (0:ℝ) < n := by exact_mod_cast hpos
      have : y / n ∉ Ioi a := by
        simp only [mem_Ioi, not_lt]
        rw [div_le_iff₀ hn0]
        have := (div_lt_iff₀ ha).mp hT'
        linarith
      simp [ind1, this]

theorem lintegral_Ioc_Krpow {K r : ℝ} (hK : 0 ≤ K) (hr : -1 < r) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {F : ℝ → ℝ≥0∞} (hF : ∀ m ∈ Ioc a b, F m ≤ ENNReal.ofReal (K * m ^ r)) :
    ∫⁻ m in Ioc a b, F m ≤ ENNReal.ofReal (K * ((b ^ (r + 1) - a ^ (r + 1)) / (r + 1))) := by
  calc ∫⁻ m in Ioc a b, F m ≤ ∫⁻ m in Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (m ^ r) := by
        refine setLIntegral_mono' measurableSet_Ioc fun m hm => ?_
        rw [← ENNReal.ofReal_mul hK]
        exact hF m hm
    _ = ENNReal.ofReal (K * ((b ^ (r + 1) - a ^ (r + 1)) / (r + 1))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_rpow hr ha hab,
          ← ENNReal.ofReal_mul hK]

theorem Gs_rho_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {σ : ℝ}
    (hβσ : β < σ) (hs0 : 0 < σ + ε) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ∫⁻ m in Ioi 0, ind1 (Ioi a) (y / m) * ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1)) ≤
      ENNReal.ofReal (K * (1 / (σ + ε) + 1 / (σ - β)) * gS a σ β ε y) := by
  have hK := h.K_nonneg
  set T := y / a with hTdef
  have hT : 0 < T := div_pos hy ha
  set F : ℝ → ℝ≥0∞ := fun m => ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1))
  have hpt : ∀ m ∈ Ioi (0:ℝ), ind1 (Ioi a) (y / m) * ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1)) ≤
      (Ioc 0 T).indicator F m := by
    intro m hm
    have hm0 : (0:ℝ) < m := hm
    by_cases hya : a < y / m
    · have hmT : m ≤ T := by
        rw [hTdef, le_div_iff₀ ha]
        rw [lt_div_iff₀ hm0] at hya
        linarith
      rw [indicator_of_mem (show m ∈ Ioc 0 T from ⟨hm0, hmT⟩)]
      simp [ind1, hya, F]
    · have : y / m ∉ Ioi a := hya
      simp [ind1, this]
  have hσβ : 0 < σ - β := by linarith
  have hr1 : -1 < σ - β - 1 := by linarith
  have hgS1 : T ^ (σ - β) ≤ gS a σ β ε y := le_max_left _ _
  have hgS2 : T ^ (σ + ε) ≤ gS a σ β ε y := le_max_right _ _
  calc ∫⁻ m in Ioi 0, ind1 (Ioi a) (y / m) * ‖ρ m‖ₑ * ENNReal.ofReal (m ^ (σ - 1))
      ≤ ∫⁻ m in Ioi 0, (Ioc 0 T).indicator F m := setLIntegral_mono' measurableSet_Ioi hpt
    _ ≤ ∫⁻ m, (Ioc 0 T).indicator F m := setLIntegral_le_lintegral _ _
    _ = ∫⁻ m in Ioc 0 T, F m := lintegral_indicator measurableSet_Ioc F
    _ ≤ _ := by
      have hlow : ∀ b, 0 ≤ b → b ≤ 1 → ∫⁻ m in Ioc 0 b, F m ≤
          ENNReal.ofReal (K * ((b ^ (σ - β - 1 + 1) - 0 ^ (σ - β - 1 + 1)) / (σ - β - 1 + 1))) := by
        intro b hb0 hb1
        refine lintegral_Ioc_Krpow hK hr1 le_rfl hb0 fun m hm => ?_
        have hm0 : 0 < m := hm.1
        simp only [F]
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |ρ m| * m ^ (σ - 1) ≤ K * m ^ (-β) * m ^ (σ - 1) :=
              mul_le_mul_of_nonneg_right (h.dens0 m hm0 (hm.2.trans hb1)) (by positivity)
          _ = K * m ^ (σ - β - 1) := by rw [mul_assoc, ← rpow_add hm0]; ring_nf
      have e0 : (0:ℝ) ^ (σ - β - 1 + 1) = 0 := zero_rpow (by linarith)
      have e1 : σ - β - 1 + 1 = σ - β := by ring
      rcases le_or_gt T 1 with hT1 | hT1
      · refine (hlow T hT.le hT1).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [e0, e1, sub_zero]
        have h3 : 0 ≤ 1 / (σ + ε) := by positivity
        have h4 : 0 ≤ T ^ (σ - β) := by positivity
        calc K * (T ^ (σ - β) / (σ - β)) = K * (1 / (σ - β)) * T ^ (σ - β) := by ring
          _ ≤ K * (1 / (σ + ε) + 1 / (σ - β)) * gS a σ β ε y := by
              gcongr
              linarith
      · have hsplit : Ioc 0 T = Ioc 0 1 ∪ Ioc 1 T := (Ioc_union_Ioc_eq_Ioc zero_le_one hT1.le).symm
        rw [hsplit]
        refine (lintegral_union_le _ _ _).trans ?_
        have hA := hlow 1 zero_le_one le_rfl
        rw [e0, e1, one_rpow, sub_zero] at hA
        have hr2 : -1 < σ + ε - 1 := by linarith
        have hB : ∫⁻ m in Ioc 1 T, F m ≤ ENNReal.ofReal
            (K * ((T ^ (σ + ε - 1 + 1) - 1 ^ (σ + ε - 1 + 1)) / (σ + ε - 1 + 1))) := by
          refine lintegral_Ioc_Krpow hK hr2 zero_le_one hT1.le fun m hm => ?_
          have hm1 : 1 ≤ m := hm.1.le
          have hm0 : 0 < m := by linarith
          simp only [F]
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc |ρ m| * m ^ (σ - 1) ≤ K * m ^ ε * m ^ (σ - 1) :=
                mul_le_mul_of_nonneg_right (h.dens1 m hm1) (by positivity)
            _ = K * m ^ (σ + ε - 1) := by rw [mul_assoc, ← rpow_add hm0]; ring_nf
        have e2 : σ + ε - 1 + 1 = σ + ε := by ring
        rw [e2, one_rpow] at hB
        refine (add_le_add hA hB).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by
          have : 1 ≤ T ^ (σ + ε) := one_le_rpow hT1.le hs0.le
          have : 0 ≤ (T ^ (σ + ε) - 1) / (σ + ε) := div_nonneg (by linarith) hs0.le
          positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hT1' : 1 ≤ T ^ (σ + ε) := one_le_rpow hT1.le hs0.le
        calc K * (1 / (σ - β)) + K * ((T ^ (σ + ε) - 1) / (σ + ε))
            ≤ K * (1 / (σ - β)) * T ^ (σ + ε) + K * (1 / (σ + ε)) * T ^ (σ + ε) := by
              have h5 : 0 ≤ K * (1 / (σ - β)) := by positivity
              have h6 : K * ((T ^ (σ + ε) - 1) / (σ + ε)) ≤ K * (1 / (σ + ε)) * T ^ (σ + ε) := by
                rw [mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ hK
                rw [div_mul_eq_mul_div, one_mul]
                exact div_le_div_of_nonneg_right (by linarith) hs0.le
              nlinarith
          _ = K * (1 / (σ + ε) + 1 / (σ - β)) * T ^ (σ + ε) := by ring
          _ ≤ K * (1 / (σ + ε) + 1 / (σ - β)) * gS a σ β ε y := by
              gcongr

theorem Gs_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {σ : ℝ} (hβ0 : 0 ≤ β)
    (hβσ : β < σ) (hs1 : σ + ε ≤ 1) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Gs c ρ (Ioi a) σ y ≤ ENNReal.ofReal (K * CG σ β ε * gS a σ β ε y) := by
  have hK := h.K_nonneg
  have hs0 : 0 < σ + ε := by linarith [h.eps_nn]
  have hσβ : 0 < σ - β := by linarith
  unfold Gs
  refine (add_le_add (Gs_coef_le h hs0 hs1 ha hy) (Gs_rho_le h hβσ hs0 ha hy)).trans ?_
  have hg0 := gS_nonneg a σ β ε hy.le ha.le
  have hT0 : 0 ≤ (y / a) ^ (σ + ε) := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT : (y / a) ^ (σ + ε) ≤ gS a σ β ε y := le_max_right _ _
  have h1 : K / (σ + ε) * (y / a) ^ (σ + ε) ≤ K / (σ + ε) * gS a σ β ε y :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  unfold CG
  have e : K * (2 / (σ + ε) + 1 / (σ - β)) * gS a σ β ε y =
      K / (σ + ε) * gS a σ β ε y + K * (1 / (σ + ε) + 1 / (σ - β)) * gS a σ β ε y := by ring
  rw [e]
  linarith

theorem measurable_SB (c : ℕ → ℝ) {ρ : ℝ → ℝ} (hρ : Measurable ρ) {Y : ℝ → ℝ} (hY : Measurable Y) :
    Measurable (SB c ρ Y) := by
  unfold SB
  refine Measurable.sub ?_ ?_
  · exact (StronglyMeasurable.tsum fun n => (measurable_const.mul
      (hY.comp (measurable_const.mul measurable_id))).stronglyMeasurable).measurable
  · have : Measurable (Function.uncurry fun (x m : ℝ) => ρ m * Y (m * x)) :=
      (hρ.comp measurable_snd).mul (hY.comp (measurable_snd.mul measurable_fst))
    exact (this.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable

theorem Gs_lint_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {σ : ℝ} (hβ0 : 0 ≤ β)
    (hβσ : β < σ) (hs1 : σ + ε ≤ 1) {a : ℝ} (ha : 0 < a) {Y : ℝ → ℝ}
    (hint : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS a σ β ε y) (Ioi 0)) :
    ∫⁻ y in Ioi 0, ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * Gs c ρ (Ioi a) σ y ≤
      ENNReal.ofReal (K * CG σ β ε * ∫ y in Ioi 0, |Y y| * y ^ (-σ) * gS a σ β ε y) := by
  have hK := h.K_nonneg
  have hs0 : 0 < σ + ε := by linarith [h.eps_nn]
  have hσβ : 0 < σ - β := by linarith
  have hCG : 0 ≤ CG σ β ε := by unfold CG; positivity
  calc ∫⁻ y in Ioi 0, ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * Gs c ρ (Ioi a) σ y
      ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal (K * CG σ β ε * (|Y y| * y ^ (-σ) * gS a σ β ε y)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
        have hy0 : (0:ℝ) < y := hy
        have hg := gS_nonneg a σ β ε hy0.le ha.le
        calc ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * Gs c ρ (Ioi a) σ y
            ≤ ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * ENNReal.ofReal (K * CG σ β ε * gS a σ β ε y) := by
              gcongr
              exact Gs_le h hβ0 hβσ hs1 ha hy0
          _ = ENNReal.ofReal (K * CG σ β ε * (|Y y| * y ^ (-σ) * gS a σ β ε y)) := by
              rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
    _ = ENNReal.ofReal (K * CG σ β ε * ∫ y in Ioi 0, |Y y| * y ^ (-σ) * gS a σ β ε y) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        · rw [MeasureTheory.integral_const_mul]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hy0 : (0:ℝ) < y := hy
          have := gS_nonneg a σ β ε hy0.le ha.le
          show 0 ≤ K * CG σ β ε * (|Y y| * y ^ (-σ) * gS a σ β ε y)
          positivity

theorem SB_int_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {σ : ℝ} (hβ0 : 0 ≤ β)
    (hβσ : β < σ) (hs1 : σ + ε ≤ 1) {a : ℝ} (ha : 0 < a) {Y : ℝ → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS a σ β ε y) (Ioi 0)) :
    IntegrableOn (fun x => |SB c ρ Y x| * x ^ (-σ)) (Ioi a) ∧
      ∫ x in Ioi a, |SB c ρ Y x| * x ^ (-σ) ≤
        K * CG σ β ε * ∫ y in Ioi 0, |Y y| * y ^ (-σ) * gS a σ β ε y := by
  have hK := h.K_nonneg
  have hs0 : 0 < σ + ε := by linarith [h.eps_nn]
  have hσβ : 0 < σ - β := by linarith
  have hCG : 0 ≤ CG σ β ε := by unfold CG; positivity
  have hSm : Measurable fun x => |SB c ρ Y x| * x ^ (-σ) :=
    (measurable_SB c h.meas hY).norm.mul (measurable_id.pow_const _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun x => |SB c ρ Y x| * x ^ (-σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 < x := ha.trans hx
    positivity
  have hI0 : 0 ≤ ∫ y in Ioi 0, |Y y| * y ^ (-σ) * gS a σ β ε y := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
    have hy0 : (0:ℝ) < y := hy
    have := gS_nonneg a σ β ε hy0.le ha.le
    positivity
  have hlin : ∫⁻ x in Ioi a, ENNReal.ofReal (|SB c ρ Y x| * x ^ (-σ)) ≤
      ENNReal.ofReal (K * CG σ β ε * ∫ y in Ioi 0, |Y y| * y ^ (-σ) * gS a σ β ε y) := by
    calc ∫⁻ x in Ioi a, ENNReal.ofReal (|SB c ρ Y x| * x ^ (-σ))
        = ∫⁻ x in Ioi a, ‖SB c ρ Y x‖ₑ * ENNReal.ofReal (x ^ (-σ)) := by
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
      _ ≤ ∫⁻ y in Ioi 0, ‖Y y‖ₑ * ENNReal.ofReal (y ^ (-σ)) * Gs c ρ (Ioi a) σ y :=
          lintegral_SB_le h.zero h.meas hY measurableSet_Ioi (fun x hx => ha.trans hx) σ
      _ ≤ _ := Gs_lint_le h hβ0 hβσ hs1 ha hint
  have hfin : HasFiniteIntegral (fun x => |SB c ρ Y x| * x ^ (-σ)) (volume.restrict (Ioi a)) :=
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨hSm.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hSm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

theorem SB_ae {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {σ : ℝ} (hβ0 : 0 ≤ β)
    (hβσ : β < σ) (hs1 : σ + ε ≤ 1) {a : ℝ} (ha : 0 < a) {Y : ℝ → ℝ} (hY : Measurable Y)
    (hint : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS a σ β ε y) (Ioi 0)) :
    ∀ᵐ x ∂(volume.restrict (Ioi a)), Summable (fun n : ℕ => c n * Y (n * x)) ∧
      Integrable (fun m => ρ m * Y (m * x)) (volume.restrict (Ioi 0)) := by
  have hmaj := lintegral_SB_major h.zero h.meas hY measurableSet_Ioi (fun x hx => ha.trans hx) σ
  have hfin : ∫⁻ x in Ioi a, ((∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) +
      ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ) * ENNReal.ofReal (x ^ (-σ)) ≠ ∞ := by
    rw [hmaj]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Gs_lint_le h hβ0 hβσ hs1 ha hint)
  have hmeas : Measurable fun x : ℝ => ((∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) +
      ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ) * ENNReal.ofReal (x ^ (-σ)) := by
    refine Measurable.mul (Measurable.add ?_ ?_)
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    · exact Measurable.tsum fun n => measurable_const.mul
        (hY.comp (measurable_const.mul measurable_id)).enorm
    · exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
        (f := fun p : ℝ × ℝ => ‖ρ p.2‖ₑ * ‖Y (p.2 * p.1)‖ₑ)
        ((h.meas.comp measurable_snd).enorm.mul (hY.comp (measurable_snd.mul measurable_fst)).enorm)
  filter_upwards [ae_lt_top hmeas hfin, ae_restrict_mem measurableSet_Ioi] with x hx hxa
  have hx0 : 0 < x := ha.trans hxa
  have hw : ENNReal.ofReal (x ^ (-σ)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hb : (∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) + ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ < ∞ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_mul hw] at hx
    exact lt_irrefl _ hx
  have h1 : (∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ) < ∞ := lt_of_le_of_lt le_self_add hb
  have h2 : ∫⁻ m in Ioi 0, ‖ρ m‖ₑ * ‖Y (m * x)‖ₑ < ∞ := lt_of_le_of_lt le_add_self hb
  constructor
  · refine Summable.of_nnnorm ?_
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have e : (∑' n : ℕ, ((‖c n * Y (n * x)‖₊ : NNReal) : ℝ≥0∞)) =
        ∑' n : ℕ, ‖c n‖ₑ * ‖Y (n * x)‖ₑ := by
      congr 1
      funext n
      rw [← enorm_mul]
      rfl
    rw [e]
    exact h1.ne
  · refine ⟨((h.meas.mul (hY.comp (measurable_id.mul_const _)))).aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, enorm_mul] using h2

theorem SB_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {Y1 Y2 : ℝ → ℝ} {x : ℝ}
    (h1 : Summable fun n : ℕ => c n * Y1 (n * x)) (h2 : Summable fun n : ℕ => c n * Y2 (n * x))
    (i1 : Integrable (fun m => ρ m * Y1 (m * x)) (volume.restrict (Ioi 0)))
    (i2 : Integrable (fun m => ρ m * Y2 (m * x)) (volume.restrict (Ioi 0))) :
    SB c ρ (fun y => Y1 y + Y2 y) x = SB c ρ Y1 x + SB c ρ Y2 x := by
  unfold SB
  simp only [mul_add]
  rw [Summable.tsum_add h1 h2, integral_add i1 i2]
  ring

theorem SB_smul (c : ℕ → ℝ) (ρ : ℝ → ℝ) (k : ℝ) (Y : ℝ → ℝ) (x : ℝ) :
    SB c ρ (fun y => k * Y y) x = k * SB c ρ Y x := by
  unfold SB
  have e1 : ∀ n : ℕ, c n * (k * Y (n * x)) = k * (c n * Y (n * x)) := fun n => by ring
  have e2 : ∀ m : ℝ, ρ m * (k * Y (m * x)) = k * (ρ m * Y (m * x)) := fun m => by ring
  simp only [e1, e2, tsum_mul_left, MeasureTheory.integral_const_mul]
  ring

theorem SB_congr {c : ℕ → ℝ} (hc0 : c 0 = 0) (ρ : ℝ → ℝ) {Y1 Y2 : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hY : ∀ y, 0 < y → Y1 y = Y2 y) : SB c ρ Y1 x = SB c ρ Y2 x := by
  unfold SB
  congr 1
  · refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [hc0]
    · rw [hY _ (mul_pos (by exact_mod_cast hn) hx)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
    rw [hY _ (mul_pos hm hx)]

end Selberg.Positive
