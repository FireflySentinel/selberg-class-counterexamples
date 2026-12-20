module

public import SelbergOrthogonality.ZeroCount.ChosenLocal
public import SelbergOrthogonality.ZeroCount.ChosenMain
public import SelbergOrthogonality.ZeroCount.ChosenZ0
public import SelbergOrthogonality.ZeroCount.ChosenPacket
public import SelbergOrthogonality.ZeroCount.ChosenHBound
public import SelbergOrthogonality.ZeroCount.ChosenScale

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric Finset
open Selberg.RadialEuler
open scoped Classical

namespace Selberg.ZeroCount

def HHeights {L : ℕ} (d Q : ℝ) (X : JointData L) (γ : ℝ) : Prop :=
  (∀ᶠ k : ℕ in atTop, ∀ g : Fin 2, ∑ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g,
      ‖Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I) - 1‖ ^ 2 ≤
        1 / 64 * (uCount k (jSel γ k) : ℝ)) ∧
  ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ g : Fin 2, ∃ M : ℕ → ℝ,
    (∀ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I + z) -
        Hf d Q X (((1 - γ / d : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I)‖ ≤ M u * ‖z‖) ∧
    ∑ u ∈ isoSet X.ys X.k₀ k (jSel γ k) g, M u ^ 2 ≤ C * (uCount k (jSel γ k) : ℝ)

theorem card_filter_mul_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ u ∈ S, 0 ≤ f u) (θ : ℝ) :
    ((S.filter fun u => θ < f u).card : ℝ) * θ ≤ ∑ u ∈ S, f u := by
  calc ((S.filter fun u => θ < f u).card : ℝ) * θ = ∑ u ∈ S.filter (fun u => θ < f u), θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S.filter (fun u => θ < f u), f u :=
        Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.le
    _ ≤ ∑ u ∈ S, f u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun u hu _ => hf u hu)

theorem ev_dom {a b c C ϑ : ℝ} (ha : 0 < a) (hϑ : ϑ < 1) :
    ∀ᶠ x : ℝ in atTop, C ≤ a * x - b * Real.sqrt x - c * x ^ ϑ := by
  set θ := max (1 / 2 : ℝ) ϑ with hθd
  have hθ : θ < 1 := max_lt (by norm_num) hϑ
  set B := |b| + |c| + 1 with hBd
  have hB : 0 < B := by positivity
  filter_upwards [ev_rpow_le hθ (by positivity : 0 < a / (2 * B)), eventually_ge_atTop 1,
    eventually_ge_atTop (2 * |C| / a)] with x h1 hx1 hx2
  have hx0 : 0 ≤ x := by linarith
  have hs : Real.sqrt x ≤ x ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hϑ' : x ^ ϑ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0 _
  have hb : b * Real.sqrt x ≤ |b| * x ^ θ :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have hc : c * x ^ ϑ ≤ |c| * x ^ θ :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg hx0 _)).trans
      (mul_le_mul_of_nonneg_left hϑ' (abs_nonneg _))
  have hB2 : B * x ^ θ ≤ a / 2 * x := by
    have := mul_le_mul_of_nonneg_left h1 hB.le
    calc B * x ^ θ ≤ B * (a / (2 * B) * x) := this
      _ = a / 2 * x := by field_simp
  have hC : C ≤ a / 2 * x := by
    have := (div_le_iff₀ ha).mp hx2
    linarith [le_abs_self C]
  nlinarith [abs_nonneg b, abs_nonneg c]

theorem tendsto_logR : Tendsto (fun k : ℕ => Real.log (scaleR k)) atTop atTop := by
  simp_rw [log_scaleR]
  exact Tendsto.atTop_mul_const (Real.log_pos one_lt_two) tendsto_natCast_atTop_atTop

theorem ev_logR {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) :
    ∀ᶠ k : ℕ in atTop, P (Real.log (scaleR k)) :=
  tendsto_logR.eventually h

theorem tendsto_mScale : Tendsto mScale atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_sK

theorem ev_jSel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ jSel γ k ∧ jSel γ k < mScale k := by
  have hm : ∀ᶠ k : ℕ in atTop, ⌈1 / γ⌉₊ + 1 ≤ mScale k :=
    tendsto_mScale.eventually (eventually_ge_atTop _)
  filter_upwards [hm] with k hk
  have hm1 : (⌈1 / γ⌉₊ : ℝ) + 1 ≤ mScale k := by exact_mod_cast hk
  have hc : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hmpos : (0 : ℝ) < mScale k := by
    have : (0 : ℝ) ≤ ⌈1 / γ⌉₊ := Nat.cast_nonneg _
    linarith
  refine ⟨Nat.le_floor ?_, ?_⟩
  · have : 1 / γ ≤ (mScale k : ℝ) := by linarith
    rw [div_le_iff₀ hγ0] at this
    push_cast
    linarith
  · have h1 : (jSel γ k : ℝ) ≤ γ * mScale k := Nat.floor_le (by positivity)
    have h2 : γ * (mScale k : ℝ) < mScale k := by nlinarith
    exact_mod_cast h1.trans_lt h2

theorem logU_bounds {γ : ℝ} (hγ0 : 0 ≤ γ) {k : ℕ} (h2 : 2 ≤ sK k) :
    1 ≤ (uCount k (jSel γ k) : ℝ) ∧
      γ * Real.log (scaleR k) - 2 * sK k - Real.log 2 ≤ Real.log (uCount k (jSel γ k)) ∧
        Real.log (uCount k (jSel γ k)) ≤ γ * Real.log (scaleR k) := by
  obtain ⟨h1, h3, h4⟩ := uCount_log_bounds k (jSel γ k)
  obtain ⟨h5, h6⟩ := jSel_bounds hγ0 h2
  refine ⟨h1, by nlinarith, by nlinarith⟩

theorem aCoef_eq_exp {D cW ϑ : ℝ} (k j : ℕ) (hU : 1 ≤ (uCount k j : ℝ)) :
    aCoef D cW ϑ k j = Real.exp (-Real.sqrt (Real.log (scaleR k)) -
      aDecay cW ϑ (bExp D * Real.log (scaleR k)) +
        (Real.log (scaleR k) - Real.log (uCount k j)) / 2) := by
  have hR := scaleR_pos k
  have hU0 : (0 : ℝ) < uCount k j := by linarith
  unfold aCoef
  rw [Real.sqrt_eq_rpow (scaleR k / _), Real.rpow_def_of_pos (div_pos hR hU0), Real.log_div hR.ne' hU0.ne',
    ← Real.exp_add]
  congr 1
  ring

theorem aDecay_eq {cW ϑ B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    aDecay cW ϑ (B * x) = cW * B ^ ϑ * x ^ ϑ := by
  unfold aDecay
  rw [Real.mul_rpow hB hx]
  ring

theorem ev_aCoef_large {D cW ϑ γ : ℝ} (hD : 0 < D) (hϑ1 : ϑ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (C : ℝ) : ∀ᶠ k : ℕ in atTop, Real.exp C ≤ aCoef D cW ϑ k (jSel γ k) := by
  have hB : 0 ≤ bExp D := by linarith [GtildeAux.bExp_ge hD]
  filter_upwards [ev_logR (ev_dom (a := (1 - γ) / 2) (b := 1) (c := cW * bExp D ^ ϑ) (C := C)
    (by linarith) hϑ1), tendsto_sK.eventually (eventually_ge_atTop 2)] with k h1 h2
  obtain ⟨hU1, -, hU3⟩ := logU_bounds hγ0 h2
  rw [aCoef_eq_exp k _ hU1, aDecay_eq hB (log_scaleR_nonneg k)]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem ev_aU_large {D cW ϑ γ η : ℝ} (hD : 0 < D) (hϑ1 : ϑ < 1) (hγ0 : 0 < γ) (hη : 0 < η)
    (C : ℝ) : ∀ᶠ k : ℕ in atTop, Real.exp C * scaleR k ^ (1 / 2 - η) ≤
      aCoef D cW ϑ k (jSel γ k) * uCount k (jSel γ k) := by
  have hB : 0 ≤ bExp D := by linarith [GtildeAux.bExp_ge hD]
  filter_upwards [ev_logR (ev_dom (a := γ / 2 + η) (b := 2) (c := cW * bExp D ^ ϑ)
    (C := C + Real.log 2 / 2) (by positivity) hϑ1),
    tendsto_sK.eventually (eventually_ge_atTop 2)] with k h1 h2
  obtain ⟨hU1, hU2, -⟩ := logU_bounds hγ0.le h2
  have hR := scaleR_pos k
  have hU0 : (0 : ℝ) < uCount k (jSel γ k) := by linarith
  rw [aCoef_eq_exp k _ hU1, aDecay_eq hB (log_scaleR_nonneg k),
    Real.rpow_def_of_pos hR, ← Real.exp_add, ← Real.exp_log hU0, ← Real.exp_add,
    Real.exp_log hU0]
  apply Real.exp_le_exp.mpr
  have e : sK k = Real.sqrt (Real.log (scaleR k)) := rfl
  rw [e] at hU2
  nlinarith

theorem ev_uCount_large {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 2 * (2 : ℝ) ^ ((γ - δ / 2) * k) ≤ uCount k (jSel γ k) := by
  filter_upwards [ev_logR (ev_dom (a := δ / 2) (b := 2) (c := 0) (ϑ := 0)
    (C := 2 * Real.log 2) (by positivity) (by norm_num)),
    tendsto_sK.eventually (eventually_ge_atTop 2)] with k h1 h2
  obtain ⟨hU1, hU2, -⟩ := logU_bounds hγ0 h2
  have hU0 : (0 : ℝ) < uCount k (jSel γ k) := by linarith
  rw [← Real.exp_log hU0, Real.rpow_def_of_pos (by norm_num), ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have e : sK k = Real.sqrt (Real.log (scaleR k)) := rfl
  rw [e, log_scaleR] at hU2
  rw [log_scaleR] at h1
  nlinarith

def winR (k : ℕ) : Finset ℤ := Finset.Icc ⌈11 / 10 * scaleR k⌉ ⌊19 / 10 * scaleR k⌋

theorem winR_far {k : ℕ} {y : ℝ} (hy1 : 6 / 5 * scaleR k ≤ y) (hy2 : y ≤ 9 / 5 * scaleR k) :
    ∀ i ∉ winR k, scaleR k / 10 ≤ |y - i| := by
  intro i hi
  unfold winR at hi
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with h | h
  · have : (i : ℝ) < 11 / 10 * scaleR k := Int.lt_ceil.mp h
    rw [abs_of_pos (by linarith)]
    linarith
  · have : 19 / 10 * scaleR k < (i : ℝ) := Int.floor_lt.mp h
    rw [abs_of_neg (by linarith)]
    linarith

theorem winR_sub {k : ℕ} (hR : 20 ≤ scaleR k) : winR k ⊆ dyadicRange ((2 : ℝ) ^ k) := by
  intro i hi
  unfold winR at hi
  rw [Finset.mem_Icc] at hi
  have h1 : 11 / 10 * scaleR k ≤ (i : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hi.1)
  have h2 : (i : ℝ) ≤ 19 / 10 * scaleR k :=
    (Int.cast_le.mpr hi.2).trans (Int.floor_le _)
  have hs : scaleR k = (2 : ℝ) ^ k := rfl
  refine mem_dyadicRange_of ?_ ?_
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ i)]; rw [← hs]; linarith
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ i)]; rw [← hs]; linarith

theorem packet_sum {S : Finset ℕ} {t : ℕ → ℝ} {dd : ℤ → ℝ} {k : ℕ} {B : ℝ}
    (hdd0 : ∀ j, 0 ≤ dd j) (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → 1 ≤ |t u - t u'|)
    (hR : 20 ≤ scaleR k) (hsumd : ∑ j ∈ dyadicRange ((2 : ℝ) ^ k), dd j ≤ B) :
    ∑ u ∈ S, ∑ i ∈ winR k, dd i * Real.exp (-|t u - i|) ≤ 2 / (1 - Real.exp (-1)) * B := by
  have hc : 0 ≤ 2 / (1 - Real.exp (-1)) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - Real.exp (-1) := by linarith
    positivity
  rw [Finset.sum_comm]
  calc ∑ i ∈ winR k, ∑ u ∈ S, dd i * Real.exp (-|t u - i|)
      = ∑ i ∈ winR k, dd i * ∑ u ∈ S, Real.exp (-|t u - i|) := by
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ winR k, dd i * (2 / (1 - Real.exp (-1))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_exp_sep S t hsep i) (hdd0 i)
    _ = 2 / (1 - Real.exp (-1)) * ∑ i ∈ winR k, dd i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ 2 / (1 - Real.exp (-1)) * B := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (winR_sub hR)
          (fun i _ _ => hdd0 i)).trans hsumd) hc

theorem pY_norm_ge (y : ℝ) {s : ℂ} (h0 : -2 / 5 ≤ s.re) (h1 : s.re ≤ 7 / 5)
    (hs : |s.im - y| ≤ 1 / 3) : 1 / 2 ≤ ‖pY y s‖ := by
  have hc := pk_cos_ne_zero y h0 h1
  have hn := normSq_cos_shift y s
  have e3 : Real.exp (1 / 3) ≤ 2 := by
    have := Real.log_two_gt_d9
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hv : Real.cosh (s.im - y) ≤ 2 := by
    rw [Real.cosh_eq]
    have e1 : Real.exp (s.im - y) ≤ Real.exp (1 / 3) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hs)
    have e2 : Real.exp (-(s.im - y)) ≤ Real.exp (1 / 3) :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans hs)
    linarith
  have hsh : Real.sinh (s.im - y) ^ 2 ≤ 3 := by
    have := Real.cosh_sq (s.im - y)
    have h0' : 0 ≤ Real.cosh (s.im - y) := (Real.cosh_pos _).le
    nlinarith
  have hcos : ‖Complex.cos (s - 1 / 2 - y * I)‖ ≤ 2 := by
    have h2 : ‖Complex.cos (s - 1 / 2 - y * I)‖ ^ 2 ≤ 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hn]
      nlinarith [Real.cos_sq_le_one (s.re - 1 / 2)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp h2
  have hpos : 0 < ‖Complex.cos (s - 1 / 2 - y * I)‖ := norm_pos_iff.mpr hc
  rw [pY, norm_inv]
  calc (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    _ ≤ _ := inv_anti₀ hpos hcos

theorem Y_le {A : ℝ} (hA : 0 < A) {p Z0 Zp : ℂ} (hp : 1 / 2 ≤ ‖p‖) :
    ‖(1 + Z0 + Zp) / ((A : ℂ) * p) - 1‖ ≤ 2 * (1 + ‖Z0 - A * p‖ + ‖Zp‖) / A := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have e : (1 + Z0 + Zp) / ((A : ℂ) * p) - 1 = (1 + (Z0 - A * p) + Zp) / ((A : ℂ) * p) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
  have hnum : ‖1 + (Z0 - A * p) + Zp‖ ≤ 1 + ‖Z0 - A * p‖ + ‖Zp‖ := by
    calc _ ≤ ‖1 + (Z0 - A * p)‖ + ‖Zp‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖Z0 - A * p‖ + ‖Zp‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_one]
  have hAp : 0 < A * ‖p‖ := mul_pos hA (by linarith)
  rw [div_le_div_iff₀ hAp hA]
  have h0 : 0 ≤ 1 + ‖Z0 - A * p‖ + ‖Zp‖ := by positivity
  have h1 : ‖1 + (Z0 - A * p) + Zp‖ * A ≤ (1 + ‖Z0 - A * p‖ + ‖Zp‖) * A :=
    mul_le_mul_of_nonneg_right hnum hA.le
  have h2 : (1 + ‖Z0 - A * p‖ + ‖Zp‖) * A ≤ 2 * (1 + ‖Z0 - A * p‖ + ‖Zp‖) * (A * ‖p‖) := by
    have : A ≤ 2 * (A * ‖p‖) := by nlinarith
    nlinarith
  linarith

theorem ev_tail {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, c * Real.sqrt (1 + 2 * scaleR k) * Real.exp (-(scaleR k / 10 / 4)) ≤ ε := by
  have hR : Tendsto scaleR atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 40)).comp hR)
  have hε' : 0 < ε / (120 * c + 1) := by positivity
  filter_upwards [h.eventually (eventually_le_nhds hε'), hR.eventually (eventually_ge_atTop 1)]
    with k hk hk1
  simp only [Function.comp_apply, id, pow_one] at hk
  have hs : Real.sqrt (1 + 2 * scaleR k) ≤ 3 * scaleR k :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have he : Real.exp (-(scaleR k / 10 / 4)) = Real.exp (-(scaleR k / 40)) := by
    congr 1
    ring
  rw [he]
  have hx : 0 ≤ Real.exp (-(scaleR k / 40)) := (Real.exp_pos _).le
  calc c * Real.sqrt (1 + 2 * scaleR k) * Real.exp (-(scaleR k / 40))
      ≤ c * (3 * scaleR k) * Real.exp (-(scaleR k / 40)) := by gcongr
    _ = 120 * c * (scaleR k / 40 * Real.exp (-(scaleR k / 40))) := by ring
    _ ≤ 120 * c * (ε / (120 * c + 1)) := by gcongr
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

def Yf (D cW ϑ : ℝ) (k₀ : ℕ) (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (dd : ℤ → ℝ) (A y : ℝ)
    (s : ℂ) : ℂ :=
  (1 + zZero D cW ϑ k₀ ys s + zPacket dd s) / ((A : ℂ) * pY y s) - 1

theorem Gy_strip {b Q d cW ϑ : ℝ} (hd : 2 < d) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hQ : 0 < Q) (hS : sConst b Q ≠ 0) {A : ℝ} (hA : A ≠ 0) (y : ℝ) :
    DifferentiableOn ℂ (Gy b Q d cW ϑ A y) {s : ℂ | 0 < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Gy b Q d cW ϑ A y s ≠ 0 := by
  obtain ⟨hdiff, hne⟩ := mMain_strip (by linarith : 1 < d / 2) hcW hϑ0 hϑ1 hQ hS
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  refine ⟨?_, fun s h0 h1 => ?_⟩
  · have hp : DifferentiableOn ℂ (fun s => (A : ℂ) * pY y s) {s : ℂ | 0 < s.re ∧ s.re < 1} := by
      intro s hs
      have hc := pk_cos_ne_zero y (s := s) (by linarith [hs.1]) (by linarith [hs.2])
      have h1 : DifferentiableAt ℂ (fun s => Complex.cos (s - 1 / 2 - y * I)) s := by fun_prop
      exact ((h1.inv hc).const_mul (A : ℂ)).differentiableWithinAt
    exact hdiff.mul hp
  · have hc := pk_cos_ne_zero y (s := s) (by linarith) (by linarith)
    unfold Gy
    exact mul_ne_zero (hne s h0 h1) (mul_ne_zero hA0 (inv_ne_zero hc))

theorem decomp_Yf {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels}
    {X : JointData lv.L} (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) {A y : ℝ}
    (hA : A ≠ 0) : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      X.g s = Gy b Q d cW ϑ A y s * (1 + Yf (d / 2) cW ϑ X.k₀ X.ys X.dd A y s) + Hf d Q X s := by
  intro s h0 h1
  have hp : pY y s ≠ 0 := inv_ne_zero (pk_cos_ne_zero y (by linarith) (by linarith))
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  rw [hspec.decomp s h0 h1]
  unfold Gy Yf Hf
  have e : (1 : ℂ) + ((1 + zZero (d / 2) cW ϑ X.k₀ X.ys s + zPacket X.dd s) / ((A : ℂ) * pY y s)
      - 1) = (1 + zZero (d / 2) cW ϑ X.k₀ X.ys s + zPacket X.dd s) / ((A : ℂ) * pY y s) := by ring
  rw [e, mul_assoc (sConst b Q * mMain Q (d / 2) cW ϑ s), mul_div_cancel₀ _ (mul_ne_zero hA0 hp)]
  ring

theorem Yf_small {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels}
    {X : JointData lv.L} (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hcW : 0 ≤ cW)
    (hB : 0 ≤ bExp (d / 2)) (hη : 0 ≤ η) (hA' : 0 ≤ C₂ * Q ^ (-κ)) {k j : ℕ} {g : Fin 2}
    {u : ℕ} (hch : Chosen X.k₀ k j u) (hiso : Isolated X.ys X.k₀ k j g u) {σ₀ r ε' : ℝ}
    (hr0 : r ≤ σ₀) (hr1 : r ≤ 1 - σ₀) (hr3 : r ≤ 1 / 3) (hε' : 0 < ε')
    (hApos : 0 < aCoef (d / 2) cW ϑ k j) (hA : 8 + ε' ≤ ε' * aCoef (d / 2) cW ϑ k j)
    (hτ : ∑' k', zBound k k' ≤ 1)
    (hP : ∑ i ∈ winR k, X.dd i * Real.exp (-|X.ys k j g u - i|) ≤
      ε' * aCoef (d / 2) cW ϑ k j / (32 * Real.exp 1))
    (htail : C₂ * Q ^ (-κ) * cQ * Real.sqrt (1 + 2 * scaleR k) *
      Real.exp (-(scaleR k / 10 / 4)) ≤ ε' / (32 * Real.exp 1))
    (hy1 : 6 / 5 * scaleR k ≤ X.ys k j g u) (hy2 : X.ys k j g u ≤ 9 / 5 * scaleR k) :
    ∀ z : ℂ, ‖z‖ ≤ r → ‖Yf (d / 2) cW ϑ X.k₀ X.ys X.dd (aCoef (d / 2) cW ϑ k j) (X.ys k j g u)
      ((σ₀ : ℂ) + (X.ys k j g u : ℂ) * I + z)‖ ≤ ε' := by
  intro z hz
  set A := aCoef (d / 2) cW ϑ k j with hAd
  set y := X.ys k j g u with hyd
  have hR := scaleR_pos k
  have hzr := (Complex.abs_re_le_norm z).trans hz
  have hzi := (Complex.abs_im_le_norm z).trans hz
  have hre : ((σ₀ : ℂ) + (y : ℂ) * I + z).re = σ₀ + z.re := by simp
  have him : ((σ₀ : ℂ) + (y : ℂ) * I + z).im = y + z.im := by simp
  have h0 : -2 / 5 ≤ ((σ₀ : ℂ) + (y : ℂ) * I + z).re := by
    rw [hre]; linarith [neg_abs_le z.re]
  have h1 : ((σ₀ : ℂ) + (y : ℂ) * I + z).re ≤ 7 / 5 := by
    rw [hre]; linarith [le_abs_self z.re]
  have hs3 : |((σ₀ : ℂ) + (y : ℂ) * I + z).im - y| ≤ 1 / 3 := by
    rw [him, add_sub_cancel_left]; linarith
  have hs1 : |((σ₀ : ℂ) + (y : ℂ) * I + z).im - y| ≤ 1 := by linarith
  have hp := pY_norm_ge y h0 h1 hs3
  have hZ0 := (zZero_sub_le (D := d / 2) (ϑ := ϑ) hcW hB hspec.heights_mem hch hiso h0 h1 hs1).trans hτ
  have hZp := norm_zPacket_le hspec.dd_nonneg hA' hη hspec.sumd (winR k) (winR_far hy1 hy2) h0 h1
    hs1
  have hsq : Real.sqrt (1 + |y|) ≤ Real.sqrt (1 + 2 * scaleR k) := by
    apply Real.sqrt_le_sqrt
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hT : C₂ * Q ^ (-κ) * Real.sqrt (1 + |y|) * Real.exp (-(scaleR k / 10 / 4)) * cQ ≤
      ε' / (32 * Real.exp 1) := by
    calc C₂ * Q ^ (-κ) * Real.sqrt (1 + |y|) * Real.exp (-(scaleR k / 10 / 4)) * cQ
        = C₂ * Q ^ (-κ) * cQ * Real.sqrt (1 + |y|) * Real.exp (-(scaleR k / 10 / 4)) := by ring
      _ ≤ C₂ * Q ^ (-κ) * cQ * Real.sqrt (1 + 2 * scaleR k) *
          Real.exp (-(scaleR k / 10 / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (mul_nonneg hA' cQ_nonneg))
            (Real.exp_pos _).le
      _ ≤ _ := htail
  have he := Real.exp_pos 1
  have hb : ‖zPacket X.dd ((σ₀ : ℂ) + (y : ℂ) * I + z)‖ ≤ ε' * A / 8 + ε' / 8 := by
    refine hZp.trans ?_
    calc 4 * Real.exp 1 * (∑ i ∈ winR k, X.dd i * Real.exp (-|y - i|) +
          C₂ * Q ^ (-κ) * Real.sqrt (1 + |y|) * Real.exp (-(scaleR k / 10 / 4)) * cQ)
        ≤ 4 * Real.exp 1 * (ε' * A / (32 * Real.exp 1) + ε' / (32 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hP hT) (by positivity)
      _ = ε' * A / 8 + ε' / 8 := by field_simp; ring
  show ‖(1 + zZero (d / 2) cW ϑ X.k₀ X.ys ((σ₀ : ℂ) + (y : ℂ) * I + z) +
    zPacket X.dd ((σ₀ : ℂ) + (y : ℂ) * I + z)) / ((A : ℂ) * pY y ((σ₀ : ℂ) + (y : ℂ) * I + z)) - 1‖
      ≤ ε'
  refine (Y_le hApos hp).trans ?_
  rw [div_le_iff₀ hApos]
  linarith

theorem isoSet_card_add (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k₀ k j : ℕ) (g : Fin 2) :
    (isoSet ys k₀ k j g).card +
      ((range (uCount k j)).filter fun u => ¬ Isolated ys k₀ k j g u).card = uCount k j := by
  have h := Finset.card_filter_add_card_filter_not (s := range (uCount k j))
    (fun u => Isolated ys k₀ k j g u)
  rw [Finset.card_range] at h
  exact h

theorem count_good {S : Finset ℕ} {fH M P : ℕ → ℝ} {U CM CH θ W : ℝ}
    (hS : U - U / 8 ≤ S.card) (hfH : ∀ u, 0 ≤ fH u) (hH : ∑ u ∈ S, fH u ≤ 1 / 64 * U)
    (hM : ∑ u ∈ S, M u ^ 2 ≤ CM * U) (hCH : 0 < CH) (hCH2 : 16 * max CM 0 ≤ CH ^ 2)
    (hP0 : ∀ u, 0 ≤ P u) (hP : ∑ u ∈ S, P u ≤ W) (hθ : 0 < θ) (hW : 8 * W ≤ θ * U)
    (hU : 0 ≤ U) :
    U / 2 ≤ ((S.filter fun u => fH u ≤ 1 / 4 ∧ M u ^ 2 ≤ CH ^ 2 ∧ P u ≤ θ).card : ℝ) := by
  have hcov : S ⊆ (S.filter fun u => fH u ≤ 1 / 4 ∧ M u ^ 2 ≤ CH ^ 2 ∧ P u ≤ θ) ∪
      S.filter (fun u => 1 / 4 < fH u) ∪ S.filter (fun u => CH ^ 2 < M u ^ 2) ∪
      S.filter (fun u => θ < P u) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge (1 / 4 : ℝ) (fH u) with h1 | h1
    · exact Or.inl (Or.inl (Or.inr ⟨hu, h1⟩))
    rcases lt_or_ge (CH ^ 2) (M u ^ 2) with h2 | h2
    · exact Or.inl (Or.inr ⟨hu, h2⟩)
    rcases lt_or_ge θ (P u) with h3 | h3
    · exact Or.inr ⟨hu, h3⟩
    exact Or.inl (Or.inl (Or.inl ⟨hu, h1, h2, h3⟩))
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hc2 := Finset.card_union_le ((S.filter fun u => fH u ≤ 1 / 4 ∧ M u ^ 2 ≤ CH ^ 2 ∧ P u ≤ θ) ∪
      S.filter (fun u => 1 / 4 < fH u)) (S.filter (fun u => CH ^ 2 < M u ^ 2))
  have hc3 := Finset.card_union_le (S.filter fun u => fH u ≤ 1 / 4 ∧ M u ^ 2 ≤ CH ^ 2 ∧ P u ≤ θ)
      (S.filter (fun u => 1 / 4 < fH u))
  have hcR : (S.card : ℝ) ≤ (S.filter fun u => fH u ≤ 1 / 4 ∧ M u ^ 2 ≤ CH ^ 2 ∧ P u ≤ θ).card +
      (S.filter (fun u => 1 / 4 < fH u)).card + (S.filter (fun u => CH ^ 2 < M u ^ 2)).card +
      (S.filter (fun u => θ < P u)).card := by
    have : S.card ≤ (S.filter fun u => fH u ≤ 1 / 4 ∧ M u ^ 2 ≤ CH ^ 2 ∧ P u ≤ θ).card +
      (S.filter (fun u => 1 / 4 < fH u)).card + (S.filter (fun u => CH ^ 2 < M u ^ 2)).card +
      (S.filter (fun u => θ < P u)).card := by omega
    exact_mod_cast this
  have hBH := card_filter_mul_le (S := S) (f := fH) (fun u _ => hfH u) (1 / 4)
  have hBM := card_filter_mul_le (S := S) (f := fun u => M u ^ 2) (fun u _ => sq_nonneg _) (CH ^ 2)
  have hBP := card_filter_mul_le (S := S) (f := P) (fun u _ => hP0 u) θ
  have hBM' : CH ^ 2 * ((S.filter (fun u => CH ^ 2 < M u ^ 2)).card * 16 : ℝ) ≤ CH ^ 2 * U := by
    have h2 : CM * U ≤ max CM 0 * U := mul_le_mul_of_nonneg_right (le_max_left _ _) hU
    have h5 : 16 * max CM 0 * U ≤ CH ^ 2 * U := mul_le_mul_of_nonneg_right hCH2 hU
    linarith
  have hBM'' := le_of_mul_le_mul_left hBM' (by positivity)
  have hBP' : θ * ((S.filter (fun u => θ < P u)).card * 8 : ℝ) ≤ θ * U := by linarith
  have hBP'' := le_of_mul_le_mul_left hBP' hθ
  linarith

theorem card_le_of_near {Good : Finset ℕ} {t : ℕ → ℝ} {Z : Set ℂ} (hZ : Z.Finite)
    (hsep : ∀ u ∈ Good, ∀ u' ∈ Good, u ≠ u' → 3 ≤ |t u - t u'|)
    (hex : ∀ u ∈ Good, ∃ ρ : ℂ, ρ ∈ Z ∧ |ρ.im - t u| ≤ 1) : (Good.card : ℝ) ≤ Z.ncard := by
  choose! f hf1 hf2 using hex
  have hinj : Set.InjOn f (Good : Set ℕ) := by
    intro u hu u' hu' heq
    by_contra hne
    have h := hsep u (Finset.mem_coe.mp hu) u' (Finset.mem_coe.mp hu') hne
    have h1 := hf2 u (Finset.mem_coe.mp hu)
    have h2 := hf2 u' (Finset.mem_coe.mp hu')
    rw [heq] at h1
    have e : t u - t u' = -((f u').im - t u) + ((f u').im - t u') := by ring
    have h3 : |t u - t u'| ≤ 2 := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith
    linarith
  have hcard := Set.ncard_le_ncard_of_injOn f (fun u hu => hf1 u (Finset.mem_coe.mp hu)) hinj hZ
  rw [Set.ncard_coe_finset] at hcard
  exact_mod_cast hcard

theorem rouche_params {r C CH δ σ₀ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hCH : 0 ≤ CH) (hδ : 0 < δ)
    (hσ0 : 0 < σ₀) (hσ1 : σ₀ < 1) :
    ∃ ε' ρ0 δ' : ℝ, 0 < ε' ∧ 0 < δ' ∧
      2 * Real.exp (2 * |Real.log (1 / 2)| + 4 * Real.pi + 2) * ε' ≤ 1 / 4 / 64 ∧
      ρ0 ≤ r / 2 ∧ 2 * C * ρ0 ≤ 1 ∧
      (2 * C * Real.exp (2 * |Real.log (1 / 2)| + 4 * Real.pi + 2) + CH) * ρ0 ≤ 1 / 4 / 64 ∧
      δ' ≤ ρ0 / 2 ∧ δ' ≤ δ / 2 ∧ ∃ Lmin : ℝ, ∀ L : ℝ, Lmin ≤ L → 0 < L ∧
        (2 * |Real.log (1 / 2)| + 4 * Real.pi + 2) / L ≤ ρ0 / 2 ∧
        2 * |Real.log (1 / 2)| + 4 * Real.pi + 2 ≤ L * (σ₀ - δ') ∧
        2 * |Real.log (1 / 2)| + 4 * Real.pi + 2 ≤ L * (1 - (σ₀ + δ')) ∧
        (2 * |Real.log (1 / 2)| + 1) / L ≤ δ / 2 ∧ (2 * Real.pi + 1) / L ≤ 1 := by
  set Rc : ℝ := 2 * |Real.log (1 / 2)| + 4 * Real.pi + 2 with hRcd
  have hRc : 0 < Rc := by have := Real.pi_pos; positivity
  set E : ℝ := Real.exp Rc with hEd
  have hE0 : 0 < E := Real.exp_pos _
  set κ' : ℝ := 1 / 4 with hκ'd
  set ρ0 : ℝ := min (r / 2) (min (1 / (2 * C + 1)) (κ' / (64 * (2 * C * E + CH + 1))))
    with hρ0d
  have hρ00 : 0 < ρ0 := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  set δ' : ℝ := min (ρ0 / 2) (min (δ / 2) (min (σ₀ / 2) ((1 - σ₀) / 2))) with hδ'd
  have hδ'0 : 0 < δ' :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hδ'ρ : δ' ≤ ρ0 / 2 := min_le_left _ _
  have hδ'δ : δ' ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'σ : δ' ≤ σ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ'σ' : δ' ≤ (1 - σ₀) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσδ : 0 < σ₀ - δ' := by linarith
  have hσδ' : 0 < 1 - (σ₀ + δ') := by linarith
  refine ⟨κ' / (128 * E), ρ0, δ', by positivity, hδ'0, le_of_eq (by field_simp; ring),
    min_le_left _ _, ?_, ?_, hδ'ρ, hδ'δ, ?_⟩
  · have h1 : ρ0 ≤ 1 / (2 * C + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  · have h1 : ρ0 ≤ κ' / (64 * (2 * C * E + CH + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    nlinarith
  refine ⟨2 * Rc / ρ0 + Rc / (σ₀ - δ') + Rc / (1 - (σ₀ + δ')) +
    2 * (2 * |Real.log (1 / 2)| + 1) / δ + (2 * Real.pi + 1) + 1, fun L hL => ?_⟩
  have hp := Real.pi_pos
  have t1 : 0 ≤ 2 * Rc / ρ0 := by positivity
  have t2 : 0 ≤ Rc / (σ₀ - δ') := div_nonneg hRc.le hσδ.le
  have t3 : 0 ≤ Rc / (1 - (σ₀ + δ')) := div_nonneg hRc.le hσδ'.le
  have t4 : 0 ≤ 2 * (2 * |Real.log (1 / 2)| + 1) / δ := by positivity
  have hL0 : 0 < L := by linarith
  refine ⟨hL0, ?_, ?_, ?_, ?_, ?_⟩
  · have h : 2 * Rc / ρ0 ≤ L := by linarith
    rw [div_le_iff₀ hρ00] at h
    rw [div_le_iff₀ hL0]
    linarith
  · have h : Rc / (σ₀ - δ') ≤ L := by linarith
    exact (div_le_iff₀ hσδ).mp h
  · have h : Rc / (1 - (σ₀ + δ')) ≤ L := by linarith
    exact (div_le_iff₀ hσδ').mp h
  · have h : 2 * (2 * |Real.log (1 / 2)| + 1) / δ ≤ L := by linarith
    rw [div_le_iff₀ hδ] at h
    rw [div_le_iff₀ hL0]
    linarith
  · rw [div_le_iff₀ hL0]
    linarith


theorem chosen_rouche {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels}
    {X : JointData lv.L} (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hd : 3 < d)
    (hQ : 0 < Q) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hη : 0 < η) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hH : HHeights d Q X γ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ i : Fin 2,
      (2 : ℝ) ^ ((γ - δ / 2) * k) ≤ ((groupZeros X.g (1 - γ / d) δ k i).ncard : ℝ) := by
  intro δ hδ
  obtain ⟨hH1, r₀, hr₀, CM, hH2⟩ := hH
  have hd0 : 0 < d := by linarith
  have hD0 : 0 < d / 2 := by linarith
  have hB : 0 ≤ bExp (d / 2) := by linarith [GtildeAux.bExp_ge hD0]
  have hγd : 0 < γ / d := div_pos hγ0 hd0
  have hγd1 : γ / d < 1 := by rw [div_lt_one hd0]; linarith
  set σ₀ : ℝ := 1 - γ / d with hσ₀
  have hσ0 : 0 < σ₀ := by linarith
  have hσ1 : σ₀ < 1 := by linarith
  obtain ⟨r, hr, hrr₀, hr3, hrσ, hrσ'⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ 1 / 3 ∧ r ≤ σ₀ ∧
      r ≤ 1 - σ₀ := by
    refine ⟨min r₀ (min (σ₀ / 2) (min ((1 - σ₀) / 2) (1 / 3))),
      lt_min hr₀ (lt_min (by linarith) (lt_min (by linarith) (by norm_num))), min_le_left _ _,
      (min_le_right r₀ _).trans ((min_le_right (σ₀ / 2) _).trans (min_le_right ((1 - σ₀) / 2) _)),
      ((min_le_right r₀ _).trans (min_le_left (σ₀ / 2) _)).trans (by linarith),
      ((min_le_right r₀ _).trans ((min_le_right (σ₀ / 2) _).trans
        (min_le_left ((1 - σ₀) / 2) (1 / 3)))).trans (by linarith)⟩
  have hS : sConst b Q ≠ 0 := by
    unfold sConst
    exact_mod_cast (Real.rpow_pos_of_pos hQ _).ne'
  obtain ⟨C, hC0, hGd⟩ := chosen_hGd (b := b) (d := d) (cW := cW) (ϑ := ϑ) (σ₀ := σ₀) (r := r)
    (by linarith) hcW hϑ0 hϑ1 hQ hS hrσ hrσ'
  obtain ⟨CH, hCH0, hCH2⟩ : ∃ CH : ℝ, 0 < CH ∧ 16 * max CM 0 ≤ CH ^ 2 := by
    refine ⟨4 * Real.sqrt (max CM 0) + 1, by positivity, ?_⟩
    have h := Real.sq_sqrt (le_max_right CM 0)
    have h0 := Real.sqrt_nonneg (max CM 0)
    nlinarith
  obtain ⟨ε', ρ0, δ', hε'0, hδ'0, hε'E, hρ0r, hρ0C, hρ0E, hδ'ρ, hδ'δ, Lmin, hLmin⟩ :=
    rouche_params hr hC0 hCH0.le hδ hσ0 hσ1
  have hμ := chosen_hμ (b := b) (Q := Q) (d := d) (cW := cW) (ϑ := ϑ) (by linarith) hcW hϑ0 hϑ1
    hQ hS hγ0 hγ1 δ' hδ'0
  obtain ⟨εI, hεI0, hεI⟩ := hspec.heights_iso
  have hA' : 0 ≤ C₂ * Q ^ (-κ) := by
    have h := hspec.sumd 0
    have h0 : 0 ≤ ∑ j ∈ dyadicRange ((2 : ℝ) ^ 0), X.dd j :=
      Finset.sum_nonneg fun j _ => hspec.dd_nonneg j
    simp only [pow_zero, Real.one_rpow, mul_one] at h h0
    linarith
  obtain ⟨c1, hc1, hc1d⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ c1 = 2 / (1 - Real.exp (-1)) * (C₂ * Q ^ (-κ)) := by
    refine ⟨_, ?_, rfl⟩
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - Real.exp (-1) := by linarith
    positivity
  have he1 : 0 < Real.exp 1 := Real.exp_pos _
  have hcL : ∀ᶠ k : ℕ in atTop, Lmin ≤ ellQ Q (d / 2) (scaleR k) := by
    filter_upwards [ev_logR (eventually_ge_atTop ((Lmin + (|Real.log Q| +
      d / 2 * |Real.log (d / 2 / Real.pi)|)) / (d / 2)))] with k hk
    have h := ellQ_lower (Q := Q) hD0 (scaleR k) (scaleR_pos k)
    rw [div_le_iff₀ hD0] at hk
    linarith
  have hnot : ∃ z : ℂ, X.g z ≠ 0 := by
    refine ⟨1 / 2 + ((0 : ℝ) : ℂ) * I, fun h => ?_⟩
    have hc := (hspec.critical 0).2
    rw [hspec.lfun.2.2 _ (by simp), h, mul_zero] at hc
    simp at hc
  have hRt : Tendsto scaleR atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hθe : 0 < 256 * Real.exp 1 * c1 / ε' + 1 := by
    have := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) he1.le) hc1) hε'0.le
    linarith
  filter_upwards [hH1, hH2, hGd, hμ, ev_jSel hγ0 hγ1, eventually_ge_atTop X.k₀,
    hεI0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)), hcL,
    tendsto_zBound.eventually (gt_mem_nhds zero_lt_one),
    ev_aCoef_large (D := d / 2) (cW := cW) hD0 hϑ1 hγ0.le hγ1 (Real.log (8 / ε' + 1)),
    ev_aU_large (D := d / 2) (cW := cW) hD0 hϑ1 hγ0 hη (Real.log (256 * Real.exp 1 * c1 / ε' + 1)),
    ev_uCount_large hγ0.le hδ,
    ev_tail (mul_nonneg hA' cQ_nonneg) (by positivity : 0 < ε' / (32 * Real.exp 1)),
    ev_logR (eventually_ge_atTop 3), hRt.eventually (eventually_ge_atTop 20)]
    with k hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 hk11 hk12 hk13 hk14 hk15
  intro g
  obtain ⟨M, hMlip, hMsum⟩ := hk2 g
  obtain ⟨hL0, hLR, hLa, hLb, hLδ, hLπ⟩ := hLmin _ hk8
  rw [Real.exp_log (by positivity)] at hk10
  rw [Real.exp_log hθe] at hk11
  have hU1 : (1 : ℝ) ≤ uCount k (jSel γ k) := (uCount_log_bounds k (jSel γ k)).1
  have hApos : 0 < aCoef (d / 2) cW ϑ k (jSel γ k) := by
    have : 0 < 8 / ε' := by positivity
    linarith
  have hεA : 8 + ε' ≤ ε' * aCoef (d / 2) cW ϑ k (jSel γ k) := by
    have h := mul_le_mul_of_nonneg_left hk10 hε'0.le
    have e : ε' * (8 / ε' + 1) = 8 + ε' := by field_simp
    linarith
  have hyb := isoSet_range hspec (g := g) hk6 hk5.1 hk5.2
  have hsep := isoSet_sep (ys := X.ys) (g := g) hk6 hk5.1 hk5.2
  have hlog9 : 9 ≤ Real.log (scaleR k) ^ 2 := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hk14 2
  have hS8 : (uCount k (jSel γ k) : ℝ) - uCount k (jSel γ k) / 8 ≤
      ((isoSet X.ys X.k₀ k (jSel γ k) g).card : ℝ) := by
    have h1 := hεI k (jSel γ k) g hk6 hk5.1 hk5.2
    have h2 := isoSet_card_add X.ys X.k₀ k (jSel γ k) g
    have h3 : ((isoSet X.ys X.k₀ k (jSel γ k) g).card : ℝ) + (((range (uCount k (jSel γ k))).filter
        fun u => ¬ Isolated X.ys X.k₀ k (jSel γ k) g u).card : ℝ) = uCount k (jSel γ k) := by
      exact_mod_cast h2
    have h4 : εI k * uCount k (jSel γ k) ≤ 1 / 8 * uCount k (jSel γ k) :=
      mul_le_mul_of_nonneg_right hk7.le (by linarith)
    linarith
  have hPsum := packet_sum (S := isoSet X.ys X.k₀ k (jSel γ k) g) (t := X.ys k (jSel γ k) g)
    hspec.dd_nonneg (fun u hu u' hu' hne => le_trans (by linarith) (hsep u hu u' hu' hne)) hk15
    (hspec.sumd k)
  have hV : 0 ≤ ((2 : ℝ) ^ k) ^ (1 / 2 - η) := Real.rpow_nonneg (by positivity) _
  have hW : 8 * (2 / (1 - Real.exp (-1)) * (C₂ * Q ^ (-κ) * ((2 : ℝ) ^ k) ^ (1 / 2 - η))) ≤
      ε' * aCoef (d / 2) cW ϑ k (jSel γ k) / (32 * Real.exp 1) * uCount k (jSel γ k) := by
    have hsc : scaleR k = (2 : ℝ) ^ k := rfl
    rw [hsc] at hk11
    have e1 : 8 * (2 / (1 - Real.exp (-1)) * (C₂ * Q ^ (-κ) * ((2 : ℝ) ^ k) ^ (1 / 2 - η))) =
        8 * c1 * ((2 : ℝ) ^ k) ^ (1 / 2 - η) := by rw [hc1d]; ring
    rw [e1, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h2 : 256 * Real.exp 1 * c1 / ε' * ((2 : ℝ) ^ k) ^ (1 / 2 - η) ≤
        aCoef (d / 2) cW ϑ k (jSel γ k) * uCount k (jSel γ k) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hV) hk11
    have h3 := mul_le_mul_of_nonneg_left h2 hε'0.le
    have e2 : ε' * (256 * Real.exp 1 * c1 / ε' * ((2 : ℝ) ^ k) ^ (1 / 2 - η)) =
        256 * Real.exp 1 * c1 * ((2 : ℝ) ^ k) ^ (1 / 2 - η) := by field_simp
    linarith
  have hcount := count_good hS8 (fH := fun u =>
      ‖Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I) - 1‖ ^ 2)
    (P := fun u => ∑ i ∈ winR k, X.dd i * Real.exp (-|X.ys k (jSel γ k) g u - i|))
    (fun u => by positivity) (hk1 g) hMsum hCH0 hCH2 (fun u => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hspec.dd_nonneg i) (Real.exp_pos _).le) hPsum (by positivity) hW (by linarith)
  have hhi : groupHigh k g + 1 ≤ 2 * (groupLow k g - 1) := by
    unfold groupLow groupHigh
    split_ifs <;> linarith
  have hfin : (groupZeros X.g σ₀ δ k g).Finite :=
    (simpleNear_finite' hspec.lfun.1 hnot σ₀ δ (groupLow k g - 1)).subset
      (groupZeros_subset le_rfl hhi)
  refine le_trans ?_ (le_trans hcount (card_le_of_near (t := X.ys k (jSel γ k) g) hfin ?_ ?_))
  · linarith
  · intro u hu u' hu' hne
    have := hsep u (Finset.mem_filter.mp hu).1 u' (Finset.mem_filter.mp hu').1 hne
    linarith
  intro u hu
  obtain ⟨huS, hHu, hMu, hPu⟩ := Finset.mem_filter.mp hu
  have hu' := mem_isoSet.mp huS
  have hch : Chosen X.k₀ k (jSel γ k) u := ⟨hk6, hk5.1, hk5.2, hu'.1⟩
  obtain ⟨hy1, hy2⟩ := hyb u huS
  have hymem := hspec.heights_mem k (jSel γ k) u g hch
  have hHn : ‖Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I) - 1‖ ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have := mul_self_lt_mul_self (by norm_num) h
    have hHu' : ‖Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I) - 1‖ ^ 2 ≤ 1 / 4 :=
      hHu
    rw [pow_two] at hHu'
    linarith
  have hMu' : M u ≤ CH := by
    by_contra h
    push Not at h
    have := mul_self_lt_mul_self hCH0.le h
    rw [← pow_two, ← pow_two] at this
    linarith
  have hH0 : 1 / 2 ≤ ‖Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I)‖ ∧
      ‖Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I)‖ ≤ 2 := by
    have a1 := norm_sub_norm_le (1 : ℂ)
      (Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I))
    have a2 := norm_sub_norm_le
      (Hf d Q X (((σ₀ : ℝ) : ℂ) + (X.ys k (jSel γ k) g u : ℂ) * I)) (1 : ℂ)
    rw [norm_sub_rev, norm_one] at a1
    rw [norm_one] at a2
    constructor <;> linarith
  have hGs := Gy_strip (b := b) (Q := Q) (d := d) (cW := cW) (ϑ := ϑ) (by linarith) hcW hϑ0 hϑ1 hQ hS hApos.ne'
    (X.ys k (jSel γ k) g u)
  obtain ⟨ρ, hρ0, hρ1, hρre, hρim⟩ := zero_near_height (F := X.g)
    (G := Gy b Q d cW ϑ (aCoef (d / 2) cW ϑ k (jSel γ k)) (X.ys k (jSel γ k) g u))
    (Y := Yf (d / 2) cW ϑ X.k₀ X.ys X.dd (aCoef (d / 2) cW ϑ k (jSel γ k)) (X.ys k (jSel γ k) g u))
    (H := Hf d Q X) (σ₀ := σ₀) (y := X.ys k (jSel γ k) g u) (r := r) (C := C) (CH := CH)
    (L := ellQ Q (d / 2) (scaleR k)) (ε' := ε') (δ' := δ') (δ := δ) (κ := 1 / 4) (ρ0 := ρ0)
    hr hrσ hrσ' hC0 hCH0.le hspec.lfun.1.differentiableOn hGs.1 hGs.2
    (decomp_Yf hspec hApos.ne') hL0
    (hk3 _ hApos.ne' _ ⟨by linarith, by linarith⟩) (hk4 _ hy1 hy2)
    (Yf_small hspec hcW.le hB hη.le hA' hch hu'.2 hrσ hrσ' hr3 hε'0 hApos hεA hk9.le hPu hk13 hy1
      hy2)
    hH0 (fun z hz => (hMlip u huS z (hz.trans hrr₀)).trans
      (mul_le_mul_of_nonneg_right hMu' (norm_nonneg z)))
    (by norm_num) (by norm_num) hε'E hρ0r hρ0C hρ0E hδ'ρ hδ'δ hLR hLa hLb hLδ hLπ
  have hρ := abs_le.mp hρim
  exact ⟨ρ, ⟨hρ0, hρ1, hρre, by linarith [hymem.1], by linarith [hymem.2]⟩, hρim⟩

end Selberg.ZeroCount
