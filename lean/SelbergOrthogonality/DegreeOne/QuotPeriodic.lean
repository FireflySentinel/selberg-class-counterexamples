module

public import SelbergOrthogonality.DegreeOne.Periodic
public import SelbergOrthogonality.DegreeOne.KernRatio
public import SelbergOrthogonality.DegreeOne.OrdBound
public import SelbergOrthogonality.DegreeOne.QuotGrowth
public import SelbergOrthogonality.DensityUpper.Musq.Inverse

@[expose] public section

noncomputable section

open Complex Filter Set Metric
open scoped Topology ComplexConjugate

namespace Selberg.DegreeOne

theorem exists_inv_growth {b : Coeff} (hb : SelbergClass b) :
    ∃ binv : Coeff, b * binv = 1 ∧ binv.IsMultiplicative ∧
      ∃ d : ℝ, ∀ n : ℕ, n ≠ 0 → ‖binv n‖ ≤ (n : ℝ) ^ d := by
  obtain ⟨θ, C, bb, ht, he⟩ := ((member_iff_selbergClass b).mpr hb).inverse
  refine ⟨_, he, complete_mult _, ?_⟩
  have hC : 0 < C := (ht 2 Nat.prime_two).positive
  exact complete_growth (by positivity : 0 < 2 * C) (fun p hp => (ht p hp).neg.coefficient)

theorem LSeries_one_coe (s : ℂ) : LSeries (fun n => (1 : ArithmeticFunction ℂ) n) s = 1 := by
  have e : (fun n => (1 : ArithmeticFunction ℂ) n) = LSeries.delta := by
    funext n
    rw [ArithmeticFunction.one_apply, LSeries.delta]
  rw [e, LSeries_delta]
  rfl

theorem inv_summable {binv : Coeff} {d : ℝ} (hd : ∀ n : ℕ, n ≠ 0 → ‖binv n‖ ≤ (n : ℝ) ^ d)
    {s : ℂ} (hs : d + 1 < s.re) : LSeriesSummable (fun n => binv n) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  exact ⟨1, fun n hn => by rw [add_sub_cancel_right, one_mul]; exact hd n hn⟩

theorem inv_mul_eq {b binv : Coeff} (hb : Ramanujan b) (hbi : b * binv = 1) {d : ℝ}
    (hd : ∀ n : ℕ, n ≠ 0 → ‖binv n‖ ≤ (n : ℝ) ^ d) {s : ℂ} (hs1 : 1 < s.re)
    (hs : d + 1 < s.re) : LSeries (fun n => b n) s * LSeries (fun n => binv n) s = 1 := by
  rw [← ArithmeticFunction.LSeries_mul' (hb.summable hs1) (inv_summable hd hs), hbi,
    LSeries_one_coe]

theorem inv_norm_le {binv : Coeff} {d : ℝ} (hd : ∀ n : ℕ, n ≠ 0 → ‖binv n‖ ≤ (n : ℝ) ^ d)
    {σ : ℝ} (hσ : d + 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖LSeries (fun n => binv n) s‖ ≤ ∑' n : ℕ, ‖LSeries.term (fun n => binv n) (σ : ℂ) n‖ := by
  have hσ' : d + 1 < (σ : ℂ).re := by simpa using hσ
  have hsum : Summable fun n => ‖LSeries.term (fun n => binv n) (σ : ℂ) n‖ :=
    summable_norm_iff.mpr (inv_summable hd hσ')
  refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n => ?_) ?_ hsum)
  · exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n)
  · exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n
  · exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n)

theorem quotient_upper {ga gb : ℂ → ℂ} (hga : Differentiable ℂ ga) (hgb : Differentiable ℂ gb)
    {R : ℝ} (hR : 0 ≤ R) {z₀ : ℂ} (hz₀ : R < z₀.im) (hne : gb z₀ ≠ 0)
    (hord : ∀ s : ℂ, R < s.im → analyticOrderAt gb s ≤ analyticOrderAt ga s) (ma mb : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | R < s.im} ∧
      ∀ z : ℂ, R < z.im → Lreg ma ga z = G z * Lreg mb gb z := by
  have hU : IsOpen {s : ℂ | R < s.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨k, hk, hfk⟩ := exists_quotient_on hU (convex_halfSpace_im_gt R).isPreconnected
    (fun z _ => hga.analyticAt z) (fun z _ => hgb.analyticAt z) hz₀ hne
    (fun z hz => hord z hz)
  have hsub : ∀ z : ℂ, R < z.im → z - 1 ≠ 0 := fun z hz =>
    sub_one_ne (hR.trans_lt hz).ne'
  refine ⟨fun z => k z * (z - 1) ^ mb / (z - 1) ^ ma, fun z hz => ?_, fun z hz => ?_⟩
  · exact ((hk z hz).mul ((analyticAt_id.sub analyticAt_const).pow mb)).div
      ((analyticAt_id.sub analyticAt_const).pow ma) (pow_ne_zero _ (hsub z hz))
  · have h1 := hsub z hz
    unfold Lreg
    rw [hfk z hz]
    field_simp

theorem quot_growth {ga gb G : ℂ → ℂ} {ma mb : ℕ} {R' δ : ℝ} (hR'0 : 0 ≤ R') (hδ : 0 < δ)
    (hga : Differentiable ℂ ga) (hgb : Differentiable ℂ gb)
    (hG : AnalyticOnNhd ℂ G {s | R' < s.im})
    (hGq : ∀ z : ℂ, R' < z.im → Lreg ma ga z = G z * Lreg mb gb z)
    {Ca Cb : ℝ} {ka kb : ℕ} (hCa : 0 < Ca) (hCb : 0 < Cb)
    (hpa : ∀ z : ℂ, -2 - 3 * δ ≤ z.re → z.re ≤ 6 + 5 * δ → ‖ga z‖ ≤ Ca * (1 + |z.im|) ^ ka)
    (hpb : ∀ z : ℂ, -2 - 3 * δ ≤ z.re → z.re ≤ 6 + 5 * δ → ‖gb z‖ ≤ Cb * (1 + |z.im|) ^ kb)
    {K : ℝ} (hK : ∀ t : ℝ, R' < t → Lreg mb gb (((2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      -K ≤ Real.log ‖Lreg mb gb (((2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖) :
    ∃ CF : ℝ, ∃ N : ℕ, ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ → R' + 5 + 4 * δ ≤ s.im →
      ‖G s‖ ≤ CF * s.im ^ N := by
  set ρ : ℝ := 4 + 4 * δ with hρ
  set r : ℝ := 2 + 2 * δ with hr
  refine ⟨(Ca + 1) * (Cb + 1) ^ 3 * Real.exp (3 * K) * (2 + ρ) ^ (ka + 3 * kb), ka + 3 * kb,
    fun s hs1 hs2 hs3 => ?_⟩
  set t := s.im with ht
  have ht1 : 1 ≤ t := by linarith
  set c : ℂ := ((2 + δ : ℝ) : ℂ) + (t : ℂ) * I with hc
  have hcre : c.re = 2 + δ := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  have hball : ∀ z ∈ closedBall c ρ, |z.re - (2 + δ)| ≤ ρ ∧ |z.im - t| ≤ ρ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · have := Complex.abs_re_le_norm (z - c)
      rw [Complex.sub_re, hcre] at this
      linarith
    · have := Complex.abs_im_le_norm (z - c)
      rw [Complex.sub_im, hcim] at this
      linarith
  have hzU : ∀ z ∈ closedBall c ρ, R' < z.im ∧ 1 ≤ z.im ∧ -2 - 3 * δ ≤ z.re ∧ z.re ≤ 6 + 5 * δ ∧
      1 + |z.im| ≤ (2 + ρ) * t := by
    intro z hz
    obtain ⟨h1, h2⟩ := hball z hz
    rw [abs_le] at h1 h2
    have hzi : 1 ≤ z.im := by linarith
    refine ⟨by linarith, hzi, by linarith, by linarith, ?_⟩
    rw [abs_of_pos (by linarith)]
    nlinarith
  have hsub : ∀ z : ℂ, 1 ≤ z.im → 1 ≤ ‖z - 1‖ := fun z hz => by
    have := Complex.abs_im_le_norm (z - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith [le_abs_self z.im]
  have hLreg_an : ∀ {m : ℕ} {g : ℂ → ℂ}, Differentiable ℂ g → ∀ z : ℂ, 1 ≤ z.im →
      AnalyticAt ℂ (Lreg m g) z := fun {m g} hg z hz =>
    (hg.analyticAt z).div ((analyticAt_id.sub analyticAt_const).pow m)
      (pow_ne_zero _ (sub_one_ne (by linarith)))
  have hLreg_le : ∀ {m : ℕ} {g : ℂ → ℂ} {C : ℝ} {k : ℕ}, 0 < C →
      (∀ z : ℂ, -2 - 3 * δ ≤ z.re → z.re ≤ 6 + 5 * δ → ‖g z‖ ≤ C * (1 + |z.im|) ^ k) →
      ∀ z ∈ sphere c ρ, ‖Lreg m g z‖ ≤ Real.exp (Real.log ((C + 1) * ((2 + ρ) * t) ^ k)) := by
    intro m g C k hC hp z hz
    obtain ⟨-, hzi, hr1, hr2, hzt⟩ := hzU z (sphere_subset_closedBall hz)
    rw [Real.exp_log (by positivity)]
    unfold Lreg
    rw [norm_div, norm_pow]
    calc ‖g z‖ / ‖z - 1‖ ^ m ≤ ‖g z‖ := div_le_self (norm_nonneg _) (one_le_pow₀ (hsub z hzi))
      _ ≤ C * (1 + |z.im|) ^ k := hp z hr1 hr2
      _ ≤ (C + 1) * ((2 + ρ) * t) ^ k := by
        gcongr
        · linarith
  have hA0 : 0 ≤ Real.log ((Ca + 1) * ((2 + ρ) * t) ^ ka) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by nlinarith)))
  have hB0 : 0 ≤ Real.log ((Cb + 1) * ((2 + ρ) * t) ^ kb) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by nlinarith)))
  have hct : R' < t := by linarith
  have hsc : s ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    have e : s - c = ((s.re - (2 + δ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hc, ht]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hq := quotient_norm_le (f := Lreg ma ga) (h := Lreg mb gb) (k := G) (c := c) (ρ := ρ) (r := r)
    (by positivity) (by linarith) hA0 hB0
    (fun z hz => hLreg_an hga z (hzU z hz).2.1) (fun z hz => hLreg_an hgb z (hzU z hz).2.1)
    (fun z hz => hG z (hzU z hz).1) (fun z hz => hGq z (hzU z hz).1) (hK t hct).1 (hK t hct).2
    (hLreg_le hCa hpa) (hLreg_le hCb hpb) s hsc
  have h3 : (ρ + r) / (ρ - r) = 3 := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [h3] at hq
  refine hq.trans (le_of_eq ?_)
  rw [show Real.log ((Ca + 1) * ((2 + ρ) * t) ^ ka) + 3 * (Real.log ((Cb + 1) * ((2 + ρ) * t) ^ kb) + K) =
      Real.log ((Ca + 1) * ((2 + ρ) * t) ^ ka) + Real.log ((Cb + 1) * ((2 + ρ) * t) ^ kb) +
        Real.log ((Cb + 1) * ((2 + ρ) * t) ^ kb) + Real.log ((Cb + 1) * ((2 + ρ) * t) ^ kb) +
        3 * K by ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity)]
  rw [mul_pow, mul_pow]
  ring

theorem quotient_periodic {a b : Coeff} {A Ab : Archimedean} {ma mb : ℕ} {ga gb : ℂ → ℂ}
    (ha1 : a 1 = 1) (har : Ramanujan a) (hA : Continuation a A ma ga)
    (hb : SelbergClass b) (hB : Continuation b Ab mb gb)
    (hdeg : A.degree - Ab.degree = 1) (hAr : ∀ j, (A.shift j).im = 0)
    (hBr : ∀ j, (Ab.shift j).im = 0) {R : ℝ}
    (hord : ∀ s : ℂ, R < s.im → analyticOrderAt gb s ≤ analyticOrderAt ga s) :
    ∃ binv : Coeff, b * binv = 1 ∧ binv.IsMultiplicative ∧
      ∃ Q : ℕ, 0 < Q ∧ ∀ n : ℕ, 1 ≤ n → (a * binv) (n + Q) = (a * binv) n := by
  obtain ⟨binv, hbi, hbm, d, hd⟩ := exists_inv_growth hb
  refine ⟨binv, hbi, hbm, ?_⟩
  set c : Coeff := a * binv with hc
  set δ : ℝ := |d| + 1 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδd : d < δ := by have := le_abs_self d; linarith
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hbR : Ramanujan b := hb.2.1
  have hb1 : b 1 = 1 := hb.1
  have hLb : ∀ s : ℂ, 1 < s.re → LSeries (fun n => b n) s ≠ 0 := by
    obtain ⟨-, -, ⟨θ, C, β, -, -, -, he⟩, -⟩ := hb
    intro s hs
    rw [(he s hs).2]
    exact Complex.exp_ne_zero _
  have hLa : ∀ s : ℂ, 1 < s.re → LSeries (fun n => a n) s = Lreg ma ga s := fun s hs =>
    (hA.series s hs).LSeries_eq
  have hLbr : ∀ s : ℂ, 1 < s.re → LSeries (fun n => b n) s = Lreg mb gb s := fun s hs =>
    (hB.series s hs).LSeries_eq
  set z₀ : ℂ := 2 + ((R' + 1 : ℝ) : ℂ) * I with hz₀
  have hz₀re : 1 < z₀.re := by simp [hz₀]
  have hz₀im : R' < z₀.im := by simp [hz₀]
  have hz₀ne : gb z₀ ≠ 0 := by
    intro h0
    apply hLb z₀ hz₀re
    rw [hLbr z₀ hz₀re, Lreg, h0, zero_div]
  obtain ⟨G, hG, hGq⟩ := quotient_upper hA.entire hB.entire hR'0 hz₀im hz₀ne
    (fun s hs => hord s ((le_max_left _ _).trans_lt hs)) ma mb
  have hsumc : ∀ s : ℂ, 1 + δ ≤ s.re → LSeriesSummable (fun n => c n) s := fun s hs =>
    ArithmeticFunction.LSeriesSummable_mul (har.summable (by linarith))
      (inv_summable hd (by linarith))
  have hGc : ∀ s : ℂ, R' < s.im → 1 + δ ≤ s.re → G s = LSeries (fun n => c n) s := by
    intro s hsi hsr
    have hs1 : 1 < s.re := by linarith
    have hsd : d + 1 < s.re := by linarith
    have h1 := hGq s hsi
    rw [← hLa s hs1, ← hLbr s hs1] at h1
    have h2 := inv_mul_eq hbR hbi hd hs1 hsd
    rw [hc, ArithmeticFunction.LSeries_mul' (har.summable hs1) (inv_summable hd hsd), h1]
    calc G s = G s * (LSeries (fun n => b n) s * LSeries (fun n => binv n) s) := by
          rw [h2, mul_one]
      _ = _ := by ring
  have hroot : ∀ X : Archimedean, X.root ≠ 0 := fun X h0 => by
    have := X.hr
    rw [h0, norm_zero] at this
    norm_num at this
  set κ₀ : ℂ := A.root * (Ab.root)⁻¹ with hκ₀def
  have hκ₀ : κ₀ ≠ 0 := mul_ne_zero (hroot A) (inv_ne_zero (hroot Ab))
  obtain ⟨K, β, tk, Ck, hK, hker⟩ := kern_ratio A Ab hAr hBr hdeg hκ₀ hδ0
  obtain ⟨Ca, hCa, ka, hpa⟩ := hA.regularized_polynomial_on_strip ha1 (-2 - 3 * δ) (6 + 5 * δ)
  obtain ⟨Cb, hCb, kb, hpb⟩ := hB.regularized_polynomial_on_strip hb1 (-2 - 3 * δ) (6 + 5 * δ)
  set S : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => binv n) (((1 + δ : ℝ)) : ℂ) n‖ with hS
  have hKb : ∀ t : ℝ, R' < t → Lreg mb gb (((2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 ∧
      -Real.log (S + 1) ≤ Real.log ‖Lreg mb gb (((2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    intro t _
    set w : ℂ := ((2 + δ : ℝ) : ℂ) + (t : ℂ) * I with hw
    have hwre : w.re = 2 + δ := by simp [hw]
    have hw1 : 1 < w.re := by rw [hwre]; linarith
    have hwd : d + 1 < w.re := by rw [hwre]; linarith
    have h2 := inv_mul_eq hbR hbi hd hw1 hwd
    rw [← hLbr w hw1]
    refine ⟨hLb w hw1, ?_⟩
    have hle := inv_norm_le hd (σ := 1 + δ) (by linarith) (s := w) (by rw [hwre]; linarith)
    have hn := congrArg norm h2
    rw [norm_mul, norm_one] at hn
    have hpos : 0 < ‖LSeries (fun n => binv n) w‖ := by
      rcases (norm_nonneg (LSeries (fun n => binv n) w)).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hn
        exact absurd hn zero_ne_one
    have hbn : ‖LSeries (fun n => b n) w‖ = ‖LSeries (fun n => binv n) w‖⁻¹ :=
      eq_inv_of_mul_eq_one_left hn
    rw [hbn, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hpos (by linarith)
  obtain ⟨CF, N, hgrow⟩ := quot_growth hR'0 hδ0 hA.entire hB.entire hG hGq hCa hCb hpa hpb hKb
  set T : ℝ := max tk (R' + 5 + 4 * δ) with hT
  have hTR : R' < T := by
    have := le_max_right tk (R' + 5 + 4 * δ)
    linarith
  set F : ℂ → ℂ := fun s => if R' < s.im then G s else LSeries (fun n => c n) s with hF
  have hFG : ∀ s : ℂ, R' < s.im → F s = G s := fun s hs => by
    simp only [hF]
    exact ite_eq_left hs
  have hU : IsOpen {s : ℂ | R' < s.im} := isOpen_lt continuous_const Complex.continuous_im
  refine periodic_of_FE (F := F)
    (Ψ := fun t => κ₀ * Rb A (line (-δ) t) * (Rb Ab (line (-δ) t))⁻¹)
    (δ := δ) (t₀ := T) (K := K) (β := β) (C := Ck)
    { δ_pos := hδ0
      one := by
        rw [hc, ArithmeticFunction.mul_apply_one, ha1, hbm.map_one, mul_one]
      summ := hsumc _ (by simp)
      ser := fun t => by
        by_cases ht : R' < t
        · have hi : R' < (line (1 + δ) t).im := by simpa [line] using ht
          rw [hFG _ hi, hGc _ hi (by simp [line])]
          exact (hsumc _ (by simp [line])).LSeriesHasSum
        · have hi : ¬ R' < (line (1 + δ) t).im := by simpa [line] using ht
          have e : F (line (1 + δ) t) = LSeries (fun n => c n) (line (1 + δ) t) := by
            simp only [hF]
            exact ite_eq_right hi
          rw [e]
          exact (hsumc _ (by simp [line])).LSeriesHasSum
      hol := fun z hz => by
        rw [mem_reProdIm] at hz
        have hzi : R' < z.im := hTR.trans_le hz.2
        have hev : F =ᶠ[𝓝 z] G := by
          filter_upwards [hU.mem_nhds hzi] with w hw
          exact hFG w hw
        exact ((hG z hzi).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
      grow := ⟨CF, N, fun s hs1 hs2 hs3 => by
        rw [hFG s (hTR.trans_le hs3)]
        exact hgrow s hs1 hs2 ((le_max_right _ _).trans hs3)⟩
      fe := fun t ht => by
        have htR : R' < t := hTR.trans_le ht
        have hsre : (line (-δ) t).re < 1 := by simp [line]; linarith
        have hsim : 0 < (line (-δ) t).im := by simp [line]; linarith [hR'0]
        have hsI : R' < (line (-δ) t).im := by simpa [line] using htR
        have hs'I : R' < (line (1 + δ) t).im := by simpa [line] using htR
        have hs're : 1 < (line (1 + δ) t).re := by simp [line]; linarith
        have ea := fe_upper hA hsre hsim
        have eb := fe_upper hB hsre hsim
        rw [line_reflect] at ea eb
        have hLbs' : Lreg mb gb (line (1 + δ) t) ≠ 0 := by
          rw [← hLbr _ hs're]
          exact hLb _ hs're
        have hRb : Rb Ab (line (-δ) t) ≠ 0 := Rb_ne_zero Ab hBr hsre hsim.ne'
        rw [hGq _ hsI, hGq _ hs'I, eb, map_mul] at ea
        rw [hFG _ hsI, hFG _ hs'I]
        have hX : Ab.root * Rb Ab (line (-δ) t) * conj (Lreg mb gb (line (1 + δ) t)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hroot Ab) hRb) ((map_ne_zero _).mpr hLbs')
        apply mul_right_cancel₀ hX
        rw [ea, hκ₀def]
        have := hroot Ab
        field_simp
      kern := hker.mono (le_max_left _ _)
      K_ne := hK }

end Selberg.DegreeOne
