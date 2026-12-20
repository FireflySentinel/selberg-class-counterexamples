module

public import SelbergDefinitions.ZeroCount.LocalLaw
public import SelbergOrthogonality.ZeroCount.AntiConc
public import SelbergOrthogonality.ZeroCount.Multiplier
public import SelbergOrthogonality.ZeroCount.TwoTerm

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory Metric
open scoped ENNReal

namespace Selberg.ZeroCount

theorem pN_eq_dpoly (a : ℕ → ℂ) (N : ℕ) (σ t : ℝ) :
    pN a N ((σ : ℂ) + t * I) =
      dpoly (Finset.Ico 1 N) (fun n => a n * (n : ℂ) ^ (-(σ : ℂ))) t := by
  unfold pN dpoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
  rw [natCast_cpow_split hn0]; ring

theorem pN_lip (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (N : ℕ) {s u : ℂ} (hs : 0 ≤ s.re)
    (hu : ‖u‖ * Real.log N ≤ 1) :
    ‖pN a N (s + u) - pN a N s‖ ≤ 2 * N * Real.log N * ‖u‖ := by
  unfold pN
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Ico 1 N, ‖a n * (n : ℂ) ^ (-(s + u)) - a n * (n : ℂ) ^ (-s)‖ ≤
      2 * Real.log N * ‖u‖ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n < N := (Finset.mem_Ico.mp hn).2
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hlogN : Real.log n ≤ Real.log N :=
      Real.log_le_log hnpos (by exact_mod_cast hnN.le)
    have e1 : (n : ℂ) ^ (-(s + u)) = (n : ℂ) ^ (-s) * exp (-(u * Real.log n)) := by
      rw [neg_add, Complex.cpow_add _ _ hn0]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n)]
      congr 1; ring
    have e2 : a n * (n : ℂ) ^ (-(s + u)) - a n * (n : ℂ) ^ (-s) =
        a n * (n : ℂ) ^ (-s) * (exp (-(u * Real.log n)) - 1) := by rw [e1]; ring
    have h1 : ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by simp; linarith)
    have hx : ‖-(u * (Real.log n : ℂ))‖ = ‖u‖ * Real.log n := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogn]
    have h2 : ‖exp (-(u * Real.log n)) - 1‖ ≤ 2 * (‖u‖ * Real.log n) := by
      rw [← hx]
      apply Complex.norm_exp_sub_one_le
      rw [hx]
      calc ‖u‖ * Real.log n ≤ ‖u‖ * Real.log N := by gcongr
        _ ≤ 1 := hu
    rw [e2, norm_mul, norm_mul]
    calc ‖a n‖ * ‖(n : ℂ) ^ (-s)‖ * ‖exp (-(u * Real.log n)) - 1‖
        ≤ 1 * 1 * (2 * (‖u‖ * Real.log n)) := by
          gcongr
          · exact ha n
      _ ≤ 2 * Real.log N * ‖u‖ := by nlinarith [norm_nonneg u]
  calc ‖∑ n ∈ Finset.Ico 1 N, (a n * (n : ℂ) ^ (-(s + u)) - a n * (n : ℂ) ^ (-s))‖
      ≤ ∑ n ∈ Finset.Ico 1 N, ‖a n * (n : ℂ) ^ (-(s + u)) - a n * (n : ℂ) ^ (-s)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico 1 N, 2 * Real.log N * ‖u‖ := Finset.sum_le_sum hterm
    _ ≤ 2 * N * Real.log N * ‖u‖ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
        have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
        nlinarith [norm_nonneg u, mul_nonneg hlN (norm_nonneg u)]

theorem dpoly_large (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ T in atTop, volume {t ∈ Icc T (2 * T) | K ≤ ‖dpoly S c t‖} ≤
      ENNReal.ofReal ((∑ n ∈ S, ‖c n‖ ^ 2 + 1) * T / K ^ 2) := by
  have hlim := dpoly_mean_sq S hS c
  filter_upwards [(tendsto_order.mp hlim).2 _ (lt_add_one _), eventually_gt_atTop 0] with T hT hT0
  have hcont : Continuous fun t => ‖dpoly S c t‖ ^ 2 := (continuous_dpoly _ _).norm.pow 2
  have v := vol_ge_le hcont (fun t => by positivity) hT0.le (by positivity : (0 : ℝ) < K ^ 2)
  have hsub : {t ∈ Icc T (2 * T) | K ≤ ‖dpoly S c t‖} ⊆
      {t ∈ Icc T (2 * T) | K ^ 2 ≤ ‖dpoly S c t‖ ^ 2} := by
    rintro t ⟨ht, h⟩
    exact ⟨ht, pow_le_pow_left₀ hK.le h 2⟩
  refine (measure_mono hsub).trans (v.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_lt_iff₀ hT0] at hT
  exact div_le_div_of_nonneg_right hT.le (by positivity)

theorem localLaw_step {F G Y H : ℂ → ℂ} {a : ℕ → ℂ} {σc r C L T cac K c κ ε' δ' δ ρ0 : ℝ}
    {N : ℕ} {B1 B2 B3 B4 : Set ℝ}
    (hσc : 1 / 2 < σc) (hr1 : r < 1 - σc) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F {s | 0 < s.re ∧ s.re < 1})
    (hG : DifferentiableOn ℂ G {s | 0 < s.re ∧ s.re < 1})
    (hG0 : ∀ s : ℂ, 0 < s.re → s.re < 1 → G s ≠ 0)
    (hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = G s * (1 + Y s) + H s)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hL : 0 < L)
    (hGd : ∀ t ∈ Icc T (2 * T), ∀ w ∈ ball ((σc : ℂ) + t * I) r, ‖deriv G w / G w + L‖ ≤ C)
    (hμ : ∀ t ∈ Icc T (2 * T), |Real.log ‖G ((σc : ℂ) + t * I)‖| ≤ δ' * L)
    (hB1 : ∀ t ∈ Icc T (2 * T), t ∉ B1 → ∀ z : ℂ, ‖z‖ ≤ r → ‖Y ((σc : ℂ) + t * I + z)‖ ≤ ε')
    (hB2 : ∀ t ∈ Icc T (2 * T), t ∉ B2 → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖H ((σc : ℂ) + t * I + z) - pN a N ((σc : ℂ) + t * I + z)‖ ≤ ε')
    (hB3 : ∀ t ∈ Icc T (2 * T), t ∉ B3 → cac ≤ ‖pN a N ((σc : ℂ) + t * I)‖)
    (hB4 : ∀ t ∈ Icc T (2 * T), t ∉ B4 → ‖pN a N ((σc : ℂ) + t * I)‖ < K)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcac : c ≤ cac / 2) (hcK : K + 1 ≤ c⁻¹)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hε'1 : ε' ≤ 1) (hε'c : ε' ≤ cac / 2)
    (hε'E : (2 * Real.exp (2 * |Real.log c| + 4 * Real.pi + 2) + 2) * ε' ≤ c * κ / 32)
    (hρ0r : ρ0 ≤ r / 2) (hρ0C : 2 * C * ρ0 ≤ 1)
    (hρ0E : (2 * C * Real.exp (2 * |Real.log c| + 4 * Real.pi + 2) + 2 * N * Real.log N) * ρ0 ≤
      c * κ / 32)
    (hρ0N : ρ0 * Real.log N ≤ 1) (hδ' : δ' ≤ ρ0 / 2) (hδ'δ : δ' ≤ δ / 2)
    (hLR : (2 * |Real.log c| + 4 * Real.pi + 2) / L ≤ ρ0 / 2)
    (hLa : 2 * |Real.log c| + 4 * Real.pi + 2 ≤ L * (σc - δ'))
    (hLb : 2 * |Real.log c| + 4 * Real.pi + 2 ≤ L * (1 - (σc + δ')))
    (hLδ : (2 * |Real.log c| + 1) / L ≤ δ / 2) (hLπ : (2 * Real.pi + 1) / L ≤ 1) :
    ENNReal.ofReal (L / (2 * Real.pi + 2 * κ)) *
        volume (Icc (T + 1) (2 * T - 1) \ (B1 ∪ B2 ∪ B3 ∪ B4)) ≤
      (({ρ : ℂ | F ρ = 0 ∧ analyticOrderAt F ρ = 1 ∧ |ρ.re - σc| ≤ δ ∧
          T ≤ ρ.im ∧ ρ.im ≤ 2 * T} : Set ℂ).encard : ℝ≥0∞) := by
  set R := 2 * |Real.log c| + 4 * Real.pi + 2 with hRdef
  set st : ℝ → ℂ := fun t => (σc : ℂ) + t * I with hst
  set μ : ℝ → ℝ := fun t => Real.log ‖G (st t)‖ with hμdef
  set Gs := Icc (T + 1) (2 * T - 1) \ (B1 ∪ B2 ∪ B3 ∪ B4) with hGsdef
  have hR0 : 0 < R := by have := Real.pi_pos; positivity
  have hρ0 : 0 < ρ0 := by
    have : 0 < R / L := div_pos hR0 hL
    linarith
  have hr : 0 < r := by linarith
  have hGsT : ∀ t ∈ Gs, t ∈ Icc T (2 * T) := by
    rintro t ⟨⟨h1, h2⟩, -⟩
    exact ⟨by linarith, by linarith⟩
  have hGsB : ∀ t ∈ Gs, t ∉ B1 ∧ t ∉ B2 ∧ t ∉ B3 ∧ t ∉ B4 := by
    rintro t ⟨-, h⟩
    simp only [mem_union, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hstre : ∀ t, (st t).re = σc := by intro t; simp [st]
  have hstim : ∀ t, (st t).im = t := by intro t; simp [st]
  have hstrip : ∀ t (u : ℂ), ‖u‖ < r → 0 < (st t + u).re ∧ (st t + u).re < 1 := by
    intro t u hu
    have := Complex.abs_re_le_norm u
    rw [add_re, hstre]
    constructor <;> cases abs_le.mp (this.trans hu.le) <;> linarith
  have hball : ∀ t, ball (st t) r ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1} := by
    intro t w hw
    have : ‖w - st t‖ < r := by rwa [mem_ball, dist_eq_norm] at hw
    have h := hstrip t (w - st t) this
    simpa using h
  have hGne : ∀ t, G (st t) ≠ 0 := by
    intro t
    have h := hstrip t 0 (by rw [norm_zero]; exact hr)
    rw [add_zero] at h
    exact hG0 _ h.1 h.2
  have hμb : ∀ t ∈ Gs, |μ t / L| ≤ δ' := by
    intro t ht
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    exact hμ t (hGsT t ht)
  have hcount := count_zeros (F := F) (G := Gs) (s := fun t => st t + ((μ t / L : ℝ) : ℂ))
    (A := fun t => H (st t)) (B := fun t => G (st t) / ((‖G (st t)‖ : ℝ) : ℂ)) (ℓ := L) (c := c)
    (κ := κ) (a₀ := σc - δ') (b₀ := σc + δ') hF hL hLa hLb ?hs ?hA ?hB ?happ hc hκ hκ'
  case hs =>
    intro t ht
    have h := hμb t ht
    refine ⟨by simp [st], ?_, ?_⟩ <;> simp only [add_re, hstre, ofReal_re] <;>
      cases abs_le.mp h <;> linarith
  case hA =>
    intro t ht
    obtain ⟨-, n2, n3, n4⟩ := hGsB t ht
    have h2 := hB2 t (hGsT t ht) n2 0 (by rw [norm_zero]; exact hr.le)
    rw [add_zero] at h2
    have h3 := hB3 t (hGsT t ht) n3
    have h4 := hB4 t (hGsT t ht) n4
    have e1 := norm_sub_norm_le (pN a N (st t)) (pN a N (st t) - H (st t))
    have e2 := norm_le_norm_add_norm_sub' (H (st t)) (pN a N (st t))
    rw [norm_sub_rev] at h2
    simp only [sub_sub_cancel] at e1
    constructor
    · linarith
    · rw [norm_sub_rev] at h2; linarith
  case hB =>
    intro t _
    have hn : ‖G (st t) / ((‖G (st t)‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hGne t))]
    rw [hn]
    exact ⟨hc1, one_le_inv₀ hc |>.mpr hc1⟩
  case happ =>
    intro t ht z hz
    obtain ⟨n1, n2, -, -⟩ := hGsB t ht
    have htI := hGsT t ht
    set u : ℂ := ((μ t : ℂ) + z) / (L : ℂ) with hudef
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hsu : st t + ((μ t / L : ℝ) : ℂ) + z / (L : ℂ) = st t + u := by
      rw [hudef, Complex.ofReal_div, add_div]; ring
    have hu : ‖u‖ ≤ ρ0 := by
      rw [hudef, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le]
      have h1 : ‖(μ t : ℂ) + z‖ ≤ |μ t| + R := by
        calc ‖(μ t : ℂ) + z‖ ≤ ‖(μ t : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ ≤ |μ t| + R := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      have h2 : |μ t| ≤ δ' * L := hμ t htI
      rw [div_le_iff₀ hL]
      have h3 : R ≤ ρ0 / 2 * L := by rwa [div_le_iff₀ hL] at hLR
      have h4 : δ' * L ≤ ρ0 / 2 * L := mul_le_mul_of_nonneg_right hδ' hL.le
      linarith
    have hur : ‖u‖ < r := by linarith
    have hstu := hstrip t u hur
    have hCu : C * ‖u‖ ≤ 1 := by
      have : C * ‖u‖ ≤ C * ρ0 := mul_le_mul_of_nonneg_left hu hC
      linarith
    have hmult := mult_approx (g := G) (s := st t) (u := u) (r := r) (ℓ := L) (C := C)
      (hG.mono (hball t)) (fun w hw => hG0 w (hball t hw).1 (hball t hw).2)
      (hGd t htI) hur hCu
    have hexpμ : Real.exp (μ t) = ‖G (st t)‖ := Real.exp_log (norm_pos_iff.mpr (hGne t))
    have hmodel : G (st t) * exp (-((L : ℂ) * u)) =
        G (st t) / ((‖G (st t)‖ : ℝ) : ℂ) * exp (-z) := by
      have e1 : (L : ℂ) * u = (μ t : ℂ) + z := by rw [hudef]; field_simp
      rw [e1, neg_add, Complex.exp_add, ← hexpμ, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Real.exp_neg, Complex.ofReal_inv]
      field_simp
    rw [hmodel] at hmult
    have hBz : ‖G (st t) / ((‖G (st t)‖ : ℝ) : ℂ) * exp (-z)‖ ≤ Real.exp R := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hGne t)), one_mul, Complex.norm_exp, neg_re]
      apply Real.exp_le_exp.mpr
      have := Complex.abs_re_le_norm z
      cases abs_le.mp this; linarith
    set Bz := G (st t) / ((‖G (st t)‖ : ℝ) : ℂ) * exp (-z) with hBzdef
    have hGu : ‖G (st t + u)‖ ≤ 2 * Real.exp R := by
      have := norm_le_norm_add_norm_sub' (G (st t + u)) Bz
      have h2C : 2 * (C * ‖u‖) ≤ 1 := by
        have : C * ‖u‖ ≤ C * ρ0 := mul_le_mul_of_nonneg_left hu hC
        linarith
      have hm : ‖Bz‖ * (2 * (C * ‖u‖)) ≤ Real.exp R := by
        calc ‖Bz‖ * (2 * (C * ‖u‖)) ≤ Real.exp R * 1 := by
              gcongr
          _ = Real.exp R := mul_one _
      linarith
    have hYu : ‖Y (st t + u)‖ ≤ ε' := hB1 t htI n1 u hur.le
    have hHu : ‖H (st t + u) - H (st t)‖ ≤ 2 * ε' + 2 * N * Real.log N * ‖u‖ := by
      have h1 := hB2 t htI n2 u hur.le
      have h0 := hB2 t htI n2 0 (by rw [norm_zero]; exact hr.le)
      rw [add_zero] at h0
      have hlip := pN_lip a ha N (s := st t) (u := u) (by rw [hstre]; linarith)
        (le_trans (mul_le_mul_of_nonneg_right hu (Real.log_natCast_nonneg N)) hρ0N)
      have e : H (st t + u) - H (st t) = (H (st t + u) - pN a N (st t + u)) +
          (pN a N (st t + u) - pN a N (st t)) - (H (st t) - pN a N (st t)) := by ring
      rw [e]
      calc ‖(H (st t + u) - pN a N (st t + u)) + (pN a N (st t + u) - pN a N (st t)) -
            (H (st t) - pN a N (st t))‖
          ≤ ‖H (st t + u) - pN a N (st t + u)‖ + ‖pN a N (st t + u) - pN a N (st t)‖ +
            ‖H (st t) - pN a N (st t)‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_add_le _ _
        _ ≤ ε' + 2 * N * Real.log N * ‖u‖ + ε' := by gcongr
        _ = 2 * ε' + 2 * N * Real.log N * ‖u‖ := by ring
    show ‖F (st t + ((μ t / L : ℝ) : ℂ) + z / (L : ℂ)) - (H (st t) + Bz)‖ ≤ c * κ / 16
    rw [hsu, hdec _ hstu.1 hstu.2]
    have e : G (st t + u) * (1 + Y (st t + u)) + H (st t + u) - (H (st t) + Bz) =
        (G (st t + u) - Bz) + G (st t + u) * Y (st t + u) + (H (st t + u) - H (st t)) := by ring
    rw [e]
    have hGY : ‖G (st t + u) * Y (st t + u)‖ ≤ 2 * Real.exp R * ε' := by
      rw [norm_mul]; gcongr
    have hfirst : ‖G (st t + u) - Bz‖ ≤ Real.exp R * (2 * (C * ‖u‖)) :=
      hmult.trans (by gcongr)
    have hNl : 0 ≤ 2 * (N : ℝ) * Real.log N := by
      have := Real.log_natCast_nonneg N; positivity
    calc ‖(G (st t + u) - Bz) + G (st t + u) * Y (st t + u) + (H (st t + u) - H (st t))‖
        ≤ ‖G (st t + u) - Bz‖ + ‖G (st t + u) * Y (st t + u)‖ + ‖H (st t + u) - H (st t)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ Real.exp R * (2 * (C * ‖u‖)) + 2 * Real.exp R * ε' +
          (2 * ε' + 2 * N * Real.log N * ‖u‖) := by gcongr
      _ = (2 * C * Real.exp R + 2 * N * Real.log N) * ‖u‖ + (2 * Real.exp R + 2) * ε' := by
          ring
      _ ≤ (2 * C * Real.exp R + 2 * N * Real.log N) * ρ0 + (2 * Real.exp R + 2) * ε' := by
          gcongr
      _ ≤ c * κ / 32 + c * κ / 32 := add_le_add hρ0E hε'E
      _ = c * κ / 16 := by ring
  refine hcount.trans (ENat.toENNReal_le.mpr (Set.encard_le_encard ?_))
  rintro ρ ⟨hρ0', hρ1, t, ht, z, w, -, hz1, hz2, hz3, hw, rfl⟩
  have htI := hGsT t ht
  have htT : T + 1 ≤ t ∧ t ≤ 2 * T - 1 := ht.1
  have hwre := (Complex.abs_re_le_norm w).trans hw.le
  have hwim := (Complex.abs_im_le_norm w).trans hw.le
  have hre : (st t + ((μ t / L : ℝ) : ℂ) + (z + w) / (L : ℂ)).re =
      σc + μ t / L + (z.re + w.re) / L := by
    rw [add_re, add_re, hstre, ofReal_re, Complex.div_ofReal_re, add_re]
  have him : (st t + ((μ t / L : ℝ) : ℂ) + (z + w) / (L : ℂ)).im =
      t + (z.im + w.im) / L := by
    rw [add_im, add_im, hstim, ofReal_im, Complex.div_ofReal_im, add_im]; ring
  refine ⟨hρ0', hρ1, ?_, ?_, ?_⟩
  · rw [hre]
    have h1 := hμb t ht
    have h2 : |(z.re + w.re) / L| ≤ δ / 2 := by
      rw [abs_div, abs_of_pos hL]
      calc |z.re + w.re| / L ≤ (2 * |Real.log c| + 1) / L := by
            gcongr
            calc |z.re + w.re| ≤ |z.re| + |w.re| := abs_add_le _ _
              _ ≤ 2 * |Real.log c| + 1 := by linarith
        _ ≤ δ / 2 := hLδ
    calc |σc + μ t / L + (z.re + w.re) / L - σc| = |μ t / L + (z.re + w.re) / L| := by ring_nf
      _ ≤ |μ t / L| + |(z.re + w.re) / L| := abs_add_le _ _
      _ ≤ δ := by linarith
  · rw [him]
    have : κ / L ≤ 1 := by
      calc κ / L ≤ (2 * Real.pi + 1) / L := by
            gcongr; linarith [Real.pi_pos]
        _ ≤ 1 := hLπ
    have h : -κ / L ≤ (z.im + w.im) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      cases abs_le.mp hwim; linarith
    rw [neg_div] at h
    linarith
  · rw [him]
    have h : (z.im + w.im) / L ≤ (2 * Real.pi + 1) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      cases abs_le.mp hwim; linarith
    linarith

theorem sq_coef_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ‖a n * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤ (n : ℝ) ^ (-(2 * σ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : -(σ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [Nat.cast_zero, Complex.zero_cpow hs, mul_zero, norm_zero]
    norm_num [Real.zero_rpow (by linarith : -(2 * σ) ≠ 0)]
  · have e : a n * (n : ℂ) ^ (-(σ : ℂ)) = eulerFactorFn a σ 0 n := by
      simp [eulerFactorFn]
    rw [e]; exact sq_eulerFactorFn_le hσ ha 0 n

theorem localLaw {F G Y H : ℂ → ℂ} {a : ℕ → ℂ} {σc r C : ℝ} {ℓ : ℝ → ℝ}
    (hσc : 1 / 2 < σc) (hσc1 : σc < 1) (hr : 0 < r) (hr1 : r < 1 - σc) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F {s | 0 < s.re ∧ s.re < 1})
    (hG : DifferentiableOn ℂ G {s | 0 < s.re ∧ s.re < 1})
    (hG0 : ∀ s : ℂ, 0 < s.re → s.re < 1 → G s ≠ 0)
    (hdec : ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = G s * (1 + Y s) + H s)
    (hℓ : Tendsto ℓ atTop atTop)
    (hGd : ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2 * T), ∀ w ∈ ball ((σc : ℂ) + t * I) r,
      ‖deriv G w / G w + ℓ T‖ ≤ C)
    (hμ : ∀ δ > 0, ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc T (2 * T),
      |Real.log ‖G ((σc : ℂ) + t * I)‖| ≤ δ * ℓ T)
    (hY : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧
      ε < ‖Y ((σc : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T))
    (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hH : ∀ ε > 0, ∀ M : ℕ, ∃ N ≥ M, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
      ∃ z : ℂ, ‖z‖ ≤ r ∧ ε < ‖H ((σc : ℂ) + t * I + z) - pN a N ((σc : ℂ) + t * I + z)‖} ≤
      ENNReal.ofReal (ε * T)) :
    ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal ((1 - ε) * T * ℓ T / (2 * Real.pi)) ≤
        (({ρ : ℂ | F ρ = 0 ∧ analyticOrderAt F ρ = 1 ∧ |ρ.re - σc| ≤ δ ∧
          T ≤ ρ.im ∧ ρ.im ≤ 2 * T} : Set ℂ).encard : ℝ≥0∞) := by
  intro ε hε δ hδ
  have hpi := Real.pi_pos
  set ε₀ := min ε (1 / 2) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀h : ε₀ ≤ 1 / 2 := min_le_right _ _
  set κ := min (1 / 4) (Real.pi * ε₀ / 2) with hκdef
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ ≤ Real.pi * ε₀ / 2 := min_le_right _ _
  obtain ⟨cac, hcac, N₀, hN₀⟩ := anticoncentration hσc ha1 hamul ha (ε₀ / 8) (by positivity)
  set Z2 := ∑' n : ℕ, (n : ℝ) ^ (-(2 * σc)) with hZ2def
  have hZ2s : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σc))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hZ2 : 0 ≤ Z2 := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  set K := 8 * (Z2 + 1) / ε₀ + 1 with hKdef
  have hK8 : 0 ≤ 8 * (Z2 + 1) / ε₀ := by positivity
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hK : (Z2 + 1) / K ^ 2 ≤ ε₀ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : K ≤ K ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hK0.le hK1
    have h3 : 8 * (Z2 + 1) ≤ ε₀ * K := by
      have h2 : 8 * (Z2 + 1) / ε₀ ≤ K := by linarith
      rw [div_le_iff₀ hε₀0] at h2; linarith
    have h4 := mul_le_mul_of_nonneg_left h1 hε₀0.le
    have e : ε₀ / 8 * K ^ 2 = (ε₀ * K ^ 2) / 8 := by ring
    rw [e]
    linarith
  set c := min (cac / 2) (1 / (K + 1)) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcac' : c ≤ cac / 2 := min_le_left _ _
  have hcK' : c ≤ 1 / (K + 1) := min_le_right _ _
  have hc1 : c ≤ 1 := hcK'.trans (by rw [div_le_one (by positivity)]; linarith)
  have hcK : K + 1 ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hc0]
    simpa [one_div] using hcK'
  set R := 2 * |Real.log c| + 4 * Real.pi + 2 with hRdef
  have hR0 : 0 < R := by positivity
  set E := c * κ / 32 with hEdef
  have hE0 : 0 < E := by positivity
  have heR : 0 < 2 * Real.exp R + 2 := by positivity
  set ε' := min 1 (min (cac / 2) (min (ε₀ / 8) (E / (2 * Real.exp R + 2)))) with hε'def
  have hε'0 : 0 < ε' := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'c : ε' ≤ cac / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'8 : ε' ≤ ε₀ / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε'E : (2 * Real.exp R + 2) * ε' ≤ E := by
    have : ε' ≤ E / (2 * Real.exp R + 2) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀ heR, mul_comm] at this
  obtain ⟨N, hNN₀, hN₁⟩ := hH ε' hε'0 N₀
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set Lip := 2 * C * Real.exp R + 2 * N * Real.log N with hLipdef
  have hLip : 0 ≤ Lip := by positivity
  set ρ0 := min (r / 2) (min (1 / (2 * C + 1)) (min (E / (Lip + 1))
    (min (1 / (Real.log N + 1)) (min δ ((1 - σc) / 2))))) with hρ0def
  have hσc' : 0 < 1 - σc := by linarith
  have hρ00 : 0 < ρ0 := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min hδ (by positivity)))))
  have hρ0r : ρ0 ≤ r / 2 := min_le_left _ _
  have hρ0a : ρ0 ≤ 1 / (2 * C + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ0b : ρ0 ≤ E / (Lip + 1) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ0c : ρ0 ≤ 1 / (Real.log N + 1) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hρ0δ : ρ0 ≤ δ := ((((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ0σ : ρ0 ≤ (1 - σc) / 2 := ((((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hρ0C : 2 * C * ρ0 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hρ0a
    have e : ρ0 * (2 * C + 1) = 2 * C * ρ0 + ρ0 := by ring
    linarith
  have hρ0E : Lip * ρ0 ≤ E := by
    rw [le_div_iff₀ (by positivity)] at hρ0b
    have e : ρ0 * (Lip + 1) = Lip * ρ0 + ρ0 := by ring
    linarith
  have hρ0N : ρ0 * Real.log N ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hρ0c
    have e : ρ0 * (Real.log N + 1) = ρ0 * Real.log N + ρ0 := by ring
    linarith
  set δ' := ρ0 / 2 with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hσa : 0 < σc - δ' := by linarith
  have hσb : 0 < 1 - σc - δ' := by linarith
  set M := max (2 * R / ρ0) (max (R / (σc - δ')) (max (R / (1 - σc - δ'))
    (max (2 * (2 * |Real.log c| + 1) / δ) (2 * Real.pi + 1)))) with hMdef
  have hM1 : 2 * R / ρ0 ≤ M := le_max_left _ _
  have hM2 : R / (σc - δ') ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : R / (1 - σc - δ') ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM4 : 2 * (2 * |Real.log c| + 1) / δ ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hM5 : 2 * Real.pi + 1 ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hKpos : (0 : ℝ) < K := hK0
  have hSpos : ∀ n ∈ Finset.Ico 1 N, 0 < n := fun n hn => (Finset.mem_Ico.mp hn).1
  filter_upwards [hGd, hμ δ' hδ'0, hY ε' hε'0, hN₁, hN₀ N hNN₀,
    dpoly_large (Finset.Ico 1 N) hSpos (fun n => a n * (n : ℂ) ^ (-(σc : ℂ))) hKpos,
    hℓ.eventually_ge_atTop M, eventually_ge_atTop (4 / ε₀ ^ 2), eventually_gt_atTop 0]
    with T hGdT hμT hYT hHT hacT hlgT hLT hT4 hT0
  set L := ℓ T with hLdef
  have hL : 0 < L := by linarith
  have hLR : R / L ≤ ρ0 / 2 := by
    rw [div_le_iff₀ hL]
    rw [div_le_iff₀ hρ00] at hM1
    have := mul_le_mul_of_nonneg_right hLT hρ00.le
    have e : ρ0 / 2 * L = L * ρ0 / 2 := by ring
    rw [e]; linarith
  have hLa : R ≤ L * (σc - δ') := by
    rw [div_le_iff₀ hσa] at hM2
    have := mul_le_mul_of_nonneg_right hLT hσa.le
    linarith
  have hLb : R ≤ L * (1 - (σc + δ')) := by
    rw [div_le_iff₀ hσb] at hM3
    have := mul_le_mul_of_nonneg_right hLT hσb.le
    have e : L * (1 - (σc + δ')) = L * (1 - σc - δ') := by ring
    rw [e]; linarith
  have hLδ : (2 * |Real.log c| + 1) / L ≤ δ / 2 := by
    rw [div_le_iff₀ hL]
    rw [div_le_iff₀ hδ] at hM4
    have := mul_le_mul_of_nonneg_right hLT hδ.le
    have e : δ / 2 * L = L * δ / 2 := by ring
    rw [e]; linarith
  have hLπ : (2 * Real.pi + 1) / L ≤ 1 := by
    rw [div_le_iff₀ hL]; linarith
  set st : ℝ → ℂ := fun t => (σc : ℂ) + t * I with hst
  set B1 := {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧ ε' < ‖Y ((σc : ℂ) + t * I + z)‖}
  set B2 := {t ∈ Icc T (2 * T) | ∃ z : ℂ, ‖z‖ ≤ r ∧
    ε' < ‖H ((σc : ℂ) + t * I + z) - pN a N ((σc : ℂ) + t * I + z)‖}
  set B3 := {t ∈ Icc T (2 * T) |
    ‖dpoly (Finset.Ico 1 N) (fun n => a n * (n : ℂ) ^ (-(σc : ℂ))) t‖ < cac}
  set B4 := {t ∈ Icc T (2 * T) |
    K ≤ ‖dpoly (Finset.Ico 1 N) (fun n => a n * (n : ℂ) ^ (-(σc : ℂ))) t‖}
  have hB1 : ∀ t ∈ Icc T (2 * T), t ∉ B1 → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖Y ((σc : ℂ) + t * I + z)‖ ≤ ε' := by
    intro t ht hn z hz
    by_contra h
    exact hn ⟨ht, z, hz, lt_of_not_ge h⟩
  have hB2 : ∀ t ∈ Icc T (2 * T), t ∉ B2 → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖H ((σc : ℂ) + t * I + z) - pN a N ((σc : ℂ) + t * I + z)‖ ≤ ε' := by
    intro t ht hn z hz
    by_contra h
    exact hn ⟨ht, z, hz, lt_of_not_ge h⟩
  have hB3 : ∀ t ∈ Icc T (2 * T), t ∉ B3 → cac ≤ ‖pN a N ((σc : ℂ) + t * I)‖ := by
    intro t ht hn
    by_contra h
    exact hn ⟨ht, by rw [← pN_eq_dpoly]; exact lt_of_not_ge h⟩
  have hB4 : ∀ t ∈ Icc T (2 * T), t ∉ B4 → ‖pN a N ((σc : ℂ) + t * I)‖ < K := by
    intro t ht hn
    by_contra h
    exact hn ⟨ht, by rw [← pN_eq_dpoly]; exact le_of_not_gt h⟩
  have hstep := localLaw_step (F := F) (G := G) (Y := Y) (H := H) (a := a) (L := L) (T := T)
    (cac := cac) (K := K) (c := c) (κ := κ) (ε' := ε') (δ' := δ') (δ := δ) (ρ0 := ρ0) (N := N)
    (B1 := B1) (B2 := B2) (B3 := B3) (B4 := B4) hσc hr1 hC hF hG hG0 hdec ha hL hGdT hμT
    hB1 hB2 hB3 hB4 hc0 hc1 hcac' hcK hκ0 hκ1 hε'1 hε'c hε'E hρ0r hρ0C hρ0E hρ0N
    (le_refl _) (by linarith) hLR hLa hLb hLδ hLπ
  refine le_trans ?_ hstep
  have hsq : ∑ n ∈ Finset.Ico 1 N, ‖a n * (n : ℂ) ^ (-(σc : ℂ))‖ ^ 2 ≤ Z2 :=
    (Finset.sum_le_sum fun n _ => sq_coef_le ha (by linarith) n).trans
      (hZ2s.sum_le_tsum _ fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hv4 : volume B4 ≤ ENNReal.ofReal (ε₀ / 8 * T) := by
    refine hlgT.trans (ENNReal.ofReal_le_ofReal ?_)
    calc (∑ n ∈ Finset.Ico 1 N, ‖a n * (n : ℂ) ^ (-(σc : ℂ))‖ ^ 2 + 1) * T / K ^ 2
        ≤ (Z2 + 1) * T / K ^ 2 := by gcongr
      _ = (Z2 + 1) / K ^ 2 * T := by ring
      _ ≤ ε₀ / 8 * T := by gcongr
  have hv1 : volume B1 ≤ ENNReal.ofReal (ε₀ / 8 * T) :=
    hYT.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hv2 : volume B2 ≤ ENNReal.ofReal (ε₀ / 8 * T) :=
    hHT.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hv3 : volume B3 ≤ ENNReal.ofReal (ε₀ / 8 * T) := hacT
  have hT2 : 0 ≤ T - 2 - ε₀ * T / 2 := by
    have h2 : 4 ≤ T * ε₀ ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hT4; linarith
    have hsq : ε₀ ^ 2 ≤ 1 / 4 := by
      have : ε₀ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hε₀0.le hε₀h 2
      linarith
    have h5 := mul_le_mul_of_nonneg_left hsq hT0.le
    have h6 := mul_le_mul_of_nonneg_right hε₀h hT0.le
    linarith
  have hvol : ENNReal.ofReal (T - 2 - ε₀ * T / 2) ≤
      volume (Icc (T + 1) (2 * T - 1) \ (B1 ∪ B2 ∪ B3 ∪ B4)) := by
    have hcov : Icc (T + 1) (2 * T - 1) ⊆
        (Icc (T + 1) (2 * T - 1) \ (B1 ∪ B2 ∪ B3 ∪ B4)) ∪ (B1 ∪ B2 ∪ B3 ∪ B4) := by
      intro t ht
      by_cases h : t ∈ B1 ∪ B2 ∪ B3 ∪ B4
      · exact Or.inr h
      · exact Or.inl ⟨ht, h⟩
    have h1 := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    rw [Real.volume_Icc] at h1
    have hU : volume (B1 ∪ B2 ∪ B3 ∪ B4) ≤ ENNReal.ofReal (ε₀ * T / 2) := by
      calc volume (B1 ∪ B2 ∪ B3 ∪ B4)
          ≤ volume B1 + volume B2 + volume B3 + volume B4 := by
            refine (measure_union_le _ _).trans ?_
            gcongr
            refine (measure_union_le _ _).trans ?_
            gcongr
            exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε₀ / 8 * T) + ENNReal.ofReal (ε₀ / 8 * T) +
            ENNReal.ofReal (ε₀ / 8 * T) + ENNReal.ofReal (ε₀ / 8 * T) := by gcongr
        _ = ENNReal.ofReal (ε₀ * T / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have h2 : ENNReal.ofReal (2 * T - 1 - (T + 1)) ≤
        volume (Icc (T + 1) (2 * T - 1) \ (B1 ∪ B2 ∪ B3 ∪ B4)) + ENNReal.ofReal (ε₀ * T / 2) :=
      h1.trans (by gcongr)
    have h3 := tsub_le_iff_right.mpr h2
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h3
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
    linarith
  have hκpos : 0 < 2 * Real.pi + 2 * κ := by positivity
  calc ENNReal.ofReal ((1 - ε) * T * L / (2 * Real.pi))
      ≤ ENNReal.ofReal (L / (2 * Real.pi + 2 * κ) * (T - 2 - ε₀ * T / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have h2 : 4 ≤ T * ε₀ ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at hT4; linarith
        have hA : (1 - ε₀) * T * (2 * Real.pi + 2 * κ) ≤ (T - 2 - ε₀ * T / 2) * (2 * Real.pi) := by
          have h1 : (1 - ε₀) * T * (2 * Real.pi + 2 * κ) ≤
              (1 - ε₀) * T * (2 * Real.pi + Real.pi * ε₀) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hT0.le)
          have h3 : Real.pi * 4 ≤ Real.pi * (T * ε₀ ^ 2) := mul_le_mul_of_nonneg_left h2 hpi.le
          have e1 : (1 - ε₀) * T * (2 * Real.pi + Real.pi * ε₀) =
              2 * Real.pi * T - Real.pi * ε₀ * T - Real.pi * (T * ε₀ ^ 2) := by ring
          have e2 : (T - 2 - ε₀ * T / 2) * (2 * Real.pi) =
              2 * Real.pi * T - Real.pi * 4 - Real.pi * ε₀ * T := by ring
          linarith
        have hB : (1 - ε) * T * (2 * Real.pi + 2 * κ) ≤ (T - 2 - ε₀ * T / 2) * (2 * Real.pi) := by
          have : (1 - ε) * T * (2 * Real.pi + 2 * κ) ≤ (1 - ε₀) * T * (2 * Real.pi + 2 * κ) := by
            apply mul_le_mul_of_nonneg_right _ hκpos.le
            exact mul_le_mul_of_nonneg_right (by linarith) hT0.le
          linarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hκpos]
        have h4 := mul_le_mul_of_nonneg_left hB hL.le
        calc (1 - ε) * T * L * (2 * Real.pi + 2 * κ) =
            L * ((1 - ε) * T * (2 * Real.pi + 2 * κ)) := by ring
          _ ≤ L * ((T - 2 - ε₀ * T / 2) * (2 * Real.pi)) := h4
          _ = L * (T - 2 - ε₀ * T / 2) * (2 * Real.pi) := by ring
    _ = ENNReal.ofReal (L / (2 * Real.pi + 2 * κ)) * ENNReal.ofReal (T - 2 - ε₀ * T / 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by gcongr

end Selberg.ZeroCount
