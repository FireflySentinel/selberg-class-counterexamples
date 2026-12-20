module

public import Mathlib

@[expose] public section

noncomputable section

open Filter Topology Complex LSeries Set Metric
open scoped Nat

namespace Selberg.Automorphic

theorem nv_logMul_iterate (v : ℕ → ℝ) (k n : ℕ) :
    (LSeries.logMul^[k] fun n => (v n : ℂ)) n = ((Real.log n ^ k * v n : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, ← Complex.natCast_log]
    push_cast
    ring

theorem nv_div_cpow (r x : ℝ) (n : ℕ) :
    (r : ℂ) / (n : ℂ) ^ (x : ℂ) = ((r * (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, div_eq_mul_inv]

theorem nv_term_ofReal (v : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    term (fun n => (v n : ℂ)) x n = ((if n = 0 then 0 else v n * (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn, nv_div_cpow]
    simp only [hn, ↓reduceIte]

theorem nv_LSeries_ofReal (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (x : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ LSeries (fun n => (v n : ℂ)) x = r := by
  refine ⟨∑' n, (if n = 0 then 0 else v n * (n : ℝ) ^ (-x)), tsum_nonneg fun n => ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (hv n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr fun n => nv_term_ofReal v x n

theorem nv_summable_of_taylor {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {F : ℂ → ℂ} {c r t : ℝ}
    (hF : DifferentiableOn ℂ F (ball (c : ℂ) r))
    (hc : abscissaOfAbsConv (fun n => (v n : ℂ)) < c)
    (hder : ∀ k, iteratedDeriv k F c = iteratedDeriv k (LSeries fun n => (v n : ℂ)) c)
    (ht0 : 0 ≤ t) (htr : t < r) :
    LSeriesSummable (fun n => (v n : ℂ)) ((c - t : ℝ) : ℂ) := by
  set w : ℕ → ℂ := fun n => (v n : ℂ)
  have hz : ((c - t : ℝ) : ℂ) ∈ ball (c : ℂ) r := by
    rw [mem_ball, dist_eq, show ((c - t : ℝ) : ℂ) - c = ((-t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
    exact htr
  have H := Complex.hasSum_taylorSeries_on_ball hF hz
  set b : ℕ → ℕ → ℝ := fun k n => if n = 0 then 0 else Real.log n ^ k * v n * (n : ℝ) ^ (-c)
    with hbdef
  have hb0 : ∀ k n, 0 ≤ b k n := by
    intro k n
    simp only [hbdef]
    split_ifs with hn
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k) (hv n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hterm : ∀ k n, term (logMul^[k] w) c n = (b k n : ℂ) := by
    intro k n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hbdef]
    · rw [term_of_ne_zero hn, nv_logMul_iterate, nv_div_cpow]
      simp only [hbdef, hn, ↓reduceIte]
  have hcre : abscissaOfAbsConv w < ((c : ℂ)).re := by simpa using hc
  have hbs : ∀ k, HasSum (b k) (∑' n, b k n) := by
    intro k
    have hs : LSeriesSummable (logMul^[k] w) c :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissaOfAbsConv_logPowMul.symm ▸ hcre)
    have hs' : Summable fun n => (b k n : ℂ) := by
      have he : term (logMul^[k] w) c = fun n => (b k n : ℂ) := funext (hterm k)
      rw [LSeriesSummable, he] at hs
      exact hs
    exact (Complex.summable_ofReal.mp hs').hasSum
  have hL : ∀ k, LSeries (logMul^[k] w) c = ((∑' n, b k n : ℝ) : ℂ) := by
    intro k
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr fun n => hterm k n
  have hT : HasSum (fun k : ℕ => ((k ! : ℝ)⁻¹ * t ^ k * ∑' n, b k n : ℝ)) (F ((c - t : ℝ) : ℂ)).re := by
    have H' : HasSum (fun k : ℕ => (((k ! : ℝ)⁻¹ * t ^ k * ∑' n, b k n : ℝ) : ℂ))
        (F ((c - t : ℝ) : ℂ)) := by
      convert H using 1
      funext k
      rw [hder k, LSeries_iteratedDeriv k hcre, hL k,
        show ((c - t : ℝ) : ℂ) - c = -(t : ℂ) by push_cast; ring, smul_eq_mul, smul_eq_mul,
        ← mul_assoc ((-(t : ℂ)) ^ k), ← mul_pow, neg_mul_neg, mul_one]
      push_cast
      ring
    have := Complex.hasSum_re H'
    simp only [Complex.ofReal_re] at this
    exact this
  set a : ℕ → ℝ := fun n => if n = 0 then 0 else v n * (n : ℝ) ^ (-(c - t)) with hadef
  have ha0 : ∀ n, 0 ≤ a n := by
    intro n
    simp only [hadef]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hv n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have haexp : ∀ n, HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * t ^ k * b k n) (a n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hadef, hbdef]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have he := (NormedSpace.expSeries_div_hasSum_exp (t * Real.log n)).mul_left
        (v n * (n : ℝ) ^ (-c))
      rw [← Real.exp_eq_exp_ℝ] at he
      have hval : v n * (n : ℝ) ^ (-c) * Real.exp (t * Real.log n) = a n := by
        simp only [hadef, hn, ↓reduceIte]
        rw [show -(c - t) = -c + t by ring, Real.rpow_add hn', Real.rpow_def_of_pos hn' t,
          mul_comm (Real.log n) t]
        ring
      rw [hval] at he
      convert he using 1
      funext k
      simp only [hbdef, hn, ↓reduceIte]
      rw [mul_pow, div_eq_mul_inv]
      ring
  have hfin : ∀ u : Finset ℕ, ∑ n ∈ u, a n ≤ (F ((c - t : ℝ) : ℂ)).re := by
    intro u
    have hsum := hasSum_sum (s := u) fun n _ => haexp n
    refine hasSum_le (fun k => ?_) hsum hT
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((hbs k).summable.sum_le_tsum u fun n _ => hb0 k n)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht0 k))
  have hsa : Summable a := summable_of_sum_le ha0 hfin
  have : term w ((c - t : ℝ) : ℂ) = fun n => (a n : ℂ) := by
    funext n
    rw [nv_term_ofReal]
  rw [LSeriesSummable, this]
  exact Complex.summable_ofReal.mpr hsa

theorem nv_frequently_real {P : ℂ → Prop} {x₀ : ℝ} (h : ∀ᶠ x : ℝ in 𝓝 x₀, P x) :
    ∃ᶠ s in 𝓝[≠] (x₀ : ℂ), P s := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h' => hx (Complex.ofReal_injective h')
  exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

theorem nv_landau {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {D : ℂ → ℂ} {y a b : ℝ} (hya : y ≤ a)
    (hab : a < b) (hD : ∀ x : ℝ, y ≤ x → x ≤ b → AnalyticAt ℂ D x)
    (hsum : ∀ x : ℝ, a < x → x < b → LSeriesSummable (fun n => (v n : ℂ)) x)
    (heq : ∀ x : ℝ, a < x → x < b → D x = exp (LSeries (fun n => (v n : ℂ)) x)) :
    LSeriesSummable (fun n => (v n : ℂ)) y := by
  set w : ℕ → ℂ := fun n => (v n : ℂ) with hw
  set m : ℝ := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have habs : abscissaOfAbsConv w ≤ a := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    rcases lt_or_ge x m with hxm | hxm
    · exact hsum x hx (hxm.trans hmb)
    · exact (hsum m ham hmb).of_re_le_re (by simpa using hxm)
  by_contra hns
  have hy : ¬ abscissaOfAbsConv w < y := fun h =>
    hns (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h))
  replace hy := not_lt.mp hy
  have htop : abscissaOfAbsConv w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) habs
  have hbot : abscissaOfAbsConv w ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot y) hy
  set a₀ : ℝ := (abscissaOfAbsConv w).toReal with ha₀def
  have ha₀ : abscissaOfAbsConv w = a₀ := (EReal.coe_toReal htop hbot).symm
  have hya₀ : y ≤ a₀ := by
    have := hy
    rw [ha₀] at this
    exact_mod_cast this
  have ha₀a : a₀ ≤ a := by
    have := habs
    rw [ha₀] at this
    exact_mod_cast this
  set K : Set ℂ := Complex.ofRealCLM '' Icc y m with hK
  have hKc : IsCompact K := (isCompact_Icc).image Complex.ofRealCLM.continuous
  have hKU : K ⊆ {s | AnalyticAt ℂ D s} := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Complex.ofRealCLM_apply]
    exact hD x hx.1 (hx.2.trans hmb.le)
  obtain ⟨δ, hδ, hTU⟩ := hKc.exists_thickening_subset_open (isOpen_analyticAt ℂ D) hKU
  set T : Set ℂ := thickening δ K with hT
  have hTo : IsOpen T := isOpen_thickening
  have hTconv : Convex ℝ T :=
    ((convex_Icc y m).linear_image (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ)).thickening δ
  have hmemT : ∀ x : ℝ, y ≤ x → x ≤ m → (x : ℂ) ∈ T := by
    intro x hx1 hx2
    exact self_subset_thickening hδ K ⟨x, ⟨hx1, hx2⟩, Complex.ofRealCLM_apply x⟩
  set G : ℂ → ℂ := LSeries w with hG
  have hGan : AnalyticOnNhd ℂ G {s | (a₀ : EReal) < s.re} := by
    have := LSeries_analyticOnNhd w
    rwa [ha₀] at this
  set W : Set ℂ := T ∩ {s | a₀ < s.re} with hWdef
  have hWconn : IsPreconnected W := (hTconv.inter (convex_halfSpace_re_gt a₀)).isPreconnected
  have hDW : AnalyticOnNhd ℂ D W := fun s hs => hTU hs.1
  have hEW : AnalyticOnNhd ℂ (fun s => exp (G s)) W := fun s hs =>
    (hGan s (by simpa using hs.2)).cexp
  set z₀ : ℝ := (a + m) / 2 with hz₀
  have hz₀W : (z₀ : ℂ) ∈ W := by
    refine ⟨hmemT z₀ (by rw [hz₀]; linarith) (by rw [hz₀]; linarith), ?_⟩
    show a₀ < ((z₀ : ℝ) : ℂ).re
    rw [Complex.ofReal_re, hz₀]
    linarith
  have hfreq : ∃ᶠ s in 𝓝[≠] (z₀ : ℂ), D s = exp (G s) := by
    refine nv_frequently_real ?_
    filter_upwards [Ioo_mem_nhds (show a < z₀ by rw [hz₀]; linarith)
      (show z₀ < b by rw [hz₀]; linarith)] with x hx
    exact heq x hx.1 hx.2
  have hDE : EqOn D (fun s => exp (G s)) W :=
    hDW.eqOn_of_preconnected_of_frequently_eq hEW hWconn hz₀W hfreq
  have hreal : ∀ x : ℝ, a₀ < x → x ≤ m →
      ∃ r : ℝ, 0 ≤ r ∧ G x = r ∧ D x = ((Real.exp r : ℝ) : ℂ) := by
    intro x hx1 hx2
    obtain ⟨r, hr0, hr⟩ := nv_LSeries_ofReal v hv x
    refine ⟨r, hr0, hr, ?_⟩
    rw [hDE ⟨hmemT x (hya₀.trans hx1.le) hx2, by simpa using hx1⟩]
    show exp (G x) = _
    rw [show G x = (r : ℂ) from hr, Complex.ofReal_exp]
  have hDa₀ : D a₀ ∈ slitPlane := by
    have hcont : Tendsto (fun x : ℝ => D x) (𝓝[>] a₀) (𝓝 (D a₀)) :=
      (((hD a₀ hya₀ (ha₀a.trans hab.le)).continuousAt.tendsto.comp
        (Complex.continuous_ofReal.tendsto a₀))).mono_left nhdsWithin_le_nhds
    have hC : IsClosed {z : ℂ | 1 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have hmem : D a₀ ∈ {z : ℂ | 1 ≤ z.re} := by
      refine hC.mem_of_tendsto hcont ?_
      filter_upwards [Ioc_mem_nhdsGT (show a₀ < m by linarith)] with x hx
      obtain ⟨r, hr0, -, hr⟩ := hreal x hx.1 hx.2
      show 1 ≤ (D x).re
      rw [hr, Complex.ofReal_re]
      exact Real.one_le_exp hr0
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le one_pos hmem))
  have hO : IsOpen (T ∩ D ⁻¹' slitPlane) :=
    ContinuousOn.isOpen_inter_preimage (fun s hs => (hTU hs).continuousAt.continuousWithinAt)
      hTo Complex.isOpen_slitPlane
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hO (a₀ : ℂ)
    ⟨hmemT a₀ hya₀ (ha₀a.trans ham.le), hDa₀⟩
  set F : ℂ → ℂ := fun s => log (D s) with hF
  have hFan : AnalyticOnNhd ℂ F (ball (a₀ : ℂ) ρ) := fun s hs =>
    (hTU (hρO hs).1).clog (hρO hs).2
  set V : Set ℂ := ball (a₀ : ℂ) ρ ∩ {s | a₀ < s.re} with hVdef
  have hVconn : IsPreconnected V :=
    ((convex_ball (a₀ : ℂ) ρ).inter (convex_halfSpace_re_gt a₀)).isPreconnected
  set ε : ℝ := min ρ (m - a₀) with hε
  have hεpos : 0 < ε := lt_min hρ (by linarith)
  have hFG : EqOn F G V := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (f := F) (g := G)
      (fun s hs => hFan s hs.1) (fun s hs => hGan s (by simpa using hs.2)) hVconn
      (z₀ := ((a₀ + ε / 2 : ℝ) : ℂ)) ?_ ?_
    · refine ⟨?_, show a₀ < ((a₀ + ε / 2 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; linarith⟩
      rw [mem_ball, dist_eq, show ((a₀ + ε / 2 : ℝ) : ℂ) - a₀ = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith [min_le_left ρ (m - a₀)]
    · refine nv_frequently_real ?_
      filter_upwards [Ioo_mem_nhds (show a₀ < a₀ + ε / 2 by linarith)
        (show a₀ + ε / 2 < a₀ + ε by linarith)] with x hx
      obtain ⟨r, -, hr, hDx⟩ := hreal x hx.1 (by linarith [min_le_right ρ (m - a₀), hx.2])
      simp only [hF, hDx, hr]
      rw [← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]
  set c : ℝ := a₀ + ρ / 4 with hc
  have hball : ball (c : ℂ) (ρ / 2) ⊆ ball (a₀ : ℂ) ρ := by
    intro s hs
    rw [mem_ball] at hs ⊢
    have hca : dist (c : ℂ) (a₀ : ℂ) = ρ / 4 := by
      rw [dist_eq, show (c : ℂ) - a₀ = ((ρ / 4 : ℝ) : ℂ) by rw [hc]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith [dist_triangle s (c : ℂ) (a₀ : ℂ)]
  have hFd : DifferentiableOn ℂ F (ball (c : ℂ) (ρ / 2)) := fun s hs =>
    (hFan s (hball hs)).differentiableAt.differentiableWithinAt
  have hnear : F =ᶠ[𝓝 (c : ℂ)] G := by
    filter_upwards [ball_mem_nhds (c : ℂ) (show 0 < ρ / 4 by linarith)] with s hs
    refine hFG ⟨hball (ball_subset_ball (by linarith) hs), ?_⟩
    rw [mem_ball, dist_eq] at hs
    have hre := Complex.abs_re_le_norm (s - c)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    show a₀ < s.re
    have := (abs_lt.mp (hre.trans_lt hs)).1
    rw [hc] at this
    linarith
  have hcabs : abscissaOfAbsConv w < c := by
    rw [ha₀]
    exact_mod_cast (show a₀ < c by rw [hc]; linarith)
  have hsm := nv_summable_of_taylor hv hFd hcabs (fun k => hnear.iteratedDeriv_eq k)
    (show (0 : ℝ) ≤ 3 * ρ / 8 by linarith) (show 3 * ρ / 8 < ρ / 2 by linarith)
  have hle := hsm.abscissaOfAbsConv_le
  rw [ha₀] at hle
  have : a₀ ≤ c - 3 * ρ / 8 := by
    have := hle
    simp only [Complex.ofReal_re] at this
    exact_mod_cast this
  rw [hc] at this
  linarith

end Selberg.Automorphic
