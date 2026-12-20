module

public import SelbergOrthogonality.ZeroCount.WBounds

@[expose] public section

noncomputable section

open Complex Filter Topology Set Complex.Hadamard

namespace Selberg.ZeroCount

theorem countable_index (Λ : ℂ → ℂ) : Countable (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)) := by
  have h : (Set.univ : Set (divisorZeroIndex₀ Λ (Set.univ : Set ℂ))) =
      ⋃ n : ℕ, {p | ‖divisorZeroIndex₀_val p‖ ≤ n} := by
    ext p
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact exists_nat_ge _
  have hc : (Set.univ : Set (divisorZeroIndex₀ Λ (Set.univ : Set ℂ))).Countable := by
    rw [h]
    exact Set.countable_iUnion fun n =>
      (divisorZeroIndex₀_norm_le_finite (f := Λ) (n : ℝ) (subset_univ _)).countable
  exact Set.countable_univ_iff.mp hc

def kerX (X : ℝ) (ρ : ℂ) (t : ℝ) : ℝ := (X - ρ.re) / ((X - ρ.re) ^ 2 + (t - ρ.im) ^ 2)

theorem ker_finset_le {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) :
    ∃ b : ℝ, ∀ X : ℝ, 1 < X → ∀ t : ℝ,
      ∀ G : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)),
        ∑ p ∈ G, kerX X (divisorZeroIndex₀_val p) t ≤
          (logDeriv Λ ((X : ℂ) + t * I)).re - b := by
  obtain ⟨hsum0, b, hb⟩ := hadamard_re_logDeriv hΛ hnot hgrowth
  have hβ : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ (divisorZeroIndex₀_val p).re ∧ (divisorZeroIndex₀_val p).re ≤ 1 :=
    fun p => hzr _ (val_isZero hΛ p)
  have hsr : Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      (1 / divisorZeroIndex₀_val p).re) := by
    refine Summable.of_norm_bounded hsum0 (fun p => ?_)
    obtain ⟨h1, h2⟩ := hβ p
    rw [one_div, inv_re, Real.norm_eq_abs, normSq_eq_norm_sq, inv_pow,
      abs_of_nonneg (div_nonneg h1 (by positivity)), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) h2
  refine ⟨b + ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), (1 / divisorZeroIndex₀_val p).re,
    fun X hX t G => ?_⟩
  have hre : ((X : ℂ) + t * I).re = X := by simp
  have him : ((X : ℂ) + t * I).im = t := by simp
  have hΛs : Λ ((X : ℂ) + t * I) ≠ 0 := by
    intro h
    have := (hzr _ h).2
    rw [hre] at this
    linarith
  have hs0 : ((X : ℂ) + t * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre, Complex.zero_re] at this
    linarith
  obtain ⟨hsm, heq⟩ := hb _ hΛs hs0
  have hcongr : (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      (1 / ((X : ℂ) + t * I - divisorZeroIndex₀_val p)).re) =
      fun p => kerX X (divisorZeroIndex₀_val p) t := by
    funext p
    rw [re_one_div_sub, hre, him]
    rfl
  have hsm1 : Summable (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      (1 / ((X : ℂ) + t * I - divisorZeroIndex₀_val p)).re) := by
    refine ((hsm.mapL Complex.reCLM).sub hsr).congr (fun p => ?_)
    simp only [Complex.reCLM_apply, Complex.add_re]
    ring
  have hsplit : (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      (1 / ((X : ℂ) + t * I - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p).re) =
      fun p => (1 / ((X : ℂ) + t * I - divisorZeroIndex₀_val p)).re +
        (1 / divisorZeroIndex₀_val p).re := by
    funext p
    exact Complex.add_re _ _
  have hmz : 0 ≤ ((analyticOrderNatAt Λ 0 : ℂ) / ((X : ℂ) + t * I)).re := by
    rw [Complex.div_re, hre, him]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (Complex.normSq_nonneg _)
  have hnn : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ kerX X (divisorZeroIndex₀_val p) t := by
    intro p
    exact div_nonneg (by linarith [(hβ p).2]) (by positivity)
  have htot : (logDeriv Λ ((X : ℂ) + t * I)).re -
      (b + ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), (1 / divisorZeroIndex₀_val p).re) =
      ((analyticOrderNatAt Λ 0 : ℂ) / ((X : ℂ) + t * I)).re +
        ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), kerX X (divisorZeroIndex₀_val p) t := by
    rw [heq, Complex.re_tsum hsm, hsplit, hsm1.tsum_add hsr, hcongr]
    ring
  have hle := (hcongr ▸ hsm1 : Summable fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
    kerX X (divisorZeroIndex₀_val p) t).sum_le_tsum G (fun p _ => hnn p)
  linarith

theorem half_ne_of_crit {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ)
    (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0) (p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ)) :
    (divisorZeroIndex₀_val p).re ≠ 1 / 2 := by
  intro h
  apply hcrit (divisorZeroIndex₀_val p).im
  have : (1 / 2 : ℂ) + ((divisorZeroIndex₀_val p).im : ℂ) * I = divisorZeroIndex₀_val p := by
    apply Complex.ext <;> simp [h]
  rw [this]
  exact val_isZero hΛ p

theorem wfun_hasSum_integral {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0)
    {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') :
    HasSum (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        ∫ t in T..T', wfun (divisorZeroIndex₀_val p) t)
      (∫ t in T..T', ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
        wfun (divisorZeroIndex₀_val p) t) := by
  have := countable_index Λ
  obtain ⟨hsum0, -⟩ := hadamard_re_logDeriv hΛ hnot hgrowth
  have hβ : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ (divisorZeroIndex₀_val p).re ∧ (divisorZeroIndex₀_val p).re ≤ 1 :=
    fun p => hzr _ (val_isZero hΛ p)
  let f : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) → C(ℝ, ℝ) := fun p =>
    ⟨wfun (divisorZeroIndex₀_val p),
      wfun_continuous (hβ p).1 (hβ p).2 (half_ne_of_crit hΛ hcrit p)⟩
  have key := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := T) (b := T') (f := f) ?_
  · simpa [f] using key
  refine Summable.of_norm_bounded_eventually
    (g := fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      16 * ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) (hsum0.mul_left 16) ?_
  have hfin := divisorZeroIndex₀_norm_le_finite (f := Λ) (4 * T' + 2) (subset_univ _)
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_le] at hp
  rw [norm_norm]
  set ρ := divisorZeroIndex₀_val p with hρ
  have hρ0 : 0 < ‖ρ‖ := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  have hx : (x : ℝ) ∈ Icc T T' := by
    have := x.2
    rwa [← uIcc_of_le hTT]
  simp only [ContinuousMap.restrict_apply, f, ContinuousMap.coe_mk]
  rw [Real.norm_eq_abs, abs_of_nonneg (wfun_nonneg (hβ p).1 (hβ p).2 _)]
  have hn := Complex.norm_le_abs_re_add_abs_im ρ
  rw [abs_of_nonneg (hβ p).1] at hn
  have hγ : ‖ρ‖ - 1 ≤ |ρ.im| := by linarith [(hβ p).2]
  have hdist : ‖ρ‖ / 2 ≤ |(x : ℝ) - ρ.im| := by
    have h1 : |ρ.im| - |(x : ℝ)| ≤ |(x : ℝ) - ρ.im| := by
      have := abs_sub_abs_le_abs_sub ρ.im (x : ℝ)
      rwa [abs_sub_comm] at this
    have h2 : |(x : ℝ)| ≤ T' := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    linarith
  have hne : (x : ℝ) ≠ ρ.im := by
    intro h
    rw [h, sub_self, abs_zero] at hdist
    linarith
  refine (wfun_le_sq (hβ p).1 (hβ p).2 hne).trans ?_
  have hsq : (‖ρ‖ / 2) ^ 2 ≤ ((x : ℝ) - ρ.im) ^ 2 := by
    rw [← sq_abs ((x : ℝ) - ρ.im)]
    exact pow_le_pow_left₀ (by positivity) hdist 2
  have hpos : 0 < (‖ρ‖ / 2) ^ 2 := by positivity
  calc 4 / ((x : ℝ) - ρ.im) ^ 2 ≤ 4 / (‖ρ‖ / 2) ^ 2 := div_le_div_of_nonneg_left (by norm_num) hpos hsq
    _ = 16 * ‖ρ‖⁻¹ ^ 2 := by field_simp; ring

theorem far_sum_le {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0) :
    ∃ b : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ T T' : ℝ, T ≤ T' →
      ∀ G : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)),
        (∀ p ∈ G, ∀ t ∈ Icc T T', X ≤ |t - (divisorZeroIndex₀_val p).im|) →
        ∑ p ∈ G, ∫ t in T..T', wfun (divisorZeroIndex₀_val p) t ≤
          8 / (X - 1) * ∫ t in T..T', ((logDeriv Λ ((X : ℂ) + t * I)).re - b) := by
  obtain ⟨b, hb⟩ := ker_finset_le hΛ hnot hgrowth hzr
  refine ⟨b, fun X hX T T' hTT G hG => ?_⟩
  have hβ : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ (divisorZeroIndex₀_val p).re ∧ (divisorZeroIndex₀_val p).re ≤ 1 :=
    fun p => hzr _ (val_isZero hΛ p)
  have hwc : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      Continuous (wfun (divisorZeroIndex₀_val p)) :=
    fun p => wfun_continuous (hβ p).1 (hβ p).2 (half_ne_of_crit hΛ hcrit p)
  have hne : ∀ t : ℝ, Λ ((X : ℂ) + t * I) ≠ 0 := by
    intro t h
    have := (hzr _ h).2
    simp at this
    linarith
  have hlc := continuous_re_logDeriv_line hΛ X hne
  rw [← intervalIntegral.integral_finsetSum (fun p _ => (hwc p).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hTT
    ((continuous_finsetSum G fun p _ => hwc p).intervalIntegrable _ _)
    (((hlc.sub continuous_const).const_smul (8 / (X - 1))).intervalIntegrable _ _) ?_
  intro t ht
  have hX1 : 0 < X - 1 := by linarith
  calc ∑ p ∈ G, wfun (divisorZeroIndex₀_val p) t
      ≤ ∑ p ∈ G, 8 / (X - 1) * kerX X (divisorZeroIndex₀_val p) t :=
        Finset.sum_le_sum fun p hp => wfun_le_far (hβ p).1 (hβ p).2 hX (hG p hp t ht)
    _ = 8 / (X - 1) * ∑ p ∈ G, kerX X (divisorZeroIndex₀_val p) t := by rw [Finset.mul_sum]
    _ ≤ 8 / (X - 1) * ((logDeriv Λ ((X : ℂ) + t * I)).re - b) :=
        mul_le_mul_of_nonneg_left (hb X (by linarith) t G) (by positivity)

end Selberg.ZeroCount
