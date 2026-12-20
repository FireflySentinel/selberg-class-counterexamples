module

public import SelbergOrthogonality.RadialEuler.Weight
public import SelbergOrthogonality.RadialEuler.PrimeBound.Decay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

open Finset

namespace Selberg.RadialEuler

open PrimeBound in
theorem primebound_atoms {cW ϑ : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) {η₁ : ℝ}
    (hη₁ : 0 < η₁) :
    ∃ C P₀ : ℝ, ∀ (P lo hi : ℝ) (p : ℕ) (A : ℝ → ℝ) (K m : ℝ) (c : ℕ → ℝ),
      P₀ ≤ P → P ≤ lo → lo < hi → hi ≤ 2 * P → P ^ η₁ ≤ hi - lo →
      p.Prime → P ≤ p → (p : ℝ) ≤ 2 * P →
      (∀ x, |A x| ≤ K * Real.log P / (hi - lo)) →
      (∀ n, |c n| ≤ m * wMult cW ϑ n) →
      |∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, A n * c n| ≤ C * K * m * wDecay cW ϑ p := by
  obtain ⟨C₀, P₁, h₀⟩ := weight_sum hcW hϑ0 hϑ1 hη₁
  have hw2 := wDecay_pos cW ϑ 2
  refine ⟨|C₀| / wDecay cW ϑ 2, max P₁ 2,
    fun P lo hi p A K m c hP hPlo hlohi hhi hlen hp hPp hp2 hA hc => ?_⟩
  have hP2 : 2 ≤ P := le_trans (le_max_right _ _) hP
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlen0 : 0 < hi - lo := by linarith
  have hK : 0 ≤ K := by
    by_contra hneg
    have h1 : K * Real.log P / (hi - lo) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hlogP) hlen0
    linarith [(abs_nonneg (A 0)).trans (hA 0)]
  have hm : 0 ≤ m := by
    have h1 := (abs_nonneg (c 1)).trans (hc 1)
    have h2 : wMult cW ϑ 1 = 1 := by simp [wMult]
    rwa [h2, mul_one] at h1
  have hsum := h₀ P lo hi (le_trans (le_max_left _ _) hP) hPlo hlohi.le hhi hlen
  have hsum' : ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, wMult cW ϑ n ≤
      |C₀| * (hi - lo) * wDecay cW ϑ P / Real.log P := by
    refine hsum.trans (div_le_div_of_nonneg_right ?_ hlogP.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hlen0.le)
      (wDecay_pos _ _ _).le
  have hwP : wDecay cW ϑ 2 * wDecay cW ϑ P ≤ wDecay cW ϑ p := by
    calc wDecay cW ϑ 2 * wDecay cW ϑ P ≤ wDecay cW ϑ (2 * P) :=
          wDecay_mul hcW hϑ0 hϑ1 (by norm_num) (by linarith)
      _ ≤ wDecay cW ϑ p := wDecay_anti hcW hϑ0 (by linarith) hp2
  have hB : 0 ≤ K * Real.log P / (hi - lo) := div_nonneg (mul_nonneg hK hlogP.le) hlen0.le
  calc |∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, A n * c n| ≤ ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, |A n * c n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, K * Real.log P / (hi - lo) * (m * wMult cW ϑ n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hA n) (hc n) (abs_nonneg _) hB
    _ = K * Real.log P / (hi - lo) * m * ∑ n ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, wMult cW ϑ n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ K * Real.log P / (hi - lo) * m * (|C₀| * (hi - lo) * wDecay cW ϑ P / Real.log P) :=
        mul_le_mul_of_nonneg_left hsum' (mul_nonneg hB hm)
    _ = |C₀| * K * m * wDecay cW ϑ P := by
        field_simp
    _ ≤ |C₀| * K * m * (wDecay cW ϑ p / wDecay cW ϑ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (abs_nonneg _) hK) hm)
        rw [le_div_iff₀ hw2]
        linarith
    _ = |C₀| / wDecay cW ϑ 2 * K * m * wDecay cW ϑ p := by ring

open PrimeBound in
theorem primebound_density {cW ϑ d ξ ε : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hd : 0 < d) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ C Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∀ (P lo hi : ℝ) (p : ℕ) (A : ℝ → ℝ) (K M : ℝ) (f : ℝ → ℝ),
      Real.sqrt Q ≤ P → 0 ≤ lo → lo < hi → hi ≤ 2 * P → (P ≤ Q ∨ P ≤ lo) →
      p.Prime → P / 2 ≤ p → (p : ℝ) ≤ 2 * P →
      (∀ x, |A x| ≤ K * Real.log P / (hi - lo)) →
      (∀ t, 0 ≤ t → (1 + t) ^ ξ * |f t| ≤ M) →
      |∫ x in lo..hi, A x * f ((x / Q) ^ (1 / d))| ≤ C * K * M * Q ^ ε * wDecay cW ϑ p := by
  obtain ⟨C₁, hC₁, h₁⟩ := log_le_wDecay_of_le (L := 1) hcW hϑ0 hϑ1 hε le_rfl
  obtain ⟨C₂, hC₂, h₂⟩ := log_le_rpow_mul_wDecay hcW hϑ0 hϑ1 hε
  obtain ⟨C₃, hC₃, h₃⟩ := log_le_rpow_mul_wDecay (ε := ξ / d) hcW hϑ0 hϑ1 (by positivity)
  have hw2 := wDecay_pos cW ϑ 2
  refine ⟨C₁ + C₂ * C₃ / wDecay cW ϑ 2, 4,
    fun Q hQ P lo hi p A K M f hPQ hlo hlohi hhi hcase hp hPp hp2 hA hf => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hsQ : 2 ≤ Real.sqrt Q := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hQ
  have hP2 : 2 ≤ P := hsQ.trans hPQ
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlen0 : 0 < hi - lo := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hK : 0 ≤ K := by
    by_contra hneg
    have h1 : K * Real.log P / (hi - lo) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hlogP) hlen0
    linarith [(abs_nonneg (A 0)).trans (hA 0)]
  have hM : 0 ≤ M := by
    have h1 := hf 0 le_rfl
    rw [add_zero, Real.one_rpow, one_mul] at h1
    exact (abs_nonneg _).trans h1
  have hfM : ∀ t, 0 ≤ t → |f t| ≤ M := by
    intro t ht
    have h1 : 1 ≤ (1 + t) ^ ξ := Real.one_le_rpow (by linarith) hξ.le
    have h2 := hf t ht
    nlinarith [abs_nonneg (f t)]
  have hQε : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 _
  have hwp := wDecay_pos cW ϑ p
  have hC : 0 ≤ C₂ * C₃ / wDecay cW ϑ 2 := by positivity
  have core : ∀ x ∈ Set.Ioc lo hi,
      Real.log P * |f ((x / Q) ^ (1 / d))| ≤
        (C₁ + C₂ * C₃ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
    intro x hx
    have ht0 : 0 ≤ (x / Q) ^ (1 / d) := Real.rpow_nonneg (div_nonneg (by linarith [hx.1]) hQ0.le) _
    rcases le_or_gt P Q with hPQ' | hPQ'
    · have h1 := h₁ Q P p (by linarith) (by linarith) (by linarith) hp1 hp2
      calc Real.log P * |f ((x / Q) ^ (1 / d))| ≤ (C₁ * Q ^ ε * wDecay cW ϑ p) * M :=
            mul_le_mul h1 (hfM _ ht0) (abs_nonneg _) (by positivity)
        _ ≤ (C₁ + C₂ * C₃ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
            have : C₁ * M * Q ^ ε * wDecay cW ϑ p ≤
                (C₁ + C₂ * C₃ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
              gcongr
              linarith
            linarith
    · have hPlo : P ≤ lo := hcase.resolve_left (not_le.2 hPQ')
      have hxP : P < x := lt_of_le_of_lt hPlo hx.1
      set u := P / Q with hu
      have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hQ0]; linarith
      have hPu : P = Q * u := by rw [hu, mul_div_cancel₀ _ hQ0.ne']
      have hlogQ := Real.log_nonneg (show (1 : ℝ) ≤ Q by linarith)
      have hlogu := Real.log_nonneg hu1
      have hlogsplit : Real.log P ≤ (1 + Real.log Q) * (1 + Real.log u) := by
        rw [hPu, Real.log_mul hQ0.ne' (by linarith)]
        nlinarith
      set t := (x / Q) ^ (1 / d) with ht
      have hut : u ^ (ξ / d) ≤ (1 + t) ^ ξ := by
        have h1 : u ^ (1 / d) ≤ t := by
          rw [ht]
          refine Real.rpow_le_rpow (by linarith) ?_ (by positivity)
          rw [hu]
          exact div_le_div_of_nonneg_right hxP.le hQ0.le
        have h2 : u ^ (ξ / d) = (u ^ (1 / d)) ^ ξ := by
          rw [← Real.rpow_mul (by linarith)]
          ring_nf
        rw [h2]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hξ.le
      have hwQu : wDecay cW ϑ Q * wDecay cW ϑ u ≤ wDecay cW ϑ p / wDecay cW ϑ 2 := by
        rw [le_div_iff₀ hw2]
        calc wDecay cW ϑ Q * wDecay cW ϑ u * wDecay cW ϑ 2 ≤ wDecay cW ϑ P * wDecay cW ϑ 2 := by
              rw [hPu]
              exact mul_le_mul_of_nonneg_right (wDecay_mul hcW hϑ0 hϑ1 (by linarith) hu1)
                hw2.le
          _ = wDecay cW ϑ 2 * wDecay cW ϑ P := mul_comm _ _
          _ ≤ wDecay cW ϑ (2 * P) := wDecay_mul hcW hϑ0 hϑ1 (by norm_num) (by linarith)
          _ ≤ wDecay cW ϑ p := wDecay_anti hcW hϑ0 hp1 hp2
      have hQ1 := h₂ Q (by linarith)
      have hu2 := h₃ u hu1
      have hft := hf t (by rw [ht]; exact ht0)
      have hwQ := wDecay_pos cW ϑ Q
      have hwu := wDecay_pos cW ϑ u
      have huξ : 0 ≤ u ^ (ξ / d) := by positivity
      calc Real.log P * |f t| ≤ ((1 + Real.log Q) * (1 + Real.log u)) * |f t| :=
            mul_le_mul_of_nonneg_right hlogsplit (abs_nonneg _)
        _ ≤ ((C₂ * Q ^ ε * wDecay cW ϑ Q) * (C₃ * u ^ (ξ / d) * wDecay cW ϑ u)) * |f t| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact mul_le_mul hQ1 hu2 (by linarith) (by positivity)
        _ = C₂ * C₃ * Q ^ ε * (wDecay cW ϑ Q * wDecay cW ϑ u) * (u ^ (ξ / d) * |f t|) := by ring
        _ ≤ C₂ * C₃ * Q ^ ε * (wDecay cW ϑ p / wDecay cW ϑ 2) * ((1 + t) ^ ξ * |f t|) := by
            gcongr
        _ ≤ C₂ * C₃ * Q ^ ε * (wDecay cW ϑ p / wDecay cW ϑ 2) * M := by
            gcongr
        _ = C₂ * C₃ / wDecay cW ϑ 2 * M * Q ^ ε * wDecay cW ϑ p := by ring
        _ ≤ (C₁ + C₂ * C₃ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
            gcongr
            linarith
  have hpt : ∀ x ∈ Set.uIoc lo hi, ‖A x * f ((x / Q) ^ (1 / d))‖ ≤
      (C₁ + C₂ * C₃ / wDecay cW ϑ 2) * K * M * Q ^ ε * wDecay cW ϑ p / (hi - lo) := by
    intro x hx
    rw [Set.uIoc_of_le hlohi.le] at hx
    rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ hlen0]
    have h1 := core x hx
    have h2 : |A x| * (hi - lo) ≤ K * Real.log P := by
      have := mul_le_mul_of_nonneg_right (hA x) hlen0.le
      rwa [div_mul_cancel₀ _ hlen0.ne'] at this
    calc |A x| * |f ((x / Q) ^ (1 / d))| * (hi - lo) =
          (|A x| * (hi - lo)) * |f ((x / Q) ^ (1 / d))| := by ring
      _ ≤ (K * Real.log P) * |f ((x / Q) ^ (1 / d))| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = K * (Real.log P * |f ((x / Q) ^ (1 / d))|) := by ring
      _ ≤ K * ((C₁ + C₂ * C₃ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p) :=
          mul_le_mul_of_nonneg_left h1 hK
      _ = _ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_pos hlen0, div_mul_cancel₀ _ hlen0.ne'] at hint
  exact hint

open PrimeBound in
theorem primebound_angular {cW ϑ d ε : ℝ} (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hd : 0 < d) (hε : 0 < ε) :
    ∃ C Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∀ (P lo hi : ℝ) (p : ℕ) (A : ℝ → ℝ) (K M : ℝ) (g : ℝ → ℝ),
      Real.sqrt Q ≤ P → 0 ≤ lo → lo < hi → hi ≤ 2 * P → (P ≤ Q ∨ P ≤ lo) →
      p.Prime → P / 2 ≤ p → (p : ℝ) ≤ 2 * P →
      (∀ x, |A x| ≤ K * Real.log P / (hi - lo)) →
      (∀ r, 0 ≤ r → |g r| ≤ M) →
      (∀ r, 2 ≤ r → |g r| ≤ M * wDecay cW ϑ (r ^ d) / (1 + Real.log r)) →
      |∫ x in lo..hi, A x * g ((x / Q) ^ (1 / d))| ≤ C * K * M * Q ^ ε * wDecay cW ϑ p := by
  have h2d : 1 ≤ (2 : ℝ) ^ d := Real.one_le_rpow (by norm_num) hd.le
  obtain ⟨C₁, hC₁, h₁⟩ := log_le_wDecay_of_le hcW hϑ0 hϑ1 hε h2d
  obtain ⟨C₂, hC₂, h₂⟩ := log_le_rpow_mul_wDecay hcW hϑ0 hϑ1 hε
  have hw2 := wDecay_pos cW ϑ 2
  obtain ⟨D, hD1, hDd⟩ : ∃ D : ℝ, 1 ≤ D ∧ d ≤ D := ⟨max 1 d, le_max_left _ _, le_max_right _ _⟩
  have hD : 0 < D := by linarith
  refine ⟨C₁ + D * C₂ / wDecay cW ϑ 2, 4,
    fun Q hQ P lo hi p A K M g hPQ hlo hlohi hhi hcase hp hPp hp2 hA hg0 hg2 => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hsQ : 2 ≤ Real.sqrt Q := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hQ
  have hP2 : 2 ≤ P := hsQ.trans hPQ
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlen0 : 0 < hi - lo := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hK : 0 ≤ K := by
    by_contra hneg
    have h1 : K * Real.log P / (hi - lo) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hlogP) hlen0
    linarith [(abs_nonneg (A 0)).trans (hA 0)]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg0 0 le_rfl)
  have hQε : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 _
  have hwp := wDecay_pos cW ϑ p
  have hC : 0 ≤ D * C₂ / wDecay cW ϑ 2 := by positivity
  have hsmall : ∀ x : ℝ, P ≤ 2 ^ d * Q → |g ((x / Q) ^ (1 / d))| ≤ M →
      Real.log P * |g ((x / Q) ^ (1 / d))| ≤
        (C₁ + D * C₂ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
    intro x hPL hgx
    have h1 := h₁ Q P p (by linarith) (by linarith) hPL hp1 hp2
    calc Real.log P * |g ((x / Q) ^ (1 / d))| ≤ (C₁ * Q ^ ε * wDecay cW ϑ p) * M :=
          mul_le_mul h1 hgx (abs_nonneg _) (by positivity)
      _ ≤ (C₁ + D * C₂ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
          have : C₁ * M * Q ^ ε * wDecay cW ϑ p ≤
              (C₁ + D * C₂ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
            gcongr
            linarith
          linarith
  have core : ∀ x ∈ Set.Ioc lo hi,
      Real.log P * |g ((x / Q) ^ (1 / d))| ≤
        (C₁ + D * C₂ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
    intro x hx
    have hy0 : 0 ≤ x / Q := div_nonneg (by linarith [hx.1]) hQ0.le
    have ht0 : 0 ≤ (x / Q) ^ (1 / d) := Real.rpow_nonneg hy0 _
    rcases le_or_gt P Q with hPQ' | hPQ'
    · exact hsmall x (by nlinarith) (hg0 _ ht0)
    · have hPlo : P ≤ lo := hcase.resolve_left (not_le.2 hPQ')
      have hxP : P < x := lt_of_le_of_lt hPlo hx.1
      rcases lt_or_ge ((x / Q) ^ (1 / d)) 2 with hr2 | hr2
      · refine hsmall x ?_ (hg0 _ ht0)
        have hrd : ((x / Q) ^ (1 / d)) ^ d = x / Q := by
          rw [← Real.rpow_mul hy0, one_div_mul_cancel hd.ne', Real.rpow_one]
        have h1 : x / Q < 2 ^ d := by
          rw [← hrd]
          exact Real.rpow_lt_rpow ht0 hr2 hd
        have h2 : x < 2 ^ d * Q := by
          rwa [div_lt_iff₀ hQ0] at h1
        linarith
      · set y := x / Q with hy
        clear_value y
        have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hQ0]; linarith
        have hxy : x = Q * y := by rw [hy, mul_div_cancel₀ _ hQ0.ne']
        set r := y ^ (1 / d) with hr
        clear_value r
        have hrd : r ^ d = y := by
          rw [hr, ← Real.rpow_mul hy0, one_div_mul_cancel hd.ne', Real.rpow_one]
        have hlogQ := Real.log_nonneg (show (1 : ℝ) ≤ Q by linarith)
        have hlogy := Real.log_nonneg hy1
        have hlogr : Real.log r = Real.log y / d := by
          rw [hr, Real.log_rpow (by linarith)]
          ring
        have hlr : 0 < 1 + Real.log r := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ r by linarith)
          linarith
        have hlogsplit : Real.log P ≤ (1 + Real.log Q) * (1 + Real.log y) := by
          have h1 : Real.log P ≤ Real.log x := Real.log_le_log (by linarith) hxP.le
          rw [hxy, Real.log_mul hQ0.ne' (by linarith)] at h1
          nlinarith
        have hyr : 1 + Real.log y ≤ D * (1 + Real.log r) := by
          rw [hlogr]
          have h1 : 1 ≤ D / d := by rw [le_div_iff₀ hd]; linarith
          have h2 : D * (1 + Real.log y / d) = D + D / d * Real.log y := by
            field_simp
          rw [h2]
          nlinarith
        have hgr : (1 + Real.log r) * |g r| ≤ M * wDecay cW ϑ y := by
          have h1 := hg2 r hr2
          rw [hrd, le_div_iff₀ hlr] at h1
          linarith
        have hwx : wDecay cW ϑ Q * wDecay cW ϑ y ≤ wDecay cW ϑ p / wDecay cW ϑ 2 := by
          rw [le_div_iff₀ hw2]
          calc wDecay cW ϑ Q * wDecay cW ϑ y * wDecay cW ϑ 2 ≤
                wDecay cW ϑ x * wDecay cW ϑ 2 := by
                rw [hxy]
                exact mul_le_mul_of_nonneg_right
                  (wDecay_mul hcW hϑ0 hϑ1 (by linarith) hy1) hw2.le
            _ = wDecay cW ϑ 2 * wDecay cW ϑ x := mul_comm _ _
            _ ≤ wDecay cW ϑ (2 * x) := wDecay_mul hcW hϑ0 hϑ1 (by norm_num) (by linarith)
            _ ≤ wDecay cW ϑ p := wDecay_anti hcW hϑ0 hp1 (by linarith)
        have hQ1 := h₂ Q (by linarith)
        have hwQ := wDecay_pos cW ϑ Q
        have hwy := wDecay_pos cW ϑ y
        calc Real.log P * |g r| ≤ ((1 + Real.log Q) * (1 + Real.log y)) * |g r| :=
              mul_le_mul_of_nonneg_right hlogsplit (abs_nonneg _)
          _ ≤ ((1 + Real.log Q) * (D * (1 + Real.log r))) * |g r| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact mul_le_mul_of_nonneg_left hyr (by linarith)
          _ = (1 + Real.log Q) * D * ((1 + Real.log r) * |g r|) := by ring
          _ ≤ (1 + Real.log Q) * D * (M * wDecay cW ϑ y) :=
              mul_le_mul_of_nonneg_left hgr (mul_nonneg (by linarith) hD.le)
          _ ≤ (C₂ * Q ^ ε * wDecay cW ϑ Q) * D * (M * wDecay cW ϑ y) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ1 hD.le)
                (mul_nonneg hM hwy.le)
          _ = D * C₂ * M * Q ^ ε * (wDecay cW ϑ Q * wDecay cW ϑ y) := by ring
          _ ≤ D * C₂ * M * Q ^ ε * (wDecay cW ϑ p / wDecay cW ϑ 2) :=
              mul_le_mul_of_nonneg_left hwx
                (mul_nonneg (mul_nonneg (mul_nonneg hD.le hC₂.le) hM) hQε.le)
          _ = D * C₂ / wDecay cW ϑ 2 * M * Q ^ ε * wDecay cW ϑ p := by ring
          _ ≤ (C₁ + D * C₂ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p := by
              have h1 : D * C₂ / wDecay cW ϑ 2 ≤ C₁ + D * C₂ / wDecay cW ϑ 2 :=
                le_add_of_nonneg_left hC₁.le
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 hM) hQε.le) hwp.le
  have hpt : ∀ x ∈ Set.uIoc lo hi, ‖A x * g ((x / Q) ^ (1 / d))‖ ≤
      (C₁ + D * C₂ / wDecay cW ϑ 2) * K * M * Q ^ ε * wDecay cW ϑ p / (hi - lo) := by
    intro x hx
    rw [Set.uIoc_of_le hlohi.le] at hx
    rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ hlen0]
    have h1 := core x hx
    have h2 : |A x| * (hi - lo) ≤ K * Real.log P := by
      have := mul_le_mul_of_nonneg_right (hA x) hlen0.le
      rwa [div_mul_cancel₀ _ hlen0.ne'] at this
    calc |A x| * |g ((x / Q) ^ (1 / d))| * (hi - lo) =
          (|A x| * (hi - lo)) * |g ((x / Q) ^ (1 / d))| := by ring
      _ ≤ (K * Real.log P) * |g ((x / Q) ^ (1 / d))| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = K * (Real.log P * |g ((x / Q) ^ (1 / d))|) := by ring
      _ ≤ K * ((C₁ + D * C₂ / wDecay cW ϑ 2) * M * Q ^ ε * wDecay cW ϑ p) :=
          mul_le_mul_of_nonneg_left h1 hK
      _ = _ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_pos hlen0, div_mul_cancel₀ _ hlen0.ne'] at hint
  exact hint

end Selberg.RadialEuler
