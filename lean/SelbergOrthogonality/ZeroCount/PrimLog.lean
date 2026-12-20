module

public import SelbergOrthogonality.ZeroCount.PrimPoint
public import SelbergOrthogonality.ZeroCount.Law

@[expose] public section

noncomputable section

open Complex Filter Topology Set Complex.Hadamard
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem exists_index {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    {ρ : ℂ} (hρ : Λ ρ = 0) (hρ0 : ρ ≠ 0) :
    ∃ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ), divisorZeroIndex₀_val p = ρ := by
  have hcard := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hΛ hρ0
  have hpos : 0 < (divisorZeroIndex₀_fiberFinset (f := Λ) ρ).card := by
    rw [hcard]; exact Nat.pos_of_ne_zero (order_ne_zero_of_zero hΛ hnot hρ)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (mem_divisorZeroIndex₀_fiberFinset Λ ρ p).mp hp⟩

theorem ncard_le_card_index {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    {Z : Set ℂ} (hZ : ∀ ρ ∈ Z, Λ ρ = 0 ∧ ρ ≠ 0)
    (P : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)))
    (hP : ∀ p, divisorZeroIndex₀_val p ∈ Z → p ∈ P) :
    (Z.ncard : ℝ) ≤ P.card := by
  classical
  have hsub : Z ⊆ ↑(P.image fun p => divisorZeroIndex₀_val p) := by
    intro ρ hρ
    obtain ⟨p, hp⟩ := exists_index hΛ hnot (hZ ρ hρ).1 (hZ ρ hρ).2
    rw [Finset.coe_image]
    exact ⟨p, hP p (hp ▸ hρ), hp⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  exact_mod_cast h1.trans Finset.card_image_le

theorem near_line_sum {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hrefl : ∀ s, Λ (1 - conj s) = conj (Λ s)) {σc δ T X : ℝ}
    (hδσ : δ < σc - 1 / 2) (hT : 0 < T) (hX : 0 ≤ X)
    (N : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)))
    (hN : ∀ p, p ∈ N ↔ T - X ≤ (divisorZeroIndex₀_val p).im ∧
      (divisorZeroIndex₀_val p).im ≤ 2 * T + X) :
    (σc - 1 / 2 - δ) * (2 * ((simpleNear Λ σc δ T).ncard : ℝ)) ≤
      ∑ p ∈ N, |(divisorZeroIndex₀_val p).re - 1 / 2| := by
  classical
  set P1 := N.filter fun p => |(divisorZeroIndex₀_val p).re - σc| ≤ δ ∧
    T ≤ (divisorZeroIndex₀_val p).im ∧ (divisorZeroIndex₀_val p).im ≤ 2 * T with hP1
  set P2 := N.filter fun p => |(divisorZeroIndex₀_val p).re - (1 - σc)| ≤ δ ∧
    T ≤ (divisorZeroIndex₀_val p).im ∧ (divisorZeroIndex₀_val p).im ≤ 2 * T with hP2
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [hP1, Finset.mem_filter] at h1
    rw [hP2, Finset.mem_filter] at h2
    have a1 := abs_le.mp h1.2.1
    have a2 := abs_le.mp h2.2.1
    linarith [a1.1, a2.2]
  have hsub : P1 ∪ P2 ⊆ N := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hnn : ∀ p ∈ N, 0 ≤ |(divisorZeroIndex₀_val p).re - 1 / 2| := fun p _ => abs_nonneg _
  have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
  rw [Finset.sum_union hdisj] at hge
  have hs1 : (σc - 1 / 2 - δ) * P1.card ≤ ∑ p ∈ P1, |(divisorZeroIndex₀_val p).re - 1 / 2| := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hP1, Finset.mem_filter] at hp
    have a := abs_le.mp hp.2.1
    rw [le_abs]
    left; linarith [a.1]
  have hs2 : (σc - 1 / 2 - δ) * P2.card ≤ ∑ p ∈ P2, |(divisorZeroIndex₀_val p).re - 1 / 2| := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [hP2, Finset.mem_filter] at hp
    have a := abs_le.mp hp.2.1
    rw [le_abs]
    right; linarith [a.2]
  have hZ1 : ∀ ρ ∈ simpleNear Λ σc δ T, Λ ρ = 0 ∧ ρ ≠ 0 := by
    intro ρ hρ
    refine ⟨hρ.1, fun h => ?_⟩
    have := hρ.2.2.2.1
    rw [h, Complex.zero_im] at this
    linarith
  have hc1 : ((simpleNear Λ σc δ T).ncard : ℝ) ≤ P1.card := by
    refine ncard_le_card_index hΛ hnot hZ1 P1 fun p hp => ?_
    rw [hP1, Finset.mem_filter, hN]
    obtain ⟨-, -, h3, h4, h5⟩ := hp
    exact ⟨⟨by linarith, by linarith⟩, h3, h4, h5⟩
  set Z2 := (fun s : ℂ => 1 - conj s) '' simpleNear Λ σc δ T with hZ2
  have hinj : Function.Injective fun s : ℂ => 1 - conj s := by
    intro x y h
    have h' : conj x = conj y := by simpa using h
    simpa using congrArg conj h'
  have hZ2c : Z2.ncard = (simpleNear Λ σc δ T).ncard := Set.ncard_image_of_injective _ hinj
  have hZ2z : ∀ ρ ∈ Z2, Λ ρ = 0 ∧ ρ ≠ 0 := by
    rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · show Λ (1 - conj ρ) = 0
      rw [hrefl, hρ.1, map_zero]
    · have := congrArg Complex.im h
      simp only [sub_im, one_im, conj_im, zero_im] at this
      have := hρ.2.2.2.1
      linarith
  have hc2 : ((simpleNear Λ σc δ T).ncard : ℝ) ≤ P2.card := by
    rw [← hZ2c]
    refine ncard_le_card_index hΛ hnot hZ2z P2 fun p hp => ?_
    obtain ⟨ρ, hρ, hpv⟩ := hp
    obtain ⟨-, -, h3, h4, h5⟩ := hρ
    have hre : (divisorZeroIndex₀_val p).re = 1 - ρ.re := by rw [← hpv]; simp
    have him : (divisorZeroIndex₀_val p).im = ρ.im := by rw [← hpv]; simp
    rw [hP2, Finset.mem_filter, hN, hre, him]
    refine ⟨⟨by linarith, by linarith⟩, ?_, h4, h5⟩
    rw [show 1 - ρ.re - (1 - σc) = -(ρ.re - σc) by ring, abs_neg]
    exact h3
  have hpos : 0 ≤ σc - 1 / 2 - δ := by linarith
  have m1 := mul_le_mul_of_nonneg_left hc1 hpos
  have m2 := mul_le_mul_of_nonneg_left hc2 hpos
  linarith

theorem tsum_wfun_le {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0)
    {b X T : ℝ} (hX : 2 ≤ X) (hT : 1 ≤ T)
    (hfar : ∀ G : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)),
        (∀ p ∈ G, ∀ t ∈ Icc T (2 * T), X ≤ |t - (divisorZeroIndex₀_val p).im|) →
        ∑ p ∈ G, ∫ t in T..2 * T, wfun (divisorZeroIndex₀_val p) t ≤
          8 / (X - 1) * ∫ t in T..2 * T, ((logDeriv Λ ((X : ℂ) + t * I)).re - b))
    (N : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)))
    (hN : ∀ p, p ∈ N ↔ T - X ≤ (divisorZeroIndex₀_val p).im ∧
      (divisorZeroIndex₀_val p).im ≤ 2 * T + X) :
    ∫ t in T..2 * T, ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
        wfun (divisorZeroIndex₀_val p) t ≤
      ∑ p ∈ N, (Real.pi * (3 - 2 * |(divisorZeroIndex₀_val p).re - 1 / 2|) + 9 / T) +
        8 / (X - 1) * ∫ t in T..2 * T, ((logDeriv Λ ((X : ℂ) + t * I)).re - b) := by
  classical
  have hs := wfun_hasSum_integral hΛ hnot hgrowth hzr hcrit (T := T) (T' := 2 * T)
    (by linarith) (by linarith)
  rw [← hs.tsum_eq]
  have hβ : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ (divisorZeroIndex₀_val p).re ∧ (divisorZeroIndex₀_val p).re ≤ 1 :=
    fun p => hzr _ (val_isZero hΛ p)
  have hnn : 0 ≤ fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
      ∫ t in T..2 * T, wfun (divisorZeroIndex₀_val p) t := by
    intro p
    exact intervalIntegral.integral_nonneg (by linarith)
      fun t _ => wfun_nonneg (hβ p).1 (hβ p).2 t
  refine Real.tsum_le_of_sum_le hnn fun F => ?_
  rw [← Finset.sum_filter_add_sum_filter_not F (fun p => p ∈ N)]
  have hB : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      0 ≤ Real.pi * (3 - 2 * |(divisorZeroIndex₀_val p).re - 1 / 2|) + 9 / T := by
    intro p
    have : |(divisorZeroIndex₀_val p).re - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [(hβ p).1, (hβ p).2]
    have : 0 ≤ Real.pi * (3 - 2 * |(divisorZeroIndex₀_val p).re - 1 / 2|) :=
      mul_nonneg Real.pi_pos.le (by linarith)
    have : 0 ≤ 9 / T := by positivity
    linarith
  have h1 : ∑ p ∈ F.filter (fun p => p ∈ N), ∫ t in T..2 * T, wfun (divisorZeroIndex₀_val p) t ≤
      ∑ p ∈ N, (Real.pi * (3 - 2 * |(divisorZeroIndex₀_val p).re - 1 / 2|) + 9 / T) := by
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
        fun p _ _ => hB p)
    have hpN := (hN p).mp (Finset.mem_filter.mp hp).2
    refine (wfun_integral_le (hβ p).1 (hβ p).2 (half_ne_of_crit hΛ hcrit p) (R := T + X)
      (by linarith) (by linarith [hpN.2]) (by linarith) (by linarith [hpN.1])).trans ?_
    have : 9 / (T + X) ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) (by linarith)
      (by linarith)
    linarith
  have h2 := hfar (F.filter fun p => p ∉ N) fun p hp t ht => by
    have hpN := (Finset.mem_filter.mp hp).2
    rw [hN] at hpN
    rcases not_and_or.mp hpN with h | h
    · push Not at h
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    · push Not at h
      rw [abs_of_neg (by linarith [ht.2]), neg_sub]
      linarith [ht.2]
  linarith

theorem continuous_wsum {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0) :
    Continuous fun t : ℝ => ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      wfun (divisorZeroIndex₀_val p) t := by
  have h1 : ∀ t : ℝ, Λ (2 + t * I) ≠ 0 := fun t h => by
    have := (hzr _ h).2
    norm_num at this
  have h2 : ∀ t : ℝ, Λ (-1 + t * I) ≠ 0 := fun t h => by
    have := (hzr _ h).1
    norm_num at this
  have e : (fun t : ℝ => ∑' p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
      wfun (divisorZeroIndex₀_val p) t) = fun t : ℝ => Real.log ‖Λ (2 + t * I)‖ +
        Real.log ‖Λ (-1 + t * I)‖ - 2 * Real.log ‖Λ (1 / 2 + t * I)‖ -
          (analyticOrderNatAt Λ 0 : ℝ) * wfun 0 t := by
    funext t
    exact (log_combo hΛ hnot hgrowth (h1 t) (h2 t) (hcrit t)).tsum_eq
  rw [e]
  have c1 : Continuous fun t : ℝ => Λ (2 + t * I) := hΛ.continuous.comp (by fun_prop)
  have c2 : Continuous fun t : ℝ => Λ (-1 + t * I) := hΛ.continuous.comp (by fun_prop)
  have c3 : Continuous fun t : ℝ => Λ (1 / 2 + t * I) := hΛ.continuous.comp (by fun_prop)
  have w0 : Continuous (wfun 0) := wfun_continuous (by simp) (by simp) (by norm_num)
  exact (((c1.norm.log fun t => norm_ne_zero_iff.mpr (h1 t)).add
    (c2.norm.log fun t => norm_ne_zero_iff.mpr (h2 t))).sub
    ((c3.norm.log fun t => norm_ne_zero_iff.mpr (hcrit t)).const_mul 2)).sub (w0.const_mul _)

theorem integrated_lower {W G : ℝ → ℝ} {D C₂ T : ℝ} (hD : 0 ≤ D) (hT : 2 ≤ T)
    (hW : Continuous W) (hG : Continuous G)
    (h : ∀ t, 2 ≤ t → 3 * D * Real.log t - C₂ - W t ≤ 2 * G t) :
    3 * D * (T * Real.log T) - C₂ * T - ∫ t in T..2 * T, W t ≤ 2 * ∫ t in T..2 * T, G t := by
  have hT0 : 0 < T := by linarith
  have hlogI : IntervalIntegrable Real.log MeasureTheory.volume T (2 * T) :=
    intervalIntegral.intervalIntegrable_log'
  have hmono := intervalIntegral.integral_mono_on (a := T) (b := 2 * T)
    (f := fun t => 3 * D * Real.log t - C₂ - W t) (g := fun t => 2 * G t) (by linarith)
    (((hlogI.const_mul (3 * D)).sub intervalIntegrable_const).sub (hW.intervalIntegrable _ _))
    ((hG.intervalIntegrable _ _).const_mul 2) (fun t ht => h t (by linarith [ht.1]))
  rw [intervalIntegral.integral_sub ((hlogI.const_mul _).sub intervalIntegrable_const)
      (hW.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hlogI.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
  have hlog : T * Real.log T ≤ ∫ t in T..2 * T, Real.log t := by
    have := intervalIntegral.integral_mono_on (a := T) (b := 2 * T) (f := fun _ => Real.log T)
      (by linarith) intervalIntegrable_const hlogI (fun t ht => Real.log_le_log hT0 ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 3 * D)
  nlinarith

theorem near_coef {D η T Nc : ℝ} (hD0 : 0 < D) (hη : 0 < η) (hT0 : 0 < T)
    (hlogle : Real.log T ≤ T)
    (hN : Nc ≤ (D / Real.pi + η / (24 * Real.pi)) * (T * Real.log T)) :
    (3 * Real.pi + 9 / T) * Nc ≤
      3 * D * (T * Real.log T) + η / 8 * (T * Real.log T) +
        9 * (D / Real.pi + η / (24 * Real.pi)) * T := by
  have hπ := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 3 * Real.pi + 9 / T)
  have e : (3 * Real.pi + 9 / T) * ((D / Real.pi + η / (24 * Real.pi)) * (T * Real.log T)) =
      3 * D * (T * Real.log T) + η / 8 * (T * Real.log T) +
        9 * (D / Real.pi + η / (24 * Real.pi)) * Real.log T := by
    field_simp
    ring
  have h2 : 9 * (D / Real.pi + η / (24 * Real.pi)) * Real.log T ≤
      9 * (D / Real.pi + η / (24 * Real.pi)) * T :=
    mul_le_mul_of_nonneg_left hlogle (by positivity)
  linarith only [h1, e, h2]

theorem line_coef {D η σc δ S n LT : ℝ} (hD0 : 0 < D) (hη : 0 < η)
    (hσ2 : σc ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ η / (16 * D)) (hδ2 : δ ≤ (σc - 1 / 2) / 2)
    (hLT0 : 0 ≤ LT) (hn : (1 - η / (8 * D)) * (D / (2 * Real.pi)) * LT ≤ n)
    (hS : (σc - 1 / 2 - δ) * (2 * n) ≤ S) :
    (2 * D * (σc - 1 / 2) - η / 4) * LT ≤ 2 * Real.pi * S := by
  have hπ := Real.pi_pos
  have hpos : 0 ≤ σc - 1 / 2 - δ := by linarith
  have s1 := mul_le_mul_of_nonneg_left hn
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (σc - 1 / 2 - δ) * 2)
  have s2 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have e2 : 2 * Real.pi * (σc - 1 / 2 - δ) * 2 * ((1 - η / (8 * D)) * (D / (2 * Real.pi)) * LT) =
      2 * D * (σc - 1 / 2 - δ) * (1 - η / (8 * D)) * LT := by
    field_simp
  have e3 : 2 * Real.pi * (σc - 1 / 2 - δ) * 2 * n =
      2 * Real.pi * ((σc - 1 / 2 - δ) * (2 * n)) := by ring
  have hδD : 2 * D * δ ≤ η / 8 := by
    have := mul_le_mul_of_nonneg_left hδ1 (by linarith : (0 : ℝ) ≤ 2 * D)
    have e : 2 * D * (η / (16 * D)) = η / 8 := by field_simp; ring
    linarith only [this, e]
  have hεD : 2 * D * (η / (8 * D)) * (σc - 1 / 2) ≤ η / 8 := by
    have e : 2 * D * (η / (8 * D)) = η / 4 := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (show σc - 1 / 2 ≤ 1 / 2 by linarith)
      (by positivity : (0 : ℝ) ≤ η / 4)
    linarith only [this]
  have coef : 2 * D * (σc - 1 / 2) - η / 4 ≤ 2 * D * (σc - 1 / 2 - δ) * (1 - η / (8 * D)) := by
    have h0 : 0 ≤ 2 * D * δ * (η / (8 * D)) := by positivity
    have e : 2 * D * (σc - 1 / 2 - δ) * (1 - η / (8 * D)) = 2 * D * (σc - 1 / 2) - 2 * D * δ -
        2 * D * (η / (8 * D)) * (σc - 1 / 2) + 2 * D * δ * (η / (8 * D)) := by ring
    linarith only [e, hδD, hεD, h0]
  have := mul_le_mul_of_nonneg_right coef hLT0
  linarith only [s1, s2, e2, e3, this]

theorem far_coef {D η X IR LT T KX b : ℝ} (hD0 : 0 < D) (hη : 0 < η) (hX : X = 64 * D / η + 2)
    (hT1 : 1 ≤ T) (hLT0 : 0 ≤ LT)
    (hIR : IR ≤ D * LT + (2 * D * Real.log 2 + |KX| + |b|) * T + |KX|) :
    8 / (X - 1) * IR ≤
      η / 8 * LT + 8 / (X - 1) * (2 * D * Real.log 2 + |KX| + |b| + |KX|) * T := by
  have hX1 : 0 < X - 1 := by
    have : 0 ≤ 64 * D / η := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left hIR (by positivity : (0 : ℝ) ≤ 8 / (X - 1))
  have hc8 : 8 / (X - 1) * D ≤ η / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hX1, hX]
    have e : η / 8 * (64 * D / η + 2 - 1) = 8 * D + η / 8 := by field_simp; ring
    rw [e]
    linarith
  have h2 := mul_le_mul_of_nonneg_right hc8 hLT0
  have h3 : 8 / (X - 1) * |KX| ≤ 8 / (X - 1) * |KX| * T :=
    le_mul_of_one_le_right (by positivity) hT1
  have e : 8 / (X - 1) * (D * LT + (2 * D * Real.log 2 + |KX| + |b|) * T + |KX|) =
      8 / (X - 1) * D * LT + 8 / (X - 1) * (2 * D * Real.log 2 + |KX| + |b|) * T +
        8 / (X - 1) * |KX| := by ring
  have e2 : 8 / (X - 1) * (2 * D * Real.log 2 + |KX| + |b| + |KX|) * T =
      8 / (X - 1) * (2 * D * Real.log 2 + |KX| + |b|) * T + 8 / (X - 1) * |KX| * T := by ring
  linarith only [h1, h2, h3, e, e2]

theorem log_mean_lower {Λ g : ℂ → ℂ} {a : ℕ → ℂ} {D c σc : ℝ} (hD : 1 < D) (hc : 0 < c)
    (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hamul : ∀ m n, a (m * n) = a m * a n)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hΛ : Differentiable ℂ Λ) (hg : Differentiable ℂ g)
    (hform : ∀ s : ℂ, 1 < s.re →
      Λ s = ((c : ℝ) : ℂ) ^ s * Complex.Gamma ((D : ℝ) * s) * LSeries a s)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeries a s = g s)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hrefl : ∀ s, Λ (1 - conj s) = conj (Λ s)) (hcrit : ∀ t : ℝ, Λ (1 / 2 + t * I) ≠ 0)
    (hσ1 : 1 / 2 < σc) (hσ2 : σc ≤ 1)
    (hloc : ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      (1 - ε) * (D / (2 * Real.pi)) * (T * Real.log T) ≤ ((simpleNear Λ σc δ T).ncard : ℝ)) :
    ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      (2 * D * (σc - 1 / 2) - η) * (T * Real.log T) ≤
        2 * ∫ t in T..2 * T, Real.log ‖g (1 / 2 + t * I)‖ := by
  intro η hη
  have hD0 : 0 < D := by linarith
  have hπ := Real.pi_pos
  have hnot : ∃ z : ℂ, Λ z ≠ 0 :=
    ⟨2, ourFE_ne_zero_right hD0 hc ha0 ha1 hamul ha hform 2 (by norm_num)⟩
  obtain ⟨C₂, hC₂⟩ := pointwise_lower hD hc ha0 ha1 hamul ha hΛ hg hform hgs hgrowth hzr hrefl
    hcrit
  obtain ⟨K, hK⟩ := line_integral_bound hD hc ha0 ha1 hamul ha hform
  obtain ⟨b, hb⟩ := far_sum_le hΛ hnot hgrowth hzr hcrit
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η / (16 * D) ∧ δ ≤ (σc - 1 / 2) / 2 :=
    ⟨min (η / (16 * D)) ((σc - 1 / 2) / 2), lt_min (by positivity) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 64 * D / η + 2 := ⟨_, rfl⟩
  have hX64 : 0 ≤ 64 * D / η := by positivity
  have hX2 : 2 ≤ X := by rw [hXdef]; linarith
  obtain ⟨KX, hKX⟩ := line_integral_bound_at (σ := X) hD hc hX2 ha0 ha1 hamul ha hform
  have hne : ∀ t : ℝ, Λ ((X : ℂ) + t * I) ≠ 0 := fun t h => by
    have := (hzr _ h).2
    simp at this
    linarith
  have hlc := continuous_re_logDeriv_line hΛ X hne
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = 8 / (X - 1) * (2 * D * Real.log 2 + |KX| + |b| + |KX|) :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C₂ + 9 * (D / Real.pi + η / (24 * Real.pi)) + M₁ := ⟨_, rfl⟩
  have hWc := continuous_wsum hΛ hnot hgrowth hzr hcrit
  have hgne : ∀ t : ℝ, g (1 / 2 + t * I) ≠ 0 := by
    intro t h
    apply hcrit t
    rw [eq_on_right hD0 hc hΛ hg hform hgs _ (by simp), h, mul_zero]
  have hGc : Continuous fun t : ℝ => Real.log ‖g (1 / 2 + t * I)‖ :=
    (hg.continuous.comp (by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℂ) + t * I)).norm.log
      fun t => norm_ne_zero_iff.mpr (hgne t)
  filter_upwards [card_window_upper hΛ hnot hgrowth hzr hD0.le hK (η / (24 * Real.pi))
    (by positivity) X (by linarith), hloc (η / (8 * D)) (by positivity) δ hδ0,
    eventually_ge_atTop (max X (Real.exp (2 * |M| / η)))] with T hT1 hT2 hT3
  have hTX : X ≤ T := (le_max_left _ _).trans hT3
  have hTe : Real.exp (2 * |M| / η) ≤ T := (le_max_right _ _).trans hT3
  have hT2' : 2 ≤ T := hX2.trans hTX
  have hT0 : 0 < T := by linarith
  have hlogT : 2 * |M| / η ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos _) hTe
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogle : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hLT0 : 0 ≤ T * Real.log T := mul_nonneg hT0.le hlog0
  have hfinN : {p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) |
      T - X ≤ (divisorZeroIndex₀_val p).im ∧ (divisorZeroIndex₀_val p).im ≤ 2 * T + X}.Finite := by
    refine (divisorZeroIndex₀_norm_le_finite (f := Λ) (1 + 2 * T + X) (subset_univ _)).subset ?_
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨h3, h4⟩ := hzr _ (val_isZero hΛ p)
    show ‖divisorZeroIndex₀_val p‖ ≤ 1 + 2 * T + X
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h3, abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨N, hN⟩ : ∃ N : Finset (divisorZeroIndex₀ Λ (Set.univ : Set ℂ)), ∀ p, p ∈ N ↔
      T - X ≤ (divisorZeroIndex₀_val p).im ∧ (divisorZeroIndex₀_val p).im ≤ 2 * T + X :=
    ⟨hfinN.toFinset, fun p => by rw [Set.Finite.mem_toFinset]; rfl⟩
  have hNcard := hT1 N fun p hp => (hN p).mp hp
  have hA := integrated_lower hD0.le hT2' hWc hGc (fun t ht => hC₂ t ht)
  have hB := tsum_wfun_le hΛ hnot hgrowth hzr hcrit hX2 (by linarith)
    (hb X hX2 T (2 * T) (by linarith)) N hN
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ p ∈ N, |(divisorZeroIndex₀_val p).re - 1 / 2| := ⟨_, rfl⟩
  have hsumN : ∑ p ∈ N, (Real.pi * (3 - 2 * |(divisorZeroIndex₀_val p).re - 1 / 2|) + 9 / T) =
      (3 * Real.pi + 9 / T) * (N.card : ℝ) - 2 * Real.pi * S := by
    have e : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
        Real.pi * (3 - 2 * |(divisorZeroIndex₀_val p).re - 1 / 2|) + 9 / T =
          (3 * Real.pi + 9 / T) - 2 * Real.pi * |(divisorZeroIndex₀_val p).re - 1 / 2| := by
      intro p; ring
    rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, hS]
    ring
  have hNL := near_line_sum hΛ hnot hrefl (σc := σc) (δ := δ) (by linarith) hT0
    (by linarith : (0 : ℝ) ≤ X) N hN
  rw [← hS] at hNL
  have hIR : ∫ t in T..2 * T, ((logDeriv Λ ((X : ℂ) + t * I)).re - b) ≤
      D * (T * Real.log T) + (2 * D * Real.log 2 + |KX| + |b|) * T + |KX| := by
    rw [intervalIntegral.integral_sub (hlc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have h := hKX T (2 * T) (by linarith) (by linarith)
    have hl2 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT0.ne'
    rw [hl2] at h
    have k1 : KX * (2 * T - T) ≤ |KX| * T := by
      rw [show 2 * T - T = T by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le
    have k2 : -((2 * T - T) * b) ≤ |b| * T := by
      rw [show 2 * T - T = T by ring, show -(T * b) = T * (-b) by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right (neg_le_abs b) hT0.le
    have k3 : KX ≤ |KX| := le_abs_self _
    have e : D * (2 * T * (Real.log 2 + Real.log T) - T * Real.log T) =
        D * (T * Real.log T) + 2 * D * Real.log 2 * T := by ring
    linarith only [h, k1, k2, k3, e]
  have hi := near_coef hD0 hη hT0 hlogle hNcard
  have hii := line_coef hD0 hη hσ2 hδ0 hδ1 hδ2 hLT0 hT2 hNL
  have hiii := far_coef hD0 hη hXdef (by linarith) hLT0 hIR
  rw [← hM₁] at hiii
  have hiv : M * T ≤ η / 2 * (T * Real.log T) := by
    have h1 : M ≤ η / 2 * Real.log T := by
      have := le_abs_self M
      rw [div_le_iff₀ hη] at hlogT
      linarith only [this, hlogT]
    have := mul_le_mul_of_nonneg_right h1 hT0.le
    linarith only [this]
  have hMdef : M * T = C₂ * T + 9 * (D / Real.pi + η / (24 * Real.pi)) * T + M₁ * T := by
    rw [hM]; ring
  linarith only [hA, hB, hsumN, hi, hii, hiii, hiv, hMdef]

end Selberg.ZeroCount
