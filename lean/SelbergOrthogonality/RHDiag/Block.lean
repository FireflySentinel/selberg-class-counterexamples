module

public import SelbergOrthogonality.RHDiag.Analytic
public import SelbergOrthogonality.RHDiag.Moments
public import SelbergOrthogonality.RHDiag.Dyadic

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory

namespace Selberg

variable {a : Coeff} {θ C : ℝ} {b : ℕ → ℕ → ℂ} {A : Archimedean} {mp : ℕ} {g : ℂ → ℂ}

def ZeroCover (g : ℂ → ℂ) (T : ℝ) : Prop :=
  ∃ Z : Finset ℂ, (∀ ρ : ℂ, g ρ = 0 → ρ.re = 1 → T - 3 ≤ ρ.im → ρ.im ≤ 2 * T + 3 → ρ ∈ Z) ∧
    (Z.card : ℝ) ≤ T / 800000

def coverSet (Z : Finset ℂ) : Set ℝ := ⋃ ρ ∈ Z, Set.Icc (ρ.im - 5 / 2) (ρ.im + 5 / 2)

theorem measurableSet_coverSet (Z : Finset ℂ) : MeasurableSet (coverSet Z) :=
  Finset.measurableSet_biUnion Z fun _ _ => measurableSet_Icc

theorem volume_coverSet_le (Z : Finset ℂ) (T : ℝ) :
    volume.real (coverSet Z ∩ Set.Icc T (2 * T)) ≤ 5 * Z.card := by
  have hfin : volume (coverSet Z) ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le Z _).trans_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun ρ _ => measure_Icc_lt_top
  calc volume.real (coverSet Z ∩ Set.Icc T (2 * T)) ≤ volume.real (coverSet Z) :=
        measureReal_mono Set.inter_subset_left hfin
    _ ≤ ∑ ρ ∈ Z, volume.real (Set.Icc (ρ.im - 5 / 2) (ρ.im + 5 / 2)) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ ρ ∈ Z, (5 : ℝ) := by
        refine sum_congr rfl fun ρ _ => ?_
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
    _ = 5 * Z.card := by rw [sum_const, nsmul_eq_mul]; ring

theorem sum_sum_ite_id (S : Finset ℕ) (c : ℕ → ℂ) :
    ∑ i ∈ S, ∑ j ∈ S, (if id i = id j then ‖c i‖ * ‖c j‖ else 0) = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  refine sum_congr rfl fun i hi => ?_
  simp only [id]
  rw [sum_ite_eq S i (fun j => ‖c i‖ * ‖c j‖)]
  simp [hi, sq]

theorem le_one_add_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]

theorem integral_norm_J_le {KJ : ℝ}
    (hKJ : ∀ N : ℕ, ∑ n ∈ (range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
      ‖LSeries.logMul (eulerLog b) n‖ ^ 2 / n ≤ KJ) (hKJ0 : 0 ≤ KJ)
    (m N : ℕ) {T : ℝ} (hT : 0 < T) (hNT : 2 * (N : ℝ) * (N + 1) ≤ T) :
    ∫ t in Set.Icc T (2 * T),
      ‖dirPoly ((range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) (kerCoeff b m) id t‖ ≤
        T + 2 * T * KJ := by
  set S := (range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  set D := dirPoly S (kerCoeff b m) id
  have hD : Continuous D := continuous_dirPoly S _ id fun n hn =>
    (mem_filter.mp hn).2.1.ne_zero
  have hν : ∀ n ∈ S, 1 ≤ id n ∧ id n ≤ N := fun n hn =>
    ⟨(mem_filter.mp hn).2.1.one_lt.le, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hn).1)⟩
  have h2 := integral_normSq_dirPoly_le S (kerCoeff b m) id hν hT
  rw [sum_sum_ite_id] at h2
  have hsq : ∑ n ∈ S, ‖kerCoeff b m n‖ ^ 2 ≤ KJ :=
    (sum_le_sum fun n _ => norm_kerCoeff_sq_le m n).trans (hKJ N)
  have hcard : (S.card : ℝ) ≤ N + 1 := by
    have := card_filter_le (range (N + 1)) (fun n => IsPrimePow n ∧ ¬ n.Prime)
    rw [card_range] at this
    exact_mod_cast this
  have hcs : (∑ n ∈ S, ‖kerCoeff b m n‖) ^ 2 ≤ (N + 1) * KJ := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun n => ‖kerCoeff b m n‖)
    refine this.trans ?_
    have h0 : 0 ≤ ∑ n ∈ S, ‖kerCoeff b m n‖ ^ 2 := sum_nonneg fun n _ => by positivity
    calc (S.card : ℝ) * ∑ n ∈ S, ‖kerCoeff b m n‖ ^ 2 ≤ (N + 1) * ∑ n ∈ S, ‖kerCoeff b m n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard h0
      _ ≤ (N + 1) * KJ := by gcongr
  have h3 : ∫ t in Set.Icc T (2 * T), ‖D t‖ ^ 2 ≤ 2 * T * KJ := by
    refine h2.trans ?_
    have e1 : T * ∑ n ∈ S, ‖kerCoeff b m n‖ ^ 2 ≤ T * KJ := by gcongr
    have e2 : 2 * (N : ℝ) * (∑ n ∈ S, ‖kerCoeff b m n‖) ^ 2 ≤ 2 * N * ((N + 1) * KJ) := by
      gcongr
    have e3 : 2 * (N : ℝ) * ((N + 1) * KJ) ≤ T * KJ := by
      have := mul_le_mul_of_nonneg_right hNT hKJ0
      linarith only [this]
    linarith only [e1, e2, e3]
  have hc1 : Continuous fun t => ‖D t‖ := hD.norm
  have hc2 : Continuous fun t => 1 + ‖D t‖ ^ 2 := continuous_const.add (hD.norm.pow 2)
  have h4 := setIntegral_mono_on (μ := volume) (s := Set.Icc T (2 * T)) hc1.integrableOn_Icc
    hc2.integrableOn_Icc
    measurableSet_Icc (fun t _ => le_one_add_sq ‖D t‖)
  have e : ∫ t in Set.Icc T (2 * T), (1 + ‖D t‖ ^ 2) =
      T + ∫ t in Set.Icc T (2 * T), ‖D t‖ ^ 2 := by
    have hc3 : Continuous fun t => ‖D t‖ ^ 2 := hD.norm.pow 2
    rw [integral_add continuous_const.integrableOn_Icc hc3.integrableOn_Icc,
      setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  rw [e] at h4
  linarith only [h4, h3]

theorem exp_seventy_two (m : ℕ) (hm : (12 : ℝ) ≤ m) : (35840 : ℝ) ≤ Real.exp (72 * m) := by
  have h := Real.pow_div_factorial_le_exp (72 * (m : ℝ)) (by positivity) 2
  have e : ((72 * m : ℝ)) ^ 2 / (Nat.factorial 2 : ℝ) = 2592 * (m : ℝ) ^ 2 := by
    norm_num [Nat.factorial]
    ring
  rw [e] at h
  nlinarith

theorem EulerData.block_bound (h : EulerData a θ C b) (hg : Continuation a A mp g)
    (hz : ∃ T₀ : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → T₀ < s.im → g s ≠ 0)
    (hden : ∀ᶠ T : ℝ in atTop, ZeroCover g T) :
    ∃ K : ℝ, ∀ᶠ L : ℝ in atTop, ∑ p ∈ block L, ‖a p‖ ^ 2 / p ≤ K := by
  obtain ⟨K₀, T₁, hK₀, hfej⟩ := h.fejer_re_le hg hz
  obtain ⟨KR, hKR, htail⟩ := norm_tail_le h
  obtain ⟨KJ, hKJ⟩ := h.sum_sq_prime_powers_le
  have hKJ0 : 0 ≤ KJ := (sum_nonneg fun n _ => by positivity).trans (hKJ 0)
  set K₂ := 2601 * K₀ + KR + 1 + 2 * KJ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨4 * (216 * K₂) ^ 2, ?_⟩
  have hT : Tendsto (fun L : ℝ => Real.exp (200 * (⌈12 * L⌉₊ : ℝ))) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop_mono (fun L => ?_)
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2400)))
    have := Nat.le_ceil (12 * L)
    simp only [id]
    linarith
  filter_upwards [hT.eventually hden, hT.eventually (eventually_ge_atTop T₁),
    eventually_ge_atTop 1] with L hcov hT₁ hL
  set m := ⌈12 * L⌉₊ with hmdef
  set T := Real.exp (200 * (m : ℝ)) with hTdef
  set N := ⌈Real.exp (32 * (m : ℝ))⌉₊ with hNdef
  obtain ⟨Z, hZ, hZcard⟩ := hcov
  have hm : 12 * L ≤ m := Nat.le_ceil _
  have hm12 : (12 : ℝ) ≤ m := by linarith
  have hmL : (m : ℝ) ≤ 12 * L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hT0 : 0 < T := Real.exp_pos _
  have hN : Real.exp (32 * m) ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 2 * Real.exp (32 * m) := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (32 * (m : ℝ))).le
    have h1 : (1 : ℝ) ≤ Real.exp (32 * m) := Real.one_le_exp (by positivity)
    linarith
  have hN1r : (1 : ℝ) ≤ N := le_trans (Real.one_le_exp (by positivity)) hN
  have hN1 : 1 ≤ N := by exact_mod_cast hN1r
  have hTN : 2240 * (N : ℝ) ^ 4 ≤ T := by
    have h1 : (N : ℝ) ^ 4 ≤ 16 * Real.exp (128 * m) := by
      calc (N : ℝ) ^ 4 ≤ (2 * Real.exp (32 * m)) ^ 4 := by gcongr
        _ = 16 * Real.exp (32 * m) ^ 4 := by ring
        _ = 16 * Real.exp (128 * m) := by
          rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h2 := exp_seventy_two m hm12
    have h3 : T = Real.exp (128 * m) * Real.exp (72 * m) := by
      rw [hTdef, ← Real.exp_add]; congr 1; ring
    rw [h3]
    have h4 : 0 < Real.exp (128 * (m : ℝ)) := Real.exp_pos _
    nlinarith
  have hNT2 : 2 * (N : ℝ) * (N + 1) ≤ T := by
    have h1 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1r (by norm_num)
    nlinarith
  set Iv := Set.Icc T (2 * T) with hIv
  set P := (range (N + 1)).filter Nat.Prime with hP
  set Sj := (range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) with hSj
  set U : ℝ → ℝ := fun t => K₀ * Real.log (2 * T) + KR + ‖dirPoly Sj (kerCoeff b m) id t‖ with hU
  have hlog2T : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ T := Real.one_le_exp (by positivity)
    linarith)
  have hJc : Continuous (dirPoly Sj (kerCoeff b m) id) :=
    continuous_dirPoly Sj _ id fun n hn => (mem_filter.mp hn).2.1.ne_zero
  have hUc : Continuous U := continuous_const.add hJc.norm
  have hU0 : ∀ t ∈ Iv, 0 ≤ U t := fun t _ => by positivity
  have hX : ∀ t ∈ Iv, t ∉ coverSet Z → (dirPoly P (kerCoeff b m) id t).re ≤ U t := by
    intro t ht htE
    have htT : T ≤ t := ht.1
    have ht2 : t ≤ 2 * T := ht.2
    have hzero : ∀ ρ : ℂ, g ρ = 0 → ρ.re = 1 → 5 / 2 < |ρ.im - t| := by
      intro ρ h0 hre
      by_contra hle0
      have hle := le_of_not_gt hle0
      have hab := abs_le.mp hle
      have hmem := hZ ρ h0 hre (by linarith) (by linarith)
      apply htE
      simp only [coverSet, Set.mem_iUnion]
      exact ⟨ρ, hmem, by constructor <;> linarith⟩
    have hF := hfej m t (le_trans hT₁ htT) hzero
    rw [fejerMean_LSeries_expansion h m t, tsum_kerCoeff_split h m N t] at hF
    rw [Complex.add_re, Complex.add_re] at hF
    have hJ := (abs_le.mp (Complex.abs_re_le_norm (dirPoly Sj (kerCoeff b m) id t))).1
    have hR := (abs_le.mp (Complex.abs_re_le_norm (∑' n : ℕ, kerCoeff b m (n + (N + 1)) *
      (((n + (N + 1) : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)))))).1
    have hR' := htail m N hN t
    have hlog : Real.log t ≤ Real.log (2 * T) := Real.log_le_log (by linarith) ht2
    have hK : K₀ * Real.log t ≤ K₀ * Real.log (2 * T) := mul_le_mul_of_nonneg_left hlog hK₀
    show (dirPoly P (kerCoeff b m) id t).re ≤
      K₀ * Real.log (2 * T) + KR + ‖dirPoly Sj (kerCoeff b m) id t‖
    linarith
  have hEm : volume.real (coverSet Z ∩ Iv) ≤ 1 / 160000 * T := by
    have := volume_coverSet_le Z T
    linarith
  have hmb := moment_bound hN1 (kerCoeff b m) hT0 hTN (le_refl (1 / 160000 : ℝ))
    (measurableSet_coverSet Z) hEm hUc.integrableOn_Icc hU0 hX
  have eU : ∫ t in Iv, U t =
      (K₀ * Real.log (2 * T) + KR) * T + ∫ t in Iv, ‖dirPoly Sj (kerCoeff b m) id t‖ := by
    rw [integral_add continuous_const.integrableOn_Icc hJc.norm.integrableOn_Icc,
      setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have hJint := integral_norm_J_le hKJ hKJ0 m N hT0 hNT2
  have hlogT : Real.log (2 * T) ≤ 2601 * L := by
    rw [Real.log_mul two_ne_zero hT0.ne', hTdef, Real.log_exp]
    have := Real.log_two_lt_d9
    nlinarith
  have hint : ∫ t in Iv, U t ≤ T * (K₂ * L) := by
    rw [eU]
    have h1 : K₀ * Real.log (2 * T) ≤ K₀ * (2601 * L) := mul_le_mul_of_nonneg_left hlogT hK₀
    have h2 : KR + 1 + 2 * KJ ≤ (KR + 1 + 2 * KJ) * L := le_mul_of_one_le_right (by positivity) hL
    have h3 : (K₀ * Real.log (2 * T) + KR + 1 + 2 * KJ) * T ≤ (K₂ * L) * T :=
      mul_le_mul_of_nonneg_right (by rw [hK₂]; linarith) hT0.le
    linarith
  set V := ∑ p ∈ P, ‖kerCoeff b m p‖ ^ 2 with hV
  have hV0 : 0 ≤ V := sum_nonneg fun p _ => by positivity
  have hsqrt : Real.sqrt V ≤ 216 * K₂ * L := by
    have h1 : T * Real.sqrt V ≤ T * (216 * K₂ * L) := by
      calc T * Real.sqrt V ≤ 216 * ∫ t in Iv, U t := hmb
        _ ≤ 216 * (T * (K₂ * L)) := by linarith
        _ = T * (216 * K₂ * L) := by ring
    exact le_of_mul_le_mul_left h1 hT0
  have hsub : block L ⊆ P := by
    intro p hp
    simp only [block, mem_filter, mem_range] at hp
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), hp.2.1⟩
    have h1 : p ≤ ⌊Real.exp (2 * L)⌋₊ := Nat.lt_succ_iff.mp hp.1
    have h2 : ⌊Real.exp (2 * L)⌋₊ ≤ ⌊Real.exp (32 * (m : ℝ))⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
    have h3 : ⌊Real.exp (32 * (m : ℝ))⌋₊ ≤ N := Nat.floor_le_ceil _
    omega
  have hlower : L ^ 2 / 4 * ∑ p ∈ block L, ‖a p‖ ^ 2 / p ≤ V := by
    rw [mul_sum]
    calc ∑ p ∈ block L, L ^ 2 / 4 * (‖a p‖ ^ 2 / p) ≤ ∑ p ∈ block L, ‖kerCoeff b m p‖ ^ 2 := by
          refine sum_le_sum fun p hp => ?_
          simp only [block, mem_filter, mem_range] at hp
          obtain ⟨hpr, hpp, hpl⟩ := hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          have hpu : Real.log p ≤ 2 * L := by
            have h1 : (p : ℝ) ≤ Real.exp (2 * L) :=
              (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hpr)).trans (Nat.floor_le (Real.exp_pos _).le)
            calc Real.log p ≤ Real.log (Real.exp (2 * L)) := Real.log_le_log hp0 h1
              _ = 2 * L := Real.log_exp _
          have := kerCoeff_prime_lower h hL hm hpp hpl hpu
          linarith
      _ ≤ V := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  have hVsq : V ≤ (216 * K₂ * L) ^ 2 := by
    rw [← Real.sq_sqrt hV0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hL2 : 0 < L ^ 2 := by positivity
  have hfin : L ^ 2 * (∑ p ∈ block L, ‖a p‖ ^ 2 / p) ≤ L ^ 2 * (4 * (216 * K₂) ^ 2) := by
    have e : (216 * K₂ * L) ^ 2 = L ^ 2 * (216 * K₂) ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_left hfin hL2

end Selberg
