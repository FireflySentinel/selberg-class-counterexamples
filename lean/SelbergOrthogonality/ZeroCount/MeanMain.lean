module

public import SelbergOrthogonality.ZeroCount.MeanRefl
public import SelbergOrthogonality.ZeroCount.MeanMargin
public import SelbergOrthogonality.ZeroCount.DiscLine
public import SelbergOrthogonality.ZeroCount.MainInputs
public import SelbergOrthogonality.RadialEuler.JointFixed.Map.Dyadic

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem zZero_diffOn {D cW ϑ : ℝ} (hD0 : 0 < D) (hcW : 0 ≤ cW) {k₀ : ℕ}
    {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ}
    (hys : ∀ k j u g, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g)) :
    DifferentiableOn ℂ (zZero D cW ϑ k₀ ys) {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} := by
  have hB0 : 0 ≤ bExp D := by linarith [GtildeAux.bExp_ge hD0]
  intro s₀ hs₀
  have hU : IsOpen {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5 ∧ |s.im| < |s₀.im| + 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hmem : s₀ ∈ {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5 ∧ |s.im| < |s₀.im| + 1} :=
    ⟨hs₀.1, hs₀.2, by linarith⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' k, GtildeAux.zBlk D cW ϑ k₀ ys k w)
      {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5 ∧ |s.im| < |s₀.im| + 1} :=
    differentiableOn_tsum_of_summable_norm
      (GtildeAux.summable_scaleR_sq_exp_neg.mul_left (16 * Real.exp (|s₀.im| + 1)))
      (fun k w hw => (GtildeAux.zBlk_differentiableAt k (by linarith [hw.1])
        (by linarith [hw.2.1])).differentiableWithinAt)
      hU
      (fun k w hw => GtildeAux.zBlk_norm_le hcW hB0 hys k (by linarith [hw.1])
        (by linarith [hw.2.1]) hw.2.2.le)
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

theorem zPacket_diffOn {dd : ℤ → ℝ} {c η : ℝ} (hη : 0 < η) (hdd0 : ∀ j, 0 ≤ dd j)
    (hsum : ∀ i : ℕ, ∑ j ∈ dyadicRange (2 ^ i), dd j ≤ c * (2 ^ i : ℝ) ^ (1 / 2 - η)) :
    DifferentiableOn ℂ (zPacket dd) {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} := by
  set ξ := min η 1 with hξ
  have hξ0 : 0 < ξ := lt_min hη one_pos
  have hξ1 : ξ ≤ 1 := min_le_right _ _
  have hξη : ξ < 2 * η := by have := min_le_left η 1; linarith
  have hr0 : 0 ≤ (2 : ℝ) ^ (ξ / 2 - η) := by positivity
  have hr1 : (2 : ℝ) ^ (ξ / 2 - η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left c
  obtain ⟨hs, -⟩ := dyadic_summable
    (f := fun j : ℤ => |dd j| * (1 + |(j : ℝ)|) ^ (-(1 / 2 : ℝ) + ξ / 2))
    (fun j => by positivity) hg (fun i => by
      have e : ∀ j, |dd j| = dd j := fun j => abs_of_nonneg (hdd0 j)
      simp only [e]
      exact rngT_block hξ1 hdd0 (hsum i))
  exact pk_differentiableOn_tsum_pY (by linarith) hs

theorem H_diffOn (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hd : 3 < d) (hQ : 0 < Q)
    (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hη : 0 < η) :
    DifferentiableOn ℂ (fun s => eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s +
      xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s)) {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  have hS : sConst b Q ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hQ _).ne'
  obtain ⟨hM, -⟩ := mMain_strip (D := d / 2) (by linarith) hcW hϑ0 hϑ1 hQ hS
  have hsub : {s : ℂ | 0 < s.re ∧ s.re < 1} ⊆ {s : ℂ | -(1 / 5) < s.re ∧ s.re < 6 / 5} :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hz := (zZero_diffOn (D := d / 2) (ϑ := ϑ) (by linarith) hcW.le
    hspec.heights_mem).mono hsub
  have hp := (zPacket_diffOn hη hspec.dd_nonneg hspec.sumd).mono hsub
  have hg := hspec.lfun.1.differentiableOn (s := {s : ℂ | 0 < s.re ∧ s.re < 1})
  have h := hg.sub (hM.mul ((differentiableOn_const 1).add (hz.add hp)))
  refine h.congr fun s hs => ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, hspec.decomp s hs.1 hs.2]
  ring

theorem pN_diffOn (a : ℕ → ℂ) (N : ℕ) (U : Set ℂ) : DifferentiableOn ℂ (pN a N) U := by
  intro s _
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold pN
  refine DifferentiableAt.fun_sum fun n hn => ?_
  have hn1 := (Finset.mem_Ico.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact (differentiableAt_id.neg.const_cpow (Or.inl hn0)).const_mul _

theorem small_rpow {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ε₀ ^ (1 / A) ≤ y := by
  refine ⟨min 1 (y ^ A), lt_min one_pos (Real.rpow_pos_of_pos hy _), min_le_left _ _, ?_⟩
  calc (min 1 (y ^ A)) ^ (1 / A) ≤ (y ^ A) ^ (1 / A) :=
        Real.rpow_le_rpow (le_of_lt (lt_min one_pos (Real.rpow_pos_of_pos hy _)))
          (min_le_right _ _) (by positivity)
    _ = y := by rw [one_div, Real.rpow_rpow_inv hy.le hA.ne']

theorem mean_hH (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hd : 3 < d) (hQ : 0 < Q) (hcW : 0 < cW) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / (8 * d) ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ ε > 0, ∀ M : ℕ, ∃ N ≥ M, ∀ᶠ T : ℝ in atTop, volume {t ∈ Icc T (2 * T) |
        ∃ z : ℂ, ‖z‖ ≤ r ∧ ε <
          ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (((1 - 1 / d : ℝ) : ℂ) + t * I + z) +
              xFac d Q (((1 - 1 / d : ℝ) : ℂ) + t * I + z) *
                eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - (((1 - 1 / d : ℝ) : ℂ) + t * I + z)) -
            pN X.F N (((1 - 1 / d : ℝ) : ℂ) + t * I + z)‖} ≤ ENNReal.ofReal (ε * T) := by
  have hd0 : 0 < d := by linarith
  have hw0 : 0 < 1 / d := by positivity
  have hw3 : 1 / d < 1 / 3 := by rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  obtain ⟨r₀, δ, hr₀, hr₀d, hδ, hmar⟩ := margins hd hlv
  have e8 : 1 / (8 * d) = 1 / d / 8 := by ring
  have hδ1 : δ ≤ 1 := by
    have h := (hmar (1 - 1 / d) (by linarith) (by linarith)).1
    linarith
  obtain ⟨C, hC0, hC⟩ := block_line_l1 hspec (σ₁ := 1 / (4 * d)) (by positivity)
  obtain ⟨cR, T₁, hR⟩ := refl_bound hspec hlv hd hQ hr₀d hδ
    (fun σ h1 h2 => ⟨(hmar σ h1 h2).2.2.1, (hmar σ h1 h2).2.2.2⟩) hC0 hC
  refine ⟨r₀, hr₀, hr₀d, fun r hr hrr ε hε M => ?_⟩
  set M₀ := K 0 * Q ^ (-(b / 4)) with hM₀
  have hε2 : 0 < ε ^ 2 / 16 := by positivity
  have hA : 0 < 2 * d * (|M₀| + 1) := by positivity
  obtain ⟨ε₀, hε₀, hε₀1, hε₀y⟩ := small_rpow (A := 2 * d) (y := ε ^ 2 / 16 / (2 * d * (|M₀| + 1)))
    (by positivity) (by positivity)
  have hε₀b : 2 * d * M₀ * ε₀ ^ (1 / (2 * d)) ≤ ε ^ 2 / 16 := by
    have hp : 0 ≤ ε₀ ^ (1 / (2 * d)) := by positivity
    have h1 : 2 * d * M₀ ≤ 2 * d * (|M₀| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self M₀]) (by positivity)
    calc 2 * d * M₀ * ε₀ ^ (1 / (2 * d)) ≤ 2 * d * (|M₀| + 1) * ε₀ ^ (1 / (2 * d)) :=
          mul_le_mul_of_nonneg_right h1 hp
      _ ≤ 2 * d * (|M₀| + 1) * (ε ^ 2 / 16 / (2 * d * (|M₀| + 1))) :=
          mul_le_mul_of_nonneg_left hε₀y hA.le
      _ = ε ^ 2 / 16 := by field_simp
  have hτ := tendsto_lin_geom_tail ((2 : ℝ) ^ (-δ))
  have hτ' : Tendsto (fun J : ℕ => Real.sqrt 2 * C * lv.L *
      ∑' j, (((j + J : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ (j + J)) atTop (𝓝 0) := by
    have := hτ.const_mul (Real.sqrt 2 * C * lv.L)
    rwa [mul_zero] at this
  obtain ⟨m, hI, hIM⟩ := ((hτ'.eventually (gt_mem_nhds hε2)).and
    (eventually_ge_atTop (max X.i₀ M))).exists
  have hIi₀ : X.i₀ ≤ m := (le_max_left _ _).trans hIM
  have hIM' : M ≤ m := (le_max_right _ _).trans hIM
  obtain ⟨c, hc⟩ := direct_bound hspec hlv hd hQ hr₀d hδ hδ1
    (fun σ h1 h2 => ⟨(hmar σ h1 h2).1, (hmar σ h1 h2).2.1⟩) hC0 hC hε₀ hε₀1 hIi₀
  refine ⟨2 ^ m + 1, ?_, ?_⟩
  · have := Nat.lt_two_pow_self (n := m)
    omega
  have hev := eventually_rpow_le (c := c + cR) (e := 1 - δ / 2) (by linarith) hε2
  filter_upwards [hev, eventually_ge_atTop (max T₁ 2)] with T hTe hT
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hT₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hab : T - 1 ≤ 2 * T + 1 := by linarith
  set σc : ℝ := 1 - 1 / d with hσc
  have hsub : {s : ℂ | σc - 3 * r < s.re ∧ s.re < σc + 3 * r} ⊆
      {s : ℂ | 0 < s.re ∧ s.re < 1} := by
    intro s hs
    rw [e8] at hr₀d
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hf := ((H_diffOn hspec hd hQ hcW hϑ0 hϑ1 hη).mono hsub).sub
    (pN_diffOn X.F (2 ^ m + 1) _)
  have hB : ∀ σ, σc - 2 * r ≤ σ → σ ≤ σc + 2 * r →
      ∫ u in (T - 1)..(2 * T + 1), ‖(fun s => eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s +
          xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s) - pN X.F (2 ^ m + 1) s)
          ((σ : ℂ) + u * I)‖ ≤ ε ^ 2 * T / 2 := by
    intro σ h1 h2
    have hσa : 1 - 1 / d - 2 * r₀ ≤ σ := by linarith
    have hσb : σ ≤ 1 - 1 / d + 2 * r₀ := by linarith
    obtain ⟨g₁, hg₁i, hg₁, hg₁b⟩ := hc T hT2 σ hσa hσb
    obtain ⟨g₂, hg₂i, hg₂, hg₂b⟩ := hR T hT₁ σ hσa hσb
    have hmono := iint_mono (f := fun u : ℝ => ‖(fun s => eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s +
          xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s) - pN X.F (2 ^ m + 1) s)
          ((σ : ℂ) + u * I)‖) hab (fun u => norm_nonneg _) (hg₁i.add hg₂i) (fun u hu => by
      have e : eFull X.i₀ X.a₀ X.v₀ X.ba X.bv ((σ : ℂ) + u * I) +
          xFac d Q ((σ : ℂ) + u * I) * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - ((σ : ℂ) + u * I)) -
            pN X.F (2 ^ m + 1) ((σ : ℂ) + u * I) =
          (eFull X.i₀ X.a₀ X.v₀ X.ba X.bv ((σ : ℂ) + u * I) -
            pN X.F (2 ^ m + 1) ((σ : ℂ) + u * I)) +
          xFac d Q ((σ : ℂ) + u * I) * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - ((σ : ℂ) + u * I)) := by
        ring
      beta_reduce
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (hg₁ u hu) (hg₂ u hu)))
    rw [intervalIntegral.integral_add hg₁i hg₂i] at hmono
    have k1 : (T + 2) * (2 * d * M₀ * ε₀ ^ (1 / (2 * d))) ≤ (T + 2) * (ε ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hε₀b (by linarith)
    have k2 : (T + 2) * (Real.sqrt 2 * C * lv.L *
        ∑' j, (((j + m : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ (j + m)) ≤ (T + 2) * (ε ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hI.le (by linarith)
    have k5 : 0 ≤ (5 * T - 4) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hmd := measure_disc_le (f := fun s => eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s +
      xFac d Q s * eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - s) - pN X.F (2 ^ m + 1) s)
    hr (by rw [e8] at hr₀d; linarith) hε (by linarith) hf hB
  have e2 : 2 * (ε ^ 2 * T / 2) / ε = ε * T := by field_simp
  rw [e2] at hmd
  exact hmd

end Selberg.ZeroCount
