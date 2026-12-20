module

public import SelbergOrthogonality.ZeroCount.MeanLine

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem sqrt_mul_T_le {T K₀ : ℝ} (hT : 1 ≤ T) :
    Real.sqrt ((T + 2) * K₀) ≤ 2 * Real.sqrt K₀ * T ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_mul (by linarith)]
  have := sqrt_T2_le hT
  have h0 := Real.sqrt_nonneg K₀
  nlinarith

theorem half_le_pow {T δ : ℝ} (hT : 1 ≤ T) (hδ1 : δ ≤ 1) : T ^ (1 / 2 : ℝ) ≤ T ^ (1 - δ / 2) :=
  Real.rpow_le_rpow_of_exponent_le hT (by linarith)

theorem neg2_le_pow {T δ : ℝ} (hT : 1 ≤ T) (hδ1 : δ ≤ 1) : T ^ (-2 : ℝ) ≤ T ^ (1 - δ / 2) :=
  Real.rpow_le_rpow_of_exponent_le hT (by linarith)

theorem direct_bound (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hd : 3 < d) (hQ : 0 < Q) {r₀ δ : ℝ} (hr₀d : r₀ ≤ 1 / (8 * d)) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hmar : ∀ σ : ℝ, 1 - 1 / d - 2 * r₀ ≤ σ → σ ≤ 1 - 1 / d + 2 * r₀ →
        1 / 2 + δ ≤ σ ∧
        (∀ l, max (lv.rho l / 2 - σ + 1 / 2)
            ((1 + lv.eta0) / lv.u l * (lv.rho l / 2 - σ + 1 / 2)) ≤ 1 / 2 - δ))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i (l : Fin lv.L), X.i₀ ≤ i → ∀ x : ℝ, 1 / (4 * d) ≤ x → x ≤ 1 - 1 / (4 * d) →
      ∀ T : ℝ, 1 ≤ T → ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
        ∫ u in (T - 1)..(2 * T + 1),
            ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖ ≤
          C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) {N : ℕ} (hN : X.i₀ ≤ N) :
    ∃ c : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ σ : ℝ, 1 - 1 / d - 2 * r₀ ≤ σ → σ ≤ 1 - 1 / d + 2 * r₀ →
      ∃ g : ℝ → ℝ, IntervalIntegrable g volume (T - 1) (2 * T + 1) ∧
      (∀ u ∈ Icc (T - 1) (2 * T + 1),
        ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv ((σ : ℂ) + (u : ℂ) * I) -
          pN X.F (2 ^ N + 1) ((σ : ℂ) + (u : ℂ) * I)‖ ≤ g u) ∧
      ∫ u in (T - 1)..(2 * T + 1), g u ≤
        (T + 2) * (2 * d * (K 0 * Q ^ (-(b / 4))) * ε₀ ^ (1 / (2 * d))) +
          Real.sqrt 2 * C * lv.L * (T + 2) *
            ∑' j, (((j + N : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ (j + N) +
          c * T ^ (1 - δ / 2) := by
  have hd0 : 0 < d := by linarith
  set σ₁ := 1 / (4 * d) with hσ₁
  have hσ₁0 : 0 < σ₁ := by positivity
  set M := K 0 * Q ^ (-(b / 4)) with hM
  obtain ⟨-, hv₀, hv₀m⟩ := hspec.initial_bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hv₀ 0)
  set P₀ : ℝ := (2 : ℝ) ^ X.i₀ with hP₀
  have hP₀1 : 1 ≤ P₀ := one_le_pow₀ one_le_two
  have hε₀P : ε₀ ≤ P₀ := hε₀1.trans hP₀1
  set B₀ := M * ε₀⁻¹ with hB₀
  set c₁ := 2 * Real.sqrt (8 * Real.pi * P₀ * (P₀ * B₀ ^ 2)) with hc₁
  set c₂ := ∑ i ∈ Finset.Ico X.i₀ N, ∑ _l : Fin lv.L,
    2 * Real.sqrt (8 * Real.pi * (2 * ((2 ^ i : ℕ) : ℝ)) *
      ((2 * ((2 ^ i : ℕ) : ℝ) - ((2 ^ i : ℕ) : ℝ)) * M ^ 2)) with hc₂
  set E₀ := (1 + lv.eta0) / lv.u0 with hE₀
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  obtain ⟨cL, hcL0, hcL⟩ := log_sq_le_rpow (δ := δ / 2) (by positivity) (E := E₀) (by positivity)
  set cB := 3 * 5 ^ lv.k * (|K σ₁| * Q ^ (-(b / 4))) / (1 - (2 : ℝ) ^ (-(lv.u0 * lv.k - 1)))
    with hcB
  have hθ0 : 0 < lv.u0 * lv.k - 1 := by linarith [ku0_gt hlv]
  obtain ⟨hr0', hr1'⟩ := geom_ratio hθ0
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have hcB0 : 0 ≤ cB := div_nonneg (by positivity) (by linarith)
  set c₃ := (lv.L : ℝ) * (Real.sqrt 2 * C * (2 * cL)) with hc₃
  set c₄ := (lv.L : ℝ) * cB with hc₄
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨c₁ + c₂ + c₃ + c₄, fun T hT σ hσa hσb => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hab : T - 1 ≤ 2 * T + 1 := by linarith
  obtain ⟨hσδ, hmarl⟩ := hmar σ hσa hσb
  have e4 : 1 / (4 * d) = 1 / d / 4 := by ring
  have e8 : 1 / (8 * d) = 1 / d / 8 := by ring
  have e2 : 1 / (2 * d) = 1 / d / 2 := by ring
  have hw0 : 0 < 1 / d := by positivity
  have hw3 : 1 / d < 1 / 3 := by rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  have hσ_lo : σ₁ ≤ σ := by rw [hσ₁, e4]; linarith
  have hσ_hi : σ ≤ 1 - σ₁ := by rw [hσ₁, e4]; rw [e8] at hr₀d; linarith
  have h1σ : 1 / (2 * d) ≤ 1 - σ := by rw [e2]; rw [e8] at hr₀d; linarith
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ < 1 := by have : 0 < 1 / (2 * d) := by positivity
                         linarith
  set s : ℝ → ℂ := fun u => (σ : ℂ) + (u : ℂ) * I with hs
  have hsre : ∀ u, (s u).re = σ := fun u => by simp [hs]
  have hid := fun u : ℝ => eFull_sub_pN hspec hN (s := s u)
    (tail_summable hspec hlv hQ hσ₁0 le_rfl (by rw [hsre]; exact hσ_lo) (by rw [hsre]; exact hσ_hi))
    (tail_summable hspec hlv hQ hσ₁0 hN (by rw [hsre]; exact hσ_lo) (by rw [hsre]; exact hσ_hi))
  have hyB : ∀ y, ε₀ ≤ y → y ≤ P₀ → ‖X.v₀ y‖ * y ^ (-σ) ≤ B₀ := by
    intro y hy _
    have h1 : y ^ (-σ) ≤ ε₀ ^ (-σ) := Real.rpow_le_rpow_of_nonpos hε₀ hy (by linarith)
    have h2 : ε₀ ^ (-σ) ≤ ε₀ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 (by linarith)
    rw [Real.rpow_neg_one] at h2
    exact mul_le_mul (hv₀ y) (h1.trans h2) (Real.rpow_nonneg (hε₀.trans_le hy).le _) hM0
  have hB00 : 0 ≤ B₀ := by positivity
  obtain ⟨hA2c, hA2⟩ := mellin_line_l1 hε₀ hε₀P hv₀m hyB hT1
  have hint2 : ∀ u, IntervalIntegrable (fun y : ℝ => X.v₀ y * (y : ℂ) ^ (-(s u))) volume ε₀ P₀ := by
    intro u
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := B₀) ?_
      ((hv₀m.mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable) ?_
    · rw [uIoc_of_le hε₀P]
      exact measure_Ioc_lt_top.ne
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun y hy => ?_
      rw [uIoc_of_le hε₀P] at hy
      have hy0 : 0 < y := hε₀.trans hy.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have : (-(s u)).re = -σ := by simp [hs]
      rw [this]
      exact hyB y hy.1.le hy.2
  set ca := M * ε₀ ^ (1 - σ) / (1 - σ) with hca
  have hA1 : ∀ u, ‖∫ y in (0 : ℝ)..ε₀, X.v₀ y * (y : ℂ) ^ (-(s u))‖ ≤ ca := fun u =>
    (init_small hv₀m hv₀ (u := u) hσ1 hε₀).2
  have hsplit : ∀ u, (∫ y in (0 : ℝ)..P₀, X.v₀ y * (y : ℂ) ^ (-(s u))) =
      (∫ y in (0 : ℝ)..ε₀, X.v₀ y * (y : ℂ) ^ (-(s u))) +
        ∫ y in ε₀..P₀, X.v₀ y * (y : ℂ) ^ (-(s u)) := fun u =>
    (intervalIntegral.integral_add_adjacent_intervals
      (init_small hv₀m hv₀ (u := u) hσ1 hε₀).1 (hint2 u)).symm
  have hcont : ∀ i ∈ Finset.Ico X.i₀ N, ∀ l : Fin lv.L,
      Continuous (fun u : ℝ => ∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)),
          X.bv i l y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))) ∧
        ∫ u in (T - 1)..(2 * T + 1), ‖∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)),
          X.bv i l y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ ≤
        Real.sqrt ((T + 2) * (8 * Real.pi * (2 * ((2 ^ i : ℕ) : ℝ)) *
          ((2 * ((2 ^ i : ℕ) : ℝ) - ((2 ^ i : ℕ) : ℝ)) * M ^ 2))) := by
    intro i hi l
    obtain ⟨-, hbv, hbm⟩ := hspec.block_bound i l (Finset.mem_Ico.mp hi).1
    have hP1 : (1 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    refine mellin_line_l1 (by linarith) (by linarith) hbm (fun y hy _ => ?_) hT1
    have hy0 : 0 < y := by linarith
    calc ‖X.bv i l y‖ * y ^ (-σ) ≤ M * 1 :=
          mul_le_mul (hbv y) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
            (Real.rpow_nonneg hy0.le _) hM0
      _ = M := mul_one M
  have htl := tail_l1 hspec hlv hQ hσ₁0 hC hN hσ_lo hσ_hi (ς := 1) (Or.inl rfl) hT
  simp only [one_mul] at htl
  obtain ⟨htI, htpt, htB⟩ := htl
  set Fn : ℕ → ℝ → ℂ := fun i u => if N ≤ i then ∑ l : Fin lv.L,
    blockE (2 ^ i) (X.ba i l) (X.bv i l) ((σ : ℂ) + (u : ℂ) * I) else 0 with hFn
  set A2 : ℝ → ℂ := fun u => ∫ y in ε₀..P₀, X.v₀ y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))
    with hA2d
  set CS : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ico X.i₀ N, ∑ l : Fin lv.L,
    ‖∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)),
      X.bv i l y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ with hCS
  have hCSc : Continuous CS :=
    continuous_finsetSum _ fun i hi => continuous_finsetSum _ fun l _ => (hcont i hi l).1.norm
  have hmaj : ∀ u ∈ Icc (T - 1) (2 * T + 1),
      ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv ((σ : ℂ) + (u : ℂ) * I) -
          pN X.F (2 ^ N + 1) ((σ : ℂ) + (u : ℂ) * I)‖ ≤
        ca + ‖A2 u‖ + CS u + ∑' i, ‖Fn i u‖ := by
    intro u hu
    have h := hid u
    simp only [hs] at h
    rw [h]
    have hs2 := hsplit u
    simp only [hs] at hs2
    rw [hs2]
    have hA1u := hA1 u
    simp only [hs] at hA1u
    have hcs : ‖∑ i ∈ Finset.Ico X.i₀ N, ∑ l : Fin lv.L,
        ∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)),
          X.bv i l y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ ≤ CS u :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    have htu := htpt u hu
    calc _ ≤ ‖(∫ y in (0 : ℝ)..ε₀, X.v₀ y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))) + A2 u‖ +
          ‖∑ i ∈ Finset.Ico X.i₀ N, ∑ l : Fin lv.L,
            ∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)),
              X.bv i l y * (y : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * I))‖ +
          ‖∑' i, Fn i u‖ := norm_add₃_le
      _ ≤ (ca + ‖A2 u‖) + CS u + ∑' i, ‖Fn i u‖ := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hA1u le_rfl)
  have hgi : IntervalIntegrable (fun u => ca + ‖A2 u‖ + CS u + ∑' i, ‖Fn i u‖) volume
      (T - 1) (2 * T + 1) :=
    ((intervalIntegrable_const.add (hA2c.norm.intervalIntegrable _ _)).add
      (hCSc.intervalIntegrable _ _)).add htI
  have hpow1 : T ^ (1 / 2 : ℝ) ≤ T ^ (1 - δ / 2) := half_le_pow hT1 hδ1
  have hb2 : ∫ u in (T - 1)..(2 * T + 1), ‖A2 u‖ ≤ c₁ * T ^ (1 - δ / 2) := by
    refine hA2.trans ?_
    have h1 : Real.sqrt ((T + 2) * (8 * Real.pi * P₀ * ((P₀ - ε₀) * B₀ ^ 2))) ≤
        Real.sqrt ((T + 2) * (8 * Real.pi * P₀ * (P₀ * B₀ ^ 2))) := by
      gcongr
      linarith
    refine h1.trans ((sqrt_mul_T_le hT1).trans ?_)
    rw [hc₁]
    exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have hb3 : ∫ u in (T - 1)..(2 * T + 1), CS u ≤ c₂ * T ^ (1 - δ / 2) := by
    rw [hCS, intervalIntegral.integral_finsetSum fun i hi =>
      (continuous_finsetSum _ fun l _ => (hcont i hi l).1.norm).intervalIntegrable _ _]
    rw [hc₂, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [intervalIntegral.integral_finsetSum fun l _ => (hcont i hi l).1.norm.intervalIntegrable _ _,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    refine (hcont i hi l).2.trans ((sqrt_mul_T_le hT1).trans ?_)
    exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  set r := (2 : ℝ) ^ (-δ) with hr
  obtain ⟨hr0, hr1⟩ := geom_ratio hδ
  set τ := ∑' j, (((j + N : ℕ) : ℝ) + 1) * r ^ (j + N) with hτ
  have hlevel : ∀ l : Fin lv.L,
      ∑ i ∈ Finset.range (dyIdx (T ^ ((1 + lv.eta0) / lv.u l))),
          (if N ≤ i then C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - σ)) else 0) +
        (T + 2) * (|K σ₁| * Q ^ (-(b / 4)) * (2 * T + 3) ^ lv.k) *
          (T ^ ((1 + lv.eta0) / lv.u l)) ^ (-(lv.u l * lv.k - lv.rho l + σ)) /
            (1 - (2 : ℝ) ^ (-(lv.u l * lv.k - lv.rho l + σ))) ≤
      Real.sqrt 2 * C * (T + 2) * τ + (Real.sqrt 2 * C * (2 * cL) + cB) * T ^ (1 - δ / 2) := by
    intro l
    have hρ : lv.rho l ≤ 1 := by rw [hlv.rho_eq l]; exact min_le_left _ _
    have hA := A_sum_le (E := (1 + lv.eta0) / lv.u l) (β := lv.rho l / 2 - σ) hC0 hT1
      (Φ := fun i => r ^ i) (fun i => by positivity) (fun i _ => by
        rw [hr, ← two_pow_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)) N
    have hS := sum_ind_le_tail hr0.le hr1 N (dyIdx (T ^ ((1 + lv.eta0) / lv.u l)))
    have hn := nsq_le hlv l hT1
    have hL := hcL T hT1
    have hmx : T ^ max (lv.rho l / 2 - σ + 1 / 2)
        ((1 + lv.eta0) / lv.u l * (lv.rho l / 2 - σ + 1 / 2)) ≤ T ^ (1 / 2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (hmarl l)
    have hsq := sqrt_T2_le hT1
    have hprod : T ^ (δ / 2) * (2 * T ^ (1 / 2 : ℝ)) * T ^ (1 / 2 - δ) = 2 * T ^ (1 - δ / 2) := by
      rw [mul_comm (T ^ (δ / 2)), mul_assoc, ← Real.rpow_add hT0, mul_assoc,
        ← Real.rpow_add hT0]
      ring_nf
    have hB := tailB_le hlv l hσ0.le hT1 (c := |K σ₁| * Q ^ (-(b / 4))) (by positivity)
    have hT2 := neg2_le_pow hT1 hδ1
    have hnn : (0 : ℝ) ≤ ((dyIdx (T ^ ((1 + lv.eta0) / lv.u l)) : ℕ) : ℝ) ^ 2 := by positivity
    have hk1 : ((dyIdx (T ^ ((1 + lv.eta0) / lv.u l)) : ℕ) : ℝ) ^ 2 * Real.sqrt (T + 2) *
        T ^ max (lv.rho l / 2 - σ + 1 / 2) ((1 + lv.eta0) / lv.u l * (lv.rho l / 2 - σ + 1 / 2)) ≤
        2 * cL * T ^ (1 - δ / 2) := by
      calc _ ≤ (cL * T ^ (δ / 2)) * (2 * T ^ (1 / 2 : ℝ)) * T ^ (1 / 2 - δ) := by
            gcongr
            exact hn.trans hL
        _ = 2 * cL * T ^ (1 - δ / 2) := by
            linear_combination cL * hprod
    have hS' : (T + 2) * ∑ i ∈ Finset.range (dyIdx (T ^ ((1 + lv.eta0) / lv.u l))),
        (if N ≤ i then ((i : ℝ) + 1) * r ^ i else 0) ≤ (T + 2) * τ :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    have hsC : 0 ≤ Real.sqrt 2 * C := by positivity
    calc _ ≤ Real.sqrt 2 * C * ((T + 2) * τ + 2 * cL * T ^ (1 - δ / 2)) +
          cB * T ^ (1 - δ / 2) := by
          refine add_le_add (hA.trans (mul_le_mul_of_nonneg_left (add_le_add hS' hk1) hsC)) ?_
          refine hB.trans ?_
          rw [hcB]
          exact mul_le_mul_of_nonneg_left hT2 hcB0
      _ = Real.sqrt 2 * C * (T + 2) * τ + (Real.sqrt 2 * C * (2 * cL) + cB) * T ^ (1 - δ / 2) := by
          ring
  have hb4 : ∫ u in (T - 1)..(2 * T + 1), ∑' i, ‖Fn i u‖ ≤
      Real.sqrt 2 * C * lv.L * (T + 2) * τ + (c₃ + c₄) * T ^ (1 - δ / 2) := by
    refine htB.trans ((Finset.sum_le_sum fun l _ => hlevel l).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₃, hc₄]
    ring
  have hca : ca ≤ 2 * d * M * ε₀ ^ (1 / (2 * d)) := by
    rw [hca]
    have h1 : ε₀ ^ (1 - σ) ≤ ε₀ ^ (1 / (2 * d)) :=
      Real.rpow_le_rpow_of_exponent_ge hε₀ hε₀1 h1σ
    have h2 : 1 / (1 - σ) ≤ 2 * d := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left h1σ (by positivity : (0 : ℝ) ≤ 2 * d)
      rw [show 2 * d * (1 / (2 * d)) = 1 by field_simp] at this
      linarith
    calc M * ε₀ ^ (1 - σ) / (1 - σ) = M * ε₀ ^ (1 - σ) * (1 / (1 - σ)) := by ring
      _ ≤ M * ε₀ ^ (1 / (2 * d)) * (2 * d) := by
          gcongr
      _ = 2 * d * M * ε₀ ^ (1 / (2 * d)) := by ring
  refine ⟨fun u => ca + ‖A2 u‖ + CS u + ∑' i, ‖Fn i u‖, hgi, hmaj, ?_⟩
  show ∫ u in (T - 1)..(2 * T + 1), (ca + ‖A2 u‖ + CS u + ∑' i, ‖Fn i u‖) ≤ _
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add
      (hA2c.norm.intervalIntegrable _ _)).add (hCSc.intervalIntegrable _ _)) htI,
    intervalIntegral.integral_add (intervalIntegrable_const.add
      (hA2c.norm.intervalIntegrable _ _)) (hCSc.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (hA2c.norm.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul,
    show 2 * T + 1 - (T - 1) = T + 2 by ring]
  calc (T + 2) * ca + (∫ u in (T - 1)..(2 * T + 1), ‖A2 u‖) +
        (∫ u in (T - 1)..(2 * T + 1), CS u) +
          ∫ u in (T - 1)..(2 * T + 1), ∑' i, ‖Fn i u‖ ≤
        (T + 2) * (2 * d * M * ε₀ ^ (1 / (2 * d))) + c₁ * T ^ (1 - δ / 2) +
        c₂ * T ^ (1 - δ / 2) +
        (Real.sqrt 2 * C * lv.L * (T + 2) * τ + (c₃ + c₄) * T ^ (1 - δ / 2)) :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hca (by linarith)) hb2)
          hb3) hb4
    _ = _ := by ring

end Selberg.ZeroCount
