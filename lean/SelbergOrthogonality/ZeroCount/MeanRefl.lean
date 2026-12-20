module

public import SelbergOrthogonality.ZeroCount.MeanDirect
public import SelbergOrthogonality.ZeroCount.ChosenXFac

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem sum_ind_le_sq {Φ : ℝ} (hΦ : 0 ≤ Φ) (J n : ℕ) :
    ∑ i ∈ Finset.range n, (if J ≤ i then ((i : ℝ) + 1) * Φ else 0) ≤ (n : ℝ) ^ 2 * Φ := by
  have h : ∀ i ∈ Finset.range n, (if J ≤ i then ((i : ℝ) + 1) * Φ else 0) ≤ (n : ℝ) * Φ := by
    intro i hi
    have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
    have hi'' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
    split_ifs
    · exact mul_le_mul_of_nonneg_right hi'' hΦ
    · positivity
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem rpow_mul4_le {T a b c e x : ℝ} (hT : 1 ≤ T) (h : a + b + c + e ≤ x) :
    T ^ a * T ^ b * T ^ c * T ^ e ≤ T ^ x := by
  have hT0 : 0 < T := by linarith
  rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le hT h

theorem refl_bound (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hd : 3 < d) (hQ : 0 < Q) {r₀ δ : ℝ} (hr₀d : r₀ ≤ 1 / (8 * d)) (hδ : 0 < δ)
    (hmar : ∀ σ : ℝ, 1 - 1 / d - 2 * r₀ ≤ σ → σ ≤ 1 - 1 / d + 2 * r₀ →
        (∀ l, d * (1 / 2 - σ) + max (lv.rho l / 2 - (1 - σ) + 1 / 2)
            ((1 + lv.eta0) / lv.u l * (lv.rho l / 2 - (1 - σ) + 1 / 2)) ≤ 1 / 2 - δ) ∧
        d * (1 / 2 - σ) + 1 / 2 ≤ -δ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i (l : Fin lv.L), X.i₀ ≤ i → ∀ x : ℝ, 1 / (4 * d) ≤ x → x ≤ 1 - 1 / (4 * d) →
      ∀ T : ℝ, 1 ≤ T → ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
        ∫ u in (T - 1)..(2 * T + 1),
            ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖ ≤
          C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x))) :
    ∃ c T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → ∀ σ : ℝ, 1 - 1 / d - 2 * r₀ ≤ σ → σ ≤ 1 - 1 / d + 2 * r₀ →
      ∃ g : ℝ → ℝ, IntervalIntegrable g volume (T - 1) (2 * T + 1) ∧
      (∀ u ∈ Icc (T - 1) (2 * T + 1), ‖xFac d Q ((σ : ℂ) + (u : ℂ) * I) *
          eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - ((σ : ℂ) + (u : ℂ) * I))‖ ≤ g u) ∧
      ∫ u in (T - 1)..(2 * T + 1), g u ≤ c * T ^ (1 - δ / 2) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨Cx, T₀, hCx, hT₀, hx⟩ := xFac_bound hd0 hQ
  set σ₁ := 1 / (4 * d) with hσ₁
  have hσ₁0 : 0 < σ₁ := by positivity
  set E₀ := (1 + lv.eta0) / lv.u0 with hE₀
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hη : 0 < 1 + lv.eta0 := by linarith [hlv.eta0_pos]
  obtain ⟨cL, hcL0, hcL⟩ := log_sq_le_rpow (δ := δ / 2) (by positivity) (E := E₀) (by positivity)
  have hθ0 : 0 < lv.u0 * lv.k - 1 := by linarith [ku0_gt hlv]
  obtain ⟨hr0', hr1'⟩ := geom_ratio hθ0
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  set cB := 3 * 5 ^ lv.k * (|K σ₁| * Q ^ (-(b / 4))) / (1 - (2 : ℝ) ^ (-(lv.u0 * lv.k - 1)))
    with hcB
  have hcB0 : 0 ≤ cB := div_nonneg (by positivity) (by linarith)
  set c₀ := |K σ₁| * Q ^ (-(b / 4)) * (2 : ℝ) ^ X.i₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set Cw := Cx * (2 : ℝ) ^ d with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  refine ⟨Cw * (3 * (1 + c₀) + lv.L * (Real.sqrt 2 * C * (3 * cL + 2 * cL) + cB)),
    max 2 (T₀ + 1), fun T hT σ hσa hσb => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTT₀ : T₀ + 1 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hab : T - 1 ≤ 2 * T + 1 := by linarith
  obtain ⟨hml, hm4⟩ := hmar σ hσa hσb
  have e4 : 1 / (4 * d) = 1 / d / 4 := by ring
  have e8 : 1 / (8 * d) = 1 / d / 8 := by ring
  have hw0 : 0 < 1 / d := by positivity
  have hw3 : 1 / d < 1 / 3 := by rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  rw [e8] at hr₀d
  have hσh : 1 / 2 ≤ σ := by linarith
  have hσ1 : σ ≤ 1 := by linarith
  have hx_lo : σ₁ ≤ 1 - σ := by rw [hσ₁, e4]; linarith
  have hx_hi : 1 - σ ≤ 1 - σ₁ := by rw [hσ₁, e4]; linarith
  set e := d * (1 / 2 - σ) with he
  have he0 : e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le (by linarith)
  have hxf : ∀ u ∈ Icc (T - 1) (2 * T + 1),
      ‖xFac d Q ((σ : ℂ) + (u : ℂ) * I)‖ ≤ Cw * T ^ e := by
    intro u hu
    have hu0 : 0 < T - 1 := by linarith
    have h1 := hx σ u hσh hσ1 (by linarith [hu.1])
    have h2 : u ^ e ≤ (T - 1) ^ e := Real.rpow_le_rpow_of_nonpos hu0 hu.1 he0
    have h3 : (T - 1) ^ e ≤ (T / 2) ^ e :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he0
    have h4 : (T / 2) ^ e ≤ T ^ e * (2 : ℝ) ^ d := by
      rw [Real.div_rpow hT0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        (by positivity)
      have : d * (1 / 2 - σ) = -(d * (σ - 3 / 2)) - d := by ring
      have h5 : d * (σ - 3 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le (by linarith)
      rw [he, this]
      linarith
    calc _ ≤ Cx * u ^ e := h1
      _ ≤ Cx * (T ^ e * (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hCx.le
      _ = Cw * T ^ e := by rw [hCw]; ring
  have hrefl : ∀ u : ℝ, 1 - ((σ : ℂ) + (u : ℂ) * I) =
      ((1 - σ : ℝ) : ℂ) + ((-1 * u : ℝ) : ℂ) * I := by
    intro u
    push_cast
    ring
  have htl := tail_l1 hspec hlv hQ hσ₁0 hC le_rfl hx_lo hx_hi (ς := -1) (Or.inr rfl) hT2
  obtain ⟨htI, htpt, htB⟩ := htl
  set Fn : ℕ → ℝ → ℂ := fun i u => if X.i₀ ≤ i then ∑ l : Fin lv.L,
    blockE (2 ^ i) (X.ba i l) (X.bv i l) (((1 - σ : ℝ) : ℂ) + ((-1 * u : ℝ) : ℂ) * I) else 0
    with hFn
  have hef : ∀ u ∈ Icc (T - 1) (2 * T + 1),
      ‖eFull X.i₀ X.a₀ X.v₀ X.ba X.bv (1 - ((σ : ℂ) + (u : ℂ) * I))‖ ≤
        1 + c₀ + ∑' i, ‖Fn i u‖ := by
    intro u hu
    rw [hrefl u]
    have hre : (((1 - σ : ℝ) : ℂ) + ((-1 * u : ℝ) : ℂ) * I).re = 1 - σ := by simp
    have hz := hspec.efirst σ₁ hσ₁0 _ (by rw [hre]; exact hx_lo) (by rw [hre]; exact hx_hi)
    rw [hre, show 1 - (1 - σ) = σ by ring] at hz
    have hp : ((2 : ℝ) ^ X.i₀) ^ σ ≤ (2 : ℝ) ^ X.i₀ := by
      calc ((2 : ℝ) ^ X.i₀) ^ σ ≤ ((2 : ℝ) ^ X.i₀) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hσ1
        _ = _ := Real.rpow_one _
    have hz' : ‖eZero X.i₀ X.a₀ X.v₀ (((1 - σ : ℝ) : ℂ) + ((-1 * u : ℝ) : ℂ) * I)‖ ≤ c₀ := by
      refine hz.trans ?_
      calc K σ₁ * Q ^ (-(b / 4)) * ((2 : ℝ) ^ X.i₀) ^ σ ≤
            |K σ₁| * Q ^ (-(b / 4)) * ((2 : ℝ) ^ X.i₀) ^ σ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hQ0.le)
              (by positivity)
        _ ≤ c₀ := mul_le_mul_of_nonneg_left hp (by positivity)
    have htu := htpt u hu
    rw [eFull]
    calc _ ≤ ‖(1 : ℂ) + eZero X.i₀ X.a₀ X.v₀ (((1 - σ : ℝ) : ℂ) + ((-1 * u : ℝ) : ℂ) * I)‖ +
          ‖∑' i, Fn i u‖ := norm_add_le _ _
      _ ≤ (1 + c₀) + ∑' i, ‖Fn i u‖ :=
          add_le_add ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) htu
  set W := Cw * T ^ e with hW
  have hTe0 : 0 ≤ T ^ e := by positivity
  have hW0 : 0 ≤ W := by positivity
  have hgi : IntervalIntegrable (fun u => W * (1 + c₀ + ∑' i, ‖Fn i u‖)) volume
      (T - 1) (2 * T + 1) :=
    (intervalIntegrable_const.add htI).const_mul W
  have hlevel : ∀ l : Fin lv.L, T ^ e *
      (∑ i ∈ Finset.range (dyIdx (T ^ ((1 + lv.eta0) / lv.u l))),
          (if X.i₀ ≤ i then C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - (1 - σ))) else 0) +
        (T + 2) * (|K σ₁| * Q ^ (-(b / 4)) * (2 * T + 3) ^ lv.k) *
          (T ^ ((1 + lv.eta0) / lv.u l)) ^ (-(lv.u l * lv.k - lv.rho l + (1 - σ))) /
            (1 - (2 : ℝ) ^ (-(lv.u l * lv.k - lv.rho l + (1 - σ))))) ≤
      (Real.sqrt 2 * C * (3 * cL + 2 * cL) + cB) * T ^ (1 - δ / 2) := by
    intro l
    set β := lv.rho l / 2 - (1 - σ) with hβ
    set E := (1 + lv.eta0) / lv.u l with hE
    have hΦ0 : 0 ≤ T ^ max β 0 := by positivity
    have hA := A_sum_le (E := E) (β := β) hC0 hT1 (Φ := fun _ => T ^ max β 0) (fun _ => hΦ0)
      (fun i hi => by
        have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
        calc ((2 : ℝ) ^ i) ^ β ≤ ((2 : ℝ) ^ i) ^ max β 0 :=
              Real.rpow_le_rpow_of_exponent_le h2i (le_max_left _ _)
          _ ≤ T ^ max β 0 := Real.rpow_le_rpow (by positivity) hi (le_max_right _ _)) X.i₀
    have hS := sum_ind_le_sq hΦ0 X.i₀ (dyIdx (T ^ E))
    have hn := (nsq_le hlv l hT1).trans (hcL T hT1)
    have hB := tailB_le hlv l (x := 1 - σ) (by linarith) hT1 (c := |K σ₁| * Q ^ (-(b / 4)))
      (by positivity)
    have hsq := sqrt_T2_le hT1
    have hmx := hml l
    have hmaxβ : e + max β 0 ≤ -δ := by
      rcases le_total β 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]
        have := le_max_left (β + 1 / 2) (E * (β + 1 / 2))
        linarith
    set n2 := ((dyIdx (T ^ E) : ℕ) : ℝ) ^ 2 with hn2
    have hn20 : 0 ≤ n2 := by positivity
    set mx := max (β + 1 / 2) (E * (β + 1 / 2)) with hmxd
    have hb : T ^ e * ((T + 2) * (n2 * T ^ max β 0)) ≤ 3 * cL * T ^ (1 - δ / 2) := by
      have h1 : (T + 2) * (n2 * T ^ max β 0) ≤ (3 * T) * ((cL * T ^ (δ / 2)) * T ^ max β 0) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hn hΦ0) (mul_nonneg hn20 hΦ0)
          (by linarith)
      calc T ^ e * ((T + 2) * (n2 * T ^ max β 0)) ≤
            T ^ e * ((3 * T) * ((cL * T ^ (δ / 2)) * T ^ max β 0)) :=
            mul_le_mul_of_nonneg_left h1 hTe0
        _ = 3 * cL * (T ^ e * T ^ (1 : ℝ) * T ^ (δ / 2) * T ^ max β 0) := by
            rw [Real.rpow_one]; ring
        _ ≤ 3 * cL * T ^ (1 - δ / 2) :=
            mul_le_mul_of_nonneg_left (rpow_mul4_le hT1 (by linarith)) (by positivity)
    have hc : T ^ e * (n2 * Real.sqrt (T + 2) * T ^ mx) ≤ 2 * cL * T ^ (1 - δ / 2) := by
      have h1 : n2 * Real.sqrt (T + 2) * T ^ mx ≤
          (cL * T ^ (δ / 2)) * (2 * T ^ (1 / 2 : ℝ)) * T ^ mx :=
        mul_le_mul_of_nonneg_right (mul_le_mul hn hsq (Real.sqrt_nonneg _) (by positivity))
          (by positivity)
      calc T ^ e * (n2 * Real.sqrt (T + 2) * T ^ mx) ≤
            T ^ e * ((cL * T ^ (δ / 2)) * (2 * T ^ (1 / 2 : ℝ)) * T ^ mx) :=
            mul_le_mul_of_nonneg_left h1 hTe0
        _ = 2 * cL * (T ^ e * T ^ (δ / 2) * T ^ (1 / 2 : ℝ) * T ^ mx) := by ring
        _ ≤ 2 * cL * T ^ (1 - δ / 2) :=
            mul_le_mul_of_nonneg_left (rpow_mul4_le hT1 (by linarith)) (by positivity)
    have hd' : T ^ e * (cB * T ^ (-2 : ℝ)) ≤ cB * T ^ (1 - δ / 2) := by
      calc T ^ e * (cB * T ^ (-2 : ℝ)) = cB * (T ^ e * T ^ (-2 : ℝ)) := by ring
        _ ≤ cB * T ^ (1 - δ / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hcB0
          rw [← Real.rpow_add hT0]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hsC : 0 ≤ Real.sqrt 2 * C := by positivity
    have hA' := hA.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hS (by linarith)) le_rfl) hsC)
    calc _ ≤ T ^ e * (Real.sqrt 2 * C * ((T + 2) * (n2 * T ^ max β 0) +
            n2 * Real.sqrt (T + 2) * T ^ mx) + cB * T ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hA' hB) hTe0
      _ = Real.sqrt 2 * C * (T ^ e * ((T + 2) * (n2 * T ^ max β 0))) +
            Real.sqrt 2 * C * (T ^ e * (n2 * Real.sqrt (T + 2) * T ^ mx)) +
            T ^ e * (cB * T ^ (-2 : ℝ)) := by ring
      _ ≤ Real.sqrt 2 * C * (3 * cL * T ^ (1 - δ / 2)) +
            Real.sqrt 2 * C * (2 * cL * T ^ (1 - δ / 2)) + cB * T ^ (1 - δ / 2) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb hsC)
            (mul_le_mul_of_nonneg_left hc hsC)) hd'
      _ = (Real.sqrt 2 * C * (3 * cL + 2 * cL) + cB) * T ^ (1 - δ / 2) := by ring
  have hlev_sum : T ^ e * ∫ u in (T - 1)..(2 * T + 1), ∑' i, ‖Fn i u‖ ≤
      lv.L * ((Real.sqrt 2 * C * (3 * cL + 2 * cL) + cB) * T ^ (1 - δ / 2)) := by
    refine (mul_le_mul_of_nonneg_left htB hTe0).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ => hlevel l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha : T ^ e * (T + 2) ≤ 3 * T ^ (1 - δ / 2) := by
    calc T ^ e * (T + 2) ≤ T ^ e * (3 * T ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (by linarith) hTe0
      _ = 3 * T ^ (e + 1) := by rw [Real.rpow_add hT0]; ring
      _ ≤ 3 * T ^ (1 - δ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
            (by norm_num)
  refine ⟨fun u => W * (1 + c₀ + ∑' i, ‖Fn i u‖), hgi, fun u hu => ?_, ?_⟩
  · show _ ≤ W * (1 + c₀ + ∑' i, ‖Fn i u‖)
    rw [norm_mul]
    exact mul_le_mul (hxf u hu) (hef u hu) (norm_nonneg _) hW0
  show ∫ u in (T - 1)..(2 * T + 1), W * (1 + c₀ + ∑' i, ‖Fn i u‖) ≤ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const htI,
    intervalIntegral.integral_const, smul_eq_mul,
    show 2 * T + 1 - (T - 1) = T + 2 by ring]
  calc W * ((T + 2) * (1 + c₀) + ∫ u in (T - 1)..(2 * T + 1), ∑' i, ‖Fn i u‖)
      = Cw * ((T ^ e * (T + 2)) * (1 + c₀) +
          T ^ e * ∫ u in (T - 1)..(2 * T + 1), ∑' i, ‖Fn i u‖) := by rw [hW]; ring
    _ ≤ Cw * ((3 * T ^ (1 - δ / 2)) * (1 + c₀) +
          lv.L * ((Real.sqrt 2 * C * (3 * cL + 2 * cL) + cB) * T ^ (1 - δ / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
          hlev_sum) hCw0
    _ = _ := by ring

end Selberg.ZeroCount
