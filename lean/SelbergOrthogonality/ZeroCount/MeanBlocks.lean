module

public import SelbergOrthogonality.ZeroCount.MeanAux

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem sqrt_block_le (c m ℓ T P e : ℝ) (hℓ : 0 ≤ ℓ) (hT : 0 ≤ T + 2) (hTP : 0 ≤ T + P)
    (hP : 0 < P) :
    Real.sqrt ((T + 2) * (c * m ^ 2 * ℓ ^ 2 * (T + P) * P ^ (2 * e))) ≤
      Real.sqrt (max c 0) * |m| * ℓ * Real.sqrt (T + 2) * (Real.sqrt (T + P) * P ^ e) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hPe : (P ^ e) ^ 2 = P ^ (2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    ring_nf
  have e1 : (Real.sqrt (max c 0) * |m| * ℓ * Real.sqrt (T + 2) * (Real.sqrt (T + P) * P ^ e)) ^ 2 =
      max c 0 * m ^ 2 * ℓ ^ 2 * (T + 2) * (T + P) * P ^ (2 * e) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), sq_abs,
      Real.sq_sqrt hT, Real.sq_sqrt hTP, hPe]
    ring
  rw [e1]
  have hrest : 0 ≤ m ^ 2 * ℓ ^ 2 * (T + 2) * (T + P) * P ^ (2 * e) := by positivity
  have := mul_le_mul_of_nonneg_right (le_max_left c 0) hrest
  nlinarith [this]

theorem block_line_l1 (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (l : Fin lv.L), X.i₀ ≤ i → ∀ x : ℝ, σ₁ ≤ x → x ≤ 1 - σ₁ →
      ∀ T : ℝ, 1 ≤ T → ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
        ∫ u in (T - 1)..(2 * T + 1),
            ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖ ≤
          C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)) := by
  have hex := fun l : Fin lv.L => block_l1 (K := K 0) (ρ := lv.rho l) hσ₁
  choose Cf hCf using hex
  set M := K 0 * Q ^ (-(b / 4)) with hM
  set C := |M| * ∑ l : Fin lv.L, Real.sqrt (max (Cf l) 0) with hC
  refine ⟨C, by positivity, fun i l hi x hx1 hx2 T hT ς hς => ?_⟩
  obtain ⟨hba, hbv, hbm⟩ := hspec.block_bound i l hi
  obtain ⟨hcard, hvol⟩ := hspec.block_support i l hi
  have hP1 : (1 : ℕ) ≤ 2 ^ i := Nat.one_le_two_pow
  have hcast : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
  have ha' : ∀ n, ‖X.ba i l n‖ ≤ M * Real.log (2 * ((2 ^ i : ℕ) : ℝ)) := by
    intro n; rw [hcast]; exact hba n
  have hcard' : (((Finset.Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => X.ba i l n ≠ 0).card : ℝ) ≤
      K 0 * ((2 ^ i : ℕ) : ℝ) ^ lv.rho l := by rw [hcast]; exact hcard
  have hvol' : volume.real ({y | X.bv i l y ≠ 0} ∩ Set.Icc ((2 ^ i : ℕ) : ℝ) (2 * ((2 ^ i : ℕ) : ℝ))) ≤
      K 0 * ((2 ^ i : ℕ) : ℝ) ^ lv.rho l := by rw [hcast]; exact hvol
  obtain ⟨h1, h2⟩ := hCf l (2 ^ i) hP1 (X.ba i l) (X.bv i l) M hbm ha' hcard' hbv hvol' x hx1 hx2 T hT
  have hraw : ∫ u in (T - 1)..(2 * T + 1),
      ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖ ≤
      Real.sqrt ((T + 2) * (Cf l * M ^ 2 * Real.log (2 * ((2 ^ i : ℕ) : ℝ)) ^ 2 *
        (T + ((2 ^ i : ℕ) : ℝ)) * ((2 ^ i : ℕ) : ℝ) ^ (lv.rho l - 2 * x))) := by
    rcases hς with rfl | rfl
    · simpa using h1
    · simpa using h2
  rw [hcast] at hraw
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hℓ : Real.log (2 * 2 ^ i) = ((i : ℝ) + 1) * Real.log 2 := by
    rw [← pow_succ', Real.log_pow]; push_cast; ring
  have hℓ0 : 0 ≤ Real.log (2 * (2 : ℝ) ^ i) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    linarith)
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hℓi : Real.log (2 * (2 : ℝ) ^ i) ≤ (i : ℝ) + 1 := by
    rw [hℓ]
    have : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    nlinarith [Real.log_pos one_lt_two]
  rw [show lv.rho l - 2 * x = 2 * (lv.rho l / 2 - x) by ring] at hraw
  have hs := sqrt_block_le (Cf l) M (Real.log (2 * (2 : ℝ) ^ i)) T (2 ^ i) (lv.rho l / 2 - x)
    hℓ0 (by linarith) (by positivity) hP0
  have hCl : Real.sqrt (max (Cf l) 0) ≤ ∑ l : Fin lv.L, Real.sqrt (max (Cf l) 0) :=
    Finset.single_le_sum (f := fun l => Real.sqrt (max (Cf l) 0))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ l)
  refine hraw.trans (hs.trans ?_)
  have hX0 : 0 ≤ Real.sqrt (T + 2) * (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)) := by
    positivity
  calc Real.sqrt (max (Cf l) 0) * |M| * Real.log (2 * 2 ^ i) * Real.sqrt (T + 2) *
        (Real.sqrt (T + 2 ^ i) * (2 ^ i) ^ (lv.rho l / 2 - x))
      = (Real.sqrt (max (Cf l) 0) * |M|) * Real.log (2 * 2 ^ i) *
        (Real.sqrt (T + 2) * (Real.sqrt (T + 2 ^ i) * (2 ^ i) ^ (lv.rho l / 2 - x))) := by ring
    _ ≤ C * ((i : ℝ) + 1) *
        (Real.sqrt (T + 2) * (Real.sqrt (T + 2 ^ i) * (2 ^ i) ^ (lv.rho l / 2 - x))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hℓi hℓ0 (by positivity)) hX0
        rw [hC, mul_comm |M|]
        exact mul_le_mul_of_nonneg_right hCl (abs_nonneg _)
    _ = C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
        (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)) := by ring

theorem block_pt (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hQ : 0 < Q) {σ₁ : ℝ}
    (hσ₁ : 0 < σ₁) {i : ℕ} {l : Fin lv.L} (hi : X.i₀ ≤ i) {x t : ℝ} (hx1 : σ₁ ≤ x)
    (hx2 : x ≤ 1 - σ₁) :
    ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + (t : ℂ) * I)‖ ≤
      |K σ₁| * Q ^ (-(b / 4)) * (2 + |t|) ^ lv.k *
        ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) := by
  have hre : ((x : ℂ) + (t : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (t : ℂ) * I).im = t := by simp
  have h := hspec.etail σ₁ hσ₁ i l hi ((x : ℂ) + (t : ℂ) * I) (by rw [hre]; exact hx1)
    (by rw [hre]; exact hx2)
  rw [hre, him] at h
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  set z := (2 + |t|) * ((2 : ℝ) ^ i) ^ (-lv.u l) with hz
  have hz0 : 0 ≤ z := by positivity
  have hm : min 1 (z ^ lv.k) ≤ z ^ lv.k := min_le_right _ _
  have hm0 : 0 ≤ min 1 (z ^ lv.k) := le_min zero_le_one (by positivity)
  have hPe : 0 ≤ ((2 : ℝ) ^ i) ^ (lv.rho l - x) := by positivity
  have h1 : K σ₁ * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) * min 1 (z ^ lv.k) ≤
      |K σ₁| * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) * z ^ lv.k := by
    have ha : K σ₁ * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) ≤
        |K σ₁| * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) := by
      gcongr
      exact le_abs_self _
    calc K σ₁ * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) * min 1 (z ^ lv.k)
        ≤ |K σ₁| * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) * min 1 (z ^ lv.k) :=
          mul_le_mul_of_nonneg_right ha hm0
      _ ≤ |K σ₁| * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) * z ^ lv.k :=
          mul_le_mul_of_nonneg_left hm (by positivity)
  have e : ((2 : ℝ) ^ i) ^ (lv.rho l - x) * z ^ lv.k =
      (2 + |t|) ^ lv.k * ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) := by
    rw [hz, mul_pow, ← Real.rpow_mul_natCast hP0.le, mul_left_comm, ← Real.rpow_add hP0]
    congr 2
    ring
  calc ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + (t : ℂ) * I)‖
      ≤ |K σ₁| * Q ^ (-(b / 4)) * ((2 : ℝ) ^ i) ^ (lv.rho l - x) * z ^ lv.k := h.trans h1
    _ = |K σ₁| * Q ^ (-(b / 4)) * (2 + |t|) ^ lv.k *
        ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) := by
        rw [mul_assoc (|K σ₁| * Q ^ (-(b / 4))), e]
        ring

theorem ku0_gt (hlv : LevelProps d b lv) : 1 < lv.u0 * lv.k := by
  have hu0 : 0 < lv.u0 := by linarith [hlv.u0_range.1]
  have hη := hlv.eta0_pos
  have hk := hlv.k_large
  have h1 : (1 + lv.eta0) / lv.u0 < lv.k * lv.eta0 - 3 := by linarith
  rw [div_lt_iff₀ hu0] at h1
  nlinarith

theorem theta_pos (hlv : LevelProps d b lv) (l : Fin lv.L) {x : ℝ} (hx : 0 ≤ x) :
    lv.u0 * lv.k - 1 ≤ lv.u l * lv.k - lv.rho l + x := by
  have hρ : lv.rho l ≤ 1 := by rw [hlv.rho_eq l]; exact min_le_left _ _
  have hk : (0 : ℝ) ≤ lv.k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (hlv.u_ge l) hk
  linarith

theorem level_tail (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {C : ℝ}
    (hC : ∀ i (l : Fin lv.L), X.i₀ ≤ i → ∀ x : ℝ, σ₁ ≤ x → x ≤ 1 - σ₁ →
      ∀ T : ℝ, 1 ≤ T → ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
        ∫ u in (T - 1)..(2 * T + 1),
            ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖ ≤
          C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)))
    (l : Fin lv.L) {J : ℕ} (hJ : X.i₀ ≤ J) {x : ℝ} (hx1 : σ₁ ≤ x) (hx2 : x ≤ 1 - σ₁) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun i => ∫ u in (T - 1)..(2 * T + 1), ‖if J ≤ i then
        blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0‖) ∧
      ∑' i, ∫ u in (T - 1)..(2 * T + 1), ‖if J ≤ i then
        blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I) else 0‖ ≤
      ∑ i ∈ Finset.range (dyIdx (T ^ ((1 + lv.eta0) / lv.u l))),
          (if J ≤ i then C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
            (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ (lv.rho l / 2 - x)) else 0) +
        (T + 2) * (|K σ₁| * Q ^ (-(b / 4)) * (2 * T + 3) ^ lv.k) *
          (T ^ ((1 + lv.eta0) / lv.u l)) ^ (-(lv.u l * lv.k - lv.rho l + x)) /
            (1 - (2 : ℝ) ^ (-(lv.u l * lv.k - lv.rho l + x))) := by
  have hx0 : 0 ≤ x := by linarith
  have hθ : 0 < lv.u l * lv.k - lv.rho l + x := by
    linarith [theta_pos hlv l hx0, ku0_gt hlv]
  have hT0 : 0 < T := by linarith
  have hab : T - 1 ≤ 2 * T + 1 := by linarith
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  set c := (T + 2) * (|K σ₁| * Q ^ (-(b / 4)) * (2 * T + 3) ^ lv.k) with hc
  have hc0 : 0 ≤ c := by positivity
  refine split_sum hθ (by positivity) hc0 (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · exact intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  · split_ifs with h
    · exact hC i l (hJ.trans h) x hx1 hx2 T (by linarith) ς hς
    · simp
  · split_ifs with h
    · have hpt : ∀ u ∈ uIoc (T - 1) (2 * T + 1),
          ‖‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + ((ς * u : ℝ) : ℂ) * I)‖‖ ≤
            |K σ₁| * Q ^ (-(b / 4)) * (2 * T + 3) ^ lv.k *
              ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) := by
        intro u hu
        rw [uIoc_of_le hab] at hu
        rw [norm_norm]
        refine (block_pt hspec hQ hσ₁ (hJ.trans h) hx1 hx2).trans ?_
        have hu0 : 0 ≤ u := by linarith [hu.1]
        have habs : |ς * u| = u := by
          rcases hς with rfl | rfl
          · simp [abs_of_nonneg hu0]
          · simp [abs_of_nonneg hu0]
        rw [habs]
        have h23 : 2 + u ≤ 2 * T + 3 := by linarith [hu.2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h23 _) (by positivity)) (by positivity)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [show 2 * T + 1 - (T - 1) = T + 2 by ring, abs_of_pos (by linarith : (0 : ℝ) < T + 2)] at hb
      refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb).trans (le_of_eq ?_))
      rw [hc]
      ring
    · simp only [norm_zero, intervalIntegral.integral_zero]
      positivity

theorem A_sum_le {C T E β : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T) {Φ : ℕ → ℝ} (hΦ0 : ∀ i, 0 ≤ Φ i)
    (hΦ : ∀ i : ℕ, (2 : ℝ) ^ i ≤ T → ((2 : ℝ) ^ i) ^ β ≤ Φ i) (J : ℕ) :
    ∑ i ∈ Finset.range (dyIdx (T ^ E)),
        (if J ≤ i then C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
          (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ β) else 0) ≤
      Real.sqrt 2 * C * ((T + 2) * ∑ i ∈ Finset.range (dyIdx (T ^ E)),
          (if J ≤ i then ((i : ℝ) + 1) * Φ i else 0) +
        (dyIdx (T ^ E) : ℝ) ^ 2 * Real.sqrt (T + 2) * T ^ max (β + 1 / 2) (E * (β + 1 / 2))) := by
  set n := dyIdx (T ^ E)
  set a := T ^ max (β + 1 / 2) (E * (β + 1 / 2)) with ha
  have ha0 : 0 ≤ a := by positivity
  have hsq : 0 ≤ Real.sqrt (T + 2) := Real.sqrt_nonneg _
  have hterm : ∀ i ∈ Finset.range n,
      (if J ≤ i then C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
          (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ β) else 0) ≤
        Real.sqrt 2 * C * ((T + 2) * (if J ≤ i then ((i : ℝ) + 1) * Φ i else 0) +
          ((i : ℝ) + 1) * Real.sqrt (T + 2) * a) := by
    intro i hi
    have hiP := pow_le_of_lt_dyIdx (Finset.mem_range.mp hi)
    have hm := sqrt_mix (β := β) (Φ := Φ i) hT (by positivity : (0 : ℝ) < 2 ^ i) hiP (hΦ0 i) (hΦ i)
    split_ifs with h
    · have hi1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      calc C * ((i : ℝ) + 1) * Real.sqrt (T + 2) * (Real.sqrt (T + 2 ^ i) * ((2 : ℝ) ^ i) ^ β)
          ≤ C * ((i : ℝ) + 1) * Real.sqrt (T + 2) *
              (Real.sqrt 2 * (Real.sqrt (T + 2) * Φ i + a)) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = Real.sqrt 2 * C * ((Real.sqrt (T + 2) * Real.sqrt (T + 2)) * (((i : ℝ) + 1) * Φ i) +
              ((i : ℝ) + 1) * Real.sqrt (T + 2) * a) := by ring
        _ = Real.sqrt 2 * C * ((T + 2) * (((i : ℝ) + 1) * Φ i) +
              ((i : ℝ) + 1) * Real.sqrt (T + 2) * a) := by
            rw [Real.mul_self_sqrt (by linarith)]
    · have : 0 ≤ Real.sqrt 2 * C * ((T + 2) * 0 + ((i : ℝ) + 1) * Real.sqrt (T + 2) * a) := by
        positivity
      simpa using this
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  have hs : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    calc ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ≤ ∑ _i ∈ Finset.range n, (n : ℝ) :=
          Finset.sum_le_sum fun i hi => by
            have := Finset.mem_range.mp hi
            have : (i : ℝ) + 1 ≤ n := by exact_mod_cast this
            exact this
      _ = (n : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) * Real.sqrt (T + 2) * a ≤
      (n : ℝ) ^ 2 * Real.sqrt (T + 2) * a := by gcongr
    _ = (n : ℝ) ^ 2 * Real.sqrt (T + 2) * a := rfl

end Selberg.ZeroCount
