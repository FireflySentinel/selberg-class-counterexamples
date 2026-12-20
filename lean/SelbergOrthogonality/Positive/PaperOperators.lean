module

public import SelbergDefinitions.Positive.PaperOperators
public import SelbergOrthogonality.Positive.PropK
public import Mathlib.MeasureTheory.Function.Floor
public import SelbergOrthogonality.Positive.Et

@[expose] public section

noncomputable section

open Real Set Finset Filter MeasureTheory intervalIntegral
open scoped Matrix Topology ContDiff

namespace Selberg.Positive

theorem paperSmallBlocks_spec {M : ℝ} (hM : 1 ≤ M) :
    M < (2 : ℝ) ^ paperSmallBlocks M ∧ (2 : ℝ) ^ paperSmallBlocks M ≤ 2 * M := by
  have hM0 : 0 < M := by linarith
  have hlog := Real.logb_nonneg one_lt_two hM
  rw [← rpow_natCast]
  constructor
  · apply (Real.logb_lt_iff_lt_rpow one_lt_two hM0).mp
    exact_mod_cast Nat.lt_floor_add_one (Real.logb 2 M)
  · have h := add_le_add_right (Nat.floor_le hlog) (1 : ℝ)
    rw [show (paperSmallBlocks M : ℝ) = (⌊Real.logb 2 M⌋₊ : ℝ) + 1 by
      unfold paperSmallBlocks
      push_cast
      rfl]
    calc (2 : ℝ) ^ ((⌊Real.logb 2 M⌋₊ : ℝ) + 1) ≤ 2 ^ (Real.logb 2 M + 1) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * M := by rw [rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hM0,
        rpow_one, mul_comm]

theorem paperKap_support (j : ℕ) {x t m : ℝ} (hx : 0 < x)
    (hm : (2 : ℝ) ^ j ≤ m ∧ m ≤ (2 : ℝ) ^ (j + 1)) :
    kap0 ((t / x - m) / Bk j) ≠ 0 → (2 : ℝ) ^ j * x < t ∧ t < 3 * (2 : ℝ) ^ j * x := by
  intro hn
  have hv : (t / x - m) / Bk j ∈ Ioo (0 : ℝ) 1 := by
    by_contra h
    exact hn (kap0_zero h)
  have h1 := (div_pos_iff_of_pos_right (Bk_pos j)).mp hv.1
  have h2 := (div_lt_one (Bk_pos j)).mp hv.2
  have h3 := Bk_le j
  rw [pow_succ] at hm
  constructor
  · rw [← lt_div_iff₀ hx]
    linarith
  · rw [← div_lt_iff₀ hx]
    linarith

theorem paperCoef_end_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (j : ℕ) :
    |c (2 ^ j)| ≤ K * ((2 : ℝ) ^ j) ^ (1 / 100 : ℝ) ∧
      |c (2 ^ (j + 1))| ≤ 2 * K * ((2 : ℝ) ^ j) ^ (1 / 100 : ℝ) := by
  have hK := h.K_nonneg
  have ha : 1 ≤ (2 : ℕ) ^ j := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2 : ℕ) ^ (j + 1) := one_le_pow₀ (by norm_num)
  refine ⟨by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.coef' _ ha, ?_⟩
  have h₂ : (2 : ℝ) ^ (1/100 : ℝ) ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1/100 : ℝ) ≤ 1)
  refine (h.coef' _ hb).trans ?_
  push_cast
  rw [pow_succ, mul_rpow (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K * ((2 : ℝ) ^ j) ^ (1/100 : ℝ) by positivity)]

theorem paperKernel_bound {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (j : ℕ) {x t : ℝ} (hx : 0 < x) :
    |paperBlockKernel c ρ j x t| ≤
      K * (5 * K0 + 2 * Kd) * x⁻¹ * ((2 : ℝ) ^ j) ^ (-(1/10 : ℝ)) := by
  let M : ℝ := 2 ^ j
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM : 0 < M := by positivity
  have hK := h.K_nonneg
  have hB := Bk_pos j
  have ⟨ha, hb⟩ := paperCoef_end_le h j
  have hcb : |c (2 ^ j) * kap0 ((t / x - (2 : ℝ) ^ j) / Bk j) -
      c (2 ^ (j + 1)) * kap0 ((t / x - (2 : ℝ) ^ (j + 1)) / Bk j)| ≤
       3 * K * M ^ (1/100 : ℝ) * K0 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha (abs_kap0_le ((t / x - (2 : ℝ) ^ j) / Bk j))
      (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hb (abs_kap0_le ((t / x - (2 : ℝ) ^ (j + 1)) / Bk j))
      (abs_nonneg _) (by positivity)
    change _ ≤ 3 * K * M ^ (1/100 : ℝ) * K0
    dsimp only [M]
    linarith
  have hcoef : (x * Bk j)⁻¹ * (3 * K * M ^ (1/100 : ℝ) * K0) ≤
      3 * K * K0 * x⁻¹ * M ^ (-(1/10 : ℝ)) := by
    have hpow : M ^ (1/100 : ℝ) * (Bk j)⁻¹ ≤ M ^ (-(1/10 : ℝ)) := by
      change M ^ (1/100 : ℝ) * (M ^ (9/10 : ℝ))⁻¹ ≤ _
      rw [← rpow_neg hM.le, ← rpow_add hM]
      exact rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    rw [mul_inv]
    calc x⁻¹ * (Bk j)⁻¹ * (3 * K * M ^ (1/100 : ℝ) * K0) =
        (3 * K * K0 * x⁻¹) * (M ^ (1/100 : ℝ) * (Bk j)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by
        have := K0_nonneg
        positivity)
  unfold paperBlockKernel
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_inv, abs_of_pos (mul_pos hx hB)]
  have hmain := add_le_add (abs_wK_le h j hx t)
    ((mul_le_mul_of_nonneg_left hcb (by positivity)).trans hcoef)
  exact hmain.trans_eq (by dsimp [M]; ring)

theorem paperKernel_mem {c : ℕ → ℝ} {ρ : ℝ → ℝ} (j : ℕ)
    {x t : ℝ} (hx : 0 < x) (hn : paperBlockKernel c ρ j x t ≠ 0) :
    (2 : ℝ) ^ j * x < t ∧ t < 3 * (2 : ℝ) ^ j * x := by
  have ha : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  by_contra hf
  have h0 (m : ℝ) (hm : (2 : ℝ) ^ j ≤ m ∧ m ≤ (2 : ℝ) ^ (j + 1)) :
      kap0 ((t / x - m) / Bk j) = 0 := by
    by_contra h
    exact hf (paperKap_support j hx hm h)
  rcases le_or_gt t ((2 : ℝ) ^ j * x) with h₁ | h₁
  · exact hn (by simp [paperBlockKernel, wK_zero_left j hx h₁, h0 _ ⟨le_rfl, ha⟩, h0 _ ⟨ha, le_rfl⟩])
  · have h₂ : 3 * (2 : ℝ) ^ j * x ≤ t := le_of_not_gt fun h => hf ⟨h₁, h⟩
    exact hn (by simp [paperBlockKernel, wK_zero_right j hx h₂, h0 _ ⟨le_rfl, ha⟩, h0 _ ⟨ha, le_rfl⟩])

theorem paperFpart_majorant {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    ∀ t ∈ Ioi (0 : ℝ), ‖f t * paperBlockKernel c ρ j x t‖ ≤
      (K * (5 * K0 + 2 * Kd) * x⁻¹ * ((2 : ℝ) ^ j) ^ (-(1/10 : ℝ)) *
        (3 * (2 : ℝ) ^ j * x) ^ varpi) * (|f t| * t ^ (-varpi)) := by
  let M : ℝ := 2 ^ j
  have hM : 0 < M := by positivity
  let B := K * (5 * K0 + 2 * Kd) * x⁻¹ * M ^ (-(1/10 : ℝ)) * (3 * M * x) ^ varpi
  have hB : 0 ≤ B := by
    have := h.K_nonneg
    have := K0_nonneg
    have := Kd_nonneg
    positivity
  change ∀ t ∈ Ioi (0 : ℝ), ‖f t * paperBlockKernel c ρ j x t‖ ≤ B * (|f t| * t ^ (-varpi))
  intro t ht
  by_cases hn : paperBlockKernel c ρ j x t = 0
  · rw [hn, mul_zero, norm_zero]
    exact mul_nonneg hB (mul_nonneg (abs_nonneg _) (rpow_nonneg (mem_Ioi.mp ht).le _))
  · have hm := paperKernel_mem j hx hn
    have ht0 : 0 < t := ht
    have hp : t ^ varpi ≤ (3 * M * x) ^ varpi := rpow_le_rpow ht0.le hm.2.le varpi_pos.le
    have hk := mul_le_mul_of_nonneg_left (paperKernel_bound h j hx (t := t)) (abs_nonneg (f t))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine hk.trans ?_
    have hp' : 1 ≤ (3 * M * x) ^ varpi * t ^ (-varpi) := by
      rw [rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact hp
    dsimp only [B]
    have hh := mul_le_mul_of_nonneg_left hp' (show 0 ≤ |f t| *
        (K * (5 * K0 + 2 * Kd) * x⁻¹ * M ^ (-(1/10 : ℝ))) by
      have := K0_nonneg
      have := Kd_nonneg
      have := h.K_nonneg
      positivity)
    convert hh using 1 <;> ring

theorem paperFpart_bound {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    |∫ t in Ioi 0, f t * paperBlockKernel c ρ j x t| ≤
      paperCF K * x ^ (-1 + varpi) * ((2 : ℝ) ^ j) ^ (-(1/10 - varpi)) * N0 f := by
  let M : ℝ := 2 ^ j
  have hM : 0 < M := by positivity
  let B := K * (5 * K0 + 2 * Kd) * x⁻¹ * M ^ (-(1/10 : ℝ)) * (3 * M * x) ^ varpi
  have hB : 0 ≤ B := by
    have := h.K_nonneg
    have := K0_nonneg
    have := Kd_nonneg
    positivity
  have hbound := paperFpart_majorant h j (f := f) hx
  rw [← Real.norm_eq_abs]
  have hmain := norm_integral_le_of_norm_le (hf.2.const_mul B)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
  rw [MeasureTheory.integral_const_mul] at hmain
  refine hmain.trans_eq ?_
  dsimp only [B, paperCF, N0]
  rw [mul_rpow (by positivity) hx.le, mul_rpow (by norm_num) hM.le]
  have h1 : x⁻¹ * x ^ varpi = x ^ (-1 + varpi) := by rw [rpow_add hx, rpow_neg_one]
  have h2 : M ^ (-(1/10 : ℝ)) * M ^ varpi = M ^ (-(1/10 - varpi)) := by
    rw [← rpow_add hM]
    ring_nf
  rw [← h1, ← h2]
  ring

theorem paperReflectionEndpoint_bound (d : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (hd : (JJ : ℝ) + 1 < kapR d) (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f)
    {x m : ℝ} (hx : 0 < x) (hm : (2 : ℝ) ^ j ≤ m) :
    |paperSmoothAt j (Rop d Q f) x m - Rop d Q f (m * x)| ≤
      K0 * ARJ d Q f * x ^ (-varpi) * ((2 : ℝ) ^ j) ^ (-(4 : ℝ)) := by
  let M : ℝ := 2 ^ j
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM : 0 < M := by positivity
  have hm0 : 0 < m := hM.trans_le hm
  have hA := ARJ_nonneg d hQ f
  have hpow : Bk j ^ JJ * m ^ (-varpi - JJ) ≤ M ^ (-(4 : ℝ)) := by
    have hb : Bk j ^ JJ = M ^ (36 : ℝ) := by
      change (M ^ (9/10 : ℝ)) ^ JJ = _
      rw [← rpow_natCast, ← rpow_mul hM.le]
      norm_num [JJ]
    calc Bk j ^ JJ * m ^ (-varpi - JJ) ≤ M ^ (36 : ℝ) * M ^ (-varpi - JJ) := by
          rw [hb]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hM hm (by
            have : 0 ≤ (JJ : ℝ) := Nat.cast_nonneg _
            linarith [varpi_pos])) (by positivity)
      _ ≤ _ := by
          rw [← rpow_add hM]
          exact rpow_le_rpow_of_exponent_le hM1 (by norm_num [varpi, JJ])
  have h0 := abs_inner_le d hQ hd hf (y := m * x) (b := Bk j * x) (mul_pos hm0 hx)
    (mul_nonneg (Bk_pos j).le hx.le)
  have heq : (fun v : ℝ => kap0 v * Rop d Q f (m * x + Bk j * x * v)) =
      fun v => kap0 v * Rop d Q f ((m + Bk j * v) * x) := by
    funext v
    congr 2
    ring
  rw [heq, mul_pow, mul_rpow hm0.le hx.le] at h0
  have ex : x ^ JJ * x ^ (-varpi - JJ) = x ^ (-varpi) := by
    rw [← rpow_natCast, ← rpow_add hx]
    congr 1
    ring
  unfold paperSmoothAt
  refine h0.trans ?_
  calc K0 * ARJ d Q f * (Bk j ^ JJ * x ^ JJ) * (m ^ (-varpi - JJ) * x ^ (-varpi - JJ))
      = (K0 * ARJ d Q f) * (x ^ JJ * x ^ (-varpi - JJ)) * (Bk j ^ JJ * m ^ (-varpi - JJ)) := by ring
    _ = (K0 * ARJ d Q f) * x ^ (-varpi) * (Bk j ^ JJ * m ^ (-varpi - JJ)) := by rw [ex]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by
      have := K0_nonneg
      positivity)

theorem paperLargeBlock_bound {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    |paperLargeBlock d Q c ρ j f x| ≤
      paperCF K * x ^ (-1 + varpi) * ((2 : ℝ) ^ j) ^ (-(1/10 - varpi)) * N0 f +
        paperCR K * ARJ d Q f * x ^ (-varpi) * ((2 : ℝ) ^ j) ^ (-(5/2 : ℝ)) := by
  let M : ℝ := 2 ^ j
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM : 0 < M := by positivity
  have hK := h.K_nonneg
  have hA := ARJ_nonneg d hQ f
  have hK₀ := K0_nonneg
  have ⟨ha, hb⟩ := paperCoef_end_le h j
  let F := fun m : ℝ => paperSmoothAt j (Rop d Q f) x m - Rop d Q f (m * x)
  have h1 := paperReflectionEndpoint_bound d hQ hd j hf hx (m := M) le_rfl
  have h2 := paperReflectionEndpoint_bound d hQ hd j hf hx
    (m := (2 : ℝ) ^ (j + 1)) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  have hpow : M ^ (1/100 : ℝ) * M ^ (-(4 : ℝ)) ≤ M ^ (-(5/2 : ℝ)) := by
    rw [← rpow_add hM]
    exact rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hcorrect : |c (2 ^ j) * F ((2 : ℝ) ^ j) -
      c (2 ^ (j + 1)) * F ((2 : ℝ) ^ (j + 1))| ≤
      3 * K * K0 * ARJ d Q f * x ^ (-varpi) * M ^ (-(5/2 : ℝ)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul ha h1 (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hb h2 (abs_nonneg _) (by positivity)
    calc |c (2 ^ j)| * |F ((2 : ℝ) ^ j)| +
        |c (2 ^ (j + 1))| * |F ((2 : ℝ) ^ (j + 1))| ≤
        (3 * K * K0 * ARJ d Q f * x ^ (-varpi)) *
          (M ^ (1/100 : ℝ) * M ^ (-(4 : ℝ))) := by
            dsimp only [F, M] at h₁ h₂ ⊢
            nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  unfold paperLargeBlock
  push_cast
  have hr := abs_rpart_le h d hQ hd j hf hx
  have hf₁ := paperFpart_bound h j hf hx
  refine ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hf₁ hr)) hcorrect)).trans_eq ?_
  dsimp only [paperCR, M]
  ring

theorem paperTail_bound {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    Summable (fun j => paperLargeBlock d Q c ρ (j0 + j) f x) ∧
      |∑' j, paperLargeBlock d Q c ρ (j0 + j) f x| ≤
        (paperCF K * (1 - (2 : ℝ) ^ (-(1/10 - varpi)))⁻¹) * N0 f * x ^ (-1 + varpi) *
          ((2 : ℝ) ^ j0) ^ (-(1/10 - varpi)) +
        (paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹) * ARJ d Q f * x ^ (-varpi) *
          ((2 : ℝ) ^ j0) ^ (-(5/2 : ℝ)) := by
  let a := paperCF K * x ^ (-1 + varpi) * N0 f
  let b := paperCR K * ARJ d Q f * x ^ (-varpi)
  have hF := (tsum_geom_pow (α := 1/10 - varpi) (by norm_num [varpi]) j0).mul_left a
  have hR := (tsum_geom_pow (α := 5/2) (by norm_num) j0).mul_left b
  have hS := hF.add hR
  have hb (j : ℕ) : ‖paperLargeBlock d Q c ρ (j0 + j) f x‖ ≤
      a * ((2 : ℝ) ^ (j0+j)) ^ (-(1/10 - varpi)) + b * ((2 : ℝ) ^ (j0+j)) ^ (-(5/2 : ℝ)) := by
    rw [Real.norm_eq_abs]
    exact (paperLargeBlock_bound h d hQ hd (j0+j) hf hx).trans_eq (by dsimp [a,b]; ring)
  have hs := Summable.of_norm_bounded hS.summable hb
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hb hS.summable).trans_eq ?_)
  rw [hS.tsum_eq]
  dsimp only [a, b]
  ring

theorem paperCReflection_nonneg (d : ℕ) {β K : ℝ} (hK : 0 ≤ K) (hβ : β < 1/2) :
    0 ≤ paperCReflection d β K := by
  unfold paperCReflection paperCR
  have := cS_nonneg hK hβ
  have := cAR_nonneg d
  have := cARJ_nonneg d
  have := K0_nonneg
  have := (geom_inv_pos (α := 5/2) (by norm_num)).le
  positivity

theorem paperCTest_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ paperCTest K := by
  unfold paperCTest paperCF
  have := K0_nonneg
  have := Kd_nonneg
  have := (geom_inv_pos (α := 1/10 - varpi) (by norm_num [varpi])).le
  positivity

theorem paperEt_bound {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β < 1/2) (d : ℕ) {Q X : ℝ}
    (hQ : 1 ≤ Q) (hX : 1 ≤ X) (hd : (JJ : ℝ) + 1 < kapR d)
    {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    |paperEt d Q c ρ (paperSmallBlocks (Q ^ (1/4 : ℝ) * X ^ (1/2 : ℝ))) f x| ≤ N0 f *
      (paperCReflection d β K * Q ^ (-(7/10 : ℝ)) * x ^ (-varpi) * X ^ (51/100 : ℝ) +
        paperCTest K * Q ^ (-(49/2000 : ℝ)) * x ^ (-1 + varpi) * X ^ (-(49/1000 : ℝ))) := by
  let M := Q ^ (1/4 : ℝ) * X ^ (1/2 : ℝ)
  let j := paperSmallBlocks M
  let P : ℝ := 2 ^ j
  have hM : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow hQ (by norm_num)) (one_le_rpow hX (by norm_num))
  have ⟨hP, hP'⟩ := paperSmallBlocks_spec hM
  have hP1 : 1 ≤ P := hM.trans hP.le
  have hP0 : 0 < P := by positivity
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 < Q := by linarith
  have hd1 : 1 < kapR d := by linarith [Nat.cast_nonneg (α := ℝ) JJ]
  have hK := h.K_nonneg
  have hN := N0_nonneg f
  have hS := cS_nonneg hK hβ
  have hF := paperCTest_nonneg hK
  have hA := cAR_nonneg d
  have hAJ := cARJ_nonneg d
  have hC := (geom_inv_pos (α := 5/2) (by norm_num)).le
  have hCR : 0 ≤ paperCR K := by
    unfold paperCR
    have := K0_nonneg
    positivity
  have h1 : Q ^ (-1 + 2 * varpi) * P ^ (1 + 1/100 : ℝ) ≤
      4 * Q ^ (-(7/10 : ℝ)) * X ^ (51/100 : ℝ) := by
    have hp := rpow_le_rpow hP0.le hP' (show 0 ≤ (1 + 1/100 : ℝ) by norm_num)
    have h2 : (2 : ℝ) ^ (1 + 1/100 : ℝ) ≤ 4 := by
      have hh := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show (1 + 1/100 : ℝ) ≤ 2 by norm_num)
      exact hh.trans_eq (by norm_num)
    calc Q ^ (-1 + 2 * varpi) * P ^ (1 + 1/100 : ℝ) ≤
        Q ^ (-1 + 2 * varpi) * (2 * M) ^ (1 + 1/100 : ℝ) := by gcongr
      _ = (2 : ℝ) ^ (1 + 1/100 : ℝ) *
          (Q ^ (-1 + 2 * varpi + (1/4 : ℝ) * (1 + 1/100)) *
            X ^ ((1/2 : ℝ) * (1 + 1/100))) := by
          dsimp only [M]
          rw [mul_rpow (by norm_num) (by positivity), mul_rpow (by positivity) (by positivity),
            ← rpow_mul hQ0.le, ← rpow_mul hX0.le]
          rw [show Q ^ (-1 + 2 * varpi) * (2 ^ (1 + 1/100 : ℝ) *
            (Q ^ ((1/4 : ℝ) * (1 + 1/100)) * X ^ ((1/2 : ℝ) * (1 + 1/100)))) =
              2 ^ (1 + 1/100 : ℝ) *
                ((Q ^ (-1 + 2 * varpi) * Q ^ ((1/4 : ℝ) * (1 + 1/100))) *
                  X ^ ((1/2 : ℝ) * (1 + 1/100))) by ring, ← rpow_add hQ0]
      _ ≤ _ := by
        have hq := rpow_le_rpow_of_exponent_le hQ
          (show -1 + 2 * varpi + (1/4 : ℝ) * (1 + 1/100) ≤ -(7/10 : ℝ) by norm_num [varpi])
        have hx' := rpow_le_rpow_of_exponent_le hX
          (show (1/2 : ℝ) * (1 + 1/100) ≤ (51/100 : ℝ) by norm_num)
        rw [mul_assoc]
        gcongr
  have h2 : P ^ (-(1/10 - varpi)) ≤ Q ^ (-(49/2000 : ℝ)) * X ^ (-(49/1000 : ℝ)) := by
    refine (rpow_le_rpow_of_nonpos (by linarith : 0 < M) hP.le (by norm_num [varpi])).trans_eq ?_
    dsimp only [M]
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hQ0.le, ← rpow_mul hX0.le]
    norm_num [varpi]
  have h3 : Q ^ (-1 + 2 * varpi) * P ^ (-(5/2 : ℝ)) ≤
      Q ^ (-(7/10 : ℝ)) * X ^ (51/100 : ℝ) := by
    have hp := rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num : (-(5/2 : ℝ)) ≤ 0)
    have hq := rpow_le_rpow_of_exponent_le hQ (show -1 + 2 * varpi ≤ -(7/10 : ℝ) by norm_num [varpi])
    have hx' := one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 51/100)
    exact mul_le_mul hq (hp.trans hx') (by positivity) (by positivity)
  have hW := abs_Ws_le h hβ0 hβ d hQ0 hd1 j hf hx
  have hlast : |c (2 ^ j) * Rop d Q f (P * x)| ≤
      AR d Q f * x ^ (-varpi) * K * P ^ (1 + 1/100 : ℝ) := by
    rw [abs_mul]
    have hcoef := (paperCoef_end_le h j).1
    have hpoint := abs_Rop_mul_le d hQ0 hd1 hf hx hP0
    refine (mul_le_mul hcoef hpoint (abs_nonneg _) (by positivity)).trans ?_
    have hpow : P ^ (1/100 : ℝ) * P ^ (-varpi) ≤ P ^ (1 + 1/100 : ℝ) := by
      rw [← rpow_add hP0]
      exact rpow_le_rpow_of_exponent_le hP1 (by norm_num [varpi])
    calc K * P ^ (1/100 : ℝ) * (AR d Q f * x ^ (-varpi) * P ^ (-varpi)) =
        (AR d Q f * x ^ (-varpi) * K) * (P ^ (1/100 : ℝ) * P ^ (-varpi)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by have := AR_nonneg d hQ0 f; positivity)
  have ht := (paperTail_bound h d hQ0 hd j hf hx).2
  change |Ws d Q c ρ j f x + c (2 ^ j) * Rop d Q f (P * x) +
      ∑' l, paperLargeBlock d Q c ρ (j + l) f x| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hW hlast)) ht) |>.trans ?_
  simp only [AR_eq, ARJ_eq]
  change cAR d * Q ^ (-1 + 2 * varpi) * N0 f * x ^ (-varpi) *
      cS β K * P ^ (1 + 1/100 : ℝ) +
      cAR d * Q ^ (-1 + 2 * varpi) * N0 f * x ^ (-varpi) * K * P ^ (1 + 1/100 : ℝ) +
      (paperCTest K * N0 f * x ^ (-1 + varpi) * P ^ (-(1/10 - varpi)) +
        paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ *
          (cARJ d * Q ^ (-1 + 2 * varpi) * N0 f) * x ^ (-varpi) * P ^ (-(5/2 : ℝ))) ≤ _
  have j₁ := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ cAR d * N0 f * x ^ (-varpi) * (cS β K + K) by positivity)
  have j₂ := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ paperCTest K * N0 f * x ^ (-1 + varpi) by positivity)
  have j₃ := mul_le_mul_of_nonneg_left h3
    (show 0 ≤ paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ *
      cARJ d * N0 f * x ^ (-varpi) by positivity)
  unfold paperCReflection
  linarith only [j₁, j₂, j₃]

theorem paperScale_ge (x : ℝ) (hx : 0 < x) : 1 ≤ max x x⁻¹ := by
  rcases le_total 1 x with h | h
  · exact h.trans (le_max_left _ _)
  · exact ((one_le_inv₀ hx).mpr h).trans (le_max_right _ _)

theorem paperScale_eq_left {x : ℝ} (hx : 1 ≤ x) : max x x⁻¹ = x := by
  have h0 : 0 < x := by linarith
  exact max_eq_left (((inv_le_one₀ h0).mpr hx).trans hx)

theorem paperScale_eq_right {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : max x x⁻¹ = x⁻¹ :=
  max_eq_right (h.trans ((one_le_inv₀ hx).mpr h))

theorem paperE_at_one {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β < 1/2) (d : ℕ) {Q : ℝ}
    (hQ : 1 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    {f : ℝ → ℝ} (hf : N0OK f) :
    |paperE d Q c ρ f 1| ≤ (paperCReflection d β K + paperCTest K) *
      Q ^ (-(1/50 : ℝ)) * N0 f := by
  have hL : 1 < paperCutoff Q := one_lt_rpow hQ (by norm_num)
  unfold paperE
  simp only [not_le.mpr hL, ite_false]
  unfold paperM0
  simp only [inv_one, max_self, one_rpow, mul_one]
  have hb := paperEt_bound h hβ0 hβ d hQ.le (X := 1) le_rfl hd hf one_pos
  simp only [one_rpow, mul_one] at hb
  have hC := paperCReflection_nonneg d h.K_nonneg hβ
  have hF := paperCTest_nonneg h.K_nonneg
  have hN := N0_nonneg f
  have h₁ := rpow_le_rpow_of_exponent_le hQ.le (show (-(7/10 : ℝ)) ≤ -(1/50 : ℝ) by norm_num)
  have h₂ := rpow_le_rpow_of_exponent_le hQ.le (show (-(49/2000 : ℝ)) ≤ -(1/50 : ℝ) by norm_num)
  refine hb.trans ?_
  calc N0 f * (paperCReflection d β K * Q ^ (-(7/10 : ℝ)) + paperCTest K * Q ^ (-(49/2000 : ℝ)))
      ≤ N0 f * (paperCReflection d β K * Q ^ (-(1/50 : ℝ)) + paperCTest K * Q ^ (-(1/50 : ℝ))) := by
          gcongr
    _ = _ := by ring

theorem paperE_near_small {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β < 1/2) (d : ℕ) {Q : ℝ}
    (hQ : 1 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |paperE d Q c ρ f x| ≤ N0 f * Q ^ (-(1/50 : ℝ)) *
      (paperCReflection d β K * x ^ (-(64/125 : ℝ)) + paperCTest K * x ^ (-(949/1000 : ℝ))) := by
  have hL : 1 < paperCutoff Q := one_lt_rpow hQ (by norm_num)
  have hxL := hx1.trans_lt hL
  unfold paperE
  simp only [not_le.mpr hxL, ite_false, paperM0]
  have hz := paperEt_bound h hβ0 hβ d hQ.le (paperScale_ge x hx) hd hf hx
  rw [paperScale_eq_right hx hx1, inv_rpow hx.le, ← rpow_neg hx.le]
  rw [paperScale_eq_right hx hx1] at hz
  simp only [inv_rpow hx.le, ← rpow_neg hx.le] at hz
  have h₁ : x ^ (-varpi) * x ^ (-(51/100 : ℝ)) = x ^ (-(64/125 : ℝ)) := by
    rw [← rpow_add hx]
    norm_num [varpi]
  have h₂ : x ^ (-1 + varpi) * x ^ (-(-(49/1000 : ℝ))) = x ^ (-(949/1000 : ℝ)) := by
    rw [← rpow_add hx]
    norm_num [varpi]
  have hC := paperCReflection_nonneg d h.K_nonneg hβ
  have hF := paperCTest_nonneg h.K_nonneg
  have hN := N0_nonneg f
  have hQ₁ := rpow_le_rpow_of_exponent_le hQ.le (show (-(7/10 : ℝ)) ≤ -(1/50 : ℝ) by norm_num)
  have hQ₂ := rpow_le_rpow_of_exponent_le hQ.le (show (-(49/2000 : ℝ)) ≤ -(1/50 : ℝ) by norm_num)
  refine hz.trans ?_
  calc N0 f * (paperCReflection d β K * Q ^ (-(7/10 : ℝ)) * x ^ (-varpi) * x ^ (-(51/100 : ℝ)) +
      paperCTest K * Q ^ (-(49/2000 : ℝ)) * x ^ (-1 + varpi) * x ^ (-(-(49/1000 : ℝ))))
      = N0 f * (paperCReflection d β K * Q ^ (-(7/10 : ℝ)) * x ^ (-(64/125 : ℝ)) +
        paperCTest K * Q ^ (-(49/2000 : ℝ)) * x ^ (-(949/1000 : ℝ))) := by
          rw [← h₁, ← h₂]
          ring
    _ ≤ N0 f * (paperCReflection d β K * Q ^ (-(1/50 : ℝ)) * x ^ (-(64/125 : ℝ)) +
        paperCTest K * Q ^ (-(1/50 : ℝ)) * x ^ (-(949/1000 : ℝ))) := by gcongr
    _ = _ := by ring

theorem paperE_near_large {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β < 1/2) (d : ℕ) {Q : ℝ}
    (hQ : 1 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 1 ≤ x) (hxL : x < paperCutoff Q) :
    |paperE d Q c ρ f x| ≤ N0 f *
      (paperCReflection d β K * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ) +
        paperCTest K * Q ^ (-(49/2000 : ℝ)) * x ^ (-(1047/1000 : ℝ))) := by
  have hx0 : 0 < x := by linarith
  unfold paperE paperM0
  simp only [not_le.mpr hxL, ite_false, paperScale_eq_left hx]
  have hz := paperEt_bound h hβ0 hβ d hQ.le hx hd hf hx0
  have h₁ : x ^ (-varpi) * x ^ (51/100 : ℝ) = x ^ (127/250 : ℝ) := by
    rw [← rpow_add hx0]
    norm_num [varpi]
  have h₂ : x ^ (-1 + varpi) * x ^ (-(49/1000 : ℝ)) = x ^ (-(1047/1000 : ℝ)) := by
    rw [← rpow_add hx0]
    norm_num [varpi]
  refine hz.trans_eq ?_
  rw [← h₁, ← h₂]
  ring

theorem paperDelta_bound {L : ℝ} {i : ℕ} (hL : 1 < L) (hg : Good L i)
    {g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hb : ∀ y, Xs L i ≤ y → y ≤ Xs L (i + 1) → |g y| ≤ S)
    {x : ℝ} (hx1 : Xs L i ≤ x) (hx2 : x ≤ Xs L (i + 1)) :
    |g x - Dz L i (zm L i g) x| ≤ cD * S := by
  apply abs_sub_Dz_le hL hg hS _ hx1 hx2 (hb x hx1 hx2)
  intro p hp
  obtain ⟨_, ha, hb'⟩ := mem_primesIn.mp hp
  exact hb p ha hb'.le

theorem paperE_far {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (hβ : β < 1/2) (d : ℕ) {Q : ℝ} (hQ : 1 < Q)
    (hd : (JJ : ℝ) + 1 < kapR d) (hg : ∀ i, Good (paperCutoff Q) i)
    {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : paperCutoff Q ≤ x) :
    |paperE d Q c ρ f x| ≤ paperFarConst d β K * Q ^ (-(1/50 : ℝ)) *
      x ^ (-(26/25 : ℝ)) * N0 f := by
  let L := paperCutoff Q
  let i := idx L x
  let X := Xs L i
  let H := Hs L i
  have hL : 1 < L := one_lt_rpow hQ (by norm_num)
  have hX1 : 1 ≤ X := one_le_Xs hL.le i
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 < Q := by linarith
  have hH : 0 < H := by linarith [one_le_Hs hL.le i]
  obtain ⟨hx1, hx2⟩ := idx_spec hL.le hx
  have hx0 := hX0.trans_le hx1
  let M := Q ^ (1/4 : ℝ) * X ^ (1/2 : ℝ)
  let j := paperSmallBlocks M
  let P : ℝ := 2 ^ j
  have hM : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow hQ.le (by norm_num)) (one_le_rpow hX1 (by norm_num))
  have ⟨hP, hP'⟩ := paperSmallBlocks_spec hM
  have hP1 : 1 ≤ P := hM.trans hP.le
  have hP0 : 0 < P := by linarith
  let g := paperEt d Q c ρ j f
  let b : Fin JJ → ℝ := fun r =>
    (-sInt c ρ 0 P (aT d Q f X r) + c (2 ^ j) * aT d Q f X r P) * H ^ (r : ℕ)
  let p := fun y => ∑ r : Fin JJ, b r * vv L i y ^ (r : ℕ)
  let u := fun y => -sInt c ρ 0 P (remF d Q f X y) +
    c (2 ^ j) * remF d Q f X y P + ∑' k, paperLargeBlock d Q c ρ (j + k) f y
  have hcoeff : ∀ y, X ≤ y → g y = p y + u y := by
    intro y hy
    have hpow (r : Fin JJ) : H ^ (r : ℕ) * ((y - X) / H) ^ (r : ℕ) = (y - X) ^ (r : ℕ) := by
      rw [← mul_pow, mul_div_cancel₀ _ hH.ne']
    have hW : Ws d Q c ρ j f y = -(∑ r : Fin JJ, sInt c ρ 0 P (aT d Q f X r) *
        (y - X) ^ (r : ℕ)) - sInt c ρ 0 P (remF d Q f X y) := by
      rw [Ws_decomp h hβ d hQ0 hd j hf hX0 hH hy]
      have he : (∑ r : Fin JJ, (sInt c ρ 0 P (aT d Q f X r) * H ^ (r : ℕ)) *
          ((y - X) / H) ^ (r : ℕ)) =
          ∑ r : Fin JJ, sInt c ρ 0 P (aT d Q f X r) * (y - X) ^ (r : ℕ) :=
        Finset.sum_congr rfl fun r _ => by rw [mul_assoc, hpow r]
      rw [he]
    have hR : Rop d Q f (P * y) = remF d Q f X y P +
        ∑ r : Fin JJ, aT d Q f X r P * (y-X) ^ (r : ℕ) := by
      rw [remF, Fin.sum_univ_eq_sum_range (fun r => aT d Q f X r P * (y-X) ^ r) JJ]
      ring
    have hp : p y = ∑ r : Fin JJ,
        (-sInt c ρ 0 P (aT d Q f X r) + c (2 ^ j) * aT d Q f X r P) * (y-X) ^ (r : ℕ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      change ((-sInt c ρ 0 P (aT d Q f X r) + c (2 ^ j) * aT d Q f X r P) *
        H ^ (r : ℕ)) * ((y-X)/H) ^ (r : ℕ) = _
      rw [mul_assoc, hpow r]
    change Ws d Q c ρ j f y + c (2 ^ j) * Rop d Q f (P * y) +
      ∑' k, paperLargeBlock d Q c ρ (j + k) f y = p y + u y
    rw [hW, hR, hp]
    simp only [u, add_mul, sum_add_distrib, neg_mul, sum_neg_distrib, mul_add, mul_sum]
    have hsum : (∑ r : Fin JJ, c (2 ^ j) * aT d Q f X r P * (y-X) ^ (r : ℕ)) =
        ∑ r : Fin JJ, c (2 ^ j) * (aT d Q f X r P * (y-X) ^ (r : ℕ)) :=
      sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hsum]
    ring
  have hmz : zm L i g = zm L i p + zm L i u := by
    funext r
    simp only [zm, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [hcoeff _ (mem_primesIn.mp hn).2.1, mul_add]
  have hint : Dz L i (zm L i g) x =
      p x + Dz L i (zm L i u) x := by
    rw [hmz]
    unfold Dz
    rw [Matrix.mulVec_add]
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    have hh := Dz_poly (good_gram hL (hg i)).1 b x
    exact congrArg (· + _) hh
  have he : paperE d Q c ρ f x = u x - Dz L i (zm L i u) x := by
    unfold paperE
    rw [ite_eq_left hx]
    dsimp only [paperM0]
    rw [paperScale_eq_left hX1]
    change g x - Dz L i (zm L i g) x = _
    rw [hint, hcoeff x hx1]
    ring
  have hK := h.K_nonneg
  have hA := ARJ_nonneg d hQ0 f
  have hS := cS_nonneg hK hβ
  have hN := N0_nonneg f
  have hFT := paperCTest_nonneg hK
  have hCR : 0 ≤ paperCR K := by unfold paperCR; have := K0_nonneg; positivity
  have hC := (geom_inv_pos (α := 5/2) (by norm_num)).le
  let SF := ARJ d Q f * H ^ JJ * X ^ (-varpi - JJ) * (cS β K + K) * P ^ (1 + 1/100 : ℝ)
  let ST := paperCTest K * N0 f * X ^ (-1 + varpi) * P ^ (-(1/10 - varpi)) +
    paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ * ARJ d Q f * X ^ (-varpi) * P ^ (-(5/2 : ℝ))
  have hU : ∀ y, X ≤ y → y ≤ Xs L (i+1) → |u y| ≤ SF + ST := by
    intro y hy1 hy2
    have hy0 := hX0.trans_le hy1
    have hy2' : y ≤ X + H := hy2.trans_eq (Xs_succ L i)
    have hr := abs_remI_le h hβ d hQ0 hd j hf hX0 hH hy1 hy2'
    have hc : |c (2 ^ j) * remF d Q f X y P| ≤
        ARJ d Q f * H ^ JJ * X ^ (-varpi - JJ) * K * P ^ (1 + 1/100 : ℝ) := by
      rw [abs_mul]
      have hh := abs_remF_le d hQ0 hd hf hX0 hy1 hP0
      have hpow : P ^ (1/100 : ℝ) * P ^ (-varpi) ≤ P ^ (1 + 1/100 : ℝ) := by
        rw [← rpow_add hP0]
        exact rpow_le_rpow_of_exponent_le hP1 (by norm_num [varpi])
      have hj := pow_le_pow_left₀ (sub_nonneg.mpr hy1) (show y - X ≤ H by linarith) JJ
      have hlast := mul_le_mul (paperCoef_end_le h j).1 hh (abs_nonneg _) (by positivity)
      refine hlast.trans ?_
      have hleft := mul_le_mul hj hpow (by positivity) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hleft
        (show 0 ≤ ARJ d Q f * X ^ (-varpi - JJ) * K by positivity)
      dsimp only [P] at hh ⊢
      linarith only [hh]
    have ht := (paperTail_bound h d hQ0 hd j hf hy0).2
    have htail : |∑' k, paperLargeBlock d Q c ρ (j+k) f y| ≤ ST := by
      refine ht.trans ?_
      have h₁ := rpow_le_rpow_of_nonpos hX0 hy1 (show -1 + varpi ≤ 0 by norm_num [varpi])
      have h₂ := rpow_le_rpow_of_nonpos hX0 hy1 (show -varpi ≤ 0 by norm_num [varpi])
      dsimp only [ST, paperCTest, P] at *
      gcongr
    have hsum := add_le_add hr hc
    have hsm : |-sInt c ρ 0 P (remF d Q f X y) + c (2 ^ j) * remF d Q f X y P| ≤ SF := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine hsum.trans_eq ?_
      dsimp only [SF, P]
      ring
    exact (abs_add_le _ _).trans (add_le_add hsm htail)
  rw [he]
  have hSF : 0 ≤ SF := by dsimp only [SF]; positivity
  have hST : 0 ≤ ST := by dsimp only [ST]; positivity
  refine (paperDelta_bound hL (hg i) (add_nonneg hSF hST) hU hx1 hx2.le).trans ?_
  have ht1 : Q ^ (-1 + 2 * varpi) * H ^ JJ * X ^ (-varpi - JJ) * P ^ (1 + 1/100 : ℝ) ≤
      4 * (Q ^ (-(1/50 : ℝ)) * X ^ (-(26/25 : ℝ))) := by
    have hp : P ^ (1+1/100 : ℝ) ≤ 4 * (Q ^ (101/400 : ℝ) * X ^ (101/200 : ℝ)) := by
      refine (rpow_le_rpow hP0.le hP' (by norm_num)).trans ?_
      dsimp only [M]
      rw [mul_rpow (by norm_num) (by positivity), mul_rpow (by positivity) (by positivity),
        ← rpow_mul hQ0.le, ← rpow_mul hX0.le]
      norm_num
      gcongr
      have hh := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (101/100 : ℝ) ≤ 2 by norm_num)
      exact hh.trans_eq (by norm_num)
    have hHpow : H ^ JJ = X ^ (176/5 : ℝ) := by
      change (X ^ ex88) ^ JJ = _
      rw [← rpow_natCast, ← rpow_mul hX0.le]
      norm_num [ex88, JJ]
    rw [hHpow]
    calc Q ^ (-1 + 2 * varpi) * X ^ (176/5 : ℝ) * X ^ (-varpi - JJ) * P ^ (1 + 1/100 : ℝ)
        ≤ Q ^ (-1 + 2 * varpi) * X ^ (176/5 : ℝ) * X ^ (-varpi - JJ) *
          (4 * (Q ^ (101/400 : ℝ) * X ^ (101/200 : ℝ))) := by gcongr
      _ = 4 * ((Q ^ (-1 + 2 * varpi) * Q ^ (101/400 : ℝ)) *
        ((X ^ (176/5 : ℝ) * X ^ (-varpi - JJ)) * X ^ (101/200 : ℝ))) := by ring
      _ ≤ _ := by
        rw [← rpow_add hQ0, ← rpow_add hX0, ← rpow_add hX0]
        gcongr <;> first | exact hQ.le | norm_num [varpi, JJ]
  have ht2 : X ^ (-1 + varpi) * P ^ (-(1/10 - varpi)) ≤
      Q ^ (-(1/50 : ℝ)) * X ^ (-(26/25 : ℝ)) := by
    have hp : P ^ (-(1/10 - varpi)) ≤ Q ^ (-(49/2000 : ℝ)) * X ^ (-(49/1000 : ℝ)) := by
      refine (rpow_le_rpow_of_nonpos (by linarith : 0 < M) hP.le (by norm_num [varpi])).trans_eq ?_
      dsimp only [M]
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hQ0.le, ← rpow_mul hX0.le]
      norm_num [varpi]
    calc X ^ (-1 + varpi) * P ^ (-(1/10 - varpi)) ≤
        X ^ (-1 + varpi) * (Q ^ (-(49/2000 : ℝ)) * X ^ (-(49/1000 : ℝ))) := by gcongr
      _ = Q ^ (-(49/2000 : ℝ)) * (X ^ (-1 + varpi) * X ^ (-(49/1000 : ℝ))) := by ring
      _ ≤ _ := by
        rw [← rpow_add hX0]
        exact mul_le_mul (rpow_le_rpow_of_exponent_le hQ.le (by norm_num))
          (rpow_le_rpow_of_exponent_le hX1 (by norm_num [varpi])) (by positivity) (by positivity)
  have ht3 : Q ^ (-1 + 2 * varpi) * X ^ (-varpi) * P ^ (-(5/2 : ℝ)) ≤
      Q ^ (-(1/50 : ℝ)) * X ^ (-(26/25 : ℝ)) := by
    have hp : P ^ (-(5/2 : ℝ)) ≤ Q ^ (-(5/8 : ℝ)) * X ^ (-(5/4 : ℝ)) := by
      refine (rpow_le_rpow_of_nonpos (by linarith : 0 < M) hP.le (by norm_num)).trans_eq ?_
      dsimp only [M]
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hQ0.le, ← rpow_mul hX0.le]
      norm_num
    calc Q ^ (-1 + 2 * varpi) * X ^ (-varpi) * P ^ (-(5/2 : ℝ)) ≤
        Q ^ (-1 + 2 * varpi) * X ^ (-varpi) * (Q ^ (-(5/8 : ℝ)) * X ^ (-(5/4 : ℝ))) := by gcongr
      _ = (Q ^ (-1 + 2 * varpi) * Q ^ (-(5/8 : ℝ))) *
        (X ^ (-varpi) * X ^ (-(5/4 : ℝ))) := by ring
      _ ≤ _ := by
        rw [← rpow_add hQ0, ← rpow_add hX0]
        exact mul_le_mul (rpow_le_rpow_of_exponent_le hQ.le (by norm_num [varpi]))
          (rpow_le_rpow_of_exponent_le hX1 (by norm_num [varpi])) (by positivity) (by positivity)
  have hxf : X ^ (-(26/25 : ℝ)) ≤ 4 * x ^ (-(26/25 : ℝ)) := by
    have hXx : x ≤ 2 * X := hx2.le.trans (Xs_succ_le hL.le i)
    have hp := rpow_le_rpow_of_nonpos (show 0 < x/2 by positivity) (show x/2 ≤ X by linarith)
      (show -(26/25 : ℝ) ≤ 0 by norm_num)
    rw [div_rpow hx0.le (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hp
    have h2 : (2 : ℝ) ^ (26/25 : ℝ) ≤ 4 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (show (26/25 : ℝ) ≤ 2 by norm_num)).trans_eq (by norm_num)
    exact hp.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
  let C := 4 * (cS β K + K) * cARJ d + paperCTest K +
    paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ * cARJ d
  have hCN : 0 ≤ C := by
    have := cARJ_nonneg d
    dsimp only [C]
    positivity
  have hmain : SF + ST ≤ C * (Q ^ (-(1/50 : ℝ)) * X ^ (-(26/25 : ℝ))) * N0 f := by
    dsimp only [SF, ST, C]
    rw [ARJ_eq]
    have h₁ := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ cARJ d * N0 f * (cS β K + K) by
      have := cARJ_nonneg d; positivity)
    have h₂ := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ paperCTest K * N0 f by positivity)
    have h₃ := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ paperCR K * (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ *
      cARJ d * N0 f by have := cARJ_nonneg d; positivity)
    linarith only [h₁,h₂,h₃]
  have hcD : 0 ≤ cD := zero_le_one.trans cD_pos
  calc cD * (SF + ST) ≤ cD * (C * (Q ^ (-(1/50 : ℝ)) * X ^ (-(26/25 : ℝ))) * N0 f) := by gcongr
    _ ≤ cD * (C * (Q ^ (-(1/50 : ℝ)) * (4 * x ^ (-(26/25 : ℝ)))) * N0 f) := by gcongr
    _ = _ := by unfold paperFarConst C; ring

theorem measurable_idx (L : ℝ) : Measurable (idx L) := by
  classical
  by_cases h : 1 ≤ L
  · have he : idx L = fun x => Nat.find (exists_Xs_gt L h x) := by
      funext x
      rw [idx, ite_eq_left h, Nat.sInf_def (show {i : ℕ | x < Xs L (i + 1)}.Nonempty from exists_Xs_gt L h x)]
    rw [he]
    exact measurable_find _ fun _ => measurableSet_Iio
  · have he : idx L = fun _ => 0 := by
      funext x
      rw [idx, ite_eq_right h]
    rw [he]
    exact measurable_const

theorem measurable_paperSmallBlocks : Measurable paperSmallBlocks :=
  (Nat.measurable_floor.comp (Real.measurable_log.div_const _)).add_const _

theorem measurable_paperBlockKernel (c : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (j : ℕ) : Measurable (fun p : ℝ × ℝ => paperBlockKernel c ρ j p.1 p.2) := by
  have hk (m : ℝ) : Measurable (fun p : ℝ × ℝ => kap0 ((p.2 / p.1 - m) / Bk j)) :=
    kap0_contDiff.continuous.measurable.comp
      (((measurable_snd.div measurable_fst).sub_const _).div_const _)
  exact (measurable_wK c hρ j).add
    ((measurable_fst.mul_const _).inv.mul ((measurable_const.mul (hk _)).sub
      (measurable_const.mul (hk _))))

theorem measurable_paperEt (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (j0 : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (paperEt d Q c ρ j0 f) := by
  have hR := measurable_Rop d Q hf
  have hB (j : ℕ) : Measurable (paperLargeBlock d Q c ρ j f) := by
    have hkernel := measurable_paperBlockKernel c hρ j
    have hmain : Measurable (fun x => ∫ t in Ioi 0, f t * paperBlockKernel c ρ j x t) :=
      (((hf.comp measurable_snd).mul hkernel).stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Ioi 0))).measurable
    have hside (m : ℝ) : Measurable (fun x =>
        paperSmoothAt j (Rop d Q f) x m - Rop d Q f (m * x)) := by
      refine (measurable_iI (F := fun x v => kap0 v * Rop d Q f ((m + Bk j * v) * x)) ?_ 0 1).sub
        (hR.comp (measurable_id.const_mul _))
      exact (kap0_contDiff.continuous.measurable.comp measurable_snd).mul
        (hR.comp ((measurable_const.add (measurable_snd.const_mul _)).mul measurable_fst))
    exact (hmain.add (measurable_rpart d Q c hρ j hf)).add
      ((measurable_const.mul (hside _)).sub (measurable_const.mul (hside _)))
  exact ((measurable_Ws d Q c hρ j0 hf).add
    (measurable_const.mul (hR.comp (measurable_id.const_mul _)))).add
      (StronglyMeasurable.tsum fun j => (hB (j0+j)).stronglyMeasurable).measurable

theorem paperEt_congr (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ)
    (j : ℕ) {f g : ℝ → ℝ} (hf : f =ᵐ[volume.restrict (Ioi 0)] g) :
    paperEt d Q c ρ j f = paperEt d Q c ρ j g := by
  have hR := Rop_congr d Q hf
  have hW : Ws d Q c ρ j f = Ws d Q c ρ j g := by unfold Ws; rw [hR]
  have hr (j : ℕ) : rpart d Q c ρ j f = rpart d Q c ρ j g := by unfold rpart; rw [hR]
  have hB (j : ℕ) : paperLargeBlock d Q c ρ j f = paperLargeBlock d Q c ρ j g := by
    funext x
    unfold paperLargeBlock
    rw [hR, hr j, MeasureTheory.integral_congr_ae (hf.mono fun t ht => by rw [ht])]
  unfold paperEt
  simp only [hR, hW, hB]

theorem paperE_congr (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ)
    {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    paperE d Q c ρ f = paperE d Q c ρ g := by
  funext x
  by_cases hx : paperCutoff Q ≤ x
  · unfold paperE
    rw [ite_eq_left hx, ite_eq_left hx]
    dsimp only
    rw [paperEt_congr d Q c ρ _ h]
  · unfold paperE
    rw [ite_eq_right hx, ite_eq_right hx, paperEt_congr d Q c ρ _ h]

theorem measurable_paperEt_near (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x => paperEt d Q c ρ (paperSmallBlocks (paperM0 Q x)) f x) := by
  let G : ℝ × ℕ → ℝ := fun p => paperEt d Q c ρ p.2 f p.1
  have hG : Measurable G :=
    measurable_from_prod_countable_left fun j => measurable_paperEt d Q c hρ j hf
  have hM : Measurable (paperM0 Q) := by
    unfold paperM0
    exact measurable_const.mul ((measurable_id.max measurable_id.inv).pow_const _)
  have hP : Measurable (fun x : ℝ => (x, paperSmallBlocks (paperM0 Q x))) :=
    measurable_id.prodMk (measurable_paperSmallBlocks.comp hM)
  change Measurable (G ∘ fun x => (x, paperSmallBlocks (paperM0 Q x)))
  exact hG.comp hP

theorem measurable_paperEt_far (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x =>
      let i := idx (paperCutoff Q) x
      let g := paperEt d Q c ρ (paperSmallBlocks (paperM0 Q (Xs (paperCutoff Q) i))) f
      g x - Dz (paperCutoff Q) i (zm (paperCutoff Q) i g) x) := by
  let L := paperCutoff Q
  let G : ℝ × ℕ → ℝ := fun p =>
    let g := paperEt d Q c ρ (paperSmallBlocks (paperM0 Q (Xs L p.2))) f
    g p.1 - Dz L p.2 (zm L p.2 g) p.1
  have hG : Measurable G := by
    refine measurable_from_prod_countable_left fun i => ?_
    dsimp only [G]
    exact (measurable_paperEt d Q c hρ _ hf).sub (measurable_Dz L i _)
  change Measurable (G ∘ fun x => (x, idx L x))
  exact hG.comp (measurable_id.prodMk (measurable_idx L))

theorem measurable_paperE_of_measurable (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (paperE d Q c ρ f) := by
  have hfar := measurable_paperEt_far d Q c hρ hf
  have hnear := measurable_paperEt_near d Q c hρ hf
  unfold paperE
  exact Measurable.ite measurableSet_Ici hfar hnear

theorem measurable_paperE (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    Measurable (paperE d Q c ρ f) := by
  rw [paperE_congr d Q c ρ hf.ae_eq_mk]
  exact measurable_paperE_of_measurable d Q c hρ hf.stronglyMeasurable_mk.measurable

theorem paperE_integral_near {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) (hβ : β < 1/2) (d : ℕ) {Q δ : ℝ}
    (hQ : 1 < Q) (hd : (JJ : ℝ) + 1 < kapR d) (hδ0 : 0 ≤ δ) (hδ : δ ≤ varpi)
    {f : ℝ → ℝ} (hf : N0OK f) :
    IntegrableOn (fun x => |paperE d Q c ρ f x| * x ^ (-δ)) (Ioo 0 (paperCutoff Q)) ∧
      ∫ x in Ioo 0 (paperCutoff Q), |paperE d Q c ρ f x| * x ^ (-δ) ≤
        100 * (paperCReflection d β K + paperCTest K) * Q ^ (-(1/50 : ℝ)) * N0 f := by
  let L := paperCutoff Q
  let C := paperCReflection d β K
  let B := paperCTest K
  let A := N0 f
  let q := Q ^ (-(1/50 : ℝ))
  let W := fun x => |paperE d Q c ρ f x| * x ^ (-δ)
  let W₀ := fun x => A * q * C * x ^ (-(257/500 : ℝ)) + A * q * B * x ^ (-(951/1000 : ℝ))
  let W₁ := fun x => A * C * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ) +
    A * q * B * x ^ (-(1047/1000 : ℝ))
  have hQ0 : 0 < Q := by linarith
  have hL : 1 < L := one_lt_rpow hQ (by norm_num)
  have hL0 : 0 ≤ L := by linarith
  have hC : 0 ≤ C := paperCReflection_nonneg d h.K_nonneg hβ
  have hB : 0 ≤ B := paperCTest_nonneg h.K_nonneg
  have hA : 0 ≤ A := N0_nonneg f
  have hq : 0 ≤ q := by positivity
  have hmeas : Measurable W :=
    (continuous_abs.measurable.comp (measurable_paperE d Q c h.meas hf.1)).mul (measurable_id.pow_const _)
  have h₀ (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : W x ≤ W₀ x := by
    have he := paperE_near_small h hβ0 hβ d hQ hd hf hx.1 hx.2
    have hp := rpow_le_rpow_of_exponent_ge hx.1 hx.2 (show -varpi ≤ -δ by linarith)
    have hz := mul_le_mul he hp (rpow_nonneg hx.1.le _) (by
      change 0 ≤ A * q * (C * x ^ (-(64/125 : ℝ)) + B * x ^ (-(949/1000 : ℝ)))
      have hx0 := hx.1.le
      positivity)
    refine hz.trans_eq ?_
    change A * q * (C * x ^ (-(64/125 : ℝ)) + B * x ^ (-(949/1000 : ℝ))) *
      x ^ (-varpi) = _
    dsimp only [W₀]
    rw [show A * q * (C * x ^ (-(64/125 : ℝ)) + B * x ^ (-(949/1000 : ℝ))) * x ^ (-varpi) =
        A * q * C * (x ^ (-(64/125 : ℝ)) * x ^ (-varpi)) +
        A * q * B * (x ^ (-(949/1000 : ℝ)) * x ^ (-varpi)) by ring,
      ← rpow_add hx.1, ← rpow_add hx.1]
    norm_num [varpi]
  have h₁ (x : ℝ) (hx : x ∈ Ioo (1 : ℝ) L) : W x ≤ W₁ x := by
    have hx0 : 0 < x := one_pos.trans hx.1
    have hb := paperE_near_large h hβ0 hβ d hQ hd hf hx.1.le hx.2
    have hp := rpow_le_one_of_one_le_of_nonpos hx.1.le (show -δ ≤ 0 by linarith)
    have hq' := rpow_le_rpow_of_exponent_le hQ.le (show (-(49/2000 : ℝ)) ≤ -(1/50 : ℝ) by norm_num)
    calc W x ≤ |paperE d Q c ρ f x| := mul_le_of_le_one_right (abs_nonneg _) hp
      _ ≤ A * (C * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ) +
        B * Q ^ (-(49/2000 : ℝ)) * x ^ (-(1047/1000 : ℝ))) := hb
      _ ≤ A * (C * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ) + B * q * x ^ (-(1047/1000 : ℝ))) := by
          gcongr
      _ = W₁ x := by dsimp only [W₁]; ring
  have ih₀a : IntegrableOn (fun x : ℝ => A * q * C * x ^ (-(257/500 : ℝ))) (Ioc 0 1) :=
    (integrableOn_Ioc_rpow zero_le_one (by norm_num)).const_mul _
  have ih₀b : IntegrableOn (fun x : ℝ => A * q * B * x ^ (-(951/1000 : ℝ))) (Ioc 0 1) :=
    (integrableOn_Ioc_rpow zero_le_one (by norm_num)).const_mul _
  have ih₁a : IntegrableOn (fun x : ℝ => A * C * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ)) (Ioc 0 L) :=
    (integrableOn_Ioc_rpow hL0 (by norm_num)).const_mul _
  have ih₁b : IntegrableOn (fun x : ℝ => A * q * B * x ^ (-(1047/1000 : ℝ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
  have hs₁a : Ioo (1 : ℝ) L ⊆ Ioc 0 L := fun _ hx => ⟨one_pos.trans hx.1, hx.2.le⟩
  have hs₁b : Ioo (1 : ℝ) L ⊆ Ioi 1 := fun _ hx => hx.1
  have iW₀ : IntegrableOn W₀ (Ioc 0 1) := ih₀a.add ih₀b
  have iW₁ : IntegrableOn W₁ (Ioo 1 L) := (ih₁a.mono_set hs₁a).add (ih₁b.mono_set hs₁b)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ W x := by
    dsimp only [W]
    exact mul_nonneg (abs_nonneg _) (rpow_nonneg hx _)
  have iW₀' : IntegrableOn W (Ioc 0 1) := iW₀.mono' hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos x hx.1.le)]
      exact h₀ x hx))
  have iW₁' : IntegrableOn W (Ioo 1 L) := iW₁.mono' hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos x (one_pos.trans hx.1).le)]
      exact h₁ x hx))
  have hsplit : Set.Ioo (0 : ℝ) L = Set.Ioc 0 1 ∪ Set.Ioo 1 L := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans_lt hL⟩
      · exact ⟨one_pos.trans h.1, h.2⟩
  change IntegrableOn W (Ioo 0 L) ∧ ∫ x in Ioo 0 L, W x ≤ 100 * (C + B) * q * A
  rw [hsplit]
  refine ⟨iW₀'.union iW₁', ?_⟩
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
    measurableSet_Ioo iW₀' iW₁']
  have hle₀ := setIntegral_mono_on iW₀' iW₀ measurableSet_Ioc h₀
  have hle₁ := setIntegral_mono_on iW₁' iW₁ measurableSet_Ioo h₁
  have hb₀ : ∫ x in Ioc (0 : ℝ) 1, W₀ x ≤ 30 * (C+B) * q * A := by
    unfold W₀
    rw [integral_add ih₀a ih₀b, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioc_rpow zero_le_one (by norm_num), integral_Ioc_rpow zero_le_one (by norm_num)]
    norm_num
    nlinarith [mul_nonneg (mul_nonneg hA hq) hC, mul_nonneg (mul_nonneg hA hq) hB]
  have hb₁a : ∫ x in Ioc (0 : ℝ) L, A * C * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ) ≤ A * C * q := by
    rw [MeasureTheory.integral_const_mul, integral_Ioc_rpow hL0 (by norm_num)]
    have he : L ^ ((127/250 : ℝ) + 1) = Q ^ ((7/20 : ℝ) * (127/250 + 1)) := by
      change (Q ^ (7/20 : ℝ)) ^ _ = _
      rw [← rpow_mul hQ0.le]
    rw [he]
    have hq' : Q ^ (-(7/10 : ℝ)) * Q ^ ((7/20 : ℝ) * (127/250 + 1)) ≤ q := by
      rw [← rpow_add hQ0]
      exact rpow_le_rpow_of_exponent_le hQ.le (by norm_num)
    have hd' : (1 : ℝ) ≤ 127/250 + 1 := by norm_num
    calc A * C * Q ^ (-(7/10 : ℝ)) * (Q ^ ((7/20 : ℝ) * (127/250 + 1)) / (127/250 + 1)) ≤
        A * C * Q ^ (-(7/10 : ℝ)) * Q ^ ((7/20 : ℝ) * (127/250 + 1)) := by
          gcongr
          exact div_le_self (by positivity) hd'
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hb₁b : ∫ x in Ioi (1 : ℝ), A * q * B * x ^ (-(1047/1000 : ℝ)) ≤ 30 * B * q * A := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
    nlinarith [mul_nonneg (mul_nonneg hA hq) hB]
  have hp₁a : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 L),
      0 ≤ A * C * Q ^ (-(7/10 : ℝ)) * x ^ (127/250 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      mul_nonneg (by positivity) (rpow_nonneg hx.1.le _)
  have hp₁b : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)), 0 ≤ A * q * B * x ^ (-(1047/1000 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx =>
      mul_nonneg (by positivity) (rpow_nonneg (one_pos.trans hx).le _)
  have hi₁a := setIntegral_mono_set ih₁a hp₁a (ae_of_all _ hs₁a)
  have hi₁b := setIntegral_mono_set ih₁b hp₁b (ae_of_all _ hs₁b)
  have hb₁ : ∫ x in Ioo 1 L, W₁ x ≤ A * C * q + 30 * B * q * A := by
    unfold W₁
    rw [integral_add (ih₁a.mono_set hs₁a) (ih₁b.mono_set hs₁b)]
    exact add_le_add (hi₁a.trans hb₁a) (hi₁b.trans hb₁b)
  nlinarith [hle₀.trans hb₀, hle₁.trans hb₁, mul_nonneg (mul_nonneg hA hq) hC,
    mul_nonneg (mul_nonneg hA hq) hB]

theorem paperFarConst_nonneg (d : ℕ) {β K : ℝ} (hK : 0 ≤ K) (hβ : β < 1/2) :
    0 ≤ paperFarConst d β K := by
  unfold paperFarConst paperCR
  have hcD : 0 ≤ cD := zero_le_one.trans cD_pos
  have hAR := cARJ_nonneg d
  have hS := cS_nonneg hK hβ
  have hT := paperCTest_nonneg hK
  have hK0 := K0_nonneg
  have hgeom : 0 ≤ (1 - (2 : ℝ) ^ (-(5/2 : ℝ)))⁻¹ := by
    have htwo := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(5/2 : ℝ) < 0)
    positivity
  positivity

def paperSBConst (d : ℕ) (βA KA εB βB KB σ : ℝ) : ℝ :=
  KB * CG σ βB εB * (100 * (paperCReflection d βA KA + paperCTest KA) +
    paperFarConst d βA KA / (1/25 - εB))

theorem paperE_gS {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (paperCutoff Q) i) {f : ℝ → ℝ} (hf : N0OK f) {σ : ℝ} (hσ1 : βB < σ)
    (hσ2 : σ ≤ varpi) :
    IntegrableOn (fun y => |paperE d Q cA ρA f y| * y ^ (-σ) *
        gS (Q ^ (7/20 : ℝ)) σ βB εB y) (Ioi 0) ∧
      ∫ y in Ioi 0, |paperE d Q cA ρA f y| * y ^ (-σ) * gS (Q ^ (7/20 : ℝ)) σ βB εB y ≤
        (100 * (paperCReflection d βA KA + paperCTest KA)) * Q ^ (-(1/50 : ℝ)) * N0 f +
          paperFarConst d βA KA / (1/25 - εB) * Q ^ (-(1/50 : ℝ)) * N0 f := by
  set L := Q ^ (7/20 : ℝ)
  have hQ0 : 0 < Q := by linarith
  have hL1 : 1 ≤ L := one_le_rpow hQ.le (by norm_num)
  have hL0 : 0 < L := by linarith
  set Y := paperE d Q cA ρA f
  have hY : Measurable Y := measurable_paperE d Q cA P.hA.meas hf.1
  have hεB := P.hB.eps_le
  have hεB0 := P.hB.eps_nn
  have hβB : βB < varpi := lt_of_lt_of_le P.βBτ P.τϖ
  have hβB0 := P.βB0
  have hv := varpi_lt
  have hk3 : 0 ≤ paperFarConst d βA KA := paperFarConst_nonneg d P.hA.K_nonneg P.βA1
  obtain ⟨hI1, hB1⟩ := paperE_integral_near P.hA P.βA0 P.βA1 d hQ P.hd P.βB0 hβB.le hf
  have hI1' : IntegrableOn (fun y => |Y y| * y ^ (-βB)) (Ioc 0 L) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hI1
  have hB1' : ∫ y in Ioc 0 L, |Y y| * y ^ (-βB) ≤
      100 * (paperCReflection d βA KA + paperCTest KA) * Q ^ (-(1/50 : ℝ)) * N0 f := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact hB1
  set G2 : ℝ → ℝ := fun y => paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * N0 f * y ^ (εB - 26/25)
  have hG2 : IntegrableOn G2 (Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hL0).const_mul _
  have hF2 : ∀ y ∈ Ioi L, |Y y| * y ^ (-σ) * gS L σ βB εB y ≤ G2 y := by
    intro y hy
    have hyL : L < y := hy
    have hy0 : 0 < y := by linarith
    have hE := paperE_far P.hA P.βA1 d hQ P.hd hg hf hyL.le
    have hgs := gS_le_large (σ := σ) (β := βB) (ε := εB) hL1 hyL.le hσ1.le (by linarith) P.βB0 hεB0
    calc |Y y| * y ^ (-σ) * gS L σ βB εB y = |Y y| * (y ^ (-σ) * gS L σ βB εB y) := by ring
      _ ≤ (paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * y ^ (-(26/25 : ℝ)) * N0 f) * y ^ εB := by
          have := N0_nonneg f
          refine mul_le_mul hE hgs
            (mul_nonneg (rpow_nonneg hy0.le _) (gS_nonneg L σ βB εB hy0.le hL0.le)) (by positivity)
      _ = G2 y := by
          simp only [G2]
          rw [show εB - 26/25 = -(26/25 : ℝ) + εB by ring, rpow_add hy0]
          ring
  have hF1 : ∀ y ∈ Ioc 0 L, |Y y| * y ^ (-σ) * gS L σ βB εB y ≤ |Y y| * y ^ (-βB) := by
    intro y hy
    have := gS_le_small (σ := σ) (β := βB) (ε := εB) hL1 hy.1 hy.2 hσ1.le P.βB0 hεB0
    calc |Y y| * y ^ (-σ) * gS L σ βB εB y = |Y y| * (y ^ (-σ) * gS L σ βB εB y) := by ring
      _ ≤ |Y y| * y ^ (-βB) := by gcongr
  have hFm : AEStronglyMeasurable (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y)
      (volume.restrict (Ioi 0)) := by
    refine (hY.norm.mul (measurable_id.pow_const _)).aestronglyMeasurable.mul ?_
    unfold gS
    exact (((measurable_id.div_const _).pow_const _).max
      ((measurable_id.div_const _).pow_const _)).aestronglyMeasurable
  have hFnn : ∀ y ∈ Ioi (0:ℝ), 0 ≤ |Y y| * y ^ (-σ) * gS L σ βB εB y := by
    intro y hy
    have hy0 : (0:ℝ) < y := hy
    have := gS_nonneg L σ βB εB hy0.le hL0.le
    positivity
  have hint1 : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y) (Ioc 0 L) := by
    refine hI1'.mono' (hFm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn y hy.1)]
    exact hF1 y hy
  have hint2 : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y) (Ioi L) := by
    refine hG2.mono' (hFm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hL0.le) le_rfl))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn y (lt_trans hL0 hy))]
    exact hF2 y hy
  have hsplit : Ioi (0:ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL0.le).symm
  have hint : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y) (Ioi 0) := by
    rw [hsplit]; exact hint1.union hint2
  have hval : ∫ y in Ioi 0, |Y y| * y ^ (-σ) * gS L σ βB εB y ≤
      (100 * (paperCReflection d βA KA + paperCTest KA)) * Q ^ (-(1/50 : ℝ)) * N0 f +
        paperFarConst d βA KA / (1/25 - εB) * Q ^ (-(1/50 : ℝ)) * N0 f := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2]
    refine add_le_add ((setIntegral_mono_on hint1 hI1' measurableSet_Ioc hF1).trans hB1') ?_
    refine (setIntegral_mono_on hint2 hG2 measurableSet_Ioi hF2).trans ?_
    have hval2 : ∫ y in Ioi L, G2 y =
        paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * N0 f * (L ^ (εB - 26/25 + 1) / (1/25 - εB)) := by
      simp only [G2]
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hL0]
      have : εB - 26/25 + 1 = -(1/25 - εB) := by ring
      rw [this, neg_div, div_neg, neg_neg]
    rw [hval2]
    · have hp : L ^ (εB - 26/25 + 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      have hk3 : 0 ≤ paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * N0 f := by
        have := N0_nonneg f
        positivity
      have hd : 0 < 1/25 - εB := by linarith
      calc paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * N0 f * (L ^ (εB - 26/25 + 1) / (1/25 - εB))
          ≤ paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * N0 f * (1 / (1/25 - εB)) := by gcongr
        _ = _ := by ring
  exact ⟨hint, hval⟩

theorem paperSB_E_le {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (paperCutoff Q) i) {f : ℝ → ℝ} (hf : N0OK f) {σ : ℝ} (hσ1 : βB < σ)
    (hσ2 : σ ≤ varpi) :
    IntegrableOn (fun x => |SB cB ρB (paperE d Q cA ρA f) x| * x ^ (-σ))
        (Ioi (Q ^ (7/20 : ℝ))) ∧
      ∫ x in Ioi (Q ^ (7/20 : ℝ)), |SB cB ρB (paperE d Q cA ρA f) x| * x ^ (-σ) ≤
        paperSBConst d βA KA εB βB KB σ * Q ^ (-(1/50 : ℝ)) * N0 f := by
  have hL0 : 0 < Q ^ (7/20 : ℝ) := rpow_pos_of_pos (by linarith) _
  obtain ⟨hint, hval⟩ := paperE_gS P hQ hg hf hσ1 hσ2
  have hY := measurable_paperE d Q cA P.hA.meas hf.1
  have hεB := P.hB.eps_le
  have hεB0 := P.hB.eps_nn
  have hv := varpi_lt
  have hβB0 := P.βB0
  obtain ⟨hres1, hres2⟩ := SB_int_le P.hB P.βB0 hσ1 (by linarith) hL0 hY hint
  refine ⟨hres1, hres2.trans ?_⟩
  have hKB := P.hB.K_nonneg
  have hCG : 0 ≤ CG σ βB εB := by
    unfold CG
    have : 0 < σ - βB := by linarith
    have : 0 < σ + εB := by linarith
    positivity
  calc KB * CG σ βB εB * ∫ y in Ioi 0, |paperE d Q cA ρA f y| * y ^ (-σ) *
        gS (Q ^ (7/20 : ℝ)) σ βB εB y
      ≤ KB * CG σ βB εB * ((100 * (paperCReflection d βA KA + paperCTest KA)) * Q ^ (-(1/50 : ℝ)) * N0 f +
          paperFarConst d βA KA / (1/25 - εB) * Q ^ (-(1/50 : ℝ)) * N0 f) := by gcongr
    _ = _ := by unfold paperSBConst; ring

theorem paperU_norm_le {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ}
    {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ}
    (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (paperCutoff Q) i) {f : ℝ → ℝ} (hf : N0OK f)
    {σ : ℝ} (hσ1 : βB < σ) (hσ2 : σ ≤ varpi) :
    IntegrableOn (fun x => |paperU d Q cA ρA cB ρB f x| * x ^ (-σ)) (Ioi 0) ∧
      ∫ x in Ioi 0, |paperU d Q cA ρA cB ρB f x| * x ^ (-σ) ≤
        (2 * cAR d + paperSBConst d βA KA εB βB KB σ) * Q ^ (-(1/50 : ℝ)) * N0 f := by
  let L := paperCutoff Q
  have hL : 0 < L := rpow_pos_of_pos (by linarith) _
  have hd : 1 < kapR d := by linarith [P.hd, Nat.cast_nonneg (α := ℝ) JJ]
  obtain ⟨hIR, hR⟩ := Rop_small_int d hQ hd hf (P.βB0.trans hσ1.le) hσ2
  obtain ⟨hIS, hS⟩ := paperSB_E_le P hQ hg hf hσ1 hσ2
  let w : ℝ → ℝ := fun x => |paperU d Q cA ρA cB ρB f x| * x ^ (-σ)
  let r : ℝ → ℝ := fun x => |Rop d Q f x| * x ^ (-σ)
  let g : ℝ → ℝ := fun x => |SB cB ρB (paperE d Q cA ρA f) x| * x ^ (-σ)
  have er : ∀ x ∈ Ioo 0 L, w x = r x := by
    intro x hx
    have hx' : ¬ paperCutoff Q ≤ x := not_le.mpr hx.2
    simp only [w, r, paperU, ite_eq_right hx', abs_neg]
  have eg : ∀ x ∈ Ici L, w x = g x := by
    intro x hx
    simp only [w, g, paperU, ite_eq_left (show paperCutoff Q ≤ x from hx)]
  have ir : IntegrableOn w (Ioo 0 L) := (hIR.mono_set Ioo_subset_Ioc_self).congr_fun
    (fun x hx => (er x hx).symm) measurableSet_Ioo
  have hIS' : IntegrableOn g (Ici L) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hIS
  have ig : IntegrableOn w (Ici L) := hIS'.congr_fun (fun x hx => (eg x hx).symm) measurableSet_Ici
  have hsplit : Ioi (0 : ℝ) = Ioo 0 L ∪ Ici L := (Ioo_union_Ici_eq_Ioi hL).symm
  have hdis : Disjoint (Ioo (0 : ℝ) L) (Ici L) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_le_of_gt hx.2) hy
  change IntegrableOn w (Ioi 0) ∧ ∫ x in Ioi 0, w x ≤ _
  rw [hsplit]
  refine ⟨ir.union ig, ?_⟩
  rw [setIntegral_union hdis measurableSet_Ici ir ig,
    setIntegral_congr_fun measurableSet_Ioo er, setIntegral_congr_fun measurableSet_Ici eg,
    ← integral_Ioc_eq_integral_Ioo, integral_Ici_eq_integral_Ioi]
  exact (add_le_add hR hS).trans_eq (by ring)

theorem paperFpart_integrable {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => f t * paperBlockKernel c ρ j x t) (Ioi 0) := by
  refine (hf.2.const_mul _).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall (paperFpart_majorant h j hx)))
  exact hf.1.mul ((measurable_paperBlockKernel c h.meas j).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem paperSmoothAt_Rop_add (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d)
    (j : ℕ) {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g)
    {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    paperSmoothAt j (Rop d Q (f + g)) x m =
      paperSmoothAt j (Rop d Q f) x m + paperSmoothAt j (Rop d Q g) x m := by
  unfold paperSmoothAt
  rw [← intervalIntegral.integral_add (inner_integrable d hQ hd hf (Bk_pos j).le hx hm)
    (inner_integrable d hQ hd hg (Bk_pos j).le hx hm)]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv0 : 0 ≤ v := (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hv).1
  dsimp only
  rw [Rop_add d hQ hd hf hg (by have := Bk_pos j; positivity)]
  ring

theorem paperLargeBlock_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : 1 < kapR d)
    (j : ℕ) {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g) {x : ℝ} (hx : 0 < x) :
    paperLargeBlock d Q c ρ j (f + g) x =
      paperLargeBlock d Q c ρ j f x + paperLargeBlock d Q c ρ j g x := by
  unfold paperLargeBlock
  have hF : ∫ t in Ioi 0, (f + g) t * paperBlockKernel c ρ j x t =
      (∫ t in Ioi 0, f t * paperBlockKernel c ρ j x t) +
        ∫ t in Ioi 0, g t * paperBlockKernel c ρ j x t := by
    simp_rw [Pi.add_apply, add_mul]
    exact integral_add (paperFpart_integrable h j hf hx) (paperFpart_integrable h j hg hx)
  have ha : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
  dsimp only
  rw [hF, rpart_add h d hQ hd j hf hg hx,
    paperSmoothAt_Rop_add d hQ hd j hf hg hx ha, paperSmoothAt_Rop_add d hQ hd j hf hg hx hb,
    Rop_add d hQ hd hf hg (mul_pos ha hx), Rop_add d hQ hd hf hg (mul_pos hb hx)]
  ring

theorem paperLargeBlock_smul (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ)
    (j : ℕ) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paperLargeBlock d Q c ρ j (k • f) x = k * paperLargeBlock d Q c ρ j f x := by
  have hF : ∫ t in Ioi 0, (k • f) t * paperBlockKernel c ρ j x t =
      k * ∫ t in Ioi 0, f t * paperBlockKernel c ρ j x t := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, MeasureTheory.integral_const_mul]
  have hS (m : ℝ) : paperSmoothAt j (Rop d Q (k • f)) x m =
      k * paperSmoothAt j (Rop d Q f) x m := by
    unfold paperSmoothAt
    simp_rw [Rop_smul, mul_left_comm (kap0 _), intervalIntegral.integral_const_mul]
  unfold paperLargeBlock
  simp only [hF, hS, Rop_smul, rpart_smul]
  ring

theorem paperEt_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    (hβ : β < 1/2) (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    (j0 : ℕ) {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g) {x : ℝ} (hx : 0 < x) :
    paperEt d Q c ρ j0 (f + g) x = paperEt d Q c ρ j0 f x + paperEt d Q c ρ j0 g x := by
  have hd1 : 1 < kapR d := by linarith [Nat.cast_nonneg (α := ℝ) JJ]
  have he (j : ℕ) := paperLargeBlock_add h d hQ hd1 (j0+j) hf hg hx
  unfold paperEt
  simp only [he]
  rw [Summable.tsum_add (paperTail_bound h d hQ hd j0 hf hx).1 (paperTail_bound h d hQ hd j0 hg hx).1,
    Ws_add h hβ d hQ hd1 j0 hf hg hx, Rop_add d hQ hd1 hf hg (by positivity)]
  ring

theorem paperEt_smul (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (j : ℕ)
    (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paperEt d Q c ρ j (k • f) x = k * paperEt d Q c ρ j f x := by
  unfold paperEt
  simp only [Ws_smul, Rop_smul, paperLargeBlock_smul, tsum_mul_left]
  ring

theorem paperE_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    (hβ : β < 1/2) (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    {f g : ℝ → ℝ} (hf : N0OK f) (hg : N0OK g) {x : ℝ} (hx : 0 < x) :
    paperE d Q c ρ (f + g) x = paperE d Q c ρ f x + paperE d Q c ρ g x := by
  unfold paperE
  dsimp only
  split_ifs
  · let L := paperCutoff Q
    let i := idx L x
    let j := paperSmallBlocks (paperM0 Q (Xs L i))
    have he : zm L i (paperEt d Q c ρ j (f + g)) =
        zm L i (paperEt d Q c ρ j f) + zm L i (paperEt d Q c ρ j g) := by
      ext r
      unfold zm
      simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun p hp => by
        rw [paperEt_add h hβ d hQ hd j hf hg (by exact_mod_cast (mem_primesIn.mp hp).1.pos)]
    rw [paperEt_add h hβ d hQ hd _ hf hg hx, he, Dz_add]
    ring
  · exact paperEt_add h hβ d hQ hd _ hf hg hx

theorem paperE_smul (d : ℕ) (Q : ℝ) (c : ℕ → ℝ) (ρ : ℝ → ℝ) (k : ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    paperE d Q c ρ (k • f) x = k * paperE d Q c ρ f x := by
  unfold paperE
  dsimp only
  split_ifs
  · let L := paperCutoff Q
    let i := idx L x
    let j := paperSmallBlocks (paperM0 Q (Xs L i))
    have he : zm L i (paperEt d Q c ρ j (k • f)) =
        k • zm L i (paperEt d Q c ρ j f) := by
      ext r
      simp only [zm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, paperEt_smul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [paperEt_smul, he, Dz_smul]
    ring
  · exact paperEt_smul d Q c ρ _ k f x

theorem paperU_add {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ}
    {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ}
    (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (paperCutoff Q) i) {f g : ℝ → ℝ} (hf : N0OK f) (hg' : N0OK g) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), paperU d Q cA ρA cB ρB (f + g) x =
      paperU d Q cA ρA cB ρB f x + paperU d Q cA ρA cB ρB g x := by
  let L := paperCutoff Q
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := rpow_pos_of_pos hQ0 _
  have hd1 : 1 < kapR d := by linarith [P.hd, Nat.cast_nonneg (α := ℝ) JJ]
  have hβϖ := P.βBτ.trans_le P.τϖ
  have hs1 : varpi + εB ≤ 1 := by have := P.hB.eps_le; norm_num [varpi] at *; linarith
  have Af := SB_ae P.hB P.βB0 hβϖ hs1 hL0 (measurable_paperE d Q cA P.hA.meas hf.1)
    (paperE_gS P hQ hg hf hβϖ le_rfl).1
  have Ag := SB_ae P.hB P.βB0 hβϖ hs1 hL0 (measurable_paperE d Q cA P.hA.meas hg'.1)
    (paperE_gS P hQ hg hg' hβϖ le_rfl).1
  have hn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ≠ L :=
    ae_restrict_of_ae (volume.ae_ne L)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_of_ae_Ioi hL0.le Af,
    ae_of_ae_Ioi hL0.le Ag, hn] with x hx hAf hAg hxL'
  have hx0 : (0:ℝ) < x := hx
  unfold paperU
  split_ifs with hxL
  · have hxL'' : L < x := lt_of_le_of_ne hxL hxL'.symm
    obtain ⟨sf, inf⟩ := hAf hxL''
    obtain ⟨sg, ing⟩ := hAg hxL''
    rw [SB_congr P.hB.zero ρB hx0 (Y2 := fun y => paperE d Q cA ρA f y + paperE d Q cA ρA g y)
      (fun y hy => paperE_add P.hA P.βA1 d hQ0 P.hd hf hg' hy)]
    exact SB_add sf sg inf ing
  · rw [Rop_add d hQ0 hd1 hf hg' hx0]; ring

theorem paperU_smul {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    (Q k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    paperU d Q cA ρA cB ρB (k • f) x = k * paperU d Q cA ρA cB ρB f x := by
  unfold paperU
  split_ifs
  · have h : paperE d Q cA ρA (k • f) = fun y => k * paperE d Q cA ρA f y :=
      funext fun y => paperE_smul d Q cA ρA k f y
    rw [h, SB_smul]
  · rw [Rop_smul]; ring

theorem paperU_congr (d : ℕ) (Q : ℝ) (cA : ℕ → ℝ) (ρA : ℝ → ℝ)
    (cB : ℕ → ℝ) (ρB : ℝ → ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    paperU d Q cA ρA cB ρB f = paperU d Q cA ρA cB ρB g := by
  funext x
  unfold paperU
  rw [Rop_congr d Q h, paperE_congr d Q cA ρA h]

theorem paperSBConst_nonneg {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ}
    {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ}
    (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {σ : ℝ} (hσ : βB < σ) :
    0 ≤ paperSBConst d βA KA εB βB KB σ := by
  have hR := paperCReflection_nonneg d P.hA.K_nonneg P.βA1
  have hE := paperCTest_nonneg P.hA.K_nonneg
  have hF := paperFarConst_nonneg d P.hA.K_nonneg P.βA1
  have hKB := P.hB.K_nonneg
  have hε := P.hB.eps_le
  have hε0 := P.hB.eps_nn
  have hσβ : 0 < σ - βB := sub_pos.mpr hσ
  have hσε : 0 < σ + εB := add_pos_of_pos_of_nonneg (P.βB0.trans_lt hσ) hε0
  have hε1 : 0 < 1/25 - εB := by linarith
  unfold paperSBConst CG
  positivity

def paperUConst (d : ℕ) (βA KA εB βB KB τ : ℝ) : ℝ :=
  4 * cAR d + paperSBConst d βA KA εB βB KB varpi + paperSBConst d βA KA εB βB KB τ

theorem paperU_bound {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ}
    {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ}
    (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (paperCutoff Q) i) {f : ℝ → ℝ} (hf : N0OK f) :
    SpOK τ (paperU d Q cA ρA cB ρB f) ∧
      ∫ x in Ioi 0, |paperU d Q cA ρA cB ρB f x| * wfun τ x ≤
        paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) * N0 f := by
  let U := paperU d Q cA ρA cB ρB f
  have hm : Measurable U :=
    Measurable.ite measurableSet_Ici (measurable_SB cB P.hB.meas (measurable_paperE d Q cA P.hA.meas hf.1))
      (measurable_Rop_of_aesm d Q hf.1).neg
  obtain ⟨i1, h1⟩ := paperU_norm_le P hQ hg hf (P.βBτ.trans_le P.τϖ) le_rfl
  obtain ⟨i2, h2⟩ := paperU_norm_le P hQ hg hf P.βBτ P.τϖ
  have he : (fun x => |U x| * wfun τ x) =
      (fun x => |U x| * x ^ (-varpi)) + (fun x => |U x| * x ^ (-τ)) := by
    funext x
    simp only [wfun, Pi.add_apply, mul_add]
  change (AEStronglyMeasurable U (volume.restrict (Ioi 0)) ∧
    IntegrableOn (fun x => |U x| * wfun τ x) (Ioi 0)) ∧ ∫ x in Ioi 0, |U x| * wfun τ x ≤ _
  rw [he]
  refine ⟨⟨hm.aestronglyMeasurable, i1.add i2⟩, ?_⟩
  change ∫ x in Ioi 0, (|U x| * x ^ (-varpi) + |U x| * x ^ (-τ)) ≤ _
  rw [integral_add i1 i2]
  exact (add_le_add h1 h2).trans_eq (by unfold paperUConst; ring)

theorem paperExists_U {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ}
    {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ}
    (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (paperCutoff Q) i) :
    ∃ U : Sp τ →L[ℝ] Sp τ, (∀ f : Sp τ, (U f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f) ∧
      ‖U‖ ≤ paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) := by
  have hk : 0 ≤ paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) := by
    have := cAR_nonneg d
    have := paperSBConst_nonneg P (P.βBτ.trans_le P.τϖ)
    have := paperSBConst_nonneg P P.βBτ
    unfold paperUConst
    positivity
  refine Sp.exists_op hk (fun f => paperU d Q cA ρA cB ρB f)
    (fun f => (paperU_bound P hQ hg (Sp.n0ok f)).1) (fun f g => ?_) (fun k f => ?_)
    (fun f => (paperU_bound P hQ hg (Sp.n0ok f)).2.trans
      (mul_le_mul_of_nonneg_left (Sp.N0_le f) hk))
  · rw [paperU_congr d Q cA ρA cB ρB (Sp.coe_add f g)]
    filter_upwards [paperU_add P hQ hg (Sp.n0ok f) (Sp.n0ok g)] with x hx
    simpa using hx
  · rw [paperU_congr d Q cA ρA cB ρB (Sp.coe_smul k f)]
    exact Eventually.of_forall fun x => by simp [paperU_smul]

theorem paperKap_integrable (j : ℕ) {f : ℝ → ℝ} (hfm : Measurable f)
    (hfc : ContinuousOn f (Ioi 0)) {x m : ℝ} (hx : 0 < x)
    (hm : (2 : ℝ) ^ j ≤ m ∧ m ≤ (2 : ℝ) ^ (j + 1)) :
    IntegrableOn (fun t => f t * kap0 ((t / x - m) / Bk j)) (Ioi 0) := by
  let a := (2 : ℝ) ^ j * x
  let b := 3 * (2 : ℝ) ^ j * x
  have ha : 0 < a := by positivity
  obtain ⟨M, hM, hb⟩ := exists_bound_Icc hfc (p := a) (q := b) ha
  refine integrableOn_of_bound
    (hfm.mul (kap0_contDiff.continuous.measurable.comp
      (((measurable_id.div_const x).sub_const m).div_const (Bk j)))).aestronglyMeasurable
    (p := a) (q := b) (M := M * K0) fun t ht => ?_
  by_cases hk : kap0 ((t / x - m) / Bk j) = 0
  · rw [hk, mul_zero, abs_zero]
    exact indicator_nonneg (fun _ _ => mul_nonneg hM K0_nonneg) _
  · obtain ⟨h1, h2⟩ := paperKap_support j hx hm hk
    have hmem : t ∈ Icc a b := ⟨h1.le, h2.le⟩
    rw [indicator_of_mem hmem, abs_mul]
    exact mul_le_mul (hb t hmem) (abs_kap0_le _) (abs_nonneg _) hM

theorem paperFpart_eq {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f) (hfm : Measurable f)
    (hfc : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, f t * paperBlockKernel c ρ j x t) =
      fpart c ρ j f x + c (2 ^ j) * paperSmoothAt j f x ((2 : ℝ) ^ j) -
        c (2 ^ (j + 1)) * paperSmoothAt j f x ((2 : ℝ) ^ (j + 1)) := by
  let a : ℝ := 2 ^ j
  let b : ℝ := 2 ^ (j + 1)
  have hab : a ≤ b := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have ha : 0 ≤ a := by positivity
  have hb := ha.trans hab
  have hB := Bk_pos j
  let iW := fwK_integrable h j hf hx
  let iA := paperKap_integrable j hfm hfc hx ⟨(le_rfl : a ≤ a), hab⟩
  let iB := paperKap_integrable j hfm hfc hx ⟨hab, (le_rfl : b ≤ b)⟩
  let ca := (x * Bk j)⁻¹ * c (2 ^ j)
  let cb := (x * Bk j)⁻¹ * c (2 ^ (j + 1))
  have he : (fun t => f t * paperBlockKernel c ρ j x t) = fun t =>
      (f t * wK c ρ j x t + ca * (f t * kap0 ((t / x - a) / Bk j))) -
        cb * (f t * kap0 ((t / x - b) / Bk j)) := by
    funext t
    unfold paperBlockKernel
    dsimp only [a, b, ca, cb]
    ring
  have hWA : IntegrableOn (fun t => f t * wK c ρ j x t + ca * (f t * kap0 ((t / x - a) / Bk j))) (Ioi 0) :=
    iW.add (iA.const_mul ca)
  rw [he, MeasureTheory.integral_sub hWA (iB.const_mul cb),
    integral_add iW (iA.const_mul ca), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    int_kap_sub f hx hB ha, int_kap_sub f hx hB hb]
  unfold paperSmoothAt fpart
  dsimp only [ca, cb, a, b]
  field_simp

theorem paperLargeBlock_eq_of_anti {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (d : ℕ) (Q : ℝ) (j : ℕ) {f : ℝ → ℝ} (hf : N0OK f)
    (hfm : Measurable f) (hfc : ContinuousOn f (Ioi 0))
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y) {x : ℝ} (hx : 0 < x) :
    paperLargeBlock d Q c ρ j f x = Wl d Q c ρ j f x +
      c (2 ^ j) * f ((2 : ℝ) ^ j * x) - c (2 ^ (j + 1)) * f ((2 : ℝ) ^ (j + 1) * x) := by
  have hS (m : ℝ) (hm : 0 < m) : paperSmoothAt j (Rop d Q f) x m = -paperSmoothAt j f x m := by
    unfold paperSmoothAt
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v hv
    have hv0 := (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hv).1
    dsimp only
    rw [hR _ (by have := Bk_pos j; positivity)]
    ring
  unfold paperLargeBlock Wl
  dsimp only
  push_cast
  rw [paperFpart_eq h j hf hfm hfc hx, hS _ (by positivity), hS _ (by positivity),
    hR _ (by positivity), hR _ (by positivity)]
  ring

theorem paperEt_eq_of_anti {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ}
    (h : SM c ρ ε β K) (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ : ℝ) + 1 < kapR d)
    (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f) (hfm : Measurable f) (hfc : ContinuousOn f (Ioi 0))
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y) {x : ℝ} (hx : 0 < x)
    (hzero : Tendsto (fun j : ℕ => c (2 ^ (j0 + j)) * f ((2 : ℝ) ^ (j0 + j) * x)) atTop (𝓝 0)) :
    paperEt d Q c ρ j0 f x = Et d Q c ρ j0 f x := by
  let p : ℕ → ℝ := fun j => c (2 ^ (j0 + j)) * f ((2 : ℝ) ^ (j0 + j) * x)
  have hsum1 := (paperTail_bound h d hQ hd j0 hf hx).1.hasSum.tendsto_sum_nat
  have hsum2 := (tsum_Wl_le h d hQ hd j0 hf hx).1.hasSum.tendsto_sum_nat
  have he (N : ℕ) : ∑ j ∈ Finset.range N, paperLargeBlock d Q c ρ (j0 + j) f x =
      (∑ j ∈ Finset.range N, Wl d Q c ρ (j0 + j) f x) + p 0 - p N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, paperLargeBlock_eq_of_anti h d Q _ hf hfm hfc hR hx]
      simp only [p, Nat.add_succ]
      ring
  have hh := tendsto_nhds_unique hsum1 (((hsum2.add_const (p 0)).sub hzero).congr fun N => (he N).symm)
  unfold paperEt Et
  rw [hh, hR _ (by positivity), sub_zero]
  simp only [p, add_zero]
  ring

end Selberg.Positive
