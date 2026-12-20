module

public import SelbergDefinitions.Positive.R0Cut
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

noncomputable section

open Set Filter Topology Finset

namespace Selberg.Positive

def cutoff (x : ℝ) : ℝ := 1 - Real.smoothTransition (x - 1)

theorem cutoff_contDiff : ContDiff ℝ 1 cutoff := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem cutoff_of_le {x : ℝ} (h : x ≤ 1) : cutoff x = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem cutoff_of_ge {x : ℝ} (h : 2 ≤ x) : cutoff x = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := by
  unfold cutoff
  linarith [Real.smoothTransition.le_one (x - 1)]

theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := by
  unfold cutoff
  linarith [Real.smoothTransition.nonneg (x - 1)]

theorem cutoff_antitone : Antitone cutoff := by
  intro x y hxy
  unfold cutoff
  linarith [Real.smoothTransition.monotone (show x - 1 ≤ y - 1 by linarith)]

theorem cutoff_differentiable : Differentiable ℝ cutoff :=
  cutoff_contDiff.differentiable (by norm_num)

theorem continuous_deriv_cutoff : Continuous (deriv cutoff) :=
  cutoff_contDiff.continuous_deriv le_rfl

theorem deriv_cutoff_eq_zero {x : ℝ} (hx : x ∉ Set.Icc 1 2) : deriv cutoff x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have : cutoff =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact cutoff_of_le (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  · have : cutoff =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact cutoff_of_ge (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]

theorem cutoff_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |x * deriv cutoff x| ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_deriv_cutoff.continuousOn
  refine ⟨2 * max B 0, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · have h1 := hB x hx
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul, abs_of_pos (by linarith [hx.1])]
    exact mul_le_mul hx.2 (h1.trans (le_max_left _ _)) (abs_nonneg _) (by norm_num)
  · rw [deriv_cutoff_eq_zero hx, mul_zero, abs_zero]
    positivity

def cutoffM : ℝ := cutoff_deriv_bound.choose

theorem cutoffM_nonneg : 0 ≤ cutoffM := cutoff_deriv_bound.choose_spec.1

theorem cutoffM_bound (x : ℝ) : |x * deriv cutoff x| ≤ cutoffM := cutoff_deriv_bound.choose_spec.2 x

theorem hasDerivAt_cutoff_div {a : ℝ} (x : ℝ) :
    HasDerivAt (fun x => cutoff (x / a)) (deriv cutoff (x / a) / a) x := by
  have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) x := (hasDerivAt_id x).div_const a
  have h2 := (cutoff_differentiable (x / a)).hasDerivAt.comp x h1
  exact h2.congr_deriv (by ring)

theorem continuous_cutoff_div (a : ℝ) : Continuous fun x => cutoff (x / a) :=
  cutoff_differentiable.continuous.comp (continuous_id.div_const a)

theorem abs_mul_deriv_cutoff_div (a : ℝ) (x : ℝ) :
    |x * (deriv cutoff (x / a) / a)| ≤ cutoffM := by
  rw [show x * (deriv cutoff (x / a) / a) = x / a * deriv cutoff (x / a) by ring]
  exact cutoffM_bound _

def piece0 (L₀ x : ℝ) : ℝ := cutoff (x / L₀)

def piece (L₀ : ℝ) (j : ℕ) (x : ℝ) : ℝ := cutoff (x / (L₀ * 2 ^ (j + 1))) - cutoff (x / (L₀ * 2 ^ j))

def piece' (L₀ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  deriv cutoff (x / (L₀ * 2 ^ (j + 1))) / (L₀ * 2 ^ (j + 1)) -
    deriv cutoff (x / (L₀ * 2 ^ j)) / (L₀ * 2 ^ j)

theorem piece_telescope (L₀ x : ℝ) (N : ℕ) :
    piece0 L₀ x + ∑ j ∈ range N, piece L₀ j x = cutoff (x / (L₀ * 2 ^ N)) := by
  induction N with
  | zero => simp [piece0]
  | succ N ih =>
    rw [sum_range_succ, ← add_assoc, ih, piece]
    ring

theorem piece_hasDerivAt (L₀ : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (piece L₀ j) (piece' L₀ j x) x :=
  (hasDerivAt_cutoff_div x).sub (hasDerivAt_cutoff_div x)

theorem continuous_piece' (L₀ : ℝ) (j : ℕ) : Continuous (piece' L₀ j) :=
  ((continuous_deriv_cutoff.comp (continuous_id.div_const _)).div_const _).sub
    ((continuous_deriv_cutoff.comp (continuous_id.div_const _)).div_const _)

theorem continuous_piece (L₀ : ℝ) (j : ℕ) : Continuous (piece L₀ j) :=
  (continuous_cutoff_div _).sub (continuous_cutoff_div _)

theorem piece_nonneg {L₀ : ℝ} (hL₀ : 0 < L₀) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ piece L₀ j x := by
  unfold piece
  have h : x / (L₀ * 2 ^ (j + 1)) ≤ x / (L₀ * 2 ^ j) :=
    div_le_div_of_nonneg_left hx (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hL₀.le)
  linarith [cutoff_antitone h]

theorem piece_le_one (L₀ : ℝ) (j : ℕ) (x : ℝ) : piece L₀ j x ≤ 1 := by
  unfold piece
  linarith [cutoff_le_one (x / (L₀ * 2 ^ (j + 1))), cutoff_nonneg (x / (L₀ * 2 ^ j))]

theorem piece_eq_zero {L₀ : ℝ} (hL₀ : 0 < L₀) (j : ℕ) {x : ℝ}
    (hx : x < L₀ * 2 ^ j ∨ 4 * (L₀ * 2 ^ j) < x) : piece L₀ j x = 0 ∧ piece' L₀ j x = 0 := by
  have hZ : 0 < L₀ * 2 ^ j := by positivity
  have e : L₀ * 2 ^ (j + 1) = 2 * (L₀ * 2 ^ j) := by ring
  unfold piece piece'
  rw [e]
  rcases hx with hx | hx
  · have h1 : x / (2 * (L₀ * 2 ^ j)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h2 : x / (L₀ * 2 ^ j) < 1 := by rw [div_lt_one hZ]; linarith
    rw [cutoff_of_le h1.le, cutoff_of_le h2.le, deriv_cutoff_eq_zero (fun h => by linarith [h.1]),
      deriv_cutoff_eq_zero (fun h => by linarith [h.1])]
    simp
  · have h1 : 2 < x / (2 * (L₀ * 2 ^ j)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h2 : 4 < x / (L₀ * 2 ^ j) := by rw [lt_div_iff₀ hZ]; linarith
    rw [cutoff_of_ge h1.le, cutoff_of_ge (by linarith), deriv_cutoff_eq_zero (fun h => by linarith [h.2]),
      deriv_cutoff_eq_zero (fun h => by linarith [h.2])]
    simp

theorem abs_mul_piece'_le (L₀ : ℝ) (j : ℕ) (x : ℝ) :
    |x * piece' L₀ j x| ≤ 2 * cutoffM := by
  unfold piece'
  rw [mul_sub]
  calc _ ≤ |x * (deriv cutoff (x / (L₀ * 2 ^ (j + 1))) / (L₀ * 2 ^ (j + 1)))| +
        |x * (deriv cutoff (x / (L₀ * 2 ^ j)) / (L₀ * 2 ^ j))| := abs_sub _ _
    _ ≤ cutoffM + cutoffM :=
        add_le_add (abs_mul_deriv_cutoff_div _ x)
          (abs_mul_deriv_cutoff_div _ x)
    _ = 2 * cutoffM := by ring

theorem piece0_eq_zero {L₀ : ℝ} (hL₀ : 0 < L₀) {x : ℝ} (hx : 2 * L₀ ≤ x) : piece0 L₀ x = 0 :=
  cutoff_of_ge (by rw [le_div_iff₀ hL₀]; linarith)

theorem cutoff_eventually_one {L₀ : ℝ} (hL₀ : 0 < L₀) (x : ℝ) :
    ∀ᶠ N : ℕ in atTop, cutoff (x / (L₀ * 2 ^ N)) = 1 := by
  have ht : Tendsto (fun N : ℕ => L₀ * (2 : ℝ) ^ N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hL₀
  filter_upwards [ht.eventually_ge_atTop x] with N hN
  exact cutoff_of_le (by rw [div_le_one (by positivity)]; exact hN)

theorem piece_contDiff (L₀ : ℝ) (j : ℕ) : ContDiff ℝ 2 (piece L₀ j) := by
  have hc : ContDiff ℝ 2 cutoff :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (hc.comp (contDiff_id.div_const _)).sub (hc.comp (contDiff_id.div_const _))

theorem testFn_piece_mul {L₀ : ℝ} (hL₀ : 0 < L₀) (j : ℕ) {g g' : ℝ → ℝ} {B : ℝ}
    (hg : ∀ x, 0 < x → HasDerivAt g (g' x) x) (hgc : ContinuousOn g (Ioi 0))
    (hgc' : ContinuousOn g' (Ioi 0)) (hg2 : ContDiffOn ℝ 2 g (Ioi 0))
    (hB : ∀ x, L₀ * 2 ^ j ≤ x → x ≤ 4 * (L₀ * 2 ^ j) → |g x| + |x * g' x| ≤ B) :
    TestFn (L₀ * 2 ^ j) ((1 + 2 * cutoffM) * B) (fun x => piece L₀ j x * g x)
      (fun x => piece' L₀ j x * g x + piece L₀ j x * g' x) := by
  have hZ : 0 < L₀ * 2 ^ j := by positivity
  have hB0 : 0 ≤ B := by
    have := hB (L₀ * 2 ^ j) le_rfl (by linarith)
    exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans this
  have hM := cutoffM_nonneg
  refine ⟨fun x hx => ((piece_hasDerivAt L₀ j x).mul (hg x hx)), ?_, fun x hx => ?_,
    fun x hx => ?_, (piece_contDiff L₀ j).contDiffOn.mul hg2⟩
  · exact ((continuous_piece' L₀ j).continuousOn.mul hgc).add
      ((continuous_piece L₀ j).continuousOn.mul hgc')
  · simp only [(piece_eq_zero hL₀ j hx).1, zero_mul]
  · by_cases hxI : L₀ * 2 ^ j ≤ x ∧ x ≤ 4 * (L₀ * 2 ^ j)
    · have h1 := hB x hxI.1 hxI.2
      have hp0 := piece_nonneg hL₀ j hx.le
      have hp1 := piece_le_one L₀ j x
      have hp' := abs_mul_piece'_le L₀ j x
      have e : x * (piece' L₀ j x * g x + piece L₀ j x * g' x) =
          (x * piece' L₀ j x) * g x + piece L₀ j x * (x * g' x) := by ring
      rw [e, abs_mul]
      calc |piece L₀ j x| * |g x| + |x * piece' L₀ j x * g x + piece L₀ j x * (x * g' x)|
          ≤ 1 * |g x| + (2 * cutoffM * |g x| + 1 * |x * g' x|) := by
            gcongr
            · rw [abs_of_nonneg hp0]; exact hp1
            · calc _ ≤ |x * piece' L₀ j x * g x| + |piece L₀ j x * (x * g' x)| := abs_add_le _ _
                _ ≤ _ := by
                  rw [abs_mul, abs_mul (piece L₀ j x)]
                  gcongr
                  rw [abs_of_nonneg hp0]; exact hp1
        _ ≤ (1 + 2 * cutoffM) * (|g x| + |x * g' x|) := by
            nlinarith [abs_nonneg (g x), abs_nonneg (x * g' x)]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
    · rw [not_and_or, not_le, not_le] at hxI
      obtain ⟨h1, h2⟩ := piece_eq_zero hL₀ j hxI
      rw [h1, h2]
      simp only [zero_mul, abs_zero, add_zero, mul_zero]
      exact mul_nonneg (by linarith) hB0

end Selberg.Positive
