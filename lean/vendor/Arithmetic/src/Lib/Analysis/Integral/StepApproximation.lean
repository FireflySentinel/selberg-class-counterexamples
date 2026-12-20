module

public import Lib.Analysis.Integral.Profile
public import Lib.Analysis.TensorPowerTrick

@[expose] public section

open MeasureTheory Set NNReal Filter Topology Metric

namespace MeasureTheory.Profile

theorem induction_on_Ioc {κ : Type} [Fintype κ] [DecidableEq κ] {P : (κ → Profile) → Prop}
    (zero : P 0) (interval : ∀ k s t, P (Pi.single k (indicator 1 (Ioc s t))))
    (add : ∀ γ δ, P γ → P δ → P (γ + δ)) (smul : ∀ (c : ℝ≥0) γ, P γ → P (c • γ))
    (limit : ∀ {γ} {δ : ℕ → κ → Profile} {C : ℝ≥0}, (∀ n, P (δ n)) →
      (∀ n, δ n ≤ C • 1) → γ ≤ C • 1 →
      (∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (γ k μ))) → P γ)
    (γ : κ → Profile) : P γ := by
  obtain ⟨C, le⟩ := exists_uniform_bound_of_finite γ
  obtain ⟨r, -, pos, fine⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let mean (k n) (z : ℤ) := min C (⨍ x in closedBall (z * r n) (r n), (γ k x : ℝ)).toNNReal
  let index (n) (μ : ℝ) := ⌈μ / r n⌉
  let cells (n : ℕ) := Finset.Icc (index n (-n)) (index n n)
  let δ (n) : κ → Profile :=
    ∑ k, ∑ z ∈ cells n, mean k n z • Pi.single k (indicator 1 (Ioc ((z - 1) * r n) (z * r n)))
  have cell {n μ} (z : ℤ) : μ ∈ Ioc ((z - 1) * r n) (z * r n) ↔ index n μ = z := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ (pos n), div_le_iff₀ (pos n), mem_Ioc]
  have value (n k μ) : δ n k μ = if index n μ ∈ cells n then mean k n (index n μ) else 0 := by
    simp [δ, Pi.single_apply, indicator_apply, cell, -mem_Ioc]
  have steps (n) : P (δ n) := Finset.sum_induction _ P add zero fun k _ =>
    Finset.sum_induction _ P add zero fun z _ => smul _ _ (interval ..)
  refine limit (C := C) steps (fun n k μ => by simp [value, apply_ite (· ≤ C), mean])
    (fun k μ => by simp [le]) (ae_all_iff.2 fun k => ?_)
  have integrable : LocallyIntegrable (γ k · : ℝ → ℝ) :=
    (memLp_top_of_bound (by fun_prop) C (.of_forall (by simp [le]))).locallyIntegrable le_top
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume integrable 1] with μ lebesgue
  have near (n) : μ ∈ closedBall (index n μ * r n) (1 * r n) := by
    grind [Real.closedBall_eq_Icc, (cell (index n μ)).2 rfl]
  have means : Tendsto (fun n => mean k n (index n μ)) atTop (𝓝 (γ k μ)) := by
    simpa [le] using tendsto_const_nhds (x := C).min
      (tendsto_real_toNNReal (lebesgue _ r fine (.of_forall near)))
  refine means.congr' ((eventually_ge_atTop ⌈|μ|⌉₊).mono fun n large => ?_)
  obtain ⟨lower, upper⟩ : -(n : ℝ) ≤ μ ∧ μ ≤ n := abs_le.1 (Nat.ceil_le.1 large)
  have mono : Monotone (index n) := Int.ceil_mono.comp (monotone_id.div_const (pos n).le)
  have mem : index n μ ∈ cells n := Finset.mem_Icc.2 ⟨mono lower, mono upper⟩
  simp [value, mem]

end MeasureTheory.Profile
