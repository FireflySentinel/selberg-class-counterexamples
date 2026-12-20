module

public import SelbergDefinitions.RadialEuler.WeightedSolve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Selberg.RadialEuler

theorem one_le_weight {ξ t : ℝ} (hξ : 0 ≤ ξ) (ht : 0 ≤ t) : 1 ≤ (1 + t) ^ ξ :=
  Real.one_le_rpow (by linarith) hξ

theorem WBound.nonneg {ξ M : ℝ} {f : ℝ → ℝ} (hf : WBound ξ M f) : 0 ≤ M :=
  le_trans (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (abs_nonneg _)) (hf.2 0 le_rfl)

theorem WBound.add {ξ M N : ℝ} {f g : ℝ → ℝ} (hf : WBound ξ M f) (hg : WBound ξ N g) :
    WBound ξ (M + N) (f + g) := by
  refine ⟨hf.1.add hg.1, fun t ht => ?_⟩
  have hw : 0 ≤ (1 + t) ^ ξ := Real.rpow_nonneg (by linarith) ξ
  calc (1 + t) ^ ξ * |(f + g) t| ≤ (1 + t) ^ ξ * |f t| + (1 + t) ^ ξ * |g t| := by
        rw [Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ ≤ M + N := add_le_add (hf.2 t ht) (hg.2 t ht)

theorem WBound.smul {ξ M : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : WBound ξ M f) :
    WBound ξ (|a| * M) (a • f) := by
  refine ⟨hf.1.const_smul a, fun t ht => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.2 t ht) (abs_nonneg a)

theorem wsum {c w K : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 1 ≤ w) {u : ℕ → ℝ}
    (h : ∀ n, w * |u n| ≤ c ^ n * K) : Summable u ∧ w * |∑' n, u n| ≤ K / (1 - c) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hg : HasSum (fun n => c ^ n * K) (K / (1 - c)) := by
    rw [div_eq_inv_mul]
    exact (hasSum_geometric_of_lt_one hc0 hc1).mul_right K
  refine ⟨Summable.of_norm_bounded hg.summable fun n => ?_, ?_⟩
  · rw [Real.norm_eq_abs]
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hw) (h n)
  · have e : w * |∑' n, u n| = ‖∑' n, w * u n‖ := by
      rw [tsum_mul_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    rw [e]
    refine tsum_of_norm_bounded hg fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    exact h n

theorem weighted_solve {ξ c : ℝ} (hξ : 0 ≤ ξ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (T : (ℝ → ℝ) → ℝ → ℝ)
    (hTadd : ∀ f g M N, WBound ξ M f → WBound ξ N g → EqOn (T (f + g)) (T f + T g) (Ici 0))
    (hTsmul : ∀ (a : ℝ) f M, WBound ξ M f → EqOn (T (a • f)) (a • T f) (Ici 0))
    (hTbound : ∀ f M, WBound ξ M f → WBound ξ (c * M) (T f))
    {φ : ℝ → ℝ} {A : ℝ} (hφ : WBound ξ A φ) :
    ∃ f : ℝ → ℝ, WBound ξ (A / (1 - c)) f ∧ EqOn f (φ - T f) (Ici 0) := by
  have hA : 0 ≤ A := hφ.nonneg
  have hK : 0 ≤ A / (1 - c) := div_nonneg hA (by linarith)
  have hφs : ∀ n : ℕ, WBound ξ (c ^ n * A) (T^[n] φ) := by
    intro n
    induction n with
    | zero => simpa using hφ
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_comm (c ^ n) c, mul_assoc]
      exact hTbound _ _ ih
  have hterm : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      (1 + t) ^ ξ * |(-1 : ℝ) ^ n * T^[n] φ t| ≤ c ^ n * A := by
    intro n t ht
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hφs n).2 t ht
  set S : ℕ → ℝ → ℝ := fun N t => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * T^[n] φ t with hSdef
  have hS : ∀ N : ℕ, (∃ M, WBound ξ M (S N)) ∧
      EqOn (T (S N)) (fun t => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * T (T^[n] φ) t) (Ici 0) := by
    intro N
    induction N with
    | zero =>
      have h0 : S 0 = (0 : ℝ) • φ := by
        funext t
        simp [hSdef]
      refine ⟨⟨0, ?_⟩, fun t ht => ?_⟩
      · rw [h0]
        have := hφ.smul 0
        rwa [abs_zero, zero_mul] at this
      · rw [h0, hTsmul 0 φ A hφ ht]
        simp
    | succ N ih =>
      obtain ⟨⟨M, hM⟩, hE⟩ := ih
      have hg := (hφs N).smul ((-1 : ℝ) ^ N)
      have hsplit : S (N + 1) = S N + ((-1 : ℝ) ^ N) • T^[N] φ := by
        funext t
        simp [hSdef, Finset.sum_range_succ]
      refine ⟨⟨_, by rw [hsplit]; exact hM.add hg⟩, fun t ht => ?_⟩
      have h1 : T (S N) t = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * T (T^[n] φ) t := hE ht
      rw [hsplit, hTadd _ _ _ _ hM hg ht, Pi.add_apply, h1, hTsmul _ _ _ (hφs N) ht]
      simp [Finset.sum_range_succ]
  set f : ℝ → ℝ := fun t => ∑' n, (-1 : ℝ) ^ n * T^[n] φ t with hfdef
  have htail : ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      (1 + t) ^ ξ * |f t - S N t| ≤ c ^ N * (A / (1 - c)) := by
    intro N t ht
    have hw := one_le_weight hξ ht
    have hsum := (wsum (u := fun n => (-1 : ℝ) ^ n * T^[n] φ t) hc0 hc1 hw
      fun n => hterm n t ht).1
    have hsplit := hsum.sum_add_tsum_nat_add N
    have heq : f t - S N t = ∑' i, (-1 : ℝ) ^ (i + N) * T^[i + N] φ t := by
      simp only [hfdef, hSdef]
      linarith
    rw [heq, ← mul_div_assoc]
    refine (wsum hc0 hc1 hw fun i => ?_).2
    calc (1 + t) ^ ξ * |(-1 : ℝ) ^ (i + N) * T^[i + N] φ t| ≤ c ^ (i + N) * A :=
          hterm (i + N) t ht
      _ = c ^ i * (c ^ N * A) := by rw [pow_add, mul_assoc]
  have hfc : ContinuousOn f (Ici 0) :=
    continuousOn_tsum (f := fun n t => (-1 : ℝ) ^ n * T^[n] φ t) (u := fun n => c ^ n * A)
      (fun n => continuousOn_const.mul (hφs n).1)
      ((summable_geometric_of_lt_one hc0 hc1).mul_right A) fun n t ht => by
        rw [Real.norm_eq_abs]
        exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ ht))
          (hterm n t ht)
  have he : ∀ N : ℕ, WBound ξ (c ^ N * (A / (1 - c))) (f - S N) := fun N =>
    ⟨hfc.sub (hS N).1.choose_spec.1, fun t ht => htail N t ht⟩
  refine ⟨f, ⟨hfc, fun t ht => by simpa [hSdef] using htail 0 t ht⟩, fun t ht => ?_⟩
  have hw := one_le_weight hξ ht
  have key : ∀ N : ℕ, |f t - (φ - T f) t| ≤ c ^ N * (2 * (A / (1 - c))) := by
    intro N
    obtain ⟨M, hM⟩ := (hS N).1
    have h1 := hTadd (S N) (f - S N) M _ hM (he N) ht
    rw [add_sub_cancel] at h1
    have h1' : T f t = T (S N) t + T (f - S N) t := h1
    have h5 : T (S N) t = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * T (T^[n] φ) t := (hS N).2 ht
    have h4 : S (N + 1) t = φ t - ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * T (T^[n] φ) t := by
      simp only [hSdef]
      rw [Finset.sum_range_succ', sub_eq_neg_add, ← Finset.sum_neg_distrib]
      simp [pow_succ, Function.iterate_succ_apply']
    have hcN : 0 ≤ c ^ N := pow_nonneg hc0 N
    have e1 : |f t - S (N + 1) t| ≤ c ^ N * (A / (1 - c)) :=
      calc |f t - S (N + 1) t| ≤ (1 + t) ^ ξ * |f t - S (N + 1) t| :=
            le_mul_of_one_le_left (abs_nonneg _) hw
        _ ≤ c ^ (N + 1) * (A / (1 - c)) := htail (N + 1) t ht
        _ ≤ c ^ N * (A / (1 - c)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1.le (Nat.le_succ N)) hK
    have e2 : |T (f - S N) t| ≤ c ^ N * (A / (1 - c)) :=
      calc |T (f - S N) t| ≤ (1 + t) ^ ξ * |T (f - S N) t| :=
            le_mul_of_one_le_left (abs_nonneg _) hw
        _ ≤ c * (c ^ N * (A / (1 - c))) := (hTbound _ _ (he N)).2 t ht
        _ ≤ 1 * (c ^ N * (A / (1 - c))) :=
            mul_le_mul_of_nonneg_right hc1.le (mul_nonneg hcN hK)
        _ = c ^ N * (A / (1 - c)) := one_mul _
    have ex : f t - (φ - T f) t = (f t - S (N + 1) t) + T (f - S N) t := by
      rw [Pi.sub_apply]
      linarith
    rw [ex]
    calc |(f t - S (N + 1) t) + T (f - S N) t| ≤ |f t - S (N + 1) t| + |T (f - S N) t| :=
          abs_add_le _ _
      _ ≤ c ^ N * (A / (1 - c)) + c ^ N * (A / (1 - c)) := add_le_add e1 e2
      _ = c ^ N * (2 * (A / (1 - c))) := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (2 * (A / (1 - c)))
  rw [zero_mul] at hlim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim key))

theorem weighted_solve_lipschitz {ξ c : ℝ} (hc1 : c < 1)
    (T : (ℝ → ℝ) → ℝ → ℝ)
    (hTadd : ∀ f g M N, WBound ξ M f → WBound ξ N g → EqOn (T (f + g)) (T f + T g) (Ici 0))
    (hTbound : ∀ f M, WBound ξ M f → WBound ξ (c * M) (T f))
    {φ φ' f f' : ℝ → ℝ} {M M' δ : ℝ} (hf : WBound ξ M f) (hf' : WBound ξ M' f')
    (hsol : EqOn f (φ - T f) (Ici 0)) (hsol' : EqOn f' (φ' - T f') (Ici 0))
    (hδ : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ξ * |φ t - φ' t| ≤ δ) :
    ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ξ * |f t - f' t| ≤ δ / (1 - c) := by
  set E := (fun t => (1 + t) ^ ξ * |f t - f' t|) '' Ici 0 with hE
  have hbdd : BddAbove E := by
    refine ⟨M + M', ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hw : 0 ≤ (1 + t) ^ ξ := Real.rpow_nonneg (by linarith [mem_Ici.mp ht]) ξ
    calc (1 + t) ^ ξ * |f t - f' t| ≤ (1 + t) ^ ξ * |f t| + (1 + t) ^ ξ * |f' t| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) hw
      _ ≤ M + M' := add_le_add (hf.2 t ht) (hf'.2 t ht)
  set D := sSup E with hD
  have hle : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ξ * |f t - f' t| ≤ D :=
    fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hgD : WBound ξ D (f - f') := ⟨hf.1.sub hf'.1, hle⟩
  have hTD := hTbound _ _ hgD
  have hDle : D ≤ δ + c * D := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hw : 0 ≤ (1 + t) ^ ξ := Real.rpow_nonneg (by linarith [mem_Ici.mp ht]) ξ
    have h1 := hTadd (f - f') f' D M' hgD hf' ht
    rw [sub_add_cancel] at h1
    have h1' : T f t = T (f - f') t + T f' t := h1
    have h2 : f t = φ t - T f t := hsol ht
    have h3 : f' t = φ' t - T f' t := hsol' ht
    have e : f t - f' t = (φ t - φ' t) - T (f - f') t := by linarith
    show (1 + t) ^ ξ * |f t - f' t| ≤ δ + c * D
    rw [e]
    calc (1 + t) ^ ξ * |(φ t - φ' t) - T (f - f') t|
        ≤ (1 + t) ^ ξ * |φ t - φ' t| + (1 + t) ^ ξ * |T (f - f') t| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) hw
      _ ≤ δ + c * D := add_le_add (hδ t ht) (hTD.2 t ht)
  have hDδ : D ≤ δ / (1 - c) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact fun t ht => (hle t ht).trans hDδ

end Selberg.RadialEuler
