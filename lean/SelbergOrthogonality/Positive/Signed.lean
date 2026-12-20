module

public import SelbergDefinitions.Positive.Signed
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral

namespace Selberg.Positive

theorem sum_Icc_sub_sum_Icc (c : ℕ → ℝ) {a t : ℝ} (_ha : 0 ≤ a) (hat : a ≤ t) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, c k - ∑ k ∈ Icc 0 ⌊a⌋₊, c k = ∑ k ∈ Ioc ⌊a⌋₊ ⌊t⌋₊, c k := by
  have hf : ⌊a⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hat
  rw [sub_eq_iff_eq_add, ← sum_union]
  · congr 1
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc, zero_le, true_and]
    omega
  · rw [disjoint_left]
    intro k hk hk'
    simp only [mem_Icc, mem_Ioc] at hk hk'
    omega

theorem sInt_eq {c : ℕ → ℝ} {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b)) :
    sInt c ρ a b φ = φ b * cumul c ρ a b - ∫ t in a..b, φ' t * cumul c ρ a t := by
  set P : ℝ → ℝ := fun u => ∫ m in a..u, ρ m with hPdef
  set U : ℝ → ℝ := fun u => cumul c ρ a u with hUdef
  set Ca : ℝ := ∑ k ∈ Icc 0 ⌊a⌋₊, c k with hCa
  have hderiv : ∀ t ∈ Set.Icc a b, deriv φ t = φ' t := fun t ht => (hφ t ht).deriv
  have hint : IntegrableOn (deriv φ) (Set.Icc a b) := by
    refine (hφ'.integrableOn_compact isCompact_Icc).congr_fun (fun t ht => (hderiv t ht).symm)
      measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c ha.le hab
    (fun t ht => (hφ t ht).differentiableAt) hint
  have hρi : ∀ t ∈ Set.uIcc a b, ContinuousAt ρ t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hρ.continuousAt (Ioi_mem_nhds (ha.trans_le ht.1))
  have hP : ∀ t ∈ Set.uIcc a b, HasDerivAt P (ρ t) t := by
    intro t ht
    have ht' := ht
    rw [Set.uIcc_of_le hab] at ht'
    refine integral_hasDerivAt_right ?_ ?_ (hρi t ht)
    · refine ContinuousOn.intervalIntegrable fun u hu => (hρi u ?_).continuousWithinAt
      rw [Set.uIcc_of_le ht'.1] at hu
      rw [Set.uIcc_of_le hab]
      exact ⟨hu.1, hu.2.trans ht'.2⟩
    · exact hρ.stronglyMeasurableAtFilter isOpen_Ioi t (ha.trans_le ht'.1)
  have hρc : ContinuousOn ρ (Set.uIcc a b) := fun t ht => (hρi t ht).continuousWithinAt
  have hφc : ContinuousOn φ' (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hPc : ContinuousOn P (Set.uIcc a b) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hparts := integral_mul_deriv_eq_deriv_mul (u := φ) (v := P)
    (u' := φ') (v' := ρ) (fun t ht => hφ t (by rwa [Set.uIcc_of_le hab] at ht)) hP
    (hφc.intervalIntegrable) (hρc.intervalIntegrable)
  have hPa : P a = 0 := by simp [hPdef]
  rw [hPa, mul_zero, sub_zero] at hparts
  have hS : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = Ca + U t + P t := by
    intro t ht
    simp only [hUdef, hPdef, hCa]
    unfold cumul
    rw [← sum_Icc_sub_sum_Icc c ha.le ht.1]
    ring
  have hφPi : IntervalIntegrable (fun t => φ' t * P t) volume a b := (hφc.mul hPc).intervalIntegrable
  have h1' : IntervalIntegrable (fun t => φ' t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (integrableOn_mul_sum_Icc c ha.le hint).congr_fun
      (fun t ht => by show deriv φ t * _ = _; rw [hderiv t ht]) measurableSet_Icc
  have hcumint : IntervalIntegrable (fun t => φ' t * U t) volume a b := by
    refine ((h1'.sub (hφc.intervalIntegrable.mul_const Ca)).sub hφPi).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    show _ = _ * _
    dsimp only
    rw [hS t ⟨ht.1.le, ht.2⟩]
    ring
  have habel' : ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, c k * φ k =
      φ b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - φ a * Ca -
        ∫ t in a..b, φ' t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
    rw [integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    rw [← integral_Icc_eq_integral_Ioc] at habel
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hderiv t ht])] at habel
    rw [← habel]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hftc : ∫ t in a..b, φ' t = φ b - φ a :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hφ t (by rwa [Set.uIcc_of_le hab] at ht))
      hφc.intervalIntegrable
  have hsplit : ∫ t in a..b, φ' t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      (φ b - φ a) * Ca + (∫ t in a..b, φ' t * U t) + ∫ t in a..b, φ' t * P t := by
    calc ∫ t in a..b, φ' t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k
        = ∫ t in a..b, (φ' t * Ca + φ' t * U t + φ' t * P t) := by
          refine integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hab] at ht
          rw [hS t ht]
          ring
      _ = (∫ t in a..b, φ' t * Ca) + (∫ t in a..b, φ' t * U t) + ∫ t in a..b, φ' t * P t := by
          rw [intervalIntegral.integral_add ((hφc.intervalIntegrable.mul_const Ca).add hcumint) hφPi,
            intervalIntegral.integral_add (hφc.intervalIntegrable.mul_const Ca) hcumint]
      _ = _ := by rw [intervalIntegral.integral_mul_const, hftc]
  have hb := hS b ⟨hab, le_rfl⟩
  have hρφ : ∫ m in a..b, ρ m * φ m = ∫ m in a..b, φ m * ρ m :=
    integral_congr (fun t _ => mul_comm _ _)
  have hUb : cumul c ρ a b = U b := rfl
  have hUt : (∫ t in a..b, φ' t * cumul c ρ a t) = ∫ t in a..b, φ' t * U t := rfl
  unfold sInt
  rw [habel', hρφ, hparts, hsplit, hb, hUb, hUt]
  ring

theorem abs_sInt_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Set.Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ContinuousOn φ' (Set.Icc a b)) {S : ℝ}
    (hS : ∀ t ∈ Set.Icc a b, |cumul c ρ a t| ≤ S) :
    |sInt c ρ a b φ| ≤ S * (|φ b| + ∫ t in a..b, |φ' t|) := by
  rw [sInt_eq hρ ha hab hφ hφ']
  have h1 : |φ b * cumul c ρ a b| ≤ S * |φ b| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS b ⟨hab, le_rfl⟩) (abs_nonneg _)
  have h2 : |∫ t in a..b, φ' t * cumul c ρ a t| ≤ S * ∫ t in a..b, |φ' t| := by
    rw [← intervalIntegral.integral_const_mul (μ := volume)]
    have := intervalIntegral.norm_integral_le_of_norm_le hab (f := fun t => φ' t * cumul c ρ a t)
      (g := fun t => S * |φ' t|) (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hS t ⟨ht.1.le, ht.2⟩) (abs_nonneg _))
      ((ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hφ'.abs).const_mul _)
    simpa [Real.norm_eq_abs] using this
  calc |φ b * cumul c ρ a b - ∫ t in a..b, φ' t * cumul c ρ a t|
      ≤ |φ b * cumul c ρ a b| + |∫ t in a..b, φ' t * cumul c ρ a t| := abs_sub _ _
    _ ≤ S * |φ b| + S * ∫ t in a..b, |φ' t| := add_le_add h1 h2
    _ = _ := by ring

end Selberg.Positive
