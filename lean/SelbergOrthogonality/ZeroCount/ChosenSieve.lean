module

public import SelbergOrthogonality.DensityUpper.LargeValues.KusminLandau
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem sep_inv_side {S : Finset ℕ} {f : ℕ → ℝ} {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 1 ≤ M)
    (hpos : ∀ u ∈ S, Δ ≤ f u) (hle : ∀ u ∈ S, f u ≤ M * Δ)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → Δ ≤ |f u - f u'|) :
    ∑ u ∈ S, 1 / f u ≤ (1 + Real.log M) / Δ := by
  set φ : ℕ → ℕ := fun u => ⌊f u / Δ⌋₊ with hφ
  have hφ1 : ∀ u ∈ S, 1 ≤ φ u := by
    intro u hu
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hΔ, one_mul]
    exact hpos u hu
  have hφM : ∀ u ∈ S, φ u ≤ ⌊M⌋₊ := by
    intro u hu
    apply Nat.floor_le_floor
    rw [div_le_iff₀ hΔ]
    exact hle u hu
  have hφle : ∀ u ∈ S, (φ u : ℝ) * Δ ≤ f u := by
    intro u hu
    have h0 : 0 ≤ f u / Δ := div_nonneg (hΔ.le.trans (hpos u hu)) hΔ.le
    have := Nat.floor_le h0
    rwa [le_div_iff₀ hΔ] at this
  have hφlt : ∀ u ∈ S, f u < ((φ u : ℝ) + 1) * Δ := by
    intro u hu
    have := Nat.lt_floor_add_one (f u / Δ)
    rwa [div_lt_iff₀ hΔ] at this
  have hinj : Set.InjOn φ S := by
    intro u hu u' hu' he
    by_contra hne
    have h1 := hsep u hu u' hu' hne
    have a1 := hφle u hu
    have a2 := hφlt u hu
    have a3 := hφle u' hu'
    have a4 := hφlt u' hu'
    have he' : (φ u : ℝ) = φ u' := by exact_mod_cast he
    rw [he'] at a1 a2
    have : |f u - f u'| < Δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  calc ∑ u ∈ S, 1 / f u ≤ ∑ u ∈ S, 1 / ((φ u : ℝ) * Δ) := by
        apply Finset.sum_le_sum
        intro u hu
        have h1 : (1 : ℝ) ≤ φ u := by exact_mod_cast hφ1 u hu
        exact one_div_le_one_div_of_le (by positivity) (hφle u hu)
    _ = ∑ n ∈ S.image φ, 1 / ((n : ℝ) * Δ) :=
        (Finset.sum_image (f := fun n : ℕ => 1 / ((n : ℝ) * Δ)) hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, 1 / ((n : ℝ) * Δ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Icc.mpr ⟨hφ1 u hu, hφM u hu⟩
        · intro n _ _
          positivity
    _ = (∑ n ∈ Finset.Icc 1 ⌊M⌋₊, (n : ℝ)⁻¹) / Δ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [one_div, mul_inv, div_eq_mul_inv]
    _ ≤ (1 + Real.log M) / Δ := by
        apply div_le_div_of_nonneg_right _ hΔ.le
        have h := harmonic_le_one_add_log ⌊M⌋₊
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
        have hM0 : (0 : ℝ) < ⌊M⌋₊ := by
          have := Nat.floor_pos.mpr hM
          exact_mod_cast this
        have := Real.log_le_log hM0 (Nat.floor_le (by linarith))
        linarith

theorem sep_inv_sum {S : Finset ℕ} {t : ℕ → ℝ} {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 1 ≤ M)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → Δ ≤ |t u - t u'|)
    (hW : ∀ u ∈ S, ∀ u' ∈ S, |t u - t u'| ≤ M * Δ) {u : ℕ} (hu : u ∈ S) :
    ∑ u' ∈ S, 1 / |t u - t u'| ≤ 2 * (1 + Real.log M) / Δ := by
  rw [← Finset.sum_erase S (a := u) (by simp)]
  rw [← Finset.sum_filter_add_sum_filter_not (S.erase u) (fun u' => t u < t u')]
  have h1 : ∑ u' ∈ (S.erase u).filter (fun u' => t u < t u'), 1 / |t u - t u'| ≤
      (1 + Real.log M) / Δ := by
    have e : ∀ u' ∈ (S.erase u).filter (fun u' => t u < t u'),
        1 / |t u - t u'| = 1 / (t u' - t u) := by
      intro u' hu'
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Finset.mem_filter.mp hu').2)]
    rw [Finset.sum_congr rfl e]
    apply sep_inv_side hΔ hM
    · intro u' hu'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hne, hS⟩ := Finset.mem_erase.mp h1
      have := hsep u hu u' hS (Ne.symm hne)
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)] at this
    · intro u' hu'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu'
      have := hW u hu u' (Finset.mem_erase.mp h1).2
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)] at this
    · intro v hv v' hv' hne
      have := hsep v (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2 v'
        (Finset.mem_erase.mp (Finset.mem_filter.mp hv').1).2 hne
      have e2 : (t v - t u) - (t v' - t u) = t v - t v' := by ring
      rwa [e2]
  have h2 : ∑ u' ∈ (S.erase u).filter (fun u' => ¬ t u < t u'), 1 / |t u - t u'| ≤
      (1 + Real.log M) / Δ := by
    have hlt : ∀ u' ∈ (S.erase u).filter (fun u' => ¬ t u < t u'), t u' < t u := by
      intro u' hu'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hne, hS⟩ := Finset.mem_erase.mp h1
      have := hsep u hu u' hS (Ne.symm hne)
      push Not at h2
      rcases h2.lt_or_eq with h | h
      · exact h
      · rw [h, sub_self, abs_zero] at this
        linarith
    have e : ∀ u' ∈ (S.erase u).filter (fun u' => ¬ t u < t u'),
        1 / |t u - t u'| = 1 / (t u - t u') := by
      intro u' hu'
      rw [abs_of_pos (sub_pos.mpr (hlt u' hu'))]
    rw [Finset.sum_congr rfl e]
    apply sep_inv_side hΔ hM
    · intro u' hu'
      obtain ⟨h1, -⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hne, hS⟩ := Finset.mem_erase.mp h1
      have := hsep u hu u' hS (Ne.symm hne)
      rwa [abs_of_pos (sub_pos.mpr (hlt u' hu'))] at this
    · intro u' hu'
      obtain ⟨h1, -⟩ := Finset.mem_filter.mp hu'
      have := hW u hu u' (Finset.mem_erase.mp h1).2
      rwa [abs_of_pos (sub_pos.mpr (hlt u' hu'))] at this
    · intro v hv v' hv' hne
      have := hsep v (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2 v'
        (Finset.mem_erase.mp (Finset.mem_filter.mp hv').1).2 hne
      have e2 : (t u - t v) - (t u - t v') = -(t v - t v') := by ring
      rwa [e2, abs_neg]
  have e3 : 2 * (1 + Real.log M) / Δ = (1 + Real.log M) / Δ + (1 + Real.log M) / Δ := by ring
  rw [e3]
  exact add_le_add h1 h2

theorem quad_le {S : Finset ℕ} {t : ℕ → ℝ} {σs A B : ℝ} (hB : 0 ≤ B)
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ σs)
    (K : ℕ → ℕ → ℂ) (hdiag : ∀ u ∈ S, ‖K u u‖ ≤ A)
    (hoff : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → ‖K u u'‖ ≤ B / |t u - t u'|) (b : ℕ → ℂ) :
    ‖∑ u ∈ S, ∑ u' ∈ S, b u * conj (b u') * K u u'‖ ≤ (A + B * σs) * ∑ u ∈ S, ‖b u‖ ^ 2 := by
  set G : ℕ → ℕ → ℝ := fun u u' => (‖b u‖ ^ 2 + ‖b u'‖ ^ 2) / 2 * (B / |t u - t u'|) with hG
  have hrow : ∀ u ∈ S, ‖∑ u' ∈ S, b u * conj (b u') * K u u'‖ ≤
      A * ‖b u‖ ^ 2 + ∑ u' ∈ S, G u u' := by
    intro u hu
    rw [← Finset.add_sum_erase S _ hu]
    have hGu : G u u = 0 := by simp [hG]
    rw [← Finset.sum_erase S hGu]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_conj, ← sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiag u hu) (by positivity)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' hu' => ?_)
      obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hu'
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 := hoff u hu u' hS (Ne.symm hne)
      have h2 : ‖b u‖ * ‖b u'‖ ≤ (‖b u‖ ^ 2 + ‖b u'‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖b u‖ - ‖b u'‖)]
      have h3 : 0 ≤ B / |t u - t u'| := by positivity
      calc ‖b u‖ * ‖b u'‖ * ‖K u u'‖ ≤ ‖b u‖ * ‖b u'‖ * (B / |t u - t u'|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ G u u' := mul_le_mul_of_nonneg_right h2 h3
  have hsplit : ∑ u ∈ S, ∑ u' ∈ S, G u u' =
      B / 2 * (∑ u ∈ S, ‖b u‖ ^ 2 * ∑ u' ∈ S, 1 / |t u - t u'| +
        ∑ u ∈ S, ∑ u' ∈ S, ‖b u'‖ ^ 2 * (1 / |t u - t u'|)) := by
    simp only [hG, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    ring
  have hswap : ∑ u ∈ S, ∑ u' ∈ S, ‖b u'‖ ^ 2 * (1 / |t u - t u'|) =
      ∑ u' ∈ S, ‖b u'‖ ^ 2 * ∑ u ∈ S, 1 / |t u' - t u| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [abs_sub_comm]
  have hbound : ∀ c : ℕ → ℝ, (∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ c u) →
      ∑ u ∈ S, ‖b u‖ ^ 2 * ∑ u' ∈ S, 1 / |t u - t u'| ≤ ∑ u ∈ S, ‖b u‖ ^ 2 * c u :=
    fun c hc => Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hc u hu) (by positivity)
  have hA := hbound (fun _ => σs) hsum
  have hB' : ∑ u' ∈ S, ‖b u'‖ ^ 2 * ∑ u ∈ S, 1 / |t u' - t u| ≤ ∑ u ∈ S, ‖b u‖ ^ 2 * σs :=
    hbound (fun _ => σs) hsum
  rw [← Finset.sum_mul] at hA hB'
  calc ‖∑ u ∈ S, ∑ u' ∈ S, b u * conj (b u') * K u u'‖
      ≤ ∑ u ∈ S, ‖∑ u' ∈ S, b u * conj (b u') * K u u'‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ S, (A * ‖b u‖ ^ 2 + ∑ u' ∈ S, G u u') := Finset.sum_le_sum hrow
    _ = A * ∑ u ∈ S, ‖b u‖ ^ 2 + ∑ u ∈ S, ∑ u' ∈ S, G u u' := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (A + B * σs) * ∑ u ∈ S, ‖b u‖ ^ 2 := by
        rw [hsplit, hswap]
        have : B / 2 * (∑ u ∈ S, ‖b u‖ ^ 2 * ∑ u' ∈ S, 1 / |t u - t u'| +
            ∑ u' ∈ S, ‖b u'‖ ^ 2 * ∑ u ∈ S, 1 / |t u' - t u|) ≤
            B / 2 * ((∑ u ∈ S, ‖b u‖ ^ 2) * σs + (∑ u ∈ S, ‖b u‖ ^ 2) * σs) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB') (by positivity)
        nlinarith

theorem dual_sum {S N : Finset ℕ} (φ : ℕ → ℕ → ℂ) {M : ℝ} (hM : 0 < M)
    (h : ∀ b : ℕ → ℂ, ∑ n ∈ N, ‖∑ u ∈ S, b u * φ u n‖ ^ 2 ≤ M * ∑ u ∈ S, ‖b u‖ ^ 2)
    (c : ℕ → ℂ) : ∑ u ∈ S, ‖∑ n ∈ N, c n * conj (φ u n)‖ ^ 2 ≤ M * ∑ n ∈ N, ‖c n‖ ^ 2 := by
  set cu : ℕ → ℂ := fun u => ∑ n ∈ N, c n * conj (φ u n) with hcu
  set hv : ℕ → ℂ := fun n => ∑ u ∈ S, cu u * φ u n with hhv
  have hSig : ((∑ u ∈ S, ‖cu u‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ N, c n * conj (hv n) := by
    push_cast
    have e1 : ∀ u, ((‖cu u‖ : ℂ)) ^ 2 = conj (cu u) * cu u := by
      intro u
      rw [Complex.conj_mul']
    simp_rw [e1]
    simp only [hhv, map_sum, map_mul, Complex.conj_conj, hcu, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  have hle : ∑ u ∈ S, ‖cu u‖ ^ 2 ≤ ∑ n ∈ N, ‖c n‖ * ‖hv n‖ := by
    have := congrArg (fun z : ℂ => ‖z‖) hSig
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    rw [norm_mul, Complex.norm_conj]
  have hamgm : ∀ n ∈ N, ‖c n‖ * ‖hv n‖ ≤ (M * ‖c n‖ ^ 2 + ‖hv n‖ ^ 2 / M) / 2 := by
    intro n _
    have h1 : ‖c n‖ * ‖hv n‖ * (2 * M) ≤ M * M * ‖c n‖ ^ 2 + ‖hv n‖ ^ 2 := by
      nlinarith [sq_nonneg (M * ‖c n‖ - ‖hv n‖)]
    rw [show (M * ‖c n‖ ^ 2 + ‖hv n‖ ^ 2 / M) / 2 = (M * M * ‖c n‖ ^ 2 + ‖hv n‖ ^ 2) / (2 * M) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hh : ∑ n ∈ N, ‖hv n‖ ^ 2 ≤ M * ∑ u ∈ S, ‖cu u‖ ^ 2 := h cu
  have hsum := (hle.trans (Finset.sum_le_sum hamgm))
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have h3 : (∑ n ∈ N, ‖hv n‖ ^ 2) / M ≤ ∑ u ∈ S, ‖cu u‖ ^ 2 := by
    rw [div_le_iff₀ hM]
    linarith
  linarith

theorem log_step_bounds {i : ℕ} (hi : 1 ≤ i) :
    1 / ((i : ℝ) + 1) ≤ Real.log ((i : ℝ) + 1) - Real.log i ∧
      Real.log ((i : ℝ) + 1) - Real.log i ≤ 1 / i := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  rw [← Real.log_div hi1.ne' hi0.ne']
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hi0 hi1)
    rw [Real.log_div hi0.ne' hi1.ne'] at h
    rw [Real.log_div hi1.ne' hi0.ne']
    have e : (i : ℝ) / ((i : ℝ) + 1) - 1 = -(1 / ((i : ℝ) + 1)) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hi1 hi0)
    have e : ((i : ℝ) + 1) / i - 1 = 1 / i := by field_simp; ring
    linarith

theorem phase_log_eq (τ : ℝ) (n : ℕ) :
    Selberg.LargeValues.phase (τ * Real.log n / (2 * Real.pi)) =
      Complex.exp (((τ * Real.log n : ℝ) : ℂ) * I) := by
  unfold Selberg.LargeValues.phase
  congr 3
  field_simp

theorem kl_exp_sum {P : ℕ} (hP : 1 ≤ P) {τ : ℝ} (hτ : τ ≠ 0) (hτP : |τ| ≤ P) :
    ‖∑ n ∈ Ioc P (2 * P), Complex.exp (((τ * Real.log n : ℝ) : ℂ) * I)‖ ≤
      12 * Real.pi * P / |τ| := by
  have hpi := Real.pi_pos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hτ0 : 0 < |τ| := abs_pos.mpr hτ
  set f : ℕ → ℝ := fun n => τ * Real.log n / (2 * Real.pi) with hf
  have hsum : ∑ n ∈ Ioc P (2 * P), Complex.exp (((τ * Real.log n : ℝ) : ℂ) * I) =
      ∑ n ∈ Icc (P + 1) (2 * P), Selberg.LargeValues.phase (f n) := by
    rw [Finset.Icc_add_one_left_eq_Ioc]
    exact Finset.sum_congr rfl fun n _ => (phase_log_eq τ n).symm
  rw [hsum]
  set β := |τ| / (6 * Real.pi * P) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / (6 * Real.pi) := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiff : ∀ i, f (i + 1) - f i = τ * (Real.log ((i : ℝ) + 1) - Real.log i) / (2 * Real.pi) := by
    intro i
    simp only [hf]
    push_cast
    ring
  have hstep : ∀ i, P + 1 ≤ i → i ≤ 2 * P →
      1 / (3 * P) ≤ Real.log ((i : ℝ) + 1) - Real.log i ∧
        Real.log ((i : ℝ) + 1) - Real.log i ≤ 1 / P := by
    intro i hi1 hi2
    have hi : 1 ≤ i := by omega
    obtain ⟨h1, h2⟩ := log_step_bounds hi
    have hi' : (P : ℝ) + 1 ≤ i := by exact_mod_cast hi1
    have hi'' : (i : ℝ) ≤ 2 * P := by exact_mod_cast hi2
    constructor
    · refine le_trans ?_ h1
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    · refine h2.trans ?_
      apply one_div_le_one_div_of_le hP0
      linarith
  have hmono : ∀ i j : ℕ, 1 ≤ i → i ≤ j →
      Real.log ((j : ℝ) + 1) - Real.log j ≤ Real.log ((i : ℝ) + 1) - Real.log i := by
    intro i j hi hij
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    rw [← Real.log_div (by linarith) hj0.ne', ← Real.log_div (by linarith) hi0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hj0 hi0]
    nlinarith
  have hβ2 : 2 / β = 12 * Real.pi * P / |τ| := by
    rw [hβ]
    field_simp
    ring
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · have habs : |τ| = -τ := abs_of_neg hneg
    have h := Selberg.LargeValues.first_derivative_sum_bound_Icc f (P + 1) (2 * P) β (-1) hβ0
      (by
        intro i hi1 hi2
        rw [hdiff]
        obtain ⟨-, h2⟩ := hstep i hi1 hi2
        have h3 : τ * (Real.log ((i : ℝ) + 1) - Real.log i) ≥ τ * (1 / P) :=
          mul_le_mul_of_nonpos_left h2 hneg.le
        have h4 : τ * (1 / P) ≥ -P * (1 / P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        rw [show -(P : ℝ) * (1 / P) = -1 by field_simp] at h4
        rw [le_div_iff₀ (by positivity)]
        push_cast
        have h5 : β * (2 * Real.pi) ≤ 1 / 3 := by
          rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        have e : (-1 + β) * (2 * Real.pi) = -(2 * Real.pi) + β * (2 * Real.pi) := by ring
        have := Real.two_le_pi
        linarith)
      (by
        intro i hi1 hi2
        rw [hdiff]
        obtain ⟨h1, -⟩ := hstep i hi1 hi2
        have h3 : τ * (Real.log ((i : ℝ) + 1) - Real.log i) ≤ τ * (1 / (3 * P)) :=
          mul_le_mul_of_nonpos_left h1 hneg.le
        rw [div_le_iff₀ (by positivity)]
        push_cast
        rw [hβ, habs]
        have e : -τ / (6 * Real.pi * P) * (2 * Real.pi) = -(τ * (1 / (3 * P))) := by
          field_simp
          ring
        nlinarith)
      (Or.inl (by
        intro i hi j hj hij
        simp only
        rw [hdiff, hdiff]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonpos_left _ hneg.le
        exact hmono i j (by have := hi.1; omega) hij))
    rwa [hβ2] at h
  · have habs : |τ| = τ := abs_of_pos hpos
    have h := Selberg.LargeValues.first_derivative_sum_bound_Icc f (P + 1) (2 * P) β 0 hβ0
      (by
        intro i hi1 hi2
        rw [hdiff]
        obtain ⟨h1, -⟩ := hstep i hi1 hi2
        have h3 : τ * (1 / (3 * P)) ≤ τ * (Real.log ((i : ℝ) + 1) - Real.log i) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
        rw [le_div_iff₀ (by positivity)]
        push_cast
        rw [hβ, habs]
        have e : τ / (6 * Real.pi * P) * (2 * Real.pi) = τ * (1 / (3 * P)) := by
          field_simp
          ring
        nlinarith)
      (by
        intro i hi1 hi2
        rw [hdiff]
        obtain ⟨-, h2⟩ := hstep i hi1 hi2
        have h3 : τ * (Real.log ((i : ℝ) + 1) - Real.log i) ≤ τ * (1 / P) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
        have h4 : τ * (1 / P) ≤ P * (1 / P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        rw [show (P : ℝ) * (1 / P) = 1 by field_simp] at h4
        rw [div_le_iff₀ (by positivity)]
        push_cast
        have h5 : β * (2 * Real.pi) ≤ 1 / 3 := by
          rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        have e : (0 + 1 - β) * (2 * Real.pi) = 2 * Real.pi - β * (2 * Real.pi) := by ring
        have := Real.two_le_pi
        linarith)
      (Or.inr (by
        intro i hi j hj hij
        simp only
        rw [hdiff, hdiff]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hpos.le
        exact hmono i j (by have := hi.1; omega) hij))
    rwa [hβ2] at h

theorem conj_cpow_I {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    conj ((y : ℂ) ^ ((t : ℂ) * I)) = (y : ℂ) ^ (-((t : ℂ) * I)) := by
  have h := Complex.cpow_conj (y : ℂ) ((t : ℂ) * I)
    (by rw [Complex.arg_ofReal_of_nonneg hy]; exact Real.pi_pos.ne)
  rw [Complex.conj_ofReal] at h
  rw [← h]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem cpow_I_mul_conj {y : ℝ} (hy : 0 < y) (t t' : ℝ) :
    (y : ℂ) ^ ((t : ℂ) * I) * conj ((y : ℂ) ^ ((t' : ℂ) * I)) =
      (y : ℂ) ^ ((((t - t' : ℝ)) : ℂ) * I) := by
  rw [conj_cpow_I hy.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
  congr 1
  push_cast
  ring

theorem cpow_I_eq {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ ((t : ℂ) * I) = Complex.exp (((t * Real.log x : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  push_cast
  ring_nf

theorem sum_norm_sq_eq (S N : Finset ℕ) (b : ℕ → ℂ) (φ : ℕ → ℕ → ℂ) :
    ((∑ n ∈ N, ‖∑ u ∈ S, b u * φ u n‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ S, ∑ u' ∈ S, b u * conj (b u') * ∑ n ∈ N, φ u n * conj (φ u' n) := by
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun n _ => ?_
  ring

theorem ls_poly {S : Finset ℕ} {t : ℕ → ℝ} {P : ℕ} {σs : ℝ} (hP : 1 ≤ P) (hσs : 0 ≤ σs)
    (hW : ∀ u ∈ S, ∀ u' ∈ S, |t u - t u'| ≤ P)
    (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ σs) (c : ℕ → ℂ) :
    ∑ u ∈ S, ‖∑ n ∈ Ioc P (2 * P), c n * (n : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      (P + 12 * Real.pi * P * σs) * ∑ n ∈ Ioc P (2 * P), ‖c n‖ ^ 2 := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set φ : ℕ → ℕ → ℂ := fun u n => (n : ℂ) ^ ((t u : ℂ) * I) with hφ
  have hconj : ∀ u n : ℕ, (n : ℂ) ^ (-((t u : ℂ) * I)) = conj (φ u n) := by
    intro u n
    simp only [hφ]
    rw [← Complex.ofReal_natCast, conj_cpow_I (Nat.cast_nonneg n)]
  simp_rw [hconj]
  apply dual_sum φ (by positivity)
  intro b
  have hK : ∀ u u' : ℕ, ∑ n ∈ Ioc P (2 * P), φ u n * conj (φ u' n) =
      ∑ n ∈ Ioc P (2 * P), Complex.exp ((((t u - t u') * Real.log n : ℝ) : ℂ) * I) := by
    intro u u'
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast (show 0 < n by omega)
    simp only [hφ]
    rw [← Complex.ofReal_natCast, cpow_I_mul_conj hn0, cpow_I_eq hn0]
  have hnorm : ∑ n ∈ Ioc P (2 * P), ‖∑ u ∈ S, b u * φ u n‖ ^ 2 =
      ‖((∑ n ∈ Ioc P (2 * P), ‖∑ u ∈ S, b u * φ u n‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, sum_norm_sq_eq]
  simp_rw [hK]
  apply quad_le (t := t) (by positivity) hsum
  · intro u _
    simp only [sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const,
      Nat.card_Ioc, nsmul_eq_mul, mul_one]
    rw [show 2 * P - P = P by omega, Complex.norm_natCast]
  · intro u hu u' hu' hne
    have hτ : t u - t u' ≠ 0 := sub_ne_zero.mpr (hsep u hu u' hu' hne)
    have h := kl_exp_sum hP hτ (hW u hu u' hu')
    rw [mul_div_assoc] at h ⊢
    exact h

theorem cpow_contOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℂ) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.uIcc a b) := by
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  exact (Complex.continuousAt_ofReal_cpow_const y c (Or.inr (by linarith [hy.1]))).continuousWithinAt

theorem pos_of_mem_uIcc {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : y ∈ Set.uIcc a b) : 0 < y := by
  rw [Set.uIcc_of_le hab] at hy
  linarith [hy.1]

theorem integral_cpow_I_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {τ : ℝ} (hτ : τ ≠ 0) :
    ‖∫ y in a..b, (y : ℂ) ^ ((τ : ℂ) * I) / y‖ ≤ 2 / |τ| := by
  have hb : 0 < b := ha.trans_le hab
  have e : ∫ y in a..b, (y : ℂ) ^ ((τ : ℂ) * I) / y = ∫ y in a..b, (y : ℂ) ^ ((τ : ℂ) * I - 1) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 := pos_of_mem_uIcc ha hab hy
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hy0.ne'), Complex.cpow_one]
  have hr : (τ : ℂ) * I - 1 ≠ -1 := by
    intro h
    have : (τ : ℂ) * I = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hτ (Complex.ofReal_eq_zero.mp h1)
    · exact Complex.I_ne_zero h1
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1]
  rw [e, integral_cpow (Or.inr ⟨hr, h0⟩), sub_add_cancel]
  have hnb : ‖(b : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb]
    simp
  have hna : ‖(a : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
    simp
  have hden : ‖(τ : ℂ) * I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_div, hden]
  apply div_le_div_of_nonneg_right _ (abs_nonneg τ)
  calc ‖(b : ℂ) ^ ((τ : ℂ) * I) - (a : ℂ) ^ ((τ : ℂ) * I)‖
      ≤ ‖(b : ℂ) ^ ((τ : ℂ) * I)‖ + ‖(a : ℂ) ^ ((τ : ℂ) * I)‖ := norm_sub_le _ _
    _ = 2 := by rw [hnb, hna]; norm_num

theorem ls_integral {S : Finset ℕ} {t : ℕ → ℝ} {a b σs : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσs : 0 ≤ σs) (hsep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → t u ≠ t u')
    (hsum : ∀ u ∈ S, ∑ u' ∈ S, 1 / |t u - t u'| ≤ σs)
    {g : ℝ → ℂ} (hg : IntervalIntegrable g MeasureTheory.volume a b) {G : ℝ}
    (hG : ∀ y ∈ Set.uIcc a b, ‖g y‖ ≤ G) :
    ∑ u ∈ S, ‖∫ y in a..b, g y * (y : ℂ) ^ (-((t u : ℂ) * I))‖ ^ 2 ≤
      (1 + Real.log (b / a) + 2 * σs) * ∫ y in a..b, ‖g y‖ ^ 2 * y := by
  have hb : 0 < b := ha.trans_le hab
  have hlog : 0 ≤ Real.log (b / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  set M := 1 + Real.log (b / a) + 2 * σs with hMdef
  have hM : 0 < M := by positivity
  set ψ : ℕ → ℝ → ℂ := fun u y => (y : ℂ) ^ ((t u : ℂ) * I) with hψ
  have hψc : ∀ u, ContinuousOn (ψ u) (Set.uIcc a b) := fun u => cpow_contOn ha hab _
  have hψcc : ∀ u, ContinuousOn (fun y => conj (ψ u y)) (Set.uIcc a b) :=
    fun u => (Complex.continuous_conj.comp_continuousOn (hψc u))
  have hconj : ∀ u, ∫ y in a..b, g y * (y : ℂ) ^ (-((t u : ℂ) * I)) =
      ∫ y in a..b, g y * conj (ψ u y) := by
    intro u
    refine intervalIntegral.integral_congr fun y hy => ?_
    simp only [hψ]
    rw [conj_cpow_I (pos_of_mem_uIcc ha hab hy).le]
  simp_rw [hconj]
  set cu : ℕ → ℂ := fun u => ∫ y in a..b, g y * conj (ψ u y) with hcu
  set h : ℝ → ℂ := fun y => ∑ u ∈ S, cu u * ψ u y with hh
  have hhc : ContinuousOn h (Set.uIcc a b) :=
    continuousOn_finsetSum _ fun u _ => continuousOn_const.mul (hψc u)
  have hint1 : ∀ u, IntervalIntegrable (fun y => g y * conj (ψ u y)) MeasureTheory.volume a b :=
    fun u => hg.mul_continuousOn (hψcc u)
  have hA : ((∑ u ∈ S, ‖cu u‖ ^ 2 : ℝ) : ℂ) = ∫ y in a..b, g y * conj (h y) := by
    push_cast
    simp_rw [← Complex.conj_mul']
    have e : ∀ u ∈ S, conj (cu u) * cu u =
        ∫ y in a..b, conj (cu u) * (g y * conj (ψ u y)) := by
      intro u _
      rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finsetSum
      (fun u _ => (hint1 u).const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hh, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hgn : IntervalIntegrable (fun y => ‖g y‖ ^ 2 * y) MeasureTheory.volume a b := by
    refine IntervalIntegrable.mono_fun' (hg.norm.const_mul (G * b)) ?_ ?_
    · have hm := (intervalIntegrable_iff.mp hg).aestronglyMeasurable
      exact (hm.norm.pow 2).mul continuous_id.aestronglyMeasurable
    · rw [Set.uIoc_of_le hab]
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun y hy => ?_)
      have hy' : y ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact ⟨hy.1.le, hy.2⟩
      have hy0 : 0 < y := ha.trans hy.1
      have hgy := hG y hy'
      have hG0 : 0 ≤ G := (norm_nonneg _).trans hgy
      show ‖‖g y‖ ^ 2 * y‖ ≤ G * b * ‖g y‖
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖g y‖ ^ 2 * y = ‖g y‖ * (‖g y‖ * y) := by ring
        _ ≤ ‖g y‖ * (G * b) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul hgy hy.2 hy0.le hG0
        _ = G * b * ‖g y‖ := by ring
  have hhn : IntervalIntegrable (fun y => ‖h y‖ ^ 2 / y) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ((hhc.norm.pow 2)).div continuousOn_id fun y hy => (pos_of_mem_uIcc ha hab hy).ne'
  have hB : ‖∫ y in a..b, g y * conj (h y)‖ ≤
      M / 2 * (∫ y in a..b, ‖g y‖ ^ 2 * y) + 1 / (2 * M) * ∫ y in a..b, ‖h y‖ ^ 2 / y := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hl : IntervalIntegrable (fun y => ‖g y * conj (h y)‖) MeasureTheory.volume a b :=
      (hg.mul_continuousOn (Complex.continuous_conj.comp_continuousOn hhc)).norm
    have hsplit : ∫ y in a..b, (M / 2 * (‖g y‖ ^ 2 * y) + 1 / (2 * M) * (‖h y‖ ^ 2 / y)) =
        M / 2 * (∫ y in a..b, ‖g y‖ ^ 2 * y) + 1 / (2 * M) * ∫ y in a..b, ‖h y‖ ^ 2 / y := by
      rw [intervalIntegral.integral_add (hgn.const_mul _) (hhn.const_mul _)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hsplit]
    refine intervalIntegral.integral_mono_on hab hl
      ((hgn.const_mul _).add (hhn.const_mul _)) fun y hy => ?_
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, Complex.norm_conj]
    have key : ‖g y‖ * ‖h y‖ * (2 * M * y) ≤ M * (‖g y‖ ^ 2 * y) * (M * y) + ‖h y‖ ^ 2 := by
      nlinarith [sq_nonneg (M * y * ‖g y‖ - ‖h y‖), norm_nonneg (g y), norm_nonneg (h y)]
    have e : M / 2 * (‖g y‖ ^ 2 * y) + 1 / (2 * M) * (‖h y‖ ^ 2 / y) =
        (M * (‖g y‖ ^ 2 * y) * (M * y) + ‖h y‖ ^ 2) / (2 * M * y) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact key
  have hC : ∫ y in a..b, ‖h y‖ ^ 2 / y ≤ M * ∑ u ∈ S, ‖cu u‖ ^ 2 := by
    set K : ℕ → ℕ → ℂ := fun u u' => ∫ y in a..b, ψ u y * conj (ψ u' y) / y with hK
    have hkint : ∀ u u', IntervalIntegrable (fun y => ψ u y * conj (ψ u' y) / y)
        MeasureTheory.volume a b := by
      intro u u'
      apply ContinuousOn.intervalIntegrable
      exact ((hψc u).mul (hψcc u')).div (Complex.continuous_ofReal.comp_continuousOn
        continuousOn_id) fun y hy => Complex.ofReal_ne_zero.mpr (pos_of_mem_uIcc ha hab hy).ne'
    have hexp : ((∫ y in a..b, ‖h y‖ ^ 2 / y : ℝ) : ℂ) =
        ∑ u ∈ S, ∑ u' ∈ S, cu u * conj (cu u') * K u u' := by
      rw [← intervalIntegral.integral_ofReal]
      have e : ∀ y, (((‖h y‖ ^ 2 / y : ℝ)) : ℂ) =
          ∑ u ∈ S, ∑ u' ∈ S, cu u * conj (cu u') * (ψ u y * conj (ψ u' y) / y) := by
        intro y
        push_cast
        rw [← Complex.mul_conj']
        simp only [hh, map_sum, map_mul, Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        ring
      simp_rw [e]
      have hkc : ∀ u u', ContinuousOn (fun y : ℝ => ψ u y * conj (ψ u' y) / y) (Set.uIcc a b) :=
        fun u u' => ((hψc u).mul (hψcc u')).div (Complex.continuous_ofReal.comp_continuousOn
          continuousOn_id) fun y hy => Complex.ofReal_ne_zero.mpr (pos_of_mem_uIcc ha hab hy).ne'
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun u' _ => ?_
          rw [intervalIntegral.integral_const_mul]
        · intro u' _
          exact (hkint u u').const_mul _
      · intro u _
        apply ContinuousOn.intervalIntegrable
        exact continuousOn_finsetSum _ fun u' _ => continuousOn_const.mul (hkc u u')
    have hpos : 0 ≤ ∫ y in a..b, ‖h y‖ ^ 2 / y :=
      intervalIntegral.integral_nonneg hab fun y hy => by
        have : 0 < y := by linarith [hy.1]
        positivity
    have hnorm : ∫ y in a..b, ‖h y‖ ^ 2 / y = ‖((∫ y in a..b, ‖h y‖ ^ 2 / y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    rw [hnorm, hexp]
    have hq := quad_le (t := t) (A := 1 + Real.log (b / a)) (by norm_num : (0 : ℝ) ≤ 2) hsum K
      (by
        intro u _
        have e : K u u = ((Real.log (b / a) : ℝ) : ℂ) := by
          simp only [hK]
          rw [← integral_inv_of_pos ha hb, ← intervalIntegral.integral_ofReal]
          refine intervalIntegral.integral_congr fun y hy => ?_
          have hy0 := pos_of_mem_uIcc ha hab hy
          simp only [hψ]
          rw [Complex.mul_conj', Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          simp [div_eq_mul_inv]
        rw [e, Complex.norm_real, Real.norm_of_nonneg hlog]
        linarith)
      (by
        intro u hu u' hu' hne
        have hτ : t u - t u' ≠ 0 := sub_ne_zero.mpr (hsep u hu u' hu' hne)
        have e : K u u' = ∫ y in a..b, (y : ℂ) ^ (((t u - t u' : ℝ) : ℂ) * I) / y := by
          simp only [hK]
          refine intervalIntegral.integral_congr fun y hy => ?_
          simp only [hψ]
          rw [cpow_I_mul_conj (pos_of_mem_uIcc ha hab hy)]
        rw [e]
        exact integral_cpow_I_div ha hab hτ) cu
    rw [hMdef]
    linarith
  have hfinal := hB
  rw [← hA, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hfinal
  have h3 : 1 / (2 * M) * ∫ y in a..b, ‖h y‖ ^ 2 / y ≤ 1 / 2 * ∑ u ∈ S, ‖cu u‖ ^ 2 := by
    calc 1 / (2 * M) * ∫ y in a..b, ‖h y‖ ^ 2 / y ≤ 1 / (2 * M) * (M * ∑ u ∈ S, ‖cu u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = 1 / 2 * ∑ u ∈ S, ‖cu u‖ ^ 2 := by field_simp
  show ∑ u ∈ S, ‖cu u‖ ^ 2 ≤ M * ∫ y in a..b, ‖g y‖ ^ 2 * y
  have e : M / 2 * (∫ y in a..b, ‖g y‖ ^ 2 * y) = (M * ∫ y in a..b, ‖g y‖ ^ 2 * y) / 2 := by ring
  rw [e] at hfinal
  linarith

end Selberg.ZeroCount
