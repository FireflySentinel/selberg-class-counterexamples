module

public import SelbergOrthogonality.ZeroCount.ChosenSieve
public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Complex Finset
open Selberg.RadialEuler
open scoped Classical

namespace Selberg.ZeroCount

def isoSet (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k₀ k j : ℕ) (g : Fin 2) : Finset ℕ :=
  (range (uCount k j)).filter fun u => Isolated ys k₀ k j g u

theorem mem_isoSet {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ} {k₀ k j : ℕ} {g : Fin 2} {u : ℕ} :
    u ∈ isoSet ys k₀ k j g ↔ u < uCount k j ∧ Isolated ys k₀ k j g u := by
  simp [isoSet]

theorem isoSet_subset (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k₀ k j : ℕ) (g : Fin 2) :
    isoSet ys k₀ k j g ⊆ range (uCount k j) := Finset.filter_subset _ _

theorem isoSet_card_le (ys : ℕ → ℕ → Fin 2 → ℕ → ℝ) (k₀ k j : ℕ) (g : Fin 2) :
    ((isoSet ys k₀ k j g).card : ℝ) ≤ uCount k j := by
  have := Finset.card_le_card (isoSet_subset ys k₀ k j g)
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem isoSet_sep {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ} {k₀ k j : ℕ} {g : Fin 2} (hk : k₀ ≤ k)
    (hj1 : 1 ≤ j) (hj2 : j < mScale k) :
    ∀ u ∈ isoSet ys k₀ k j g, ∀ u' ∈ isoSet ys k₀ k j g, u ≠ u' →
      Real.log (scaleR k) ^ 2 ≤ |ys k j g u - ys k j g u'| := by
  intro u hu u' hu' hne
  rw [mem_isoSet] at hu hu'
  exact hu.2 k j g u' ⟨hk, hj1, hj2, hu'.1⟩ (by simp [Ne.symm hne])

theorem group_width (k : ℕ) (g : Fin 2) : groupHigh k g - groupLow k g = scaleR k / 10 := by
  unfold groupHigh groupLow
  split_ifs <;> ring

theorem isoSet_window {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ} {k₀ k j : ℕ} {g : Fin 2}
    (hys : ∀ u, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hk : k₀ ≤ k) (hj1 : 1 ≤ j) (hj2 : j < mScale k) :
    ∀ u ∈ isoSet ys k₀ k j g, ∀ u' ∈ isoSet ys k₀ k j g,
      |ys k j g u - ys k j g u'| ≤ scaleR k / 10 := by
  intro u hu u' hu'
  rw [mem_isoSet] at hu hu'
  have h1 := hys u ⟨hk, hj1, hj2, hu.1⟩
  have h2 := hys u' ⟨hk, hj1, hj2, hu'.1⟩
  have hw := group_width k g
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem log_sq_le (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := Real.log_le_rpow_div hx0 (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h0 := Real.log_nonneg hx
  have hs := Real.sq_sqrt hx0
  calc Real.log x ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
    _ = 4 * x := by rw [mul_pow, hs]; norm_num

theorem isoSet_sum {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ} {k₀ k j : ℕ} {g : Fin 2}
    (hys : ∀ u, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hk : k₀ ≤ k) (hj1 : 1 ≤ j) (hj2 : j < mScale k) (hL : 8 ≤ Real.log (scaleR k)) :
    ∀ u ∈ isoSet ys k₀ k j g,
      ∑ u' ∈ isoSet ys k₀ k j g, 1 / |ys k j g u - ys k j g u'| ≤ 1 := by
  intro u hu
  set R := scaleR k with hR
  have hR0 : 0 < R := scaleR_pos k
  set Lg := Real.log R with hLg
  have hΔ : 0 < Lg ^ 2 := by positivity
  have hR1 : 1 ≤ R := by rw [hR]; unfold scaleR; exact one_le_pow₀ (by norm_num)
  have hsq := log_sq_le R hR1
  set M := 4 * R / Lg ^ 2 with hM
  have hM1 : 1 ≤ M := by rw [hM, le_div_iff₀ hΔ]; linarith
  have hMΔ : M * Lg ^ 2 = 4 * R := by rw [hM]; field_simp
  have h := sep_inv_sum hΔ hM1 (isoSet_sep hk hj1 hj2)
    (fun u hu u' hu' => by
      rw [hMΔ]
      have := isoSet_window hys hk hj1 hj2 u hu u' hu'
      linarith) hu
  refine h.trans ?_
  have hlogM : Real.log M ≤ Real.log 4 + Lg := by
    rw [hM, Real.log_div (by positivity) hΔ.ne', Real.log_mul (by norm_num) hR0.ne']
    have : 0 ≤ Real.log (Lg ^ 2) := Real.log_nonneg (by nlinarith)
    linarith
  have h4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  rw [div_le_one hΔ]
  nlinarith

theorem ls_all {ys : ℕ → ℕ → Fin 2 → ℕ → ℝ} {k₀ k j : ℕ} {g : Fin 2} {Cls : ℝ}
    (hys : ∀ u, Chosen k₀ k j u → ys k j g u ∈ Set.Icc (groupLow k g) (groupHigh k g))
    (hls : ∀ i : ℕ, 2 ^ i ≤ scaleR k → ∀ c : ℕ → ℂ,
      ∑ u ∈ range (uCount k j),
          ‖∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), c n * (n : ℂ) ^ (-((ys k j g u : ℂ) * I))‖ ^ 2 ≤
        Cls * (uCount k j + 2 ^ i * Real.log (scaleR k)) *
          ∑ n ∈ Ioc (2 ^ i) (2 ^ (i + 1)), ‖c n‖ ^ 2)
    (hk : k₀ ≤ k) (hj1 : 1 ≤ j) (hj2 : j < mScale k) (hL : 8 ≤ Real.log (scaleR k)) (i : ℕ)
    (c : ℕ → ℂ) :
    ∑ u ∈ isoSet ys k₀ k j g,
        ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((ys k j g u : ℂ) * I))‖ ^ 2 ≤
      max Cls (1 + 12 * Real.pi) * (uCount k j + 2 ^ i * Real.log (scaleR k)) *
        ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hcs : 0 ≤ ∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), ‖c n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hUP : 0 ≤ (uCount k j : ℝ) + 2 ^ i * Real.log (scaleR k) := by
    have : 0 ≤ Real.log (scaleR k) := by linarith
    positivity
  rcases le_or_gt ((2 : ℝ) ^ i) (scaleR k) with hP | hP
  · have h := hls i hP c
    rw [pow_succ'] at h
    calc ∑ u ∈ isoSet ys k₀ k j g,
          ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((ys k j g u : ℂ) * I))‖ ^ 2
        ≤ ∑ u ∈ range (uCount k j),
          ‖∑ n ∈ Ioc (2 ^ i) (2 * 2 ^ i), c n * (n : ℂ) ^ (-((ys k j g u : ℂ) * I))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (isoSet_subset ys k₀ k j g)
            (fun _ _ _ => by positivity)
      _ ≤ _ := h
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hcs
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hUP
  · have hP1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hσ := isoSet_sum hys hk hj1 hj2 hL
    have h := ls_poly (S := isoSet ys k₀ k j g) (t := ys k j g) (P := 2 ^ i) hP1 zero_le_one
      (fun u hu u' hu' => by
        have := isoSet_window hys hk hj1 hj2 u hu u' hu'
        push_cast
        have := scaleR_pos k
        linarith)
      (fun u hu u' hu' hne => by
        have h1 := isoSet_sep hk hj1 hj2 u hu u' hu' hne
        intro heq
        rw [heq, sub_self, abs_zero] at h1
        have : 0 < Real.log (scaleR k) ^ 2 := by nlinarith
        linarith)
      hσ c
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hcs)
    push_cast
    have hL1 : 1 ≤ Real.log (scaleR k) := by linarith
    have hP0 : (0 : ℝ) < 2 ^ i := by positivity
    have hU0 : (0 : ℝ) ≤ uCount k j := Nat.cast_nonneg _
    calc (2 : ℝ) ^ i + 12 * Real.pi * 2 ^ i * 1 = (1 + 12 * Real.pi) * 2 ^ i := by ring
      _ ≤ (1 + 12 * Real.pi) * (uCount k j + 2 ^ i * Real.log (scaleR k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ ≤ max Cls (1 + 12 * Real.pi) * (uCount k j + 2 ^ i * Real.log (scaleR k)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hUP

end Selberg.ZeroCount
