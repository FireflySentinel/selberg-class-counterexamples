module

public import SelbergOrthogonality.DegreeOne.Asymp
public import SelbergOrthogonality.GapTwo.StdStirling

@[expose] public section

noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace Selberg.DegreeOne

theorem sv_re (a y : ℝ) :
    (stirlingVerticalLog a y).re = (a - 1 / 2) * Real.log y - Real.pi * y / 2 := by
  simp [stirlingVerticalLog, Complex.mul_re]

theorem sv_im (a y : ℝ) :
    (stirlingVerticalLog a y).im = y * (Real.log y - 1) + Real.pi / 2 * (a - 1 / 2) := by
  simp [stirlingVerticalLog, Complex.mul_im]

theorem gamma_asym : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a lam : ℝ, 0 < lam → ∃ T D : ℝ, 0 < T ∧ 0 ≤ D ∧
    ∀ t : ℝ, T ≤ t → ∃ E : ℂ, ‖E‖ ≤ D / t ∧
      Complex.Gamma ((a : ℂ) + (lam : ℂ) * (t : ℂ) * I) =
        C₀ * cexp (stirlingVerticalLog a (lam * t) + E) := by
  obtain ⟨C₀, hC₀, hS⟩ := GapTwo.Std.gamma_strip
  refine ⟨C₀, hC₀, fun a lam hlam => ?_⟩
  set B := |a| + 1 with hB
  have hB1 : 1 ≤ B := by linarith [abs_nonneg a]
  have haB : |a| ≤ B := by linarith
  obtain ⟨Y, C, hY, hC, h⟩ := hS B hB1
  refine ⟨(Y + 2 * B) / lam + 1, (4 * B ^ 2 + C) / lam, by positivity, by positivity,
    fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hlt : Y + 2 * B ≤ lam * t := by
    have h' : (Y + 2 * B) / lam ≤ t := by linarith
    rw [div_le_iff₀ hlam] at h'
    linarith
  have hlt0 : 0 < lam * t := by positivity
  set z : ℂ := (a : ℂ) + (lam : ℂ) * (t : ℂ) * I with hz
  have hzre : z.re = a := by simp [hz]
  have hzim : z.im = lam * t := by simp [hz]
  obtain ⟨E₁, hE₁, hG⟩ := h z (by rw [hzre]; exact haB)
    (by rw [hzim, abs_of_pos hlt0]; linarith)
  have hz' : z = (a : ℂ) + ((lam * t : ℝ) : ℂ) * I := by
    rw [hz]
    push_cast
    ring
  have hv := stirlingLog_vertical_error (a := a) (t := lam * t) haB hB1 (by linarith)
  rw [← hz'] at hv
  refine ⟨(stirlingLog z - stirlingVerticalLog a (lam * t)) + E₁, ?_, ?_⟩
  · have hnz : lam * t ≤ ‖z‖ := by
      rw [← hzim]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm z)
    calc ‖(stirlingLog z - stirlingVerticalLog a (lam * t)) + E₁‖
        ≤ ‖stirlingLog z - stirlingVerticalLog a (lam * t)‖ + ‖E₁‖ := norm_add_le _ _
      _ ≤ 4 * B ^ 2 / (lam * t) + C / (lam * t) :=
          add_le_add hv (hE₁.trans (div_le_div_of_nonneg_left hC hlt0 hnz))
      _ = (4 * B ^ 2 + C) / lam / t := by
          field_simp
  · rw [hG]
    congr 2
    ring

theorem re_ident {r s : ℕ} (a lam : Fin r → ℝ) (e : Fin r → ℤ) (hlam : ∀ k, 0 < lam k)
    (b nu : Fin s → ℝ) (f : Fin s → ℤ) (hnu : ∀ l, 0 < nu l)
    (h2 : ∑ k, (e k : ℝ) * lam k + ∑ l, (f l : ℝ) * nu l = 1)
    (h3 : ∑ k, (e k : ℝ) * (a k - 1 / 2) + ∑ l, (f l : ℝ) * (b l - 1 / 2) = 0)
    {t : ℝ} (ht : 0 < t) :
    ∑ k, (e k : ℝ) * ((a k - 1 / 2) * Real.log (lam k * t) - Real.pi * (lam k * t) / 2) +
      ∑ l, (f l : ℝ) * ((b l - 1 / 2) * Real.log (nu l * t) - Real.pi * (nu l * t) / 2) =
    (∑ k, (e k : ℝ) * ((a k - 1 / 2) * Real.log (lam k)) +
      ∑ l, (f l : ℝ) * ((b l - 1 / 2) * Real.log (nu l))) - Real.pi * t / 2 := by
  have hk : ∀ k, (e k : ℝ) * ((a k - 1 / 2) * Real.log (lam k * t) - Real.pi * (lam k * t) / 2) =
      (e k : ℝ) * ((a k - 1 / 2) * Real.log (lam k)) + Real.log t * ((e k : ℝ) * (a k - 1 / 2)) -
        Real.pi * t / 2 * ((e k : ℝ) * lam k) := by
    intro k
    rw [Real.log_mul (hlam k).ne' ht.ne']
    ring
  have hl : ∀ l, (f l : ℝ) * ((b l - 1 / 2) * Real.log (nu l * t) - Real.pi * (nu l * t) / 2) =
      (f l : ℝ) * ((b l - 1 / 2) * Real.log (nu l)) + Real.log t * ((f l : ℝ) * (b l - 1 / 2)) -
        Real.pi * t / 2 * ((f l : ℝ) * nu l) := by
    intro l
    rw [Real.log_mul (hnu l).ne' ht.ne']
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_congr rfl fun l _ => hl l]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (Real.log t) * h3 - (Real.pi * t / 2) * h2

theorem im_ident {r s : ℕ} (β₀ : ℝ) (a lam : Fin r → ℝ) (e : Fin r → ℤ) (hlam : ∀ k, 0 < lam k)
    (b nu : Fin s → ℝ) (f : Fin s → ℤ) (hnu : ∀ l, 0 < nu l)
    (h1 : ∑ k, (e k : ℝ) * lam k = ∑ l, (f l : ℝ) * nu l) {t : ℝ} (ht : 0 < t) :
    β₀ * t + ∑ k, (e k : ℝ) * (lam k * t * (Real.log (lam k * t) - 1) +
        Real.pi / 2 * (a k - 1 / 2)) -
      ∑ l, (f l : ℝ) * (nu l * t * (Real.log (nu l * t) - 1) + Real.pi / 2 * (b l - 1 / 2)) =
    (β₀ + ∑ k, (e k : ℝ) * (lam k * (Real.log (lam k) - 1)) -
        ∑ l, (f l : ℝ) * (nu l * (Real.log (nu l) - 1))) * t +
      Real.pi / 2 * (∑ k, (e k : ℝ) * (a k - 1 / 2) - ∑ l, (f l : ℝ) * (b l - 1 / 2)) := by
  have hk : ∀ k, (e k : ℝ) * (lam k * t * (Real.log (lam k * t) - 1) +
      Real.pi / 2 * (a k - 1 / 2)) =
      t * ((e k : ℝ) * (lam k * (Real.log (lam k) - 1))) + t * Real.log t * ((e k : ℝ) * lam k) +
        Real.pi / 2 * ((e k : ℝ) * (a k - 1 / 2)) := by
    intro k
    rw [Real.log_mul (hlam k).ne' ht.ne']
    ring
  have hl : ∀ l, (f l : ℝ) * (nu l * t * (Real.log (nu l * t) - 1) +
      Real.pi / 2 * (b l - 1 / 2)) =
      t * ((f l : ℝ) * (nu l * (Real.log (nu l) - 1))) + t * Real.log t * ((f l : ℝ) * nu l) +
        Real.pi / 2 * ((f l : ℝ) * (b l - 1 / 2)) := by
    intro l
    rw [Real.log_mul (hnu l).ne' ht.ne']
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_congr rfl fun l _ => hl l]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (t * Real.log t) * h1

theorem zpow_C_exp (C₀ : ℝ) (x : ℂ) (n : ℤ) :
    ((C₀ : ℂ) * cexp x) ^ n = (C₀ : ℂ) ^ n * cexp ((n : ℂ) * x) := by
  rw [mul_zpow, Complex.exp_int_mul]

theorem kern_of_gammas {r s : ℕ} (κ : ℂ) (hκ : κ ≠ 0) (β₀ : ℝ) (a lam : Fin r → ℝ)
    (e : Fin r → ℤ) (hlam : ∀ k, 0 < lam k) (b nu : Fin s → ℝ) (f : Fin s → ℤ)
    (hnu : ∀ l, 0 < nu l) (h1 : ∑ k, (e k : ℝ) * lam k = ∑ l, (f l : ℝ) * nu l)
    (h2 : ∑ k, (e k : ℝ) * lam k + ∑ l, (f l : ℝ) * nu l = 1)
    (h3 : ∑ k, (e k : ℝ) * (a k - 1 / 2) + ∑ l, (f l : ℝ) * (b l - 1 / 2) = 0)
    {W : ℝ → ℂ} {t₁ : ℝ}
    (hW : ∀ t, t₁ ≤ t → W t = κ * cexp (β₀ * t * I) *
      (∏ k, Complex.Gamma (a k + lam k * t * I) ^ e k) *
      ∏ l, (starRingEnd ℂ) (Complex.Gamma (b l + nu l * t * I)) ^ f l)
    (hWc : ContinuousOn W (Ici t₁)) :
    ∃ (K : ℂ) (β t₀ C : ℝ), K ≠ 0 ∧ Kern W K β t₀ C := by
  obtain ⟨C₀, hC₀, hasym⟩ := gamma_asym
  choose T D hT hD hE using fun k => hasym (a k) (lam k) (hlam k)
  choose T' D' hT' hD' hE' using fun l => hasym (b l) (nu l) (hnu l)
  set Dtot : ℝ := ∑ k, |(e k : ℝ)| * D k + ∑ l, |(f l : ℝ)| * D' l with hDtot_def
  have hDtot : 0 ≤ Dtot := add_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hD k))
    (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (hD' l))
  have hsT : 0 ≤ ∑ k, T k := Finset.sum_nonneg fun k _ => (hT k).le
  have hsT' : 0 ≤ ∑ l, T' l := Finset.sum_nonneg fun l _ => (hT' l).le
  set t₀ : ℝ := |t₁| + 1 + Dtot + ∑ k, T k + ∑ l, T' l with ht₀def
  have ht₀1 : 1 ≤ t₀ := by linarith [abs_nonneg t₁]
  have ht₀t₁ : t₁ ≤ t₀ := by linarith [le_abs_self t₁]
  have ht₀D : Dtot ≤ t₀ := by linarith [abs_nonneg t₁]
  have ht₀T : ∀ k, T k ≤ t₀ := fun k => by
    have := Finset.single_le_sum (f := T) (fun k _ => (hT k).le) (Finset.mem_univ k)
    linarith [abs_nonneg t₁]
  have ht₀T' : ∀ l, T' l ≤ t₀ := fun l => by
    have := Finset.single_le_sum (f := T') (fun l _ => (hT' l).le) (Finset.mem_univ l)
    linarith [abs_nonneg t₁]
  set P : ℂ := (∏ k, (C₀ : ℂ) ^ e k) * ∏ l, (C₀ : ℂ) ^ f l with hPdef
  have hC₀' : (C₀ : ℂ) ≠ 0 := by exact_mod_cast hC₀.ne'
  have hP : P ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ hC₀')
    (Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ hC₀')
  set A : ℝ := ∑ k, (e k : ℝ) * ((a k - 1 / 2) * Real.log (lam k)) +
    ∑ l, (f l : ℝ) * ((b l - 1 / 2) * Real.log (nu l)) with hAdef
  set B' : ℝ := Real.pi / 2 * (∑ k, (e k : ℝ) * (a k - 1 / 2) - ∑ l, (f l : ℝ) * (b l - 1 / 2))
    with hB'def
  set β : ℝ := β₀ + ∑ k, (e k : ℝ) * (lam k * (Real.log (lam k) - 1)) -
    ∑ l, (f l : ℝ) * (nu l * (Real.log (nu l) - 1)) with hβdef
  set K : ℂ := κ * P * cexp ((A : ℂ) + (B' : ℂ) * I) with hKdef
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero hκ hP) (Complex.exp_ne_zero _)
  refine ⟨K, β, t₀, 2 * ‖K‖ * Dtot + 1, hK,
    ⟨hWc.mono (Ici_subset_Ici.mpr ht₀t₁), ht₀1, by positivity, fun t ht => ?_⟩⟩
  have ht0 : 0 < t := by linarith
  choose E hEb hEg using fun k => hE k t ((ht₀T k).trans ht)
  choose E' hEb' hEg' using fun l => hE' l t ((ht₀T' l).trans ht)
  set Z : ℂ := (β₀ * t : ℝ) * I + ∑ k, (e k : ℂ) * stirlingVerticalLog (a k) (lam k * t) +
    ∑ l, (f l : ℂ) * conj (stirlingVerticalLog (b l) (nu l * t)) with hZdef
  set Etot : ℂ := ∑ k, (e k : ℂ) * E k + ∑ l, (f l : ℂ) * conj (E' l) with hEtot
  have hWt : W t = κ * P * cexp (Z + Etot) := by
    rw [hW t (ht₀t₁.trans ht)]
    have hprod1 : (∏ k, Complex.Gamma (a k + lam k * t * I) ^ e k) =
        (∏ k, (C₀ : ℂ) ^ e k) *
          cexp (∑ k, (e k : ℂ) * (stirlingVerticalLog (a k) (lam k * t) + E k)) := by
      rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hEg k, zpow_C_exp]
    have hprod2 : (∏ l, (starRingEnd ℂ) (Complex.Gamma (b l + nu l * t * I)) ^ f l) =
        (∏ l, (C₀ : ℂ) ^ f l) *
          cexp (∑ l, (f l : ℂ) * conj (stirlingVerticalLog (b l) (nu l * t) + E' l)) := by
      rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [hEg' l, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, zpow_C_exp]
    rw [hprod1, hprod2, hPdef]
    have hsplit : Z + Etot = (β₀ * t : ℝ) * I +
        ∑ k, (e k : ℂ) * (stirlingVerticalLog (a k) (lam k * t) + E k) +
        ∑ l, (f l : ℂ) * conj (stirlingVerticalLog (b l) (nu l * t) + E' l) := by
      rw [hZdef, hEtot]
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_add]
    push_cast
    ring
  have hZ : Z = ((A - Real.pi * t / 2 : ℝ) : ℂ) + ((β * t + B' : ℝ) : ℂ) * I := by
    apply Complex.ext
    · have hre := re_ident a lam e hlam b nu f hnu h2 h3 ht0
      rw [hZdef]
      simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, sv_re, zero_mul, sub_zero, mul_zero,
        mul_one, zero_add, add_zero]
      rw [← hre]
    · have him := im_ident β₀ a lam e hlam b nu f hnu h1 ht0
      rw [hZdef]
      simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, sv_im, zero_mul, mul_zero, mul_one,
        zero_add, add_zero]
      have e2 : ∑ l, ((f l : ℝ) * -(nu l * t * (Real.log (nu l * t) - 1) +
          Real.pi / 2 * (b l - 1 / 2))) = -∑ l, (f l : ℝ) * (nu l * t * (Real.log (nu l * t) - 1) +
          Real.pi / 2 * (b l - 1 / 2)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e2]
      linear_combination him
  have hexpZ : cexp Z = cexp ((A : ℂ) + (B' : ℂ) * I) * cexp (β * t * I) *
      (Real.exp (-(Real.pi * t / 2)) : ℂ) := by
    rw [hZ, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEn : ‖Etot‖ ≤ Dtot / t := by
    rw [hEtot]
    refine (norm_add_le _ _).trans ?_
    have hs1 : ‖∑ k, (e k : ℂ) * E k‖ ≤ ∑ k, |(e k : ℝ)| * D k / t := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_intCast, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hEb k) (abs_nonneg _)
    have hs2 : ‖∑ l, (f l : ℂ) * conj (E' l)‖ ≤ ∑ l, |(f l : ℝ)| * D' l / t := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, Complex.norm_intCast, Complex.norm_conj, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hEb' l) (abs_nonneg _)
    have : Dtot / t = ∑ k, |(e k : ℝ)| * D k / t + ∑ l, |(f l : ℝ)| * D' l / t := by
      rw [hDtot_def, add_div, Finset.sum_div, Finset.sum_div]
    rw [this]
    exact add_le_add hs1 hs2
  have hE1 : ‖Etot‖ ≤ 1 := hEn.trans (by rw [div_le_one ht0]; linarith)
  have hdiff : W t - K * cexp (β * t * I) * (Real.exp (-(Real.pi * t / 2)) : ℂ) =
      K * cexp (β * t * I) * (Real.exp (-(Real.pi * t / 2)) : ℂ) * (cexp Etot - 1) := by
    rw [hWt, Complex.exp_add, hexpZ, hKdef]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_mul]
  have hb : ‖cexp ((β : ℂ) * (t : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one]
  have hX := Complex.norm_exp_sub_one_le hE1
  have hexp0 : 0 < Real.exp (-(Real.pi * t / 2)) := Real.exp_pos _
  calc ‖K‖ * Real.exp (-(Real.pi * t / 2)) * ‖cexp Etot - 1‖
      ≤ ‖K‖ * Real.exp (-(Real.pi * t / 2)) * (2 * (Dtot / t)) :=
        mul_le_mul_of_nonneg_left (hX.trans (by linarith)) (by positivity)
    _ = 2 * ‖K‖ * Dtot * Real.exp (-(Real.pi * t / 2)) / t := by ring
    _ ≤ (2 * ‖K‖ * Dtot + 1) * Real.exp (-(Real.pi * t / 2)) / t := by
        apply div_le_div_of_nonneg_right _ ht0.le
        nlinarith

end Selberg.DegreeOne
