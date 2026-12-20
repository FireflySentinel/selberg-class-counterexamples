module

public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main
public import SelbergOrthogonality.ComplexStirlingVertical

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.ZeroCount

open Selberg.RadialEuler

theorem re_stirlingVerticalLog (a t : ℝ) :
    (stirlingVerticalLog a t).re = (a - 1 / 2) * Real.log t - Real.pi * t / 2 := by
  simp [stirlingVerticalLog, Complex.mul_re]

theorem gamma_ratio_vertical {a₁ a₂ B t : ℝ} (h1 : -1 < a₁) (h2 : -1 < a₂) (hB1 : |a₁| + 1 ≤ B)
    (hB2 : |a₂| + 1 ≤ B) (ht : 2 * B ≤ t) (hE : (4 * B ^ 2 + 2 * B + 8) / t ≤ 1) :
    ‖Complex.Gamma ((a₁ : ℂ) + t * I)‖ ≤
      Real.exp 2 * t ^ (a₁ - a₂) * ‖Complex.Gamma ((a₂ : ℂ) + t * I)‖ := by
  obtain ⟨C, hC, hG⟩ := complexStirling_vertical
  obtain ⟨E₁, hE₁, hG₁⟩ := hG a₁ t B h1 hB1 ht
  obtain ⟨E₂, hE₂, hG₂⟩ := hG a₂ t B h2 hB2 ht
  have hB : 1 ≤ B := by linarith [abs_nonneg a₁]
  have ht0 : 0 < t := by linarith
  have hn : ∀ a E, ‖(C : ℂ) * Complex.exp (stirlingVerticalLog a t + E)‖ =
      C * Real.exp ((a - 1 / 2) * Real.log t - Real.pi * t / 2 + E.re) := by
    intro a E
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, Complex.norm_exp, Complex.add_re,
      re_stirlingVerticalLog]
  rw [hG₁, hG₂, hn, hn]
  have r1 := (Complex.abs_re_le_norm E₁).trans (hE₁.trans hE)
  have r2 := (Complex.abs_re_le_norm E₂).trans (hE₂.trans hE)
  have hpow : t ^ (a₁ - a₂) = Real.exp ((a₁ - a₂) * Real.log t) := by
    rw [Real.rpow_def_of_pos ht0, mul_comm]
  rw [hpow]
  have e : Real.exp 2 * Real.exp ((a₁ - a₂) * Real.log t) *
      (C * Real.exp ((a₂ - 1 / 2) * Real.log t - Real.pi * t / 2 + E₂.re)) =
      C * Real.exp (2 + (a₁ - a₂) * Real.log t +
        ((a₂ - 1 / 2) * Real.log t - Real.pi * t / 2 + E₂.re)) := by
    simp only [Real.exp_add]
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have := abs_le.mp r1
  have := abs_le.mp r2
  nlinarith

theorem rpow_le_one_add {c e : ℝ} (hc : 0 < c) (he0 : -1 ≤ e) (he1 : e ≤ 0) :
    c ^ e ≤ 1 + c⁻¹ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  rcases le_or_gt 1 c with h | h
  · have : c ^ e ≤ c ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le h he1
    rw [Real.rpow_zero] at this
    linarith
  · have : c ^ e ≤ c ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc h.le he0
    rw [Real.rpow_neg_one] at this
    linarith

theorem xFac_bound {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ x t : ℝ, 1 / 2 ≤ x → x ≤ 1 → T₀ ≤ t →
      ‖xFac d Q ((x : ℂ) + t * I)‖ ≤ C * t ^ (d * (1 / 2 - x)) := by
  set D := d / 2 with hD
  have hD0 : 0 < D := by positivity
  set c := Q * Real.pi ^ (-(d / 2)) with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  set B := D + 1 with hB
  set T₀ := (2 * B + (4 * B ^ 2 + 2 * B + 8)) / D with hT₀
  refine ⟨(1 + c⁻¹) * Real.exp 2 * (1 + D ^ (-(d / 2))), T₀, by positivity, by positivity, ?_⟩
  intro x t hx0 hx1 ht
  have hT0 : 0 < T₀ := by positivity
  have ht0 : 0 < t := hT0.trans_le ht
  set t' := D * t with ht'
  have ht'0 : 0 < t' := by positivity
  have ht'B : 2 * B + (4 * B ^ 2 + 2 * B + 8) ≤ t' := by
    rw [ht']
    have := (div_le_iff₀' hD0).mp ht
    linarith
  have hpos : 0 < 4 * B ^ 2 + 2 * B + 8 := by positivity
  have hE : (4 * B ^ 2 + 2 * B + 8) / t' ≤ 1 := by
    rw [div_le_one ht'0]
    nlinarith
  have hGr := gamma_ratio_vertical (a₁ := D * (1 - x)) (a₂ := D * x) (B := B) (t := t')
    (by nlinarith) (by nlinarith)
    (by rw [abs_of_nonneg (by nlinarith)]; nlinarith)
    (by rw [abs_of_nonneg (by nlinarith)]; nlinarith) (by nlinarith) hE
  have hcf : ∀ s : ℂ, ‖cFac d Q s‖ = c ^ s.re * ‖Complex.Gamma ((d / 2 : ℝ) * s)‖ := by
    intro s
    unfold cFac
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc0]
  have hs1 : ((d / 2 : ℝ) : ℂ) * (1 - ((x : ℂ) + t * I)) =
      conj (((D * (1 - x) : ℝ) : ℂ) + (t' : ℂ) * I) := by
    rw [ht', hD]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hs2 : ((d / 2 : ℝ) : ℂ) * ((x : ℂ) + t * I) = ((D * x : ℝ) : ℂ) + (t' : ℂ) * I := by
    rw [ht', hD]
    push_cast
    ring
  have hre1 : (1 - ((x : ℂ) + t * I)).re = 1 - x := by simp
  have hre2 : ((x : ℂ) + t * I).re = x := by simp
  have hG2 : 0 < ‖Complex.Gamma (((D * x : ℝ) : ℂ) + (t' : ℂ) * I)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    nlinarith
  unfold xFac
  rw [norm_div, hcf, hcf, hre1, hre2, hs1, hs2, Complex.Gamma_conj, Complex.norm_conj]
  have hcx : 0 < c ^ x := Real.rpow_pos_of_pos hc0 x
  rw [div_le_iff₀ (by positivity)]
  have hc12 : c ^ (1 - x) = c ^ (1 - 2 * x) * c ^ x := by
    rw [← Real.rpow_add hc0]
    ring_nf
  have hexp : D * (1 - x) - D * x = d * (1 / 2 - x) := by rw [hD]; ring
  rw [hexp] at hGr
  have htp : t' ^ (d * (1 / 2 - x)) = D ^ (d * (1 / 2 - x)) * t ^ (d * (1 / 2 - x)) := by
    rw [ht', Real.mul_rpow hD0.le ht0.le]
  rw [htp] at hGr
  have hcb : c ^ (1 - 2 * x) ≤ 1 + c⁻¹ := rpow_le_one_add hc0 (by linarith) (by linarith)
  have hDb : D ^ (d * (1 / 2 - x)) ≤ 1 + D ^ (-(d / 2)) := by
    have he0 : d * (1 / 2 - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
    have he1 : -(d / 2) ≤ d * (1 / 2 - x) := by nlinarith
    have hDp : 0 < D ^ (-(d / 2)) := Real.rpow_pos_of_pos hD0 _
    rcases le_or_gt 1 D with h | h
    · have : D ^ (d * (1 / 2 - x)) ≤ D ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le h he0
      rw [Real.rpow_zero] at this
      linarith
    · have : D ^ (d * (1 / 2 - x)) ≤ D ^ (-(d / 2)) :=
        Real.rpow_le_rpow_of_exponent_ge hD0 h.le he1
      linarith
  have htpow : 0 ≤ t ^ (d * (1 / 2 - x)) := Real.rpow_nonneg ht0.le _
  have hE2 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  have hn2 := norm_nonneg (Complex.Gamma (((D * x : ℝ) : ℂ) + (t' : ℂ) * I))
  rw [hc12]
  calc c ^ (1 - 2 * x) * c ^ x * ‖Complex.Gamma (((D * (1 - x) : ℝ) : ℂ) + (t' : ℂ) * I)‖
      ≤ c ^ (1 - 2 * x) * c ^ x * (Real.exp 2 * (D ^ (d * (1 / 2 - x)) * t ^ (d * (1 / 2 - x))) *
          ‖Complex.Gamma (((D * x : ℝ) : ℂ) + (t' : ℂ) * I)‖) :=
        mul_le_mul_of_nonneg_left hGr (by positivity)
    _ ≤ (1 + c⁻¹) * c ^ x * (Real.exp 2 * ((1 + D ^ (-(d / 2))) * t ^ (d * (1 / 2 - x))) *
          ‖Complex.Gamma (((D * x : ℝ) : ℂ) + (t' : ℂ) * I)‖) := by
        gcongr
    _ = (1 + c⁻¹) * Real.exp 2 * (1 + D ^ (-(d / 2))) * t ^ (d * (1 / 2 - x)) *
          (c ^ x * ‖Complex.Gamma (((D * x : ℝ) : ℂ) + (t' : ℂ) * I)‖) := by ring

end Selberg.ZeroCount
