module

public import SelbergOrthogonality.ZeroCount.Upper

@[expose] public section

noncomputable section

open Complex Filter Topology Set Complex.Hadamard

namespace Selberg.ZeroCount

def wfun (ρ : ℂ) (t : ℝ) : ℝ :=
  Real.log ‖(2 : ℂ) + t * I - ρ‖ + Real.log ‖(-1 : ℂ) + t * I - ρ‖ -
    2 * Real.log ‖(1 / 2 : ℂ) + t * I - ρ‖

theorem hasSum_log_norm_of_hasProd {ι : Type*} {f : ι → ℂ} {x : ℂ} (h : HasProd f x)
    (hx : x ≠ 0) (hf : ∀ i, f i ≠ 0) : HasSum (fun i => Real.log ‖f i‖) (Real.log ‖x‖) := by
  have h1 : Tendsto (fun s : Finset ι => Real.log ‖∏ i ∈ s, f i‖) atTop (𝓝 (Real.log ‖x‖)) :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hx)).tendsto.comp
      ((continuous_norm.tendsto x).comp h))
  have e : (fun s : Finset ι => Real.log ‖∏ i ∈ s, f i‖) =
      fun s => ∑ i ∈ s, Real.log ‖f i‖ := by
    funext s
    rw [norm_prod, Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hf i))]
  rw [e] at h1
  exact h1

theorem partialLogSum_one (z : ℂ) : partialLogSum 1 z = z := by
  rw [partialLogSum_succ 0]
  simp

theorem log_norm_E1 {z : ℂ} (hz : z ≠ 1) :
    Real.log ‖weierstrassFactor 1 z‖ = Real.log ‖1 - z‖ + z.re := by
  rw [weierstrassFactor_def, partialLogSum_one, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))) (Real.exp_pos _).ne',
    Real.log_exp]

theorem log_norm_E1_div {ρ u : ℂ} (hρ : ρ ≠ 0) (hu : u ≠ ρ) :
    Real.log ‖weierstrassFactor 1 (u / ρ)‖ =
      Real.log ‖u - ρ‖ - Real.log ‖ρ‖ + (u / ρ).re := by
  have h1 : u / ρ ≠ 1 := by
    intro h; apply hu; rw [div_eq_one_iff_eq hρ] at h; exact h
  rw [log_norm_E1 h1, show (1 : ℂ) - u / ρ = (ρ - u) / ρ by field_simp, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hu)))
      (norm_ne_zero_iff.mpr hρ), norm_sub_rev]

theorem log_combo {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ)) {t : ℝ}
    (h1 : Λ (2 + t * I) ≠ 0) (h2 : Λ (-1 + t * I) ≠ 0) (h3 : Λ (1 / 2 + t * I) ≠ 0) :
    HasSum (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) => wfun (divisorZeroIndex₀_val p) t)
      (Real.log ‖Λ (2 + t * I)‖ + Real.log ‖Λ (-1 + t * I)‖ -
        2 * Real.log ‖Λ (1 / 2 + t * I)‖ - (analyticOrderNatAt Λ 0 : ℝ) * wfun 0 t) := by
  have hfl : Nat.floor (3 / 2 : ℝ) = 1 := by norm_num [Nat.floor_eq_iff]
  have hsum0 := summable_norm_inv_pow_divisorZeroIndex₀_of_growth (by norm_num) hΛ hnot hgrowth
  rw [hfl] at hsum0
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_growth (by norm_num) hΛ hnot hgrowth
  rw [hfl] at hdeg hfac
  set m := analyticOrderNatAt Λ 0 with hm
  set Pc := divisorCanonicalProduct 1 Λ (Set.univ : Set ℂ) with hPc
  have hloc := hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 1 Λ hsum0
  have hP : ∀ u : ℂ, P.eval u = P.coeff 1 * u + P.coeff 0 := by
    intro u
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg]
    simp
  have key : ∀ u : ℂ, Λ u ≠ 0 →
      Real.log ‖Λ u‖ = (P.eval u).re + m * Real.log ‖u‖ + Real.log ‖Pc u‖ ∧
      HasSum (fun p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ) =>
        Real.log ‖u - divisorZeroIndex₀_val p‖ - Real.log ‖divisorZeroIndex₀_val p‖ +
          (u / divisorZeroIndex₀_val p).re) (Real.log ‖Pc u‖) := by
    intro u hu
    have hPu : Pc u ≠ 0 := by
      intro h; apply hu; rw [hfac u, h, mul_zero]
    have hum : u ^ m ≠ 0 := by
      intro h; apply hu; rw [hfac u, h, mul_zero, zero_mul]
    constructor
    · rw [hfac u, norm_mul, norm_mul, Complex.norm_exp, norm_pow,
        Real.log_mul (mul_ne_zero (Real.exp_pos _).ne'
          (by rw [← norm_pow]; exact norm_ne_zero_iff.mpr hum)) (norm_ne_zero_iff.mpr hPu),
        Real.log_mul (Real.exp_pos _).ne' (by rw [← norm_pow]; exact norm_ne_zero_iff.mpr hum),
        Real.log_exp, Real.log_pow]
    · have hne : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
          u ≠ divisorZeroIndex₀_val p := by
        intro p h; exact hu (h ▸ val_isZero hΛ p)
      have hfne : ∀ p : divisorZeroIndex₀ Λ (Set.univ : Set ℂ),
          weierstrassFactor 1 (u / divisorZeroIndex₀_val p) ≠ 0 := by
        intro p
        exact weierstrassFactor_ne_zero_of_ne_one 1 (fun h => hne p
          ((div_eq_one_iff_eq (divisorZeroIndex₀_val_ne_zero p)).mp h))
      have hs := hasSum_log_norm_of_hasProd (hloc.hasProd (mem_univ u)) hPu hfne
      refine hs.congr_fun (fun p => ?_)
      exact (log_norm_E1_div (divisorZeroIndex₀_val_ne_zero p) (hne p)).symm
  obtain ⟨e1, s1⟩ := key _ h1
  obtain ⟨e2, s2⟩ := key _ h2
  obtain ⟨e3, s3⟩ := key _ h3
  have hs := (s1.add s2).sub (s3.mul_left 2)
  have hval : Real.log ‖Λ (2 + t * I)‖ + Real.log ‖Λ (-1 + t * I)‖ -
      2 * Real.log ‖Λ (1 / 2 + t * I)‖ - (m : ℝ) * wfun 0 t =
      Real.log ‖Pc (2 + t * I)‖ + Real.log ‖Pc (-1 + t * I)‖ -
        2 * Real.log ‖Pc (1 / 2 + t * I)‖ := by
    rw [e1, e2, e3, hP, hP, hP]
    unfold wfun
    simp only [sub_zero, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re, neg_re, div_ofNat_re,
      re_ofNat, im_ofNat, mul_im, add_im, neg_im, one_im, div_ofNat_im]
    ring
  rw [hval]
  refine hs.congr_fun (fun p => ?_)
  set ρ := divisorZeroIndex₀_val p
  have hρ : ρ ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hre : ((2 + t * I) / ρ).re + ((-1 + t * I) / ρ).re - 2 * ((1 / 2 + t * I) / ρ).re = 0 := by
    rw [← Complex.add_re, show (2 : ℝ) * ((1 / 2 + t * I) / ρ).re =
      ((2 : ℂ) * ((1 / 2 + t * I) / ρ)).re by simp, ← Complex.sub_re]
    rw [show (2 + t * I) / ρ + (-1 + t * I) / ρ - 2 * ((1 / 2 + t * I) / ρ) = 0 by
      field_simp; ring]
    simp
  unfold wfun
  linarith

end Selberg.ZeroCount
