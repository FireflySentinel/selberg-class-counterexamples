module

public import SelbergOrthogonality.Automorphic.Mult.Cauchy
public import SelbergOrthogonality.Automorphic.RS.Pad
public import SelbergOrthogonality.Automorphic.RS.Shintani

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace Selberg.Automorphic.RS

variable {m n : ℕ}

theorem summable_schur_sq (β : Fin n → ℂ) {x : ℝ} (hx : 0 ≤ x) (hb : ∀ i, ‖β i‖ ^ 2 * x < 1) :
    Summable fun μ : PartIdx n => ‖aeval β (schur μ.2.1)‖ ^ 2 * x ^ μ.1 :=
  Complex.summable_ofReal.mp (hasSum_schur_sq β hx hb).summable

def padIdx (hmn : m ≤ n) (μ : PartIdx m) : PartIdx n :=
  ⟨μ.1, ⟨padv μ.2.1, by
    obtain ⟨D, μ, hμ⟩ := μ
    rw [mem_filter, mem_piAntidiag] at hμ ⊢
    exact ⟨⟨by rw [sum_padv hmn]; exact hμ.1.1, fun _ _ => mem_univ _⟩, antitone_padv hmn hμ.2⟩⟩⟩

theorem padIdx_injective (hmn : m ≤ n) : Function.Injective (padIdx (n := n) hmn) := by
  rintro ⟨D, μ, hμ⟩ ⟨D', μ', hμ'⟩ h
  simp only [padIdx, Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 : padv (n := n) μ = padv (n := n) μ' := by
    have := congrArg (fun z : ↥((piAntidiag (univ : Finset (Fin n)) D).filter Antitone) => z.1)
      (eq_of_heq h2)
    exact this
  have h4 : μ = μ' := by rw [← cut_padv hmn μ, h3, cut_padv]
  subst h4
  rfl

theorem summable_schur_pad_sq (hmn : m ≤ n) (β : Fin n → ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hb : ∀ i, ‖β i‖ ^ 2 * x < 1) :
    Summable fun μ : PartIdx m => ‖aeval β (schur (padv (n := n) μ.2.1))‖ ^ 2 * x ^ μ.1 := by
  have h := (summable_schur_sq β hx hb).comp_injective (padIdx_injective hmn)
  refine h.congr fun μ => ?_
  rfl

theorem norm_mul_mul_le (a b : ℂ) (y : ℝ) (hy : 0 ≤ y) :
    ‖a * b * (y : ℂ)‖ ≤ (‖a‖ ^ 2 * y + ‖b‖ ^ 2 * y) / 2 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

theorem hasSum_schur_pad (hmn : m ≤ n) (β : Fin n → ℂ) (γ : Fin m → ℂ) (x : ℂ)
    (hβ : ∀ i, ‖β i‖ ^ 2 * ‖x‖ < 1) (hγ : ∀ j, ‖γ j‖ ^ 2 * ‖x‖ < 1) :
    HasSum (fun μ : PartIdx m => aeval β (schur (padv (n := n) μ.2.1)) * aeval γ (schur μ.2.1) *
      x ^ μ.1) (∏ q : Fin n × Fin m, (1 - β q.1 * γ q.2 * x))⁻¹ := by
  set f : PartIdx m → ℂ := fun μ => aeval β (schur (padv (n := n) μ.2.1)) *
    aeval γ (schur μ.2.1) * x ^ μ.1 with hf
  have hs : Summable f := by
    refine Summable.of_norm_bounded
      (((summable_schur_pad_sq hmn β (norm_nonneg x) hβ).add
        (summable_schur_sq γ (norm_nonneg x) hγ)).div_const 2) fun μ => ?_
    have e : ‖f μ‖ = ‖aeval β (schur (padv (n := n) μ.2.1)) * aeval γ (schur μ.2.1) *
        ((‖x‖ ^ μ.1 : ℝ) : ℂ)‖ := by
      rw [hf]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
    rw [e]
    exact norm_mul_mul_le _ _ _ (by positivity)
  have hw : ∀ q : Fin n × Fin m, ‖β q.1 * γ q.2 * x‖ < 1 := by
    intro q
    rw [norm_mul, norm_mul]
    have h1 := hβ q.1
    have h2 := hγ q.2
    nlinarith [sq_nonneg (‖β q.1‖ - ‖γ q.2‖), norm_nonneg (β q.1), norm_nonneg (γ q.2),
      norm_nonneg x, mul_nonneg (norm_nonneg (β q.1)) (norm_nonneg (γ q.2))]
  have hH := hasSum_hsum (fun q : Fin n × Fin m => β q.1 * γ q.2 * x) hw
  have hfib : ∀ D, HasSum (fun μ : ↥((piAntidiag (univ : Finset (Fin m)) D).filter Antitone) =>
      f ⟨D, μ⟩) (hsum (fun q : Fin n × Fin m => β q.1 * γ q.2 * x) D) := by
    intro D
    have h1 := hasSum_fintype (fun μ : ↥((piAntidiag (univ : Finset (Fin m)) D).filter Antitone) =>
      f ⟨D, μ⟩)
    convert h1 using 1
    rw [hsum_smul (fun q : Fin n × Fin m => β q.1 * γ q.2) x D, ← cauchy_pad hmn β γ D, sum_mul,
      ← Finset.sum_coe_sort]
  have hsig := hs.hasSum.sigma hfib
  rw [← prod_inv_distrib, hH.unique hsig]
  exact hs.hasSum

theorem hasSum_schur_mul (β γ : Fin n → ℂ) (x : ℂ) (hβ : ∀ i, ‖β i‖ ^ 2 * ‖x‖ < 1)
    (hγ : ∀ j, ‖γ j‖ ^ 2 * ‖x‖ < 1) :
    HasSum (fun μ : PartIdx n => aeval β (schur μ.2.1) * aeval γ (schur μ.2.1) * x ^ μ.1)
      (∏ q : Fin n × Fin n, (1 - β q.1 * γ q.2 * x))⁻¹ := by
  have h := hasSum_schur_pad le_rfl β γ x hβ hγ
  have e : ∀ μ : Fin n → ℕ, padv (n := n) μ = μ := fun μ => by
    funext i
    simp [padv, i.isLt]
  simpa only [e] using h

open scoped ComplexConjugate in
theorem unram_local_sum (q : ℝ) (hq : 0 < q) (β γ : Fin n → ℂ) (W W' : (Fin n → ℕ) → ℂ)
    (hW : ∀ l, Antitone l → W l = (q : ℂ) ^ (-cw l) * aeval β (schur l) * W 0)
    (hW' : ∀ l, Antitone l → W' l = (q : ℂ) ^ (-cw l) * aeval γ (schur l) * W' 0)
    (x : ℂ) (hβ : ∀ i, ‖β i‖ ^ 2 * ‖x‖ < 1) (hγ : ∀ j, ‖γ j‖ ^ 2 * ‖x‖ < 1) :
    HasSum (fun μ : PartIdx n => W μ.2.1 * conj (W' μ.2.1) * (q : ℂ) ^ (2 * cw μ.2.1) * x ^ μ.1)
      (W 0 * conj (W' 0) * (∏ q : Fin n × Fin n, (1 - β q.1 * conj (γ q.2) * x))⁻¹) := by
  have hγ' : ∀ j, ‖conj (γ j)‖ ^ 2 * ‖x‖ < 1 := fun j => by rw [Complex.norm_conj]; exact hγ j
  have h := (hasSum_schur_mul β (fun j => conj (γ j)) x hβ hγ').mul_left (W 0 * conj (W' 0))
  refine h.congr_fun fun μ => ?_
  obtain ⟨D, l, hl⟩ := μ
  have hla : Antitone l := (mem_filter.mp hl).2
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp only
  rw [hW l hla, hW' l hla, map_mul, map_mul, map_zpow₀, Complex.conj_ofReal, conj_aeval_rat]
  have e : (q : ℂ) ^ (-cw l) * (q : ℂ) ^ (-cw l) * (q : ℂ) ^ (2 * cw l) = 1 := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
    ring_nf
    exact zpow_zero _
  linear_combination (W 0 * conj (W' 0) * aeval β (schur l) *
    aeval (fun j => conj (γ j)) (schur l) * x ^ D) * e

end Selberg.Automorphic.RS
