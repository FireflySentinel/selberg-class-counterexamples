module

public import SelbergOrthogonality.ZeroCount.RvMCount
public import SelbergOrthogonality.Artin.ArtinPrime
public import SelbergOrthogonality.Artin.ArtinGamma
public import SelbergOrthogonality.NearOne.StartSel
public import SelbergOrthogonality.Boundary.Convolution
public import SelbergOrthogonality.Automorphic.LocalEuler
public import SelbergOrthogonality.Products
public import SelbergOrthogonality.DivisorBound

@[expose] public section

noncomputable section

open Complex PowerSeries
open scoped ComplexConjugate

namespace Selberg.Artin

def artinAlpha (p : ℕ) : Fin 2 → ℂ :=
  if p % 3 = 1 then ![ψ (piOf p), conj (ψ (piOf p))] else if p % 3 = 2 then ![1, -1] else ![0, 0]

lemma artinAlpha_norm (p : ℕ) (j : Fin 2) : ‖artinAlpha p j‖ ≤ 1 := by
  unfold artinAlpha
  split_ifs with h1 h2
  · have hψ := artinSatake_norm p (ψ (piOf p)) (by simp [artinSatake, h1])
    fin_cases j
    · simpa using hψ
    · simpa using hψ
  · fin_cases j <;> simp
  · fin_cases j <;> simp

lemma twist_localFactor_eq (χ : PrimChar) (p : ℕ) :
    LParam.localFactor ((artinSatake p).map (· * χ.χ p)) =
      ∏ j, (1 - C (artinAlpha p j * χ.χ p) * X)⁻¹ := by
  rw [← Boundary.inv_prod]
  unfold LParam.localFactor
  congr 1
  by_cases h1 : p % 3 = 1
  · simp [artinSatake, artinAlpha, h1, Fin.prod_univ_two]
  · by_cases h2 : p % 3 = 2
    · simp [artinSatake, artinAlpha, h2, Fin.prod_univ_two]
    · simp [artinSatake, artinAlpha, h1, h2, Fin.prod_univ_two]

theorem twist_artinL_prod (χ : PrimChar) :
    twist artinL χ = ∏ j, cmult fun p => artinAlpha p j * χ.χ p := by
  unfold artinL
  rw [Automorphic.twist_localFactor, show (fun p => LParam.localFactor
    ((artinSatake p).map (· * χ.χ p))) = fun p => ∏ j, (1 - C (artinAlpha p j * χ.χ p) * X)⁻¹
    from funext (twist_localFactor_eq χ),
    NearOne.eulerCoeff_prod' _ fun j _ p _ => NearOne.cc_inv_linear _]
  exact Finset.prod_congr rfl fun j _ => NearOne.eulerCoeff_geom _

theorem twist_artinL_euler (χ : PrimChar) :
    Ramanujan (twist artinL χ) ∧ GlobalEuler (twist artinL χ) := by
  have hmul : ∀ a b : Coeff, Ramanujan a ∧ GlobalEuler a → Ramanujan b ∧ GlobalEuler b →
      Ramanujan (a * b) ∧ GlobalEuler (a * b) := fun a b ha hb =>
    ⟨ha.1.mul hb.1, ha.2.mul hb.2 fun s hs =>
      ArithmeticFunction.LSeries_mul' (ha.1.summable hs) (hb.1.summable hs)⟩
  have hone : Ramanujan (1 : Coeff) ∧ GlobalEuler (1 : Coeff) :=
    ⟨SelbergClass.one.2.1, SelbergClass.one.2.2.1⟩
  have hc : ∀ c : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖c p‖ ≤ 1) →
      Ramanujan (cmult c) ∧ GlobalEuler (cmult c) := fun c hc =>
    ⟨cmult_ramanujan hc, globalEuler_of_local (cmult_mult c) (cmult_ramanujan hc) (cmult_euler hc)⟩
  rw [twist_artinL_prod]
  refine Finset.prod_induction _ _ hmul hone fun j _ => hc _ fun p _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (artinAlpha_norm p j) (χ.χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

theorem twist_artinL_one (χ : PrimChar) : twist artinL χ 1 = 1 := by
  simp only [twist, ArithmeticFunction.coe_mk, Nat.cast_one, map_one, mul_one]
  exact Boundary.eulerCoeff_one_apply _

def heckeArch (χ : PrimChar) (v : ℂ) (hv : ‖v‖ = 1) : Archimedean where
  Q := Real.sqrt (Nf χ.q) / (2 * Real.pi)
  hQ := div_pos (Real.sqrt_pos.mpr (Nf_pos χ.pos.ne')) (by positivity)
  r := 1
  weight _ := 1
  shift _ := 0
  hw _ := one_pos
  hs _ := by simp
  root := v
  hr := hv

lemma heckeArch_degree (χ : PrimChar) (v : ℂ) (hv : ‖v‖ = 1) :
    (heckeArch χ v hv).degree = 2 := by
  show 2 * ∑ _j : Fin 1, (1 : ℝ) = 2
  simp

lemma Jf_eq_factor (χ : PrimChar) (v : ℂ) (hv : ‖v‖ = 1) (s : ℂ) :
    Jf χ.q s = ((2 : ℝ) : ℂ) * (heckeArch χ v hv).factor s := by
  have hN := Nf_pos χ.pos.ne'
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq : 0 < Real.sqrt (Nf χ.q) := Real.sqrt_pos.mpr hN
  have hQ : 0 < Real.sqrt (Nf χ.q) / (2 * Real.pi) := div_pos hsq h2π
  have hfac : (heckeArch χ v hv).factor s =
      ((Real.sqrt (Nf χ.q) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s := by
    show ((Real.sqrt (Nf χ.q) / (2 * Real.pi) : ℝ) : ℂ) ^ s *
      ∏ _j : Fin 1, Complex.Gamma (((1 : ℝ) : ℂ) * s + 0) = _
    rw [Fin.prod_univ_one, ofReal_one, one_mul, add_zero]
  rw [hfac]
  unfold Jf
  rw [Complex.Gammaℂ]
  have e1 : ((Nf χ.q : ℝ) : ℂ) ^ (s / 2) = exp ((Real.log (Nf χ.q) : ℂ) * (s / 2)) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hN.ne'), ← ofReal_log hN.le]
  have e2 : (2 * (Real.pi : ℂ)) ^ (-s) = exp ((Real.log (2 * Real.pi) : ℂ) * (-s)) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      cpow_def_of_ne_zero (by exact_mod_cast h2π.ne'), ← ofReal_log h2π.le]
  have e3 : ((Real.sqrt (Nf χ.q) / (2 * Real.pi) : ℝ) : ℂ) ^ s =
      exp ((Real.log (Real.sqrt (Nf χ.q) / (2 * Real.pi)) : ℂ) * s) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hQ.ne'), ← ofReal_log hQ.le]
  have e4 : Real.log (Real.sqrt (Nf χ.q) / (2 * Real.pi)) =
      Real.log (Nf χ.q) / 2 - Real.log (2 * Real.pi) := by
    rw [Real.log_div hsq.ne' h2π.ne', Real.log_sqrt hN.le]
  have e5 : exp ((Real.log (Nf χ.q) : ℂ) * (s / 2)) * exp ((Real.log (2 * Real.pi) : ℂ) * (-s)) =
      exp (((Real.log (Nf χ.q) / 2 - Real.log (2 * Real.pi) : ℝ) : ℂ) * s) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3, e4, ← e5, show ((2 : ℝ) : ℂ) = 2 by norm_num]
  ring

theorem hecke_completed {χ : PrimChar} {M : ℂ → ℂ} {v : ℂ} (hMd : Differentiable ℂ M)
    (hMg : QuadraticGrowth M)
    (hM1 : ∀ s : ℂ, 1 < s.re → M s = Jf χ.q s * LSeries (twist artinL χ) s)
    (hv : ‖v‖ = 1) (hfe : ∀ s, M s = v * conj (M (1 - conj s))) :
    ZeroCount.Completed (twist artinL χ) (heckeArch χ v hv) 2 M := by
  refine ⟨two_pos, hMd, hMg, fun s hs => ?_, hfe⟩
  have h := HasSum.mul_right (((2 : ℝ) : ℂ) * (heckeArch χ v hv).factor s)
    ((twist_artinL_euler χ).1.summable hs).LSeriesHasSum
  rw [hM1 s hs, Jf_eq_factor χ v hv s, mul_comm _ (LSeries _ s)]
  exact h

theorem hecke_ne_two {χ : PrimChar} {M : ℂ → ℂ} {v : ℂ} (hMd : Differentiable ℂ M)
    (hMg : QuadraticGrowth M)
    (hM1 : ∀ s : ℂ, 1 < s.re → M s = Jf χ.q s * LSeries (twist artinL χ) s)
    (hv : ‖v‖ = 1) (hfe : ∀ s, M s = v * conj (M (1 - conj s))) : M 2 ≠ 0 :=
  (hecke_completed hMd hMg hM1 hv hfe).ne_two (twist_artinL_euler χ).2

theorem hecke_counts {χ : PrimChar} {M : ℂ → ℂ} {v : ℂ} (hMd : Differentiable ℂ M)
    (hMg : QuadraticGrowth M)
    (hM1 : ∀ s : ℂ, 1 < s.re → M s = Jf χ.q s * LSeries (twist artinL χ) s)
    (hv : ‖v‖ = 1) (hfe : ∀ s, M s = v * conj (M (1 - conj s))) :
    (∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      zerosIn M t₀ U ≤ 2 / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn M (-t) (2 * t) ≤ C * t * Real.log (2 + t)) ∧
    Summable fun ρ : {ρ : ℂ // M ρ = 0} =>
      (analyticOrderNatAt M ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 := by
  have h := (hecke_completed hMd hMg hM1 hv hfe).counts (twist_artinL_one χ)
    (twist_artinL_euler χ).2
  rwa [heckeArch_degree] at h

end Selberg.Artin
