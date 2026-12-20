module

public import SelbergOrthogonality.Automorphic.RS.JIntegral

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ComplexConjugate ENNReal

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.JPSS
open Selberg.Automorphic.Arch Selberg.Automorphic.Measure

variable {m k r : ℕ}

theorem j_whit_ne_ae {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ)
    (hne : ∃ g : GL (Fin (m + 1)) ℝ, whit φ (g, 1) ≠ 0) :
    ¬ (fun p => whit φ (iwPt p, 1)) =ᵐ[iwMeas (m + 1)] 0 := by
  intro he
  obtain ⟨g, hg⟩ := hne
  have hnorm : ∀ u g : GL (Fin (m + 1)) ℝ, UnipU u →
      ‖whit φ (u * g, 1)‖ = ‖whit φ (g, 1)‖ := by
    intro u g hu
    have hwu := whit_Whit hφ 1 u g (isUnipR_of_unipU hu)
    dsimp only at hwu
    rw [hwu, norm_mul]
    have h := psiR_mul_conj conj_two_pi_I u.val
    rw [Complex.mul_conj] at h
    have h1 : Complex.normSq (psiR (-(2 * Real.pi * Complex.I)) u.val) = 1 := by
      exact_mod_cast h
    rw [Complex.norm_def, h1, Real.sqrt_one, one_mul]
  obtain ⟨y, κ, hκ⟩ := exists_iw_ne (W' := fun g => whit φ (g, 1)) hnorm hg
  have hcont : Continuous fun p => whit φ (iwPt p, 1) :=
    (continuous_whit hφ).comp ((continuous_iwPt _).prodMk continuous_const)
  unfold iwMeas at he
  have h := (Continuous.ae_eq_iff_eq (μ := volume.prod (haarK (m + 1))) hcont continuous_zero).mp he
  exact hκ (congrFun h (y, κ))

theorem jlocal_translate {ψ : AdelicGL (m + k) → ℂ} (hψ : WhitOK ψ) (g y : GL (Fin m) ℝ) :
    jlocal m k (rightReal (Arch.blkGL m k g) ψ) y = jlocal m k ψ (y * g) := by
  unfold jlocal
  rw [congrFun (whit_rightReal hψ (Arch.blkGL m k g) 1) _, map_mul]
  rfl

def jarch (m k : ℕ) (χ : AdelicGL (m + k) → ℂ) (φ : AdelicGL m → ℂ) (s : ℂ) : ℂ :=
  iwInt m (jpair m k χ φ) (s - (k : ℂ) / 2)

theorem jarch_shift {χ : AdelicGL (m + k) → ℂ} {φ : AdelicGL m → ℂ} {l : ℕ} {c : ℂ}
    {F : GL (Fin m) ℝ → ℂ}
    (he : ∀ y, jlocal m k χ y = (y.val.det : ℂ) ^ (2 * l) * c * F y) (s : ℂ) :
    jarch m k χ φ s = c * iwInt m (fun y => F y * conj (whit φ (y, 1)))
      (s - (k : ℂ) / 2 + ((2 * l : ℕ) : ℂ)) := by
  unfold jarch iwInt jpair
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [he, j_det_iw, add_mul, add_sub_right_comm, Complex.exp_add]
  ring

theorem jarch_diff_on {a : ℝ} (hk : 0 < k) {ψ χ : AdelicGL (m + k) → ℂ} {φ : AdelicGL m → ℂ}
    (hψ : BoundedCuspWords ψ) (hφ : WhitOK φ) {B : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ p : (Fin m → ℝ) × Ksub m, ‖whit φ (iwPt p, 1)‖ ≤ C * realHeight (expDiag p.1) ^ B)
    {l : ℕ} (hl : (B : ℝ) * m + m + (k : ℝ) / 2 ≤ a + (2 * l : ℕ)) {c : ℂ}
    (he : ∀ y, jlocal m k χ y = (y.val.det : ℂ) ^ (2 * l) * c * jlocal m k ψ y) :
    AnalyticOnNhd ℂ (jarch m k χ φ) {s : ℂ | a < s.re} := by
  have hd : DifferentiableOn ℂ (jarch m k χ φ) {s : ℂ | a < s.re} := by
    intro s hs
    rw [show jarch m k χ φ = fun z => c * iwInt m (jpair m k ψ φ)
      (z - (k : ℂ) / 2 + ((2 * l : ℕ) : ℂ)) from funext (jarch_shift he)]
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.const_mul
      (DifferentiableAt.comp _ (j_diff hk hψ hφ hc hb ?_) (by fun_prop)) _)
    change a < s.re at hs
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re]
    linarith
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

theorem jarch_nonzero_on {τ : ℝ} (a₀ : ℝ) {V W : Submodule ℂ (AdelicGL (m + 1 + (r + 1)) → ℂ)}
    {V' W' : Submodule ℂ (AdelicGL (m + 1) → ℂ)}
    {φ : AdelicGL (m + 1 + (r + 1)) → ℂ} {φ' : AdelicGL (m + 1) → ℂ}
    (hK : KirHyp V W φ τ) (hVW' : IsAutomorphicRep V' W') (hφ' : φ' ∈ V')
    (hne : ∃ g : GL (Fin (m + 1 + (r + 1))) ℝ, whit φ (g, 1) ≠ 0)
    (hne' : ∃ g : GL (Fin (m + 1)) ℝ, whit φ' (g, 1) ≠ 0) (t : ℝ) (ht : a₀ < t) :
    ∃ χ ∈ TrSpan φ, AnalyticOnNhd ℂ (jarch (m + 1) (r + 1) χ φ') {s : ℂ | a₀ < s.re} ∧
      jarch (m + 1) (r + 1) χ φ' t ≠ 0 := by
  have h0 := (hVW'.1 _ hφ').whitOK
  obtain ⟨B, C, hc, hb⟩ := j_bound_small hVW' hφ'
  obtain ⟨l, hl⟩ := exists_nat_ge
    ((B : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / 2 - a₀)
  have hl' : (B : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) / 2 ≤ a₀ + ((2 * l : ℕ) : ℝ) := by
    have hll : (l : ℝ) ≤ ((2 * l : ℕ) : ℝ) := by exact_mod_cast (show l ≤ 2 * l by omega)
    linarith
  obtain ⟨ψ, hψ, hψ0, hex⟩ := jlocal_mul hK hne (2 * l)
  let ε : ℂ := -(2 * Real.pi * Complex.I)
  let F := jlocal (m + 1) (r + 1) ψ
  let G : GL (Fin (m + 1)) ℝ → ℂ := fun g => whit φ' (g, 1)
  let a := t - ((r + 1 : ℕ) : ℝ) / 2 + ((2 * l : ℕ) : ℝ)
  have ha : (B : ℝ) * ((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤ a := by unfold a; linarith
  have hF : Whit ε F := whit_of_whitM
    (j_whitM (r + 1) (Mackey.whitM_of_whit (whit_Whit (hK.whitOK hψ) 1)))
  have hi : ∀ g, Integrable (fun p => F (iwPt p * g) * conj (G (iwPt p)) *
      Complex.exp ((a * ∑ i, p.1 i - rhoB p.1 : ℝ) : ℂ)) (iwMeas (m + 1)) := by
    intro g
    have hm := rightReal_mem_trSpan hψ (Arch.blkGL (m + 1) (r + 1) g)
    refine (j_integrable (Nat.succ_pos r) (hK.cusp_words hm) h0 hc hb a ha).congr
      (Eventually.of_forall fun p => ?_)
    simp only [jpair, jlocal_translate (hK.whitOK hψ), F, G]
  have hF0 : F ≠ 0 := fun e => hψ0 (congrFun e 1)
  have hg : Measurable G :=
    ((continuous_whit h0).comp (continuous_id.prodMk continuous_const)).measurable
  by_contra! hn
  refine (mackeyP (ε := ε) (by simp [ε, Real.pi_ne_zero]) (by simp [ε])
    (continuous_jlocal (hK.whitOK hψ)) hg hF a hi ?_).elim (fun e => hF0 e)
    (fun e => j_whit_ne_ae h0 hne' e)
  intro g X
  obtain ⟨χ, hχ, ξ, hξ, he, he'⟩ := hex g X
  have hdiff := jarch_diff_on (a := a₀) (Nat.succ_pos r) (hK.cusp_words hξ) h0 hc hb hl' he
  have he0 := hn χ hχ hdiff
  rw [jarch_shift he] at he0
  have hg0 : (g.val.det : ℂ) ^ (2 * l) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (g.isUnit.map Matrix.detMonoidHom).ne_zero)
  have h0' := (mul_eq_zero.mp he0).resolve_left hg0
  rw [← h0']
  unfold iwInt
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [F, G, ε, a]
  rw [he']
  push_cast
  ring

theorem jArchPkgOn {τ : ℝ} (a : ℝ) {V W : Submodule ℂ (AdelicGL (m + (r + 1)) → ℂ)}
    {V' W' : Submodule ℂ (AdelicGL m → ℂ)}
    {φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hm : 1 ≤ m) (hK : KirHyp V W φ τ) (hVW' : IsAutomorphicRep V' W') (hφ' : φ' ∈ V')
    (hne : ∃ g : GL (Fin (m + (r + 1))) ℝ, whit φ (g, 1) ≠ 0)
    (hne' : ∃ g : GL (Fin m) ℝ, whit φ' (g, 1) ≠ 0) (t : ℝ) (ht : a < t) :
    ∃ χ ∈ TrSpan φ, AnalyticOnNhd ℂ (jarch m (r + 1) χ φ') {s : ℂ | a < s.re} ∧
      jarch m (r + 1) χ φ' t ≠ 0 := by
  cases m with
  | zero => omega
  | succ m => exact jarch_nonzero_on a hK hVW' hφ' hne hne' t ht

theorem jArchPkg {τ : ℝ} {V W : Submodule ℂ (AdelicGL (m + (r + 1)) → ℂ)}
    {V' W' : Submodule ℂ (AdelicGL m → ℂ)}
    {φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hm : 1 ≤ m) (hK : KirHyp V W φ τ) (hVW' : IsAutomorphicRep V' W') (hφ' : φ' ∈ V')
    (hne : ∃ g : GL (Fin (m + (r + 1))) ℝ, whit φ (g, 1) ≠ 0)
    (hne' : ∃ g : GL (Fin m) ℝ, whit φ' (g, 1) ≠ 0) (t : ℝ) (ht : 0 < t) :
    ∃ χ ∈ TrSpan φ, AnalyticOnNhd ℂ (jarch m (r + 1) χ φ') {s : ℂ | 0 < s.re} ∧
      jarch m (r + 1) χ φ' t ≠ 0 :=
  jArchPkgOn 0 hm hK hVW' hφ' hne hne' t ht

end Selberg.Automorphic.RS
