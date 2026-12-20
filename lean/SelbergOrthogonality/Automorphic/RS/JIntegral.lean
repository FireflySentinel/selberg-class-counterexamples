module

public import SelbergOrthogonality.Automorphic.RS.JDet
public import SelbergOrthogonality.Automorphic.Arch.MellinA

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory Finset
open scoped ComplexConjugate ENNReal

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.JPSS
open Selberg.Automorphic.Arch Selberg.Automorphic.Measure

variable {m k n : ℕ}

theorem j_bound_big {ψ : AdelicGL n → ℂ} (hψ : BoundedCuspWords ψ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Fin n → ℝ) (g : GL (Fin n) ℝ), g ∈ Ksub n →
      ‖whit ψ (expDiag y * g, 1)‖ * JPSS.decW n M y ≤ C := by
  obtain ⟨P, hP, hp⟩ := perR_of hψ.whitOK 1
  have hb : ∀ b : List (Cusp.Idx n), ∃ C : ℝ, ∀ g, ‖bword b ψ (g, 1)‖ ≤ C := by
    intro b
    rw [bword_eq_lieWord]
    obtain ⟨C, hc⟩ := hψ.bounded (b.map fun e => Matrix.single e.1 e.2 (1 : ℝ))
    exact ⟨C, fun g => hc (g, 1)⟩
  choose B hB using hb
  refine ⟨max (Ccore n M B * vT n ^ n) 0, le_max_right _ _, fun y g hg => ?_⟩
  have hy : RealSmooth ψ := (hψ.smooth []).realSmooth
  have hw : whit ψ (expDiag y * g, 1) = whitR P (fun z => ψ (z, 1)) (expDiag y * g) :=
    whit_eq (φ := ψ) (g := (expDiag y * g, 1)) (hy.continuous 1) hP hp
  have hd : JPSS.decW n M y =
      ∏ p ∈ Pset n, (1 + Real.exp (y p.1) / Real.exp (y p.2)) ^ M := by
    rw [← prod_Pset (fun i => Real.exp (y i)) M]
    simp only [JPSS.decW, Real.exp_sub]
  have ht := whit_core (φ := ψ) (h := 1) (M := M) (N := 0) (B := B)
      hy hP hp (fun k L => (hψ.wordOK.lw k L).moderate _) (show (0 : ℝ) ≤ 1 by simp)
      (fun S _ b _ g => by simpa using hB b g)
      (a := fun i => Real.exp (y i)) (fun _ => Real.exp_pos _) (k := g) hg
  rw [hw, hd, expDiag_eq_aGL]
  exact le_trans (by simpa using ht) (le_max_left _ _)

theorem j_bound_small {V W : Submodule ℂ (AdelicGL m → ℂ)} (hVW : IsAutomorphicRep V W)
    {φ : AdelicGL m → ℂ} (hφ : φ ∈ V) :
    ∃ B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : (Fin m → ℝ) × Ksub m,
      ‖whit φ (iwPt p, 1)‖ ≤ C * realHeight (expDiag p.1) ^ B := by
  let t : PosQ m := ⟨fun _ => 1, fun _ => one_pos⟩
  obtain ⟨B, hB⟩ := whit_decay_dP hVW hφ
  obtain ⟨C, hC⟩ := hB 0
  refine ⟨B, max (C * (htQ t : ℝ) ^ B) 0, le_max_right _ _, fun p => ?_⟩
  have h := hC t p.1 p.2 p.2.property 1 (Subgroup.one_mem _)
  rw [ratGL_dP_one (a := t) (fun _ => rfl), mul_one] at h
  simp only [pow_zero, ite_self, prod_const_one, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (realHeight_pos _).le _))

theorem j_bound_pad {ψ : AdelicGL (m + k) → ℂ} (hψ : BoundedCuspWords ψ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : (Fin m → ℝ) × Ksub m, ‖jlocal m k ψ (iwPt p)‖ ≤
      C / JPSS.decW (m + k) M (padv (n := m + k) p.1) := by
  obtain ⟨C, hc, h⟩ := j_bound_big hψ M
  refine ⟨C, hc, fun p => ?_⟩
  unfold jlocal iwPt
  rw [le_div_iff₀ (JPSS.decW_pos _ _ _), map_mul, ← JPSS.blk_real, ← JPSS.blk_real,
    JPSS.blk_expDiag]
  exact h _ _ (JPSS.blk_mem_Ksub p.2.property)

def jpair (m k : ℕ) (ψ : AdelicGL (m + k) → ℂ) (φ : AdelicGL m → ℂ)
    (y : GL (Fin m) ℝ) : ℂ := jlocal m k ψ y * conj (whit φ (y, 1))

theorem continuous_jlocal {ψ : AdelicGL (m + k) → ℂ} (hψ : WhitOK ψ) :
    Continuous (jlocal m k ψ) :=
  (continuous_whit hψ).comp ((Arch.continuous_blkGL _ _).prodMk continuous_const)

theorem continuous_jpair {ψ : AdelicGL (m + k) → ℂ} {φ : AdelicGL m → ℂ} (hψ : WhitOK ψ)
    (hφ : WhitOK φ) : Continuous (jpair m k ψ φ) :=
  (continuous_jlocal hψ).mul (Complex.continuous_conj.comp
    ((continuous_whit hφ).comp (continuous_id.prodMk continuous_const)))

theorem j_integrable (hk : 0 < k) {ψ : AdelicGL (m + k) → ℂ} {φ : AdelicGL m → ℂ}
    (hψ : BoundedCuspWords ψ) (hφ : WhitOK φ) {B : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ p : (Fin m → ℝ) × Ksub m, ‖whit φ (iwPt p, 1)‖ ≤ C * realHeight (expDiag p.1) ^ B)
    (σ : ℝ) (hσ : (B : ℝ) * m + m ≤ σ) :
    Integrable (fun p => jpair m k ψ φ (iwPt p) *
      Complex.exp ((σ * ∑ i, p.1 i - rhoB p.1 : ℝ) : ℂ)) (iwMeas m) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((m : ℝ) * (σ + m) + ((0 : ℕ) + (B : ℝ)) * m + 1)
  obtain ⟨D, hd, hD⟩ := j_bound_pad hψ M
  obtain ⟨K, hK⟩ := JPSS.J_pt (m := m) hk 0 B (σ := σ) (by simpa using hσ) hM
  have hI : Integrable (fun w : Fin m → ℝ => K * ∏ j, (1 + w j ^ 2)⁻¹) := by
    refine Integrable.const_mul ?_ K
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
  have hcont := ((continuous_jpair hψ.whitOK hφ).comp (continuous_iwPt m)).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (((continuous_const (y := σ)).mul (continuous_sumY m)).sub ((continuous_rhoB m).comp continuous_fst))))
  refine ((hI.comp_fst (haarK m)).const_mul (D * C)).mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  simp only [jpair, norm_mul, Complex.norm_conj, Complex.norm_exp, Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (hD p) (hb p) (norm_nonneg _) (div_nonneg hd (JPSS.decW_pos _ _ _).le))
    (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK p.1) (mul_nonneg hd hc))
  rw [pow_zero, one_mul]
  exact le_of_eq (by ring)

theorem j_diff (hk : 0 < k) {ψ : AdelicGL (m + k) → ℂ} {φ : AdelicGL m → ℂ}
    (hψ : BoundedCuspWords ψ) (hφ : WhitOK φ) {B : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ p : (Fin m → ℝ) × Ksub m, ‖whit φ (iwPt p, 1)‖ ≤ C * realHeight (expDiag p.1) ^ B)
    {s : ℂ} (hs : (B : ℝ) * m + m < s.re) :
    DifferentiableAt ℂ (iwInt m (jpair m k ψ φ)) s := by
  have hint : ∀ σ : ℝ, (B : ℝ) * m + m < σ → σ < s.re + 1 → Integrable
      (fun p => ‖iwW m (jpair m k ψ φ) p‖ * Real.exp (σ * ∑ i, p.1 i)) (iwMeas m) := by
    intro σ hσ _
    refine (j_integrable hk hψ hφ hc hb σ hσ.le).norm.congr (Eventually.of_forall fun p => ?_)
    simp only [iwW, norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.neg_re,
      mul_assoc, ← Real.exp_add]
    ring_nf
  have he : iwInt m (jpair m k ψ φ) =
      fun s => ∫ p, iwW m (jpair m k ψ φ) p *
        Complex.exp (s * (∑ i, p.1 i : ℝ)) ∂iwMeas m :=
    funext (iwInt_eq _ _)
  rw [he]
  exact (hasDerivAt_laplace (continuous_iwW (continuous_jpair hψ.whitOK hφ)).aestronglyMeasurable
    (continuous_sumY m).measurable hint hs (by linarith)).differentiableAt

theorem j_det_iw (p : (Fin m → ℝ) × Ksub m) (l : ℕ) :
    (((iwPt p).val.det : ℂ) ^ (2 * l)) =
      Complex.exp (((2 * l : ℕ) : ℂ) * (∑ i, p.1 i : ℝ)) := by
  have he : |(iwPt p).val.det| = Real.exp (∑ i, p.1 i) := by
    rw [iwPt, Units.val_mul, Matrix.det_mul, abs_mul, JPSS.abs_det_Ksub p.2.property,
      mul_one, JPSS.coe_expDiag, Matrix.det_diagonal, Real.exp_sum]
    exact abs_of_pos (prod_pos fun _ _ => Real.exp_pos _)
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, ← he, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, pow_mul, pow_mul, sq_abs]

end Selberg.Automorphic.RS
