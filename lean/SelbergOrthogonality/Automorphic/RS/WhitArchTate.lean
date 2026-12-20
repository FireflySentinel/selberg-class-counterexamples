module

public import SelbergOrthogonality.Automorphic.RS.WhitArch
public import SelbergOrthogonality.Automorphic.RS.WhitBound
public import SelbergOrthogonality.Automorphic.Arch.TateCut
public import SelbergOrthogonality.Automorphic.Arch.RSArchTate
public import SelbergOrthogonality.Automorphic.Arch.TatePhi
public import SelbergOrthogonality.Automorphic.RS.Box
public import SelbergOrthogonality.Automorphic.RS.GoodPlace

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Selberg.Automorphic.Arch Selberg.Automorphic.Measure

open scoped ENNReal SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

open Selberg

variable {r : ℕ}

theorem blk1_cc (A : Matrix (Fin r) (Fin r) ℝ) (a b : Fin r) :
    blkHom r 1 A a.castSucc b.castSucc = A a b := blk_cc A a b

theorem blk1_cl (A : Matrix (Fin r) (Fin r) ℝ) (a : Fin r) :
    blkHom r 1 A a.castSucc (Fin.last r) = 0 := blk_cn A a 0

theorem blk1_lc (A : Matrix (Fin r) (Fin r) ℝ) (b : Fin r) :
    blkHom r 1 A (Fin.last r) b.castSucc = 0 := blk_nc A 0 b

theorem blk1_ll (A : Matrix (Fin r) (Fin r) ℝ) :
    blkHom r 1 A (Fin.last r) (Fin.last r) = 1 := by
  rw [show Fin.last r = Fin.natAdd r (0 : Fin 1) from rfl, blk_nn, one_apply_eq]

theorem val_tauG_zero {z : ℝ} (hz : z ≠ 0) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) :
    ((tauG z y h 0 : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      z • ((Arch.blkGL r 1 h * uBar y : GL (Fin (r + 1)) ℝ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
  have hb : ((Arch.blkGL r 1 h : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      blkHom r 1 (h : Matrix (Fin r) (Fin r) ℝ) := rfl
  have hu : ((uBar y : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      1 + uBarN y := rfl
  rw [val_tauG, nz_of_ne hz]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Units.val_mul, hb, hu, mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    simp only [blk1_lc, blk1_ll, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
    induction j using Fin.lastCases with
    | last => simp [tMat_ll, uBarN]
    | cast b => simp [tMat_lc, uBarN, Matrix.one_apply_ne (Fin.castSucc_lt_last b).ne']
  | cast a =>
    simp only [blk1_cl, zero_mul, add_zero, blk1_cc]
    induction j using Fin.lastCases with
    | last => simp [tMat_cl, uBarN]
    | cast b =>
      rw [tMat_cc]
      simp [uBarN, Matrix.one_apply, ev]

theorem lastRowE_tauG {z : ℝ} (hz : z ≠ 0) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    lastRowE (tauG z y h c) = WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j := by
  unfold lastRowE
  congr 1
  funext j
  rw [val_tauG, nz_of_ne hz]
  induction j using Fin.lastCases with
  | last => rw [tMat_ll, Fin.snoc_last, mul_one]
  | cast b => rw [tMat_lc, Fin.snoc_castSucc]

theorem iwInt_const_mul (m : ℕ) (a : ℂ) (f : GL (Fin m) ℝ → ℂ) (t : ℂ) :
    iwInt m (fun h => a * f h) t = a * iwInt m f t := by
  unfold iwInt
  rw [← integral_const_mul]
  simp only [mul_assoc]

theorem rsArch_tate {ε : ℂ} (hε : starRingEnd ℂ ε = -ε) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hWc : Continuous W) (hW'c : Continuous W') (hW : Whit ε W) (hW' : Whit ε W')
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦc : Continuous Φ) {χ : ℝ → ℂ}
    {φ₀ : ℝ → ℝ} {η : (Fin r → ℝ) → ℝ}
    (hcen : ∀ z : ℝ, φ₀ z ≠ 0 → ∀ g g' : GL (Fin (r + 1)) ℝ,
      (g' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = z • (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →
        W g' * starRingEnd ℂ (W' g') = χ z * (W g * starRingEnd ℂ (W' g)))
    (hΦ : ∀ z : ℝ, z ≠ 0 → ∀ y : Fin r → ℝ,
      Φ (WithLp.toLp 2 fun j => z * Fin.snoc (α := fun _ => ℝ) y 1 j) = φ₀ z * η y)
    (s : ℂ)
    (hint : Integrable (fun p => W (iwPt p) * starRingEnd ℂ (W' (iwPt p)) *
      Φ (lastRowE (iwPt p)) * Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ)))
      (iwMeas (r + 1))) :
    ((iwC (haarB (r + 1)) : ℝ) : ℂ) * rsArch r s W W' Φ =
      ((iwC (haarB r) : ℝ) : ℂ) * rsTate χ φ₀ η W W' s := by
  have hL : Continuous fun g : GL (Fin (r + 1)) ℝ => lastRowE g :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (r + 1) => ℝ)).comp
      (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last r) j)
  have hFc : Continuous fun g : GL (Fin (r + 1)) ℝ =>
      W g * starRingEnd ℂ (W' g) * Φ (lastRowE g) :=
    (hWc.mul (Complex.continuous_conj.comp hW'c)).mul (hΦc.comp hL)
  rw [rsArch_eq_iwInt, iwInt_tate hFc (fun u g hu => rsF_unipU hε hW hW' Φ u g hu) s hint,
    rsTate, tate, etaInt]
  congr 1
  rw [← integral_prod_mul (μ := volume) (ν := volume)
    (fun z : ℝ => (φ₀ z : ℂ) * χ z * ((|z| : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) * s) / ((|z| : ℝ) : ℂ))
    (fun y => (η y : ℂ) * Arch.rsF s W W' (uBar y)), ← Measure.volume_eq_prod]
  refine integral_congr_ae (ae_fst_ne_zero.mono fun zy hz => ?_)
  obtain ⟨z, y⟩ := zy
  dsimp only at hz ⊢
  have hF0 : ∀ h : GL (Fin r) ℝ, W (tauG z y h 0) * starRingEnd ℂ (W' (tauG z y h 0)) *
      Φ (lastRowE (tauG z y h 0)) = (χ z * ((φ₀ z : ℂ) * (η y : ℂ))) *
        (W (Arch.blkGL r 1 h * uBar y) * starRingEnd ℂ (W' (Arch.blkGL r 1 h * uBar y))) :=
    fun h => by
      by_cases h0 : φ₀ z = 0
      · rw [lastRowE_tauG hz, hΦ z hz y, h0]
        simp
      · rw [hcen z h0 _ _ (val_tauG_zero hz y h), lastRowE_tauG hz, hΦ z hz y]
        ring
  simp only [hF0]
  rw [iwInt_const_mul, Arch.rsF]
  have hz' : ((|z| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hz)
  have hcp : ((|z| : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) * s) =
      Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero hz', ← Complex.ofReal_log (abs_nonneg z)]
    congr 1
    push_cast
    ring
  rw [hcp, Complex.ofReal_inv]
  field_simp

theorem lastRowE_eq_vecMul (g : GL (Fin (r + 1)) ℝ) :
    WithLp.toLp 2 (Matrix.vecMul (Eisenstein.ratToR (eLast (r + 1)))
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) = lastRowE g := by
  unfold lastRowE
  congr 1
  funext j
  simp only [Matrix.vecMul, dotProduct, Eisenstein.ratToR, eLast]
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ r := fun e => hi (Fin.ext (by simp; omega))
    simp [hne]
  · simp

theorem normPhi_eq {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ0 : ∀ x, 0 ≤ Φ x)
    (g : GL (Fin (r + 1)) ℝ) :
    (‖Φ (WithLp.toLp 2 (Matrix.vecMul (Eisenstein.ratToR (eLast (r + 1)))
      (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)))‖ : ℂ) = Φ (lastRowE g) := by
  rw [lastRowE_eq_vecMul, Complex.norm_of_nonneg' (hΦ0 _)]

theorem iwInt_norm_eq_rsArch (W W' : GL (Fin (r + 1)) ℝ → ℂ)
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hΦ0 : ∀ x, 0 ≤ Φ x) (s : ℂ) :
    iwInt (r + 1) (fun y => W y * starRingEnd ℂ (W' y) *
      (‖Φ (WithLp.toLp 2 (Matrix.vecMul (Eisenstein.ratToR (eLast (r + 1)))
        (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)))‖ : ℂ)) s = rsArch r s W W' Φ := by
  simp only [normPhi_eq hΦ0]
  rfl

theorem continuousOn_absCpow (c : ℂ) :
    ContinuousOn (fun z : ℝ => ((|z| : ℝ) : ℂ) ^ c) {z | z ≠ 0} :=
  (Complex.continuous_ofReal.comp continuous_abs).continuousOn.cpow_const fun _ hz =>
    Complex.ofReal_mem_slitPlane.mpr (abs_pos.mpr hz)

theorem whit_pair_central {φ φ' : AdelicGL (r + 1) → ℂ} {τ τ' : ℝ} (hτ : UnitCentral τ φ)
    (hτ' : UnitCentral τ' φ') (h h' : GL (Fin (r + 1)) FiniteAdeles) (z : ℝ) (hz : 0 < z)
    (g g' : GL (Fin (r + 1)) ℝ)
    (e : (g' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = z • (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) :
    whit φ (g', h) * starRingEnd ℂ (whit φ' (g', h')) =
      ((|z| : ℝ) : ℂ) ^ (((τ - τ' : ℝ) : ℂ) * Complex.I) *
        (whit φ (g, h) * starRingEnd ℂ (whit φ' (g, h'))) := by
  have hg : g' = Measure.scal z g := Units.ext (by rw [Measure.val_scal hz.ne', e])
  subst hg
  have h0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have e1 : whit φ (Measure.scal z g, h) = (z : ℂ) ^ ((τ : ℂ) * Complex.I) * whit φ (g, h) :=
    whit_scal (fun y k => hτ z hz (y, k)) (g, h)
  have e2 : whit φ' (Measure.scal z g, h') = (z : ℂ) ^ ((τ' : ℂ) * Complex.I) * whit φ' (g, h') :=
    whit_scal (fun y k => hτ' z hz (y, k)) (g, h')
  rw [abs_of_pos hz, e1, e2, map_mul, conj_cpow_I hz]
  have e3 : (((τ - τ' : ℝ) : ℂ) * Complex.I) =
      (τ : ℂ) * Complex.I + ((-τ' : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e3, Complex.cpow_add _ _ h0]
  ring

theorem eq_divC_mul {a b c x : ℂ} (ha : a ≠ 0) (h : a * x = b * c) : x = b / a * c := by
  rw [div_mul_eq_mul_div, eq_div_iff ha]
  linear_combination h

theorem iwInt_psiW {φ φ' : AdelicGL (r + 1) → ℂ} (Φ : 𝓢(EuclideanSpace ℝ (Fin (r + 1)), ℂ))
    (Φf : Eisenstein.FinSB (r + 1)) (h : GL (Fin (r + 1)) FiniteAdeles) (s : ℂ) :
    iwInt (r + 1) (fun y => psiW φ φ' Φ Φf (y, h)) s =
      (‖Eisenstein.finPart Φf h (eLast (r + 1))‖ : ℂ) * iwInt (r + 1) (fun y => whit φ (y, h) *
        starRingEnd ℂ (whit φ' (y, h)) * (‖Φ (WithLp.toLp 2 (Matrix.vecMul
          (Eisenstein.ratToR (eLast (r + 1))) (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)))‖ : ℂ)) s := by
  rw [← iwInt_const_mul]
  congr 1
  funext y
  simp only [psiW, norm_term_eq, one_smul, Complex.ofReal_mul]
  ring

end Selberg.Automorphic.RS
