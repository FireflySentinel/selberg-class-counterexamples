module

public import SelbergOrthogonality.Automorphic.Measure.Iwasawa
public import SelbergOrthogonality.Automorphic.Arch.JPSSEntire

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

def blkHom (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ →* Matrix (Fin (m + k)) (Fin (m + k)) ℝ where
  toFun A := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 1)
  map_one' := by simp
  map_mul' A B := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

def blkGL (m k : ℕ) : GL (Fin m) ℝ →* GL (Fin (m + k)) ℝ := Units.map (blkHom m k)

theorem isUnit_expDiagM {m : ℕ} (y : Fin m → ℝ) :
    IsUnit (Matrix.diagonal fun i => Real.exp (y i)) := by
  rw [isUnit_iff_isUnit_det, det_diagonal]
  exact (Finset.prod_pos fun i _ => Real.exp_pos (y i)).ne'.isUnit

def expDiag {m : ℕ} (y : Fin m → ℝ) : GL (Fin m) ℝ := (isUnit_expDiagM y).unit

def rhoB {m : ℕ} (y : Fin m → ℝ) : ℝ := ∑ i, ∑ j, if i < j then y i - y j else 0

def iwMeas (m : ℕ) : Measure ((Fin m → ℝ) × Ksub m) := (volume : Measure (Fin m → ℝ)).prod (haarK m)

def iwPt {m : ℕ} (p : (Fin m → ℝ) × Ksub m) : GL (Fin m) ℝ := expDiag p.1 * (p.2 : GL (Fin m) ℝ)

def jpssArch (m k : ℕ) (s : ℂ) (W : GL (Fin (m + k)) ℝ → ℂ) (W' : GL (Fin m) ℝ → ℂ) : ℂ :=
  ∫ p, W (blkGL m k (iwPt p)) * W' (iwPt p) *
    Complex.exp ((s - (k : ℂ) / 2) * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ)) ∂iwMeas m

theorem continuous_blkHom (m k : ℕ) : Continuous (blkHom m k) := by
  change Continuous fun A : Matrix (Fin m) (Fin m) ℝ =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 1)
  exact (continuous_id.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_reindex _ _

theorem continuous_blkGL (m k : ℕ) : Continuous (blkGL m k) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_blkHom m k).comp Units.continuous_val
  · have : (fun g : GL (Fin m) ℝ => ((blkGL m k g)⁻¹ : GL (Fin (m + k)) ℝ).val) =
        fun g => blkHom m k ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) := by
      funext g; rw [← map_inv]; rfl
    rw [this]
    exact (continuous_blkHom m k).comp (Units.continuous_val.comp continuous_inv)

theorem expDiag_mul_neg {m : ℕ} (y : Fin m → ℝ) : expDiag y * expDiag (-y) = 1 := by
  ext i j
  simp only [expDiag, Units.val_mul, IsUnit.unit_spec, diagonal_mul_diagonal, Pi.neg_apply,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, Units.val_one]
  rfl

theorem continuous_expDiag (m : ℕ) : Continuous (expDiag (m := m)) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · change Continuous fun y : Fin m → ℝ => Matrix.diagonal fun i => Real.exp (y i)
    exact Continuous.matrix_diagonal (continuous_pi fun i => (continuous_apply i).rexp)
  · have : (fun y : Fin m → ℝ => ((expDiag y)⁻¹ : GL (Fin m) ℝ).val) =
        fun y => Matrix.diagonal fun i => Real.exp (-y i) := by
      funext y
      rw [inv_eq_of_mul_eq_one_right (expDiag_mul_neg y)]
      rfl
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun i => (continuous_apply i).neg.rexp)

theorem continuous_iwPt (m : ℕ) : Continuous (iwPt (m := m)) :=
  ((continuous_expDiag m).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

theorem continuous_rhoB (m : ℕ) : Continuous (rhoB (m := m)) := by
  unfold rhoB
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact (continuous_apply i).sub (continuous_apply j)
  · exact continuous_const

theorem continuous_sumY (m : ℕ) : Continuous fun p : (Fin m → ℝ) × Ksub m => (∑ i, p.1 i : ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst

def iwInt (m : ℕ) (F : GL (Fin m) ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ p, F (iwPt p) * Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ)) ∂iwMeas m

def iwW (m : ℕ) (F : GL (Fin m) ℝ → ℂ) (p : (Fin m → ℝ) × Ksub m) : ℂ :=
  F (iwPt p) * Complex.exp (-(rhoB p.1 : ℝ))

theorem iwInt_eq (m : ℕ) (F : GL (Fin m) ℝ → ℂ) (s : ℂ) :
    iwInt m F s = ∫ p, iwW m F p * Complex.exp (s * (∑ i, p.1 i : ℝ)) ∂iwMeas m := by
  unfold iwInt iwW
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [mul_assoc, ← Complex.exp_add]
  congr 3
  ring

theorem continuous_iwW {m : ℕ} {F : GL (Fin m) ℝ → ℂ} (hF : Continuous F) :
    Continuous (iwW m F) :=
  (hF.comp (continuous_iwPt m)).mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.comp ((continuous_rhoB m).comp continuous_fst)).neg)

theorem iwW_facts {m : ℕ} {F : GL (Fin m) ℝ → ℂ} (hF : Continuous F) {C : Set (Fin m → ℝ)}
    (hC : IsCompact C) (hz : ∀ p, F (iwPt p) ≠ 0 → p.1 ∈ C) :
    Integrable (iwW m F) (iwMeas m) ∧ HasCompactSupport (iwW m F) ∧
      ∃ L, ∀ p, iwW m F p ≠ 0 → |(∑ i, p.1 i : ℝ)| ≤ L := by
  have hWz : ∀ p, iwW m F p ≠ 0 → p.1 ∈ C := fun p hp =>
    hz p fun h => hp (by simp only [iwW, h, zero_mul])
  have hcs : HasCompactSupport (iwW m F) := by
    refine HasCompactSupport.intro (hC.prod isCompact_univ) fun p hp => ?_
    by_contra h
    exact hp ⟨hWz p h, Set.mem_univ _⟩
  obtain ⟨L, hL⟩ := hC.exists_bound_of_continuousOn
    (f := fun y : Fin m → ℝ => ∑ i, y i) (continuous_finsetSum _ fun i _ =>
      continuous_apply i).continuousOn
  refine ⟨?_, hcs, L, fun p hp => ?_⟩
  · unfold iwMeas
    exact (continuous_iwW hF).integrable_of_hasCompactSupport hcs
  · have := hL p.1 (hWz p hp)
    rwa [Real.norm_eq_abs] at this

theorem iwInt_entire {m : ℕ} {F : GL (Fin m) ℝ → ℂ} (hF : Continuous F) {C : Set (Fin m → ℝ)}
    (hC : IsCompact C) (hz : ∀ p, F (iwPt p) ≠ 0 → p.1 ∈ C) : Differentiable ℂ (iwInt m F) := by
  obtain ⟨hint, -, L, hb⟩ := iwW_facts hF hC hz
  rw [show iwInt m F = _ from funext (iwInt_eq m F)]
  exact differentiable_expIntegral (μ := iwMeas m) hint (continuous_sumY m).measurable hb

theorem iwInt_re_pos {m : ℕ} {F : GL (Fin m) ℝ → ℂ} (hF : Continuous F)
    (hre : ∀ p, 0 ≤ (F (iwPt p)).re) {C : Set (Fin m → ℝ)} (hC : IsCompact C)
    (hz : ∀ p, F (iwPt p) ≠ 0 → p.1 ∈ C) {p₀ : (Fin m → ℝ) × Ksub m}
    (hp₀ : 0 < (F (iwPt p₀)).re) (t : ℝ) : 0 < (iwInt m F t).re := by
  obtain ⟨hint, hcs, L, hb⟩ := iwW_facts hF hC hz
  have hre' : ∀ p, (iwW m F p).re = (F (iwPt p)).re * Real.exp (-rhoB p.1) := fun p => by
    have : Complex.exp (-(rhoB p.1 : ℝ)) = ((Real.exp (-rhoB p.1) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [iwW, this, Complex.re_mul_ofReal]
  have hre0 : ∀ p, 0 ≤ (iwW m F p).re := fun p => by
    rw [hre']; exact mul_nonneg (hre p) (Real.exp_pos _).le
  have hpos : 0 < ∫ p, (iwW m F p).re ∂iwMeas m := by
    unfold iwMeas
    refine (Complex.continuous_re.comp (continuous_iwW hF)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      ?_ hre0 (x := p₀) ?_
    · exact hcs.comp_left Complex.zero_re
    · rw [hre']; exact (mul_pos hp₀ (Real.exp_pos _)).ne'
  rw [iwInt_eq]
  exact expIntegral_re_pos (μ := iwMeas m) hint hre0 hpos (continuous_sumY m).measurable hb t

theorem jpssArch_eq_iwInt (m k : ℕ) (s : ℂ) (W : GL (Fin (m + k)) ℝ → ℂ)
    (W' : GL (Fin m) ℝ → ℂ) :
    jpssArch m k s W W' = iwInt m (fun g => W (blkGL m k g) * W' g) (s - (k : ℂ) / 2) := rfl

def UnipU {m : ℕ} (u : GL (Fin m) ℝ) : Prop :=
  (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧ ∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1

theorem exists_iw_ne {m : ℕ} {W' : GL (Fin m) ℝ → ℂ}
    (hWh : ∀ u g : GL (Fin m) ℝ, UnipU u → ‖W' (u * g)‖ = ‖W' g‖) {g : GL (Fin m) ℝ}
    (hg : W' g ≠ 0) : ∃ (y : Fin m → ℝ) (κ : Ksub m), W' (expDiag y * κ) ≠ 0 := by
  obtain ⟨b, hb, κ, hκ, rfl⟩ := exists_iwasawa g
  set y : Fin m → ℝ := fun i => Real.log ((b : Mat m) i i)
  have hinv : (((expDiag y)⁻¹ : GL (Fin m) ℝ) : Mat m) = Matrix.diagonal fun i => Real.exp (-y i) := by
    rw [inv_eq_of_mul_eq_one_right (expDiag_mul_neg y)]
    rfl
  set u : GL (Fin m) ℝ := b * (expDiag y)⁻¹
  have hu : UnipU u := by
    have hd : ((((expDiag y)⁻¹ : GL (Fin m) ℝ)) : Mat m).IsUpperTriangular := by
      rw [hinv]; exact blockTriangular_diagonal _
    refine ⟨?_, fun i => ?_⟩
    · simp only [u, Units.val_mul]
      exact hb.1.mul hd
    · simp only [u, Units.val_mul]
      rw [upper_mul_diag hb.1 hd, hinv, diagonal_apply_eq, Real.exp_neg, Real.exp_log (hb.2 i)]
      exact mul_inv_cancel₀ (hb.2 i).ne'
  have he : b * κ = u * (expDiag y * (⟨κ, hκ⟩ : Ksub m)) := by
    simp only [u, mul_assoc, inv_mul_cancel_left]
  refine ⟨y, ⟨κ, hκ⟩, fun h => hg ?_⟩
  rw [he, ← norm_eq_zero, hWh u _ hu, norm_eq_zero]
  exact h

end Selberg.Automorphic.Arch
