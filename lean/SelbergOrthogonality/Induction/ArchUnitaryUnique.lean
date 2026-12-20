module

public import SelbergOrthogonality.Induction.ArchBruhat
public import SelbergOrthogonality.Induction.ArchKFinite
public import SelbergOrthogonality.Induction.ArchIwasawa
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
open Selberg.Automorphic.Arch
open Selberg.Automorphic.Measure hiding tri
open Selberg.Induction.ArchModel
open Selberg.Induction.ArchKFinite
open Selberg.Induction.ArchBruhat

namespace Selberg.Induction.ArchUnitaryUnique

variable {n : ℕ}

section ParamDual

theorem borelCharFiberRep_act (s : Fin n → ℝ) (e : Fin n → ℕ)
    (p : Psub (borelBlk n)) (z : ℂ) :
    (borelCharFiberRep s e).act p z = borelChar s e p * z :=
  rfl

theorem borelChar_of_mem_Bsub (s : Fin n → ℝ) (e : Fin n → ℕ)
    {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    borelChar s e ⟨b, Bsub_le_Psub (monotone_borelBlk n) hb⟩ =
      ∏ i : Fin n, (((b : Matrix (Fin n) (Fin n) ℝ) i i ^ (s i) : ℝ) : ℂ) := by
  change (∏ i : Fin n, ((|(b : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s i) : ℝ) : ℂ) *
      realSgn ((b : Matrix (Fin n) (Fin n) ℝ) i i) ^ (e i)) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < (b : Matrix (Fin n) (Fin n) ℝ) i i := hb.2 i
  have hsgn : realSgn ((b : Matrix (Fin n) (Fin n) ℝ) i i) = 1 := by
    unfold realSgn
    simp [hpos]
  rw [abs_of_pos hpos, hsgn, one_pow, mul_one]

theorem borelChar_mul_star_eq_modCharR_of_sum {s₁ s₂ : Fin n → ℝ}
    (hsum : ∀ i : Fin n, s₂ i + s₁ i = (n : ℝ) - 1 - 2 * (i.val : ℝ))
    (e : Fin n → ℕ) {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    borelChar s₂ e ⟨b, Bsub_le_Psub (monotone_borelBlk n) hb⟩ *
        star (borelChar s₁ e ⟨b, Bsub_le_Psub (monotone_borelBlk n) hb⟩) =
      (modCharR n b : ℂ) := by
  rw [borelChar_of_mem_Bsub s₂ e hb, borelChar_of_mem_Bsub s₁ e hb, Complex.star_def,
    map_prod, ← Finset.prod_mul_distrib]
  unfold modCharR
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add (hb.2 i), hsum i]

def diagSignGL (p : Psub (borelBlk n)) : GL (Fin n) ℝ where
  val := Matrix.diagonal fun i : Fin n => if 0 < (p.1 : Matrix (Fin n) (Fin n) ℝ) i i then (1 : ℝ) else -1
  inv := Matrix.diagonal fun i : Fin n => if 0 < (p.1 : Matrix (Fin n) (Fin n) ℝ) i i then (1 : ℝ) else -1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem diagSignGL_mul_self (p : Psub (borelBlk n)) :
    diagSignGL p * diagSignGL p = 1 := by
  apply Units.ext
  exact (diagSignGL p).val_inv

theorem diagSignGL_mem_Ksub (p : Psub (borelBlk n)) :
    diagSignGL p ∈ Ksub n := by
  change ((diagSignGL p : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (diagSignGL p : Matrix (Fin n) (Fin n) ℝ) = 1
  change (Matrix.diagonal _)ᵀ * Matrix.diagonal _ = 1
  rw [Matrix.diagonal_transpose]
  exact (diagSignGL p).val_inv

theorem diagSignGL_mem_Psub (p : Psub (borelBlk n)) :
    diagSignGL p ∈ Psub (borelBlk n) := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  change Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ hne

theorem mul_diagSignGL_mem_Bsub (p : Psub (borelBlk n)) :
    p.1 * diagSignGL p ∈ Bsub n := by
  refine ⟨?_, fun i => ?_⟩
  · exact (Psub (borelBlk n)).mul_mem p.2 (diagSignGL_mem_Psub p)
  · rw [Units.val_mul]
    set d : Fin n → ℝ := fun j => if 0 < (p.1 : Matrix (Fin n) (Fin n) ℝ) j j then 1 else -1
    have hdiag : (diagSignGL p : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := rfl
    rw [hdiag, Matrix.mul_diagonal]
    have hne : (p.1 : Matrix (Fin n) (Fin n) ℝ) i i ≠ 0 := borel_diag_ne_zero p i
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : d i = -1 := by simp [d, not_lt.mpr hlt.le]
      rw [hd]
      linarith
    · have hd : d i = 1 := by simp [d, hgt]
      rw [hd]
      linarith

theorem conj_diagSignGL_Bsub (p : Psub (borelBlk n)) {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    diagSignGL p * b * diagSignGL p ∈ Bsub n := by
  refine ⟨?_, fun i => ?_⟩
  · exact (Psub (borelBlk n)).mul_mem
      ((Psub (borelBlk n)).mul_mem (diagSignGL_mem_Psub p) (Bsub_le_Psub (monotone_borelBlk n) hb))
      (diagSignGL_mem_Psub p)
  · rw [Units.val_mul, Units.val_mul]
    set d : Fin n → ℝ := fun j => if 0 < (p.1 : Matrix (Fin n) (Fin n) ℝ) j j then 1 else -1
    have hdiag : (diagSignGL p : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := rfl
    rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [d]
    split_ifs <;> simpa using hb.2 i

theorem conj_diagSignGL_diag (p : Psub (borelBlk n)) (b : GL (Fin n) ℝ) (i : Fin n) :
    ((diagSignGL p * b * diagSignGL p : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i i =
      (b : Matrix (Fin n) (Fin n) ℝ) i i := by
  rw [Units.val_mul, Units.val_mul]
  set d : Fin n → ℝ := fun j => if 0 < (p.1 : Matrix (Fin n) (Fin n) ℝ) j j then 1 else -1
  have hdiag : (diagSignGL p : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := rfl
  rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [d]
  split_ifs <;> ring

theorem borelChar_diagSignGL_indep (s₁ s₂ : Fin n → ℝ) (e : Fin n → ℕ)
    (p : Psub (borelBlk n)) :
    borelChar s₁ e ⟨diagSignGL p, diagSignGL_mem_Psub p⟩ =
      borelChar s₂ e ⟨diagSignGL p, diagSignGL_mem_Psub p⟩ := by
  change (∏ i : Fin n, ((|(diagSignGL p : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s₁ i) : ℝ) : ℂ) *
      realSgn ((diagSignGL p : Matrix (Fin n) (Fin n) ℝ) i i) ^ (e i)) =
    ∏ i : Fin n, ((|(diagSignGL p : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s₂ i) : ℝ) : ℂ) *
      realSgn ((diagSignGL p : Matrix (Fin n) (Fin n) ℝ) i i) ^ (e i)
  refine Finset.prod_congr rfl fun i _ => ?_
  set d : Fin n → ℝ := fun j => if 0 < (p.1 : Matrix (Fin n) (Fin n) ℝ) j j then 1 else -1
  have hdiag : (diagSignGL p : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := rfl
  rw [hdiag, Matrix.diagonal_apply_eq]
  have habs : |d i| = 1 := by
    dsimp only [d]
    split_ifs <;> norm_num
  rw [habs, Real.one_rpow, Real.one_rpow]

def swapParamFun (s₂ : Fin n → ℝ) (e : Fin n → ℕ) (f : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℂ :=
  borelChar s₂ e ⟨tri g, Bsub_le_Psub (monotone_borelBlk n) (tri_mem g)⟩ * f (ort g)

theorem swapParamFun_apply_K (s₂ : Fin n → ℝ) (e : Fin n → ℕ) (f : GL (Fin n) ℝ → ℂ) (k : Ksub n) :
    swapParamFun s₂ e f k.1 = f k.1 := by
  unfold swapParamFun
  have hsp := split_eq (Bsub n).one_mem k.2 (one_mul k.1).symm
  have h1 : (⟨tri k.1, Bsub_le_Psub (monotone_borelBlk n) (tri_mem k.1)⟩ : Psub (borelBlk n)) = 1 :=
    Subtype.ext hsp.1
  rw [h1, hsp.2, map_one, one_mul]

theorem smoothVec_swapParamFun (s₂ : Fin n → ℝ) (e : Fin n → ℕ)
    {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f) :
    SmoothVec (swapParamFun s₂ e f) := by
  have hchi : ContDiffOn ℝ ∞ (fun M : Automorphic.Arch.Mat n =>
      ∏ i : Fin n, (((tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i i ^ (s₂ i) : ℝ) : ℂ)) (unitSet n) := by
    refine contDiffOn_prod fun i _ => ?_
    have hpos : ∀ M ∈ unitSet n, (tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i i ≠ 0 := fun M _ =>
      ((tri_mem (asGL M)).2 i).ne'
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((iw_smooth i).1.rpow_const_of_ne hpos)
  have hort : ContDiffOn ℝ ∞ (fun M : Automorphic.Arch.Mat n =>
      toMat ((ort (asGL M) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (unitSet n) := by
    rw [contDiffOn_pi]
    intro i
    rw [contDiffOn_pi]
    intro j
    exact (iw_smooth i).2 j
  have hcomp : ContDiffOn ℝ ∞ (fun M : Automorphic.Arch.Mat n =>
      extVec f (toMat ((ort (asGL M) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) (unitSet n) :=
    hf.comp hort fun M _ => toMat_mem (ort (asGL M))
  refine (hchi.mul hcomp).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  have has : asGL M = hM'.unit := by simp [asGL, hM']
  change extVec (swapParamFun s₂ e f) M =
    (∏ i : Fin n, (((tri (asGL M) : Matrix (Fin n) (Fin n) ℝ) i i ^ (s₂ i) : ℝ) : ℂ)) *
      extVec f (toMat ((ort (asGL M) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
  rw [extVec_toMat f (ort (asGL M)), has]
  simp only [extVec, hM', ↓reduceDIte, swapParamFun,
    borelChar_of_mem_Bsub s₂ e (tri_mem hM'.unit)]

def swapParam (s₁ s₂ : Fin n → ℝ) (e : Fin n → ℕ) :
    IndSmooth (borelBlk n) (borelCharFiberRep s₁ e) →ₗ[ℂ]
      IndSmooth (borelBlk n) (borelCharFiberRep s₂ e) where
  toFun f :=
    ⟨swapParamFun s₂ e f.1,
     smoothVec_swapParamFun s₂ e f.2.1,
     fun p g => by
       set s := diagSignGL p
       have hsK : s ∈ Ksub n := diagSignGL_mem_Ksub p
       have hsP : s ∈ Psub (borelBlk n) := diagSignGL_mem_Psub p
       set bp := p.1 * s
       have hbpB : bp ∈ Bsub n := mul_diagSignGL_mem_Bsub p
       set bconj := s * tri g * s
       have hbconjB : bconj ∈ Bsub n := conj_diagSignGL_Bsub p (tri_mem g)
       set bnew := bp * bconj
       have hbnewB : bnew ∈ Bsub n := (Bsub n).mul_mem hbpB hbconjB
       set knew := s * ort g
       have hknewK : knew ∈ Ksub n := (Ksub n).mul_mem hsK (ort_mem g)
       have hdecomp : p.1 * g = bnew * knew := by
         calc p.1 * g = p.1 * (tri g * ort g) := by rw [← split_real g]
           _ = (p.1 * 1) * (tri g * (1 * ort g)) := by simp
           _ = (p.1 * (s * s)) * (tri g * ((s * s) * ort g)) := by rw [diagSignGL_mul_self p]
           _ = (p.1 * s) * (s * tri g * s) * (s * ort g) := by group
       have hsp := split_eq hbnewB hknewK hdecomp
       have hchi_conj : borelChar s₂ e ⟨bconj, Bsub_le_Psub (monotone_borelBlk n) hbconjB⟩ =
           borelChar s₂ e ⟨tri g, Bsub_le_Psub (monotone_borelBlk n) (tri_mem g)⟩ := by
         change (∏ i : Fin n, ((|(bconj : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s₂ i) : ℝ) : ℂ) *
             realSgn ((bconj : Matrix (Fin n) (Fin n) ℝ) i i) ^ (e i)) =
           ∏ i : Fin n, ((|(tri g : Matrix (Fin n) (Fin n) ℝ) i i| ^ (s₂ i) : ℝ) : ℂ) *
             realSgn ((tri g : Matrix (Fin n) (Fin n) ℝ) i i) ^ (e i)
         refine Finset.prod_congr rfl fun i _ => ?_
         have hdiag : (bconj : Matrix (Fin n) (Fin n) ℝ) i i = (tri g : Matrix (Fin n) (Fin n) ℝ) i i :=
           conj_diagSignGL_diag p (tri g) i
         simp only [hdiag]
       have hfs : f.1 (s * ort g) =
           borelChar s₁ e ⟨s, hsP⟩ * f.1 (ort g) :=
         f.2.2 ⟨s, hsP⟩ (ort g)
       have hp_eq : (⟨bp, Bsub_le_Psub (monotone_borelBlk n) hbpB⟩ : Psub (borelBlk n)) *
           ⟨s, hsP⟩ = p := by
         apply Subtype.ext
         change (p.1 * s) * s = p.1
         rw [mul_assoc, diagSignGL_mul_self p, mul_one]
       have hbnew_eq : (⟨bnew, Bsub_le_Psub (monotone_borelBlk n) hbnewB⟩ : Psub (borelBlk n)) =
           ⟨bp, Bsub_le_Psub (monotone_borelBlk n) hbpB⟩ *
             ⟨bconj, Bsub_le_Psub (monotone_borelBlk n) hbconjB⟩ :=
         Subtype.ext rfl
       change swapParamFun s₂ e f.1 (p.1 * g) = borelChar s₂ e p * swapParamFun s₂ e f.1 g
       unfold swapParamFun
       simp only [hsp.1, hsp.2]
       change borelChar s₂ e ⟨bnew, Bsub_le_Psub (monotone_borelBlk n) hbnewB⟩ * f.1 (s * ort g) = _
       rw [hbnew_eq, map_mul, hchi_conj, hfs, borelChar_diagSignGL_indep s₁ s₂ e p]
       have hpmul : borelChar s₂ e ⟨bp, Bsub_le_Psub (monotone_borelBlk n) hbpB⟩ *
           borelChar s₂ e ⟨s, hsP⟩ = borelChar s₂ e p := by
         rw [← map_mul, hp_eq]
       calc borelChar s₂ e ⟨bp, Bsub_le_Psub (monotone_borelBlk n) hbpB⟩ *
             borelChar s₂ e ⟨tri g, Bsub_le_Psub (monotone_borelBlk n) (tri_mem g)⟩ *
             (borelChar s₂ e ⟨s, hsP⟩ * f.1 (ort g))
           = (borelChar s₂ e ⟨bp, Bsub_le_Psub (monotone_borelBlk n) hbpB⟩ *
               borelChar s₂ e ⟨s, hsP⟩) *
             (borelChar s₂ e ⟨tri g, Bsub_le_Psub (monotone_borelBlk n) (tri_mem g)⟩ * f.1 (ort g)) := by
             ring
         _ = borelChar s₂ e p *
             (borelChar s₂ e ⟨tri g, Bsub_le_Psub (monotone_borelBlk n) (tri_mem g)⟩ * f.1 (ort g)) := by
             rw [hpmul]⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext g
    simp [swapParamFun, mul_add]
  map_smul' c f := by
    apply Subtype.ext
    funext g
    simp only [RingHom.id_apply, swapParamFun, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem swapParam_apply_K (s₁ s₂ : Fin n → ℝ) (e : Fin n → ℕ)
    (f : IndSmooth (borelBlk n) (borelCharFiberRep s₁ e)) (k : Ksub n) :
    (swapParam s₁ s₂ e f).1 k.1 = f.1 k.1 :=
  swapParamFun_apply_K s₂ e f.1 k

theorem indSmooth_eq_zero_of_restrict_K_eq_zero {σ : SmoothFiberRep (borelBlk n) ℂ}
    {f : IndSmooth (borelBlk n) σ} (hK : ∀ k : Ksub n, f.1 k.1 = 0) :
    f = 0 := by
  apply Subtype.ext
  funext g
  rw [split_real g]
  have h1 := f.2.2 ⟨tri g, Bsub_le_Psub (monotone_borelBlk n) (tri_mem g)⟩ (ort g)
  rw [h1, hK ⟨ort g, ort_mem g⟩, map_zero]
  rfl

theorem integral_mul_star_eq_zero_iff_indSmooth {σ : SmoothFiberRep (borelBlk n) ℂ}
    (f : IndSmooth (borelBlk n) σ) :
    (∫ k : Ksub n, f.1 k.1 * star (f.1 k.1) ∂haarK n = 0) ↔ f = 0 := by
  constructor
  · intro h0
    have hc : Continuous fun k : Ksub n => ‖f.1 k.1‖ ^ 2 :=
      ((f.2.1.continuous.comp continuous_subtype_val).norm).pow 2
    have hre : ∫ k : Ksub n, ‖f.1 k.1‖ ^ 2 ∂haarK n = 0 := by
      have heq : (fun k : Ksub n => f.1 k.1 * star (f.1 k.1)) =
          fun k : Ksub n => ((‖f.1 k.1‖ ^ 2 : ℝ) : ℂ) := by
        funext k
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hofR : ∫ k : Ksub n, ((‖f.1 k.1‖ ^ 2 : ℝ) : ℂ) ∂haarK n =
          ((∫ k : Ksub n, ‖f.1 k.1‖ ^ 2 ∂haarK n : ℝ) : ℂ) := integral_ofReal
      have h0' : ((∫ k : Ksub n, ‖f.1 k.1‖ ^ 2 ∂haarK n : ℝ) : ℂ) = 0 := by
        rw [← hofR, ← heq]
        exact h0
      exact Complex.ofReal_eq_zero.mp h0'
    have hzero : ∀ k : Ksub n, ‖f.1 k.1‖ ^ 2 = 0 := by
      intro k
      by_contra hne
      have hpos : 0 < ‖f.1 k.1‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hint_pos := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haarK n)
        (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) hpos.ne'
      linarith
    exact indSmooth_eq_zero_of_restrict_K_eq_zero fun k =>
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero k))
  · rintro rfl
    simp

def principalPair {s₁ s₂ : Fin n → ℝ} {e : Fin n → ℕ}
    (f : IndSmooth (borelBlk n) (borelCharFiberRep s₁ e))
    (g : IndSmooth (borelBlk n) (borelCharFiberRep s₂ e)) : ℂ :=
  ∫ k : Ksub n, f.1 k.1 * star (g.1 k.1) ∂haarK n

theorem principalPair_integrable {s₁ s₂ : Fin n → ℝ} {e : Fin n → ℕ}
    (f : IndSmooth (borelBlk n) (borelCharFiberRep s₁ e))
    (g : IndSmooth (borelBlk n) (borelCharFiberRep s₂ e)) :
    Integrable (fun k : Ksub n => f.1 k.1 * star (g.1 k.1)) (haarK n) :=
  ((f.2.1.continuous.comp continuous_subtype_val).mul
    (Complex.continuous_conj.comp (g.2.1.continuous.comp continuous_subtype_val))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem principalPair_indRshift {s₁ s₂ : Fin n → ℝ} {e : Fin n → ℕ}
    (hsum : ∀ i : Fin n, s₂ i + s₁ i = (n : ℝ) - 1 - 2 * (i.val : ℝ))
    (u : GL (Fin n) ℝ)
    (f : IndSmooth (borelBlk n) (borelCharFiberRep s₁ e))
    (g : IndSmooth (borelBlk n) (borelCharFiberRep s₂ e)) :
    principalPair (indRshift u f) (indRshift u g) = principalPair f g := by
  have hc : Continuous (fun x : GL (Fin n) ℝ => f.1 x * star (g.1 x)) :=
    f.2.1.continuous.mul (Complex.continuous_conj.comp g.2.1.continuous)
  refine integral_iwasawa_inv hc (fun b hb x => ?_) u
  let p : Psub (borelBlk n) := ⟨b, Bsub_le_Psub (monotone_borelBlk n) hb⟩
  change f.1 (p.1 * x) * star (g.1 (p.1 * x)) =
    (modCharR n b : ℂ) * (f.1 x * star (g.1 x))
  rw [f.2.2 p x, g.2.2 p x, borelCharFiberRep_act, borelCharFiberRep_act, star_mul]
  have hmod : borelChar s₁ e p * star (borelChar s₂ e p) = (modCharR n b : ℂ) :=
    borelChar_mul_star_eq_modCharR_of_sum (fun i => (add_comm _ _).trans (hsum i)) e hb
  rw [← hmod]
  ring

def principalPairRight {s₁ s₂ : Fin n → ℝ} {e : Fin n → ℕ}
    (g : IndSmooth (borelBlk n) (borelCharFiberRep s₂ e)) :
    IndSmooth (borelBlk n) (borelCharFiberRep s₁ e) →ₗ[ℂ] ℂ where
  toFun f := principalPair f g
  map_add' f₁ f₂ := by
    unfold principalPair
    change (∫ k : Ksub n, (f₁.1 k.1 + f₂.1 k.1) * star (g.1 k.1) ∂haarK n) = _
    simp only [add_mul]
    exact integral_add (principalPair_integrable f₁ g) (principalPair_integrable f₂ g)
  map_smul' c f := by
    unfold principalPair
    simpa only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] using
      integral_const_mul c (fun k : Ksub n => f.1 k.1 * star (g.1 k.1))

theorem principalPairRight_swapParam_self {s₁ s₂ : Fin n → ℝ} {e : Fin n → ℕ}
    (f : IndSmooth (borelBlk n) (borelCharFiberRep s₁ e)) :
    principalPair f (swapParam s₁ s₂ e f) = 0 ↔ f = 0 := by
  simpa only [principalPair, swapParam_apply_K] using integral_mul_star_eq_zero_iff_indSmooth f

end ParamDual

section IndSmoothCalculus

private theorem continuousOn_iteratedFDeriv_param_of_prod {U V E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set U} {T : Set V} (hS : IsOpen S) (hT : IsOpen T)
    {F : U × V → E} (hF : ContDiffOn ℝ ∞ F (S ×ˢ T)) (d : ℕ) :
    ContinuousOn (fun p : U × V => iteratedFDeriv ℝ d (fun v => F (p.1, v)) p.2)
      (S ×ˢ T) := by
  intro p₀ hp₀
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hS.prod hT) p₀ hp₀
  let b : ContDiffBump p₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let Fb : U × V → E := fun p => b p • F p
  have hFb : ContDiff ℝ ∞ Fb := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p ∈ Metric.ball p₀ r
    · exact b.contDiff.contDiffAt.smul (hF.contDiffAt ((hS.prod hT).mem_nhds (hsub hp)))
    · have hp' : p ∈ (Metric.closedBall p₀ (r / 2))ᶜ :=
        fun h => hp (Metric.closedBall_subset_ball (by linarith) h)
      have hev : Fb =ᶠ[𝓝 p] fun _ => (0 : E) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp'] with q hq
        have hq' : r / 2 ≤ dist q p₀ := (not_le.mp (show ¬ dist q p₀ ≤ r / 2 from hq)).le
        simp [Fb, b.zero_of_le_dist hq']
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hev : (fun p : U × V => iteratedFDeriv ℝ d (fun v => F (p.1, v)) p.2) =ᶠ[𝓝 p₀]
      fun p : U × V => iteratedFDeriv ℝ d (fun v => Fb (p.1, v)) p.2 := by
    filter_upwards [Metric.ball_mem_nhds p₀ (show 0 < r / 4 by positivity)] with p hp
    have hev' : (fun v => F (p.1, v)) =ᶠ[𝓝 p.2] fun v => Fb (p.1, v) := by
      have hc : Continuous (fun v : V => (p.1, v)) := continuous_const.prodMk continuous_id
      filter_upwards [(Metric.isOpen_ball.preimage hc).mem_nhds hp] with v hv
      simp [Fb, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)]
    exact (hev'.iteratedFDeriv ℝ d).eq_of_nhds
  exact ((continuous_iteratedFDeriv_param hFb d).continuousAt.congr hev.symm).continuousWithinAt

theorem smoothVec_convG {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) :
    SmoothVec (convG f Φ) := by
  let RMat : Ksub n → (Automorphic.Arch.Mat n →L[ℝ] Automorphic.Arch.Mat n) := fun u =>
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      ∑ m : Fin n, (u.1 : Matrix (Fin n) (Fin n) ℝ) m j •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i))
  have hRMat_apply : ∀ (u : Ksub n) (M : Automorphic.Arch.Mat n),
      RMat u M = toMat (Matrix.of M * (u.1 : Matrix (Fin n) (Fin n) ℝ)) := fun u M => by
    funext i j
    simp only [RMat, ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, toMat, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  let Ψ : Automorphic.Arch.Mat n → Ksub n → ℂ := fun M u => Φ u • extVec f (RMat u M)
  have hmem : ∀ (u : Ksub n) {M : Automorphic.Arch.Mat n}, M ∈ unitSet n → RMat u M ∈ unitSet n := by
    intro u M hM
    have hM' : IsUnit (Matrix.of M) := hM
    rw [hRMat_apply]
    exact toMat_mem (hM'.unit * u.1)
  have hΨ_cd : ∀ u : Ksub n, ContDiffOn ℝ ∞ (fun M => Ψ M u) (unitSet n) := fun u =>
    (hf.comp (RMat u).contDiff.contDiffOn fun M hM => hmem u hM).const_smul (Φ u)
  have hB : ParamBound (haarK n) (unitSet n) Ψ := by
    intro m
    let F : Automorphic.Arch.Mat n × Automorphic.Arch.Mat n → ℂ :=
      fun p => extVec f (toMat (Matrix.of p.2 * Matrix.of p.1))
    let U : Set (Automorphic.Arch.Mat n × Automorphic.Arch.Mat n) :=
      unitSet n ×ˢ unitSet n
    have hF : ContDiffOn ℝ ∞ F U := by
      refine hf.comp ?_ (fun p hp => ?_)
      · refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
        change ContDiffOn ℝ ∞ (fun p : Automorphic.Arch.Mat n × Automorphic.Arch.Mat n =>
          ∑ l : Fin n, p.2 i l * p.1 l j) U
        refine ContDiffOn.sum fun l _ => ?_
        have hentry (a b : Fin n) :
            ContDiff ℝ ∞ (fun M : Automorphic.Arch.Mat n => M a b) :=
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) a))).contDiff
        exact (((hentry i l).comp contDiff_snd).mul ((hentry l j).comp contDiff_fst)).contDiffOn
      · obtain ⟨h₁, h₂⟩ := hp
        exact toMat_mem ((show IsUnit (Matrix.of p.2) from h₂).unit *
          (show IsUnit (Matrix.of p.1) from h₁).unit)
    have hder := continuousOn_iteratedFDeriv_param_of_prod isOpen_unitSet isOpen_unitSet hF m
    have hmap : Continuous (fun u : Ksub n =>
        toMat ((u.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :=
      continuous_pi fun i => continuous_pi fun j =>
        (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
    have hcont_pair : ContinuousOn (fun p : Ksub n × Automorphic.Arch.Mat n =>
        iteratedFDeriv ℝ m (fun M => Ψ M p.1) p.2) (Set.univ ×ˢ unitSet n) := by
      have harg := hder.comp (hmap.continuousOn (s := (Set.univ : Set (Ksub n))) |>.prodMap continuousOn_id)
        (fun p hp => ⟨toMat_mem p.1.1, hp.2⟩)
      refine ((hΦ.comp continuous_fst).continuousOn.smul harg).congr (fun p hp => ?_)
      have hsec : (fun M => Ψ M p.1) =
          fun M => Φ p.1 • F (toMat (p.1.1 : Matrix (Fin n) (Fin n) ℝ), M) := by
        funext M
        rw [show Ψ M p.1 = Φ p.1 • extVec f (RMat p.1 M) from rfl, hRMat_apply]
        rfl
      rw [hsec]
      have hsec' : ContDiffAt ℝ m
          (fun M => F (toMat (p.1.1 : Matrix (Fin n) (Fin n) ℝ), M)) p.2 :=
        ((hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun M hM => ⟨toMat_mem p.1.1, hM⟩)).contDiffAt
          (isOpen_unitSet.mem_nhds hp.2)).of_le (by simp)
      exact iteratedFDeriv_const_smul_apply' hsec'
    refine ⟨fun M hM => ?_, fun M₀ hM₀ => ?_⟩
    · exact (hcont_pair.comp_continuous (continuous_id.prodMk continuous_const)
        fun u => ⟨Set.mem_univ u, hM⟩).aestronglyMeasurable
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_unitSet M₀ hM₀
      have hcb : Metric.closedBall M₀ (ε / 2) ⊆ unitSet n :=
        (Metric.closedBall_subset_ball (by linarith)).trans hball
      obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall M₀ (ε / 2))).exists_bound_of_continuousOn
        (hcont_pair.mono fun p hp => ⟨trivial, hcb hp.2⟩)
      refine ⟨ε / 2, by positivity, fun _ => max C 0, integrable_const _,
        Eventually.of_forall fun u M hM => ?_⟩
      exact (hC (u, M) ⟨trivial, Metric.ball_subset_closedBall hM⟩).trans (le_max_left C 0)
  refine (contDiffOn_paramIntegral isOpen_unitSet hΨ_cd hB).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [extVec, hM', ↓reduceDIte, convG]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [Ψ]
  rw [hRMat_apply]
  exact congrArg (Φ u • ·) (extVec_toMat f (hM'.unit * u.1)).symm

def convGInd {σ : SmoothFiberRep (borelBlk n) ℂ} (Φ : Ksub n → ℂ) (hΦ : Continuous Φ) :
    IndSmooth (borelBlk n) σ →ₗ[ℂ] IndSmooth (borelBlk n) σ where
  toFun f :=
    ⟨convG f.1 Φ,
     smoothVec_convG f.2.1 hΦ,
     fun p g => convG_left_equiv f.2.1.continuous hΦ p.1 (σ.act p) (f.2.2 p) g⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext g
    simp only [convG, Submodule.coe_add, Pi.add_apply, smul_add]
    exact integral_add
      ((hΦ.smul (f₁.2.1.continuous.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hΦ.smul (f₂.2.1.continuous.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c f := by
    apply Subtype.ext
    funext g
    simp only [RingHom.id_apply, convG, SetLike.val_smul, Pi.smul_apply, smul_comm _ c]
    exact integral_smul c _

theorem lieRVec_add_mat {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    lieRVec (X + Y) f g = lieRVec X f g + lieRVec Y f g := by
  rw [hf.lieRVec_eq, hf.lieRVec_eq, hf.lieRVec_eq, Matrix.mul_add]
  exact (fderiv ℝ (extVec f) (toMat (g : Matrix (Fin n) (Fin n) ℝ))).map_add _ _

theorem lieRVec_smul_mat {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    lieRVec (c • X) f g = (c : ℂ) * lieRVec X f g := by
  rw [hf.lieRVec_eq, hf.lieRVec_eq, Matrix.mul_smul]
  have hsm : toMat (c • ((g : Matrix (Fin n) (Fin n) ℝ) * X)) =
      c • toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X) := rfl
  rw [hsm, ContinuousLinearMap.map_smul, Complex.real_smul]

theorem lieRVec_add_fun {f₁ f₂ : GL (Fin n) ℝ → ℂ} (hf₁ : SmoothVec f₁) (hf₂ : SmoothVec f₂)
    (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    lieRVec X (f₁ + f₂) g = lieRVec X f₁ g + lieRVec X f₂ g := by
  have h1 := hf₁.hasDerivAt_lieRVec X g
  have h2 := hf₂.hasDerivAt_lieRVec X g
  rw [← hf₁.lieRVec_eq X g] at h1
  rw [← hf₂.lieRVec_eq X g] at h2
  exact (h1.add h2).deriv

theorem lieRVec_smul_fun {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (c : ℂ) (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    lieRVec X (c • f) g = c * lieRVec X f g := by
  have h1 := hf.hasDerivAt_lieRVec X g
  rw [← hf.lieRVec_eq X g] at h1
  exact (h1.const_mul c).deriv

def indLieR {σ : SmoothFiberRep (borelBlk n) ℂ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IndSmooth (borelBlk n) σ →ₗ[ℂ] IndSmooth (borelBlk n) σ where
  toFun f :=
    ⟨lieRVec X f.1,
     f.2.1.lieRVec_smooth X,
     fun p g => by
       have hd := f.2.1.hasDerivAt_lieRVec X g
       rw [← f.2.1.lieRVec_eq X g] at hd
       have hcomp := ((σ.act p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
       have heq : (fun t : ℝ => f.1 (p.1 * g * expGL (t • X))) =
           ((σ.act p).restrictScalars ℝ) ∘ fun t : ℝ => f.1 (g * expGL (t • X)) := by
         funext t
         rw [mul_assoc, f.2.2 p]
         rfl
       change deriv (fun t : ℝ => f.1 (p.1 * g * expGL (t • X))) 0 = σ.act p (lieRVec X f.1 g)
       rw [heq]
       exact hcomp.deriv⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext g
    exact lieRVec_add_fun f₁.2.1 f₂.2.1 X g
  map_smul' c f := by
    apply Subtype.ext
    funext g
    exact lieRVec_smul_fun f.2.1 c X g

def indLieRWord {σ : SmoothFiberRep (borelBlk n) ℂ} :
    List (Matrix (Fin n) (Fin n) ℝ) → IndSmooth (borelBlk n) σ →ₗ[ℂ] IndSmooth (borelBlk n) σ
  | [] => LinearMap.id
  | X :: w => (indLieR X).comp (indLieRWord w)

theorem indLieRWord_val {σ : SmoothFiberRep (borelBlk n) ℂ}
    (w : List (Matrix (Fin n) (Fin n) ℝ)) (f : IndSmooth (borelBlk n) σ) :
    (indLieRWord w f).1 = lieRVecWord w f.1 := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    change lieRVec X (indLieRWord w f).1 = lieRVec X (lieRVecWord w f.1)
    rw [ih]

theorem expGL_conj_eq (g : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    expGL (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
        (g : Matrix (Fin n) (Fin n) ℝ)) =
      g⁻¹ * expGL X * g := by
  apply Units.ext
  change NormedSpace.exp (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
      (g : Matrix (Fin n) (Fin n) ℝ)) =
    ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp X *
      (g : Matrix (Fin n) (Fin n) ℝ)
  exact Matrix.exp_units_conj' g X

theorem expGL_upper_mem_Bsub_and_diag {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsUpperTriangular) :
    expGL A ∈ Bsub n ∧ ∀ i : Fin n,
      (expGL A : Matrix (Fin n) (Fin n) ℝ) i i = Real.exp (A i i) := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have hpow : ∀ m : ℕ, (A ^ m).IsUpperTriangular ∧ ∀ i : Fin n, (A ^ m) i i = (A i i) ^ m := by
    intro m
    induction m with
    | zero => exact ⟨Matrix.blockTriangular_one, fun i => by simp⟩
    | succ m ih =>
      refine ⟨?_, fun i => ?_⟩
      · rw [pow_succ]
        exact ih.1.mul hA
      · rw [pow_succ, upper_mul_diag ih.1 hA i, ih.2 i, pow_succ]
  have hsum := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hexp_eq : (expGL A : Matrix (Fin n) (Fin n) ℝ) =
      ∑' m : ℕ, (m.factorial : ℝ)⁻¹ • A ^ m := by
    change NormedSpace.exp A = _
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hdiag : ∀ i : Fin n, (expGL A : Matrix (Fin n) (Fin n) ℝ) i i = Real.exp (A i i) := by
    intro i
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i i)
    have hL : (expGL A : Matrix (Fin n) (Fin n) ℝ) i i = L (expGL A : Matrix (Fin n) (Fin n) ℝ) :=
      rfl
    rw [hL, hexp_eq, L.map_tsum hsum]
    have hterm : (fun m : ℕ => L ((m.factorial : ℝ)⁻¹ • A ^ m)) =
        fun m : ℕ => (m.factorial : ℝ)⁻¹ • (A i i) ^ m := by
      funext m
      change ((m.factorial : ℝ)⁻¹ • A ^ m) i i = _
      rw [Matrix.smul_apply, (hpow m).2 i]
    rw [hterm, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  refine ⟨⟨?_, fun i => by rw [hdiag i]; exact Real.exp_pos _⟩, hdiag⟩
  intro i j hij
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have hL : (expGL A : Matrix (Fin n) (Fin n) ℝ) i j = L (expGL A : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [hL, hexp_eq, L.map_tsum hsum]
  have hzero : ∀ m : ℕ, L ((m.factorial : ℝ)⁻¹ • A ^ m) = 0 := fun m => by
    change ((m.factorial : ℝ)⁻¹ • A ^ m) i j = 0
    rw [Matrix.smul_apply, (hpow m).1 hij, smul_zero]
  simp only [hzero, tsum_zero]

def bPartMat (Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j < i then 0 else if i = j then Y i i else Y i j + Y j i

def kPartMat (Y : Matrix (Fin n) (Fin n) ℝ) : SkewMat n :=
  ⟨Matrix.of fun i j => if j < i then Y i j else if i = j then 0 else -Y j i, by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 : ¬ j < i := not_lt.mpr hij.le
      have h2 : i ≠ j := hij.ne
      simp [hij, h1, h2]
    · simp
    · have h1 : ¬ i < j := not_lt.mpr hji.le
      have h2 : j ≠ i := hji.ne
      simp [hji, h1, h2]⟩

theorem bPartMat_add_kPartMat (Y : Matrix (Fin n) (Fin n) ℝ) :
    bPartMat Y + (kPartMat Y).1 = Y := by
  ext i j
  simp only [bPartMat, kPartMat, Matrix.add_apply, Matrix.of_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji]
  · simp
  · have h1 : ¬ j < i := not_lt.mpr hij.le
    have h2 : i ≠ j := hij.ne
    simp [h1, h2]

theorem bPartMat_isUpperTriangular (Y : Matrix (Fin n) (Fin n) ℝ) :
    (bPartMat Y).IsUpperTriangular := by
  intro i j hij
  have hlt : j < i := hij
  simp [bPartMat, hlt]

theorem bPartMat_diag (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    bPartMat Y i i = Y i i := by
  simp [bPartMat]

theorem smoothVec_of_contDiff {f : GL (Fin n) ℝ → ℂ}
    (F : Automorphic.Arch.Mat n → ℂ) (hF : ContDiff ℝ ∞ F)
    (heq : ∀ g : GL (Fin n) ℝ, f g = F (toMat (g : Matrix (Fin n) (Fin n) ℝ))) :
    SmoothVec f := by
  refine hF.contDiffOn.congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [extVec, hM', ↓reduceDIte, heq hM'.unit]
  rfl

theorem smoothVec_add {f₁ f₂ : GL (Fin n) ℝ → ℂ} (hf₁ : SmoothVec f₁) (hf₂ : SmoothVec f₂) :
    SmoothVec (f₁ + f₂) := by
  refine (hf₁.add hf₂).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp [extVec, hM']

theorem smoothVec_smul {f : GL (Fin n) ℝ → ℂ} (c : ℂ) (hf : SmoothVec f) :
    SmoothVec (c • f) := by
  refine (hf.const_smul c).congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp [extVec, hM']

theorem isCK_sub {m : ℕ} {f g : Ksub n → ℂ} (hf : IsCK m f) (hg : IsCK m g) :
    IsCK m (f - g) := by
  have heq : f - g = f + (-1 : ℂ) • g := by
    funext k
    simp [sub_eq_add_neg]
  rw [heq]
  exact isCK_add hf (isCK_smul (-1 : ℂ) hg)

theorem isCK_mul {m : ℕ} {f g : Ksub n → ℂ} (hf : IsCK m f) (hg : IsCK m g) :
    IsCK m (f * g) := by
  induction m generalizing f g with
  | zero => exact hf.mul hg
  | succ m ih =>
    have hhd : ∀ (X : SkewMat n) (k : Ksub n),
        HasDerivAt (fun t : ℝ => (f * g) (k * expK (t • X)))
          (lieK X f k * g k + f k * lieK X g k) 0 := fun X k => by
      have h1 := hf.2.1 X k
      have h2 := hg.2.1 X k
      have hmul : HasDerivAt (fun t : ℝ => f (k * expK (t • X)) * g (k * expK (t • X)))
          (lieK X f k * g (k * expK ((0 : ℝ) • X)) + f (k * expK ((0 : ℝ) • X)) * lieK X g k) 0 :=
        HasDerivAt.mul h1 h2
      have hmul' : HasDerivAt (fun t : ℝ => f (k * expK (t • X)) * g (k * expK (t • X)))
          (lieK X f k * g k + f k * lieK X g k) 0 := by
        simpa only [zero_smul, expK_zero, mul_one] using hmul
      exact hmul'.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hlie : ∀ (X : SkewMat n) (k : Ksub n),
        lieK X (f * g) k = lieK X f k * g k + f k * lieK X g k := fun X k =>
      (hhd X k).deriv
    refine ⟨hf.1.mul hg.1, fun X k => ?_, fun k X Y => ?_, fun k c X => ?_, fun X => ?_⟩
    · rw [hlie X k]
      exact hhd X k
    · simp only [hlie, hf.2.2.1, hg.2.2.1]
      ring
    · simp only [hlie, hf.2.2.2.1, hg.2.2.2.1, Complex.real_smul]
      ring
    · have heq : lieK X (f * g) = lieK X f * g + f * lieK X g := funext fun k => hlie X k
      rw [heq]
      exact isCK_add (ih (hf.2.2.2.2 X) (hg.mono (Nat.le_succ m)))
        (ih (hf.mono (Nat.le_succ m)) (hg.2.2.2.2 X))

theorem lieK_mul_fun {m : ℕ} {f g : Ksub n → ℂ} (hf : IsCK (m + 1) f) (hg : IsCK (m + 1) g)
    (X : SkewMat n) :
    lieK X (f * g) = lieK X f * g + f * lieK X g := by
  funext k
  have h1 := hf.2.1 X k
  have h2 := hg.2.1 X k
  have hmul : HasDerivAt (fun t : ℝ => (f * g) (k * expK (t • X)))
      (lieK X f k * g k + f k * lieK X g k) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => f (k * expK (t • X)) * g (k * expK (t • X)))
        (lieK X f k * g (k * expK ((0 : ℝ) • X)) + f (k * expK ((0 : ℝ) • X)) * lieK X g k) 0 :=
      HasDerivAt.mul h1 h2
    have h0' : HasDerivAt (fun t : ℝ => f (k * expK (t • X)) * g (k * expK (t • X)))
        (lieK X f k * g k + f k * lieK X g k) 0 := by
      simpa only [zero_smul, expK_zero, mul_one] using h0
    exact h0'.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact hmul.deriv

theorem cmNorm_lieK_skewBasis_le {m : ℕ} (p : SkewIdx n) (h : Ksub n → ℂ) :
    cmNorm m (lieK (skewBasis n p) h) ≤ cmNorm (m + 1) h := by
  unfold cmNorm
  calc ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
        ⨆ k : Ksub n, ‖lieKw (basisWord w) (lieK (skewBasis n p) h) k‖
      ≤ ∑ d ∈ Finset.range (m + 1), ∑ w : Fin (d + 1) → SkewIdx n,
        ⨆ k : Ksub n, ‖lieKw (basisWord w) h k‖ := by
          refine Finset.sum_le_sum fun d _ => ?_
          let emb : (Fin d → SkewIdx n) ↪ (Fin (d + 1) → SkewIdx n) :=
            ⟨fun w => Fin.snoc w p, fun w₁ w₂ h => by
              funext i
              have hi := congrFun h i.castSucc
              simpa only [Fin.snoc_castSucc] using hi⟩
          have heq : ∀ w : Fin d → SkewIdx n,
              lieKw (basisWord w) (lieK (skewBasis n p) h) = lieKw (basisWord (emb w)) h := by
            intro w
            have hlist : basisWord (emb w) = basisWord w ++ [skewBasis n p] := by
              unfold basisWord
              rw [List.ofFn_succ_last]
              change (List.ofFn fun i : Fin d => skewBasis n ((Fin.snoc w p : Fin (d + 1) → SkewIdx n) i.castSucc)) ++
                [skewBasis n ((Fin.snoc w p : Fin (d + 1) → SkewIdx n) (Fin.last d))] = _
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [hlist]
            unfold lieKw
            rw [List.foldr_append]
            rfl
          simp_rw [heq]
          rw [← Finset.sum_map Finset.univ emb (fun w => ⨆ k : Ksub n, ‖lieKw (basisWord w) h k‖)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)

    _ ≤ ∑ d ∈ Finset.range (m + 2), ∑ w : Fin d → SkewIdx n,
        ⨆ k : Ksub n, ‖lieKw (basisWord w) h k‖ := by
          conv_rhs => rw [Finset.sum_range_succ']
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
            Real.iSup_nonneg fun _ => norm_nonneg _)

theorem norm_le_cmNorm_zero {h : Ksub n → ℂ} (hh : Continuous h) (k : Ksub n) :
    ‖h k‖ ≤ cmNorm 0 h := by
  unfold cmNorm
  rw [Finset.sum_range_one]
  have heq : ∑ w : Fin 0 → SkewIdx n, ⨆ u : Ksub n, ‖lieKw (basisWord w) h u‖ =
      ⨆ u : Ksub n, ‖h u‖ := by
    rw [Fintype.sum_unique]
    rfl
  rw [heq]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hh.norm.continuousOn
  refine le_ciSup (f := fun u : Ksub n => ‖h u‖) ⟨B, ?_⟩ k
  rintro _ ⟨u, rfl⟩
  have hu := hB u (Set.mem_univ u)
  rwa [Real.norm_of_nonneg (norm_nonneg _)] at hu

theorem exists_lieKw_mul_le :
    ∀ (w : List (SkewMat n)) (g : Ksub n → ℂ), IsCK w.length g →
      ∃ C ≥ 0, ∀ (h : Ksub n → ℂ), IsCK w.length h →
        ∀ k : Ksub n, ‖lieKw w (g * h) k‖ ≤ C * cmNorm w.length h := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro g hg
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.norm.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun h hh k => ?_⟩
    rw [lieKw_nil, Pi.mul_apply, norm_mul]
    have hgk : ‖g k‖ ≤ max B 0 := by
      have := hB k (Set.mem_univ k)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    exact mul_le_mul hgk (norm_le_cmNorm_zero hh.continuous k) (norm_nonneg _) (le_max_right _ _)
  | append_singleton w X ih =>
    intro g hg
    have hlen : (w ++ [X]).length = w.length + 1 := by simp
    rw [hlen] at hg ⊢
    have hXg : IsCK w.length (lieK X g) := hg.2.2.2.2 X
    have hg' : IsCK w.length g := hg.mono (Nat.le_succ _)
    obtain ⟨C₁, hC₁, hb₁⟩ := ih (lieK X g) hXg
    obtain ⟨C₂, hC₂, hb₂⟩ := ih g hg'
    let D : ℝ := ∑ p : SkewIdx n, |X.1 p.1.1 p.1.2|
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨C₁ + C₂ * D, by positivity, fun h hh k => ?_⟩
    have hfold : lieKw (w ++ [X]) (g * h) = lieKw w (lieK X (g * h)) := by
      unfold lieKw
      rw [List.foldr_append]
      rfl
    rw [hfold, lieK_mul_fun hg hh X,
      lieKw_add_fun (isCK_mul hXg (hh.mono (Nat.le_succ _)))
        (isCK_mul hg' (hh.2.2.2.2 X)) le_rfl, Pi.add_apply]
    have h1 : ‖lieKw w (lieK X g * h) k‖ ≤ C₁ * cmNorm (w.length + 1) h :=
      (hb₁ h (hh.mono (Nat.le_succ _)) k).trans
        (mul_le_mul_of_nonneg_left (cmNorm_mono (Nat.le_succ _) h) hC₁)
    have hXh_eq : lieK X h =
        ∑ p : SkewIdx n, ((X.1 p.1.1 p.1.2 : ℝ) : ℂ) • lieK (skewBasis n p) h := by
      funext u
      rw [hh.lieK_expand X u, Finset.sum_apply]
      rfl
    have hcm_Xh : cmNorm w.length (lieK X h) ≤ D * cmNorm (w.length + 1) h := by
      have hterm : ∀ s : Finset (SkewIdx n),
          cmNorm w.length (∑ p ∈ s, ((X.1 p.1.1 p.1.2 : ℝ) : ℂ) • lieK (skewBasis n p) h) ≤
            (∑ p ∈ s, |X.1 p.1.1 p.1.2|) * cmNorm (w.length + 1) h := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [cmNorm_zero]
        | insert p s hp ihs =>
          rw [Finset.sum_insert hp, Finset.sum_insert hp, add_mul]
          have hc1 : IsCK w.length (((X.1 p.1.1 p.1.2 : ℝ) : ℂ) • lieK (skewBasis n p) h) :=
            isCK_smul _ (hh.2.2.2.2 (skewBasis n p))
          have hc2 : IsCK w.length (∑ q ∈ s, ((X.1 q.1.1 q.1.2 : ℝ) : ℂ) • lieK (skewBasis n q) h) :=
            isCK_sum s fun q _ => isCK_smul _ (hh.2.2.2.2 (skewBasis n q))
          refine (cmNorm_add_le hc1 hc2).trans (add_le_add ?_ ihs)
          rw [cmNorm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (cmNorm_lieK_skewBasis_le p h) (abs_nonneg _)
      rw [hXh_eq]
      exact hterm Finset.univ
    have h2 : ‖lieKw w (g * lieK X h) k‖ ≤ (C₂ * D) * cmNorm (w.length + 1) h :=
      (hb₂ (lieK X h) (hh.2.2.2.2 X) k).trans
        ((mul_le_mul_of_nonneg_left hcm_Xh hC₂).trans_eq (mul_assoc _ _ _).symm)
    calc ‖lieKw w (lieK X g * h) k + lieKw w (g * lieK X h) k‖
        ≤ ‖lieKw w (lieK X g * h) k‖ + ‖lieKw w (g * lieK X h) k‖ := norm_add_le _ _
      _ ≤ C₁ * cmNorm (w.length + 1) h + (C₂ * D) * cmNorm (w.length + 1) h := add_le_add h1 h2
      _ = (C₁ + C₂ * D) * cmNorm (w.length + 1) h := (add_mul _ _ _).symm

theorem exists_cmNorm_mul_le {m : ℕ} {g : Ksub n → ℂ} (hg : IsCK m g) :
    ∃ C ≥ 0, ∀ (h : Ksub n → ℂ), IsCK m h → cmNorm m (g * h) ≤ C * cmNorm m h := by
  have h1 : ∀ (d : Fin (m + 1)) (w : Fin d.val → SkewIdx n),
      ∃ C ≥ 0, ∀ (h : Ksub n → ℂ), IsCK m h →
        ∀ k : Ksub n, ‖lieKw (basisWord w) (g * h) k‖ ≤ C * cmNorm m h := by
    intro d w
    have hlen : (basisWord w).length = d.val := by simp [basisWord]
    have hdm : d.val ≤ m := Nat.le_of_lt_succ d.isLt
    obtain ⟨C, hC, hb⟩ := exists_lieKw_mul_le (basisWord w) g (by rw [hlen]; exact hg.mono hdm)
    refine ⟨C, hC, fun h hh k => ?_⟩
    exact (hb h (by rw [hlen]; exact hh.mono hdm) k).trans
      (mul_le_mul_of_nonneg_left (by rw [hlen]; exact cmNorm_mono hdm h) hC)
  choose Cw hCw_nn hCw_bd using h1
  let Ctot : ℝ := ∑ d : Fin (m + 1), ∑ w : Fin d.val → SkewIdx n, Cw d w
  refine ⟨Ctot, Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun w _ => hCw_nn d w, fun h hh => ?_⟩
  unfold cmNorm
  rw [Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ciSup_le fun k => hCw_bd d w h hh k

def indLieRCoeffB (s : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (k : Ksub n) : ℂ :=
  ∑ i : Fin n, ((s i * ((k.1 : Matrix (Fin n) (Fin n) ℝ) * X *
    (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ) i i : ℝ) : ℂ)

def indLieRCoeffK (X : Matrix (Fin n) (Fin n) ℝ) (p : SkewIdx n) (k : Ksub n) : ℂ :=
  (((k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *
    (kPartMat ((k.1 : Matrix (Fin n) (Fin n) ℝ) * X *
      (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ)).1 *
    (k.1 : Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2 : ℂ)

theorem contDiff_mat_entry (a b : Fin n) :
    ContDiff ℝ ∞ (fun M : Automorphic.Arch.Mat n => M a b) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) a)).contDiff

theorem isCK_indLieRCoeffB (s : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    IsCK m (indLieRCoeffB s X) := by
  let F : Automorphic.Arch.Mat n → ℂ := fun M =>
    ∑ i : Fin n, ((s i * ((Matrix.of M * X * (Matrix.of M)ᵀ) i i) : ℝ) : ℂ)
  have hF : ContDiff ℝ ∞ F := by
    refine ContDiff.sum fun i _ => ?_
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)
    have heq : (fun M : Automorphic.Arch.Mat n => (Matrix.of M * X * (Matrix.of M)ᵀ) i i) =
        fun M => ∑ a : Fin n, (∑ b : Fin n, M i b * X b a) * M i a := by
      funext M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [heq]
    refine ContDiff.sum fun a _ => (ContDiff.sum fun b _ => ?_).mul (contDiff_mat_entry i a)
    exact (contDiff_mat_entry i b).mul contDiff_const
  have hsm : SmoothVec (fun g : GL (Fin n) ℝ => F (toMat (g : Matrix (Fin n) (Fin n) ℝ))) :=
    smoothVec_of_contDiff F hF fun _ => rfl
  exact hsm.isCK_restrict m

theorem isCK_indLieRCoeffK (X : Matrix (Fin n) (Fin n) ℝ) (p : SkewIdx n) (m : ℕ) :
    IsCK m (indLieRCoeffK X p) := by
  let F : Automorphic.Arch.Mat n → ℂ := fun M =>
    ((((Matrix.of M)ᵀ * (kPartMat (Matrix.of M * X * (Matrix.of M)ᵀ)).1 * Matrix.of M)
      p.1.1 p.1.2 : ℝ) : ℂ)
  have hmat_entry : ∀ a b : Fin n,
      ContDiff ℝ ∞ (fun M : Automorphic.Arch.Mat n => (Matrix.of M * X * (Matrix.of M)ᵀ) a b) := by
    intro a b
    have heq : (fun M : Automorphic.Arch.Mat n => (Matrix.of M * X * (Matrix.of M)ᵀ) a b) =
        fun M => ∑ l : Fin n, (∑ q : Fin n, M a q * X q l) * M b l := by
      funext M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [heq]
    refine ContDiff.sum fun l _ => (ContDiff.sum fun q _ => ?_).mul (contDiff_mat_entry b l)
    exact (contDiff_mat_entry a q).mul contDiff_const
  have hkpart_entry : ∀ a b : Fin n,
      ContDiff ℝ ∞ (fun M : Automorphic.Arch.Mat n =>
        (kPartMat (Matrix.of M * X * (Matrix.of M)ᵀ)).1 a b) := by
    intro a b
    dsimp only [kPartMat, Matrix.of_apply]
    split_ifs
    · exact hmat_entry a b
    · exact contDiff_const
    · exact (hmat_entry b a).neg
  have hF : ContDiff ℝ ∞ F := by
    unfold F
    refine Complex.ofRealCLM.contDiff.comp ?_
    change ContDiff ℝ ∞ (fun M : Automorphic.Arch.Mat n =>
      ((Matrix.of M)ᵀ * (kPartMat (Matrix.of M * X * (Matrix.of M)ᵀ)).1 * Matrix.of M) p.1.1 p.1.2)
    have heq : (fun M : Automorphic.Arch.Mat n =>
        ((Matrix.of M)ᵀ * (kPartMat (Matrix.of M * X * (Matrix.of M)ᵀ)).1 * Matrix.of M) p.1.1 p.1.2) =
        fun M => ∑ l : Fin n,
          (∑ q : Fin n, M q p.1.1 * (kPartMat (Matrix.of M * X * (Matrix.of M)ᵀ)).1 q l) * M l p.1.2 := by
      funext M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [heq]
    refine ContDiff.sum fun l _ => (ContDiff.sum fun q _ => ?_).mul (contDiff_mat_entry l p.1.2)
    exact (contDiff_mat_entry q p.1.1).mul (hkpart_entry q l)
  have hsm : SmoothVec (fun g : GL (Fin n) ℝ => F (toMat (g : Matrix (Fin n) (Fin n) ℝ))) :=
    smoothVec_of_contDiff F hF fun _ => rfl
  exact hsm.isCK_restrict m

theorem indLieR_restrict_K_formula (s : Fin n → ℝ) (e : Fin n → ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (f : IndSmooth (borelBlk n) (borelCharFiberRep s e)) (k : Ksub n) :
    (indLieR X f).1 k.1 =
      indLieRCoeffB s X k * f.1 k.1 +
        ∑ p : SkewIdx n, indLieRCoeffK X p k * lieK (skewBasis n p) (fun u : Ksub n => f.1 u.1) k := by
  have hk_inv : ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ := ksub_inv_val k
  set Y : Matrix (Fin n) (Fin n) ℝ :=
    (k.1 : Matrix (Fin n) (Fin n) ℝ) * X * ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hX_split : X =
      ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * bPartMat Y *
        (k.1 : Matrix (Fin n) (Fin n) ℝ) +
      (AdK k (kPartMat Y)).1 := by
    have h1 : ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y *
        (k.1 : Matrix (Fin n) (Fin n) ℝ) = X := by
      simp only [Y, ← Matrix.mul_assoc]
      have hmul : ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (k.1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hmul, Matrix.one_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    conv_lhs => rw [← h1, ← bPartMat_add_kPartMat Y, Matrix.mul_add, Matrix.add_mul]
    rfl
  change lieRVec X f.1 k.1 = _
  conv_lhs => rw [hX_split]
  rw [lieRVec_add_mat f.2.1]
  congr 1
  · have hcurve : (fun t : ℝ => f.1 (k.1 * expGL (t • (((k.1⁻¹ : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) * bPartMat Y * (k.1 : Matrix (Fin n) (Fin n) ℝ))))) =
        fun t : ℝ => Complex.exp (indLieRCoeffB s X k * (t : ℂ)) * f.1 k.1 := by
      funext t
      have hsm : t • (((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * bPartMat Y *
          (k.1 : Matrix (Fin n) (Fin n) ℝ)) =
          ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (t • bPartMat Y) *
            (k.1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsm, expGL_conj_eq k.1 (t • bPartMat Y), ← mul_assoc, ← mul_assoc, mul_inv_cancel,
        one_mul]
      have htri : (t • bPartMat Y).IsUpperTriangular := by
        intro i j hij
        rw [Matrix.smul_apply, bPartMat_isUpperTriangular Y hij, smul_zero]
      obtain ⟨hBmem, hBdiag⟩ := expGL_upper_mem_Bsub_and_diag htri
      rw [f.2.2 ⟨expGL (t • bPartMat Y), Bsub_le_Psub (monotone_borelBlk n) hBmem⟩ k.1,
        borelCharFiberRep_act, borelChar_of_mem_Bsub s e hBmem]
      congr 1
      have hprod : (∏ i : Fin n,
          (((expGL (t • bPartMat Y) : Matrix (Fin n) (Fin n) ℝ) i i ^ (s i) : ℝ) : ℂ)) =
          ∏ i : Fin n, Complex.exp (((s i * Y i i : ℝ) : ℂ) * (t : ℂ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hBdiag i, Matrix.smul_apply, bPartMat_diag, smul_eq_mul,
          ← Real.exp_mul, Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hprod, ← Complex.exp_sum, ← Finset.sum_mul]
      congr 2
      unfold indLieRCoeffB
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Y, hk_inv]
    change deriv (fun t : ℝ => f.1 (k.1 * expGL (t • (((k.1⁻¹ : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) * bPartMat Y * (k.1 : Matrix (Fin n) (Fin n) ℝ))))) 0 = _
    rw [hcurve]
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (indLieRCoeffB s X k * (t : ℂ)) * f.1 k.1)
        (indLieRCoeffB s X k * f.1 k.1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => indLieRCoeffB s X k * (t : ℂ)) (indLieRCoeffB s X k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (indLieRCoeffB s X k)
      simpa using h1.cexp.mul_const (f.1 k.1)
    exact hd.deriv
  · change lieK (AdK k (kPartMat Y)) (fun u : Ksub n => f.1 u.1) k = _
    rw [(f.2.1.isCK_restrict 1).lieK_expand (AdK k (kPartMat Y)) k]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (((((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (kPartMat Y).1 *
        (k.1 : Matrix (Fin n) (Fin n) ℝ)) p.1.1 p.1.2 : ℝ) : ℂ) * _ = _
    simp only [indLieRCoeffK, Y, hk_inv]

theorem exists_cmNorm_indLieR_le (s : Fin n → ℝ) (e : Fin n → ℕ)
    (X : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    ∃ C ≥ 0, ∀ f : IndSmooth (borelBlk n) (borelCharFiberRep s e),
      cmNorm m (fun k : Ksub n => (indLieR X f).1 k.1) ≤
        C * cmNorm (m + 1) (fun k : Ksub n => f.1 k.1) := by
  obtain ⟨CB, hCB, hbdB⟩ := exists_cmNorm_mul_le (isCK_indLieRCoeffB s X m)
  have hK : ∀ p : SkewIdx n, ∃ C ≥ 0, ∀ (h : Ksub n → ℂ), IsCK m h →
      cmNorm m (indLieRCoeffK X p * h) ≤ C * cmNorm m h := fun p =>
    exists_cmNorm_mul_le (isCK_indLieRCoeffK X p m)
  choose CK hCK_nn hCK_bd using hK
  refine ⟨CB + ∑ p : SkewIdx n, CK p, add_nonneg hCB (Finset.sum_nonneg fun p _ => hCK_nn p),
    fun f => ?_⟩
  let fK : Ksub n → ℂ := fun k => f.1 k.1
  have hfK : IsCK (m + 1) fK := f.2.1.isCK_restrict (m + 1)
  have heq : (fun k : Ksub n => (indLieR X f).1 k.1) =
      indLieRCoeffB s X * fK +
        ∑ p : SkewIdx n, indLieRCoeffK X p * lieK (skewBasis n p) fK := by
    funext k
    rw [indLieR_restrict_K_formula s e X f k, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [heq]
  have hckB : IsCK m (indLieRCoeffB s X * fK) :=
    isCK_mul (isCK_indLieRCoeffB s X m) (hfK.mono (Nat.le_succ m))
  have hckK : ∀ p : SkewIdx n, IsCK m (indLieRCoeffK X p * lieK (skewBasis n p) fK) := fun p =>
    isCK_mul (isCK_indLieRCoeffK X p m) (hfK.2.2.2.2 (skewBasis n p))
  have hsum_le : ∀ t : Finset (SkewIdx n),
      cmNorm m (∑ p ∈ t, indLieRCoeffK X p * lieK (skewBasis n p) fK) ≤
        (∑ p ∈ t, CK p) * cmNorm (m + 1) fK := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp [cmNorm_zero]
    | insert p t hp iht =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, add_mul]
      refine (cmNorm_add_le (hckK p) (isCK_sum t fun q _ => hckK q)).trans (add_le_add ?_ iht)
      exact (hCK_bd p _ (hfK.2.2.2.2 (skewBasis n p))).trans
        (mul_le_mul_of_nonneg_left (cmNorm_lieK_skewBasis_le p fK) (hCK_nn p))
  refine (cmNorm_add_le hckB (isCK_sum Finset.univ fun p _ => hckK p)).trans ?_
  have h1 : cmNorm m (indLieRCoeffB s X * fK) ≤ CB * cmNorm (m + 1) fK :=
    (hbdB fK (hfK.mono (Nat.le_succ m))).trans
      (mul_le_mul_of_nonneg_left (cmNorm_mono (Nat.le_succ m) fK) hCB)
  exact (add_le_add h1 (hsum_le Finset.univ)).trans_eq (add_mul _ _ _).symm

theorem exists_cmNorm_indLieRWord_le (s : Fin n → ℝ) (e : Fin n → ℕ)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) (m : ℕ) :
    ∃ C ≥ 0, ∀ f : IndSmooth (borelBlk n) (borelCharFiberRep s e),
      cmNorm m (fun k : Ksub n => (indLieRWord w f).1 k.1) ≤
        C * cmNorm (m + w.length) (fun k : Ksub n => f.1 k.1) := by
  induction w generalizing m with
  | nil =>
    exact ⟨1, zero_le_one, fun f => by simp [indLieRWord]⟩
  | cons X w ih =>
    obtain ⟨C₁, hC₁, hb₁⟩ := exists_cmNorm_indLieR_le s e X m
    obtain ⟨C₂, hC₂, hb₂⟩ := ih (m + 1)
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun f => ?_⟩
    have hlen : m + (X :: w).length = m + 1 + w.length := by simp; omega
    rw [hlen]
    exact (hb₁ (indLieRWord w f)).trans
      ((mul_le_mul_of_nonneg_left (hb₂ f) hC₁).trans_eq (mul_assoc _ _ _).symm)

theorem lieK_indRshift_K {σ : SmoothFiberRep (borelBlk n) ℂ}
    (u : GL (Fin n) ℝ) (X : SkewMat n) (f : IndSmooth (borelBlk n) σ) (k : Ksub n) :
    lieK X (fun v : Ksub n => (indRshift u f).1 v.1) k =
      (indRshift u (indLieR (((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X.1 *
        (u : Matrix (Fin n) (Fin n) ℝ)) f)).1 k.1 := by
  change deriv (fun t : ℝ => f.1 (k.1 * expGL (t • X.1) * u)) 0 =
    deriv (fun t : ℝ => f.1 (k.1 * u * expGL (t • (((u⁻¹ : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) * X.1 * (u : Matrix (Fin n) (Fin n) ℝ))))) 0
  congr 1
  funext t
  have hsm : t • (((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X.1 *
      (u : Matrix (Fin n) (Fin n) ℝ)) =
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (t • X.1) *
        (u : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsm, expGL_conj_eq u (t • X.1)]
  group

theorem lieKw_indRshift_K {σ : SmoothFiberRep (borelBlk n) ℂ}
    (u : GL (Fin n) ℝ) (w : List (SkewMat n)) (f : IndSmooth (borelBlk n) σ) (k : Ksub n) :
    lieKw w (fun v : Ksub n => (indRshift u f).1 v.1) k =
      (indRshift u (indLieRWord (w.map fun X : SkewMat n =>
        ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X.1 *
          (u : Matrix (Fin n) (Fin n) ℝ)) f)).1 k.1 := by
  induction w generalizing k with
  | nil => rfl
  | cons X w ih =>
    rw [lieKw_cons, List.map_cons]
    have hfun : lieKw w (fun v : Ksub n => (indRshift u f).1 v.1) =
        fun v : Ksub n => (indRshift u (indLieRWord (w.map fun Y : SkewMat n =>
          ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
            (u : Matrix (Fin n) (Fin n) ℝ)) f)).1 v.1 := funext ih
    rw [hfun]
    exact lieK_indRshift_K u X _ k

theorem exists_cmNorm_zero_indRshift_le (s : Fin n → ℝ) (e : Fin n → ℕ) (u : GL (Fin n) ℝ) :
    ∃ C ≥ 0, ∀ f : IndSmooth (borelBlk n) (borelCharFiberRep s e),
      ∀ k : Ksub n, ‖(indRshift u f).1 k.1‖ ≤ C * cmNorm 0 (fun v : Ksub n => f.1 v.1) := by
  have hc : Continuous fun k : Ksub n =>
      ‖borelChar s e ⟨tri (k.1 * u), Bsub_le_Psub (monotone_borelBlk n) (tri_mem _)⟩‖ := by
    have h1 : Continuous fun k : Ksub n =>
        ∏ i : Fin n, (((tri (k.1 * u) : Matrix (Fin n) (Fin n) ℝ) i i ^ (s i) : ℝ) : ℂ) := by
      refine continuous_finsetProd Finset.univ fun i _ => ?_
      have htri : Continuous fun k : Ksub n => (tri (k.1 * u) : Matrix (Fin n) (Fin n) ℝ) i i := by
        have hm : Continuous fun k : Ksub n =>
            toMat ((k.1 * u : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
          continuous_pi fun a => continuous_pi fun b =>
            (Units.continuous_val.comp (continuous_subtype_val.mul continuous_const)).matrix_elem a b
        have hcomp := (iw_smooth i).1.continuousOn.comp_continuous hm fun k => toMat_mem (k.1 * u)
        refine hcomp.congr fun k => ?_
        change (tri (asGL (toMat ((k.1 * u : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) :
            Matrix (Fin n) (Fin n) ℝ) i i = _
        exact congrArg (fun x : GL (Fin n) ℝ => (tri x : Matrix (Fin n) (Fin n) ℝ) i i)
          (asGL_toMat (k.1 * u))
      exact Complex.continuous_ofReal.comp (htri.rpow_const fun k => Or.inl ((tri_mem _).2 i).ne')
    refine h1.norm.congr fun k => ?_
    rw [borelChar_of_mem_Bsub s e (tri_mem _)]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun f k => ?_⟩
  change ‖f.1 (k.1 * u)‖ ≤ _
  rw [split_real (k.1 * u), f.2.2 ⟨tri (k.1 * u), Bsub_le_Psub (monotone_borelBlk n) (tri_mem _)⟩
    (ort (k.1 * u)), borelCharFiberRep_act, norm_mul]
  have hb1 : ‖borelChar s e ⟨tri (k.1 * u), Bsub_le_Psub (monotone_borelBlk n) (tri_mem _)⟩‖ ≤
      max B 0 := by
    have := hB k (Set.mem_univ k)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hb2 : ‖f.1 (ort (k.1 * u))‖ ≤ cmNorm 0 (fun v : Ksub n => f.1 v.1) :=
    norm_le_cmNorm_zero (f.2.1.continuous.comp continuous_subtype_val) ⟨ort (k.1 * u), ort_mem _⟩
  exact mul_le_mul hb1 hb2 (norm_nonneg _) (le_max_right _ _)

theorem exists_cmNorm_indRshift_le (s : Fin n → ℝ) (e : Fin n → ℕ) (u : GL (Fin n) ℝ) (m : ℕ) :
    ∃ C ≥ 0, ∀ f : IndSmooth (borelBlk n) (borelCharFiberRep s e),
      cmNorm m (fun k : Ksub n => (indRshift u f).1 k.1) ≤
        C * cmNorm m (fun k : Ksub n => f.1 k.1) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_cmNorm_zero_indRshift_le s e u
  have hw : ∀ (d : Fin (m + 1)) (w : Fin d.val → SkewIdx n),
      ∃ C ≥ 0, ∀ f : IndSmooth (borelBlk n) (borelCharFiberRep s e),
        ∀ k : Ksub n, ‖lieKw (basisWord w) (fun v : Ksub n => (indRshift u f).1 v.1) k‖ ≤
          C * cmNorm m (fun v : Ksub n => f.1 v.1) := by
    intro d w
    let wG : List (Matrix (Fin n) (Fin n) ℝ) :=
      (basisWord w).map fun X : SkewMat n =>
        ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X.1 *
          (u : Matrix (Fin n) (Fin n) ℝ)
    have hlen : wG.length = d.val := by simp [wG, basisWord]
    obtain ⟨Cw, hCw, hbdw⟩ := exists_cmNorm_indLieRWord_le s e wG 0
    refine ⟨C₀ * Cw, mul_nonneg hC₀ hCw, fun f k => ?_⟩
    rw [lieKw_indRshift_K u (basisWord w) f k]
    calc ‖(indRshift u (indLieRWord wG f)).1 k.1‖
        ≤ C₀ * cmNorm 0 (fun v : Ksub n => (indLieRWord wG f).1 v.1) := hbd₀ _ k
      _ ≤ C₀ * (Cw * cmNorm (0 + wG.length) (fun v : Ksub n => f.1 v.1)) :=
          mul_le_mul_of_nonneg_left (hbdw f) hC₀
      _ ≤ C₀ * (Cw * cmNorm m (fun v : Ksub n => f.1 v.1)) := by
          rw [zero_add, hlen]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (cmNorm_mono (Nat.le_of_lt_succ d.isLt) _) hCw) hC₀
      _ = (C₀ * Cw) * cmNorm m (fun v : Ksub n => f.1 v.1) := (mul_assoc _ _ _).symm
  choose Cw hCw_nn hCw_bd using hw
  let Ctot : ℝ := ∑ d : Fin (m + 1), ∑ w : Fin d.val → SkewIdx n, Cw d w
  refine ⟨Ctot, Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun w _ => hCw_nn d w, fun f => ?_⟩
  unfold cmNorm
  rw [Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ciSup_le fun k => hCw_bd d w f k

theorem expGL_inv_val (A : Matrix (Fin n) (Fin n) ℝ) :
    (((expGL A)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (-A) := by
  have hmul : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel]
    exact NormedSpace.exp_zero
  have h2 : (((expGL A)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (expGL A : Matrix (Fin n) (Fin n) ℝ) = 1 := (expGL A).inv_val
  calc (((expGL A)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      = (((expGL A)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (NormedSpace.exp A * NormedSpace.exp (-A)) := by rw [hmul, Matrix.mul_one]
    _ = ((((expGL A)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
          (expGL A : Matrix (Fin n) (Fin n) ℝ)) * NormedSpace.exp (-A) := by
        rw [← Matrix.mul_assoc]; rfl
    _ = NormedSpace.exp (-A) := by rw [h2, Matrix.one_mul]

theorem hasDerivAt_expGL_mul_right {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (g * expGL (s • X))) (lieRVec X f (g * expGL (t • X))) t := by
  have h0 := hf.hasDerivAt_lieRVec X (g * expGL (t • X))
  rw [← hf.lieRVec_eq X (g * expGL (t • X))] at h0
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.scomp t (by simpa [sub_self] using h0) hshift
  simp only [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, mul_assoc]
  congr 2
  apply Units.ext
  change NormedSpace.exp (s • X) = NormedSpace.exp (t • X) * NormedSpace.exp ((s - t) • X)
  rw [← Matrix.exp_add_of_commute (t • X) ((s - t) • X)
    (Commute.smul_left (Commute.smul_right (Commute.refl X) _) _), ← add_smul, add_sub_cancel]

theorem hasDerivAt_conj_expGL (X Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
        (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y *
          (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ))
      (((((expGL (t • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y *
          (expGL (t • X) : Matrix (Fin n) (Fin n) ℝ)) * X -
        X * ((((expGL (t • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y *
          (expGL (t • X) : Matrix (Fin n) (Fin n) ℝ))) t := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have hexp_inv : ∀ s : ℝ, (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp ((-s) • X) := fun s => by
    rw [expGL_inv_val, neg_smul]
  have hd_pos : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
      (NormedSpace.exp (t • X) * X) t := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
  have hd_neg : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • X))
      (-(X * NormedSpace.exp ((-t) • X))) t := by
    have hfun : (fun s : ℝ => NormedSpace.exp ((-s) • X)) =
        fun s : ℝ => NormedSpace.exp (s • (-X)) := by
      funext s
      rw [neg_smul, smul_neg]
    rw [hfun, neg_smul, ← smul_neg, ← Matrix.neg_mul]
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t
  have hprod := ((hd_neg.mul_const Y).mul hd_pos)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · rw [hexp_inv s]; rfl
  · rw [hexp_inv t]
    change -(X * NormedSpace.exp ((-t) • X)) * Y * NormedSpace.exp (t • X) +
        NormedSpace.exp ((-t) • X) * Y * (NormedSpace.exp (t • X) * X) =
      (NormedSpace.exp ((-t) • X) * Y * NormedSpace.exp (t • X)) * X -
        X * (NormedSpace.exp ((-t) • X) * Y * NormedSpace.exp (t • X))
    simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]

theorem lieRVec_comm {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    lieRVec X (lieRVec Y f) g - lieRVec Y (lieRVec X f) g = lieRVec (X * Y - Y * X) f g :=
  R_comm hf X Y g

theorem lieRVecWord_append {f : GL (Fin n) ℝ → ℂ}
    (w₁ w₂ : List (Matrix (Fin n) (Fin n) ℝ)) :
    lieRVecWord (w₁ ++ w₂) f = lieRVecWord w₁ (lieRVecWord w₂ f) := by
  induction w₁ with
  | nil => rfl
  | cons X w₁ ih =>
    change lieRVec X (lieRVecWord (w₁ ++ w₂) f) = lieRVec X (lieRVecWord w₁ (lieRVecWord w₂ f))
    rw [ih]

theorem lieRVecWord_add_fun {f₁ f₂ : GL (Fin n) ℝ → ℂ} (hf₁ : SmoothVec f₁) (hf₂ : SmoothVec f₂)
    (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    lieRVecWord w (f₁ + f₂) = lieRVecWord w f₁ + lieRVecWord w f₂ := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    funext g
    change lieRVec X (lieRVecWord w (f₁ + f₂)) g =
      lieRVec X (lieRVecWord w f₁) g + lieRVec X (lieRVecWord w f₂) g
    rw [ih]
    exact lieRVec_add_fun (lieRVecWord_smooth hf₁ w) (lieRVecWord_smooth hf₂ w) X g

theorem lieRVecWord_smul_fun {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (c : ℂ) (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    lieRVecWord w (c • f) = c • lieRVecWord w f := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    funext g
    change lieRVec X (lieRVecWord w (c • f)) g = c * lieRVec X (lieRVecWord w f) g
    rw [ih]
    exact lieRVec_smul_fun (lieRVecWord_smooth hf w) c X g

theorem lieRVecWord_sum_fun {ι : Type*} (s : Finset ι) {f : ι → GL (Fin n) ℝ → ℂ}
    (hf : ∀ i ∈ s, SmoothVec (f i)) (w : List (Matrix (Fin n) (Fin n) ℝ)) (g : GL (Fin n) ℝ) :
    lieRVecWord w (∑ i ∈ s, f i) g = ∑ i ∈ s, lieRVecWord w (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : ∀ (l : List (Matrix (Fin n) (Fin n) ℝ)) (z : GL (Fin n) ℝ),
        lieRVecWord l (0 : GL (Fin n) ℝ → ℂ) z = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons X l ihl =>
        intro z
        have h0 : lieRVecWord l (0 : GL (Fin n) ℝ → ℂ) = 0 := funext ihl
        change deriv (fun t : ℝ => lieRVecWord l (0 : GL (Fin n) ℝ → ℂ) (z * expGL (t • X))) 0 = 0
        rw [h0]
        simp
    simpa using hz w g
  | insert a s ha ih =>
    have hsm_s : SmoothVec (∑ i ∈ s, f i) := by
      have hsub : ∀ t : Finset ι, (∀ i ∈ t, SmoothVec (f i)) → SmoothVec (∑ i ∈ t, f i) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty =>
          refine smoothVec_of_contDiff (fun _ => (0 : ℂ)) contDiff_const fun _ => rfl
        | insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact smoothVec_add (ht b (Finset.mem_insert_self b t))
            (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
      exact hsub s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lieRVecWord_add_fun (hf a (Finset.mem_insert_self a s)) hsm_s w, Pi.add_apply,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem lieRVec_expand_mat {f : GL (Fin n) ℝ → ℂ} (hf : SmoothVec f)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    lieRVec Y f = ∑ a : Fin n, ∑ b : Fin n, (Y a b : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) f := by
  funext z
  have hY : Y = ∑ a : Fin n, ∑ b : Fin n, Y a b • Matrix.single a b (1 : ℝ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj]
      · simp
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hai]
    · simp
  have hlin : ∀ {ι : Type} (t : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℝ),
      lieRVec (∑ i ∈ t, M i) f z = ∑ i ∈ t, lieRVec (M i) f z := by
    intro ι t M
    classical
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, hf.lieRVec_eq, Matrix.mul_zero]
      change fderiv ℝ (extVec f) _ 0 = 0
      exact map_zero _
    | insert i t hi iht =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lieRVec_add_mat hf, iht]
  have hsum := hlin Finset.univ (fun a : Fin n => ∑ b : Fin n, Y a b • Matrix.single a b (1 : ℝ))
  rw [← hY] at hsum
  rw [hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hlin Finset.univ (fun b : Fin n => Y a b • Matrix.single a b (1 : ℝ))]
  refine Finset.sum_congr rfl fun b _ => lieRVec_smul_mat hf (Y a b) _ z

theorem lieKw_restrict_eq_lieRVecWord (w : List (SkewMat n)) (g : GL (Fin n) ℝ → ℂ) (k : Ksub n) :
    lieKw w (fun v : Ksub n => g v.1) k = lieRVecWord (w.map Subtype.val) g k.1 := by
  induction w generalizing k with
  | nil => rfl
  | cons Y w ih =>
    rw [lieKw_cons, List.map_cons]
    have hfun : lieKw w (fun v : Ksub n => g v.1) =
        fun v : Ksub n => lieRVecWord (w.map Subtype.val) g v.1 := funext ih
    rw [hfun]
    rfl

theorem hasDerivAt_lieKw_indRshift_expGL {σ : SmoothFiberRep (borelBlk n) ℂ}
    (X : Matrix (Fin n) (Fin n) ℝ) (f : IndSmooth (borelBlk n) σ) :
    ∀ w : List (SkewMat n),
      ∃ D : Ksub n → ℝ → ℂ,
        Continuous (Function.uncurry D) ∧
        (∀ (k : Ksub n) (t : ℝ),
          HasDerivAt (fun s : ℝ => lieKw w (fun v : Ksub n => (indRshift (expGL (s • X)) f).1 v.1) k)
            (D k t) t) ∧
        (∀ k : Ksub n, D k 0 = lieKw w (fun v : Ksub n => (indLieR X f).1 v.1) k) := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have hexp_inv : ∀ s : ℝ, (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp ((-s) • X) := fun s => by
    rw [expGL_inv_val, neg_smul]
  have hexp_cont : Continuous fun t : ℝ => expGL (t • X) :=
    Selberg.Automorphic.Cusp.continuous_expGL X
  have hexp_c : Continuous fun s : ℝ => (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ) :=
    Units.continuous_val.comp hexp_cont
  have hexp_inv_c : Continuous fun s : ℝ =>
      (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    exact Units.continuous_val.comp (continuous_inv.comp hexp_cont)
  have hgen : ∀ (w : List (SkewMat n)) (g : GL (Fin n) ℝ → ℂ), SmoothVec g →
      Continuous (fun p : Ksub n × ℝ =>
        lieRVecWord (w.map fun Y : SkewMat n =>
          (((expGL (p.2 • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
            (expGL (p.2 • X) : Matrix (Fin n) (Fin n) ℝ)) g (p.1.1 * expGL (p.2 • X))) ∧
      ∃ D : Ksub n → ℝ → ℂ,
        Continuous (Function.uncurry D) ∧
        (∀ (k : Ksub n) (t : ℝ),
          HasDerivAt (fun s : ℝ =>
              lieRVecWord (w.map fun Y : SkewMat n =>
                (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                  (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) g (k.1 * expGL (s • X)))
            (D k t) t) ∧
        (∀ k : Ksub n, D k 0 = lieRVecWord (w.map Subtype.val) (lieRVec X g) k.1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro g hg
      refine ⟨hg.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).mul (hexp_cont.comp continuous_snd)),
        fun k t => lieRVec X g (k.1 * expGL (t • X)),
        (hg.lieRVec_smooth X).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).mul (hexp_cont.comp continuous_snd)),
        fun k t => by simpa [lieRVecWord] using hasDerivAt_expGL_mul_right hg X k.1 t,
        fun k => by simp [lieRVecWord, expGL_zero]⟩
    | append_singleton w Y₀ ih =>
      intro g hg
      have hcoef : ∀ (a b : Fin n),
          ∃ (c c' : ℝ → ℂ), Continuous c ∧ Continuous c' ∧
            (∀ t : ℝ, HasDerivAt c (c' t) t) ∧
            c 0 = (Y₀.1 a b : ℂ) ∧
            c' 0 = (((Y₀.1 * X - X * Y₀.1) a b : ℝ) : ℂ) ∧
            ∀ s : ℝ, c s = (((((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
              (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) a b : ℂ) := by
        intro a b
        let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℂ :=
          Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b))
        let c : ℝ → ℂ := fun s => L ((((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
          (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ))
        let c' : ℝ → ℂ := fun s => L (((((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
            (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) * X -
          X * ((((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
            (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)))
        have hconj_c : Continuous fun s : ℝ =>
            (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
              (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ) :=
          (hexp_inv_c.mul continuous_const).mul hexp_c
        refine ⟨c, c', L.continuous.comp hconj_c,
          L.continuous.comp ((hconj_c.mul continuous_const).sub (continuous_const.mul hconj_c)),
          fun t => L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conj_expGL X Y₀.1 t),
          by simp [c, L, expGL_zero], by simp [c', L, expGL_zero], fun _ => rfl⟩
      choose c c' hc hc' hcd hc0 hc'0 hceq using hcoef
      have hsub : ∀ (a b : Fin n),
          Continuous (fun p : Ksub n × ℝ =>
            lieRVecWord (w.map fun Y : SkewMat n =>
              (((expGL (p.2 • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                (expGL (p.2 • X) : Matrix (Fin n) (Fin n) ℝ))
              (lieRVec (Matrix.single a b (1 : ℝ)) g) (p.1.1 * expGL (p.2 • X))) ∧
          ∃ D : Ksub n → ℝ → ℂ,
            Continuous (Function.uncurry D) ∧
            (∀ (k : Ksub n) (t : ℝ),
              HasDerivAt (fun s : ℝ =>
                  lieRVecWord (w.map fun Y : SkewMat n =>
                    (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                      (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ))
                    (lieRVec (Matrix.single a b (1 : ℝ)) g) (k.1 * expGL (s • X)))
                (D k t) t) ∧
            (∀ k : Ksub n, D k 0 =
              lieRVecWord (w.map Subtype.val)
                (lieRVec X (lieRVec (Matrix.single a b (1 : ℝ)) g)) k.1) := fun a b =>
        ih (lieRVec (Matrix.single a b (1 : ℝ)) g) (hg.lieRVec_smooth _)
      have hH_cont : ∀ a b : Fin n, Continuous fun p : Ksub n × ℝ =>
          lieRVecWord (w.map fun Y : SkewMat n =>
            (((expGL (p.2 • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
              (expGL (p.2 • X) : Matrix (Fin n) (Fin n) ℝ))
            (lieRVec (Matrix.single a b (1 : ℝ)) g) (p.1.1 * expGL (p.2 • X)) := fun a b =>
        (hsub a b).1
      choose Dsub hDsub_c hDsub_hd hDsub_0 using fun a b => (hsub a b).2
      have hexp_app : ∀ (k : Ksub n) (s : ℝ),
          lieRVecWord ((w ++ [Y₀]).map fun Y : SkewMat n =>
              (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) g (k.1 * expGL (s • X)) =
            ∑ a : Fin n, ∑ b : Fin n,
              c a b s *
                lieRVecWord (w.map fun Y : SkewMat n =>
                  (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                    (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ))
                  (lieRVec (Matrix.single a b (1 : ℝ)) g) (k.1 * expGL (s • X)) := by
        intro k s
        rw [List.map_append, List.map_singleton, lieRVecWord_append]
        change lieRVecWord (w.map fun Y : SkewMat n =>
            (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
              (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ))
          (lieRVec ((((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
            (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) g) (k.1 * expGL (s • X)) = _
        rw [lieRVec_expand_mat hg]
        rw [lieRVecWord_sum_fun Finset.univ (fun a _ => ?_)]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [lieRVecWord_sum_fun Finset.univ (fun b _ => smoothVec_smul _ (hg.lieRVec_smooth _))]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [lieRVecWord_smul_fun (hg.lieRVec_smooth _), Pi.smul_apply, smul_eq_mul, hceq a b s]
        · have hsm_inner : ∀ t : Finset (Fin n),
              SmoothVec (∑ b ∈ t,
                (((((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y₀.1 *
                  (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) a b : ℂ) •
                lieRVec (Matrix.single a b (1 : ℝ)) g) := by
            intro t
            classical
            induction t using Finset.induction_on with
            | empty =>
              exact smoothVec_of_contDiff (fun _ => (0 : ℂ)) contDiff_const fun _ => rfl
            | insert b t hb iht =>
              rw [Finset.sum_insert hb]
              exact smoothVec_add (smoothVec_smul _ (hg.lieRVec_smooth _)) iht
          exact hsm_inner Finset.univ
      let D : Ksub n → ℝ → ℂ := fun k t =>
        ∑ a : Fin n, ∑ b : Fin n,
          (c' a b t *
            lieRVecWord (w.map fun Y : SkewMat n =>
              (((expGL (t • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                (expGL (t • X) : Matrix (Fin n) (Fin n) ℝ))
              (lieRVec (Matrix.single a b (1 : ℝ)) g) (k.1 * expGL (t • X)) +
          c a b t * Dsub a b k t)
      refine ⟨?_, D, ?_, ?_, ?_⟩
      · have heq : (fun p : Ksub n × ℝ =>
            lieRVecWord ((w ++ [Y₀]).map fun Y : SkewMat n =>
              (((expGL (p.2 • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                (expGL (p.2 • X) : Matrix (Fin n) (Fin n) ℝ)) g (p.1.1 * expGL (p.2 • X))) =
            fun p => ∑ a : Fin n, ∑ b : Fin n,
              c a b p.2 *
                lieRVecWord (w.map fun Y : SkewMat n =>
                  (((expGL (p.2 • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                    (expGL (p.2 • X) : Matrix (Fin n) (Fin n) ℝ))
                  (lieRVec (Matrix.single a b (1 : ℝ)) g) (p.1.1 * expGL (p.2 • X)) :=
          funext fun p => hexp_app p.1 p.2
        rw [heq]
        refine continuous_finsetSum Finset.univ fun a _ =>
          continuous_finsetSum Finset.univ fun b _ =>
            ((hc a b).comp continuous_snd).mul (hH_cont a b)
      · refine continuous_finsetSum Finset.univ fun a _ =>
          continuous_finsetSum Finset.univ fun b _ =>
            (((hc' a b).comp continuous_snd).mul (hH_cont a b)).add
              (((hc a b).comp continuous_snd).mul (hDsub_c a b))
      · intro k t
        have hfun : (fun s : ℝ =>
            lieRVecWord ((w ++ [Y₀]).map fun Y : SkewMat n =>
              (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ)) g (k.1 * expGL (s • X))) =
            fun s => ∑ a : Fin n, ∑ b : Fin n,
              c a b s *
                lieRVecWord (w.map fun Y : SkewMat n =>
                  (((expGL (s • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                    (expGL (s • X) : Matrix (Fin n) (Fin n) ℝ))
                  (lieRVec (Matrix.single a b (1 : ℝ)) g) (k.1 * expGL (s • X)) :=
          funext fun s => hexp_app k s
        rw [hfun]
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
        exact (hcd a b t).mul (hDsub_hd a b k t)
      · intro k
        have hmap0 : (w.map fun Y : SkewMat n =>
            (((expGL ((0 : ℝ) • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
              (expGL ((0 : ℝ) • X) : Matrix (Fin n) (Fin n) ℝ)) = w.map Subtype.val := by
          simp [expGL_zero]
        have hsum1 : ∑ a : Fin n, ∑ b : Fin n,
            c' a b 0 *
              lieRVecWord (w.map fun Y : SkewMat n =>
                (((expGL ((0 : ℝ) • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                  (expGL ((0 : ℝ) • X) : Matrix (Fin n) (Fin n) ℝ))
                (lieRVec (Matrix.single a b (1 : ℝ)) g) (k.1 * expGL ((0 : ℝ) • X)) =
            lieRVecWord (w.map Subtype.val) (lieRVec (Y₀.1 * X - X * Y₀.1) g) k.1 := by
          rw [hmap0, zero_smul, expGL_zero, mul_one, lieRVec_expand_mat hg (Y₀.1 * X - X * Y₀.1)]
          have hsm_row : ∀ a : Fin n, SmoothVec (∑ b : Fin n,
              (((Y₀.1 * X - X * Y₀.1) a b : ℝ) : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) g) := by
            intro a
            have hsub : ∀ t : Finset (Fin n), SmoothVec (∑ b ∈ t,
                (((Y₀.1 * X - X * Y₀.1) a b : ℝ) : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) g) := by
              intro t
              classical
              induction t using Finset.induction_on with
              | empty => exact smoothVec_of_contDiff (fun _ => (0 : ℂ)) contDiff_const fun _ => rfl
              | insert b t hb iht =>
                rw [Finset.sum_insert hb]
                exact smoothVec_add (smoothVec_smul _ (hg.lieRVec_smooth _)) iht
            exact hsub Finset.univ
          rw [lieRVecWord_sum_fun Finset.univ fun a _ => hsm_row a]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [lieRVecWord_sum_fun Finset.univ fun b _ => smoothVec_smul _ (hg.lieRVec_smooth _)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [lieRVecWord_smul_fun (hg.lieRVec_smooth _), Pi.smul_apply, smul_eq_mul, hc'0 a b]
        have hsum2 : ∑ a : Fin n, ∑ b : Fin n, c a b 0 * Dsub a b k 0 =
            lieRVecWord (w.map Subtype.val) (lieRVec X (lieRVec Y₀.1 g)) k.1 := by
          have hX_expand : lieRVec X (lieRVec Y₀.1 g) =
              ∑ a : Fin n, ∑ b : Fin n, (Y₀.1 a b : ℂ) • lieRVec X (lieRVec (Matrix.single a b (1 : ℝ)) g) := by
            funext z
            rw [lieRVec_expand_mat hg Y₀.1]
            have hsm_row : ∀ a : Fin n, SmoothVec (∑ b : Fin n,
                (Y₀.1 a b : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) g) := by
              intro a
              have hsub : ∀ t : Finset (Fin n), SmoothVec (∑ b ∈ t,
                  (Y₀.1 a b : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) g) := by
                intro t
                classical
                induction t using Finset.induction_on with
                | empty => exact smoothVec_of_contDiff (fun _ => (0 : ℂ)) contDiff_const fun _ => rfl
                | insert b t hb iht =>
                  rw [Finset.sum_insert hb]
                  exact smoothVec_add (smoothVec_smul _ (hg.lieRVec_smooth _)) iht
              exact hsub Finset.univ
            have h1 := lieRVecWord_sum_fun Finset.univ (w := [X])
              (f := fun a : Fin n => ∑ b : Fin n, (Y₀.1 a b : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) g)
              (fun a _ => hsm_row a) z
            change lieRVecWord [X] (∑ a : Fin n, ∑ b : Fin n,
                (Y₀.1 a b : ℂ) • lieRVec (Matrix.single a b (1 : ℝ)) g) z = _
            rw [h1]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [lieRVecWord_sum_fun Finset.univ (w := [X])
              (fun b _ => smoothVec_smul _ (hg.lieRVec_smooth _)) z]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [lieRVecWord_smul_fun (hg.lieRVec_smooth _) _ [X], Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hX_expand]
          have hsm_row : ∀ a : Fin n, SmoothVec (∑ b : Fin n,
              (Y₀.1 a b : ℂ) • lieRVec X (lieRVec (Matrix.single a b (1 : ℝ)) g)) := by
            intro a
            have hsub : ∀ t : Finset (Fin n), SmoothVec (∑ b ∈ t,
                (Y₀.1 a b : ℂ) • lieRVec X (lieRVec (Matrix.single a b (1 : ℝ)) g)) := by
              intro t
              classical
              induction t using Finset.induction_on with
              | empty => exact smoothVec_of_contDiff (fun _ => (0 : ℂ)) contDiff_const fun _ => rfl
              | insert b t hb iht =>
                rw [Finset.sum_insert hb]
                exact smoothVec_add (smoothVec_smul _ ((hg.lieRVec_smooth _).lieRVec_smooth _)) iht
            exact hsub Finset.univ
          rw [lieRVecWord_sum_fun Finset.univ fun a _ => hsm_row a]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [lieRVecWord_sum_fun Finset.univ fun b _ =>
            smoothVec_smul _ ((hg.lieRVec_smooth _).lieRVec_smooth _)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [lieRVecWord_smul_fun ((hg.lieRVec_smooth _).lieRVec_smooth _), Pi.smul_apply,
            smul_eq_mul, hc0 a b, hDsub_0 a b k]
        have hcomm_fun : lieRVec (Y₀.1 * X - X * Y₀.1) g + lieRVec X (lieRVec Y₀.1 g) =
            lieRVec Y₀.1 (lieRVec X g) := by
          funext z
          simp only [Pi.add_apply]
          have hc := lieRVec_comm hg Y₀.1 X z
          linear_combination -hc
        calc D k 0
            = (∑ a : Fin n, ∑ b : Fin n,
                c' a b 0 *
                  lieRVecWord (w.map fun Y : SkewMat n =>
                    (((expGL ((0 : ℝ) • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Y.1 *
                      (expGL ((0 : ℝ) • X) : Matrix (Fin n) (Fin n) ℝ))
                    (lieRVec (Matrix.single a b (1 : ℝ)) g) (k.1 * expGL ((0 : ℝ) • X))) +
              ∑ a : Fin n, ∑ b : Fin n, c a b 0 * Dsub a b k 0 := by
                simp only [D, Finset.sum_add_distrib]
          _ = lieRVecWord (w.map Subtype.val) (lieRVec (Y₀.1 * X - X * Y₀.1) g) k.1 +
              lieRVecWord (w.map Subtype.val) (lieRVec X (lieRVec Y₀.1 g)) k.1 := by
                rw [hsum1, hsum2]
          _ = lieRVecWord (w.map Subtype.val)
                (lieRVec (Y₀.1 * X - X * Y₀.1) g + lieRVec X (lieRVec Y₀.1 g)) k.1 := by
                rw [lieRVecWord_add_fun (hg.lieRVec_smooth _) ((hg.lieRVec_smooth _).lieRVec_smooth _),
                  Pi.add_apply]
          _ = lieRVecWord ((w ++ [Y₀]).map Subtype.val) (lieRVec X g) k.1 := by
                rw [hcomm_fun, List.map_append, List.map_singleton, lieRVecWord_append]
                rfl
  intro w
  obtain ⟨_, D, hDc, hDhd, hD0⟩ := hgen w f.1 f.2.1
  refine ⟨D, hDc, fun k t => ?_, fun k => ?_⟩
  · refine (hDhd k t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [lieKw_indRshift_K (expGL (s • X)) w f k]
    change (indLieRWord _ f).1 (k.1 * expGL (s • X)) = _
    rw [indLieRWord_val]
  · rw [hD0 k, lieKw_restrict_eq_lieRVecWord w (indLieR X f).1 k]
    rfl

theorem tendsto_cmNorm_indRshift_expGL_diff {σ : SmoothFiberRep (borelBlk n) ℂ}
    (X : Matrix (Fin n) (Fin n) ℝ) (f : IndSmooth (borelBlk n) σ) (m : ℕ) :
    Tendsto (fun t : ℝ =>
        cmNorm m (fun k : Ksub n =>
          (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 k.1)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hword : ∀ (d : Fin (m + 1)) (w : Fin d.val → SkewIdx n) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
        ∀ k : Ksub n,
          ‖lieKw (basisWord w) (fun v : Ksub n =>
            (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 v.1)) k‖ ≤ ε := by
    intro d w ε hε
    obtain ⟨D, hDc, hDhd, hD0⟩ := hasDerivAt_lieKw_indRshift_expGL X f (basisWord w)
    let U : Set (Ksub n × ℝ) := {p | ‖D p.1 p.2 - D p.1 0‖ < ε}
    have hU_open : IsOpen U :=
      isOpen_lt ((hDc.sub (hDc.comp (continuous_fst.prodMk continuous_const))).norm) continuous_const
    have hU_sub : (Set.univ : Set (Ksub n)) ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ U := by
      rintro ⟨k, s⟩ ⟨_, hs⟩
      simp only [Set.mem_singleton_iff] at hs
      subst hs
      simpa [U] using hε
    obtain ⟨W, V, _, hV_open, hWsub, h0V, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hU_open hU_sub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V (Set.mem_singleton 0))
    refine ⟨δ, hδ, fun t ht htd k => ?_⟩
    have hlen : (basisWord w).length ≤ m := by
      simp only [basisWord, List.length_ofFn]
      exact Nat.le_of_lt_succ d.isLt
    have hf_t : IsCK m (fun v : Ksub n => (indRshift (expGL (t • X)) f).1 v.1) :=
      (indRshift (expGL (t • X)) f).2.1.isCK_restrict m
    have hf_0 : IsCK m (fun v : Ksub n => f.1 v.1) := f.2.1.isCK_restrict m
    have hf_d : IsCK m (fun v : Ksub n => (indLieR X f).1 v.1) := (indLieR X f).2.1.isCK_restrict m
    have hlin : lieKw (basisWord w) (fun v : Ksub n =>
          (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 v.1)) k =
        (t : ℂ)⁻¹ *
          (lieKw (basisWord w) (fun v : Ksub n => (indRshift (expGL (t • X)) f).1 v.1) k -
            lieKw (basisWord w) (fun v : Ksub n => f.1 v.1) k) -
          D k 0 := by
      have hsub1 : (fun v : Ksub n =>
            (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 v.1)) =
          (t : ℂ)⁻¹ • ((fun v : Ksub n => (indRshift (expGL (t • X)) f).1 v.1) -
            (fun v : Ksub n => f.1 v.1)) -
          (fun v : Ksub n => (indLieR X f).1 v.1) := rfl
      rw [hsub1, lieKw_sub_fun (isCK_smul _ (isCK_sub hf_t hf_0)) hf_d hlen, Pi.sub_apply,
        lieKw_smul_fun, Pi.smul_apply, smul_eq_mul, lieKw_sub_fun hf_t hf_0 hlen, Pi.sub_apply,
        hD0 k]
    rw [hlin]
    have hDc_k : Continuous (D k) := hDc.comp (continuous_const.prodMk continuous_id)
    have hftc : ∫ s in (0 : ℝ)..t, D k s =
        lieKw (basisWord w) (fun v : Ksub n => (indRshift (expGL (t • X)) f).1 v.1) k -
          lieKw (basisWord w) (fun v : Ksub n => f.1 v.1) k := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => lieKw (basisWord w) (fun v : Ksub n => (indRshift (expGL (s • X)) f).1 v.1) k)
        (f' := D k) (fun s _ => hDhd k s) (hDc_k.intervalIntegrable 0 t)
      have h0 : indRshift (expGL ((0 : ℝ) • X)) f = f := by
        apply Subtype.ext
        funext g
        change f.1 (g * expGL ((0 : ℝ) • X)) = f.1 g
        rw [zero_smul, expGL_zero, mul_one]
      rw [h0] at h1
      exact h1
    have hconst_int : ∫ _ in (0 : ℝ)..t, D k 0 = (t : ℂ) * D k 0 := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hint_diff : ∫ s in (0 : ℝ)..t, (D k s - D k 0) =
        (lieKw (basisWord w) (fun v : Ksub n => (indRshift (expGL (t • X)) f).1 v.1) k -
          lieKw (basisWord w) (fun v : Ksub n => f.1 v.1) k) - (t : ℂ) * D k 0 := by
      rw [intervalIntegral.integral_sub (hDc_k.intervalIntegrable 0 t) intervalIntegrable_const,
        hftc, hconst_int]
    have hbd_int : ‖∫ s in (0 : ℝ)..t, (D k s - D k 0)‖ ≤ ε * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hs_abs : |s| < δ := by
        have hmem := Set.Ioc_subset_Icc_self hs
        have hle_abs : |s| ≤ |t| := by
          rw [abs_le]
          constructor
          · calc -|t| ≤ min 0 t := by
                  rcases le_total 0 t with hle | hle
                  · rw [min_eq_left hle]; linarith [abs_nonneg t]
                  · rw [min_eq_right hle, abs_of_nonpos hle]; linarith
              _ ≤ s := hmem.1
          · calc s ≤ max 0 t := hmem.2
              _ ≤ |t| := by
                  rcases le_total 0 t with hle | hle
                  · rw [max_eq_right hle, abs_of_nonneg hle]
                  · rw [max_eq_left hle]; exact abs_nonneg t
        exact lt_of_le_of_lt hle_abs htd
      have hsV : s ∈ V := hball (by simpa [Real.dist_eq] using hs_abs)
      have hsU : (k, s) ∈ U := hUV ⟨hWsub (Set.mem_univ k), hsV⟩
      exact (show ‖D k s - D k 0‖ < ε from hsU).le
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have heq_div : (t : ℂ)⁻¹ *
        (lieKw (basisWord w) (fun v : Ksub n => (indRshift (expGL (t • X)) f).1 v.1) k -
          lieKw (basisWord w) (fun v : Ksub n => f.1 v.1) k) - D k 0 =
        (t : ℂ)⁻¹ * ∫ s in (0 : ℝ)..t, (D k s - D k 0) := by
      rw [hint_diff]
      field_simp [htC]
    rw [heq_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    rw [sub_zero] at hbd_int
    calc |t|⁻¹ * ‖∫ s in (0 : ℝ)..t, (D k s - D k 0)‖
        ≤ |t|⁻¹ * (ε * |t|) := mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr (abs_nonneg t))
      _ = ε := by field_simp [abs_ne_zero.mpr ht]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Ntot : ℕ := ∑ d : Fin (m + 1), Fintype.card (Fin d.val → SkewIdx n)
  have hNpos : (0 : ℝ) < (Ntot : ℝ) := by
    have h1 : 1 ≤ Ntot := by
      have h0 : (0 : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ _
      calc 1 = Fintype.card (Fin (0 : Fin (m + 1)).val → SkewIdx n) := by
            change 1 = Fintype.card (Fin 0 → SkewIdx n)
            exact Fintype.card_unique.symm
        _ ≤ Ntot := Finset.single_le_sum
            (f := fun d : Fin (m + 1) => Fintype.card (Fin d.val → SkewIdx n))
            (fun _ _ => Nat.zero_le _) h0
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
  let ε' : ℝ := ε / (2 * (Ntot : ℝ))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  choose δ hδ_pos hδ_bd using fun (d : Fin (m + 1)) (w : Fin d.val → SkewIdx n) =>
    hword d w ε' hε'
  let Sidx : Finset (Σ d : Fin (m + 1), (Fin d.val → SkewIdx n)) :=
    Finset.univ.sigma fun d : Fin (m + 1) => (Finset.univ : Finset (Fin d.val → SkewIdx n))
  have hSidx_ne : Sidx.Nonempty :=
    ⟨⟨0, Fin.elim0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  let δmin : ℝ := Sidx.inf' hSidx_ne fun p => δ p.1 p.2
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff hSidx_ne).mpr fun p _ => hδ_pos p.1 p.2
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδmin_pos] with t ht htne
  have ht_abs : |t| < δmin := by simpa [Real.dist_eq] using ht
  have hcm_le : cmNorm m (fun k : Ksub n =>
        (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 k.1)) ≤ ε / 2 := by
    unfold cmNorm
    rw [Finset.sum_range]
    calc ∑ d : Fin (m + 1), ∑ w : Fin d.val → SkewIdx n,
            ⨆ k : Ksub n, ‖lieKw (basisWord w) (fun v : Ksub n =>
              (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 v.1)) k‖
        ≤ ∑ d : Fin (m + 1), ∑ _w : Fin d.val → SkewIdx n, ε' := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun w _ => ?_
          have hmem : (⟨d, w⟩ : Σ d : Fin (m + 1), (Fin d.val → SkewIdx n)) ∈ Sidx :=
            Finset.mem_sigma.mpr ⟨Finset.mem_univ d, Finset.mem_univ w⟩
          have htd : |t| < δ d w := lt_of_lt_of_le ht_abs
            (Finset.inf'_le (f := fun p : Σ d : Fin (m + 1), (Fin d.val → SkewIdx n) => δ p.1 p.2) hmem)
          exact ciSup_le fun k => hδ_bd d w t htne htd k
      _ = (Ntot : ℝ) * ε' := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, Ntot,
            Nat.cast_sum]
      _ = ε / 2 := by
          dsimp only [ε']
          field_simp [hNpos.ne']
  have hnn : 0 ≤ cmNorm m (fun k : Ksub n =>
      (((t : ℂ)⁻¹ • (indRshift (expGL (t • X)) f - f) - indLieR X f).1 k.1)) := by
    unfold cmNorm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.iSup_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end IndSmoothCalculus

end Selberg.Induction.ArchUnitaryUnique
