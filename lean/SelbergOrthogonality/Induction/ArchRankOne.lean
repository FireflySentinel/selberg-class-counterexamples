module

public import SelbergOrthogonality.Induction.ArchBochner
public import SelbergOrthogonality.Induction.Real
public import SelbergOrthogonality.Automorphic.Arch.Lie
public import SelbergOrthogonality.Automorphic.Arch.Torus
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology Finset Matrix
open scoped Real Interval ContDiff
open Selberg.Automorphic.Measure Selberg.Induction

namespace Selberg.Induction.ArchModel

abbrev ArchSmooth {n : ℕ} (V : RealG n → ℂ) : Prop := Selberg.Automorphic.Arch.Smooth V

abbrev ArchR {n : ℕ} (X : RM n) (V : RealG n → ℂ) : RealG n → ℂ :=
  Selberg.Automorphic.Arch.R X V

def rhoVal (n : ℕ) (i : Fin n) : ℝ := ((n : ℝ) - 1 - 2 * (i.val : ℝ)) / 2

theorem rhoVal_step {n : ℕ} (j : Fin (n - 1)) :
    rhoVal n ⟨j.val, by omega⟩ - rhoVal n ⟨j.val + 1, by omega⟩ = 1 := by
  unfold rhoVal
  simp only [Nat.cast_add, Nat.cast_one]
  ring

def borelChar {n : ℕ} (ν : Fin n → ℂ) (b : RealG n) : ℂ :=
  ∏ i : Fin n, Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ))

theorem borelChar_one {n : ℕ} (ν : Fin n → ℂ) : borelChar ν 1 = 1 := by
  unfold borelChar
  refine Finset.prod_eq_one fun i _ => ?_
  simp

theorem borelChar_mul {n : ℕ} (ν : Fin n → ℂ) {b₁ b₂ : RealG n}
    (h₁ : b₁ ∈ Bsub n) (h₂ : b₂ ∈ Bsub n) :
    borelChar ν (b₁ * b₂) = borelChar ν b₁ * borelChar ν b₂ := by
  unfold borelChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_mul, upper_mul_diag h₁.1 h₂.1,
    Real.log_mul (h₁.2 i).ne' (h₂.2 i).ne', Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_borelChar {n : ℕ} (ν : Fin n → ℂ) {b : RealG n} (hb : b ∈ Bsub n) :
    ‖borelChar ν b‖ = ∏ i : Fin n, ((b : RM n) i i) ^ ((ν i).re + rhoVal n i) := by
  unfold borelChar
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_exp, Real.rpow_def_of_pos (hb.2 i)]
  congr 1
  simp [Complex.mul_re, mul_comm]

theorem borelChar_unip {n : ℕ} (ν : Fin n → ℂ) {u : RealG n}
    (hd : ∀ i, (u : RM n) i i = 1) :
    borelChar ν u = 1 := by
  unfold borelChar
  refine Finset.prod_eq_one fun i _ => ?_
  simp [hd i]

def signChar {n : ℕ} (ε : Fin n → Bool) (s : Fin n → ℝ) : ℂ :=
  ∏ i : Fin n, (s i : ℂ) ^ (ε i).toNat

def SignEquiv {n : ℕ} (ε : Fin n → Bool) (f : Ksub n → ℂ) : Prop :=
  ∀ (d : Ksub n) (s : Fin n → ℝ), ((d : RealG n) : RM n) = Matrix.diagonal s →
    ∀ k : Ksub n, f (d * k) = signChar ε s * f k

def flatExt {n : ℕ} (f : Ksub n → ℂ) (g : RealG n) : ℂ := f ⟨ort g, ort_mem g⟩

def indExt {n : ℕ} (ν : Fin n → ℂ) (f : Ksub n → ℂ) (g : RealG n) : ℂ :=
  borelChar ν (tri g) * f ⟨ort g, ort_mem g⟩

theorem indExt_iw {n : ℕ} (ν : Fin n → ℂ) (f : Ksub n → ℂ) {b k : RealG n}
    (hb : b ∈ Bsub n) (hk : k ∈ Ksub n) :
    indExt ν f (b * k) = borelChar ν b * f ⟨k, hk⟩ := by
  obtain ⟨h1, h2⟩ := split_eq hb hk rfl
  unfold indExt
  rw [h1]
  congr 2
  exact Subtype.ext h2

theorem indExt_k {n : ℕ} (ν : Fin n → ℂ) (f : Ksub n → ℂ) (k : Ksub n) :
    indExt ν f k = f k := by
  have h := indExt_iw ν f (Bsub n).one_mem k.2
  rw [one_mul, borelChar_one, one_mul] at h
  exact h

theorem indExt_b {n : ℕ} (ν : Fin n → ℂ) (f : Ksub n → ℂ) {b : RealG n}
    (hb : b ∈ Bsub n) (g : RealG n) :
    indExt ν f (b * g) = borelChar ν b * indExt ν f g := by
  conv_lhs =>
    rw [split_real g, ← mul_assoc, indExt_iw ν f ((Bsub n).mul_mem hb (tri_mem g)) (ort_mem g)]
  rw [indExt, borelChar_mul ν hb (tri_mem g), mul_assoc]

theorem flatExt_b {n : ℕ} (f : Ksub n → ℂ) {b : RealG n} (hb : b ∈ Bsub n) (g : RealG n) :
    flatExt f (b * g) = flatExt f g := by
  have h : b * g = (b * tri g) * ort g := by rw [mul_assoc, ← split_real g]
  obtain ⟨_, h2⟩ := split_eq ((Bsub n).mul_mem hb (tri_mem g)) (ort_mem g) h
  unfold flatExt
  congr 1
  exact Subtype.ext h2

theorem flatExt_k {n : ℕ} (f : Ksub n → ℂ) (k : Ksub n) : flatExt f k = f k := by
  have h := flatExt_b f (Bsub n).one_mem (k : RealG n)
  rw [one_mul] at h
  obtain ⟨_, h2⟩ := split_eq (Bsub n).one_mem k.2 (one_mul (k : RealG n)).symm
  unfold flatExt
  congr 1
  exact Subtype.ext h2

theorem indExt_sign {n : ℕ} (ν : Fin n → ℂ) {ε : Fin n → Bool} {f : Ksub n → ℂ}
    (hf : SignEquiv ε f) {d : Ksub n} {s : Fin n → ℝ}
    (hs : ((d : RealG n) : RM n) = Matrix.diagonal s) (g : RealG n) :
    indExt ν f ((d : RealG n) * g) = signChar ε s * indExt ν f g := by
  have hd' : (((d : RealG n)⁻¹ : RealG n) : RM n) = Matrix.diagonal s := by
    rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv d.2, hs, diagonal_transpose]
  have hs2 : ∀ i : Fin n, s i * s i = 1 := by
    intro i
    have e' : ((d : RealG n) : RM n) * (((d : RealG n)⁻¹ : RealG n) : RM n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hs, hd', diagonal_mul_diagonal] at e'
    simpa using congrArg (fun m : RM n => m i i) e'
  let b := (d : RealG n) * tri g * (d : RealG n)⁻¹
  have eb : (b : RM n) = Matrix.diagonal s * (tri g : RM n) * Matrix.diagonal s := by
    simp only [b, Units.val_mul, hs, hd']
  have hdiag : ∀ i : Fin n, (b : RM n) i i = (tri g : RM n) i i := by
    intro i
    rw [eb, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, hs2 i, one_mul]
  have hb : b ∈ Bsub n := by
    refine ⟨?_, fun i => (hdiag i).symm ▸ (tri_mem g).2 i⟩
    rw [eb]
    exact ((blockTriangular_diagonal _).mul (tri_mem g).1).mul (blockTriangular_diagonal _)
  have he : (d : RealG n) * g = b * ((d : RealG n) * ort g) := by
    calc (d : RealG n) * g = (d : RealG n) * (tri g * ort g) := by rw [← split_real g]
      _ = b * ((d : RealG n) * ort g) := by unfold b; group
  rw [he, indExt_iw ν f hb ((Ksub n).mul_mem d.2 (ort_mem g)), indExt]
  have hbc : borelChar ν b = borelChar ν (tri g) := by
    unfold borelChar
    exact Finset.prod_congr rfl fun i _ => by rw [hdiag i]
  rw [hbc]
  have hfk : f ⟨(d : RealG n) * ort g, (Ksub n).mul_mem d.2 (ort_mem g)⟩ =
      f (d * ⟨ort g, ort_mem g⟩) := rfl
  rw [hfk, hf d s hs ⟨ort g, ort_mem g⟩]
  ring

def IsSmoothK {n : ℕ} (f : Ksub n → ℂ) : Prop := ArchSmooth (flatExt f)

theorem smooth_borelChar_tri {n : ℕ} (ν : Fin n → ℂ) :
    ArchSmooth (fun g : RealG n => borelChar ν (tri g)) := by
  have hcd : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      borelChar ν (tri (asGL M))) (Selberg.Automorphic.Arch.unitSet n) := by
    unfold borelChar
    refine contDiffOn_prod fun i _ => ?_
    have hpos : ∀ M ∈ Selberg.Automorphic.Arch.unitSet n,
        (tri (asGL M) : RM n) i i ≠ 0 := fun M _ => ((tri_mem (asGL M)).2 i).ne'
    have hlog : ContDiffOn ℝ ∞ (fun M => Real.log ((tri (asGL M) : RM n) i i))
        (Selberg.Automorphic.Arch.unitSet n) :=
      (iw_smooth i).1.log hpos
    exact Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog))
  refine hcd.congr fun M hM => ?_
  have hu : IsUnit (Matrix.of M) := hM
  simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, asGL]

theorem smooth_indExt {n : ℕ} (ν : Fin n → ℂ) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    ArchSmooth (indExt ν f) := by
  have h1 := smooth_borelChar_tri ν
  have hmul : ContDiffOn ℝ ∞ (fun M => Selberg.Automorphic.Arch.ext (fun g => borelChar ν (tri g)) M *
      Selberg.Automorphic.Arch.ext (flatExt f) M) (Selberg.Automorphic.Arch.unitSet n) :=
    h1.mul hf
  refine hmul.congr fun M hM => ?_
  have hu : IsUnit (Matrix.of M) := hM
  simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, indExt, flatExt]

theorem smooth_rightMul {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V) (h : RealG n) :
    ArchSmooth (fun g => V (g * h)) := by
  let L : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun M =>
    Selberg.Automorphic.Arch.toMat (Matrix.of M * (h : RM n))
  have hL : ContDiff ℝ ∞ L := Selberg.Automorphic.Arch.contDiff_mulRight (h : RM n)
  have hmaps : MapsTo L (Selberg.Automorphic.Arch.unitSet n) (Selberg.Automorphic.Arch.unitSet n) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    exact hu.mul h.isUnit
  refine (hV.comp hL.contDiffOn hmaps).congr fun M hM => ?_
  have hu : IsUnit (Matrix.of M) := hM
  have hu' : IsUnit (Matrix.of (L M)) := hmaps hM
  simp only [Selberg.Automorphic.Arch.ext, Function.comp_apply, hu, hu', ↓reduceDIte]
  congr 1
  apply Units.ext
  rfl

theorem continuous_of_archSmooth {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V) : Continuous V := by
  have hcont : ContinuousOn (Selberg.Automorphic.Arch.ext V) (Selberg.Automorphic.Arch.unitSet n) :=
    hV.continuousOn
  have htoMat : Continuous (fun g : RealG n => Selberg.Automorphic.Arch.toMat (g : RM n)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_entry i j
  have heq : V = Selberg.Automorphic.Arch.ext V ∘ fun g : RealG n =>
      Selberg.Automorphic.Arch.toMat (g : RM n) := by
    funext g
    exact (Selberg.Automorphic.Arch.ext_toMat V g).symm
  rw [heq]
  exact hcont.comp_continuous htoMat fun g => Selberg.Automorphic.Arch.toMat_mem g

structure IndSpace (n : ℕ) (ε : Fin n → Bool) where
  toFun : Ksub n → ℂ
  smooth : IsSmoothK toFun
  signEquiv : SignEquiv ε toFun

instance {n : ℕ} {ε : Fin n → Bool} : CoeFun (IndSpace n ε) (fun _ => Ksub n → ℂ) :=
  ⟨IndSpace.toFun⟩

@[ext]
theorem IndSpace.ext {n : ℕ} {ε : Fin n → Bool} {f g : IndSpace n ε}
    (h : ∀ k, f k = g k) : f = g := by
  cases f; cases g; simp only [IndSpace.mk.injEq]; exact funext h

instance {n : ℕ} {ε : Fin n → Bool} : Zero (IndSpace n ε) where
  zero :=
    { toFun := 0
      smooth := by
        have : flatExt (0 : Ksub n → ℂ) = 0 := rfl
        rw [IsSmoothK, this]
        exact (contDiffOn_const (c := (0 : ℂ))).congr fun M hM => by
          have hu : IsUnit (Matrix.of M) := hM
          simp [Selberg.Automorphic.Arch.ext, hu]
      signEquiv := fun _ _ _ _ => by simp }

instance {n : ℕ} {ε : Fin n → Bool} : Add (IndSpace n ε) where
  add f g :=
    { toFun := fun k => f k + g k
      smooth := by
        refine (f.smooth.add g.smooth).congr fun M hM => ?_
        have hu : IsUnit (Matrix.of M) := hM
        simp [Selberg.Automorphic.Arch.ext, hu, flatExt]
      signEquiv := fun d s hs k => by
        simp only [f.signEquiv d s hs k, g.signEquiv d s hs k]; ring }

instance {n : ℕ} {ε : Fin n → Bool} : Neg (IndSpace n ε) where
  neg f :=
    { toFun := fun k => -f k
      smooth := by
        refine f.smooth.neg.congr fun M hM => ?_
        have hu : IsUnit (Matrix.of M) := hM
        simp [Selberg.Automorphic.Arch.ext, hu, flatExt]
      signEquiv := fun d s hs k => by
        simp only [f.signEquiv d s hs k]; ring }

instance {n : ℕ} {ε : Fin n → Bool} : Sub (IndSpace n ε) where
  sub f g :=
    { toFun := fun k => f k - g k
      smooth := by
        refine (f.smooth.sub g.smooth).congr fun M hM => ?_
        have hu : IsUnit (Matrix.of M) := hM
        simp [Selberg.Automorphic.Arch.ext, hu, flatExt]
      signEquiv := fun d s hs k => by
        simp only [f.signEquiv d s hs k, g.signEquiv d s hs k]; ring }

instance {n : ℕ} {ε : Fin n → Bool} : SMul ℂ (IndSpace n ε) where
  smul c f :=
    { toFun := fun k => c * f k
      smooth := by
        refine ((contDiffOn_const (c := c)).mul f.smooth).congr fun M hM => ?_
        have hu : IsUnit (Matrix.of M) := hM
        simp [Selberg.Automorphic.Arch.ext, hu, flatExt]
      signEquiv := fun d s hs k => by
        simp only [f.signEquiv d s hs k]; ring }

instance {n : ℕ} {ε : Fin n → Bool} : AddCommGroup (IndSpace n ε) where
  add_assoc _ _ _ := IndSpace.ext fun _ => add_assoc _ _ _
  zero_add _ := IndSpace.ext fun _ => zero_add _
  add_zero _ := IndSpace.ext fun _ => add_zero _
  neg_add_cancel _ := IndSpace.ext fun _ => neg_add_cancel _
  add_comm _ _ := IndSpace.ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := IndSpace.ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {n : ℕ} {ε : Fin n → Bool} : Module ℂ (IndSpace n ε) where
  one_smul _ := IndSpace.ext fun _ => one_mul _
  mul_smul _ _ _ := IndSpace.ext fun _ => mul_assoc _ _ _
  smul_zero _ := IndSpace.ext fun _ => mul_zero _
  smul_add _ _ _ := IndSpace.ext fun _ => mul_add _ _ _
  add_smul _ _ _ := IndSpace.ext fun _ => add_mul _ _ _
  zero_smul _ := IndSpace.ext fun _ => zero_mul _

def indRight {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (h : RealG n) (f : IndSpace n ε) :
    IndSpace n ε where
  toFun k := indExt ν f.toFun ((k : RealG n) * h)
  smooth := by
    have hs := smooth_rightMul (smooth_indExt ν f.smooth) h
    have hflat : flatExt (fun k : Ksub n => indExt ν f.toFun ((k : RealG n) * h)) =
        fun g : RealG n => (borelChar ν (tri g))⁻¹ * indExt ν f.toFun (g * h) := by
      funext g
      unfold flatExt
      have h1 : indExt ν f.toFun (g * h) = borelChar ν (tri g) * indExt ν f.toFun (ort g * h) := by
        conv_lhs => rw [split_real g, mul_assoc]
        exact indExt_b ν f.toFun (tri_mem g) (ort g * h)
      have hne : borelChar ν (tri g) ≠ 0 := by
        unfold borelChar
        exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
      rw [h1, inv_mul_cancel_left₀ hne]
    rw [IsSmoothK, hflat]
    have hinv : ArchSmooth (fun g : RealG n => (borelChar ν (tri g))⁻¹) := by
      have h1 := smooth_borelChar_tri ν
      refine (h1.inv fun M hM => ?_).congr fun M hM => ?_
      · have hu : IsUnit (Matrix.of M) := hM
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
        unfold borelChar
        exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _
      · have hu : IsUnit (Matrix.of M) := hM
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, Pi.inv_apply]
    refine (hinv.mul hs).congr fun M hM => ?_
    have hu : IsUnit (Matrix.of M) := hM
    simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
  signEquiv := fun d s hs k => by
    change indExt ν f.toFun (((d : RealG n) * (k : RealG n)) * h) =
      signChar ε s * indExt ν f.toFun ((k : RealG n) * h)
    rw [mul_assoc]
    exact indExt_sign ν f.signEquiv hs ((k : RealG n) * h)

theorem indExt_indRight {n : ℕ} {ε : Fin n → Bool} (ν : Fin n → ℂ) (h : RealG n)
    (f : IndSpace n ε) (g : RealG n) :
    indExt ν (indRight ν h f).toFun g = indExt ν f.toFun (g * h) := by
  conv_rhs => rw [split_real g, mul_assoc, indExt_b ν f.toFun (tri_mem g)]
  rfl

def soBasis (n : ℕ) (p : Fin n × Fin n) : RM n :=
  Matrix.single p.1 p.2 (1 : ℝ) - Matrix.single p.2 p.1 (1 : ℝ)

def lieIter {n : ℕ} (L : List (Fin n × Fin n)) (V : RealG n → ℂ) : RealG n → ℂ :=
  L.foldr (fun p acc => ArchR (soBasis n p) acc) V

theorem smooth_lieIter {n : ℕ} (L : List (Fin n × Fin n)) {V : RealG n → ℂ} (hV : ArchSmooth V) :
    ArchSmooth (lieIter L V) := by
  induction L with
  | nil => exact hV
  | cons p L ih => exact Selberg.Automorphic.Arch.smooth_R ih (soBasis n p)

abbrev SoWord (n m : ℕ) := (r : Fin (m + 1)) × (Fin r.val → Fin n × Fin n)

def lieWord {n m : ℕ} (w : SoWord n m) (V : RealG n → ℂ) : RealG n → ℂ :=
  lieIter (List.ofFn w.2) V

def supK {n : ℕ} (V : RealG n → ℂ) : ℝ :=
  sSup (Set.range fun k : Ksub n => ‖V (k : RealG n)‖)

def cmNorm {n : ℕ} (m : ℕ) (f : Ksub n → ℂ) : ℝ :=
  ∑ w : SoWord n m, supK (lieWord w (flatExt f))

theorem bddAbove_range_norm_K {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V) :
    BddAbove (Set.range fun k : Ksub n => ‖V (k : RealG n)‖) := by
  have hc : Continuous fun k : Ksub n => ‖V (k : RealG n)‖ :=
    ((continuous_of_archSmooth hV).comp continuous_subtype_val).norm
  exact (isCompact_univ.image hc).bddAbove.mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, Set.mem_univ k, rfl⟩)

theorem norm_le_supK {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V) (k : Ksub n) :
    ‖V (k : RealG n)‖ ≤ supK V :=
  le_csSup (bddAbove_range_norm_K hV) ⟨k, rfl⟩

theorem supK_nonneg {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V) : 0 ≤ supK V :=
  (norm_nonneg _).trans (norm_le_supK hV 1)

theorem cmNorm_nonneg {n : ℕ} (m : ℕ) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    0 ≤ cmNorm m f :=
  Finset.sum_nonneg fun _ _ => supK_nonneg (smooth_lieIter _ hf)

theorem norm_lieWord_le_cmNorm {n : ℕ} (m : ℕ) {f : Ksub n → ℂ} (hf : IsSmoothK f)
    (w : SoWord n m) (k : Ksub n) :
    ‖lieWord w (flatExt f) (k : RealG n)‖ ≤ cmNorm m f :=
  (norm_le_supK (smooth_lieIter _ hf) k).trans
    (Finset.single_le_sum (f := fun w : SoWord n m => supK (lieWord w (flatExt f)))
      (fun _ _ => supK_nonneg (smooth_lieIter _ hf)) (Finset.mem_univ w))

theorem norm_apply_le_cmNorm {n : ℕ} (m : ℕ) {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    ‖f k‖ ≤ cmNorm m f := by
  let w0 : SoWord n m := ⟨⟨0, Nat.zero_lt_succ m⟩, Fin.elim0⟩
  have h := norm_lieWord_le_cmNorm m hf w0 k
  simpa [w0, lieWord, lieIter, flatExt_k] using h

theorem cmNorm_mono {n : ℕ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    cmNorm m₁ f ≤ cmNorm m₂ f := by
  let emb : SoWord n m₁ ↪ SoWord n m₂ :=
    ⟨fun w => ⟨⟨w.1.val, by omega⟩, w.2⟩, by
      rintro ⟨⟨r₁, h₁⟩, a₁⟩ ⟨⟨r₂, h₂⟩, a₂⟩ h
      simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      congr
      exact eq_of_heq h2⟩
  have h1 : cmNorm m₁ f = ∑ w ∈ Finset.univ.map emb, supK (lieWord w (flatExt f)) := by
    rw [Finset.sum_map]
    rfl
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg fun w => supK_nonneg (smooth_lieIter _ hf)

def j0 {n : ℕ} (j : Fin (n - 1)) : Fin n := ⟨j.val, by omega⟩

def j1 {n : ℕ} (j : Fin (n - 1)) : Fin n := ⟨j.val + 1, by omega⟩

theorem j0_lt_j1 {n : ℕ} (j : Fin (n - 1)) : j0 j < j1 j := by
  simp [j0, j1, Fin.lt_def]

theorem j0_ne_j1 {n : ℕ} (j : Fin (n - 1)) : j0 j ≠ j1 j := (j0_lt_j1 j).ne

def emb2Mat {n : ℕ} (j : Fin (n - 1)) (A : RM 2) : RM n :=
  Matrix.of fun a b =>
    if a = j0 j then (if b = j0 j then A 0 0 else if b = j1 j then A 0 1 else 0)
    else if a = j1 j then (if b = j0 j then A 1 0 else if b = j1 j then A 1 1 else 0)
    else if a = b then 1 else 0

theorem emb2Mat_one {n : ℕ} (j : Fin (n - 1)) : emb2Mat j 1 = 1 := by
  ext a b
  have hne := j0_ne_j1 j
  unfold emb2Mat
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases ha0 : a = j0 j <;> by_cases ha1 : a = j1 j <;>
    by_cases hb0 : b = j0 j <;> by_cases hb1 : b = j1 j <;>
    simp_all [eq_comm]

theorem emb2Mat_mul {n : ℕ} (j : Fin (n - 1)) (A B : RM 2) :
    emb2Mat j (A * B) = emb2Mat j A * emb2Mat j B := by
  have hne := j0_ne_j1 j
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha0 : a = j0 j
  · subst ha0
    rw [Finset.sum_eq_add (j0 j) (j1 j) hne
      (fun k _ hk => by simp [emb2Mat, hk.1, hk.2]) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hb0 : b = j0 j
    · subst hb0
      simp [emb2Mat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hb1 : b = j1 j
      · subst hb1
        simp [emb2Mat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [emb2Mat, hne.symm, hb0, hb1]
  · by_cases ha1 : a = j1 j
    · subst ha1
      rw [Finset.sum_eq_add (j0 j) (j1 j) hne
        (fun k _ hk => by simp [emb2Mat, hne.symm, hk.1, hk.2]) (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hb0 : b = j0 j
      · subst hb0
        simp [emb2Mat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hb1 : b = j1 j
        · subst hb1
          simp [emb2Mat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [emb2Mat, hne.symm, hb0, hb1]
    · rw [Finset.sum_eq_single a]
      · simp [emb2Mat, ha0, ha1]
      · intro k _ hka
        simp [emb2Mat, ha0, ha1, hka.symm]
      · simp

theorem emb2Mat_transpose {n : ℕ} (j : Fin (n - 1)) (A : RM 2) :
    (emb2Mat j A)ᵀ = emb2Mat j Aᵀ := by
  have hne := j0_ne_j1 j
  ext a b
  simp only [transpose_apply, emb2Mat, Matrix.of_apply]
  by_cases ha0 : a = j0 j <;> by_cases ha1 : a = j1 j <;>
    by_cases hb0 : b = j0 j <;> by_cases hb1 : b = j1 j <;>
    simp_all [eq_comm]

def emb2 {n : ℕ} (j : Fin (n - 1)) : RealG 2 →* RealG n where
  toFun g :=
    { val := emb2Mat j g.val
      inv := emb2Mat j g.inv
      val_inv := by rw [← emb2Mat_mul, g.val_inv, emb2Mat_one]
      inv_val := by rw [← emb2Mat_mul, g.inv_val, emb2Mat_one] }
  map_one' := Units.ext (emb2Mat_one j)
  map_mul' a b := Units.ext (emb2Mat_mul j a.val b.val)

theorem emb2_mem_Ksub {n : ℕ} (j : Fin (n - 1)) {k : RealG 2} (hk : k ∈ Ksub 2) :
    emb2 j k ∈ Ksub n := by
  change (emb2Mat j (k : RM 2))ᵀ * emb2Mat j (k : RM 2) = 1
  rw [emb2Mat_transpose, ← emb2Mat_mul, hk, emb2Mat_one]

def emb2K {n : ℕ} (j : Fin (n - 1)) : Ksub 2 →* Ksub n where
  toFun k := ⟨emb2 j k.1, emb2_mem_Ksub j k.2⟩
  map_one' := Subtype.ext (map_one (emb2 j))
  map_mul' a b := Subtype.ext (map_mul (emb2 j) a.1 b.1)

theorem emb2_mem_Bsub {n : ℕ} (j : Fin (n - 1)) {b : RealG 2} (hb : b ∈ Bsub 2) :
    emb2 j b ∈ Bsub n := by
  have hne := j0_ne_j1 j
  have hlt := j0_lt_j1 j
  refine ⟨fun a c hca => ?_, fun a => ?_⟩
  · change emb2Mat j (b : RM 2) a c = 0
    unfold emb2Mat
    simp only [Matrix.of_apply]
    by_cases ha0 : a = j0 j
    · subst ha0
      have hc0 : c ≠ j0 j := ne_of_lt hca
      have hc1 : c ≠ j1 j := ne_of_lt (lt_trans hca hlt)
      simp [hc0, hc1]
    · by_cases ha1 : a = j1 j
      · subst ha1
        by_cases hc0 : c = j0 j
        · subst hc0
          simp only [ha0, ↓reduceIte]
          exact hb.1 (by decide : (0 : Fin 2) < 1)
        · have hc1 : c ≠ j1 j := ne_of_lt hca
          simp [ha0, hc0, hc1]
      · have hac : a ≠ c := ne_of_gt hca
        simp [ha0, ha1, hac]
  · change 0 < emb2Mat j (b : RM 2) a a
    unfold emb2Mat
    simp only [Matrix.of_apply]
    by_cases ha0 : a = j0 j
    · subst ha0; simpa using hb.2 0
    · by_cases ha1 : a = j1 j
      · subst ha1; simpa [ha0] using hb.2 1
      · simp [ha0, ha1]

theorem borelChar_emb2 {n : ℕ} (j : Fin (n - 1)) (ν : Fin n → ℂ) {b : RealG 2} :
    borelChar ν (emb2 j b) =
      Complex.exp ((ν (j0 j) + (rhoVal n (j0 j) : ℂ)) * (Real.log ((b : RM 2) 0 0) : ℂ)) *
      Complex.exp ((ν (j1 j) + (rhoVal n (j1 j) : ℂ)) * (Real.log ((b : RM 2) 1 1) : ℂ)) := by
  have hne := j0_ne_j1 j
  unfold borelChar
  rw [Finset.prod_eq_mul (j0 j) (j1 j) hne
    (fun a _ ha => by
      have h1 : ((emb2 j b : RealG n) : RM n) a a = 1 := by
        change emb2Mat j (b : RM 2) a a = 1
        simp [emb2Mat, ha.1, ha.2]
      simp [h1])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  congr 1
  · have h0 : ((emb2 j b : RealG n) : RM n) (j0 j) (j0 j) = (b : RM 2) 0 0 := by
      change emb2Mat j (b : RM 2) (j0 j) (j0 j) = _
      simp [emb2Mat]
    rw [h0]
  · have h1 : ((emb2 j b : RealG n) : RM n) (j1 j) (j1 j) = (b : RM 2) 1 1 := by
      change emb2Mat j (b : RM 2) (j1 j) (j1 j) = _
      simp [emb2Mat, hne.symm]
    rw [h1]

def rot2Mat (θ : ℝ) : RM 2 := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rot2Mat_ortho (θ : ℝ) : (rot2Mat θ)ᵀ * rot2Mat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rot2Mat_mul (θ φ : ℝ) : rot2Mat θ * rot2Mat φ = rot2Mat (θ + φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rot2Mat_zero : rot2Mat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2Mat]

def rot2 (θ : ℝ) : RealG 2 :=
  ⟨rot2Mat θ, (rot2Mat θ)ᵀ, mul_eq_one_comm.mp (rot2Mat_ortho θ), rot2Mat_ortho θ⟩

def rot2K (θ : ℝ) : Ksub 2 := ⟨rot2 θ, rot2Mat_ortho θ⟩

theorem rot2K_mul (θ φ : ℝ) : rot2K θ * rot2K φ = rot2K (θ + φ) :=
  Subtype.ext (Units.ext (rot2Mat_mul θ φ))

theorem rot2K_zero : rot2K 0 = 1 :=
  Subtype.ext (Units.ext rot2Mat_zero)

theorem rot2K_neg (θ : ℝ) : rot2K (-θ) = (rot2K θ)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [rot2K_mul, add_neg_cancel, rot2K_zero])).symm

def w2Mat : RM 2 := !![0, 1; 1, 0]

def w2'Mat : RM 2 := !![0, -1; 1, 0]

theorem w2Mat_ortho : w2Matᵀ * w2Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w2Mat, Matrix.mul_apply, Fin.sum_univ_two]

theorem w2'Mat_eq_rot : w2'Mat = rot2Mat (Real.pi / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w2'Mat, rot2Mat]

def w2 : RealG 2 := ⟨w2Mat, w2Mat, by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w2Mat, Matrix.mul_apply, Fin.sum_univ_two], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [w2Mat, Matrix.mul_apply, Fin.sum_univ_two]⟩

def w2K : Ksub 2 := ⟨w2, w2Mat_ortho⟩

def w2'K : Ksub 2 := rot2K (Real.pi / 2)

def u2Mat (x : ℝ) : RM 2 := !![1, x; 0, 1]

def u2 (x : ℝ) : RealG 2 where
  val := u2Mat x
  inv := u2Mat (-x)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u2Mat, Matrix.mul_apply, Fin.sum_univ_two]

def d2Neg0Mat : RM 2 := !![-1, 0; 0, 1]

def d2Neg0K : Ksub 2 :=
  ⟨⟨d2Neg0Mat, d2Neg0Mat, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [d2Neg0Mat, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [d2Neg0Mat, Matrix.mul_apply, Fin.sum_univ_two]⟩,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [d2Neg0Mat, Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem w2_eq_d2Neg0_mul_w2' : (w2K : RealG 2) = (d2Neg0K : RealG 2) * (w2'K : RealG 2) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w2K, w2, w2Mat, d2Neg0K, d2Neg0Mat, w2'K, rot2K, rot2, rot2Mat, Matrix.mul_apply, Fin.sum_univ_two]

def b2IwMat (x : ℝ) : RM 2 :=
  !![(Real.sqrt (1 + x ^ 2))⁻¹, -x * (Real.sqrt (1 + x ^ 2))⁻¹; 0, Real.sqrt (1 + x ^ 2)]

def b2Iw (x : ℝ) : RealG 2 where
  val := b2IwMat x
  inv := !![Real.sqrt (1 + x ^ 2), x * (Real.sqrt (1 + x ^ 2))⁻¹; 0, (Real.sqrt (1 + x ^ 2))⁻¹]
  val_inv := by
    have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b2IwMat, Matrix.mul_apply, Fin.sum_univ_two, hs]
    · field_simp [hs]; ring
  inv_val := by
    have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b2IwMat, Matrix.mul_apply, Fin.sum_univ_two, hs]
    · field_simp [hs]; ring

theorem b2Iw_mem_Bsub (x : ℝ) : b2Iw x ∈ Bsub 2 := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (by decide)
    · simp [b2Iw, b2IwMat]
    · exact absurd hij (lt_irrefl _)
  · fin_cases i
    · change 0 < (Real.sqrt (1 + x ^ 2))⁻¹
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    · change 0 < Real.sqrt (1 + x ^ 2)
      exact Real.sqrt_pos.mpr (by positivity)

def arccotR (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

theorem sin_arccotR (x : ℝ) : Real.sin (arccotR x) = (Real.sqrt (1 + x ^ 2))⁻¹ := by
  rw [arccotR, Real.sin_pi_div_two_sub, Real.cos_arctan, one_div]

theorem cos_arccotR (x : ℝ) : Real.cos (arccotR x) = x * (Real.sqrt (1 + x ^ 2))⁻¹ := by
  rw [arccotR, Real.cos_pi_div_two_sub, Real.sin_arctan, div_eq_mul_inv]

theorem w2'_mul_u2_iwasawa (x : ℝ) :
    (w2'K : RealG 2) * u2 x = b2Iw x * (rot2K (arccotR x) : RealG 2) := by
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w2'K, rot2K, rot2, rot2Mat, u2, u2Mat, b2Iw, b2IwMat,
      sin_arccotR, cos_arccotR, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hs]; ring
  · field_simp [hs]; linarith [hsq]
  · field_simp [hs]
  · field_simp [hs]

def sPerm {n : ℕ} (j : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (j0 j) (j1 j)

def permAct {n : ℕ} {α : Type*} (w : Equiv.Perm (Fin n)) (v : Fin n → α) : Fin n → α :=
  fun i => v (w⁻¹ i)

def pairParity {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) : ℕ :=
  (xor (ε a) (ε b)).toNat

def relParity {n : ℕ} (ε : Fin n → Bool) (j : Fin (n - 1)) : ℕ :=
  pairParity ε (j0 j) (j1 j)

theorem indExt_emb2_w2'_u2 {n : ℕ} (j : Fin (n - 1)) (ν : Fin n → ℂ) (f : Ksub n → ℂ)
    (x : ℝ) (k : Ksub n) :
    indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)) =
      Complex.exp (-((ν (j0 j) - ν (j1 j) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
        f (emb2K j (rot2K (arccotR x)) * k) := by
  rw [w2'_mul_u2_iwasawa, map_mul, mul_assoc]
  have hB : emb2 j (b2Iw x) ∈ Bsub n := emb2_mem_Bsub j (b2Iw_mem_Bsub x)
  have hK : emb2 j (rot2K (arccotR x) : RealG 2) * (k : RealG n) ∈ Ksub n :=
    (Ksub n).mul_mem (emb2_mem_Ksub j (rot2K (arccotR x)).2) k.2
  rw [indExt_iw ν f hB hK, borelChar_emb2 j ν]
  congr 1
  have h0 : ((b2Iw x : RealG 2) : RM 2) 0 0 = (Real.sqrt (1 + x ^ 2))⁻¹ := rfl
  have h1 : ((b2Iw x : RealG 2) : RM 2) 1 1 = Real.sqrt (1 + x ^ 2) := rfl
  rw [h0, h1, Real.log_inv, Real.log_sqrt (by positivity), Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_ofNat, ← Complex.exp_add]
  congr 1
  have hrho : (rhoVal n (j0 j) : ℂ) - (rhoVal n (j1 j) : ℂ) = 1 := by
    have := rhoVal_step j
    exact_mod_cast this
  linear_combination -(Real.log (1 + x ^ 2) : ℂ) / 2 * hrho

theorem soBasis_skew {n : ℕ} (p : Fin n × Fin n) : (soBasis n p)ᵀ = -soBasis n p := by
  ext a b
  simp only [transpose_apply, soBasis, Matrix.sub_apply, Matrix.neg_apply, Matrix.single_apply,
    neg_sub]
  congr 1 <;> exact if_congr and_comm rfl rfl

theorem expGL_mem_Ksub_of_skew {n : ℕ} {X : RM n} (hX : Xᵀ = -X) : expGL X ∈ Ksub n := by
  change (NormedSpace.exp X)ᵀ * NormedSpace.exp X = 1
  rw [← Matrix.exp_transpose, hX, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp X))

theorem lieIter_eq_on_Ksub {n : ℕ} (L : List (Fin n × Fin n)) {V W : RealG n → ℂ}
    (h : ∀ k : Ksub n, V k = W k) : ∀ k : Ksub n, lieIter L V k = lieIter L W k := by
  induction L with
  | nil => exact h
  | cons p L ih =>
    intro k
    simp only [lieIter, List.foldr_cons, ArchR, Selberg.Automorphic.Arch.R]
    congr 1
    funext t
    have hsk : (t • soBasis n p)ᵀ = -(t • soBasis n p) := by
      rw [transpose_smul, soBasis_skew p, smul_neg]
    have hmem : (k : RealG n) * expGL (t • soBasis n p) ∈ Ksub n :=
      (Ksub n).mul_mem k.2 (expGL_mem_Ksub_of_skew hsk)
    exact ih ⟨(k : RealG n) * expGL (t • soBasis n p), hmem⟩

def rot2X {n : ℕ} (j : Fin (n - 1)) : RM n := -soBasis n (j0 j, j1 j)

theorem rot2X_skew {n : ℕ} (j : Fin (n - 1)) : (rot2X j)ᵀ = -rot2X j := by
  unfold rot2X
  rw [transpose_neg, soBasis_skew]

theorem rot2X_apply {n : ℕ} (j : Fin (n - 1)) (a l : Fin n) :
    rot2X j a l = (if a = j0 j ∧ l = j1 j then (-1 : ℝ) else 0) +
      (if a = j1 j ∧ l = j0 j then (1 : ℝ) else 0) := by
  have hne := j0_ne_j1 j
  simp only [rot2X, soBasis, Matrix.neg_apply, Matrix.sub_apply, Matrix.single_apply, neg_sub]
  by_cases ha0 : a = j0 j
  · subst ha0
    by_cases hl1 : l = j1 j
    · subst hl1; simp [hne, hne.symm]
    · simp [hne, hne.symm, hl1, Ne.symm hl1]
  · by_cases ha1 : a = j1 j
    · subst ha1
      by_cases hl0 : l = j0 j
      · subst hl0; simp [hne, hne.symm]
      · simp [hne, hne.symm, hl0, Ne.symm hl0]
    · simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1]

theorem hasDerivAt_emb2_rot2_mul {n : ℕ} (j : Fin (n - 1)) (g : RealG n) :
    HasDerivAt (fun θ : ℝ => Selberg.Automorphic.Arch.toMat
        ((emb2 j (rot2 θ) * g : RealG n) : RM n))
      (Selberg.Automorphic.Arch.toMat (rot2X j * (g : RM n))) 0 := by
  have hne := j0_ne_j1 j
  rw [hasDerivAt_pi]
  intro a
  rw [hasDerivAt_pi]
  intro b
  simp only [Selberg.Automorphic.Arch.toMat, Units.val_mul, Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun l _ => ?_
  refine HasDerivAt.mul_const ?_ ((g : RM n) l b)
  change HasDerivAt (fun θ : ℝ => emb2Mat j (rot2Mat θ) a l) (rot2X j a l) 0
  rw [rot2X_apply]
  unfold emb2Mat
  simp only [Matrix.of_apply]
  by_cases ha0 : a = j0 j
  · subst ha0
    by_cases hl0 : l = j0 j
    · subst hl0
      have heq : (fun θ : ℝ => if j0 j = j0 j then
          (if j0 j = j0 j then rot2Mat θ 0 0 else if j0 j = j1 j then rot2Mat θ 0 1 else 0)
          else if j0 j = j1 j then
            (if j0 j = j0 j then rot2Mat θ 1 0 else if j0 j = j1 j then rot2Mat θ 1 1 else 0)
          else if j0 j = j0 j then 1 else 0) = Real.cos := by
        funext θ; simp [rot2Mat]
      rw [heq]
      simpa [hne, hne.symm] using Real.hasDerivAt_cos (0 : ℝ)
    · by_cases hl1 : l = j1 j
      · subst hl1
        have heq : (fun θ : ℝ => if j0 j = j0 j then
            (if j1 j = j0 j then rot2Mat θ 0 0 else if j1 j = j1 j then rot2Mat θ 0 1 else 0)
            else if j0 j = j1 j then
              (if j1 j = j0 j then rot2Mat θ 1 0 else if j1 j = j1 j then rot2Mat θ 1 1 else 0)
            else if j0 j = j1 j then 1 else 0) = -Real.sin := by
          funext θ; simp [rot2Mat, hne.symm]
        rw [heq]
        simpa [hne] using (Real.hasDerivAt_sin (0 : ℝ)).neg
      · have heq : (fun θ : ℝ => if j0 j = j0 j then
            (if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0)
            else if j0 j = j1 j then
              (if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0)
            else if j0 j = l then 1 else 0) = fun _ => 0 := by
          funext θ; simp [hl0, hl1]
        rw [heq]
        simpa [hl0, hl1] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · by_cases ha1 : a = j1 j
    · subst ha1
      by_cases hl0 : l = j0 j
      · subst hl0
        have heq : (fun θ : ℝ => if j1 j = j0 j then
            (if j0 j = j0 j then rot2Mat θ 0 0 else if j0 j = j1 j then rot2Mat θ 0 1 else 0)
            else if j1 j = j1 j then
              (if j0 j = j0 j then rot2Mat θ 1 0 else if j0 j = j1 j then rot2Mat θ 1 1 else 0)
            else if j1 j = j0 j then 1 else 0) = Real.sin := by
          funext θ; simp [rot2Mat, hne.symm]
        rw [heq]
        simpa [hne.symm] using Real.hasDerivAt_sin (0 : ℝ)
      · by_cases hl1 : l = j1 j
        · subst hl1
          have heq : (fun θ : ℝ => if j1 j = j0 j then
              (if j1 j = j0 j then rot2Mat θ 0 0 else if j1 j = j1 j then rot2Mat θ 0 1 else 0)
              else if j1 j = j1 j then
                (if j1 j = j0 j then rot2Mat θ 1 0 else if j1 j = j1 j then rot2Mat θ 1 1 else 0)
              else if j1 j = j1 j then 1 else 0) = Real.cos := by
            funext θ; simp [rot2Mat, hne.symm]
          rw [heq]
          simpa [hne, hne.symm] using Real.hasDerivAt_cos (0 : ℝ)
        · have heq : (fun θ : ℝ => if j1 j = j0 j then
              (if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0)
              else if j1 j = j1 j then
                (if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0)
              else if j1 j = l then 1 else 0) = fun _ => 0 := by
            funext θ; simp [hne.symm, hl0, hl1]
          rw [heq]
          simpa [hl0, hl1] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have heq : (fun θ : ℝ => if a = j0 j then
          (if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0)
          else if a = j1 j then
            (if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0)
          else if a = l then 1 else 0) = fun _ => if a = l then 1 else 0 := by
        funext θ; simp [ha0, ha1]
      rw [heq]
      simpa [ha0, ha1] using hasDerivAt_const (0 : ℝ) (if a = l then (1 : ℝ) else 0)

def leftRotDeriv {n : ℕ} (j : Fin (n - 1)) (V : RealG n → ℂ) (g : RealG n) : ℂ :=
  deriv (fun θ : ℝ => V (emb2 j (rot2 θ) * g)) 0

theorem hasDerivAt_leftRotDeriv {n : ℕ} (j : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V)
    (g : RealG n) :
    HasDerivAt (fun θ : ℝ => V (emb2 j (rot2 θ) * g))
      (fderiv ℝ (Selberg.Automorphic.Arch.ext V) (Selberg.Automorphic.Arch.toMat (g : RM n))
        (Selberg.Automorphic.Arch.toMat (rot2X j * (g : RM n)))) 0 := by
  have hd : DifferentiableAt ℝ (Selberg.Automorphic.Arch.ext V)
      (Selberg.Automorphic.Arch.toMat (g : RM n)) :=
    (hV.contDiffAt (Selberg.Automorphic.Arch.isOpen_unitSet.mem_nhds
      (Selberg.Automorphic.Arch.toMat_mem g))).differentiableAt (by simp)
  have hfun : (fun θ : ℝ => V (emb2 j (rot2 θ) * g)) =
      Selberg.Automorphic.Arch.ext V ∘ fun θ : ℝ =>
        Selberg.Automorphic.Arch.toMat ((emb2 j (rot2 θ) * g : RealG n) : RM n) := by
    funext θ
    exact (Selberg.Automorphic.Arch.ext_toMat V (emb2 j (rot2 θ) * g)).symm
  have h0 : Selberg.Automorphic.Arch.toMat ((emb2 j (rot2 0) * g : RealG n) : RM n) =
      Selberg.Automorphic.Arch.toMat (g : RM n) := by
    have hr0 : rot2 0 = 1 := Units.ext rot2Mat_zero
    rw [hr0, map_one, one_mul]
  rw [hfun]
  rw [← h0] at hd
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_emb2_rot2_mul j g)
  rwa [h0] at hcomp

theorem leftRotDeriv_eq {n : ℕ} (j : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V)
    (g : RealG n) :
    leftRotDeriv j V g =
      fderiv ℝ (Selberg.Automorphic.Arch.ext V) (Selberg.Automorphic.Arch.toMat (g : RM n))
        (Selberg.Automorphic.Arch.toMat (rot2X j * (g : RM n))) :=
  (hasDerivAt_leftRotDeriv j hV g).deriv

theorem smooth_leftRotDeriv {n : ℕ} (j : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V) :
    ArchSmooth (leftRotDeriv j V) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (Selberg.Automorphic.Arch.ext V))
      (Selberg.Automorphic.Arch.unitSet n) :=
    hV.fderiv_of_isOpen Selberg.Automorphic.Arch.isOpen_unitSet (by simp)
  have hL : ContDiff ℝ ∞ fun M : Selberg.Automorphic.Arch.Mat n =>
      Selberg.Automorphic.Arch.toMat (rot2X j * Matrix.of M) := by
    unfold Selberg.Automorphic.Arch.toMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  refine (h1.clm_apply hL.contDiffOn).congr fun M hM => ?_
  have hu : IsUnit (Matrix.of M) := hM
  simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
  rw [leftRotDeriv_eq j hV hu.unit]
  rfl

theorem leftRotDeriv_comm_archR {n : ℕ} (j : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V)
    (Y : RM n) (g : RealG n) :
    ArchR Y (leftRotDeriv j V) g = leftRotDeriv j (ArchR Y V) g := by
  set G : Selberg.Automorphic.Arch.Mat n := Selberg.Automorphic.Arch.toMat (g : RM n)
  have hG : G ∈ Selberg.Automorphic.Arch.unitSet n := Selberg.Automorphic.Arch.toMat_mem g
  have hop : Selberg.Automorphic.Arch.unitSet n ∈ 𝓝 G :=
    Selberg.Automorphic.Arch.isOpen_unitSet.mem_nhds hG
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (Selberg.Automorphic.Arch.ext V))
      (Selberg.Automorphic.Arch.unitSet n) :=
    hV.fderiv_of_isOpen Selberg.Automorphic.Arch.isOpen_unitSet (by simp)
  have hDd : DifferentiableAt ℝ (fderiv ℝ (Selberg.Automorphic.Arch.ext V)) G :=
    (hD.contDiffAt hop).differentiableAt (by simp)
  let Lleft : Selberg.Automorphic.Arch.Mat n →L[ℝ] Selberg.Automorphic.Arch.Mat n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => Selberg.Automorphic.Arch.toMat (rot2X j * Matrix.of M)
        map_add' := fun A B => by
          funext a b; simp [Selberg.Automorphic.Arch.toMat, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c A => by
          funext a b; simp [Selberg.Automorphic.Arch.toMat, Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
  let Lright : Selberg.Automorphic.Arch.Mat n →L[ℝ] Selberg.Automorphic.Arch.Mat n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => Selberg.Automorphic.Arch.toMat (Matrix.of M * Y)
        map_add' := fun A B => by
          funext a b; simp [Selberg.Automorphic.Arch.toMat, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c A => by
          funext a b; simp [Selberg.Automorphic.Arch.toMat, Matrix.mul_apply, Finset.mul_sum, mul_assoc] }
  have h1 : ArchR Y (leftRotDeriv j V) g =
      fderiv ℝ (Selberg.Automorphic.Arch.ext V) G (Lleft (Lright G)) +
      fderiv ℝ (fderiv ℝ (Selberg.Automorphic.Arch.ext V)) G (Lright G) (Lleft G) := by
    change Selberg.Automorphic.Arch.R Y (leftRotDeriv j V) g = _
    rw [Selberg.Automorphic.Arch.R_eq (smooth_leftRotDeriv j hV) Y g]
    have hev : Selberg.Automorphic.Arch.ext (leftRotDeriv j V) =ᶠ[𝓝 G]
        fun M => fderiv ℝ (Selberg.Automorphic.Arch.ext V) M (Lleft M) := by
      filter_upwards [hop] with M hM
      have hu : IsUnit (Matrix.of M) := hM
      simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
      rw [leftRotDeriv_eq j hV hu.unit]
      rfl
    rw [hev.fderiv_eq]
    have hclm := hDd.hasFDerivAt.clm_apply (Lleft.hasFDerivAt (x := G))
    rw [hclm.fderiv]
    rfl
  have h2 : leftRotDeriv j (ArchR Y V) g =
      fderiv ℝ (Selberg.Automorphic.Arch.ext V) G (Lright (Lleft G)) +
      fderiv ℝ (fderiv ℝ (Selberg.Automorphic.Arch.ext V)) G (Lleft G) (Lright G) := by
    rw [leftRotDeriv_eq j (Selberg.Automorphic.Arch.smooth_R hV Y) g]
    have hev : Selberg.Automorphic.Arch.ext (ArchR Y V) =ᶠ[𝓝 G]
        fun M => fderiv ℝ (Selberg.Automorphic.Arch.ext V) M (Lright M) := by
      filter_upwards [hop] with M hM
      have hu : IsUnit (Matrix.of M) := hM
      simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
      change Selberg.Automorphic.Arch.R Y V hu.unit = _
      rw [Selberg.Automorphic.Arch.R_eq hV Y hu.unit]
      rfl
    rw [hev.fderiv_eq]
    have hclm := hDd.hasFDerivAt.clm_apply (Lright.hasFDerivAt (x := G))
    rw [hclm.fderiv]
    rfl
  have hassoc : Lleft (Lright G) = Lright (Lleft G) := by
    funext a b
    change (rot2X j * ((g : RM n) * Y)) a b = ((rot2X j * (g : RM n)) * Y) a b
    rw [Matrix.mul_assoc]
  have hsym : IsSymmSndFDerivAt ℝ (Selberg.Automorphic.Arch.ext V) G :=
    (hV.contDiffAt hop).isSymmSndFDerivAt (by simp)
  rw [h1, h2, hassoc, hsym]

theorem leftRotDeriv_comm_lieIter {n : ℕ} (j : Fin (n - 1)) (L : List (Fin n × Fin n))
    {V : RealG n → ℂ} (hV : ArchSmooth V) :
    lieIter L (leftRotDeriv j V) = leftRotDeriv j (lieIter L V) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [lieIter, List.foldr_cons] at ih ⊢
    rw [ih]
    funext g
    exact leftRotDeriv_comm_archR j (smooth_lieIter L hV) (soBasis n p) g

theorem skew_eq_sum_soBasis {n : ℕ} {Y : RM n} (hY : Yᵀ = -Y) :
    Y = ∑ a : Fin n, ∑ b : Fin n, ((1 / 2 : ℝ) * Y a b) • soBasis n (a, b) := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, soBasis, Matrix.sub_apply,
    Matrix.single_apply, mul_sub]
  simp_rw [Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin n, ∑ b : Fin n, 1 / 2 * Y a b * if a = i ∧ b = l then (1 : ℝ) else 0) =
      1 / 2 * Y i l := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · simp
  have h2 : (∑ a : Fin n, ∑ b : Fin n, 1 / 2 * Y a b * if b = i ∧ a = l then (1 : ℝ) else 0) =
      1 / 2 * Y l i := by
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · simp
  have hskew : Y l i = -Y i l := by
    have := congrFun (congrFun hY i) l
    simpa using this
  rw [h1, h2, hskew]
  ring

theorem leftRotDeriv_eq_sum_soBasis {n : ℕ} (j : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V)
    (k : Ksub n) :
    leftRotDeriv j V (k : RealG n) =
      ∑ a : Fin n, ∑ b : Fin n,
        (((1 / 2 : ℝ) * (((k : RealG n) : RM n)ᵀ * rot2X j * ((k : RealG n) : RM n)) a b) : ℂ) *
          ArchR (soBasis n (a, b)) V (k : RealG n) := by
  set K : RM n := ((k : RealG n) : RM n)
  set Y : RM n := Kᵀ * rot2X j * K
  have hKK : K * Kᵀ = 1 := mul_eq_one_comm.mp k.2
  have hKY : K * Y = rot2X j * K := by
    simp only [Y]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hKK, Matrix.one_mul]
  have hYskew : Yᵀ = -Y := by
    simp only [Y, transpose_mul, transpose_transpose, rot2X_skew j, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hR_Y : leftRotDeriv j V (k : RealG n) = ArchR Y V (k : RealG n) := by
    change leftRotDeriv j V (k : RealG n) = Selberg.Automorphic.Arch.R Y V (k : RealG n)
    rw [leftRotDeriv_eq j hV (k : RealG n), Selberg.Automorphic.Arch.R_eq hV Y (k : RealG n), hKY]
  rw [hR_Y]
  have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → RM n),
      Selberg.Automorphic.Arch.R (∑ a ∈ s, F a) V (k : RealG n) =
        ∑ a ∈ s, Selberg.Automorphic.Arch.R (F a) V (k : RealG n) := by
    intro s F
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [Selberg.Automorphic.Arch.R_eq hV 0 (k : RealG n), Matrix.mul_zero]
      exact map_zero _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Selberg.Automorphic.Arch.R_add hV, Pi.add_apply, ih]
  change Selberg.Automorphic.Arch.R Y V (k : RealG n) = _
  conv_lhs => rw [skew_eq_sum_soBasis hYskew]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Selberg.Automorphic.Arch.R_smul hV, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]

theorem abs_ortho_entry_le_one {n : ℕ} (k : Ksub n) (a b : Fin n) :
    |((k : RealG n) : RM n) a b| ≤ 1 := by
  have h := congrFun (congrFun (show ((k : RealG n) : RM n)ᵀ * ((k : RealG n) : RM n) = 1 from k.2) b) b
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hle : ((k : RealG n) : RM n) a b * ((k : RealG n) : RM n) a b ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun l => ((k : RealG n) : RM n)ᵀ b l * ((k : RealG n) : RM n) l b)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_conj_rot2X_le {n : ℕ} (j : Fin (n - 1)) (k : Ksub n) (a b : Fin n) :
    |(((k : RealG n) : RM n)ᵀ * rot2X j * ((k : RealG n) : RM n)) a b| ≤ 2 := by
  set K : RM n := ((k : RealG n) : RM n)
  have hne := j0_ne_j1 j
  have hex : (Kᵀ * rot2X j * K) a b =
      -K (j0 j) a * K (j1 j) b + K (j1 j) a * K (j0 j) b := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, transpose_apply, rot2X_apply]
    have hsplit : ∀ l : Fin n,
        (∑ x : Fin n, K x a * ((if x = j0 j ∧ l = j1 j then (-1 : ℝ) else 0) +
          (if x = j1 j ∧ l = j0 j then 1 else 0))) =
        (if l = j1 j then -K (j0 j) a else 0) + (if l = j0 j then K (j1 j) a else 0) := by
      intro l
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (j0 j)]
        · by_cases hl : l = j1 j <;> simp [hl]
        · intro x _ hx; simp [hx]
        · simp
      · rw [Finset.sum_eq_single (j1 j)]
        · by_cases hl : l = j0 j <;> simp [hl]
        · intro x _ hx; simp [hx]
        · simp
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (j1 j)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
    · rw [Finset.sum_eq_single (j0 j)]
      · simp
      · intro l _ hl; simp [hl]
      · simp
  rw [hex]
  have h1 := abs_ortho_entry_le_one k (j0 j) a
  have h2 := abs_ortho_entry_le_one k (j1 j) b
  have h3 := abs_ortho_entry_le_one k (j1 j) a
  have h4 := abs_ortho_entry_le_one k (j0 j) b
  calc |-K (j0 j) a * K (j1 j) b + K (j1 j) a * K (j0 j) b|
      ≤ |-K (j0 j) a * K (j1 j) b| + |K (j1 j) a * K (j0 j) b| := abs_add_le _ _
    _ = |K (j0 j) a| * |K (j1 j) b| + |K (j1 j) a| * |K (j0 j) b| := by
        rw [abs_mul, abs_neg, abs_mul]
    _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
        (mul_le_mul h3 h4 (abs_nonneg _) zero_le_one)
    _ = 2 := by norm_num

def leftRotK {n : ℕ} (j : Fin (n - 1)) (f : Ksub n → ℂ) (k : Ksub n) : ℂ :=
  leftRotDeriv j (flatExt f) (k : RealG n)

theorem isSmoothK_leftRotK {n : ℕ} (j : Fin (n - 1)) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    IsSmoothK (leftRotK j f) := by
  have hV : ArchSmooth (leftRotDeriv j (flatExt f)) := smooth_leftRotDeriv j hf
  have hflat : ∀ M ∈ Selberg.Automorphic.Arch.unitSet n,
      Selberg.Automorphic.Arch.ext (flatExt (leftRotK j f)) M =
        Selberg.Automorphic.Arch.ext (leftRotDeriv j (flatExt f))
          (Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n)) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    have has : asGL M = hu.unit := by simp [asGL, hu]
    rw [Selberg.Automorphic.Arch.ext_toMat (leftRotDeriv j (flatExt f)) (ort (asGL M))]
    simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, leftRotK, has]
  have hort_smooth : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n))
      (Selberg.Automorphic.Arch.unitSet n) := by
    rw [contDiffOn_pi]
    intro a
    rw [contDiffOn_pi]
    intro b
    exact (iw_smooth a).2 b
  have hmaps : MapsTo (fun M : Fin n → Fin n → ℝ =>
      Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n))
      (Selberg.Automorphic.Arch.unitSet n) (Selberg.Automorphic.Arch.unitSet n) := fun M _ =>
    Selberg.Automorphic.Arch.toMat_mem (ort (asGL M))
  exact (hV.comp hort_smooth hmaps).congr hflat

theorem norm_leftRotDeriv_le {n : ℕ} (j : Fin (n - 1)) {V : RealG n → ℂ} (hV : ArchSmooth V)
    (k : Ksub n) {B : ℝ} (hB : ∀ p : Fin n × Fin n, ‖ArchR (soBasis n p) V (k : RealG n)‖ ≤ B) :
    ‖leftRotDeriv j V (k : RealG n)‖ ≤ (n : ℝ) ^ 2 * B := by
  rw [leftRotDeriv_eq_sum_soBasis j hV k]
  calc ‖∑ a : Fin n, ∑ b : Fin n,
        (((1 / 2 : ℝ) * (((k : RealG n) : RM n)ᵀ * rot2X j * ((k : RealG n) : RM n)) a b) : ℂ) *
          ArchR (soBasis n (a, b)) V (k : RealG n)‖
      ≤ ∑ a : Fin n, ∑ b : Fin n,
        ‖(((1 / 2 : ℝ) * (((k : RealG n) : RM n)ᵀ * rot2X j * ((k : RealG n) : RM n)) a b) : ℂ) *
          ArchR (soBasis n (a, b)) V (k : RealG n)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, B := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        set cval : ℝ := (1 / 2 : ℝ) * (((k : RealG n) : RM n)ᵀ * rot2X j * ((k : RealG n) : RM n)) a b
        have hc : |cval| ≤ 1 := by
          simp only [cval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [abs_conj_rot2X_le j k a b]
        rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |cval| * ‖ArchR (soBasis n (a, b)) V (k : RealG n)‖
            ≤ 1 * B := mul_le_mul hc (hB (a, b)) (norm_nonneg _) zero_le_one
          _ = B := one_mul B
    _ = (n : ℝ) ^ 2 * B := by
        simp [sq, mul_assoc]

theorem cmNorm_leftRotK_le {n : ℕ} (j : Fin (n - 1)) (m : ℕ) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    cmNorm m (leftRotK j f) ≤ (Fintype.card (SoWord n m) : ℝ) * (n : ℝ) ^ 2 * cmNorm (m + 1) f := by
  unfold cmNorm
  have hterm : ∀ w : SoWord n m,
      supK (lieWord w (flatExt (leftRotK j f))) ≤ (n : ℝ) ^ 2 * cmNorm (m + 1) f := by
    intro w
    refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hKeq : lieWord w (flatExt (leftRotK j f)) (k : RealG n) =
        lieWord w (leftRotDeriv j (flatExt f)) (k : RealG n) :=
      lieIter_eq_on_Ksub _ (fun k' => by simp [flatExt_k, leftRotK]) k
    rw [hKeq, lieWord, leftRotDeriv_comm_lieIter j _ hf]
    refine norm_leftRotDeriv_le j (smooth_lieIter _ hf) k fun p => ?_
    let w' : SoWord n (m + 1) :=
      ⟨⟨w.1.val + 1, by omega⟩, Fin.cons p w.2⟩
    have hw' : ArchR (soBasis n p) (lieIter (List.ofFn w.2) (flatExt f)) =
        lieWord w' (flatExt f) := by
      simp [w', lieWord, lieIter, List.ofFn_succ]
    rw [hw']
    exact norm_lieWord_le_cmNorm (m + 1) hf w' k
  calc ∑ w : SoWord n m, supK (lieWord w (flatExt (leftRotK j f)))
      ≤ ∑ _w : SoWord n m, ((n : ℝ) ^ 2 * cmNorm (m + 1) f) :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = (Fintype.card (SoWord n m) : ℝ) * (n : ℝ) ^ 2 * cmNorm (m + 1) f := by
        simp [mul_assoc]

theorem isSmoothK_leftRotK_iter {n : ℕ} (j : Fin (n - 1)) (r : ℕ) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) : IsSmoothK ((leftRotK j)^[r] f) := by
  induction r generalizing f with
  | zero => exact hf
  | succ r ih => exact ih (isSmoothK_leftRotK j hf)

theorem exists_cmNorm_leftRotK_iter_le (n m r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin (n - 1)) (f : Ksub n → ℂ), IsSmoothK f →
      cmNorm m ((leftRotK j)^[r] f) ≤ C * cmNorm (m + r) f := by
  induction r generalizing m with
  | zero =>
    refine ⟨1, zero_le_one, fun _ f _ => ?_⟩
    simp
  | succ r ih =>
    obtain ⟨C, hC0, hC⟩ := ih (m + 1)
    let C₁ : ℝ := (Fintype.card (SoWord n m) : ℝ) * (n : ℝ) ^ 2
    refine ⟨C₁ * C, by positivity, fun j f hf => ?_⟩
    rw [Function.iterate_succ_apply']
    calc cmNorm m (leftRotK j ((leftRotK j)^[r] f))
        ≤ C₁ * cmNorm (m + 1) ((leftRotK j)^[r] f) :=
          cmNorm_leftRotK_le j m (isSmoothK_leftRotK_iter j r hf)
      _ ≤ C₁ * (C * cmNorm (m + 1 + r) f) :=
          mul_le_mul_of_nonneg_left (hC j f hf) (by positivity)
      _ = (C₁ * C) * cmNorm (m + (r + 1)) f := by
          rw [show m + 1 + r = m + (r + 1) by omega]; ring

theorem hasDerivAt_rotCurve {n : ℕ} (j : Fin (n - 1)) {f : Ksub n → ℂ} (hf : IsSmoothK f)
    (k : Ksub n) (u : ℝ) :
    HasDerivAt (fun θ : ℝ => f (emb2K j (rot2K θ) * k))
      (leftRotK j f (emb2K j (rot2K u) * k)) u := by
  have h1 := hasDerivAt_leftRotDeriv j hf ((emb2K j (rot2K u) * k : Ksub n) : RealG n)
  have hd : HasDerivAt (fun t : ℝ => flatExt f (emb2 j (rot2 t) * (emb2K j (rot2K u) * k : Ksub n)))
      (leftRotK j f (emb2K j (rot2K u) * k)) 0 := by
    rw [leftRotK, leftRotDeriv_eq j hf]
    exact h1
  have hsub : HasDerivAt (fun θ : ℝ => θ - u) 1 u := by
    simpa using (hasDerivAt_id u).sub_const u
  have hd' : HasDerivAt (fun t : ℝ => flatExt f (emb2 j (rot2 t) * (emb2K j (rot2K u) * k : Ksub n)))
      (leftRotK j f (emb2K j (rot2K u) * k)) (u - u) := by
    simpa [sub_self] using hd
  have hshift := HasDerivAt.scomp (h := fun θ : ℝ => θ - u) u hd' hsub
  simp only [one_smul] at hshift
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  simp only [Function.comp_apply]
  have hmul : emb2 j (rot2 (θ - u)) * ((emb2K j (rot2K u) * k : Ksub n) : RealG n) =
      ((emb2K j (rot2K θ) * k : Ksub n) : RealG n) := by
    have hr : rot2 (θ - u) * rot2 u = rot2 θ :=
      Units.ext (by rw [Units.val_mul]; exact (rot2Mat_mul (θ - u) u).trans (by rw [sub_add_cancel]; rfl))
    change emb2 j (rot2 (θ - u)) * (emb2 j (rot2 u) * (k : RealG n)) =
      emb2 j (rot2 θ) * (k : RealG n)
    rw [← mul_assoc, ← map_mul, hr]
  rw [hmul, flatExt_k]

theorem iteratedDeriv_rotCurve {n : ℕ} (j : Fin (n - 1)) (r : ℕ) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) (k : Ksub n) :
    iteratedDeriv r (fun θ : ℝ => f (emb2K j (rot2K θ) * k)) =
      fun u => (leftRotK j)^[r] f (emb2K j (rot2K u) * k) := by
  induction r generalizing f with
  | zero =>
    funext u; simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun θ : ℝ => f (emb2K j (rot2K θ) * k)) =
        fun u => leftRotK j f (emb2K j (rot2K u) * k) := by
      funext u
      exact (hasDerivAt_rotCurve j hf k u).deriv
    rw [hd, ih (isSmoothK_leftRotK j hf)]
    funext u
    rw [Function.iterate_succ_apply]

theorem contDiff_rotCurve {n : ℕ} (j : Fin (n - 1)) {f : Ksub n → ℂ} (hf : IsSmoothK f)
    (k : Ksub n) :
    ContDiff ℝ ∞ (fun θ : ℝ => f (emb2K j (rot2K θ) * k)) := by
  have hcurve : ContDiff ℝ ∞ (fun θ : ℝ =>
      Selberg.Automorphic.Arch.toMat (((emb2K j (rot2K θ) * k : Ksub n) : RealG n) : RM n)) := by
    rw [contDiff_pi]
    intro a
    rw [contDiff_pi]
    intro b
    simp only [Selberg.Automorphic.Arch.toMat, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    refine ContDiff.sum fun l _ => ContDiff.mul ?_ contDiff_const
    change ContDiff ℝ ∞ (fun θ : ℝ => emb2Mat j (rot2Mat θ) a l)
    have hne := j0_ne_j1 j
    unfold emb2Mat
    simp only [Matrix.of_apply]
    by_cases ha0 : a = j0 j
    · simp only [ha0, ↓reduceIte]
      by_cases hl0 : l = j0 j
      · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0) =
            Real.cos := by funext θ; simp [hl0, rot2Mat]
        rw [this]; exact Real.contDiff_cos
      · by_cases hl1 : l = j1 j
        · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0) =
              fun θ => -Real.sin θ := by funext θ; simp [hl1, hne.symm, rot2Mat]
          rw [this]; exact Real.contDiff_sin.neg
        · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0) =
              fun _ => 0 := by funext θ; simp [hl0, hl1]
          rw [this]; exact contDiff_const
    · by_cases ha1 : a = j1 j
      · simp only [ha1, hne.symm, ↓reduceIte]
        by_cases hl0 : l = j0 j
        · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0) =
              Real.sin := by funext θ; simp [hl0, rot2Mat]
          rw [this]; exact Real.contDiff_sin
        · by_cases hl1 : l = j1 j
          · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0) =
                Real.cos := by funext θ; simp [hl1, hne.symm, rot2Mat]
            rw [this]; exact Real.contDiff_cos
          · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0) =
                fun _ => 0 := by funext θ; simp [hl0, hl1]
            rw [this]; exact contDiff_const
      · simp only [ha0, ha1, ↓reduceIte]
        exact contDiff_const
  have hcomp : ContDiff ℝ ∞ (Selberg.Automorphic.Arch.ext (flatExt f) ∘ fun θ : ℝ =>
      Selberg.Automorphic.Arch.toMat (((emb2K j (rot2K θ) * k : Ksub n) : RealG n) : RM n)) :=
    hf.comp_contDiff hcurve fun θ =>
      Selberg.Automorphic.Arch.toMat_mem ((emb2K j (rot2K θ) * k : Ksub n) : RealG n)
  have heq : (fun θ : ℝ => f (emb2K j (rot2K θ) * k)) =
      Selberg.Automorphic.Arch.ext (flatExt f) ∘ fun θ : ℝ =>
        Selberg.Automorphic.Arch.toMat (((emb2K j (rot2K θ) * k : Ksub n) : RealG n) : RM n) := by
    funext θ
    rw [Function.comp_apply, Selberg.Automorphic.Arch.ext_toMat, flatExt_k]
  rw [heq]
  exact hcomp

def invGammaRDiv (m : ℕ) (w : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    (∏ l ∈ Finset.range m, ((w + (2 * l : ℂ)) / (2 * Real.pi : ℂ))) *
    (Complex.Gammaℝ (w + (2 * m + 2 : ℂ)))⁻¹

theorem differentiable_invGammaRDiv (m : ℕ) : Differentiable ℂ (invGammaRDiv m) := by
  unfold invGammaRDiv
  have hp : Differentiable ℂ (fun w : ℂ =>
      ∏ l ∈ Finset.range m, ((w + (2 * l : ℂ)) / (2 * Real.pi : ℂ))) := by
    induction m with
    | zero => simp [differentiable_const]
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul ((differentiable_id.add (differentiable_const _)).div_const _)
  have hg : Differentiable ℂ (fun w : ℂ => (Complex.Gammaℝ (w + (2 * m + 2 : ℂ)))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))
  exact ((differentiable_const _).mul hp).mul hg

theorem invGammaRDiv_eq (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    invGammaRDiv m w = ((w + (2 * m : ℂ)) * Complex.Gammaℝ w)⁻¹ := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hstep : ∀ k : ℕ,
      Complex.Gammaℝ (w + (2 * ((k + 1 : ℕ) : ℂ))) =
        (∏ l ∈ Finset.range (k + 1), ((w + (2 * l : ℂ)) / (2 * Real.pi : ℂ))) *
          Complex.Gammaℝ w := by
    intro k
    induction k with
    | zero =>
      have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
      have h2 : w + (2 * ((0 + 1 : ℕ) : ℂ)) = w + 2 := by push_cast; ring
      rw [h2, Complex.Gammaℝ_add_two hw0, Finset.prod_range_one]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      ring
    | succ k ih =>
      have hne : w + (2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      have heq : w + (2 * ((k + 1 + 1 : ℕ) : ℂ)) = (w + (2 * ((k + 1 : ℕ) : ℂ))) + 2 := by
        push_cast; ring
      rw [heq, Complex.Gammaℝ_add_two hne, ih, Finset.prod_range_succ _ (k + 1)]
      push_cast
      ring
  have h1 := hstep m
  have h2 : w + (2 * m + 2 : ℂ) = w + (2 * ((m + 1 : ℕ) : ℂ)) := by push_cast; ring
  have hprod_ne : (∏ l ∈ Finset.range m, ((w + (2 * l : ℂ)) / (2 * Real.pi : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l _ => div_ne_zero ?_ hpi
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hm_ne : w + (2 * m : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hG_ne : Complex.Gammaℝ w ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hw
  unfold invGammaRDiv
  rw [h2, h1, Finset.prod_range_succ]
  field_simp [hpi, hprod_ne, hm_ne, hG_ne]

def taylorRem (M : ℕ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  match M with
  | 0 => g t
  | k + 1 => ((Nat.factorial k : ℝ) : ℂ)⁻¹ *
      ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ k : ℝ) : ℂ) * iteratedDeriv (k + 1) g (t * τ)

private theorem contDiffOn_iteratedDeriv_Ioo {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-1 : ℝ) 1)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k g) (Set.Ioo (-1 : ℝ) 1) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioo (by simp)

theorem taylor_eq_sum_add_rem (M : ℕ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-1 : ℝ) 1))
    {t : ℝ} (ht : |t| < 1) :
    g t = (∑ r ∈ Finset.range M,
      ((Nat.factorial r : ℝ) : ℂ)⁻¹ * iteratedDeriv r g 0 * (t : ℂ) ^ r) +
      (t : ℂ) ^ M * taylorRem M g t := by
  have hmem : ∀ τ ∈ uIcc (0 : ℝ) 1, t * τ ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro τ hτ
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have hab : |t * τ| < 1 := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      calc |t| * τ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg t)
        _ = |t| := mul_one _
        _ < 1 := ht
    exact abs_lt.mp hab
  have hstep : ∀ k : ℕ,
      taylorRem k g t = ((Nat.factorial k : ℝ) : ℂ)⁻¹ * iteratedDeriv k g 0 +
        (t : ℂ) * taylorRem (k + 1) g t := by
    intro k
    have hcd_k : ContDiffOn ℝ ∞ (iteratedDeriv k g) (Set.Ioo (-1 : ℝ) 1) :=
      contDiffOn_iteratedDeriv_Ioo hg k
    have hcd_k1 : ContDiffOn ℝ ∞ (iteratedDeriv (k + 1) g) (Set.Ioo (-1 : ℝ) 1) :=
      contDiffOn_iteratedDeriv_Ioo hg (k + 1)
    have hderiv_g : ∀ τ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => iteratedDeriv k g (t * s))
          ((t : ℂ) * iteratedDeriv (k + 1) g (t * τ)) τ := by
      intro τ hτ
      have h1 : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (t * τ)) (t * τ) := by
        rw [iteratedDeriv_succ]
        exact ((hcd_k.contDiffAt (isOpen_Ioo.mem_nhds (hmem τ hτ))).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => t * s) t τ := by
        simpa using (hasDerivAt_id τ).const_mul t
      have h3 : HasDerivAt (fun s : ℝ => iteratedDeriv k g (t * s))
          (t • iteratedDeriv (k + 1) g (t * τ)) τ := h1.scomp τ h2
      rwa [Complex.real_smul] at h3
    have hint_g' : IntervalIntegrable (fun τ : ℝ => (t : ℂ) * iteratedDeriv (k + 1) g (t * τ))
        volume 0 1 := by
      have hcont : ContinuousOn (fun τ : ℝ => (t : ℂ) * iteratedDeriv (k + 1) g (t * τ)) (uIcc 0 1) :=
        continuousOn_const.mul (hcd_k1.continuousOn.comp
          (continuous_const.mul continuous_id).continuousOn hmem)
      exact hcont.intervalIntegrable
    cases k with
    | zero =>
      simp only [taylorRem, Nat.factorial_zero, Nat.cast_one, pow_zero, iteratedDeriv_zero,
        Complex.ofReal_one, inv_one, one_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g'
      simp only [mul_one, mul_zero, iteratedDeriv_zero] at hftc
      rw [intervalIntegral.integral_const_mul] at hftc
      linear_combination -hftc
    | succ k =>
      have hne_k1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hderiv_p : ∀ τ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (-(((k + 1 : ℕ) : ℝ) : ℂ)⁻¹ * (((1 - s) ^ (k + 1) : ℝ) : ℂ)))
            ((((1 - τ) ^ k : ℝ) : ℂ)) τ := by
        intro τ _
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (k + 1))
            (-(((k + 1 : ℕ) : ℝ) * (1 - τ) ^ k)) τ := by
          have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ := by
            simpa using (hasDerivAt_id τ).const_sub (1 : ℝ)
          have hb := ha.pow (k + 1)
          simp only [Nat.add_sub_cancel] at hb
          convert hb using 1
          ring
        have h2 := (h1.ofReal_comp).const_mul (-(((k + 1 : ℕ) : ℝ) : ℂ)⁻¹)
        have hval : -(((k + 1 : ℕ) : ℝ) : ℂ)⁻¹ * ((-(((k + 1 : ℕ) : ℝ) * (1 - τ) ^ k) : ℝ) : ℂ) =
            (((1 - τ) ^ k : ℝ) : ℂ) := by
          push_cast
          field_simp [hne_k1]
        rwa [hval] at h2
      have hint_p' : IntervalIntegrable (fun τ : ℝ => (((1 - τ) ^ k : ℝ) : ℂ)) volume 0 1 :=
        (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow k)).intervalIntegrable 0 1
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_p hderiv_g hint_p' hint_g'
      simp only [sub_self, zero_pow (Nat.succ_ne_zero k), Complex.ofReal_zero, mul_zero,
        sub_zero, one_pow, Complex.ofReal_one, mul_one, neg_mul] at hibp
      have hfac : ((Nat.factorial (k + 1) : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) * ((Nat.factorial k : ℝ) : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne_k : ((Nat.factorial k : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_ne_zero k)
      have hmul_int : (∫ τ in (0 : ℝ)..1,
          -((((k + 1 : ℕ) : ℝ) : ℂ)⁻¹ * (((1 - τ) ^ (k + 1) : ℝ) : ℂ) *
            ((t : ℂ) * iteratedDeriv (k + 1 + 1) g (t * τ)))) =
          -(((k + 1 : ℕ) : ℂ)⁻¹ * (t : ℂ)) *
            ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (k + 1) : ℝ) : ℂ) *
              iteratedDeriv (k + 1 + 1) g (t * τ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        push_cast; ring
      rw [hmul_int] at hibp
      have hrew : (∫ τ in (0 : ℝ)..1, (((1 - τ) ^ k : ℝ) : ℂ) * iteratedDeriv (k + 1) g (t * τ)) =
          (((k + 1 : ℕ) : ℂ)⁻¹ * iteratedDeriv (k + 1) g 0) +
          (((k + 1 : ℕ) : ℂ)⁻¹ * (t : ℂ)) *
            ∫ τ in (0 : ℝ)..1, (((1 - τ) ^ (k + 1) : ℝ) : ℂ) *
              iteratedDeriv (k + 1 + 1) g (t * τ) := by
        push_cast at hibp ⊢
        linear_combination hibp
      simp only [taylorRem]
      rw [hrew, hfac, mul_add]
      congr 1
      · rw [mul_inv]; ring
      · rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_inv]; ring
  induction M with
  | zero => simp [taylorRem]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, hstep M]
    ring

theorem iteratedDeriv_parity_zero {g : ℝ → ℂ} {e r : ℕ}
    (hpar : ∀ t : ℝ, |t| < 1 → g (-t) = ((-1 : ℂ) ^ e) * g t)
    (hne : (e + r) % 2 = 1) : iteratedDeriv r g 0 = 0 := by
  have hneg : ∀ k : ℕ, ∀ t : ℝ, |t| < 1 →
      iteratedDeriv k g (-t) = ((-1 : ℂ) ^ (e + k)) * iteratedDeriv k g t := by
    intro k
    induction k with
    | zero =>
      intro t ht; simpa using hpar t ht
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hev : (fun s : ℝ => iteratedDeriv k g (-s)) =ᶠ[𝓝 t]
          fun s : ℝ => ((-1 : ℂ) ^ (e + k)) * iteratedDeriv k g s := by
        have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds ht] with s hs
        exact ih s hs
      have hd1 : deriv (fun s : ℝ => iteratedDeriv k g (-s)) t =
          ((-1 : ℂ) ^ (e + k)) * deriv (iteratedDeriv k g) t := by
        rw [hev.deriv_eq, deriv_const_mul_field']
      have hd2 : deriv (fun s : ℝ => iteratedDeriv k g (-s)) t =
          -deriv (iteratedDeriv k g) (-t) := deriv_comp_neg (iteratedDeriv k g) t
      rw [hd2] at hd1
      have h3 : deriv (iteratedDeriv k g) (-t) = -(((-1 : ℂ) ^ (e + k)) * deriv (iteratedDeriv k g) t) := by
        linear_combination -hd1
      rw [h3, show e + (k + 1) = (e + k) + 1 by omega, pow_succ]
      ring
  have h0 := hneg r 0 (by simp)
  simp only [neg_zero] at h0
  have hpow : (-1 : ℂ) ^ (e + r) = -1 := by
    rw [← Nat.div_add_mod (e + r) 2, hne, pow_add, pow_mul]
    norm_num
  rw [hpow] at h0
  linear_combination (1 / 2 : ℂ) * h0

def symH {n : ℕ} (j : Fin (n - 1)) (e : ℕ) (f : Ksub n → ℂ) (k : Ksub n) (u : ℝ) : ℂ :=
  f (emb2K j (rot2K u) * k) + ((-1 : ℂ) ^ e) * f (emb2K j (rot2K (-u)) * k)

def symG {n : ℕ} (j : Fin (n - 1)) (e : ℕ) (f : Ksub n → ℂ) (k : Ksub n) (t : ℝ) : ℂ :=
  ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) * symH j e f k (Real.arcsin t)

theorem symH_neg {n : ℕ} (j : Fin (n - 1)) (e : ℕ) (f : Ksub n → ℂ) (k : Ksub n) (u : ℝ) :
    symH j e f k (-u) = ((-1 : ℂ) ^ e) * symH j e f k u := by
  unfold symH
  rw [neg_neg, mul_add, ← mul_assoc, ← pow_add, show e + e = 2 * e by ring, pow_mul]
  norm_num
  ring

theorem symG_neg {n : ℕ} (j : Fin (n - 1)) (e : ℕ) (f : Ksub n → ℂ) (k : Ksub n) (t : ℝ) :
    symG j e f k (-t) = ((-1 : ℂ) ^ e) * symG j e f k t := by
  unfold symG
  rw [neg_sq, Real.arcsin_neg, symH_neg]
  ring

theorem hasDerivAt_symH {n : ℕ} (j : Fin (n - 1)) (e : ℕ) {f : Ksub n → ℂ} (hf : IsSmoothK f)
    (k : Ksub n) (u : ℝ) :
    HasDerivAt (symH j e f k) (symH j (e + 1) (leftRotK j f) k u) u := by
  have h1 := hasDerivAt_rotCurve j hf k u
  have h2 := (hasDerivAt_rotCurve j hf k (-u)).scomp u (hasDerivAt_neg u)
  have h2' : HasDerivAt (fun θ : ℝ => ((-1 : ℂ) ^ e) * f (emb2K j (rot2K (-θ)) * k))
      (((-1 : ℂ) ^ (e + 1)) * leftRotK j f (emb2K j (rot2K (-u)) * k)) u := by
    refine (h2.const_mul ((-1 : ℂ) ^ e)).congr_deriv ?_
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, pow_succ]
    ring
  exact h1.add h2'

def arcsinCoeff : ℕ → ℕ → ℝ → ℝ
  | 0, 0, t => (Real.sqrt (1 - t ^ 2))⁻¹
  | 0, _ + 1, _ => 0
  | r + 1, 0, t => deriv (arcsinCoeff r 0) t
  | r + 1, q + 1, t =>
      deriv (arcsinCoeff r (q + 1)) t + (Real.sqrt (1 - t ^ 2))⁻¹ * arcsinCoeff r q t

theorem contDiffOn_arcsinCoeff (r q : ℕ) : ContDiffOn ℝ ∞ (arcsinCoeff r q) (Ioo (-1) 1) := by
  induction r generalizing q with
  | zero =>
    cases q with
    | zero =>
      have hpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 ≠ 0 := fun t ht => by
        nlinarith [ht.1, ht.2]
      have hsq : ContDiffOn ℝ ∞ (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (Ioo (-1) 1) :=
        (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt hpos
      exact hsq.inv fun t ht => (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne'
    | succ q =>
      exact contDiffOn_const
  | succ r ih =>
    cases q with
    | zero =>
      exact (ih 0).deriv_of_isOpen isOpen_Ioo (by simp)
    | succ q =>
      have hpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - t ^ 2 ≠ 0 := fun t ht => by
        nlinarith [ht.1, ht.2]
      have hinv : ContDiffOn ℝ ∞ (fun t : ℝ => (Real.sqrt (1 - t ^ 2))⁻¹) (Set.Ioo (-1 : ℝ) 1) :=
        ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt hpos).inv
          fun t ht => (Real.sqrt_pos.mpr (by dsimp; nlinarith [ht.1, ht.2])).ne'
      exact ((ih (q + 1)).deriv_of_isOpen isOpen_Ioo (by simp)).add (hinv.mul (ih q))

theorem arcsinCoeff_eq_zero_of_lt {r q : ℕ} (h : r < q) (t : ℝ) : arcsinCoeff r q t = 0 := by
  induction r generalizing q t with
  | zero =>
    cases q with
    | zero => exact absurd h (lt_irrefl _)
    | succ q => rfl
  | succ r ih =>
    cases q with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ q =>
      have h1 : r < q := Nat.lt_of_succ_lt_succ h
      have h2 : r < q + 1 := Nat.lt_succ_of_lt h1
      simp only [arcsinCoeff]
      have hz1 : arcsinCoeff r (q + 1) = fun _ => 0 := funext fun x => ih h2 x
      rw [hz1, deriv_const', ih h1 t, mul_zero, add_zero]

theorem iteratedDeriv_symG {n : ℕ} (j : Fin (n - 1)) (e r : ℕ) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) (k : Ksub n) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv r (symG j e f k) t =
      ∑ q ∈ Finset.range (r + 1),
        (arcsinCoeff r q t : ℂ) * symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin t) := by
  induction r generalizing t with
  | zero =>
    simp [symG, arcsinCoeff]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (symG j e f k) =ᶠ[𝓝 t]
        fun s : ℝ => ∑ q ∈ Finset.range (r + 1),
          (arcsinCoeff r q s : ℂ) * symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ih hs
    rw [hev.deriv_eq]
    have h1 : t ≠ -1 := ne_of_gt ht.1
    have h2 : t ≠ 1 := ne_of_lt ht.2
    have hterm : ∀ q ∈ Finset.range (r + 1),
        HasDerivAt (fun s : ℝ => (arcsinCoeff r q s : ℂ) *
            symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin s))
          (((deriv (arcsinCoeff r q) t : ℝ) : ℂ) *
              symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin t) +
            (arcsinCoeff r q t : ℂ) * (((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
              symH j (e + q + 1) ((leftRotK j)^[q + 1] f) k (Real.arcsin t))) t := by
      intro q _
      have hda : HasDerivAt (fun s : ℝ => (arcsinCoeff r q s : ℂ))
          ((deriv (arcsinCoeff r q) t : ℝ) : ℂ) t :=
        (((contDiffOn_arcsinCoeff r q).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
          (by simp)).hasDerivAt.ofReal_comp
      have hdb : HasDerivAt (fun s : ℝ => symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin s))
          (((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
            symH j (e + q + 1) ((leftRotK j)^[q + 1] f) k (Real.arcsin t)) t := by
        have ha := Real.hasDerivAt_arcsin h1 h2
        have hb := hasDerivAt_symH j (e + q) (isSmoothK_leftRotK_iter j q hf) k (Real.arcsin t)
        have hc : HasDerivAt (fun s : ℝ => symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin s))
            ((1 / Real.sqrt (1 - t ^ 2)) •
              symH j (e + q + 1) (leftRotK j ((leftRotK j)^[q] f)) k (Real.arcsin t)) t :=
          hb.scomp t ha
        rw [Function.iterate_succ_apply']
        rwa [Complex.real_smul, one_div, Complex.ofReal_inv] at hc
      exact hda.mul hdb
    have hsum_deriv : deriv (fun s : ℝ => ∑ q ∈ Finset.range (r + 1),
        (arcsinCoeff r q s : ℂ) * symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin s)) t =
        ∑ q ∈ Finset.range (r + 1),
          (((deriv (arcsinCoeff r q) t : ℝ) : ℂ) *
              symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin t) +
            (arcsinCoeff r q t : ℂ) * (((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
              symH j (e + q + 1) ((leftRotK j)^[q + 1] f) k (Real.arcsin t))) :=
      (HasDerivAt.fun_sum hterm).deriv
    rw [hsum_deriv, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun q => (arcsinCoeff (r + 1) q t : ℂ) *
      symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin t))]
    simp only [arcsinCoeff, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun q => ((deriv (arcsinCoeff r q) t : ℝ) : ℂ) *
      symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin t))]
    have hz : deriv (arcsinCoeff r (r + 1)) t = 0 := by
      have : arcsinCoeff r (r + 1) = fun _ => 0 := funext fun x => arcsinCoeff_eq_zero_of_lt (Nat.lt_succ_self r) x
      rw [this, deriv_const']
    have hshift : (∑ q ∈ Finset.range (r + 1),
        (arcsinCoeff r q t : ℂ) * (((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) *
          symH j (e + q + 1) ((leftRotK j)^[q + 1] f) k (Real.arcsin t))) =
        ∑ q ∈ Finset.range (r + 1),
          (((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) * (arcsinCoeff r q t : ℂ) *
            symH j (e + (q + 1)) ((leftRotK j)^[q + 1] f) k (Real.arcsin t)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [show e + (q + 1) = e + q + 1 by omega]
      ring
    rw [hshift]
    have hsplit : (∑ q ∈ Finset.range (r + 1), ((deriv (arcsinCoeff r (q + 1)) t : ℝ) : ℂ) *
        symH j (e + (q + 1)) ((leftRotK j)^[q + 1] f) k (Real.arcsin t)) =
        ∑ q ∈ Finset.range r, ((deriv (arcsinCoeff r (q + 1)) t : ℝ) : ℂ) *
          symH j (e + (q + 1)) ((leftRotK j)^[q + 1] f) k (Real.arcsin t) := by
      rw [Finset.sum_range_succ, hz, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hsplit]
    have hnorm1 : (∑ q ∈ Finset.range (r + 1),
        (((Real.sqrt (1 - t ^ 2))⁻¹ : ℝ) : ℂ) * (arcsinCoeff r q t : ℂ) *
          symH j (e + (q + 1)) ((leftRotK j)^[q + 1] f) k (Real.arcsin t)) =
        ∑ q ∈ Finset.range (r + 1),
          ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ) * (arcsinCoeff r q t : ℂ) *
            symH j (e + (q + 1)) ((leftRotK j)^[q + 1] f) k (Real.arcsin t) := by
      simp only [Complex.ofReal_inv]
    rw [hnorm1]
    ring

theorem contDiffOn_symG {n : ℕ} (j : Fin (n - 1)) (e : ℕ) {f : Ksub n → ℂ} (hf : IsSmoothK f)
    (k : Ksub n) : ContDiffOn ℝ ∞ (symG j e f k) (Set.Ioo (-1 : ℝ) 1) := by
  unfold symG
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => ((Real.sqrt (1 - t ^ 2))⁻¹ : ℂ)) (Set.Ioo (-1 : ℝ) 1) := by
    have h := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_arcsinCoeff 0 0)
    refine h.congr fun t _ => ?_
    simp [arcsinCoeff]
  have hH : ContDiff ℝ ∞ (symH j e f k) := by
    unfold symH
    exact (contDiff_rotCurve j hf k).add (contDiff_const.mul ((contDiff_rotCurve j hf k).comp contDiff_neg))
  have harc : ContDiffOn ℝ ∞ Real.arcsin (Ioo (-1) 1) :=
    Real.contDiffOn_arcsin.mono fun t ht hmem => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> linarith [ht.1, ht.2]
  exact h1.mul (hH.comp_contDiffOn harc)

def cHalfPi : ℝ := Real.sin (Real.pi / 4)

theorem cHalfPi_pos : 0 < cHalfPi :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem cHalfPi_lt_one : cHalfPi < 1 := by
  unfold cHalfPi
  rw [Real.sin_pi_div_four]
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

def intertwineNormN {n : ℕ} (N : ℕ) (j : Fin (n - 1)) (e : ℕ) (s : ℂ)
    (f : Ksub n → ℂ) (k : Ksub n) : ℂ :=
  (Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
    (∫ u in (Real.pi / 4)..(Real.pi / 2),
      Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u) +
  (∑ m ∈ Finset.range N,
    ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
      iteratedDeriv (2 * m + e) (symG j e f k) 0 *
      Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
      invGammaRDiv m (s + (e : ℂ))) +
  (Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
    (∫ t in (0 : ℝ)..cHalfPi,
      Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
        taylorRem (2 * N + e) (symG j e f k) t)

def intertwineN (s : ℂ) : ℕ := Nat.floor (max 0 (-s.re)) + 1

def intertwineNorm {n : ℕ} (j : Fin (n - 1)) (e : ℕ) (s : ℂ)
    (f : Ksub n → ℂ) (k : Ksub n) : ℂ :=
  intertwineNormN (intertwineN s) j e s f k

private theorem sum_range_parity (N : ℕ) {e : ℕ} (he : e ≤ 1) (F : ℕ → ℂ)
    (hzero : ∀ r, (e + r) % 2 = 1 → F r = 0) :
    ∑ r ∈ Finset.range (2 * N + e), F r = ∑ m ∈ Finset.range N, F (2 * m + e) := by
  induction N with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · simp
    · simp [hzero 0 (by decide)]
  | succ N ih =>
    have heq : 2 * (N + 1) + e = (2 * N + e) + 1 + 1 := by omega
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : F (2 * N + e + 1) = 0 := hzero (2 * N + e + 1) (by omega)
    rw [h1, add_zero]

private theorem integrableOn_cexp_log_Ioc {α : ℂ} (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Complex.exp ((α - 1) * (Real.log t : ℂ))) (Ioc 0 c) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (α.re - 1)) (Ioc 0 c) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := c)
      (r := α.re - 1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp h
  refine hint.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => Complex.exp ((α - 1) * (Real.log t : ℂ))) (Ioc 0 c) :=
      Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Complex.norm_exp, Real.rpow_def_of_pos ht.1]
    have hre : ((α - 1) * (Real.log t : ℂ)).re = (α.re - 1) * Real.log t := by
      simp [Complex.mul_re]
    rw [hre, mul_comm]

private theorem tendsto_intervalIntegral_left_Ioc {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Set.Ioc 0 c)) {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun δ => ∫ t in (a δ)..c, f t) (𝓝[>] 0) (𝓝 (∫ t in Set.Ioc 0 c, f t)) := by
  have hint : IntervalIntegrable f volume 0 c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mpr hf
  have hcont : ContinuousOn (fun x => ∫ t in x..c, f t) (Set.Icc 0 c) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (f := f) (a := (0 : ℝ)) (b := c)
      (by rw [Set.uIcc_of_le hc.le]; exact hf.congr_set_ae Ioc_ae_eq_Icc.symm)
    rw [Set.uIcc_of_le hc.le] at h1
    have heq : ∀ x ∈ Set.Icc 0 c, (∫ t in x..c, f t) = (∫ t in (0 : ℝ)..c, f t) - ∫ t in (0 : ℝ)..x, f t := by
      intro x hx
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hc.le]; exact hx)))
        (hint.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hc.le]; exact hx) Set.right_mem_uIcc))
      linear_combination hsub
    exact (continuousOn_const.sub h1).congr heq
  have hlim : Tendsto (fun x => ∫ t in x..c, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..c, f t)) := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 c] 0 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsGT hc] with x hx
      exact ⟨hx.1.le, hx.2.le⟩
    exact (hcont 0 ⟨le_rfl, hc.le⟩).mono_left hsub
  rw [← intervalIntegral.integral_of_le hc.le]
  exact hlim.comp ha

private theorem intervalIntegral_cexp_log {α : ℂ} (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..c, Complex.exp ((α - 1) * (Real.log t : ℂ)) =
      Complex.exp (α * (Real.log c : ℂ)) / α := by
  have hα0 : α ≠ 0 := fun h => by rw [h, Complex.zero_re] at hα; exact lt_irrefl 0 hα
  have hint : IntegrableOn (fun t : ℝ => Complex.exp ((α - 1) * (Real.log t : ℂ))) (Set.Ioc 0 c) :=
    integrableOn_cexp_log_Ioc hα hc
  have hlim1 : Tendsto (fun δ : ℝ => ∫ t in δ..c, Complex.exp ((α - 1) * (Real.log t : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioc 0 c, Complex.exp ((α - 1) * (Real.log t : ℂ)))) :=
    tendsto_intervalIntegral_left_Ioc hc hint tendsto_id
  have heq_δ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∫ t in δ..c, Complex.exp ((α - 1) * (Real.log t : ℂ)) =
        Complex.exp (α * (Real.log c : ℂ)) / α - Complex.exp (α * (Real.log δ : ℂ)) / α := by
    filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ
    have hderiv : ∀ t ∈ uIcc δ c,
        HasDerivAt (fun x : ℝ => Complex.exp (α * (Real.log x : ℂ)) / α)
          (Complex.exp ((α - 1) * (Real.log t : ℂ))) t := by
      intro t ht
      rw [Set.uIcc_of_le hδ.2.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hδ.1 ht.1
      have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
        simpa using (Real.hasDerivAt_log ht0.ne').ofReal_comp
      have hexp := (hlog.const_mul α).cexp.div_const α
      convert hexp using 1
      have htexp : ((t : ℂ)⁻¹) = Complex.exp (-(Real.log t : ℂ)) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          Real.exp_neg, Real.exp_log ht0]
      rw [sub_mul, one_mul, Complex.exp_sub, div_eq_mul_inv, htexp, Complex.exp_neg]
      field_simp [hα0]
    have hint_δ : IntervalIntegrable (fun t : ℝ => Complex.exp ((α - 1) * (Real.log t : ℂ)))
        volume δ c :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.2.le).mpr
        (hint.mono_set (Set.Ioc_subset_Ioc hδ.1.le le_rfl))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_δ
  have hzero : Tendsto (fun δ : ℝ => Complex.exp (α * (Real.log δ : ℂ)) / α) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ‖Complex.exp (α * (Real.log δ : ℂ)) / α‖ = δ ^ α.re / ‖α‖ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [norm_div, Complex.norm_exp, Real.rpow_def_of_pos hδ]
      congr 2
      simp [Complex.mul_re, mul_comm]
    refine (Tendsto.congr' (EventuallyEq.symm hnorm) ?_)
    have hrp : Tendsto (fun δ : ℝ => δ ^ α.re) (𝓝[>] 0) (𝓝 0) :=
      (Real.continuousAt_rpow_const 0 α.re (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by simp [Real.zero_rpow hα.ne'])
    simpa using hrp.div_const ‖α‖
  have hlim2 : Tendsto (fun δ : ℝ => ∫ t in δ..c, Complex.exp ((α - 1) * (Real.log t : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.exp (α * (Real.log c : ℂ)) / α)) := by
    refine Tendsto.congr' (EventuallyEq.symm heq_δ) ?_
    simpa using tendsto_const_nhds.sub hzero
  rw [intervalIntegral.integral_of_le hc.le]
  exact tendsto_nhds_unique hlim1 hlim2

theorem intertwineNormN_eq_symH_integral {n : ℕ} (N : ℕ) (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1)
    {s : ℂ} (hs : 0 < s.re) {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    intertwineNormN N j e s f k =
      (Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u := by
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hc0 : 0 < cHalfPi := cHalfPi_pos
  have hc1 : cHalfPi < 1 := cHalfPi_lt_one
  have hG_cd : ContDiffOn ℝ ∞ (symG j e f k) (Ioo (-1) 1) := contDiffOn_symG j e hf k
  have hrem_cont : ContinuousOn (taylorRem (2 * N + e) (symG j e f k)) (Icc 0 cHalfPi) := by
    cases hM : 2 * N + e with
    | zero =>
      exact hG_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hc1⟩
    | succ k' =>
      have hcd' : ContDiffOn ℝ ∞ (iteratedDeriv (k' + 1) (symG j e f k)) (Set.Ioo (-1 : ℝ) 1) :=
        contDiffOn_iteratedDeriv_Ioo hG_cd (k' + 1)
      let F : ℝ → ℝ → ℂ := fun t τ =>
        (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f k) (t * τ)
      have hFcont : ContinuousOn (Function.uncurry F) (Set.Icc 0 cHalfPi ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_snd).pow k')).continuousOn.mul ?_
        refine hcd'.continuousOn.comp (continuous_fst.mul continuous_snd).continuousOn ?_
        rintro ⟨t, τ⟩ ⟨ht, hτ⟩
        dsimp only at ht hτ ⊢
        refine ⟨by nlinarith [ht.1, hτ.1], ?_⟩
        nlinarith [ht.1, ht.2, hτ.1, hτ.2, hc1]
      intro t₀ ht₀
      have hmem_Icc : ∀ t ∈ Set.Icc 0 cHalfPi,
          taylorRem (k' + 1) (symG j e f k) t =
            ((Nat.factorial k' : ℝ) : ℂ)⁻¹ * ∫ τ in Set.Ioc (0 : ℝ) 1, F t τ := fun t _ => by
        simp only [taylorRem, F, intervalIntegral.integral_of_le zero_le_one]
      have hcomp_K : IsCompact (Set.Icc 0 cHalfPi ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hMbound⟩ := hcomp_K.exists_bound_of_continuousOn hFcont
      let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
      have hμ_fin : IsFiniteMeasure μ :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hc_int : ContinuousWithinAt (fun t => ∫ τ, F t τ ∂μ) (Set.Icc 0 cHalfPi) t₀ := by
        refine continuousWithinAt_of_dominated (F := F) (bound := fun _ => M) (μ := μ)
          (s := Set.Icc 0 cHalfPi) (x₀ := t₀) ?_ ?_ (integrable_const M) ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have hc : ContinuousOn (F t) (Set.Icc 0 1) :=
            hFcont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨ht, hτ⟩
          exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun τ hτ => ?_
          exact hMbound (t, τ) ⟨ht, Set.Ioc_subset_Icc_self hτ⟩
        · rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun τ hτ => ?_
          have hpair : ContinuousWithinAt (Function.uncurry F) (Set.Icc 0 cHalfPi ×ˢ Set.Icc 0 1) (t₀, τ) :=
            hFcont (t₀, τ) ⟨ht₀, Set.Ioc_subset_Icc_self hτ⟩
          exact hpair.comp (f := fun t : ℝ => (t, τ))
            (continuous_id.prodMk continuous_const).continuousWithinAt
            fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hτ⟩
      exact (continuousWithinAt_const.mul hc_int).congr hmem_Icc (hmem_Icc t₀ ht₀)
  have hsum_rem : ∀ t ∈ Ioc (0 : ℝ) cHalfPi,
      Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t =
        (∑ m ∈ Finset.range N,
          ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
            iteratedDeriv (2 * m + e) (symG j e f k) 0 *
            Complex.exp ((s + (2 * m + e : ℂ) - 1) * (Real.log t : ℂ))) +
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f k) t := by
    intro t ht
    have ht_abs : |t| < 1 := by
      rw [abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 hc1
    have htay := taylor_eq_sum_add_rem (2 * N + e) hG_cd ht_abs
    have hpow_exp : ∀ r : ℕ, (t : ℂ) ^ r = Complex.exp ((r : ℂ) * (Real.log t : ℂ)) := fun r => by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Real.exp_nat_mul, Real.exp_log ht.1]
    rw [htay, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      have hterm_eq : ∀ r : ℕ,
          Complex.exp ((s - 1) * (Real.log t : ℂ)) *
            (((Nat.factorial r : ℝ) : ℂ)⁻¹ * iteratedDeriv r (symG j e f k) 0 * (t : ℂ) ^ r) =
          ((Nat.factorial r : ℝ) : ℂ)⁻¹ * iteratedDeriv r (symG j e f k) 0 *
            Complex.exp ((s + (r : ℂ) - 1) * (Real.log t : ℂ)) := fun r => by
        rw [hpow_exp r]
        have he1 : Complex.exp ((s - 1) * (Real.log t : ℂ)) *
            Complex.exp ((r : ℂ) * (Real.log t : ℂ)) =
            Complex.exp ((s + (r : ℂ) - 1) * (Real.log t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← he1]; ring
      simp_rw [hterm_eq]
      have hpar := sum_range_parity N he
        (fun r : ℕ => ((Nat.factorial r : ℝ) : ℂ)⁻¹ * iteratedDeriv r (symG j e f k) 0 *
          Complex.exp ((s + (r : ℂ) - 1) * (Real.log t : ℂ)))
        fun r hr => by
          rw [iteratedDeriv_parity_zero (fun x _ => symG_neg j e f k x) hr]
          simp
      convert hpar using 2 with m
      push_cast
      ring
    · rw [hpow_exp (2 * N + e), ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
  have hrem_int : IntervalIntegrable
      (fun t : ℝ => Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
        taylorRem (2 * N + e) (symG j e f k) t) volume 0 cHalfPi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hrem_cont
    have hpow_int : IntegrableOn
        (fun t : ℝ => Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ))) (Ioc 0 cHalfPi) :=
      integrableOn_cexp_log_Ioc (by simp; linarith) hc0
    refine (hpow_int.norm.const_mul B).mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))).mul
        (hrem_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  have hterm_int : ∀ m ∈ Finset.range N, IntervalIntegrable
      (fun t : ℝ => ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
        iteratedDeriv (2 * m + e) (symG j e f k) 0 *
        Complex.exp ((s + (2 * m + e : ℂ) - 1) * (Real.log t : ℂ))) volume 0 cHalfPi := by
    intro m _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le]
    exact (integrableOn_cexp_log_Ioc (by simp; linarith) hc0).const_mul _
  have hG_int_eq : ∫ t in (0 : ℝ)..cHalfPi,
      Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t =
      (∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          (Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) / (s + (2 * m + e : ℂ)))) +
      ∫ t in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f k) t := by
    have hsum_int : IntervalIntegrable (fun t : ℝ => ∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          Complex.exp ((s + (2 * m + e : ℂ) - 1) * (Real.log t : ℂ))) volume 0 cHalfPi := by
      have h := IntervalIntegrable.sum (Finset.range N) hterm_int
      have heq : (∑ m ∈ Finset.range N, fun t : ℝ =>
          ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
            iteratedDeriv (2 * m + e) (symG j e f k) 0 *
            Complex.exp ((s + (2 * m + e : ℂ) - 1) * (Real.log t : ℂ))) =
          fun t : ℝ => ∑ m ∈ Finset.range N,
            ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
              iteratedDeriv (2 * m + e) (symG j e f k) 0 *
              Complex.exp ((s + (2 * m + e : ℂ) - 1) * (Real.log t : ℂ)) := by
        funext t; simp
      rwa [heq] at h
    rw [intervalIntegral.integral_of_le hc0.le,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hsum_rem,
      ← intervalIntegral.integral_of_le hc0.le,
      intervalIntegral.integral_add hsum_int hrem_int,
      intervalIntegral.integral_finsetSum hterm_int]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_cexp_log (by simp; linarith) hc0]
  have hH_cont : Continuous (symH j e f k) := by
    unfold symH
    exact (contDiff_rotCurve j hf k).continuous.add
      (continuous_const.mul ((contDiff_rotCurve j hf k).continuous.comp continuous_neg))
  have hH_int : IntegrableOn
      (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
      (Set.Ioc 0 (Real.pi / 4)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) (Real.pi / 4)) hH_cont.continuousOn
    have hdom' : IntegrableOn
        (fun u : ℝ => B * max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1))
        (Set.Ioc 0 (Real.pi / 4)) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi / 4)
        (r := s.re - 1) (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi4.le).mp h).const_mul _
    refine hdom'.mono' ?_ ?_
    · have hc : ContinuousOn
          (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
          (Set.Ioc 0 (Real.pi / 4)) := by
        refine (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu => ?_)))).mul
          hH_cont.continuousOn
        exact (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun u hu => ?_
      have hsin_pos : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hsin_le : Real.sin u ≤ u := Real.sin_le hu.1.le
      have hsin_ge : 2 / Real.pi * u ≤ Real.sin u :=
        Real.mul_le_sin hu.1.le (by linarith [hu.2, Real.pi_pos])
      rw [norm_mul, Complex.norm_exp]
      have hre : ((s - 1) * (Real.log (Real.sin u) : ℂ)).re = (s.re - 1) * Real.log (Real.sin u) := by
        simp [Complex.mul_re]
      rw [hre, mul_comm (s.re - 1), ← Real.rpow_def_of_pos hsin_pos]
      have hB_u : ‖symH j e f k u‖ ≤ B := hB u (Set.Ioc_subset_Icc_self hu)
      have hrp_le : (Real.sin u) ^ (s.re - 1) ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) := by
        by_cases h1 : 0 ≤ s.re - 1
        · calc (Real.sin u) ^ (s.re - 1) ≤ u ^ (s.re - 1) :=
                Real.rpow_le_rpow hsin_pos.le hsin_le h1
            _ = 1 * u ^ (s.re - 1) := (one_mul _).symm
            _ ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _)
        · push Not at h1
          have h2pi_pos : 0 < 2 / Real.pi * u := mul_pos (div_pos two_pos Real.pi_pos) hu.1
          calc (Real.sin u) ^ (s.re - 1) ≤ (2 / Real.pi * u) ^ (s.re - 1) :=
                Real.rpow_le_rpow_of_nonpos h2pi_pos hsin_ge h1.le
            _ = (2 / Real.pi) ^ (s.re - 1) * u ^ (s.re - 1) :=
                Real.mul_rpow (div_pos two_pos Real.pi_pos).le hu.1.le
            _ ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.1.le _)
      have hmax_pos : 0 ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) :=
        mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hu.1.le _)
      calc (Real.sin u) ^ (s.re - 1) * ‖symH j e f k u‖
          ≤ (max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1)) * B :=
            mul_le_mul hrp_le hB_u (norm_nonneg _) hmax_pos
        _ = B * max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) := by ring
  have hchange : ∫ u in (0 : ℝ)..(Real.pi / 4),
      Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u =
      ∫ t in (0 : ℝ)..cHalfPi, Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t := by
    have hG_int : IntegrableOn
        (fun t : ℝ => Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t) (Set.Ioc 0 cHalfPi) := by
      have hG_cont : ContinuousOn (symG j e f k) (Set.Icc 0 cHalfPi) :=
        hG_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hc1⟩
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
      refine ((integrableOn_cexp_log_Ioc hs hc0).norm.const_mul B).mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))).mul
          (hG_cont.mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun t ht => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
    have hlimL : Tendsto (fun δ : ℝ => ∫ u in δ..(Real.pi / 4),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
        (𝓝[>] 0) (𝓝 (∫ u in Set.Ioc 0 (Real.pi / 4),
          Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)) :=
      tendsto_intervalIntegral_left_Ioc hpi4 hH_int tendsto_id
    have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
        (by simp), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ hδ
      exact Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
    have hlimR : Tendsto (fun δ : ℝ => ∫ t in (Real.sin δ)..cHalfPi,
        Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t)
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioc 0 cHalfPi,
          Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t)) :=
      tendsto_intervalIntegral_left_Ioc hc0 hG_int hsin_gt
    have hsame : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∫ u in δ..(Real.pi / 4),
          Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u =
        ∫ t in (Real.sin δ)..cHalfPi,
          Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t := by
      filter_upwards [Ioo_mem_nhdsGT hpi4] with δ hδ
      have hsub := intervalIntegral.integral_deriv_smul_comp''
        (a := δ) (b := Real.pi / 4) (f := Real.sin) (f' := Real.cos)
        (g := fun t : ℝ => Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t)
        Real.continuous_sin.continuousOn
        (fun u _ => (Real.hasDerivAt_sin u).hasDerivWithinAt)
        Real.continuous_cos.continuousOn ?_
      · change ∫ u in δ..(Real.pi / 4),
            Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u =
          ∫ t in (Real.sin δ)..(Real.sin (Real.pi / 4)),
            Complex.exp ((s - 1) * (Real.log t : ℂ)) * symG j e f k t
        rw [← hsub]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hδ.2.le] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hδ.1 hu.1
        have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hu.2, Real.pi_pos]⟩
        have harcsin : Real.arcsin (Real.sin u) = u :=
          Real.arcsin_sin (by linarith) (by linarith [hu.2, Real.pi_pos])
        have hsqrt : Real.sqrt (1 - Real.sin u ^ 2) = Real.cos u := by
          rw [← Real.cos_sq']
          exact Real.sqrt_sq hcos.le
        simp only [Function.comp_apply, Complex.real_smul, symG, harcsin, hsqrt]
        have hcosC : (Real.cos u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
        field_simp [hcosC]
      · intro t ht
        have ht_pos : 0 < t := by
          obtain ⟨u, hu, rfl⟩ := ht
          rw [Set.uIcc_of_le hδ.2.le] at hu
          exact Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδ.1 hu.1) (by linarith [hu.2, Real.pi_pos])
        have ht_lt : t < 1 := by
          obtain ⟨u, hu, rfl⟩ := ht
          rw [Set.uIcc_of_le hδ.2.le] at hu
          calc Real.sin u ≤ Real.sin (Real.pi / 4) :=
                Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hδ.1, hu.1])
                  (by linarith [Real.pi_pos]) hu.2
            _ < 1 := cHalfPi_lt_one
        have h1 : ContinuousAt (fun x : ℝ => Complex.exp ((s - 1) * (Real.log x : ℂ))) t :=
          Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
              (Real.continuousAt_log ht_pos.ne')))
        have h2 : ContinuousAt (symG j e f k) t :=
          (hG_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, ht_lt⟩))
        exact (h1.mul h2).continuousWithinAt
    rw [intervalIntegral.integral_of_le hpi4.le, intervalIntegral.integral_of_le hc0.le]
    exact tendsto_nhds_unique (hlimL.congr' hsame) hlimR
  have hsplit : ∫ u in (0 : ℝ)..(Real.pi / 2),
      Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u =
      (∫ u in (0 : ℝ)..(Real.pi / 4),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u) +
      (∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi4.le).mpr hH_int) ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpi4_le]
    refine (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu => ?_)))).mul
      hH_cont.continuousOn
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hpi4 hu.1) (by linarith [hu.2, Real.pi_pos])).ne'
  rw [hsplit, hchange, hG_int_eq, mul_add, mul_add]
  unfold intertwineNormN
  have hsum_eq : (Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
      (∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          (Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) / (s + (2 * m + e : ℂ)))) =
      ∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hre_se : 0 < (s + (e : ℂ)).re := by simp; linarith
    rw [invGammaRDiv_eq m hre_se]
    have hadd : s + (e : ℂ) + (2 * (m : ℂ)) = s + (2 * (m : ℂ) + (e : ℂ)) := by ring
    rw [hadd, mul_inv, div_eq_mul_inv]
    ring
  rw [hsum_eq]
  ring

theorem eqOn_of_differentiableOn_halfPlane {c : ℝ} {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | c < s.re})
    (hG : DifferentiableOn ℂ G {s : ℂ | c < s.re})
    {a : ℝ} (ha : c ≤ a)
    (heq : ∀ s : ℂ, a < s.re → F s = G s) :
    Set.EqOn F G {s : ℂ | c < s.re} := by
  have hopen : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {s : ℂ | c < s.re} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      subst hu0; rw [hv1]; linarith
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have h1 : u * c < u * x.re := mul_lt_mul_of_pos_left hx hu_pos
      have h2 : v * c ≤ v * y.re := mul_le_mul_of_nonneg_left hy.le hv
      have hsum : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
      linarith
  have hAnF : AnalyticOnNhd ℂ F {s : ℂ | c < s.re} := hF.analyticOnNhd hopen
  have hAnG : AnalyticOnNhd ℂ G {s : ℂ | c < s.re} := hG.analyticOnNhd hopen
  let s₀ : ℂ := ((a + 1 : ℝ) : ℂ)
  have hs₀ : s₀ ∈ {s : ℂ | c < s.re} := by simp [s₀]; linarith
  have hev : F =ᶠ[𝓝 s₀] G := by
    have hopen2 : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hs₀2 : s₀ ∈ {s : ℂ | a < s.re} := by simp [s₀]
    filter_upwards [hopen2.mem_nhds hs₀2] with s hs
    exact heq s hs
  exact hAnF.eqOn_of_preconnected_of_eventuallyEq hAnG hconv.isPreconnected hs₀ hev

theorem continuousOn_taylorRem_symG {n : ℕ} (M : ℕ) (j : Fin (n - 1)) (e : ℕ)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    ContinuousOn (taylorRem M (symG j e f k)) (Set.Icc 0 cHalfPi) := by
  have hc1 : cHalfPi < 1 := cHalfPi_lt_one
  have hG_cd : ContDiffOn ℝ ∞ (symG j e f k) (Set.Ioo (-1) 1) := contDiffOn_symG j e hf k
  cases M with
  | zero =>
    exact hG_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hc1⟩
  | succ k' =>
    have hcd' : ContDiffOn ℝ ∞ (iteratedDeriv (k' + 1) (symG j e f k)) (Set.Ioo (-1 : ℝ) 1) :=
      contDiffOn_iteratedDeriv_Ioo hG_cd (k' + 1)
    let F : ℝ → ℝ → ℂ := fun t τ =>
      (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f k) (t * τ)
    have hFcont : ContinuousOn (Function.uncurry F) (Set.Icc 0 cHalfPi ×ˢ Set.Icc (0 : ℝ) 1) := by
      refine (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_snd).pow k')).continuousOn.mul ?_
      refine hcd'.continuousOn.comp (continuous_fst.mul continuous_snd).continuousOn ?_
      rintro ⟨t, τ⟩ ⟨ht, hτ⟩
      dsimp only at ht hτ ⊢
      refine ⟨by nlinarith [ht.1, hτ.1], ?_⟩
      nlinarith [ht.1, ht.2, hτ.1, hτ.2, hc1]
    intro t₀ ht₀
    have hmem_Icc : ∀ t ∈ Set.Icc 0 cHalfPi,
        taylorRem (k' + 1) (symG j e f k) t =
          ((Nat.factorial k' : ℝ) : ℂ)⁻¹ * ∫ τ in Set.Ioc (0 : ℝ) 1, F t τ := fun t _ => by
      simp only [taylorRem, F, intervalIntegral.integral_of_le zero_le_one]
    have hcomp_K : IsCompact (Set.Icc 0 cHalfPi ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hBbound⟩ := hcomp_K.exists_bound_of_continuousOn hFcont
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hμ_fin : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hc_int : ContinuousWithinAt (fun t => ∫ τ, F t τ ∂μ) (Set.Icc 0 cHalfPi) t₀ := by
      refine continuousWithinAt_of_dominated (F := F) (bound := fun _ => B) (μ := μ)
        (s := Set.Icc 0 cHalfPi) (x₀ := t₀) ?_ ?_ (integrable_const B) ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hc : ContinuousOn (F t) (Set.Icc 0 1) :=
          hFcont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨ht, hτ⟩
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun τ hτ => ?_
        exact hBbound (t, τ) ⟨ht, Set.Ioc_subset_Icc_self hτ⟩
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun τ hτ => ?_
        have hpair : ContinuousWithinAt (Function.uncurry F) (Set.Icc 0 cHalfPi ×ˢ Set.Icc 0 1) (t₀, τ) :=
          hFcont (t₀, τ) ⟨ht₀, Set.Ioc_subset_Icc_self hτ⟩
        exact hpair.comp (f := fun t : ℝ => (t, τ))
          (continuous_id.prodMk continuous_const).continuousWithinAt
          fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hτ⟩
    exact (continuousWithinAt_const.mul hc_int).congr hmem_Icc (hmem_Icc t₀ ht₀)

private theorem abs_log_le_rpow_neg {t δ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hδ : 0 < δ) :
    |Real.log t| ≤ δ⁻¹ * t ^ (-δ) := by
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  rw [abs_of_nonpos hlog_nonpos]
  have hpos : 0 < t ^ (-δ) := Real.rpow_pos_of_pos ht0 (-δ)
  have h1 : Real.log (t ^ (-δ)) ≤ t ^ (-δ) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [Real.log_rpow ht0] at h1
  have h2 : δ * (-Real.log t) ≤ t ^ (-δ) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at h3

theorem differentiableOn_integral_Icc_holo {U : Set ℂ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {F : ℂ → ℝ → ℂ}
    (hcont : ∀ z ∈ U, ContinuousOn (F z) (Set.Icc a b))
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableOn ℂ (fun z => F z t) U)
    (hbd : ∀ z₀ ∈ U, ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc a b,
        ‖deriv (fun w => F w t) z‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∫ t in a..b, F z t) U := by
  intro z₀ hz₀
  obtain ⟨r, hr0, hrU, B, hB0, hB⟩ := hbd z₀ hz₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hd : HasDerivAt (fun z => ∫ t, F z t ∂μ)
      (∫ t, deriv (fun w => F w t) z₀ ∂μ) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr0)
      (F := F) (F' := fun z t => deriv (fun w => F w t) z) (bound := fun _ => B) ?_ ?_ ?_ ?_
      (integrable_const B) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hr0] with z hz
      exact ((hcont z (hrU hz)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact ((hcont z₀ hz₀).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    · let step : ℕ → ℝ := fun n => (r / 2) / ((n : ℝ) + 1)
      have hstep_pos : ∀ n : ℕ, 0 < step n := fun n => by
        dsimp only [step]; positivity
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun t =>
          ((step n : ℂ)⁻¹) * (F (z₀ + (step n : ℂ)) t - F z₀ t)) μ := by
        intro n
        have hzn : z₀ + (step n : ℂ) ∈ U := by
          apply hrU
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hstep_pos n)]
          dsimp only [step]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          calc r / 2 / ((n : ℝ) + 1) ≤ r / 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
            _ = r / 2 := div_one _
            _ < r := by linarith
        exact aestronglyMeasurable_const.mul
          ((((hcont _ hzn).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).sub
            (((hcont z₀ hz₀).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hda := ((hdiff t (Set.Ioc_subset_Icc_self ht)).differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
      have hseq : Tendsto (fun n : ℕ => (step n : ℂ)) Filter.atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have hR : Tendsto step Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hC : Tendsto (fun n : ℕ => (step n : ℂ)) Filter.atTop (𝓝 ((0 : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp hR
          simpa using hC
        · rw [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
          exact (hstep_pos n).ne'
      have hlim := hda.tendsto_slope_zero.comp hseq
      refine hlim.congr fun n => ?_
      simp only [Function.comp_apply, smul_eq_mul]
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht z hz => ?_
      exact hB z hz t (Set.Ioc_subset_Icc_self ht)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht z hz => ?_
      exact ((hdiff t (Set.Ioc_subset_Icc_self ht)).differentiableAt (hU.mem_nhds (hrU hz))).hasDerivAt
  have heq : (fun z => ∫ t in a..b, F z t) = fun z => ∫ t, F z t ∂μ := by
    funext z; exact intervalIntegral.integral_of_le hab
  rw [heq]
  exact hd.differentiableAt.differentiableWithinAt

theorem differentiableOn_integral_cexp_log_holo {U : Set ℂ} (hU : IsOpen U) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    {α : ℂ → ℂ} (hα : DifferentiableOn ℂ α U) (hαre : ∀ z ∈ U, 0 < (α z).re)
    {g : ℂ → ℝ → ℂ}
    (hgcont : ∀ z ∈ U, ContinuousOn (g z) (Set.Icc 0 c))
    (hgdiff : ∀ t ∈ Set.Icc 0 c, DifferentiableOn ℂ (fun z => g z t) U)
    (hgbd : ∀ z₀ ∈ U, ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc 0 c,
        ‖g z t‖ ≤ B ∧ ‖deriv (fun w => g w t) z‖ ≤ B) :
    DifferentiableOn ℂ
      (fun z => ∫ t in (0 : ℝ)..c, Complex.exp ((α z - 1) * (Real.log t : ℂ)) * g z t) U := by
  intro z₀ hz₀
  obtain ⟨r₁, hr₁0, hr₁U, B, hB0, hB⟩ := hgbd z₀ hz₀
  have hα0 : 0 < (α z₀).re := hαre z₀ hz₀
  have hα_cont : ContinuousAt α z₀ := (hα.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  have hαd_cont : ContinuousAt (deriv α) z₀ :=
    (((hα.analyticOnNhd hU).deriv z₀ hz₀).continuousAt)
  obtain ⟨r₂, hr₂0, hr₂⟩ := Metric.continuousAt_iff.mp hα_cont ((α z₀).re / 2) (by positivity)
  obtain ⟨r₃, hr₃0, hr₃⟩ := Metric.continuousAt_iff.mp hαd_cont 1 zero_lt_one
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr0 : 0 < r := lt_min hr₁0 (lt_min hr₂0 hr₃0)
  have hr_sub1 : Metric.ball z₀ r ⊆ Metric.ball z₀ r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hr_subU : Metric.ball z₀ r ⊆ U := hr_sub1.trans hr₁U
  set σ : ℝ := (α z₀).re / 2
  have hσ : 0 < σ := by positivity
  set D : ℝ := ‖deriv α z₀‖ + 1
  have hD0 : 0 ≤ D := by positivity
  have hre_ge : ∀ z ∈ Metric.ball z₀ r, σ ≤ (α z).re := by
    intro z hz
    have h2 : dist (α z) (α z₀) < (α z₀).re / 2 := hr₂ (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hsub : |(α z).re - (α z₀).re| ≤ ‖α z - α z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (α z - α z₀)
    rw [dist_eq_norm] at h2
    simp only [σ]
    linarith [(abs_le.mp (hsub.trans h2.le)).1]
  have hdα_le : ∀ z ∈ Metric.ball z₀ r, ‖deriv α z‖ ≤ D := by
    intro z hz
    have h3 : dist (deriv α z) (deriv α z₀) < 1 := hr₃ (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [dist_eq_norm] at h3
    calc ‖deriv α z‖ = ‖(deriv α z - deriv α z₀) + deriv α z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖deriv α z - deriv α z₀‖ + ‖deriv α z₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖deriv α z₀‖ := by linarith
      _ = D := add_comm _ _
  let F : ℂ → ℝ → ℂ := fun z t => Complex.exp ((α z - 1) * (Real.log t : ℂ)) * g z t
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (deriv α z * (Real.log t : ℂ) * Complex.exp ((α z - 1) * (Real.log t : ℂ))) * g z t +
    Complex.exp ((α z - 1) * (Real.log t : ℂ)) * deriv (fun w => g w t) z
  let δ : ℝ := σ / 2
  have hδ : 0 < δ := by positivity
  let bound : ℝ → ℝ := fun t => (D * B * δ⁻¹ + B) * t ^ (σ / 2 - 1)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 c)
  have hbound_int : Integrable bound μ := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := c)
      (r := σ / 2 - 1) (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mp h).const_mul _
  have hd : HasDerivAt (fun z => ∫ t, F z t ∂μ) (∫ t, F' z₀ t ∂μ) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr0)
      (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hr0] with z hz
      have hc : ContinuousOn (F z) (Set.Ioc 0 c) :=
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))).mul
          ((hgcont z (hr_subU hz)).mono Set.Ioc_subset_Icc_self)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · have hc : ContinuousOn (F z₀) (Set.Ioc 0 c) :=
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))).mul
          ((hgcont z₀ hz₀).mono Set.Ioc_subset_Icc_self)
      refine ((integrableOn_cexp_log_Ioc hα0 hc0).norm.const_mul B).mono'
        (hc.aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB z₀ (Metric.mem_ball_self hr₁0) t (Set.Ioc_subset_Icc_self ht)).1
        (norm_nonneg _)
    · let step : ℕ → ℝ := fun n => (r / 2) / ((n : ℝ) + 1)
      have hstep_pos : ∀ n : ℕ, 0 < step n := fun n => by dsimp only [step]; positivity
      have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun t =>
          ((step n : ℂ)⁻¹) * (F (z₀ + (step n : ℂ)) t - F z₀ t)) μ := by
        intro n
        have hzn : z₀ + (step n : ℂ) ∈ U := by
          apply hr_subU
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hstep_pos n)]
          dsimp only [step]
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          calc r / 2 / ((n : ℝ) + 1) ≤ r / 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
            _ = r / 2 := div_one _
            _ < r := by linarith
        have hc1' : ContinuousOn (F (z₀ + (step n : ℂ))) (Set.Ioc 0 c) :=
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))).mul
            ((hgcont _ hzn).mono Set.Ioc_subset_Icc_self)
        have hc0' : ContinuousOn (F z₀) (Set.Ioc 0 c) :=
          (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1)))).mul
            ((hgcont z₀ hz₀).mono Set.Ioc_subset_Icc_self)
        exact aestronglyMeasurable_const.mul
          ((hc1'.aestronglyMeasurable measurableSet_Ioc).sub (hc0'.aestronglyMeasurable measurableSet_Ioc))
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have hda_α := (hα.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
      have hda_g := ((hgdiff t (Set.Ioc_subset_Icc_self ht)).differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
      have hda_e : HasDerivAt (fun z => Complex.exp ((α z - 1) * (Real.log t : ℂ)))
          (Complex.exp ((α z₀ - 1) * (Real.log t : ℂ)) * (deriv α z₀ * (Real.log t : ℂ))) z₀ := by
        have h1 := ((hda_α.sub_const 1).mul_const (Real.log t : ℂ)).cexp
        simpa [hda_α.deriv] using h1
      have hda_F : HasDerivAt (fun z => F z t) (F' z₀ t) z₀ := by
        have := hda_e.mul hda_g
        convert this using 1
        simp only [F']; ring
      have hseq : Tendsto (fun n : ℕ => (step n : ℂ)) Filter.atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have hR : Tendsto step Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hC : Tendsto (fun n : ℕ => (step n : ℂ)) Filter.atTop (𝓝 ((0 : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp hR
          simpa using hC
        · rw [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
          exact (hstep_pos n).ne'
      have hlim := hda_F.tendsto_slope_zero.comp hseq
      refine hlim.congr fun n => ?_
      simp only [Function.comp_apply, smul_eq_mul]
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht z hz => ?_
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2.trans hc1.le
      have hexp_norm : ‖Complex.exp ((α z - 1) * (Real.log t : ℂ))‖ = t ^ ((α z).re - 1) := by
        rw [Complex.norm_exp, Real.rpow_def_of_pos ht0]
        congr 1; simp [Complex.mul_re, mul_comm]
      have hre_z : σ ≤ (α z).re := hre_ge z hz
      have hrp1 : t ^ ((α z).re - 1) ≤ t ^ (σ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have hrp2 : t ^ (σ - 1) ≤ t ^ (σ / 2 - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have hlog : |Real.log t| ≤ δ⁻¹ * t ^ (-δ) := abs_log_le_rpow_neg ht0 ht1 hδ
      have hprod_rp : t ^ (-δ) * t ^ (σ - 1) = t ^ (σ / 2 - 1) := by
        rw [← Real.rpow_add ht0]
        congr 1; simp only [δ]; ring
      have hg_bd := hB z (hr_sub1 hz) t (Set.Ioc_subset_Icc_self ht)
      have hda_bd := hdα_le z hz
      calc ‖F' z t‖
          ≤ ‖(deriv α z * (Real.log t : ℂ) * Complex.exp ((α z - 1) * (Real.log t : ℂ))) * g z t‖ +
            ‖Complex.exp ((α z - 1) * (Real.log t : ℂ)) * deriv (fun w => g w t) z‖ := norm_add_le _ _
        _ = ‖deriv α z‖ * |Real.log t| * t ^ ((α z).re - 1) * ‖g z t‖ +
            t ^ ((α z).re - 1) * ‖deriv (fun w => g w t) z‖ := by
            simp only [norm_mul, hexp_norm, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ D * (δ⁻¹ * t ^ (-δ)) * t ^ (σ - 1) * B + t ^ (σ / 2 - 1) * B := by
            refine add_le_add ?_ ?_
            · have h1 : ‖deriv α z‖ * |Real.log t| ≤ D * (δ⁻¹ * t ^ (-δ)) :=
                mul_le_mul hda_bd hlog (abs_nonneg _) hD0
              have h2 : ‖deriv α z‖ * |Real.log t| * t ^ ((α z).re - 1) ≤
                  D * (δ⁻¹ * t ^ (-δ)) * t ^ (σ - 1) :=
                mul_le_mul h1 hrp1 (Real.rpow_nonneg ht0.le _) (by positivity)
              exact mul_le_mul h2 hg_bd.1 (norm_nonneg _) (by positivity)
            · exact mul_le_mul (hrp1.trans hrp2) hg_bd.2 (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
        _ = bound t := by
            simp only [bound]
            rw [show D * (δ⁻¹ * t ^ (-δ)) * t ^ (σ - 1) * B =
              D * B * δ⁻¹ * (t ^ (-δ) * t ^ (σ - 1)) by ring, hprod_rp]
            ring
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht z hz => ?_
      have hda_α := (hα.differentiableAt (hU.mem_nhds (hr_subU hz))).hasDerivAt
      have hda_g := ((hgdiff t (Set.Ioc_subset_Icc_self ht)).differentiableAt (hU.mem_nhds (hr_subU hz))).hasDerivAt
      have hda_e : HasDerivAt (fun w => Complex.exp ((α w - 1) * (Real.log t : ℂ)))
          (Complex.exp ((α z - 1) * (Real.log t : ℂ)) * (deriv α z * (Real.log t : ℂ))) z := by
        have h1 := ((hda_α.sub_const 1).mul_const (Real.log t : ℂ)).cexp
        simpa [hda_α.deriv] using h1
      have := hda_e.mul hda_g
      convert this using 1
      simp only [F']; ring
  have heq : (fun z => ∫ t in (0 : ℝ)..c, F z t) = fun z => ∫ t, F z t ∂μ := by
    funext z; exact intervalIntegral.integral_of_le hc0.le
  rw [heq]
  exact hd.differentiableAt.differentiableWithinAt

theorem differentiableOn_intertwineNormN {n : ℕ} (N : ℕ) (j : Fin (n - 1)) (e : ℕ)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    DifferentiableOn ℂ (fun s => intertwineNormN N j e s f k)
      {s : ℂ | -((2 * N + e : ℕ) : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | -((2 * N + e : ℕ) : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hgam : Differentiable ℂ (fun s : ℂ => (Complex.Gammaℝ (s + (e : ℂ)))⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))
  have hH_cont : Continuous (symH j e f k) := by
    unfold symH
    exact (contDiff_rotCurve j hf k).continuous.add
      (continuous_const.mul ((contDiff_rotCurve j hf k).continuous.comp continuous_neg))
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hterm1 : Differentiable ℂ (fun s : ℂ =>
      ∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u) := by
    rw [← differentiableOn_univ]
    refine differentiableOn_integral_Icc_holo isOpen_univ hpi4_le ?_ ?_ ?_
    · intro s _
      refine (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu => ?_)))).mul
        hH_cont.continuousOn
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos])
        (by linarith [hu.2, Real.pi_pos])).ne'
    · intro u _
      exact ((Complex.differentiable_exp.comp
        ((differentiable_id.sub (differentiable_const _)).mul_const _)).mul_const _).differentiableOn
    · intro s₀ _
      obtain ⟨BH, hBH⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (Real.pi / 4) (Real.pi / 2)) hH_cont.continuousOn
      have hBH0 : 0 ≤ max BH 0 := le_max_right _ _
      refine ⟨1, zero_lt_one, Set.subset_univ _,
        |Real.log cHalfPi| * max (1 : ℝ) (cHalfPi ^ (s₀.re - 2)) * max BH 0, by positivity, ?_⟩
      intro s hs u hu
      have hsin_ge : cHalfPi ≤ Real.sin u := by
        unfold cHalfPi
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.2 hu.1
      have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le cHalfPi_pos hsin_ge
      have hsin_le1 : Real.sin u ≤ 1 := Real.sin_le_one u
      have hda : HasDerivAt (fun w : ℂ => Complex.exp ((w - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
          ((Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u) s := by
        have h1 := (((hasDerivAt_id s).sub_const 1).mul_const (Real.log (Real.sin u) : ℂ)).cexp.mul_const (symH j e f k u)
        simpa using h1
      rw [hda.deriv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : ((s - 1) * (Real.log (Real.sin u) : ℂ)).re = (s.re - 1) * Real.log (Real.sin u) := by
        simp [Complex.mul_re]
      rw [hre, mul_comm (s.re - 1), ← Real.rpow_def_of_pos hsin_pos]
      have hlog_bd : |Real.log (Real.sin u)| ≤ |Real.log cHalfPi| := by
        rw [abs_of_nonpos (Real.log_nonpos hsin_pos.le hsin_le1),
          abs_of_nonpos (Real.log_nonpos cHalfPi_pos.le cHalfPi_lt_one.le)]
        linarith [Real.log_le_log cHalfPi_pos hsin_ge]
      have hs_re : s₀.re - 1 ≤ s.re := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        rw [Metric.mem_ball, dist_eq_norm] at hs
        linarith [(abs_le.mp (h1.trans hs.le)).1]
      have hrp_bd : (Real.sin u) ^ (s.re - 1) ≤ max (1 : ℝ) (cHalfPi ^ (s₀.re - 2)) := by
        by_cases hpos : 0 ≤ s.re - 1
        · calc (Real.sin u) ^ (s.re - 1) ≤ 1 ^ (s.re - 1) :=
                Real.rpow_le_rpow hsin_pos.le hsin_le1 hpos
            _ = 1 := Real.one_rpow _
            _ ≤ max 1 _ := le_max_left _ _
        · push Not at hpos
          calc (Real.sin u) ^ (s.re - 1) ≤ cHalfPi ^ (s.re - 1) :=
                Real.rpow_le_rpow_of_nonpos cHalfPi_pos hsin_ge hpos.le
            _ ≤ cHalfPi ^ (s₀.re - 2) :=
                Real.rpow_le_rpow_of_exponent_ge cHalfPi_pos cHalfPi_lt_one.le (by linarith)
            _ ≤ max 1 _ := le_max_right _ _
      have h1 : (Real.sin u) ^ (s.re - 1) * |Real.log (Real.sin u)| ≤
          |Real.log cHalfPi| * max (1 : ℝ) (cHalfPi ^ (s₀.re - 2)) := by
        rw [mul_comm]
        exact mul_le_mul hlog_bd hrp_bd (Real.rpow_nonneg hsin_pos.le _) (abs_nonneg _)
      exact mul_le_mul h1 ((hBH u hu).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hterm2 : Differentiable ℂ (fun s : ℂ => ∑ m ∈ Finset.range N,
      ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
        iteratedDeriv (2 * m + e) (symG j e f k) 0 *
        Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
        invGammaRDiv m (s + (e : ℂ))) := by
    refine Differentiable.fun_sum fun m _ => ?_
    exact (((differentiable_const _).mul
      (Complex.differentiable_exp.comp
        ((differentiable_id.add (differentiable_const _)).mul_const _))).mul
      ((differentiable_invGammaRDiv m).comp (differentiable_id.add (differentiable_const _))))
  have hterm3 : DifferentiableOn ℂ (fun s : ℂ =>
      ∫ t in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f k) t) {s : ℂ | -((2 * N + e : ℕ) : ℝ) < s.re} := by
    have hrem_cont := continuousOn_taylorRem_symG (2 * N + e) j e hf k
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hrem_cont
    refine differentiableOn_integral_cexp_log_holo hopen cHalfPi_pos cHalfPi_lt_one
      (α := fun s => s + (2 * N + e : ℂ))
      (differentiable_id.add (differentiable_const _)).differentiableOn
      (fun s hs => by simp only [Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs; simp; linarith)
      (g := fun _ t => taylorRem (2 * N + e) (symG j e f k) t)
      (fun _ _ => hrem_cont)
      (fun _ _ => differentiableOn_const _)
      (fun s₀ hs₀ => ?_)
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hopen s₀ hs₀
    refine ⟨r, hr0, hrU, max B 0, le_max_right _ _, fun s _ t ht => ?_⟩
    refine ⟨(hB t ht).trans (le_max_left _ _), ?_⟩
    rw [deriv_const', norm_zero]
    exact le_max_right _ _
  unfold intertwineNormN
  exact ((hgam.mul hterm1).add hterm2).differentiableOn.add (hgam.differentiableOn.mul hterm3)

theorem intertwineNormN_eq_of_le {n : ℕ} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) (j : Fin (n - 1))
    {e : ℕ} (he : e ≤ 1) {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n)
    {s : ℂ} (hs : -((2 * N₁ + e : ℕ) : ℝ) < s.re) :
    intertwineNormN N₁ j e s f k = intertwineNormN N₂ j e s f k := by
  have h1 := differentiableOn_intertwineNormN N₁ j e hf k
  have h2 : DifferentiableOn ℂ (fun s => intertwineNormN N₂ j e s f k)
      {s : ℂ | -((2 * N₁ + e : ℕ) : ℝ) < s.re} :=
    (differentiableOn_intertwineNormN N₂ j e hf k).mono fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have hcast : ((2 * N₁ + e : ℕ) : ℝ) ≤ ((2 * N₂ + e : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * N₁ + e ≤ 2 * N₂ + e)
      linarith
  refine eqOn_of_differentiableOn_halfPlane h1 h2 (a := 0)
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * N₁ + e)]) (fun z hz => ?_) hs
  rw [intertwineNormN_eq_symH_integral N₁ j he hz hf k,
    intertwineNormN_eq_symH_integral N₂ j he hz hf k]

theorem intertwineNorm_eq_N {n : ℕ} (N : ℕ) (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n)
    {s : ℂ} (hs : -((2 * N + e : ℕ) : ℝ) < s.re) :
    intertwineNorm j e s f k = intertwineNormN N j e s f k := by
  unfold intertwineNorm
  have hNs : -((2 * intertwineN s + e : ℕ) : ℝ) < s.re := by
    have hfl : max 0 (-s.re) < (Nat.floor (max 0 (-s.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : -s.re ≤ max 0 (-s.re) := le_max_right _ _
    simp only [intertwineN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hfl0 : (0 : ℝ) ≤ (Nat.floor (max 0 (-s.re)) : ℝ) := Nat.cast_nonneg _
    linarith
  rcases le_total (intertwineN s) N with hle | hle
  · exact intertwineNormN_eq_of_le hle j he hf k hNs
  · exact (intertwineNormN_eq_of_le hle j he hf k hs).symm

theorem differentiable_intertwineNorm {n : ℕ} (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    Differentiable ℂ (fun s => intertwineNorm j e s f k) := by
  intro s₀
  let N : ℕ := intertwineN s₀ + 1
  have hopen : IsOpen {s : ℂ | -((2 * N + e : ℕ) : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hs₀ : s₀ ∈ {s : ℂ | -((2 * N + e : ℕ) : ℝ) < s.re} := by
    have hfl : max 0 (-s₀.re) < (Nat.floor (max 0 (-s₀.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : -s₀.re ≤ max 0 (-s₀.re) := le_max_right _ _
    simp only [Set.mem_ofPred_eq, N, intertwineN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hfl0 : (0 : ℝ) ≤ (Nat.floor (max 0 (-s₀.re)) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd := (differentiableOn_intertwineNormN N j e hf k).differentiableAt (hopen.mem_nhds hs₀)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hs₀] with s hs
  exact intertwineNorm_eq_N N j he hf k hs

theorem intertwineNorm_eq_symH_integral {n : ℕ} (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1)
    {s : ℂ} (hs : 0 < s.re) {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    intertwineNorm j e s f k =
      (Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u :=
  intertwineNormN_eq_symH_integral (intertwineN s) j he hs hf k

def negPairVec {n : ℕ} (j : Fin (n - 1)) : Fin n → ℝ :=
  fun i => if i = j0 j ∨ i = j1 j then -1 else 1

theorem emb2K_rot2K_pi_diag {n : ℕ} (j : Fin (n - 1)) :
    (((emb2K j (rot2K Real.pi) : Ksub n) : RealG n) : RM n) =
      Matrix.diagonal (negPairVec j) := by
  ext a b
  have hne := j0_ne_j1 j
  change emb2Mat j (rot2Mat Real.pi) a b = Matrix.diagonal (negPairVec j) a b
  unfold emb2Mat rot2Mat negPairVec
  simp only [Matrix.of_apply, Matrix.diagonal_apply, Real.cos_pi, Real.sin_pi, neg_zero]
  by_cases ha0 : a = j0 j
  · subst ha0
    by_cases hb0 : b = j0 j
    · subst hb0; simp
    · by_cases hb1 : b = j1 j
      · subst hb1; simp [hne, hne.symm]
      · simp [hb0, hb1, Ne.symm hb0]
  · by_cases ha1 : a = j1 j
    · subst ha1
      by_cases hb0 : b = j0 j
      · subst hb0; simp [hne.symm]
      · by_cases hb1 : b = j1 j
        · subst hb1; simp [hne.symm]
        · simp [hne.symm, hb0, hb1, Ne.symm hb1]
    · by_cases hab : a = b
      · subst hab; simp [ha0, ha1]
      · simp [ha0, ha1, hab]

theorem signChar_negPairVec {n : ℕ} (ε : Fin n → Bool) (j : Fin (n - 1)) :
    signChar ε (negPairVec j) = (-1 : ℂ) ^ (relParity ε j) := by
  unfold signChar negPairVec relParity
  have hne := j0_ne_j1 j
  have hsub : (Finset.univ : Finset (Fin n)) =
      insert (j0 j) (insert (j1 j) (Finset.univ \ {j0 j, j1 j})) := by
    ext i; simp; tauto
  rw [hsub, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
  have hrest : (∏ i ∈ Finset.univ \ {j0 j, j1 j},
      (((if i = j0 j ∨ i = j1 j then (-1 : ℝ) else 1) : ℝ) : ℂ) ^ (ε i).toNat) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
      not_or] at hi
    simp [hi.1, hi.2]
  rw [hrest, mul_one]
  cases h0 : ε (j0 j) <;> cases h1 : ε (j1 j) <;> simp [h0, h1, pairParity]

theorem integrable_indExt_emb2_w2'_u2 {n : ℕ} {ν : Fin n → ℂ}
    (j : Fin (n - 1)) (hs : 0 < (ν (j0 j) - ν (j1 j)).re)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    Integrable (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) := by
  set s : ℂ := ν (j0 j) - ν (j1 j)
  have hcont : Continuous (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) := by
    have heq : (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) =
        fun x => Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          f (emb2K j (rot2K (arccotR x)) * k) := by
      funext x; exact indExt_emb2_w2'_u2 j ν f x k
    rw [heq]
    have h1 : Continuous (fun x : ℝ => Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_pow 2)).log fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')))
    have h2 : Continuous (fun x : ℝ => f (emb2K j (rot2K (arccotR x)) * k)) :=
      (contDiff_rotCurve j hf k).continuous.comp (continuous_const.sub Real.continuous_arctan)
    exact h1.mul h2
  have hdom : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2) * cmNorm 0 f) := by
    have hint1 : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) := by
      have hpos : ∀ x : ℝ, (0 : ℝ) < 1 + x ^ 2 := fun x => by positivity
      have hI : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Set.Iic 0) ∧
          IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Set.Ioi 0) := by
        have hIoi : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Set.Ioi 0) := by
          have h1 : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Set.Ioc 0 1) :=
            ((continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (hpos x).ne').continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          have h2 : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Set.Ioi 1) := by
            have hp : IntegrableOn (fun x : ℝ => x ^ (-(s.re + 1))) (Set.Ioi 1) :=
              integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
            refine hp.mono' (((continuous_const.add (continuous_pow 2)).rpow_const
              fun x => Or.inl (hpos x).ne').continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
            rw [ae_restrict_iff' measurableSet_Ioi]
            refine Filter.Eventually.of_forall fun x hx => ?_
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
            have hxpos : 0 < x := lt_trans zero_lt_one hx
            have hsq : x ^ 2 ≤ 1 + x ^ 2 := by linarith
            calc (1 + x ^ 2) ^ (-(s.re + 1) / 2)
                ≤ (x ^ 2) ^ (-(s.re + 1) / 2) :=
                  Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxpos) hsq (by linarith)
              _ = x ^ (-(s.re + 1)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
                  congr 1; push_cast; ring
          have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
          rw [hunion]
          exact h1.union h2
        refine ⟨?_, hIoi⟩
        have hIio : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) (Set.Iio 0) := by
          have hcomp := hIoi.comp_neg
          simpa [neg_sq] using hcomp
        exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
      exact integrableOn_univ.mp (by rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hI.1.union hI.2)
    exact hint1.mul_const (cmNorm 0 f)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [indExt_emb2_w2'_u2, norm_mul, Complex.norm_exp]
  have hre : (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
      (-(s.re + 1) / 2) * Real.log (1 + x ^ 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]; ring
  rw [hre, mul_comm (-(s.re + 1) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
  exact mul_le_mul_of_nonneg_left (norm_apply_le_cmNorm 0 hf _) (Real.rpow_nonneg (by positivity) _)

theorem intertwineNorm_eq_integral {n : ℕ} {ε : Fin n → Bool} {ν : Fin n → ℂ}
    (j : Fin (n - 1)) (hs : 0 < (ν (j0 j) - ν (j1 j)).re)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (hsign : SignEquiv ε f) (k : Ksub n) :
    intertwineNorm j (relParity ε j) (ν (j0 j) - ν (j1 j)) f k =
      (Complex.Gammaℝ (ν (j0 j) - ν (j1 j) + (relParity ε j : ℂ)))⁻¹ *
        ∫ x : ℝ, indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)) := by
  set s : ℂ := ν (j0 j) - ν (j1 j)
  set e : ℕ := relParity ε j
  have he : e ≤ 1 := by
    unfold e relParity pairParity
    cases ε (j0 j) <;> cases ε (j1 j) <;> decide
  rw [intertwineNorm_eq_symH_integral j he hs hf k]
  congr 1
  have hpi2 : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  have hrot_cont : Continuous (fun θ : ℝ => f (emb2K j (rot2K θ) * k)) :=
    (contDiff_rotCurve j hf k).continuous
  have hint_full : Integrable (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) :=
    integrable_indExt_emb2_w2'_u2 j hs hf k
  have htan_atTop : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
    have hcos_gt : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [Real.cos_pi_div_two]), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hpi2] with a ha
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1], ha.2⟩
    have hsin_1 : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) :=
      (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [Real.sin_pi_div_two])
    have hinv : Tendsto (fun a : ℝ => (Real.cos a)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hcos_gt
    have hmul := hsin_1.pos_mul_atTop zero_lt_one hinv
    refine hmul.congr fun a => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have htan_atBot : Tendsto (fun a : ℝ => Real.tan (-a)) (𝓝[<] (Real.pi / 2)) atBot := by
    have h1 : Tendsto (fun a : ℝ => -Real.tan a) (𝓝[<] (Real.pi / 2)) atBot :=
      Filter.tendsto_neg_atTop_atBot.comp htan_atTop
    exact h1.congr fun a => (Real.tan_neg a).symm
  have hlim_x : Tendsto (fun a : ℝ => ∫ x in (Real.tan (-a))..(Real.tan a),
        indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)))
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ x : ℝ, indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_full htan_atBot htan_atTop
  have hsub_a : ∀ᶠ a : ℝ in 𝓝[<] (Real.pi / 2),
      (∫ x in (Real.tan (-a))..(Real.tan a),
        indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) =
      ∫ u in (Real.pi / 2 - a)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u := by
    filter_upwards [Ioo_mem_nhdsLT hpi2] with a ha
    have hsub1 := intervalIntegral.integral_deriv_smul_comp''
      (a := -a) (b := a) (f := Real.tan) (f' := fun t => (Real.cos t ^ 2)⁻¹)
      (g := fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)))
      (fun t ht => by
        rw [Set.uIcc_of_le (by linarith [ha.1])] at ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.2]⟩).ne'
        exact (Real.continuousAt_tan.mpr hcos).continuousWithinAt)
      (fun t ht => by
        rw [min_eq_left (by linarith [ha.1]), max_eq_right (by linarith [ha.1])] at ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.2]⟩).ne'
        rw [← one_div]
        exact (Real.hasDerivAt_tan hcos).hasDerivWithinAt)
      (fun t ht => by
        rw [Set.uIcc_of_le (by linarith [ha.1])] at ht
        have hcos : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.2]⟩).ne'
        exact ((Real.continuous_cos.pow 2).continuousAt.inv₀ (pow_ne_zero 2 hcos)).continuousWithinAt)
      (fun x _ => by
        have hc : Continuous (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) := by
          have heq : (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) =
              fun x => Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
                f (emb2K j (rot2K (arccotR x)) * k) := by
            funext y; exact indExt_emb2_w2'_u2 j ν f y k
          rw [heq]
          exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.add (continuous_pow 2)).log fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')))).mul
            (hrot_cont.comp (continuous_const.sub Real.continuous_arctan))
        exact hc.continuousAt.continuousWithinAt)
    rw [← hsub1]
    have hcos_eq : ∀ t ∈ Set.uIcc (-a) a,
        ((Real.cos t ^ 2)⁻¹ : ℝ) • indExt ν f (emb2 j ((w2'K : RealG 2) * u2 (Real.tan t)) * (k : RealG n)) =
        Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
          f (emb2K j (rot2K (Real.pi / 2 - t)) * k) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [ha.1])] at ht
      have hcos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.2]⟩
      have htan_sq : 1 + Real.tan t ^ 2 = (Real.cos t ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hcos.ne']
        linarith [Real.sin_sq_add_cos_sq t]
      rw [indExt_emb2_w2'_u2, arccotR, Real.arctan_tan (by linarith [ht.1, ha.2]) (by linarith [ht.2, ha.2]),
        htan_sq, Complex.real_smul]
      have h1 : (((Real.cos t ^ 2)⁻¹ : ℝ) : ℂ) = Complex.exp (-2 * (Real.log (Real.cos t) : ℂ)) := by
        rw [show (-2 : ℂ) * (Real.log (Real.cos t) : ℂ) = ((Real.log (Real.cos t) * (-2 : ℝ) : ℝ) : ℂ) by
          push_cast; ring]
        rw [← Complex.ofReal_exp, Real.exp_mul, Real.exp_log hcos,
          Real.rpow_neg hcos.le, Real.rpow_two]
      have h2 : Real.log ((Real.cos t ^ 2)⁻¹) = -2 * Real.log (Real.cos t) := by
        rw [Real.log_inv, Real.log_pow]; push_cast; ring
      rw [h2, ← mul_assoc, h1]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    have hrewrite : (∫ t in (-a)..a,
          ((Real.cos t ^ 2)⁻¹ : ℝ) • indExt ν f (emb2 j ((w2'K : RealG 2) * u2 (Real.tan t)) * (k : RealG n))) =
        ∫ t in (-a)..a, Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
          f (emb2K j (rot2K (Real.pi / 2 - t)) * k) :=
      intervalIntegral.integral_congr hcos_eq
    simp only [Function.comp_apply]
    rw [hrewrite]
    have hcont_t : ContinuousOn (fun t : ℝ => Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
        f (emb2K j (rot2K (Real.pi / 2 - t)) * k)) (Set.Icc (-a) a) := by
      refine (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp Real.continuous_cos.continuousOn fun t ht => ?_)))).mul
        (hrot_cont.comp (continuous_const.sub continuous_id)).continuousOn
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, ha.2], by linarith [ht.2, ha.2]⟩).ne'
    have hint_t1 : IntervalIntegrable (fun t : ℝ => Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
        f (emb2K j (rot2K (Real.pi / 2 - t)) * k)) volume (-a) 0 :=
      (hcont_t.mono (by rw [Set.uIcc_of_le (by linarith [ha.1])]; exact Set.Icc_subset_Icc le_rfl ha.1.le)).intervalIntegrable
    have hint_t2 : IntervalIntegrable (fun t : ℝ => Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
        f (emb2K j (rot2K (Real.pi / 2 - t)) * k)) volume 0 a :=
      (hcont_t.mono (by rw [Set.uIcc_of_le ha.1.le]; exact Set.Icc_subset_Icc (by linarith [ha.1]) le_rfl)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_t1 hint_t2]
    have hpart2 : (∫ t in (0 : ℝ)..a, Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
          f (emb2K j (rot2K (Real.pi / 2 - t)) * k)) =
        ∫ u in (Real.pi / 2 - a)..(Real.pi / 2),
          Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
            f (emb2K j (rot2K u) * k) := by
      have hch := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
          f (emb2K j (rot2K u) * k)) (Real.pi / 2) (a := 0) (b := a)
      simp only [sub_zero] at hch
      rw [← hch]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Real.sin_pi_div_two_sub]
    have hpart1 : (∫ t in (-a)..(0 : ℝ), Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
          f (emb2K j (rot2K (Real.pi / 2 - t)) * k)) =
        ∫ u in (Real.pi / 2 - a)..(Real.pi / 2),
          Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
            (((-1 : ℂ) ^ e) * f (emb2K j (rot2K (-u)) * k)) := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ => Complex.exp ((s - 1) * (Real.log (Real.cos t) : ℂ)) *
          f (emb2K j (rot2K (Real.pi / 2 - t)) * k)) (a := 0) (b := a)
      simp only [neg_zero] at hneg
      rw [← hneg]
      have hch := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
          (((-1 : ℂ) ^ e) * f (emb2K j (rot2K (-u)) * k))) (Real.pi / 2) (a := 0) (b := a)
      simp only [sub_zero] at hch
      rw [← hch]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Real.cos_neg, Real.sin_pi_div_two_sub, sub_neg_eq_add]
      congr 1
      have hrot : rot2K (Real.pi / 2 + t) = rot2K Real.pi * rot2K (-(Real.pi / 2 - t)) := by
        rw [rot2K_mul]; congr 1; ring
      rw [hrot, map_mul, mul_assoc, hsign (emb2K j (rot2K Real.pi)) (negPairVec j)
        (emb2K_rot2K_pi_diag j), signChar_negPairVec]
    rw [hpart1, hpart2, add_comm]
    have hcont_u1 : ContinuousOn (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
        f (emb2K j (rot2K u) * k)) (Set.Icc (Real.pi / 2 - a) (Real.pi / 2)) := by
      refine (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu => ?_)))).mul
        hrot_cont.continuousOn
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, ha.2])
        (by linarith [hu.2, Real.pi_pos])).ne'
    have hcont_u2 : ContinuousOn (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
        (((-1 : ℂ) ^ e) * f (emb2K j (rot2K (-u)) * k))) (Set.Icc (Real.pi / 2 - a) (Real.pi / 2)) := by
      refine (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu => ?_)))).mul
        (continuous_const.mul (hrot_cont.comp continuous_neg)).continuousOn
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, ha.2])
        (by linarith [hu.2, Real.pi_pos])).ne'
    have hI1 : IntervalIntegrable (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
        f (emb2K j (rot2K u) * k)) volume (Real.pi / 2 - a) (Real.pi / 2) :=
      (by rwa [Set.uIcc_of_le (by linarith [ha.1])] : ContinuousOn _ (Set.uIcc _ _)).intervalIntegrable
    have hI2 : IntervalIntegrable (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
        (((-1 : ℂ) ^ e) * f (emb2K j (rot2K (-u)) * k))) volume (Real.pi / 2 - a) (Real.pi / 2) :=
      (by rwa [Set.uIcc_of_le (by linarith [ha.1])] : ContinuousOn _ (Set.uIcc _ _)).intervalIntegrable
    rw [← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold symH; ring
  have hH_cont : Continuous (symH j e f k) := by
    unfold symH
    exact hrot_cont.add (continuous_const.mul (hrot_cont.comp continuous_neg))
  have hH_int_full : IntegrableOn
      (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
      (Set.Ioc 0 (Real.pi / 2)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) (Real.pi / 2)) hH_cont.continuousOn
    have hdom' : IntegrableOn
        (fun u : ℝ => B * max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1))
        (Set.Ioc 0 (Real.pi / 2)) := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi / 2)
        (r := s.re - 1) (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2.le).mp h).const_mul _
    refine hdom'.mono' ?_ ?_
    · have hc : ContinuousOn
          (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
          (Set.Ioc 0 (Real.pi / 2)) := by
        refine (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu => ?_)))).mul
          hH_cont.continuousOn
        exact (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne'
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun u hu => ?_
      have hsin_pos : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hsin_le : Real.sin u ≤ u := Real.sin_le hu.1.le
      have hsin_ge : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu.1.le hu.2
      rw [norm_mul, Complex.norm_exp]
      have hre : ((s - 1) * (Real.log (Real.sin u) : ℂ)).re = (s.re - 1) * Real.log (Real.sin u) := by
        simp [Complex.mul_re]
      rw [hre, mul_comm (s.re - 1), ← Real.rpow_def_of_pos hsin_pos]
      have hB_u : ‖symH j e f k u‖ ≤ B := hB u (Set.Ioc_subset_Icc_self hu)
      have hrp_le : (Real.sin u) ^ (s.re - 1) ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) := by
        by_cases h1 : 0 ≤ s.re - 1
        · calc (Real.sin u) ^ (s.re - 1) ≤ u ^ (s.re - 1) :=
                Real.rpow_le_rpow hsin_pos.le hsin_le h1
            _ = 1 * u ^ (s.re - 1) := (one_mul _).symm
            _ ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _)
        · push Not at h1
          have h2pi_pos : 0 < 2 / Real.pi * u := mul_pos (div_pos two_pos Real.pi_pos) hu.1
          calc (Real.sin u) ^ (s.re - 1) ≤ (2 / Real.pi * u) ^ (s.re - 1) :=
                Real.rpow_le_rpow_of_nonpos h2pi_pos hsin_ge h1.le
            _ = (2 / Real.pi) ^ (s.re - 1) * u ^ (s.re - 1) :=
                Real.mul_rpow (div_pos two_pos Real.pi_pos).le hu.1.le
            _ ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.1.le _)
      have hmax_pos : 0 ≤ max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) :=
        mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hu.1.le _)
      calc (Real.sin u) ^ (s.re - 1) * ‖symH j e f k u‖
          ≤ (max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1)) * B :=
            mul_le_mul hrp_le hB_u (norm_nonneg _) hmax_pos
        _ = B * max (1 : ℝ) ((2 / Real.pi) ^ (s.re - 1)) * u ^ (s.re - 1) := by ring
  have hsub_lim : Tendsto (fun a : ℝ => Real.pi / 2 - a) (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun a : ℝ => Real.pi / 2 - a) := continuous_const.sub continuous_id
      have hlim := (hcont.continuousAt (x := Real.pi / 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
      simpa using hlim
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact sub_pos.mpr ha
  have hlim_u : Tendsto (fun a : ℝ => ∫ u in (Real.pi / 2 - a)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
      (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ u in (0 : ℝ)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)) := by
    rw [intervalIntegral.integral_of_le hpi2.le]
    have h1 := tendsto_intervalIntegral_left_Ioc hpi2 hH_int_full tendsto_id
    exact h1.comp hsub_lim
  exact (tendsto_nhds_unique (hlim_x.congr' hsub_a) hlim_u).symm

private def compInlCLM (H G E : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => H × G) E →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => H) E :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ H G)
      map_add' := fun f g => by ext v; rfl
      map_smul' := fun c f => by ext v; rfl }
    1 (fun f => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg f) fun v => ?_
      calc ‖f (fun i => ContinuousLinearMap.inl ℝ H G (v i))‖
          ≤ ‖f‖ * ∏ i : Fin m, ‖ContinuousLinearMap.inl ℝ H G (v i)‖ := f.le_opNorm _
        _ = ‖f‖ * ∏ i : Fin m, ‖v i‖ := by
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [ContinuousLinearMap.inl_apply, Prod.norm_def])

private theorem iteratedFDeriv_comp_mk_left {H G E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set H} {V : Set G} (hU : IsOpen U) (hV : IsOpen V)
    {Ψ : H × G → E} (hΨ : ContDiffOn ℝ ∞ Ψ (U ×ˢ V))
    (m : ℕ) {M : H} (hM : M ∈ U) {x : G} (hx : x ∈ V) :
    iteratedFDeriv ℝ m (fun M' => Ψ (M', x)) M =
      compInlCLM H G E m (iteratedFDeriv ℝ m Ψ (M, x)) := by
  induction m generalizing M with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply, compInlCLM]
  | succ m ih =>
    have hev : iteratedFDeriv ℝ m (fun M' => Ψ (M', x)) =ᶠ[𝓝 M]
        fun M' => compInlCLM H G E m (iteratedFDeriv ℝ m Ψ (M', x)) := by
      filter_upwards [hU.mem_nhds hM] with M' hM'
      exact ih hM'
    have h1 : HasFDerivAt (fun M' : H => (M', x)) (ContinuousLinearMap.inl ℝ H G) M := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) M).prodMk (hasFDerivAt_const (𝕜 := ℝ) x M)
      have heq : (ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] G) = ContinuousLinearMap.inl ℝ H G := by
        ext v <;> simp [ContinuousLinearMap.inl_apply]
      rwa [heq] at h
    have hcd : ContDiffAt ℝ ∞ Ψ (M, x) := hΨ.contDiffAt ((hU.prod hV).mem_nhds ⟨hM, hx⟩)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m Ψ) (M, x) :=
      hcd.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    have hcomp := ((compInlCLM H G E m).hasFDerivAt (x := iteratedFDeriv ℝ m Ψ (M, x))).comp M
      (hd.hasFDerivAt.comp M h1)
    have hfd : fderiv ℝ (iteratedFDeriv ℝ m (fun M' => Ψ (M', x))) M =
        (compInlCLM H G E m).comp ((fderiv ℝ (iteratedFDeriv ℝ m Ψ) (M, x)).comp
          (ContinuousLinearMap.inl ℝ H G)) := by
      rw [hev.fderiv_eq]
      exact hcomp.fderiv
    ext v
    rw [iteratedFDeriv_succ_apply_left, hfd]
    change (fderiv ℝ (iteratedFDeriv ℝ m Ψ) (M, x) (ContinuousLinearMap.inl ℝ H G (v 0)))
        (fun i => ContinuousLinearMap.inl ℝ H G (Fin.tail v i)) =
      (iteratedFDeriv ℝ (m + 1) Ψ (M, x)) (fun i => ContinuousLinearMap.inl ℝ H G (v i))
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private theorem iteratedFDeriv_const_mul_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ) (c : ℂ) (g : H → ℂ) (M : H) :
    iteratedFDeriv ℝ m (fun M' => c * g M') M = c • iteratedFDeriv ℝ m g M := by
  induction m generalizing M with
  | zero =>
    ext v; simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have heq : iteratedFDeriv ℝ m (fun M' => c * g M') = fun M' => c • iteratedFDeriv ℝ m g M' := by
      funext M'; exact ih M'
    ext v
    rw [iteratedFDeriv_succ_apply_left, heq]
    have hsmul : ∀ (f : H → ContinuousMultilinearMap ℝ (fun _ : Fin m => H) ℂ),
        fderiv ℝ (fun M' => c • f M') M = c • fderiv ℝ f M := by
      intro f
      by_cases hdf : DifferentiableAt ℝ f M
      · exact (hdf.hasFDerivAt.const_smul c).fderiv
      · by_cases hc0 : c = 0
        · subst hc0
          have h0 : (fun M' : H => (0 : ℂ) • f M') = fun _ => 0 := by
            funext M'; exact zero_smul ℂ (f M')
          rw [h0, zero_smul]
          exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => H) ℂ) M).fderiv
        · have hndf : ¬DifferentiableAt ℝ (fun M' => c • f M') M := by
            intro h
            apply hdf
            have hinv := h.const_smul c⁻¹
            refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M' => ?_)
            simp [smul_smul, hc0]
          rw [fderiv_zero_of_not_differentiableAt hdf, fderiv_zero_of_not_differentiableAt hndf,
            smul_zero]
    simp only [hsmul, _root_.smul_apply, iteratedFDeriv_succ_apply_left]

private theorem contDiffOn_weighted_paramIntegral {n : ℕ} {α : Type*} [MeasurableSpace α]
    [NormedAddCommGroup α] [NormedSpace ℝ α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    {μ : Measure α} {S V : Set α} (hS : IsCompact S)
    (hV : IsOpen V) (hSV : S ⊆ V) (hμS : ∀ᵐ x ∂μ, x ∈ S)
    {U : Set (Selberg.Automorphic.Arch.Mat n)} (hU : IsOpen U)
    {w : α → ℂ} (hw : Integrable w μ)
    {Ψ : Selberg.Automorphic.Arch.Mat n × α → ℂ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun M => ∫ x, w x * Ψ (M, x) ∂μ) U := by
  classical
  let Φ : Selberg.Automorphic.Arch.Mat n → α → ℂ := fun M x =>
    if x ∈ V then w x * Ψ (M, x) else 0
  have heq : Set.EqOn (fun M => ∫ x, w x * Ψ (M, x) ∂μ) (fun M => ∫ x, Φ M x ∂μ) U := by
    intro M _
    refine MeasureTheory.integral_congr_ae (hμS.mono fun x hx => ?_)
    simp only [Φ, hSV hx, ↓reduceIte]
  refine (Selberg.Automorphic.Arch.contDiffOn_paramIntegral hU (Φ := Φ) ?_ ?_).congr heq
  · intro x
    by_cases hx : x ∈ V
    · simp only [Φ, hx, ↓reduceIte]
      have hcomp : ContDiffOn ℝ ∞ (fun M => Ψ (M, x)) U :=
        hΨ.comp (contDiffOn_id.prodMk contDiffOn_const) fun M hM => ⟨hM, hx⟩
      exact contDiffOn_const.mul hcomp
    · simp only [Φ, hx, ↓reduceIte]
      exact contDiffOn_const
  · intro m
    have hcont_m : ContinuousOn (fun p : Selberg.Automorphic.Arch.Mat n × α =>
        compInlCLM (Selberg.Automorphic.Arch.Mat n) α ℂ m (iteratedFDeriv ℝ m Ψ p)) (U ×ˢ V) := by
      refine (compInlCLM (Selberg.Automorphic.Arch.Mat n) α ℂ m).continuous.comp_continuousOn ?_
      intro p hp
      exact ((hΨ.contDiffAt ((hU.prod hV).mem_nhds hp)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    refine ⟨fun M hM => ?_, fun M₀ hM₀ => ?_⟩
    · have hmeas_V : AEStronglyMeasurable
          (fun x => w x • compInlCLM (Selberg.Automorphic.Arch.Mat n) α ℂ m
            (iteratedFDeriv ℝ m Ψ (M, x))) μ := by
        have hcont_x : ContinuousOn (fun x : α =>
            compInlCLM (Selberg.Automorphic.Arch.Mat n) α ℂ m
              (iteratedFDeriv ℝ m Ψ (M, x))) S :=
          hcont_m.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hM, hSV hx⟩
        have hmeas_g : AEStronglyMeasurable (fun x : α =>
            compInlCLM (Selberg.Automorphic.Arch.Mat n) α ℂ m
              (iteratedFDeriv ℝ m Ψ (M, x))) μ := by
          have hmeas_S := hcont_x.aestronglyMeasurable (μ := μ) hS.measurableSet
          have hres : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμS
          rwa [hres] at hmeas_S
        exact hw.aestronglyMeasurable.smul hmeas_g
      refine hmeas_V.congr (hμS.mono fun x hx => ?_)
      have hxV : x ∈ V := hSV hx
      simp only [Φ, hxV, ↓reduceIte]
      rw [iteratedFDeriv_const_mul_eq, iteratedFDeriv_comp_mk_left hU hV hΨ m hM hxV]
    · obtain ⟨ε, hε0, hεU⟩ := Metric.isOpen_iff.mp hU M₀ hM₀
      let δ : ℝ := ε / 2
      have hδ0 : 0 < δ := by positivity
      have hcl_sub : Metric.closedBall M₀ δ ⊆ U :=
        (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith : δ < ε)).trans hεU
      have hcomp_prod : IsCompact (Metric.closedBall M₀ δ ×ˢ S) :=
        (isCompact_closedBall M₀ δ).prod hS
      obtain ⟨B, hB⟩ := hcomp_prod.exists_bound_of_continuousOn
        (hcont_m.mono (Set.prod_mono hcl_sub hSV))
      refine ⟨δ, hδ0, fun x => max B 0 * ‖w x‖, hw.norm.const_mul (max B 0),
        hμS.mono fun x hx M hM => ?_⟩
      have hxV : x ∈ V := hSV hx
      have hMU : M ∈ U := hcl_sub (Metric.ball_subset_closedBall hM)
      simp only [Φ, hxV, ↓reduceIte]
      rw [iteratedFDeriv_const_mul_eq, iteratedFDeriv_comp_mk_left hU hV hΨ m hMU hxV,
        norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hB (M, x) ⟨Metric.ball_subset_closedBall hM, hx⟩).trans (le_max_left _ _))
        (norm_nonneg _)

private theorem contDiffOn_rotCurve_mat {n : ℕ} (j : Fin (n - 1)) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) :
    ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      f (emb2K j (rot2K p.2) * ⟨ort (asGL p.1), ort_mem _⟩))
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ) := by
  have hrot_mat : ∀ a l : Fin n, ContDiff ℝ ∞ (fun θ : ℝ => emb2Mat j (rot2Mat θ) a l) := by
    intro a l
    have hne := j0_ne_j1 j
    unfold emb2Mat
    simp only [Matrix.of_apply]
    by_cases ha0 : a = j0 j
    · simp only [ha0, ↓reduceIte]
      by_cases hl0 : l = j0 j
      · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0) =
            Real.cos := by funext θ; simp [hl0, rot2Mat]
        rw [this]; exact Real.contDiff_cos
      · by_cases hl1 : l = j1 j
        · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0) =
              fun θ => -Real.sin θ := by funext θ; simp [hl1, hne.symm, rot2Mat]
          rw [this]; exact Real.contDiff_sin.neg
        · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 0 0 else if l = j1 j then rot2Mat θ 0 1 else 0) =
              fun _ => 0 := by funext θ; simp [hl0, hl1]
          rw [this]; exact contDiff_const
    · by_cases ha1 : a = j1 j
      · simp only [ha1, hne.symm, ↓reduceIte]
        by_cases hl0 : l = j0 j
        · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0) =
              Real.sin := by funext θ; simp [hl0, rot2Mat]
          rw [this]; exact Real.contDiff_sin
        · by_cases hl1 : l = j1 j
          · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0) =
                Real.cos := by funext θ; simp [hl1, hne.symm, rot2Mat]
            rw [this]; exact Real.contDiff_cos
          · have : (fun θ : ℝ => if l = j0 j then rot2Mat θ 1 0 else if l = j1 j then rot2Mat θ 1 1 else 0) =
                fun _ => 0 := by funext θ; simp [hl0, hl1]
            rw [this]; exact contDiff_const
      · simp only [ha0, ha1, ↓reduceIte]
        exact contDiff_const
  have hprod : ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      Selberg.Automorphic.Arch.toMat
        ((emb2 j (rot2 p.2) * ort (asGL p.1) : RealG n) : RM n))
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ) := by
    rw [contDiffOn_pi]
    intro a
    rw [contDiffOn_pi]
    intro b
    simp only [Selberg.Automorphic.Arch.toMat, Units.val_mul, Matrix.mul_apply]
    refine ContDiffOn.sum fun l _ => ?_
    have h1 : ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ => emb2Mat j (rot2Mat p.2) a l)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ) :=
      (hrot_mat a l).comp_contDiffOn contDiffOn_snd
    have h2 : ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ => (ort (asGL p.1) : RM n) l b)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ) :=
      (iw_smooth l).2 b |>.comp contDiffOn_fst fun p hp => hp.1
    exact h1.mul h2
  have hmaps : Set.MapsTo (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      Selberg.Automorphic.Arch.toMat
        ((emb2 j (rot2 p.2) * ort (asGL p.1) : RealG n) : RM n))
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ) (Selberg.Automorphic.Arch.unitSet n) :=
    fun p _ => Selberg.Automorphic.Arch.toMat_mem _
  refine (hf.comp hprod hmaps).congr fun p _ => ?_
  change f (emb2K j (rot2K p.2) * ⟨ort (asGL p.1), ort_mem _⟩) =
    Selberg.Automorphic.Arch.ext (flatExt f)
      (Selberg.Automorphic.Arch.toMat ((emb2 j (rot2 p.2) * ort (asGL p.1) : RealG n) : RM n))
  rw [Selberg.Automorphic.Arch.ext_toMat]
  exact (flatExt_k f (emb2K j (rot2K p.2) * ⟨ort (asGL p.1), ort_mem _⟩)).symm

private theorem contDiffOn_symH_mat {n : ℕ} (j : Fin (n - 1)) (e : ℕ) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) :
    ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      symH j e f ⟨ort (asGL p.1), ort_mem _⟩ p.2)
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ) := by
  unfold symH
  have h1 := contDiffOn_rotCurve_mat j hf
  have h2 := h1.comp ((contDiff_fst.contDiffOn (s := Selberg.Automorphic.Arch.unitSet n ×ˢ Set.univ)).prodMk
      contDiff_snd.neg.contDiffOn)
    (fun (p : Selberg.Automorphic.Arch.Mat n × ℝ) hp => ⟨hp.1, Set.mem_univ _⟩)
  exact h1.add (contDiffOn_const.mul h2)

private theorem contDiffOn_symG_mat {n : ℕ} (j : Fin (n - 1)) (e : ℕ) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) :
    ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      symG j e f ⟨ort (asGL p.1), ort_mem _⟩ p.2)
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.Ioo (-1) 1) := by
  unfold symG
  have h1 : ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      ((Real.sqrt (1 - p.2 ^ 2))⁻¹ : ℂ))
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.Ioo (-1) 1) := by
    have hc := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_arcsinCoeff 0 0)
    exact (hc.comp (contDiff_snd (E := Selberg.Automorphic.Arch.Mat n) (F := ℝ)).contDiffOn
      fun p hp => hp.2).congr fun p _ => by simp [arcsinCoeff, Complex.ofReal_inv]
  have harc : ContDiffOn ℝ ∞ Real.arcsin (Set.Ioo (-1) 1) :=
    Real.contDiffOn_arcsin.mono fun t ht hmem => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> linarith [ht.1, ht.2]
  have hpair : ContDiffOn ℝ ∞
      (fun p : Selberg.Automorphic.Arch.Mat n × ℝ => (p.1, Real.arcsin p.2))
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.Ioo (-1) 1) :=
    (contDiff_fst (E := Selberg.Automorphic.Arch.Mat n) (F := ℝ)).contDiffOn.prodMk
      (harc.comp (contDiff_snd (E := Selberg.Automorphic.Arch.Mat n) (F := ℝ)).contDiffOn
        fun p hp => hp.2)
  have h2 : ContDiffOn ℝ ∞ (fun p : Selberg.Automorphic.Arch.Mat n × ℝ =>
      symH j e f ⟨ort (asGL p.1), ort_mem _⟩ (Real.arcsin p.2))
      (Selberg.Automorphic.Arch.unitSet n ×ˢ Set.Ioo (-1) 1) :=
    ((contDiffOn_symH_mat j e hf).comp hpair fun p hp => ⟨hp.1, Set.mem_univ _⟩).congr fun _ _ => rfl
  exact h1.mul h2

private theorem contDiffOn_intertwineTerm3 {n : ℕ} (N : ℕ) (j : Fin (n - 1)) (e : ℕ)
    {s : ℂ} (hs : -((2 * N + e : ℕ) : ℝ) < s.re) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
      ∫ t in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f ⟨ort (asGL M), ort_mem _⟩) t)
      (Selberg.Automorphic.Arch.unitSet n) := by
  have hre_pos : 0 < (s + (2 * N + e : ℂ)).re := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs
    simp; linarith
  have hw0 : IntegrableOn (fun t : ℝ => Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)))
      (Set.Ioc 0 cHalfPi) :=
    integrableOn_cexp_log_Ioc hre_pos cHalfPi_pos
  cases hM : 2 * N + e with
  | zero =>
    have hV : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
    have hSV : Set.Icc (0 : ℝ) cHalfPi ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 cHalfPi_lt_one⟩
    have hμS : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 cHalfPi)), t ∈ Set.Icc (0 : ℝ) cHalfPi := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht => Set.Ioc_subset_Icc_self ht
    have hcd := contDiffOn_weighted_paramIntegral isCompact_Icc hV hSV hμS
      Selberg.Automorphic.Arch.isOpen_unitSet hw0 (contDiffOn_symG_mat j e hf)
    refine hcd.congr fun M _ => ?_
    simp only [taylorRem, intervalIntegral.integral_of_le cHalfPi_pos.le]
  | succ k' =>
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioc 0 cHalfPi)
    let μ₂ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let μ : Measure (ℝ × ℝ) := μ₁.prod μ₂
    have hS : IsCompact (Set.Icc (0 : ℝ) cHalfPi ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    let V : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 * p.2| < 1}
    have hV : IsOpen V := isOpen_lt (continuous_abs.comp (continuous_fst.mul continuous_snd)) continuous_const
    have hSV : Set.Icc (0 : ℝ) cHalfPi ×ˢ Set.Icc (0 : ℝ) 1 ⊆ V := by
      rintro ⟨t, τ⟩ ⟨ht, hτ⟩
      show |t * τ| < 1
      rw [abs_of_nonneg (mul_nonneg ht.1 hτ.1)]
      nlinarith [ht.1, ht.2, hτ.1, hτ.2, cHalfPi_lt_one]
    have hμS : ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) cHalfPi ×ˢ Set.Icc (0 : ℝ) 1 := by
      change ∀ᵐ p ∂(μ₁.prod μ₂), (Set.Icc (0 : ℝ) cHalfPi ×ˢ Set.Icc (0 : ℝ) 1) p
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)]
      have h1 : ∀ᵐ t ∂μ₁, t ∈ Set.Icc (0 : ℝ) cHalfPi := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht => Set.Ioc_subset_Icc_self ht
      have h2 : ∀ᵐ τ ∂μ₂, τ ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun τ hτ => Set.Ioc_subset_Icc_self hτ
      filter_upwards [h1] with t ht
      filter_upwards [h2] with τ hτ
      exact ⟨ht, hτ⟩
    let w : ℝ × ℝ → ℂ := fun p =>
      Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log p.1 : ℂ)) * (((1 - p.2) ^ k' : ℝ) : ℂ)
    have hw : Integrable w μ := by
      have hw1 : Integrable (fun t : ℝ => Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ))) μ₁ := hw0
      have hw2 : Integrable (fun τ : ℝ => (((1 - τ) ^ k' : ℝ) : ℂ)) μ₂ :=
        (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow k')).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      exact hw1.mul_prod hw2
    let Ψ : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) → ℂ := fun q =>
      ∑ r ∈ Finset.range (k' + 2),
        (arcsinCoeff (k' + 1) r (q.2.1 * q.2.2) : ℂ) *
          symH j (e + r) ((leftRotK j)^[r] f) ⟨ort (asGL q.1), ort_mem _⟩ (Real.arcsin (q.2.1 * q.2.2))
    have hmul : ContDiff ℝ ∞ (fun q : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) => q.2.1 * q.2.2) :=
      (contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)
    have hmaps_Ioo : Set.MapsTo (fun q : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) => q.2.1 * q.2.2)
        (Selberg.Automorphic.Arch.unitSet n ×ˢ V) (Set.Ioo (-1 : ℝ) 1) :=
      fun q hq => abs_lt.mp hq.2
    have harc : ContDiffOn ℝ ∞ Real.arcsin (Set.Ioo (-1) 1) :=
      Real.contDiffOn_arcsin.mono fun t ht hmem => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl <;> linarith [ht.1, ht.2]
    have harc_q : ContDiffOn ℝ ∞ (fun q : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) =>
        Real.arcsin (q.2.1 * q.2.2)) (Selberg.Automorphic.Arch.unitSet n ×ˢ V) :=
      (harc.comp hmul.contDiffOn hmaps_Ioo).congr fun _ _ => rfl
    have hΨ : ContDiffOn ℝ ∞ Ψ (Selberg.Automorphic.Arch.unitSet n ×ˢ V) := by
      refine ContDiffOn.sum fun r _ => ?_
      have h1 : ContDiffOn ℝ ∞ (fun q : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) =>
          (arcsinCoeff (k' + 1) r (q.2.1 * q.2.2) : ℂ))
          (Selberg.Automorphic.Arch.unitSet n ×ˢ V) :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_arcsinCoeff (k' + 1) r)).comp
          hmul.contDiffOn hmaps_Ioo).congr fun _ _ => rfl
      have hpair : ContDiffOn ℝ ∞
          (fun q : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) => (q.1, Real.arcsin (q.2.1 * q.2.2)))
          (Selberg.Automorphic.Arch.unitSet n ×ˢ V) :=
        (contDiff_fst (E := Selberg.Automorphic.Arch.Mat n) (F := ℝ × ℝ)).contDiffOn.prodMk harc_q
      have h2 : ContDiffOn ℝ ∞ (fun q : Selberg.Automorphic.Arch.Mat n × (ℝ × ℝ) =>
          symH j (e + r) ((leftRotK j)^[r] f) ⟨ort (asGL q.1), ort_mem _⟩ (Real.arcsin (q.2.1 * q.2.2)))
          (Selberg.Automorphic.Arch.unitSet n ×ˢ V) :=
        ((contDiffOn_symH_mat j (e + r) (isSmoothK_leftRotK_iter j r hf)).comp
          hpair fun q hq => ⟨hq.1, Set.mem_univ _⟩).congr fun _ _ => rfl
      exact h1.mul h2
    have hcd := (contDiffOn_const (c := ((Nat.factorial k' : ℝ) : ℂ)⁻¹)).mul
      (contDiffOn_weighted_paramIntegral hS hV hSV hμS Selberg.Automorphic.Arch.isOpen_unitSet hw hΨ)
    refine hcd.congr fun M hM => ?_
    have hΨ_cont : ContinuousOn (fun p : ℝ × ℝ => Ψ (M, p)) (Set.Icc 0 cHalfPi ×ˢ Set.Icc 0 1) :=
      hΨ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp => ⟨hM, hSV hp⟩
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hΨ_cont
    have hprod_int : Integrable (fun p : ℝ × ℝ => w p * Ψ (M, p)) μ := by
      refine (hw.norm.const_mul (max B 0)).mono' ?_ ?_
      · have hmeas_Ψ : AEStronglyMeasurable (fun p => Ψ (M, p)) μ := by
          have := hΨ_cont.aestronglyMeasurable (μ := μ) hS.measurableSet
          rwa [Measure.restrict_eq_self_of_ae_mem hμS] at this
        exact hw.aestronglyMeasurable.mul hmeas_Ψ
      · refine hμS.mono fun p hp => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB p hp).trans (le_max_left _ _)) (norm_nonneg _)
    have hfub := MeasureTheory.integral_prod (fun p : ℝ × ℝ => w p * Ψ (M, p)) hprod_int
    rw [hfub, ← MeasureTheory.integral_const_mul]
    rw [intervalIntegral.integral_of_le cHalfPi_pos.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [taylorRem, intervalIntegral.integral_of_le zero_le_one]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    have htt : t * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by nlinarith [ht.1, hτ.1], lt_of_le_of_lt (by nlinarith [ht.1, ht.2, hτ.1, hτ.2]) cHalfPi_lt_one⟩
    have hder := iteratedDeriv_symG j e (k' + 1) hf ⟨ort (asGL M), ort_mem _⟩ htt
    simp only [w, Ψ, hder]
    ring

theorem isSmoothK_intertwineNormN {n : ℕ} (N : ℕ) (j : Fin (n - 1)) (e : ℕ)
    {s : ℂ} (hs : -((2 * N + e : ℕ) : ℝ) < s.re) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    IsSmoothK (fun k => intertwineNormN N j e s f k) := by
  unfold IsSmoothK ArchSmooth Selberg.Automorphic.Arch.Smooth
  have hext : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k => intertwineNormN N j e s f k)))
      (fun M => intertwineNormN N j e s f ⟨ort (asGL M), ort_mem _⟩)
      (Selberg.Automorphic.Arch.unitSet n) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    have has : asGL M = hu.unit := by simp [asGL, hu]
    simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, has]
  refine ContDiffOn.congr ?_ hext
  unfold intertwineNormN
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hterm1 : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
      ∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) *
          symH j e f ⟨ort (asGL M), ort_mem _⟩ u) (Selberg.Automorphic.Arch.unitSet n) := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc (Real.pi / 4) (Real.pi / 2))
    have hw : Integrable (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ))) μ := by
      have hc : ContinuousOn (fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)))
          (Set.Icc (Real.pi / 4) (Real.pi / 2)) :=
        Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu =>
              (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos])
                (by linarith [hu.2, Real.pi_pos])).ne')))
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hμS : ∀ᵐ u ∂μ, u ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun u hu => Set.Ioc_subset_Icc_self hu
    have hcd := contDiffOn_weighted_paramIntegral isCompact_Icc isOpen_univ (Set.subset_univ _)
      hμS Selberg.Automorphic.Arch.isOpen_unitSet hw (contDiffOn_symH_mat j e hf)
    refine hcd.congr fun M _ => intervalIntegral.integral_of_le hpi4_le
  have hterm2 : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
      ∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f ⟨ort (asGL M), ort_mem _⟩) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ))) (Selberg.Automorphic.Arch.unitSet n) := by
    refine ContDiffOn.sum fun m _ => ?_
    have hd0 : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
        iteratedDeriv (2 * m + e) (symG j e f ⟨ort (asGL M), ort_mem _⟩) 0)
        (Selberg.Automorphic.Arch.unitSet n) := by
      have heq0 : Set.EqOn
          (fun M : Selberg.Automorphic.Arch.Mat n =>
            iteratedDeriv (2 * m + e) (symG j e f ⟨ort (asGL M), ort_mem _⟩) 0)
          (fun M : Selberg.Automorphic.Arch.Mat n =>
            ∑ q ∈ Finset.range (2 * m + e + 1),
              (arcsinCoeff (2 * m + e) q 0 : ℂ) *
                symH j (e + q) ((leftRotK j)^[q] f) ⟨ort (asGL M), ort_mem _⟩ 0)
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M _
        simpa [Real.arcsin_zero] using
          iteratedDeriv_symG j e (2 * m + e) hf ⟨ort (asGL M), ort_mem _⟩ (t := 0) ⟨by norm_num, by norm_num⟩
      refine (ContDiffOn.sum fun q _ => contDiffOn_const.mul
        ((contDiffOn_symH_mat j (e + q) (isSmoothK_leftRotK_iter j q hf)).comp
          (contDiffOn_id.prodMk contDiffOn_const) fun M hM => ⟨hM, Set.mem_univ _⟩)).congr heq0
    exact ((contDiffOn_const.mul hd0).mul contDiffOn_const).mul contDiffOn_const
  exact ((contDiffOn_const.mul hterm1).add hterm2).add
    (contDiffOn_const.mul (contDiffOn_intertwineTerm3 N j e hs hf))

theorem isSmoothK_intertwineNorm {n : ℕ} (j : Fin (n - 1)) (e : ℕ) (s : ℂ)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    IsSmoothK (fun k => intertwineNorm j e s f k) := by
  unfold intertwineNorm
  have hNs : -((2 * intertwineN s + e : ℕ) : ℝ) < s.re := by
    have hfl : max 0 (-s.re) < (Nat.floor (max 0 (-s.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : -s.re ≤ max 0 (-s.re) := le_max_right _ _
    simp only [intertwineN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hfl0 : (0 : ℝ) ≤ (Nat.floor (max 0 (-s.re)) : ℝ) := Nat.cast_nonneg _
    linarith
  exact isSmoothK_intertwineNormN (intertwineN s) j e hNs hf

def expK {n : ℕ} {Y : RM n} (hY : Yᵀ = -Y) (t : ℝ) : Ksub n :=
  ⟨expGL (t • Y), expGL_mem_Ksub_of_skew (by rw [transpose_smul, hY, smul_neg])⟩

theorem expK_add {n : ℕ} {Y : RM n} (hY : Yᵀ = -Y) (t s : ℝ) :
    expK hY (t + s) = expK hY t * expK hY s := by
  apply Subtype.ext
  apply Units.ext
  change NormedSpace.exp ((t + s) • Y) = NormedSpace.exp (t • Y) * NormedSpace.exp (s • Y)
  rw [add_smul]
  have hcomm : Commute (t • Y) (s • Y) := by
    show (t • Y) * (s • Y) = (s • Y) * (t • Y)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
  exact Matrix.exp_add_of_commute (t • Y) (s • Y) hcomm

theorem hasDerivAt_flatExt_expK {n : ℕ} {Y : RM n} (hY : Yᵀ = -Y) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) (k : Ksub n) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => f (k * expK hY t))
      (ArchR Y (flatExt f) ((k * expK hY t₀ : Ksub n) : RealG n)) t₀ := by
  have hd0 : HasDerivAt (fun h : ℝ => flatExt f ((k * expK hY t₀ : Ksub n) * expGL (h • Y)))
      (ArchR Y (flatExt f) ((k * expK hY t₀ : Ksub n) : RealG n)) 0 := by
    change HasDerivAt _ (Selberg.Automorphic.Arch.R Y (flatExt f) _) 0
    rw [Selberg.Automorphic.Arch.R_eq hf Y]
    exact Selberg.Automorphic.Arch.hasDerivAt_R hf Y _
  have hsub : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  have hd0' : HasDerivAt (fun h : ℝ => flatExt f ((k * expK hY t₀ : Ksub n) * expGL (h • Y)))
      (ArchR Y (flatExt f) ((k * expK hY t₀ : Ksub n) : RealG n)) (t₀ - t₀) := by
    simpa [sub_self] using hd0
  have hcomp := HasDerivAt.scomp (h := fun t : ℝ => t - t₀) t₀ hd0' hsub
  simp only [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  have hmul : ((k * expK hY t₀ : Ksub n) : RealG n) * expGL ((t - t₀) • Y) =
      ((k * expK hY t : Ksub n) : RealG n) := by
    have he : expK hY t₀ * expK hY (t - t₀) = expK hY t := by
      rw [← expK_add hY, add_sub_cancel]
    have hval := congrArg (fun x : Ksub n => ((k * x : Ksub n) : RealG n)) he
    simpa [Subgroup.coe_mul, mul_assoc, expK] using hval
  rw [hmul, flatExt_k]

theorem archR_leftRotK {n : ℕ} (j : Fin (n - 1)) {Y : RM n} (hY : Yᵀ = -Y) {f : Ksub n → ℂ}
    (hf : IsSmoothK f) (k : Ksub n) :
    ArchR Y (flatExt (leftRotK j f)) (k : RealG n) =
      leftRotK j (fun k' => ArchR Y (flatExt f) (k' : RealG n)) k := by
  have h1 : ArchR Y (flatExt (leftRotK j f)) (k : RealG n) =
      ArchR Y (leftRotDeriv j (flatExt f)) (k : RealG n) := by
    change Selberg.Automorphic.Arch.R Y (flatExt (leftRotK j f)) (k : RealG n) =
      Selberg.Automorphic.Arch.R Y (leftRotDeriv j (flatExt f)) (k : RealG n)
    unfold Selberg.Automorphic.Arch.R
    congr 1; funext t
    have hmem : (k : RealG n) * expGL (t • Y) ∈ Ksub n := (k * expK hY t).2
    exact flatExt_k (leftRotK j f) ⟨(k : RealG n) * expGL (t • Y), hmem⟩
  rw [h1, leftRotDeriv_comm_archR j hf Y (k : RealG n)]
  unfold leftRotK leftRotDeriv
  congr 1; funext θ
  have hmem : emb2 j (rot2 θ) * (k : RealG n) ∈ Ksub n := (emb2K j (rot2K θ) * k).2
  exact (flatExt_k (fun k' => ArchR Y (flatExt f) (k' : RealG n)) ⟨emb2 j (rot2 θ) * (k : RealG n), hmem⟩).symm

theorem isSmoothK_archR {n : ℕ} {Y : RM n} {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    IsSmoothK (fun k : Ksub n => ArchR Y (flatExt f) (k : RealG n)) := by
  have hV : ArchSmooth (ArchR Y (flatExt f)) := Selberg.Automorphic.Arch.smooth_R hf Y
  have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k : Ksub n => ArchR Y (flatExt f) (k : RealG n))))
      (fun M => Selberg.Automorphic.Arch.ext (ArchR Y (flatExt f))
        (Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n)))
      (Selberg.Automorphic.Arch.unitSet n) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    have has : asGL M = hu.unit := by simp [asGL, hu]
    dsimp only
    rw [Selberg.Automorphic.Arch.ext_toMat]
    simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, has]
  have hort_smooth : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n))
      (Selberg.Automorphic.Arch.unitSet n) := by
    rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b; exact (iw_smooth a).2 b
  exact (hV.comp hort_smooth fun M _ => Selberg.Automorphic.Arch.toMat_mem _).congr hflat

theorem archR_leftRotK_iter {n : ℕ} (j : Fin (n - 1)) {Y : RM n} (hY : Yᵀ = -Y) (r : ℕ)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    ArchR Y (flatExt ((leftRotK j)^[r] f)) (k : RealG n) =
      ((leftRotK j)^[r] (fun k' => ArchR Y (flatExt f) (k' : RealG n))) k := by
  induction r generalizing f k with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := ih (isSmoothK_leftRotK j hf) k
    rw [h1]
    have heq : (fun k' : Ksub n => ArchR Y (flatExt (leftRotK j f)) (k' : RealG n)) =
        leftRotK j (fun k' : Ksub n => ArchR Y (flatExt f) (k' : RealG n)) := by
      funext k'; exact archR_leftRotK j hY hf k'
    rw [heq]

theorem hasDerivAt_symH_expK {n : ℕ} (j : Fin (n - 1)) (e : ℕ) {Y : RM n} (hY : Yᵀ = -Y)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) (u t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => symH j e f (k * expK hY t) u)
      (symH j e (fun k' => ArchR Y (flatExt f) (k' : RealG n)) (k * expK hY t₀) u) t₀ := by
  unfold symH
  have h1 := hasDerivAt_flatExt_expK hY hf (emb2K j (rot2K u) * k) t₀
  have h2 := (hasDerivAt_flatExt_expK hY hf (emb2K j (rot2K (-u)) * k) t₀).const_mul ((-1 : ℂ) ^ e)
  simp only [mul_assoc] at h1 h2
  exact h1.add h2

theorem archR_intertwineNormN {n : ℕ} (N : ℕ) (j : Fin (n - 1)) (e : ℕ) {Y : RM n} (hY : Yᵀ = -Y)
    {s : ℂ} (hs : -((2 * N + e : ℕ) : ℝ) < s.re) {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    ArchR Y (flatExt (fun k' => intertwineNormN N j e s f k')) (k : RealG n) =
      intertwineNormN N j e s (fun k' => ArchR Y (flatExt f) (k' : RealG n)) k := by
  have hsm := isSmoothK_intertwineNormN N j e hs hf
  have hR_eq : ArchR Y (flatExt (fun k' => intertwineNormN N j e s f k')) (k : RealG n) =
      deriv (fun t : ℝ => intertwineNormN N j e s f (k * expK hY t)) 0 := by
    have hd := hasDerivAt_flatExt_expK hY hsm k 0
    have he0 : expK hY 0 = 1 := Subtype.ext (Units.ext (by
      change NormedSpace.exp ((0 : ℝ) • Y) = 1; simp))
    rw [he0, mul_one] at hd
    exact hd.deriv.symm
  rw [hR_eq]
  set fY : Ksub n → ℂ := fun k' => ArchR Y (flatExt f) (k' : RealG n)
  have hfY : IsSmoothK fY := isSmoothK_archR hf
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hre_pos : 0 < (s + (2 * N + e : ℂ)).re := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs
    simp; linarith
  have hd1 : HasDerivAt (fun t : ℝ => ∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f (k * expK hY t) u)
      (∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e fY (k * expK hY 0) u) 0 := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc (Real.pi / 4) (Real.pi / 2))
    let w : ℝ → ℂ := fun u => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ))
    have hw : Integrable w μ :=
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu =>
            (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos])
              (by linarith [hu.2, Real.pi_pos])).ne')))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hcont_H : ∀ h : Ksub n → ℂ, IsSmoothK h → ∀ k' : Ksub n, Continuous (symH j e h k') := fun h hh k' =>
      (contDiff_rotCurve j hh k').continuous.add
        (continuous_const.mul ((contDiff_rotCurve j hh k').continuous.comp continuous_neg))
    have hsym_bd : ∀ k' : Ksub n, ∀ u : ℝ, ‖symH j e fY k' u‖ ≤ 2 * cmNorm 0 fY := fun k' u => by
      unfold symH
      calc ‖fY (emb2K j (rot2K u) * k') + (-1 : ℂ) ^ e * fY (emb2K j (rot2K (-u)) * k')‖
          ≤ ‖fY (emb2K j (rot2K u) * k')‖ + ‖(-1 : ℂ) ^ e * fY (emb2K j (rot2K (-u)) * k')‖ := norm_add_le _ _
        _ = ‖fY (emb2K j (rot2K u) * k')‖ + ‖fY (emb2K j (rot2K (-u)) * k')‖ := by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ cmNorm 0 fY + cmNorm 0 fY := add_le_add (norm_apply_le_cmNorm 0 hfY _) (norm_apply_le_cmNorm 0 hfY _)
        _ = 2 * cmNorm 0 fY := by ring
    change HasDerivAt (fun t : ℝ => ∫ u in (Real.pi / 4)..(Real.pi / 2), w u * symH j e f (k * expK hY t) u)
      (∫ u in (Real.pi / 4)..(Real.pi / 2), w u * symH j e fY (k * expK hY 0) u) 0
    simp_rw [intervalIntegral.integral_of_le hpi4_le]
    change HasDerivAt (fun t : ℝ => ∫ u, w u * symH j e f (k * expK hY t) u ∂μ)
      (∫ u, w u * symH j e fY (k * expK hY 0) u ∂μ) 0
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (F := fun t u => w u * symH j e f (k * expK hY t) u)
      (F' := fun t u => w u * symH j e fY (k * expK hY t) u)
      (bound := fun u => (2 * cmNorm 0 fY) * ‖w u‖) ?_ ?_ ?_ ?_ (hw.norm.const_mul _) ?_).2
    · exact Filter.Eventually.of_forall fun t =>
        hw.aestronglyMeasurable.mul ((hcont_H f hf _).continuousOn.aestronglyMeasurable measurableSet_Ioc)
    · refine (hw.norm.const_mul (2 * cmNorm 0 f)).mono'
        (hw.aestronglyMeasurable.mul ((hcont_H f hf _).continuousOn.aestronglyMeasurable measurableSet_Ioc)) ?_
      refine Filter.Eventually.of_forall fun u => ?_
      rw [norm_mul, mul_comm]
      have hbd0 : ‖symH j e f (k * expK hY 0) u‖ ≤ 2 * cmNorm 0 f := by
        unfold symH
        calc ‖f (emb2K j (rot2K u) * (k * expK hY 0)) + (-1 : ℂ) ^ e * f (emb2K j (rot2K (-u)) * (k * expK hY 0))‖
            ≤ ‖f _‖ + ‖(-1 : ℂ) ^ e * f _‖ := norm_add_le _ _
          _ = ‖f _‖ + ‖f _‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          _ ≤ cmNorm 0 f + cmNorm 0 f := add_le_add (norm_apply_le_cmNorm 0 hf _) (norm_apply_le_cmNorm 0 hf _)
          _ = 2 * cmNorm 0 f := by ring
      exact mul_le_mul_of_nonneg_right hbd0 (norm_nonneg _)
    · exact hw.aestronglyMeasurable.mul ((hcont_H fY hfY _).continuousOn.aestronglyMeasurable measurableSet_Ioc)
    · refine Filter.Eventually.of_forall fun u t _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hsym_bd _ u) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun u t _ => ?_
      exact (hasDerivAt_symH_expK j e hY hf k u t).const_mul (w u)
  have hd2 : HasDerivAt (fun t : ℝ => ∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f (k * expK hY t)) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ)))
      (∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e fY (k * expK hY 0)) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ))) 0 := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have h0 : HasDerivAt (fun t : ℝ => iteratedDeriv (2 * m + e) (symG j e f (k * expK hY t)) 0)
        (iteratedDeriv (2 * m + e) (symG j e fY (k * expK hY 0)) 0) 0 := by
      have hrew : (fun t : ℝ => iteratedDeriv (2 * m + e) (symG j e f (k * expK hY t)) 0) =
          fun t => ∑ q ∈ Finset.range (2 * m + e + 1),
            (arcsinCoeff (2 * m + e) q 0 : ℂ) *
              symH j (e + q) ((leftRotK j)^[q] f) (k * expK hY t) 0 := by
        funext t
        simpa [Real.arcsin_zero] using
          iteratedDeriv_symG j e (2 * m + e) hf (k * expK hY t) (t := 0) ⟨by norm_num, by norm_num⟩
      have hrew_Y : iteratedDeriv (2 * m + e) (symG j e fY (k * expK hY 0)) 0 =
          ∑ q ∈ Finset.range (2 * m + e + 1),
            (arcsinCoeff (2 * m + e) q 0 : ℂ) *
              symH j (e + q) ((leftRotK j)^[q] fY) (k * expK hY 0) 0 := by
        simpa [Real.arcsin_zero] using
          iteratedDeriv_symG j e (2 * m + e) hfY (k * expK hY 0) (t := 0) ⟨by norm_num, by norm_num⟩
      rw [hrew, hrew_Y]
      refine HasDerivAt.fun_sum fun q _ => ?_
      have hq := (hasDerivAt_symH_expK j (e + q) hY (isSmoothK_leftRotK_iter j q hf) k 0 0).const_mul
        (arcsinCoeff (2 * m + e) q 0 : ℂ)
      have hcomm : (fun k' : Ksub n => ArchR Y (flatExt ((leftRotK j)^[q] f)) (k' : RealG n)) = (leftRotK j)^[q] fY := by
        funext k'; exact archR_leftRotK_iter j hY q hf k'
      rwa [hcomm] at hq
    exact ((h0.const_mul _).mul_const _).mul_const _
  have hd3 : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log x : ℂ)) *
          taylorRem (2 * N + e) (symG j e f (k * expK hY t)) x)
      (∫ x in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log x : ℂ)) *
          taylorRem (2 * N + e) (symG j e fY (k * expK hY 0)) x) 0 := by
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 cHalfPi)
    let w : ℝ → ℂ := fun x => Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log x : ℂ))
    have hw : Integrable w μ := integrableOn_cexp_log_Ioc hre_pos cHalfPi_pos
    have hrem_deriv : ∀ x ∈ Set.Icc (0 : ℝ) cHalfPi, ∀ t₀ : ℝ,
        HasDerivAt (fun t : ℝ => taylorRem (2 * N + e) (symG j e f (k * expK hY t)) x)
          (taylorRem (2 * N + e) (symG j e fY (k * expK hY t₀)) x) t₀ := by
      intro x hx t₀
      cases hM : 2 * N + e with
      | zero =>
        simp only [taylorRem, symG]
        exact (hasDerivAt_symH_expK j e hY hf k (Real.arcsin x) t₀).const_mul _
      | succ k' =>
        simp only [taylorRem]
        refine HasDerivAt.const_mul _ ?_
        let μ₂ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
        have hμ₂_fin : IsFiniteMeasure μ₂ :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have heq_τ : ∀ t : ℝ, (∫ τ in (0 : ℝ)..1,
            (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f (k * expK hY t)) (x * τ)) =
            ∫ τ, (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f (k * expK hY t)) (x * τ) ∂μ₂ :=
          fun t => intervalIntegral.integral_of_le zero_le_one
        simp_rw [heq_τ]
        rw [intervalIntegral.integral_of_le zero_le_one]
        change HasDerivAt (fun t : ℝ => ∫ τ, (((1 - τ) ^ k' : ℝ) : ℂ) *
            iteratedDeriv (k' + 1) (symG j e f (k * expK hY t)) (x * τ) ∂μ₂)
          (∫ τ, (((1 - τ) ^ k' : ℝ) : ℂ) *
            iteratedDeriv (k' + 1) (symG j e fY (k * expK hY t₀)) (x * τ) ∂μ₂) t₀
        have hbd_coeff : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Finset.range (k' + 2),
            ∀ y ∈ Set.Icc (0 : ℝ) cHalfPi, |arcsinCoeff (k' + 1) r y| ≤ C := by
          have hex : ∀ r : ℕ, ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ y ∈ Set.Icc (0 : ℝ) cHalfPi, |arcsinCoeff (k' + 1) r y| ≤ Cr := by
            intro r
            have hc : ContinuousOn (arcsinCoeff (k' + 1) r) (Set.Icc 0 cHalfPi) :=
              (contDiffOn_arcsinCoeff (k' + 1) r).continuousOn.mono
                fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 cHalfPi_lt_one⟩
            obtain ⟨Cr, hCr⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
            refine ⟨max Cr 0, le_max_right _ _, fun y hy => ?_⟩
            have hy' := hCr y hy
            rw [Real.norm_eq_abs] at hy'
            exact hy'.trans (le_max_left _ _)
          choose Cr hCr0 hCr using hex
          refine ⟨∑ r ∈ Finset.range (k' + 2), Cr r, Finset.sum_nonneg fun r _ => hCr0 r, fun r hr y hy => ?_⟩
          exact (hCr r y hy).trans (Finset.single_le_sum (fun r' _ => hCr0 r') hr)
        obtain ⟨C, hC0, hC⟩ := hbd_coeff
        let B : ℝ := C * ∑ r ∈ Finset.range (k' + 2), (2 * cmNorm 0 ((leftRotK j)^[r] fY))
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
          (F := fun t τ => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f (k * expK hY t)) (x * τ))
          (F' := fun t τ => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e fY (k * expK hY t)) (x * τ))
          (bound := fun _ => B) ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
        · exact Filter.Eventually.of_forall fun t =>
            ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow k')).continuousOn.mul
              ((contDiffOn_iteratedDeriv_Ioo (contDiffOn_symG j e hf (k * expK hY t)) (k' + 1)).continuousOn.comp
                (continuous_const_mul x).continuousOn fun τ hτ =>
                  ⟨by nlinarith [hx.1, hτ.1], by nlinarith [hx.1, hx.2, hτ.1, hτ.2, cHalfPi_lt_one]⟩)).aestronglyMeasurable
              measurableSet_Ioc
        · exact ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow k')).continuousOn.mul
            ((contDiffOn_iteratedDeriv_Ioo (contDiffOn_symG j e hf (k * expK hY t₀)) (k' + 1)).continuousOn.comp
              (continuous_const_mul x).continuousOn fun τ hτ =>
                ⟨by nlinarith [hx.1, hτ.1], by nlinarith [hx.1, hx.2, hτ.1, hτ.2, cHalfPi_lt_one]⟩)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        · exact ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow k')).continuousOn.mul
            ((contDiffOn_iteratedDeriv_Ioo (contDiffOn_symG j e hfY (k * expK hY t₀)) (k' + 1)).continuousOn.comp
              (continuous_const_mul x).continuousOn fun τ hτ =>
                ⟨by nlinarith [hx.1, hτ.1], by nlinarith [hx.1, hx.2, hτ.1, hτ.2, cHalfPi_lt_one]⟩)).aestronglyMeasurable
            measurableSet_Ioc
        · rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun τ hτ t _ => ?_
          have hxt_Icc : x * τ ∈ Set.Icc (0 : ℝ) cHalfPi :=
            ⟨mul_nonneg hx.1 hτ.1.le, by nlinarith [hx.1, hx.2, hτ.1, hτ.2]⟩
          have hxt_Ioo : x * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
            ⟨by linarith [hxt_Icc.1], lt_of_le_of_lt hxt_Icc.2 cHalfPi_lt_one⟩
          rw [iteratedDeriv_symG j e (k' + 1) hfY (k * expK hY t) hxt_Ioo, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hτ.2]) _)]
          have h1τ : (1 - τ) ^ k' ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
          calc (1 - τ) ^ k' * ‖∑ r ∈ Finset.range (k' + 2),
                (arcsinCoeff (k' + 1) r (x * τ) : ℂ) *
                  symH j (e + r) ((leftRotK j)^[r] fY) (k * expK hY t) (Real.arcsin (x * τ))‖
              ≤ 1 * ∑ r ∈ Finset.range (k' + 2),
                ‖(arcsinCoeff (k' + 1) r (x * τ) : ℂ) *
                  symH j (e + r) ((leftRotK j)^[r] fY) (k * expK hY t) (Real.arcsin (x * τ))‖ :=
                mul_le_mul h1τ (norm_sum_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ ∑ r ∈ Finset.range (k' + 2), C * (2 * cmNorm 0 ((leftRotK j)^[r] fY)) := by
                rw [one_mul]
                refine Finset.sum_le_sum fun r hr => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                refine mul_le_mul (hC r hr (x * τ) hxt_Icc) ?_ (norm_nonneg _) hC0
                unfold symH
                have hsm_r := isSmoothK_leftRotK_iter j r hfY
                calc ‖((leftRotK j)^[r] fY) _ + (-1 : ℂ) ^ (e + r) * ((leftRotK j)^[r] fY) _‖
                    ≤ ‖((leftRotK j)^[r] fY) _‖ + ‖(-1 : ℂ) ^ (e + r) * ((leftRotK j)^[r] fY) _‖ := norm_add_le _ _
                  _ = ‖((leftRotK j)^[r] fY) _‖ + ‖((leftRotK j)^[r] fY) _‖ := by
                      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                  _ ≤ cmNorm 0 ((leftRotK j)^[r] fY) + cmNorm 0 ((leftRotK j)^[r] fY) :=
                      add_le_add (norm_apply_le_cmNorm 0 hsm_r _) (norm_apply_le_cmNorm 0 hsm_r _)
                  _ = 2 * cmNorm 0 ((leftRotK j)^[r] fY) := by ring
            _ = B := (Finset.mul_sum _ _ _).symm
        · rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun τ hτ t _ => ?_
          have hxt_Ioo : x * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
            ⟨by nlinarith [hx.1, hτ.1], by nlinarith [hx.1, hx.2, hτ.1, hτ.2, cHalfPi_lt_one]⟩
          have hrew : (fun t' : ℝ => iteratedDeriv (k' + 1) (symG j e f (k * expK hY t')) (x * τ)) =
              fun t' => ∑ r ∈ Finset.range (k' + 2),
                (arcsinCoeff (k' + 1) r (x * τ) : ℂ) *
                  symH j (e + r) ((leftRotK j)^[r] f) (k * expK hY t') (Real.arcsin (x * τ)) := by
            funext t'; exact iteratedDeriv_symG j e (k' + 1) hf (k * expK hY t') hxt_Ioo
          refine HasDerivAt.const_mul _ ?_
          rw [hrew, iteratedDeriv_symG j e (k' + 1) hfY (k * expK hY t) hxt_Ioo]
          refine HasDerivAt.fun_sum fun r _ => ?_
          have hq := (hasDerivAt_symH_expK j (e + r) hY (isSmoothK_leftRotK_iter j r hf) k
            (Real.arcsin (x * τ)) t).const_mul (arcsinCoeff (k' + 1) r (x * τ) : ℂ)
          have hcomm : (fun k' : Ksub n => ArchR Y (flatExt ((leftRotK j)^[r] f)) (k' : RealG n)) = (leftRotK j)^[r] fY := by
            funext k'; exact archR_leftRotK_iter j hY r hf k'
          rwa [hcomm] at hq
    have hrem_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) cHalfPi,
        ‖taylorRem (2 * N + e) (symG j e fY (k * expK hY t)) x‖ ≤ B := by
      cases hM : 2 * N + e with
      | zero =>
        have hc : ContinuousOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹) (Set.Icc 0 cHalfPi) :=
          (contDiffOn_arcsinCoeff 0 0).continuousOn.mono
            fun x hx => ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 cHalfPi_lt_one⟩
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        have hcm0 := cmNorm_nonneg 0 hfY
        refine ⟨max C 0 * (2 * cmNorm 0 fY), by positivity, fun t x hx => ?_⟩
        simp only [taylorRem, symG, norm_mul, ← Complex.ofReal_inv, Complex.norm_real]
        refine mul_le_mul ((hC x hx).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
        unfold symH
        calc ‖fY _ + (-1 : ℂ) ^ e * fY _‖ ≤ ‖fY _‖ + ‖(-1 : ℂ) ^ e * fY _‖ := norm_add_le _ _
          _ = ‖fY _‖ + ‖fY _‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          _ ≤ cmNorm 0 fY + cmNorm 0 fY := add_le_add (norm_apply_le_cmNorm 0 hfY _) (norm_apply_le_cmNorm 0 hfY _)
          _ = 2 * cmNorm 0 fY := by ring
      | succ k' =>
        have hex : ∀ r : ℕ, ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ y ∈ Set.Icc (0 : ℝ) cHalfPi, |arcsinCoeff (k' + 1) r y| ≤ Cr := by
          intro r
          have hc : ContinuousOn (arcsinCoeff (k' + 1) r) (Set.Icc 0 cHalfPi) :=
            (contDiffOn_arcsinCoeff (k' + 1) r).continuousOn.mono
              fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 cHalfPi_lt_one⟩
          obtain ⟨Cr, hCr⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
          refine ⟨max Cr 0, le_max_right _ _, fun y hy => ?_⟩
          have hy' := hCr y hy
          rw [Real.norm_eq_abs] at hy'
          exact hy'.trans (le_max_left _ _)
        choose Cr hCr0 hCr using hex
        let C : ℝ := ∑ r ∈ Finset.range (k' + 2), Cr r
        have hC0 : 0 ≤ C := Finset.sum_nonneg fun r _ => hCr0 r
        have hsum_cm0 : 0 ≤ ∑ r ∈ Finset.range (k' + 2), (2 * cmNorm 0 ((leftRotK j)^[r] fY)) :=
          Finset.sum_nonneg fun r _ => mul_nonneg zero_le_two (cmNorm_nonneg _ (isSmoothK_leftRotK_iter j r hfY))
        let B : ℝ := (Nat.factorial k' : ℝ)⁻¹ * (C * ∑ r ∈ Finset.range (k' + 2), (2 * cmNorm 0 ((leftRotK j)^[r] fY)))
        refine ⟨B, by positivity, fun t x hx => ?_⟩
        simp only [taylorRem, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
        have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1) (C := C * ∑ r ∈ Finset.range (k' + 2), (2 * cmNorm 0 ((leftRotK j)^[r] fY)))
          (f := fun τ : ℝ => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e fY (k * expK hY t)) (x * τ))
          fun τ hτ => ?_
        · simpa [sub_zero, abs_one, mul_one] using hbd_int
        · rw [Set.uIoc_of_le zero_le_one] at hτ
          have hxt_Icc : x * τ ∈ Set.Icc (0 : ℝ) cHalfPi :=
            ⟨mul_nonneg hx.1 hτ.1.le, by nlinarith [hx.1, hx.2, hτ.1, hτ.2]⟩
          have hxt_Ioo : x * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
            ⟨by linarith [hxt_Icc.1], lt_of_le_of_lt hxt_Icc.2 cHalfPi_lt_one⟩
          rw [iteratedDeriv_symG j e (k' + 1) hfY (k * expK hY t) hxt_Ioo, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hτ.2]) _)]
          have h1τ : (1 - τ) ^ k' ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
          calc (1 - τ) ^ k' * ‖∑ r ∈ Finset.range (k' + 2),
                (arcsinCoeff (k' + 1) r (x * τ) : ℂ) *
                  symH j (e + r) ((leftRotK j)^[r] fY) (k * expK hY t) (Real.arcsin (x * τ))‖
              ≤ 1 * ∑ r ∈ Finset.range (k' + 2),
                ‖(arcsinCoeff (k' + 1) r (x * τ) : ℂ) *
                  symH j (e + r) ((leftRotK j)^[r] fY) (k * expK hY t) (Real.arcsin (x * τ))‖ :=
                mul_le_mul h1τ (norm_sum_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ ∑ r ∈ Finset.range (k' + 2), C * (2 * cmNorm 0 ((leftRotK j)^[r] fY)) := by
                rw [one_mul]
                refine Finset.sum_le_sum fun r hr => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                refine mul_le_mul ((hCr r (x * τ) hxt_Icc).trans (Finset.single_le_sum (fun r' _ => hCr0 r') hr))
                  ?_ (norm_nonneg _) hC0
                unfold symH
                have hsm_r := isSmoothK_leftRotK_iter j r hfY
                calc ‖((leftRotK j)^[r] fY) _ + (-1 : ℂ) ^ (e + r) * ((leftRotK j)^[r] fY) _‖
                    ≤ ‖((leftRotK j)^[r] fY) _‖ + ‖(-1 : ℂ) ^ (e + r) * ((leftRotK j)^[r] fY) _‖ := norm_add_le _ _
                  _ = ‖((leftRotK j)^[r] fY) _‖ + ‖((leftRotK j)^[r] fY) _‖ := by
                      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                  _ ≤ cmNorm 0 ((leftRotK j)^[r] fY) + cmNorm 0 ((leftRotK j)^[r] fY) :=
                      add_le_add (norm_apply_le_cmNorm 0 hsm_r _) (norm_apply_le_cmNorm 0 hsm_r _)
                  _ = 2 * cmNorm 0 ((leftRotK j)^[r] fY) := by ring
            _ = C * ∑ r ∈ Finset.range (k' + 2), (2 * cmNorm 0 ((leftRotK j)^[r] fY)) :=
                (Finset.mul_sum _ _ _).symm
    obtain ⟨B, hB0, hB⟩ := hrem_bd
    change HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..cHalfPi,
        w x * taylorRem (2 * N + e) (symG j e f (k * expK hY t)) x)
      (∫ x in (0 : ℝ)..cHalfPi,
        w x * taylorRem (2 * N + e) (symG j e fY (k * expK hY 0)) x) 0
    simp_rw [intervalIntegral.integral_of_le cHalfPi_pos.le]
    change HasDerivAt (fun t : ℝ => ∫ x, w x * taylorRem (2 * N + e) (symG j e f (k * expK hY t)) x ∂μ)
      (∫ x, w x * taylorRem (2 * N + e) (symG j e fY (k * expK hY 0)) x ∂μ) 0
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (F := fun t x => w x * taylorRem (2 * N + e) (symG j e f (k * expK hY t)) x)
      (F' := fun t x => w x * taylorRem (2 * N + e) (symG j e fY (k * expK hY t)) x)
      (bound := fun x => B * ‖w x‖) ?_ ?_ ?_ ?_ (hw.norm.const_mul B) ?_).2
    · exact Filter.Eventually.of_forall fun t =>
        hw.aestronglyMeasurable.mul
          (((continuousOn_taylorRem_symG (2 * N + e) j e hf (k * expK hY t)).mono
            Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    · obtain ⟨B0, hB0'⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuousOn_taylorRem_symG (2 * N + e) j e hf (k * expK hY 0))
      refine (hw.norm.const_mul (max B0 0)).mono'
        (hw.aestronglyMeasurable.mul
          (((continuousOn_taylorRem_symG (2 * N + e) j e hf (k * expK hY 0)).mono
            Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB0' x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _))
        (norm_nonneg _)
    · exact hw.aestronglyMeasurable.mul
        (((continuousOn_taylorRem_symG (2 * N + e) j e hfY (k * expK hY 0)).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun x hx t _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB t x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun x hx t _ => ?_
      exact (hrem_deriv x (Set.Ioc_subset_Icc_self hx) t).const_mul (w x)
  have htotal : HasDerivAt (fun t : ℝ => intertwineNormN N j e s f (k * expK hY t))
      (intertwineNormN N j e s fY (k * expK hY 0)) 0 :=
    ((hd1.const_mul (Complex.Gammaℝ (s + (e : ℂ)))⁻¹).add hd2).add
      (hd3.const_mul (Complex.Gammaℝ (s + (e : ℂ)))⁻¹)
  have he0 : expK hY 0 = 1 := Subtype.ext (Units.ext (by
    change NormedSpace.exp ((0 : ℝ) • Y) = 1; simp))
  rw [htotal.deriv, he0, mul_one]

theorem lieIter_intertwineNormN {n : ℕ} (L : List (Fin n × Fin n)) (N : ℕ) (j : Fin (n - 1))
    (e : ℕ) {s : ℂ} (hs : -((2 * N + e : ℕ) : ℝ) < s.re) {f : Ksub n → ℂ} (hf : IsSmoothK f)
    (k : Ksub n) :
    lieIter L (flatExt (fun k' => intertwineNormN N j e s f k')) (k : RealG n) =
      intertwineNormN N j e s (fun k' => lieIter L (flatExt f) (k' : RealG n)) k := by
  induction L generalizing k with
  | nil =>
    simp [lieIter, flatExt_k]
  | cons p L ih =>
    have hcons : ∀ V : RealG n → ℂ, lieIter (p :: L) V = ArchR (soBasis n p) (lieIter L V) := fun _ => rfl
    rw [hcons, hcons]
    have hsm_L : IsSmoothK (fun k' : Ksub n => lieIter L (flatExt f) (k' : RealG n)) := by
      have hV := smooth_lieIter L hf
      have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k' : Ksub n => lieIter L (flatExt f) (k' : RealG n))))
          (fun M => Selberg.Automorphic.Arch.ext (lieIter L (flatExt f))
            (Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n)))
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM
        have hu : IsUnit (Matrix.of M) := hM
        have has : asGL M = hu.unit := by simp [asGL, hu]
        dsimp only
        rw [Selberg.Automorphic.Arch.ext_toMat]
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, has]
      have hort_smooth : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
          Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n))
          (Selberg.Automorphic.Arch.unitSet n) := by
        rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b; exact (iw_smooth a).2 b
      exact (hV.comp hort_smooth fun M _ => Selberg.Automorphic.Arch.toMat_mem _).congr hflat
    have hR1 : ArchR (soBasis n p) (lieIter L (flatExt (fun k' => intertwineNormN N j e s f k'))) (k : RealG n) =
        ArchR (soBasis n p) (flatExt (fun k' => intertwineNormN N j e s
          (fun k'' => lieIter L (flatExt f) (k'' : RealG n)) k')) (k : RealG n) := by
      change Selberg.Automorphic.Arch.R (soBasis n p) _ _ = Selberg.Automorphic.Arch.R (soBasis n p) _ _
      unfold Selberg.Automorphic.Arch.R
      congr 1; funext t
      have hmem : (k : RealG n) * expGL (t • soBasis n p) ∈ Ksub n := (k * expK (soBasis_skew p) t).2
      rw [ih ⟨(k : RealG n) * expGL (t • soBasis n p), hmem⟩,
        flatExt_k _ ⟨(k : RealG n) * expGL (t • soBasis n p), hmem⟩]
    rw [hR1, archR_intertwineNormN N j e (soBasis_skew p) hs hsm_L k]
    have hfun : (fun k'' : Ksub n => ArchR (soBasis n p)
        (flatExt (fun k' : Ksub n => lieIter L (flatExt f) (k' : RealG n))) (k'' : RealG n)) =
        fun k'' : Ksub n => ArchR (soBasis n p) (lieIter L (flatExt f)) (k'' : RealG n) := by
      funext k''
      change Selberg.Automorphic.Arch.R (soBasis n p) _ _ = Selberg.Automorphic.Arch.R (soBasis n p) _ _
      unfold Selberg.Automorphic.Arch.R
      congr 1; funext t
      have hmem : (k'' : RealG n) * expGL (t • soBasis n p) ∈ Ksub n := (k'' * expK (soBasis_skew p) t).2
      exact flatExt_k (fun k' => lieIter L (flatExt f) (k' : RealG n))
        ⟨(k'' : RealG n) * expGL (t • soBasis n p), hmem⟩
    rw [hfun]

theorem exists_norm_intertwineNormN_le (n N : ℕ) (j : Fin (n - 1)) (e : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKre : ∀ s ∈ K, -((2 * N + e : ℕ) : ℝ) + 1 ≤ s.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ (f : Ksub n → ℂ), IsSmoothK f → ∀ k : Ksub n,
      ‖intertwineNormN N j e s f k‖ ≤ C * cmNorm (2 * N + e) f := by
  have hgam_cont : Continuous (fun s : ℂ => (Complex.Gammaℝ (s + (e : ℂ)))⁻¹) :=
    (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))).continuous
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn hgam_cont.continuousOn
  have hBg0 : 0 ≤ max Bg 0 := le_max_right _ _
  obtain ⟨Bsin, hBsin⟩ := hK.exists_bound_of_continuousOn
    (continuous_const.rpow (Complex.continuous_re.sub continuous_const) (fun _ => Or.inl cHalfPi_pos.ne')).continuousOn
  have hBsin0 : 0 ≤ max (max Bsin 0) 1 := le_trans zero_le_one (le_max_right _ _)
  have hterm2_bd : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ s ∈ K, ∀ (f : Ksub n → ℂ), IsSmoothK f → ∀ k : Ksub n,
      ‖∑ m ∈ Finset.range N,
        ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ))‖ ≤ C2 * cmNorm (2 * N + e) f := by
    have hex_m : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ s ∈ K, ∀ (f : Ksub n → ℂ), IsSmoothK f → ∀ k : Ksub n,
        ‖((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
          iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ))‖ ≤ Cm * cmNorm (2 * m + e) f := by
      intro m
      have hsc_cont : Continuous (fun s : ℂ =>
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) * invGammaRDiv m (s + (e : ℂ))) :=
        (Complex.continuous_exp.comp ((continuous_id.add continuous_const).mul continuous_const)).mul
          ((differentiable_invGammaRDiv m).continuous.comp (continuous_id.add continuous_const))
      obtain ⟨Bs, hBs⟩ := hK.exists_bound_of_continuousOn hsc_cont.continuousOn
      have hex_q : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (f : Ksub n → ℂ), IsSmoothK f →
          cmNorm 0 ((leftRotK j)^[q] f) ≤ Cq * cmNorm q f := fun q => by
        obtain ⟨Cq, hCq0, hCq⟩ := exists_cmNorm_leftRotK_iter_le n 0 q
        exact ⟨Cq, hCq0, fun f hf => by simpa using hCq j f hf⟩
      choose Cq hCq0 hCq using hex_q
      let Cd : ℝ := ∑ q ∈ Finset.range (2 * m + e + 1), |arcsinCoeff (2 * m + e) q 0| * (2 * Cq q)
      have hCd0 : 0 ≤ Cd := Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hCq0 q))
      have hBs0 : 0 ≤ max Bs 0 := le_max_right _ _
      refine ⟨(Nat.factorial (2 * m + e) : ℝ)⁻¹ * Cd * max Bs 0, by positivity, fun s hs f hf k => ?_⟩
      have hder := iteratedDeriv_symG j e (2 * m + e) hf k (t := 0) ⟨by norm_num, by norm_num⟩
      have hder_bd : ‖iteratedDeriv (2 * m + e) (symG j e f k) 0‖ ≤ Cd * cmNorm (2 * m + e) f := by
        rw [hder]
        calc ‖∑ q ∈ Finset.range (2 * m + e + 1),
              (arcsinCoeff (2 * m + e) q 0 : ℂ) *
                symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin 0)‖
            ≤ ∑ q ∈ Finset.range (2 * m + e + 1),
              ‖(arcsinCoeff (2 * m + e) q 0 : ℂ) *
                symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin 0)‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ Finset.range (2 * m + e + 1),
              (|arcsinCoeff (2 * m + e) q 0| * (2 * Cq q)) * cmNorm (2 * m + e) f := by
              refine Finset.sum_le_sum fun q hq => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hsm_q := isSmoothK_leftRotK_iter j q hf
              have hle_q : q ≤ 2 * m + e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              have hsym : ‖symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin 0)‖ ≤
                  2 * cmNorm 0 ((leftRotK j)^[q] f) := by
                unfold symH
                calc ‖_ + (-1 : ℂ) ^ (e + q) * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ (e + q) * _‖ := norm_add_le _ _
                  _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                  _ ≤ cmNorm 0 _ + cmNorm 0 _ := add_le_add (norm_apply_le_cmNorm 0 hsm_q _) (norm_apply_le_cmNorm 0 hsm_q _)
                  _ = 2 * cmNorm 0 _ := by ring
              calc ‖symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin 0)‖
                  ≤ 2 * cmNorm 0 ((leftRotK j)^[q] f) := hsym
                _ ≤ 2 * (Cq q * cmNorm q f) := mul_le_mul_of_nonneg_left (hCq q f hf) zero_le_two
                _ ≤ 2 * (Cq q * cmNorm (2 * m + e) f) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cmNorm_mono hle_q hf) (hCq0 q)) zero_le_two
                _ = 2 * Cq q * cmNorm (2 * m + e) f := by ring
          _ = Cd * cmNorm (2 * m + e) f := (Finset.sum_mul _ _ _).symm
      have hsc_bd : ‖Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
          invGammaRDiv m (s + (e : ℂ))‖ ≤ max Bs 0 := (hBs s hs).trans (le_max_left _ _)
      rw [show ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ * iteratedDeriv (2 * m + e) (symG j e f k) 0 *
          Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) * invGammaRDiv m (s + (e : ℂ)) =
          (((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ * iteratedDeriv (2 * m + e) (symG j e f k) 0) *
          (Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) * invGammaRDiv m (s + (e : ℂ))) by ring,
        norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have hfac0 : 0 ≤ (Nat.factorial (2 * m + e) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hcm0 := cmNorm_nonneg (2 * m + e) hf
      calc (Nat.factorial (2 * m + e) : ℝ)⁻¹ * ‖iteratedDeriv (2 * m + e) (symG j e f k) 0‖ *
            ‖Complex.exp ((s + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) * invGammaRDiv m (s + (e : ℂ))‖
          ≤ ((Nat.factorial (2 * m + e) : ℝ)⁻¹ * (Cd * cmNorm (2 * m + e) f)) * max Bs 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hder_bd hfac0) hsc_bd (norm_nonneg _) (by positivity)
        _ = (Nat.factorial (2 * m + e) : ℝ)⁻¹ * Cd * max Bs 0 * cmNorm (2 * m + e) f := by ring
    choose Cm hCm0 hCm using hex_m
    refine ⟨∑ m ∈ Finset.range N, Cm m, Finset.sum_nonneg fun m _ => hCm0 m, fun s hs f hf k => ?_⟩
    calc ‖∑ m ∈ Finset.range N, _‖ ≤ ∑ m ∈ Finset.range N, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range N, Cm m * cmNorm (2 * N + e) f := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hle : 2 * m + e ≤ 2 * N + e := by have := Finset.mem_range.mp hm; omega
          exact (hCm m s hs f hf k).trans (mul_le_mul_of_nonneg_left (cmNorm_mono hle hf) (hCm0 m))
      _ = (∑ m ∈ Finset.range N, Cm m) * cmNorm (2 * N + e) f := (Finset.sum_mul _ _ _).symm
  obtain ⟨C2, hC20, hC2⟩ := hterm2_bd
  have hrem_bd : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ (f : Ksub n → ℂ), IsSmoothK f → ∀ k : Ksub n,
      ∀ t ∈ Set.Icc (0 : ℝ) cHalfPi, ‖taylorRem (2 * N + e) (symG j e f k) t‖ ≤ Cr * cmNorm (2 * N + e) f := by
    cases hM : 2 * N + e with
    | zero =>
      have hc : ContinuousOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹) (Set.Icc 0 cHalfPi) :=
        (contDiffOn_arcsinCoeff 0 0).continuousOn.mono
          fun x hx => ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 cHalfPi_lt_one⟩
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine ⟨max C 0 * 2, by positivity, fun f hf k t ht => ?_⟩
      simp only [taylorRem, symG, norm_mul, ← Complex.ofReal_inv, Complex.norm_real]
      have hsym : ‖symH j e f k (Real.arcsin t)‖ ≤ 2 * cmNorm 0 f := by
        unfold symH
        calc ‖_ + (-1 : ℂ) ^ e * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ e * _‖ := norm_add_le _ _
          _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          _ ≤ cmNorm 0 f + cmNorm 0 f := add_le_add (norm_apply_le_cmNorm 0 hf _) (norm_apply_le_cmNorm 0 hf _)
          _ = 2 * cmNorm 0 f := by ring
      calc ‖(Real.sqrt (1 - t ^ 2))⁻¹‖ * ‖symH j e f k (Real.arcsin t)‖
          ≤ max C 0 * (2 * cmNorm 0 f) := mul_le_mul ((hC t ht).trans (le_max_left _ _)) hsym (norm_nonneg _) (le_max_right _ _)
        _ = max C 0 * 2 * cmNorm 0 f := by ring
    | succ k' =>
      have hex_q : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (f : Ksub n → ℂ), IsSmoothK f →
          cmNorm 0 ((leftRotK j)^[q] f) ≤ Cq * cmNorm q f := fun q => by
        obtain ⟨Cq, hCq0, hCq⟩ := exists_cmNorm_leftRotK_iter_le n 0 q
        exact ⟨Cq, hCq0, fun f hf => by simpa using hCq j f hf⟩
      choose Cq hCq0 hCq using hex_q
      have hex_a : ∀ q : ℕ, ∃ Aq : ℝ, 0 ≤ Aq ∧ ∀ y ∈ Set.Icc (0 : ℝ) cHalfPi, |arcsinCoeff (k' + 1) q y| ≤ Aq := by
        intro q
        have hc : ContinuousOn (arcsinCoeff (k' + 1) q) (Set.Icc 0 cHalfPi) :=
          (contDiffOn_arcsinCoeff (k' + 1) q).continuousOn.mono
            fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 cHalfPi_lt_one⟩
        obtain ⟨Aq, hAq⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        refine ⟨max Aq 0, le_max_right _ _, fun y hy => ?_⟩
        have hy' := hAq y hy
        rw [Real.norm_eq_abs] at hy'
        exact hy'.trans (le_max_left _ _)
      choose Aq hAq0 hAq using hex_a
      let Cr : ℝ := (Nat.factorial k' : ℝ)⁻¹ * ∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)
      have hCr_nonneg : 0 ≤ Cr := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
        (Finset.sum_nonneg fun q _ => mul_nonneg (hAq0 q) (mul_nonneg zero_le_two (hCq0 q)))
      refine ⟨Cr, hCr_nonneg, fun f hf k t ht => ?_⟩
      simp only [taylorRem, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * cmNorm (k' + 1) f)
        (f := fun τ : ℝ => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f k) (t * τ))
        fun τ hτ => ?_
      · have hbd' : ‖∫ τ in (0 : ℝ)..1, (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e f k) (t * τ)‖ ≤
            (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * cmNorm (k' + 1) f := by
          simpa [sub_zero, abs_one, mul_one] using hbd
        calc (Nat.factorial k' : ℝ)⁻¹ * ‖∫ τ in (0 : ℝ)..1, _‖
            ≤ (Nat.factorial k' : ℝ)⁻¹ * ((∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * cmNorm (k' + 1) f) :=
              mul_le_mul_of_nonneg_left hbd' (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = Cr * cmNorm (k' + 1) f := by simp only [Cr]; ring
      · rw [Set.uIoc_of_le zero_le_one] at hτ
        have htt_Icc : t * τ ∈ Set.Icc (0 : ℝ) cHalfPi :=
          ⟨mul_nonneg ht.1 hτ.1.le, by nlinarith [ht.1, ht.2, hτ.1, hτ.2]⟩
        have htt_Ioo : t * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [htt_Icc.1], lt_of_le_of_lt htt_Icc.2 cHalfPi_lt_one⟩
        rw [iteratedDeriv_symG j e (k' + 1) hf k htt_Ioo, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hτ.2]) _)]
        have h1τ : (1 - τ) ^ k' ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
        calc (1 - τ) ^ k' * ‖∑ q ∈ Finset.range (k' + 2), _‖
            ≤ 1 * ∑ q ∈ Finset.range (k' + 2),
              ‖(arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
                symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin (t * τ))‖ :=
              mul_le_mul h1τ (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ ∑ q ∈ Finset.range (k' + 2), (Aq q * (2 * Cq q)) * cmNorm (k' + 1) f := by
              rw [one_mul]
              refine Finset.sum_le_sum fun q hq => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
              refine mul_le_mul (hAq q (t * τ) htt_Icc) ?_ (norm_nonneg _) (hAq0 q)
              have hsm_q := isSmoothK_leftRotK_iter j q hf
              have hle_q : q ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
              have hsym : ‖symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin (t * τ))‖ ≤
                  2 * cmNorm 0 ((leftRotK j)^[q] f) := by
                unfold symH
                calc ‖_ + (-1 : ℂ) ^ (e + q) * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ (e + q) * _‖ := norm_add_le _ _
                  _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                  _ ≤ cmNorm 0 _ + cmNorm 0 _ := add_le_add (norm_apply_le_cmNorm 0 hsm_q _) (norm_apply_le_cmNorm 0 hsm_q _)
                  _ = 2 * cmNorm 0 _ := by ring
              calc ‖symH j (e + q) ((leftRotK j)^[q] f) k (Real.arcsin (t * τ))‖
                  ≤ 2 * cmNorm 0 ((leftRotK j)^[q] f) := hsym
                _ ≤ 2 * (Cq q * cmNorm q f) := mul_le_mul_of_nonneg_left (hCq q f hf) zero_le_two
                _ ≤ 2 * (Cq q * cmNorm (k' + 1) f) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cmNorm_mono hle_q hf) (hCq0 q)) zero_le_two
                _ = 2 * Cq q * cmNorm (k' + 1) f := by ring
          _ = (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * cmNorm (k' + 1) f := (Finset.sum_mul _ _ _).symm
  obtain ⟨Cr, hCr0, hCr⟩ := hrem_bd
  let C : ℝ := max Bg 0 * (max (max Bsin 0) 1 * 2 * (Real.pi / 4)) + C2 + max Bg 0 * (Cr * cHalfPi)
  have hc0 := cHalfPi_pos
  refine ⟨C, by positivity, fun s hs f hf k => ?_⟩
  have hBg_s : ‖(Complex.Gammaℝ (s + (e : ℂ)))⁻¹‖ ≤ max Bg 0 := (hBg s hs).trans (le_max_left _ _)
  have h1 : ‖(Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
      ∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u‖ ≤
      max Bg 0 * (max (max Bsin 0) 1 * 2 * (Real.pi / 4)) * cmNorm (2 * N + e) f := by
    rw [norm_mul]
    have hint1 : ‖∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u‖ ≤
        (max (max Bsin 0) 1 * (2 * cmNorm (2 * N + e) f)) * (Real.pi / 4) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.pi / 4) (b := Real.pi / 2)
        (C := max (max Bsin 0) 1 * (2 * cmNorm (2 * N + e) f))
        (f := fun u : ℝ => Complex.exp ((s - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e f k u)
        fun u hu => ?_
      · have hlen : |Real.pi / 2 - Real.pi / 4| = Real.pi / 4 := by
          rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, abs_of_pos (by positivity)]
        rwa [hlen] at hbd
      · rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
        have hsin_ge : cHalfPi ≤ Real.sin u := by
          unfold cHalfPi
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.2 hu.1.le
        have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le cHalfPi_pos hsin_ge
        have hsin_le1 : Real.sin u ≤ 1 := Real.sin_le_one u
        rw [norm_mul, Complex.norm_exp]
        have hre : ((s - 1) * (Real.log (Real.sin u) : ℂ)).re = (s.re - 1) * Real.log (Real.sin u) := by
          simp [Complex.mul_re]
        rw [hre, mul_comm (s.re - 1), ← Real.rpow_def_of_pos hsin_pos]
        have hrp_bd : (Real.sin u) ^ (s.re - 1) ≤ max (max Bsin 0) 1 := by
          by_cases hpos : 0 ≤ s.re - 1
          · exact (Real.rpow_le_rpow hsin_pos.le hsin_le1 hpos).trans (by rw [Real.one_rpow]; exact le_max_right _ _)
          · push Not at hpos
            have hcs : cHalfPi ^ (s.re - 1) ≤ Bsin := by
              have := hBsin s hs
              rwa [Real.norm_of_nonneg (Real.rpow_nonneg cHalfPi_pos.le _)] at this
            exact (Real.rpow_le_rpow_of_nonpos cHalfPi_pos hsin_ge hpos.le).trans
              (hcs.trans ((le_max_left _ _).trans (le_max_left _ _)))
        have hsym : ‖symH j e f k u‖ ≤ 2 * cmNorm (2 * N + e) f := by
          unfold symH
          have hm0 := cmNorm_mono (Nat.zero_le (2 * N + e)) hf
          calc ‖_ + (-1 : ℂ) ^ e * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ e * _‖ := norm_add_le _ _
            _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            _ ≤ cmNorm 0 f + cmNorm 0 f := add_le_add (norm_apply_le_cmNorm 0 hf _) (norm_apply_le_cmNorm 0 hf _)
            _ ≤ 2 * cmNorm (2 * N + e) f := by linarith
        exact mul_le_mul hrp_bd hsym (norm_nonneg _) hBsin0
    calc ‖(Complex.Gammaℝ (s + (e : ℂ)))⁻¹‖ * ‖∫ u in (Real.pi / 4)..(Real.pi / 2), _‖
        ≤ max Bg 0 * ((max (max Bsin 0) 1 * (2 * cmNorm (2 * N + e) f)) * (Real.pi / 4)) :=
          mul_le_mul hBg_s hint1 (norm_nonneg _) hBg0
      _ = max Bg 0 * (max (max Bsin 0) 1 * 2 * (Real.pi / 4)) * cmNorm (2 * N + e) f := by ring
  have h2 := hC2 s hs f hf k
  have h3 : ‖(Complex.Gammaℝ (s + (e : ℂ)))⁻¹ *
      ∫ t in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f k) t‖ ≤
      max Bg 0 * (Cr * cHalfPi) * cmNorm (2 * N + e) f := by
    rw [norm_mul]
    have hint3 : ‖∫ t in (0 : ℝ)..cHalfPi,
        Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f k) t‖ ≤
        (Cr * cmNorm (2 * N + e) f) * cHalfPi := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := cHalfPi)
        (C := Cr * cmNorm (2 * N + e) f)
        (f := fun t : ℝ => Complex.exp ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e f k) t)
        fun t ht => ?_
      · simpa [sub_zero, abs_of_pos cHalfPi_pos] using hbd
      · rw [Set.uIoc_of_le cHalfPi_pos.le] at ht
        rw [norm_mul, Complex.norm_exp]
        have hre : ((s + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)).re =
            (s.re + ((2 * N + e : ℕ) : ℝ) - 1) * Real.log t := by
          simp [Complex.mul_re]
        rw [hre, mul_comm (s.re + _ - 1), ← Real.rpow_def_of_pos ht.1]
        have hexp0 : 0 ≤ s.re + ((2 * N + e : ℕ) : ℝ) - 1 := by linarith [hKre s hs]
        have hrp1 : t ^ (s.re + ((2 * N + e : ℕ) : ℝ) - 1) ≤ 1 :=
          Real.rpow_le_one ht.1.le (ht.2.trans cHalfPi_lt_one.le) hexp0
        calc t ^ (s.re + ((2 * N + e : ℕ) : ℝ) - 1) * ‖taylorRem (2 * N + e) (symG j e f k) t‖
            ≤ 1 * (Cr * cmNorm (2 * N + e) f) :=
              mul_le_mul hrp1 (hCr f hf k t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _) zero_le_one
          _ = Cr * cmNorm (2 * N + e) f := one_mul _
    calc ‖(Complex.Gammaℝ (s + (e : ℂ)))⁻¹‖ * ‖∫ t in (0 : ℝ)..cHalfPi, _‖
        ≤ max Bg 0 * ((Cr * cmNorm (2 * N + e) f) * cHalfPi) :=
          mul_le_mul hBg_s hint3 (norm_nonneg _) hBg0
      _ = max Bg 0 * (Cr * cHalfPi) * cmNorm (2 * N + e) f := by ring
  unfold intertwineNormN
  calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ max Bg 0 * (max (max Bsin 0) 1 * 2 * (Real.pi / 4)) * cmNorm (2 * N + e) f +
        C2 * cmNorm (2 * N + e) f + max Bg 0 * (Cr * cHalfPi) * cmNorm (2 * N + e) f :=
        add_le_add (add_le_add h1 h2) h3
    _ = C * cmNorm (2 * N + e) f := by simp only [C]; ring

theorem cmNorm_lieWord_le {n : ℕ} (m r : ℕ) (w : SoWord n m) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    cmNorm r (fun k : Ksub n => lieWord w (flatExt f) (k : RealG n)) ≤
      (Fintype.card (SoWord n r) : ℝ) * cmNorm (r + m) f := by
  unfold cmNorm
  have hterm : ∀ w' : SoWord n r,
      supK (lieWord w' (flatExt (fun k : Ksub n => lieWord w (flatExt f) (k : RealG n)))) ≤ cmNorm (r + m) f := by
    intro w'
    refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hKeq : lieWord w' (flatExt (fun k' => lieWord w (flatExt f) (k' : RealG n))) (k : RealG n) =
        lieIter (List.ofFn w'.2 ++ List.ofFn w.2) (flatExt f) (k : RealG n) := by
      have h1 : lieWord w' (flatExt (fun k' => lieWord w (flatExt f) (k' : RealG n))) (k : RealG n) =
          lieWord w' (lieWord w (flatExt f)) (k : RealG n) :=
        lieIter_eq_on_Ksub _ (fun k' => flatExt_k _ k') k
      rw [h1, lieWord, lieWord, lieIter, lieIter, lieIter, List.foldr_append]
    rw [hKeq]
    let wcat : SoWord n (r + m) :=
      ⟨⟨w'.1.val + w.1.val, by omega⟩,
        fun i => if h : i.val < w'.1.val then w'.2 ⟨i.val, h⟩
          else w.2 ⟨i.val - w'.1.val, by have hi : i.val < w'.1.val + w.1.val := i.isLt; omega⟩⟩
    have hlist : List.ofFn wcat.2 = List.ofFn w'.2 ++ List.ofFn w.2 := by
      refine List.ext_getElem (by simp [wcat]) fun i h1 h2 => ?_
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, wcat]
    rw [← hlist]
    exact norm_lieWord_le_cmNorm (r + m) hf wcat k
  calc ∑ w' : SoWord n r, supK (lieWord w' (flatExt (fun k => lieWord w (flatExt f) (k : RealG n))))
      ≤ ∑ _w' : SoWord n r, cmNorm (r + m) f := Finset.sum_le_sum fun w' _ => hterm w'
    _ = (Fintype.card (SoWord n r) : ℝ) * cmNorm (r + m) f := by simp

theorem isSmoothK_lieWord {n : ℕ} (m : ℕ) (w : SoWord n m) {f : Ksub n → ℂ} (hf : IsSmoothK f) :
    IsSmoothK (fun k' : Ksub n => lieWord w (flatExt f) (k' : RealG n)) := by
  have hV := smooth_lieIter (List.ofFn w.2) hf
  have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k' : Ksub n => lieWord w (flatExt f) (k' : RealG n))))
      (fun M => Selberg.Automorphic.Arch.ext (lieWord w (flatExt f))
        (Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n)))
      (Selberg.Automorphic.Arch.unitSet n) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    have has : asGL M = hu.unit := by simp [asGL, hu]
    dsimp only
    rw [Selberg.Automorphic.Arch.ext_toMat]
    simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, has]
  have hort_smooth : ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      Selberg.Automorphic.Arch.toMat (ort (asGL M) : RM n))
      (Selberg.Automorphic.Arch.unitSet n) := by
    rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b; exact (iw_smooth a).2 b
  exact (hV.comp hort_smooth fun M _ => Selberg.Automorphic.Arch.toMat_mem _).congr hflat

theorem exists_cmNorm_intertwineNorm_le (n m : ℕ) (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s ∈ K, ∀ (f : Ksub n → ℂ), IsSmoothK f →
      cmNorm m (fun k => intertwineNorm j e s f k) ≤ C * cmNorm M f := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let N : ℕ := Nat.floor (max 0 R) + 1
  have hKre : ∀ s ∈ K, -((2 * N + e : ℕ) : ℝ) + 1 ≤ s.re := by
    intro s hs
    have hns : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs
    have hre : -R ≤ s.re := by
      have := Complex.abs_re_le_norm s
      linarith [(abs_le.mp (this.trans hns)).1]
    have hfl : max 0 R < (Nat.floor (max 0 R) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hleR : R ≤ max 0 R := le_max_right _ _
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hfl0 : (0 : ℝ) ≤ (Nat.floor (max 0 R) : ℝ) := Nat.cast_nonneg _
    simp only [N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_intertwineNormN_le n N j e hK hKre
  refine ⟨2 * N + e + m,
    (Fintype.card (SoWord n m) : ℝ) * (C₁ * (Fintype.card (SoWord n (2 * N + e)) : ℝ)),
    by positivity, fun s hs f hf => ?_⟩
  have hsr : -((2 * N + e : ℕ) : ℝ) < s.re := by linarith [hKre s hs]
  have heq : (fun k => intertwineNorm j e s f k) = fun k => intertwineNormN N j e s f k := by
    funext k; exact intertwineNorm_eq_N N j he hf k hsr
  rw [heq]
  unfold cmNorm
  have hterm : ∀ w : SoWord n m,
      supK (lieWord w (flatExt (fun k => intertwineNormN N j e s f k))) ≤
        C₁ * (Fintype.card (SoWord n (2 * N + e)) : ℝ) * cmNorm (2 * N + e + m) f := by
    intro w
    refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [lieWord, lieIter_intertwineNormN _ N j e hsr hf k]
    have h1 := hC₁ s hs (fun k' : Ksub n => lieWord w (flatExt f) (k' : RealG n)) (isSmoothK_lieWord m w hf) k
    have h2 := cmNorm_lieWord_le m (2 * N + e) w hf
    calc ‖intertwineNormN N j e s (fun k' : Ksub n => lieIter (List.ofFn w.2) (flatExt f) (k' : RealG n)) k‖
        ≤ C₁ * cmNorm (2 * N + e) (fun k' : Ksub n => lieWord w (flatExt f) (k' : RealG n)) := h1
      _ ≤ C₁ * ((Fintype.card (SoWord n (2 * N + e)) : ℝ) * cmNorm (2 * N + e + m) f) :=
          mul_le_mul_of_nonneg_left h2 hC₁0
      _ = C₁ * (Fintype.card (SoWord n (2 * N + e)) : ℝ) * cmNorm (2 * N + e + m) f := by ring
  calc ∑ w : SoWord n m, supK (lieWord w (flatExt (fun k => intertwineNormN N j e s f k)))
      ≤ ∑ _w : SoWord n m, (C₁ * (Fintype.card (SoWord n (2 * N + e)) : ℝ) * cmNorm (2 * N + e + m) f) :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = (Fintype.card (SoWord n m) : ℝ) * (C₁ * (Fintype.card (SoWord n (2 * N + e)) : ℝ)) * cmNorm (2 * N + e + m) f := by
        simp [mul_assoc]

theorem eq_of_differentiable_of_re_pos {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (heq : ∀ s : ℂ, 0 < s.re → F s = G s) : F = G := by
  funext s
  have h1 := eqOn_of_differentiableOn_halfPlane (c := -(|s.re| + 1)) hF.differentiableOn
    hG.differentiableOn (a := 0) (by linarith [abs_nonneg s.re]) heq
  exact h1 (show -(|s.re| + 1) < s.re by linarith [neg_abs_le s.re])

theorem relParity_le_one {n : ℕ} (ε : Fin n → Bool) (j : Fin (n - 1)) : relParity ε j ≤ 1 := by
  unfold relParity pairParity
  cases ε (j0 j) <;> cases ε (j1 j) <;> decide

theorem intertwineNorm_add {n : ℕ} (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1) (s : ℂ)
    {f g : Ksub n → ℂ} (hf : IsSmoothK f) (hg : IsSmoothK g) (k : Ksub n) :
    intertwineNorm j e s (fun k' => f k' + g k') k =
      intertwineNorm j e s f k + intertwineNorm j e s g k := by
  have hfg : IsSmoothK (fun k' => f k' + g k') := by
    have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k' => f k' + g k')))
        (fun M => Selberg.Automorphic.Arch.ext (flatExt f) M + Selberg.Automorphic.Arch.ext (flatExt g) M)
        (Selberg.Automorphic.Arch.unitSet n) := by
      intro M hM
      have hu : IsUnit (Matrix.of M) := hM
      simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt]
    exact (hf.add hg).congr hflat
  have hfun : (fun z : ℂ => intertwineNorm j e z (fun k' => f k' + g k') k) =
      fun z : ℂ => intertwineNorm j e z f k + intertwineNorm j e z g k := by
    refine eq_of_differentiable_of_re_pos (differentiable_intertwineNorm j he hfg k)
      ((differentiable_intertwineNorm j he hf k).add (differentiable_intertwineNorm j he hg k)) ?_
    intro z hz
    rw [intertwineNorm_eq_symH_integral j he hz hfg k,
      intertwineNorm_eq_symH_integral j he hz hf k,
      intertwineNorm_eq_symH_integral j he hz hg k, ← mul_add]
    congr 1
    have hH_int : ∀ (h : Ksub n → ℂ), IsSmoothK h →
        IntervalIntegrable (fun u : ℝ => Complex.exp ((z - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e h k u)
          volume 0 (Real.pi / 2) := by
      intro h hh
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
      have hH_cont : Continuous (symH j e h k) :=
        (contDiff_rotCurve j hh k).continuous.add
          (continuous_const.mul ((contDiff_rotCurve j hh k).continuous.comp continuous_neg))
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) (Real.pi / 2)) hH_cont.continuousOn
      have hdom' : IntegrableOn
          (fun u : ℝ => max B 0 * max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1))
          (Set.Ioc 0 (Real.pi / 2)) := by
        have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi / 2)
          (r := z.re - 1) (by linarith)
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le).mp hi).const_mul _
      refine hdom'.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu =>
              (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])).ne')))).mul
          hH_cont.continuousOn).aestronglyMeasurable measurableSet_Ioc
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun u hu => ?_
        have hsin_pos : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
        rw [norm_mul, Complex.norm_exp]
        have hre : ((z - 1) * (Real.log (Real.sin u) : ℂ)).re = (z.re - 1) * Real.log (Real.sin u) := by
          simp [Complex.mul_re]
        rw [hre, mul_comm (z.re - 1), ← Real.rpow_def_of_pos hsin_pos]
        have hrp_le : (Real.sin u) ^ (z.re - 1) ≤ max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1) := by
          by_cases h1 : 0 ≤ z.re - 1
          · calc (Real.sin u) ^ (z.re - 1) ≤ u ^ (z.re - 1) :=
                  Real.rpow_le_rpow hsin_pos.le (Real.sin_le hu.1.le) h1
              _ = 1 * u ^ (z.re - 1) := (one_mul _).symm
              _ ≤ max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _)
          · push Not at h1
            have h2pi : 0 < 2 / Real.pi * u := mul_pos (div_pos two_pos Real.pi_pos) hu.1
            calc (Real.sin u) ^ (z.re - 1) ≤ (2 / Real.pi * u) ^ (z.re - 1) :=
                  Real.rpow_le_rpow_of_nonpos h2pi (Real.mul_le_sin hu.1.le hu.2) h1.le
              _ = (2 / Real.pi) ^ (z.re - 1) * u ^ (z.re - 1) := Real.mul_rpow (div_pos two_pos Real.pi_pos).le hu.1.le
              _ ≤ max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.1.le _)
        have hmax_pos : 0 ≤ max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1) :=
          mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hu.1.le _)
        calc (Real.sin u) ^ (z.re - 1) * ‖symH j e h k u‖
            ≤ (max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1)) * max B 0 :=
              mul_le_mul hrp_le ((hB u (Set.Ioc_subset_Icc_self hu)).trans (le_max_left _ _)) (norm_nonneg _) hmax_pos
          _ = max B 0 * max (1 : ℝ) ((2 / Real.pi) ^ (z.re - 1)) * u ^ (z.re - 1) := by ring
    rw [← intervalIntegral.integral_add (hH_int f hf) (hH_int g hg)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold symH; ring
  exact congrFun hfun s

theorem intertwineNorm_smul {n : ℕ} (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1) (s c : ℂ)
    {f : Ksub n → ℂ} (hf : IsSmoothK f) (k : Ksub n) :
    intertwineNorm j e s (fun k' => c * f k') k = c * intertwineNorm j e s f k := by
  have hcf : IsSmoothK (fun k' => c * f k') := by
    have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k' => c * f k')))
        (fun M => c * Selberg.Automorphic.Arch.ext (flatExt f) M)
        (Selberg.Automorphic.Arch.unitSet n) := by
      intro M hM
      have hu : IsUnit (Matrix.of M) := hM
      simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt]
    exact ((contDiffOn_const (c := c)).mul hf).congr hflat
  have hfun : (fun z : ℂ => intertwineNorm j e z (fun k' => c * f k') k) =
      fun z : ℂ => c * intertwineNorm j e z f k := by
    refine eq_of_differentiable_of_re_pos (differentiable_intertwineNorm j he hcf k)
      ((differentiable_intertwineNorm j he hf k).const_mul c) ?_
    intro z hz
    rw [intertwineNorm_eq_symH_integral j he hz hcf k,
      intertwineNorm_eq_symH_integral j he hz hf k, ← mul_left_comm]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold symH; ring
  exact congrFun hfun s

theorem signEquiv_intertwineNorm {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1)) (s : ℂ)
    (f : IndSpace n ε) :
    SignEquiv (permAct (sPerm j) ε) (fun k => intertwineNorm j (relParity ε j) s f.toFun k) := by
  intro d sv hd k
  have he : relParity ε j ≤ 1 := relParity_le_one ε j
  have hfun : (fun z : ℂ => intertwineNorm j (relParity ε j) z f.toFun (d * k)) =
      fun z : ℂ => signChar (permAct (sPerm j) ε) sv * intertwineNorm j (relParity ε j) z f.toFun k := by
    refine eq_of_differentiable_of_re_pos (differentiable_intertwineNorm j he f.smooth (d * k))
      ((differentiable_intertwineNorm j he f.smooth k).const_mul _) ?_
    intro z hz
    let ν : Fin n → ℂ := Function.update (fun _ => 0) (j0 j) z
    have hνdiff : ν (j0 j) - ν (j1 j) = z := by
      have hne := j0_ne_j1 j
      simp [ν, hne.symm]
    have hνre : 0 < (ν (j0 j) - ν (j1 j)).re := by rwa [hνdiff]
    have hL := intertwineNorm_eq_integral (ν := ν) j hνre f.smooth f.signEquiv (d * k)
    have hR := intertwineNorm_eq_integral (ν := ν) j hνre f.smooth f.signEquiv k
    rw [hνdiff] at hL hR
    rw [hL, hR, ← mul_left_comm]
    congr 1
    have hsv2 : ∀ i : Fin n, sv i * sv i = 1 := by
      intro i
      have hdt := congrArg (fun M : RM n => M i i) d.2
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdt
      have hterm : ∑ l : Fin n, ((d : RealG n) : RM n)ᵀ i l * ((d : RealG n) : RM n) l i = sv i * sv i := by
        rw [Finset.sum_eq_single i]
        · simp [hd]
        · intro l _ hl; simp [hd, hl]
        · simp
      linarith
    let sv' : Fin n → ℝ := permAct (sPerm j) sv
    have hsv'2 : ∀ i : Fin n, sv' i * sv' i = 1 := fun i => hsv2 _
    let d' : Ksub n :=
      ⟨⟨Matrix.diagonal sv', Matrix.diagonal sv',
          by rw [Matrix.diagonal_mul_diagonal]; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, h, hsv'2],
          by rw [Matrix.diagonal_mul_diagonal]; ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, h, hsv'2]⟩,
        by change (Matrix.diagonal sv')ᵀ * Matrix.diagonal sv' = 1
           rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
           ext a b; by_cases h : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, h, hsv'2]⟩
    have hd'_diag : ((d' : RealG n) : RM n) = Matrix.diagonal sv' := rfl
    let δ : ℝ := sv (j0 j) * sv (j1 j)
    have hcomm : ∀ x : ℝ,
        emb2 j ((w2'K : RealG 2) * u2 x) * ((d * k : Ksub n) : RealG n) =
          (d' : RealG n) * (emb2 j ((w2'K : RealG 2) * u2 (δ * x)) * (k : RealG n)) := by
      intro x
      rw [Subgroup.coe_mul, ← mul_assoc, ← mul_assoc]
      congr 1
      apply Units.ext
      ext a b
      have hne := j0_ne_j1 j
      simp only [Units.val_mul, hd, hd'_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hw2' : ((w2'K : RealG 2) : RM 2) = w2'Mat := by
        ext i l; fin_cases i <;> fin_cases l <;> simp [w2'K, rot2K, rot2, rot2Mat, w2'Mat]
      have hemb_w : ∀ y : ℝ, ((emb2 j ((w2'K : RealG 2) * u2 y) : RealG n) : RM n) = emb2Mat j (w2'Mat * u2Mat y) := fun y => by
        change emb2Mat j (((w2'K : RealG 2) : RM 2) * (u2 y : RM 2)) = _
        rw [hw2']; rfl
      rw [hemb_w x, hemb_w (δ * x)]
      have hw2u : ∀ y : ℝ, w2'Mat * u2Mat y = !![0, -1; 1, y] := fun y => by
        ext i l; fin_cases i <;> fin_cases l <;>
          simp [w2'Mat, u2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hw2u x, hw2u (δ * x)]
      unfold emb2Mat
      simp only [Matrix.of_apply]
      have hsv'0 : sv' (j0 j) = sv (j1 j) := by simp [sv', permAct, sPerm]
      have hsv'1 : sv' (j1 j) = sv (j0 j) := by simp [sv', permAct, sPerm]
      by_cases ha0 : a = j0 j
      · subst ha0
        by_cases hb0 : b = j0 j
        · subst hb0; simp
        · by_cases hb1 : b = j1 j
          · subst hb1; simp [hne.symm, hsv'0]
          · simp [hb0, hb1]
      · by_cases ha1 : a = j1 j
        · subst ha1
          by_cases hb0 : b = j0 j
          · subst hb0; simp [hne.symm, hsv'1]
          · by_cases hb1 : b = j1 j
            · subst hb1
              simp only [hne.symm, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, hsv'1, δ]
              have h0sq := hsv2 (j0 j)
              linear_combination -(x * sv (j1 j)) * h0sq
            · simp [hne.symm, hb0, hb1]
        · have hsv'_a : sv' a = sv a := by simp [sv', permAct, sPerm, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
          by_cases hab : a = b
          · subst hab; simp [ha0, ha1, hsv'_a]
          · simp [ha0, ha1, hab]
    have hsign_eq : signChar ε sv' = signChar (permAct (sPerm j) ε) sv := by
      unfold signChar permAct
      refine Fintype.prod_equiv (sPerm j) _ _ fun i => ?_
      simp [sv', permAct, sPerm]
    have hrew : (fun x : ℝ => indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * ((d * k : Ksub n) : RealG n))) =
        fun x : ℝ => signChar (permAct (sPerm j) ε) sv *
          indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 (δ * x)) * (k : RealG n)) := by
      funext x
      rw [hcomm x, indExt_sign ν f.signEquiv hd'_diag, hsign_eq]
    rw [hrew, MeasureTheory.integral_const_mul]
    congr 1
    have hδ2 : δ * δ = 1 := by
      simp only [δ]
      calc sv (j0 j) * sv (j1 j) * (sv (j0 j) * sv (j1 j))
          = (sv (j0 j) * sv (j0 j)) * (sv (j1 j) * sv (j1 j)) := by ring
        _ = 1 * 1 := by rw [hsv2 (j0 j), hsv2 (j1 j)]
        _ = 1 := one_mul 1
    have hδ_cases : δ = 1 ∨ δ = -1 := by
      have : (δ - 1) * (δ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hδ_cases with hδ1 | hδm1
    · simp [hδ1]
    · simp only [hδm1, neg_mul, one_mul]
      have hneg := Measure.integral_comp_mul_left (fun x : ℝ =>
        indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) (-1 : ℝ)
      simpa using hneg
  exact congrFun hfun s

def intertwineNormOp {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1)) (ν : Fin n → ℂ) :
    IndSpace n ε →ₗ[ℂ] IndSpace n (permAct (sPerm j) ε) where
  toFun f :=
    { toFun := fun k => intertwineNorm j (relParity ε j) (ν (j0 j) - ν (j1 j)) f.toFun k
      smooth := isSmoothK_intertwineNorm j (relParity ε j) (ν (j0 j) - ν (j1 j)) f.smooth
      signEquiv := signEquiv_intertwineNorm j (ν (j0 j) - ν (j1 j)) f }
  map_add' f g := by
    ext k
    exact intertwineNorm_add j (relParity_le_one ε j) (ν (j0 j) - ν (j1 j)) f.smooth g.smooth k
  map_smul' c f := by
    ext k
    exact intertwineNorm_smul j (relParity_le_one ε j) (ν (j0 j) - ν (j1 j)) c f.smooth k

theorem intertwineNormOp_eq_integral {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1)) {ν : Fin n → ℂ}
    (hs : 0 < (ν (j0 j) - ν (j1 j)).re) (f : IndSpace n ε) (k : Ksub n) :
    (intertwineNormOp j ν f).toFun k =
      (Complex.Gammaℝ (ν (j0 j) - ν (j1 j) + (relParity ε j : ℂ)))⁻¹ *
        ∫ x : ℝ, indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)) :=
  intertwineNorm_eq_integral j hs f.smooth f.signEquiv k

def leviB2 (a0 a1 c : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1) : RealG 2 where
  val := !![a0, c; 0, a1]
  inv := !![a0⁻¹, -c * a0⁻¹ * a1⁻¹; 0, a1⁻¹]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha0.ne', ha1.ne']
    field_simp [ha0.ne', ha1.ne']; ring
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha0.ne', ha1.ne']
    field_simp [ha0.ne', ha1.ne']; ring

theorem leviB2_mem_Bsub {a0 a1 c : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    leviB2 a0 a1 c ha0 ha1 ∈ Bsub 2 := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (by decide)
    · rfl
    · exact absurd hij (lt_irrefl _)
  · fin_cases i
    · exact ha0
    · exact ha1

def diagRestB {n : ℕ} (j : Fin (n - 1)) {b : RealG n} (hb : b ∈ Bsub n) : RealG n where
  val := Matrix.diagonal fun i => if i = j0 j ∨ i = j1 j then (1 : ℝ) else (b : RM n) i i
  inv := Matrix.diagonal fun i => if i = j0 j ∨ i = j1 j then (1 : ℝ) else ((b : RM n) i i)⁻¹
  val_inv := by
    rw [diagonal_mul_diagonal]
    ext a c
    by_cases h : a = c
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs with h1
      · ring
      · exact mul_inv_cancel₀ (hb.2 a).ne'
    · simp [h]
  inv_val := by
    rw [diagonal_mul_diagonal]
    ext a c
    by_cases h : a = c
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs with h1
      · ring
      · exact inv_mul_cancel₀ (hb.2 a).ne'
    · simp [h]

theorem diagRestB_mem_Bsub {n : ℕ} (j : Fin (n - 1)) {b : RealG n} (hb : b ∈ Bsub n) :
    diagRestB j hb ∈ Bsub n := by
  refine ⟨blockTriangular_diagonal _, fun i => ?_⟩
  simp only [diagRestB, Matrix.diagonal_apply_eq]
  split_ifs
  · exact zero_lt_one
  · exact hb.2 i

theorem diagRestB_comm_emb2 {n : ℕ} (j : Fin (n - 1)) {b : RealG n} (hb : b ∈ Bsub n) (g : RealG 2) :
    emb2 j g * diagRestB j hb = diagRestB j hb * emb2 j g := by
  apply Units.ext
  ext a c
  simp only [Units.val_mul]
  change (emb2Mat j (g : RM 2) * Matrix.diagonal fun i => if i = j0 j ∨ i = j1 j then (1 : ℝ) else (b : RM n) i i) a c =
    ((Matrix.diagonal fun i => if i = j0 j ∨ i = j1 j then (1 : ℝ) else (b : RM n) i i) * emb2Mat j (g : RM 2)) a c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold emb2Mat
  simp only [Matrix.of_apply]
  by_cases ha0 : a = j0 j
  · subst ha0
    by_cases hc0 : c = j0 j <;> by_cases hc1 : c = j1 j <;> simp [hc0, hc1]
  · by_cases ha1 : a = j1 j
    · subst ha1
      by_cases hc0 : c = j0 j <;> by_cases hc1 : c = j1 j <;> simp [ha0, hc0, hc1]
    · by_cases hac : a = c
      · subst hac; simp [ha0, ha1]
      · simp [ha0, ha1, hac]

theorem borel_split_levi_unip {n : ℕ} (j : Fin (n - 1)) {b : RealG n} (hb : b ∈ Bsub n) :
    let a0 := (b : RM n) (j0 j) (j0 j)
    let a1 := (b : RM n) (j1 j) (j1 j)
    let c := (b : RM n) (j0 j) (j1 j)
    let mB : RealG n := diagRestB j hb * emb2 j (leviB2 a0 a1 c (hb.2 (j0 j)) (hb.2 (j1 j)))
    let uP : RealG n := b * mB⁻¹
    b = uP * mB ∧ uP ∈ Bsub n ∧ (∀ i : Fin n, (uP : RM n) i i = 1) ∧
      (uP : RM n) (j0 j) (j1 j) = 0 := by
  intro a0 a1 c mB uP
  have hne := j0_ne_j1 j
  have hmB_mem : mB ∈ Bsub n :=
    (Bsub n).mul_mem (diagRestB_mem_Bsub j hb) (emb2_mem_Bsub j (leviB2_mem_Bsub (hb.2 _) (hb.2 _)))
  have huP_mem : uP ∈ Bsub n := (Bsub n).mul_mem hb ((Bsub n).inv_mem hmB_mem)
  have hmB_val : ∀ x y : Fin n, (mB : RM n) x y =
      if x = y then (b : RM n) x x
      else if x = j0 j ∧ y = j1 j then c else 0 := by
    intro x y
    change ((Matrix.diagonal fun i => if i = j0 j ∨ i = j1 j then (1 : ℝ) else (b : RM n) i i) *
      emb2Mat j (leviB2 a0 a1 c (hb.2 _) (hb.2 _) : RM 2)) x y = _
    rw [Matrix.diagonal_mul]
    unfold emb2Mat leviB2
    simp only [Matrix.of_apply]
    by_cases hx0 : x = j0 j
    · subst hx0
      by_cases hy0 : y = j0 j
      · subst hy0; simp [a0]
      · by_cases hy1 : y = j1 j
        · subst hy1; simp [hne, hne.symm, c]
        · simp [hy0, hy1, Ne.symm hy0]
    · by_cases hx1 : x = j1 j
      · subst hx1
        by_cases hy0 : y = j0 j
        · subst hy0; simp [hne, hne.symm]
        · by_cases hy1 : y = j1 j
          · subst hy1; simp [hne.symm, a1]
          · simp [hne.symm, hy0, hy1, Ne.symm hy1]
      · by_cases hxy : x = y
        · subst hxy; simp [hx0, hx1]
        · simp [hx0, hx1, hxy]
  have hmul : b = uP * mB := by simp [uP]
  have hdiag : ∀ i : Fin n, (uP : RM n) i i = 1 := by
    intro i
    have hi := congrArg (fun M : RM n => M i i) (congrArg Units.val hmul)
    rw [Units.val_mul, Matrix.mul_apply] at hi
    have hsum : ∑ l : Fin n, (uP : RM n) i l * (mB : RM n) l i = (uP : RM n) i i * (b : RM n) i i := by
      rw [Finset.sum_eq_single i]
      · rw [hmB_val i i]; simp
      · intro l _ hli
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [huP_mem.1 hlt, zero_mul]
        · rw [hmB_mem.1 hgt, mul_zero]
      · simp
    rw [hsum] at hi
    have hpos := (hb.2 i).ne'
    exact mul_right_cancel₀ hpos (by linarith : (uP : RM n) i i * (b : RM n) i i = 1 * (b : RM n) i i)
  have hj01 : (uP : RM n) (j0 j) (j1 j) = 0 := by
    have h1 := congrArg (fun M : RM n => M (j0 j) (j1 j)) (congrArg Units.val hmul)
    rw [Units.val_mul, Matrix.mul_apply] at h1
    have hsum : ∑ l : Fin n, (uP : RM n) (j0 j) l * (mB : RM n) l (j1 j) =
        (uP : RM n) (j0 j) (j0 j) * c + (uP : RM n) (j0 j) (j1 j) * a1 := by
      have hsub : (Finset.univ : Finset (Fin n)) =
          insert (j0 j) (insert (j1 j) (Finset.univ \ {j0 j, j1 j})) := by ext l; simp; tauto
      rw [hsub, Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp)]
      have hrest : ∑ l ∈ Finset.univ \ {j0 j, j1 j}, (uP : RM n) (j0 j) l * (mB : RM n) l (j1 j) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
          not_or] at hl
        rw [hmB_val l (j1 j)]
        simp [hl.1, hl.2]
      rw [hrest, add_zero, hmB_val (j0 j) (j1 j), hmB_val (j1 j) (j1 j)]
      simp [hne, a1]
    rw [hsum, hdiag (j0 j), one_mul] at h1
    have ha1pos : a1 ≠ 0 := (hb.2 (j1 j)).ne'
    have hc_eq : (b : RM n) (j0 j) (j1 j) = c := rfl
    rw [hc_eq] at h1
    exact (mul_eq_zero.mp (by linarith : (uP : RM n) (j0 j) (j1 j) * a1 = 0)).resolve_right ha1pos
  exact ⟨hmul, huP_mem, hdiag, hj01⟩

theorem conj_emb2_unip {n : ℕ} (j : Fin (n - 1)) (g : RealG 2) {uP : RealG n}
    (huP : uP ∈ Bsub n) (hdiag : ∀ i : Fin n, (uP : RM n) i i = 1)
    (hj01 : (uP : RM n) (j0 j) (j1 j) = 0) :
    let u' : RealG n := emb2 j g * uP * (emb2 j g)⁻¹
    u' ∈ Bsub n ∧ ∀ i : Fin n, (u' : RM n) i i = 1 := by
  intro u'
  have hne := j0_ne_j1 j
  have hjlt : j0 j < j1 j := by simp [j0, j1, Fin.lt_def]
  have hu_block : ∀ a b : Fin n, (a = j0 j ∨ a = j1 j) → (b = j0 j ∨ b = j1 j) →
      (uP : RM n) a b = if a = b then 1 else 0 := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [hdiag]
    · simp [hne, hj01]
    · simp only [hne.symm, ↓reduceIte]; exact huP.1 hjlt
    · simp [hdiag]
  have hmid : ∀ x y : Fin n, (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x y =
      if y < x ∧ ¬(x = j1 j ∧ y = j0 j) then 0
      else if (x = j0 j ∨ x = j1 j) ∧ (y = j0 j ∨ y = j1 j) then emb2Mat j (g : RM 2) x y
      else (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x y := by
    intro x y
    split_ifs with h1 h2
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      change emb2Mat j (g : RM 2) x l * (uP : RM n) l y = 0
      by_cases hxl : emb2Mat j (g : RM 2) x l = 0
      · rw [hxl, zero_mul]
      · have hyl : y < l := by
          unfold emb2Mat at hxl
          simp only [Matrix.of_apply] at hxl
          by_cases hx0 : x = j0 j
          · subst hx0
            by_cases hl0 : l = j0 j
            · subst hl0; exact h1.1
            · by_cases hl1 : l = j1 j
              · subst hl1; exact lt_trans h1.1 hjlt
              · simp [hl0, hl1] at hxl
          · by_cases hx1 : x = j1 j
            · subst hx1
              by_cases hl0 : l = j0 j
              · subst hl0
                have hyne : y ≠ j0 j := fun h => h1.2 ⟨rfl, h⟩
                have hylt : y.val < (j1 j).val := h1.1
                have hy_le : y.val ≤ (j0 j).val := by simp only [j0, j1] at hylt ⊢; omega
                exact lt_of_le_of_ne hy_le (by simpa [Fin.ext_iff] using hyne)
              · by_cases hl1 : l = j1 j
                · subst hl1; exact h1.1
                · simp [hx0, hl0, hl1] at hxl
            · simp only [hx0, hx1, ↓reduceIte] at hxl
              have heq : x = l := by by_contra hc; simp [hc] at hxl
              subst heq; exact h1.1
        rw [huP.1 hyl, mul_zero]
    · rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single y]
      · rw [hu_block y y h2.2 h2.2]; simp; rfl
      · intro l _ hly
        change emb2Mat j (g : RM 2) x l * (uP : RM n) l y = 0
        by_cases hl : l = j0 j ∨ l = j1 j
        · rw [hu_block l y hl h2.2, ite_eq_right_iff.mpr (fun h => absurd h hly), mul_zero]
        · push Not at hl
          have h0 : emb2Mat j (g : RM 2) x l = 0 := by
            unfold emb2Mat; simp only [Matrix.of_apply]
            rcases h2.1 with rfl | rfl <;> simp [hne.symm, hl.1, hl.2]
          rw [h0, zero_mul]
      · simp
    · rfl
  have hval : ∀ x y : Fin n, (u' : RM n) x y =
      if y < x ∧ ¬(x = j1 j ∧ y = j0 j) then 0
      else if x = y then 1
      else (u' : RM n) x y := by
    intro x y
    have hginv : ((emb2 j g)⁻¹ : RealG n) = emb2 j g⁻¹ := (map_inv (emb2 j) g).symm
    split_ifs with hlt heq
    · change (((emb2 j g * uP : RealG n) * (emb2 j g)⁻¹ : RealG n) : RM n) x y = 0
      rw [hginv, Units.val_mul, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      change (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x l * emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l y = 0
      by_cases hly : emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l y = 0
      · rw [hly, mul_zero]
      · have hxl : l < x ∧ ¬(x = j1 j ∧ l = j0 j) := by
          unfold emb2Mat at hly
          simp only [Matrix.of_apply] at hly
          by_cases hl0 : l = j0 j
          · subst hl0
            by_cases hy0 : y = j0 j
            · subst hy0
              exact ⟨hlt.1, fun h => hlt.2 ⟨h.1, rfl⟩⟩
            · by_cases hy1 : y = j1 j
              · subst hy1
                exact ⟨lt_trans hjlt hlt.1, fun h => by rw [h.1] at hlt; exact lt_irrefl _ hlt.1⟩
              · simp [hy0, hy1] at hly
          · by_cases hl1 : l = j1 j
            · subst hl1
              by_cases hy0 : y = j0 j
              · subst hy0
                have hgt : j1 j < x := by
                  have hltv : (j0 j).val < x.val := hlt.1
                  have hxne : x ≠ j1 j := fun h => hlt.2 ⟨h, rfl⟩
                  simp only [Fin.lt_def, j0, j1] at hltv ⊢
                  have hxnev : x.val ≠ j.val + 1 := fun h => hxne (Fin.ext h)
                  omega
                exact ⟨hgt, fun h => hne.symm h.2⟩
              · by_cases hy1 : y = j1 j
                · subst hy1; exact ⟨hlt.1, fun h => hne.symm h.2⟩
                · simp [hl0, hy0, hy1] at hly
            · simp only [hl0, hl1, ↓reduceIte] at hly
              have heql : l = y := by by_contra hc; simp [hc] at hly
              subst heql
              exact ⟨hlt.1, fun h => hl0 h.2⟩
        rw [hmid x l, ite_eq_left_iff.mpr (fun h => absurd hxl h), zero_mul]
    · subst heq
      by_cases hx : x = j0 j ∨ x = j1 j
      · change (((emb2 j g * uP : RealG n) * (emb2 j g)⁻¹ : RealG n) : RM n) x x = 1
        rw [hginv, Units.val_mul, Units.val_mul, Matrix.mul_apply]
        have hsum : ∑ l : Fin n, (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x l *
              emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l x =
            ∑ l : Fin n, emb2Mat j (g : RM 2) x l * emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l x := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : l = j0 j ∨ l = j1 j
          · rw [hmid x l]
            have hnot : ¬(l < x ∧ ¬(x = j1 j ∧ l = j0 j)) := by
              rintro ⟨hlt', hnot'⟩
              rcases hx with rfl | rfl <;> rcases hl with rfl | rfl
              · exact lt_irrefl _ hlt'
              · exact not_lt_of_gt hjlt hlt'
              · exact hnot' ⟨rfl, rfl⟩
              · exact lt_irrefl _ hlt'
            simp only [hnot, ↓reduceIte, hx, hl, and_self]
          · push Not at hl
            have h0 : emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l x = 0 := by
              unfold emb2Mat; simp only [Matrix.of_apply, hl.1, hl.2, ↓reduceIte]
              have hne' : l ≠ x := by rintro rfl; exact hx.elim hl.1 hl.2
              simp [hne']
            rw [h0, mul_zero, mul_zero]
        change (∑ l : Fin n, (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x l *
          emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l x) = 1
        rw [hsum]
        have h1 : ((emb2 j g * emb2 j g⁻¹ : RealG n) : RM n) x x = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]; exact Matrix.one_apply_eq x
        exact h1
      · push Not at hx
        change (((emb2 j g * uP : RealG n) * (emb2 j g)⁻¹ : RealG n) : RM n) x x = 1
        rw [hginv, Units.val_mul, Units.val_mul, Matrix.mul_apply]
        rw [Finset.sum_eq_single x]
        · have h1 : emb2Mat j ((g⁻¹ : RealG 2) : RM 2) x x = 1 := by unfold emb2Mat; simp [hx.1, hx.2]
          have h2 : (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x x = 1 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single x]
            · change emb2Mat j (g : RM 2) x x * (uP : RM n) x x = 1
              rw [hdiag x, mul_one]; unfold emb2Mat; simp [hx.1, hx.2]
            · intro l _ hlx
              change emb2Mat j (g : RM 2) x l * (uP : RM n) l x = 0
              have : emb2Mat j (g : RM 2) x l = 0 := by unfold emb2Mat; simp [hx.1, hx.2, Ne.symm hlx]
              rw [this, zero_mul]
            · simp
          change (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x x *
            emb2Mat j ((g⁻¹ : RealG 2) : RM 2) x x = 1
          rw [h1, h2, mul_one]
        · intro l _ hlx
          change (((emb2 j g : RealG n) : RM n) * (uP : RM n)) x l *
            emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l x = 0
          have : emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l x = 0 := by
            unfold emb2Mat; simp only [Matrix.of_apply]
            by_cases hl0 : l = j0 j
            · subst hl0; simp [hx.1, hx.2]
            · by_cases hl1 : l = j1 j
              · subst hl1; simp [hne.symm, hx.1, hx.2]
              · simp [hl0, hl1, hlx]
          rw [this, mul_zero]
        · simp
    · rfl
  have h10 : (u' : RM n) (j1 j) (j0 j) = 0 := by
    have hginv : ((emb2 j g)⁻¹ : RealG n) = emb2 j g⁻¹ := (map_inv (emb2 j) g).symm
    change (((emb2 j g * uP : RealG n) * (emb2 j g)⁻¹ : RealG n) : RM n) (j1 j) (j0 j) = 0
    rw [hginv, Units.val_mul, Units.val_mul, Matrix.mul_apply]
    have hsum : ∑ l : Fin n, (((emb2 j g : RealG n) : RM n) * (uP : RM n)) (j1 j) l *
          emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l (j0 j) =
        ∑ l : Fin n, emb2Mat j (g : RM 2) (j1 j) l * emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l (j0 j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = j0 j ∨ l = j1 j
      · rw [hmid (j1 j) l]
        have hnot : ¬(l < j1 j ∧ ¬(j1 j = j1 j ∧ l = j0 j)) := by
          rintro ⟨hlt', hnot'⟩
          rcases hl with rfl | rfl
          · exact hnot' ⟨rfl, rfl⟩
          · exact lt_irrefl _ hlt'
        split_ifs with ha
        · rfl
        · exfalso; exact ha ⟨Or.inr rfl, hl⟩
      · push Not at hl
        have h0 : emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l (j0 j) = 0 := by
          unfold emb2Mat; simp [hl.1, hl.2]
        rw [h0, mul_zero, mul_zero]
    change (∑ l : Fin n, (((emb2 j g : RealG n) : RM n) * (uP : RM n)) (j1 j) l *
      emb2Mat j ((g⁻¹ : RealG 2) : RM 2) l (j0 j)) = 0
    rw [hsum]
    have h1 : ((emb2 j g * emb2 j g⁻¹ : RealG n) : RM n) (j1 j) (j0 j) = 0 := by
      rw [← map_mul, mul_inv_cancel, map_one]; exact Matrix.one_apply_ne hne.symm
    exact h1
  refine ⟨⟨fun x y hlt => ?_, fun i => ?_⟩, fun i => ?_⟩
  · by_cases hxy : x = j1 j ∧ y = j0 j
    · rw [hxy.1, hxy.2]; exact h10
    · have := hval x y
      have hlt' : y < x := hlt
      simp only [hlt', hxy, not_false_eq_true, and_self, ↓reduceIte] at this
      exact this
  · have := hval i i
    simp only [lt_self_iff_false, false_and, ↓reduceIte] at this
    rw [this]; exact zero_lt_one
  · have := hval i i
    simp only [lt_self_iff_false, false_and, ↓reduceIte] at this
    exact this

theorem w2'_u2_mul_leviB2 (x : ℝ) {a0 a1 c : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    (w2'K : RealG 2) * u2 x * leviB2 a0 a1 c ha0 ha1 =
      leviB2 a1 a0 0 ha1 ha0 * ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) := by
  apply Units.ext
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [w2'K, rot2K, rot2, rot2Mat, u2, u2Mat, leviB2, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [ha0.ne']

theorem integral_indExt_emb2_w2'_u2_mul_borel {n : ℕ} (j : Fin (n - 1)) {ν : Fin n → ℂ}
    (_hs : 0 < (ν (j0 j) - ν (j1 j)).re) {f : Ksub n → ℂ} (_hf : IsSmoothK f)
    {b : RealG n} (hb : b ∈ Bsub n) (k : Ksub n) :
    ∫ x : ℝ, indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (b * (k : RealG n))) =
      borelChar (permAct (sPerm j) ν) b *
        ∫ x : ℝ, indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n)) := by
  set a0 := (b : RM n) (j0 j) (j0 j)
  set a1 := (b : RM n) (j1 j) (j1 j)
  set c := (b : RM n) (j0 j) (j1 j)
  have ha0 : 0 < a0 := hb.2 (j0 j)
  have ha1 : 0 < a1 := hb.2 (j1 j)
  obtain ⟨hmul, huP, hdiag, hj01⟩ := borel_split_levi_unip j hb
  set mB : RealG n := diagRestB j hb * emb2 j (leviB2 a0 a1 c ha0 ha1)
  set uP : RealG n := b * mB⁻¹
  let dSwap : RealG n := diagRestB j hb * emb2 j (leviB2 a1 a0 0 ha1 ha0)
  have hdSwap_mem : dSwap ∈ Bsub n :=
    (Bsub n).mul_mem (diagRestB_mem_Bsub j hb) (emb2_mem_Bsub j (leviB2_mem_Bsub ha1 ha0))
  have hpoint : ∀ x : ℝ,
      indExt ν f (emb2 j ((w2'K : RealG 2) * u2 x) * (b * (k : RealG n))) =
        borelChar ν dSwap *
          indExt ν f (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n)) := by
    intro x
    let g2 : RealG 2 := (w2'K : RealG 2) * u2 x
    let u' : RealG n := emb2 j g2 * uP * (emb2 j g2)⁻¹
    obtain ⟨hu'_mem, hu'_diag⟩ := conj_emb2_unip j g2 huP hdiag hj01
    have hstep1 : emb2 j g2 * (b * (k : RealG n)) =
        u' * (dSwap * (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) := by
      have heq1 : emb2 j g2 * b = u' * (emb2 j g2 * mB) := by
        rw [hmul]; simp only [u']; group
      have heq2 : emb2 j g2 * mB = dSwap * emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) := by
        simp only [mB, dSwap]
        rw [← mul_assoc, diagRestB_comm_emb2 j hb g2, mul_assoc, ← map_mul,
          w2'_u2_mul_leviB2 x ha0 ha1, map_mul, ← mul_assoc]
      calc emb2 j g2 * (b * (k : RealG n))
          = (emb2 j g2 * b) * (k : RealG n) := (mul_assoc _ _ _).symm
        _ = (u' * (emb2 j g2 * mB)) * (k : RealG n) := by rw [heq1]
        _ = u' * ((emb2 j g2 * mB) * (k : RealG n)) := mul_assoc _ _ _
        _ = u' * ((dSwap * emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0))) * (k : RealG n)) := by rw [heq2]
        _ = u' * (dSwap * (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) := by
            simp only [u', mul_assoc]
    rw [hstep1, indExt_b ν f hu'_mem, borelChar_unip ν hu'_diag, one_mul,
      indExt_b ν f hdSwap_mem]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  have hsub : ∫ x : ℝ, indExt ν f (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n)) =
      ((a0 / a1 : ℝ) : ℂ) * ∫ y : ℝ, indExt ν f (emb2 j ((w2'K : RealG 2) * u2 y) * (k : RealG n)) := by
    have haff : (fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 ((c + a1 * x) / a0)) * (k : RealG n))) =
        fun x : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 ((a1 / a0) * x + c / a0)) * (k : RealG n)) := by
      funext x
      have hdiv : (c + a1 * x) / a0 = (a1 / a0) * x + c / a0 := by ring
      rw [hdiv]
    rw [haff]
    have hch1 := Measure.integral_comp_mul_left
      (fun y : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 (y + c / a0)) * (k : RealG n))) (a1 / a0)
    have hch2 := integral_add_right_eq_self (μ := volume)
      (fun y : ℝ => indExt ν f (emb2 j ((w2'K : RealG 2) * u2 y) * (k : RealG n))) (c / a0)
    rw [hch1, hch2, inv_div, abs_of_pos (div_pos ha0 ha1), Complex.real_smul]
  rw [hsub, ← mul_assoc]
  congr 1
  have hbc : borelChar ν dSwap * ((a0 / a1 : ℝ) : ℂ) = borelChar (permAct (sPerm j) ν) b := by
    have hne := j0_ne_j1 j
    have hdSwap_diag : ∀ i : Fin n, (dSwap : RM n) i i =
        if i = j0 j then a1 else if i = j1 j then a0 else (b : RM n) i i := by
      intro i
      change ((Matrix.diagonal fun l => if l = j0 j ∨ l = j1 j then (1 : ℝ) else (b : RM n) l l) *
        emb2Mat j (leviB2 a1 a0 0 ha1 ha0 : RM 2)) i i = _
      rw [Matrix.diagonal_mul]
      unfold emb2Mat leviB2
      simp only [Matrix.of_apply]
      by_cases hi0 : i = j0 j
      · subst hi0; simp
      · by_cases hi1 : i = j1 j
        · subst hi1; simp [hne.symm]
        · simp [hi0, hi1]
    unfold borelChar
    have hsub_u : (Finset.univ : Finset (Fin n)) =
        insert (j0 j) (insert (j1 j) (Finset.univ \ {j0 j, j1 j})) := by ext l; simp; tauto
    rw [hsub_u, Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp),
      Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
    have hrest : (∏ i ∈ Finset.univ \ {j0 j, j1 j},
        Complex.exp ((ν i + (rhoVal n i : ℂ)) * (Real.log ((dSwap : RM n) i i) : ℂ))) =
        ∏ i ∈ Finset.univ \ {j0 j, j1 j},
          Complex.exp ((permAct (sPerm j) ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hi
      rw [hdSwap_diag i]
      simp [hi.1, hi.2, permAct, sPerm, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
    rw [hrest, hdSwap_diag (j0 j), hdSwap_diag (j1 j)]
    simp only [↓reduceIte, hne.symm]
    have hp0 : permAct (sPerm j) ν (j0 j) = ν (j1 j) := by simp [permAct, sPerm]
    have hp1 : permAct (sPerm j) ν (j1 j) = ν (j0 j) := by simp [permAct, sPerm]
    rw [hp0, hp1]
    have ha01 : ((a0 / a1 : ℝ) : ℂ) =
        Complex.exp ((Real.log a0 : ℂ) - (Real.log a1 : ℂ)) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log ha0, Real.exp_log ha1]
    rw [ha01]
    have hrho : (rhoVal n (j0 j) : ℂ) - (rhoVal n (j1 j) : ℂ) = 1 := by
      exact_mod_cast rhoVal_step j
    have hpair : Complex.exp ((ν (j0 j) + (rhoVal n (j0 j) : ℂ)) * (Real.log a1 : ℂ)) *
        Complex.exp ((ν (j1 j) + (rhoVal n (j1 j) : ℂ)) * (Real.log a0 : ℂ)) *
        Complex.exp ((Real.log a0 : ℂ) - (Real.log a1 : ℂ)) =
        Complex.exp ((ν (j1 j) + (rhoVal n (j0 j) : ℂ)) * (Real.log a0 : ℂ)) *
        Complex.exp ((ν (j0 j) + (rhoVal n (j1 j) : ℂ)) * (Real.log a1 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination ((Real.log a1 : ℂ) - (Real.log a0 : ℂ)) * hrho
    have ha0_eq : (b : RM n) (j0 j) (j0 j) = a0 := rfl
    have ha1_eq : (b : RM n) (j1 j) (j1 j) = a1 := rfl
    rw [ha0_eq, ha1_eq]
    linear_combination (∏ i ∈ Finset.univ \ {j0 j, j1 j},
      Complex.exp ((permAct (sPerm j) ν i + (rhoVal n i : ℂ)) * (Real.log ((b : RM n) i i) : ℂ))) * hpair
  exact hbc

theorem intertwineNormOp_right_of_re_pos {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1))
    {ν : Fin n → ℂ} (hs : 0 < (ν (j0 j) - ν (j1 j)).re)
    (f : IndSpace n ε) (h : RealG n) (k : Ksub n) :
    (intertwineNormOp j ν (indRight ν h f)).toFun k =
      indExt (permAct (sPerm j) ν) (intertwineNormOp j ν f).toFun ((k : RealG n) * h) := by
  rw [intertwineNormOp_eq_integral j hs (indRight ν h f) k]
  have hrew : (fun x : ℝ => indExt ν (indRight ν h f).toFun (emb2 j ((w2'K : RealG 2) * u2 x) * (k : RealG n))) =
      fun x : ℝ => indExt ν f.toFun (emb2 j ((w2'K : RealG 2) * u2 x) *
        (tri ((k : RealG n) * h) * ort ((k : RealG n) * h))) := by
    funext x
    rw [indExt_indRight, mul_assoc, ← split_real ((k : RealG n) * h)]
  rw [hrew, integral_indExt_emb2_w2'_u2_mul_borel j hs f.smooth (tri_mem _) ⟨ort _, ort_mem _⟩,
    ← mul_left_comm, ← intertwineNormOp_eq_integral j hs f ⟨ort _, ort_mem _⟩]
  rfl

theorem norm_deriv_le_of_norm_le_on_ball {F : ℂ → ℂ} {z₀ : ℂ} {r B : ℝ} (hr : 0 < r)
    (_hB0 : 0 ≤ B) (hF : DifferentiableOn ℂ F (Metric.ball z₀ r))
    (hbd : ∀ z ∈ Metric.ball z₀ r, ‖F z‖ ≤ B) :
    ∀ z ∈ Metric.ball z₀ (r / 2), ‖deriv F z‖ ≤ (4 / r) * B := by
  intro z hz
  let R : ℝ := r / 4
  have hR : 0 < R := by positivity
  have hsub : Metric.closedBall z R ⊆ Metric.ball z₀ r := by
    intro w hw
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < R + r / 2 := add_lt_add_of_le_of_lt hw hz
      _ < r := by dsimp only [R]; linarith
  have hdiff_cl : DifferentiableOn ℂ F (Metric.closedBall z R) := hF.mono hsub
  have hcauchy : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ ζ in C(z, R), ((ζ - z) ^ 2)⁻¹ • F ζ) = deriv F z := by
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball hsub hF (Metric.mem_ball_self hR)
    simpa [smul_eq_mul] using h
  rw [← hcauchy, norm_smul, norm_inv]
  have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [h2pi]
  have hint_le : ‖∮ ζ in C(z, R), ((ζ - z) ^ 2)⁻¹ • F ζ‖ ≤ 2 * Real.pi * R * (R ^ 2)⁻¹ * B := by
    have hbd_sph : ∀ ζ ∈ Metric.sphere z R, ‖((ζ - z) ^ 2)⁻¹ • F ζ‖ ≤ (R ^ 2)⁻¹ * B := by
      intro ζ hζ
      have hdist : ‖ζ - z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      rw [norm_smul, norm_inv, norm_pow, hdist]
      exact mul_le_mul_of_nonneg_left (hbd ζ (hsub (Metric.sphere_subset_closedBall hζ)))
        (inv_nonneg.mpr (sq_nonneg R))
    have hci := circleIntegral.norm_integral_le_of_norm_le_const hR.le hbd_sph
    linarith
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(z, R), ((ζ - z) ^ 2)⁻¹ • F ζ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R ^ 2)⁻¹ * B) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity))
    _ = (4 / r) * B := by
        dsimp only [R]
        field_simp [hpi_ne, hr.ne']

structure HoloCurveK (n : ℕ) (U : Set ℂ) where
  toFun : ℂ → Ksub n → ℂ
  smooth : ∀ z ∈ U, IsSmoothK (toFun z)
  diff_lie : ∀ (L : List (Fin n × Fin n)) (k : Ksub n),
    DifferentiableOn ℂ (fun z => lieIter L (flatExt (toFun z)) (k : RealG n)) U
  bd_cm : ∀ (m : ℕ) (z₀ : ℂ), z₀ ∈ U → ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ z ∈ Metric.ball z₀ r, cmNorm m (toFun z) ≤ B

structure HoloCurveInd {n : ℕ} (ε : Fin n → Bool) (U : Set ℂ) where
  toFun : ℂ → IndSpace n ε
  diff_lie : ∀ (L : List (Fin n × Fin n)) (k : Ksub n),
    DifferentiableOn ℂ (fun z => lieIter L (flatExt (toFun z).toFun) (k : RealG n)) U
  bd_cm : ∀ (m : ℕ) (z₀ : ℂ), z₀ ∈ U → ∃ r > 0, Metric.ball z₀ r ⊆ U ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ z ∈ Metric.ball z₀ r, cmNorm m (toFun z).toFun ≤ B

def HoloCurveInd.toCurveK {n : ℕ} {ε : Fin n → Bool} {U : Set ℂ} (F : HoloCurveInd ε U) :
    HoloCurveK n U where
  toFun z := (F.toFun z).toFun
  smooth z _ := (F.toFun z).smooth
  diff_lie := F.diff_lie
  bd_cm := F.bd_cm

def HoloCurveK.lieIterCurve {n : ℕ} {U : Set ℂ} (F : HoloCurveK n U)
    (L : List (Fin n × Fin n)) : HoloCurveK n U where
  toFun z k := lieIter L (flatExt (F.toFun z)) (k : RealG n)
  smooth z hz := by
    let w : SoWord n L.length := ⟨⟨L.length, Nat.lt_succ_self _⟩, fun i => L[i]⟩
    have hL : List.ofFn w.2 = L := List.ofFn_getElem
    have hsm := isSmoothK_lieWord L.length w (F.smooth z hz)
    have heq : (fun k' : Ksub n => lieWord w (flatExt (F.toFun z)) (k' : RealG n)) =
        fun k' : Ksub n => lieIter L (flatExt (F.toFun z)) (k' : RealG n) := by
      funext k'; simp only [lieWord, hL]
    rwa [heq] at hsm
  diff_lie L' k := by
    have heq : Set.EqOn
        (fun z => lieIter L' (flatExt (fun k' : Ksub n => lieIter L (flatExt (F.toFun z)) (k' : RealG n))) (k : RealG n))
        (fun z => lieIter (L' ++ L) (flatExt (F.toFun z)) (k : RealG n)) U := by
      intro z _
      dsimp only
      have h1 : lieIter L' (flatExt (fun k' : Ksub n => lieIter L (flatExt (F.toFun z)) (k' : RealG n))) (k : RealG n) =
          lieIter L' (lieIter L (flatExt (F.toFun z))) (k : RealG n) :=
        lieIter_eq_on_Ksub L' (fun k' => flatExt_k _ k') k
      rw [h1, lieIter, lieIter, lieIter, List.foldr_append]
    exact (F.diff_lie (L' ++ L) k).congr heq
  bd_cm m z₀ hz₀ := by
    obtain ⟨r, hr0, hrU, B, hB0, hB⟩ := F.bd_cm (m + L.length) z₀ hz₀
    let w : SoWord n L.length := ⟨⟨L.length, Nat.lt_succ_self _⟩, fun i => L[i]⟩
    have hL : List.ofFn w.2 = L := List.ofFn_getElem
    refine ⟨r, hr0, hrU, (Fintype.card (SoWord n m) : ℝ) * B, by positivity, fun z hz => ?_⟩
    have hcm := cmNorm_lieWord_le L.length m w (F.smooth z (hrU hz))
    have heq : (fun k' : Ksub n => lieWord w (flatExt (F.toFun z)) (k' : RealG n)) =
        fun k' : Ksub n => lieIter L (flatExt (F.toFun z)) (k' : RealG n) := by
      funext k'; simp only [lieWord, hL]
    rw [heq] at hcm
    exact hcm.trans (mul_le_mul_of_nonneg_left (hB z hz) (Nat.cast_nonneg _))

theorem leftRotK_iter_eq_sum_lieIter {n : ℕ} (j : Fin (n - 1)) (q : ℕ) :
    ∃ (I : Finset (List (Fin n × Fin n))) (coeff : List (Fin n × Fin n) → Ksub n → ℂ),
      (∀ L ∈ I, L.length ≤ q) ∧
      (∀ L ∈ I, IsSmoothK (coeff L)) ∧
      ∀ (f : Ksub n → ℂ), IsSmoothK f → ∀ k : Ksub n,
        ((leftRotK j)^[q] f) k = ∑ L ∈ I, coeff L k * lieIter L (flatExt f) (k : RealG n) := by
  induction q with
  | zero =>
    refine ⟨{[]}, fun _ _ => 1, by simp, fun _ _ => ?_, fun f _ k => ?_⟩
    · have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun _ : Ksub n => (1 : ℂ))))
          (fun _ => (1 : ℂ)) (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM
        have hu : IsUnit (Matrix.of M) := hM
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt]
      exact contDiffOn_const.congr hflat
    · simp [lieIter, flatExt_k]
  | succ q ih =>
    obtain ⟨I, coeff, hlen, hsm, heq⟩ := ih
    let cMat : Fin n → Fin n → Ksub n → ℂ := fun a b k =>
      (((1 / 2 : ℝ) * (((k : RealG n) : RM n)ᵀ * rot2X j * ((k : RealG n) : RM n)) a b) : ℂ)
    have hcMat_sm : ∀ a b : Fin n, IsSmoothK (cMat a b) := by
      intro a b
      unfold IsSmoothK ArchSmooth Selberg.Automorphic.Arch.Smooth
      have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (cMat a b)))
          (fun M : Selberg.Automorphic.Arch.Mat n =>
            (((1 / 2 : ℝ) * ((ort (asGL M) : RM n)ᵀ * rot2X j * (ort (asGL M) : RM n)) a b) : ℂ))
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM
        have hu : IsUnit (Matrix.of M) := hM
        have has : asGL M = hu.unit := by simp [asGL, hu]
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, cMat, has]
      refine ContDiffOn.congr ?_ hflat
      have hreal : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
          (1 / 2 : ℝ) * ((ort (asGL M) : RM n)ᵀ * rot2X j * (ort (asGL M) : RM n)) a b)
          (Selberg.Automorphic.Arch.unitSet n) := by
        refine contDiffOn_const.mul ?_
        simp only [Matrix.mul_apply, transpose_apply]
        refine ContDiffOn.sum fun l _ => (ContDiffOn.sum fun x _ =>
          ((iw_smooth x).2 a).mul contDiffOn_const).mul ((iw_smooth l).2 b)
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hreal).congr fun M _ => by
        simp [Complex.ofReal_mul]
    let I' : Finset (List (Fin n × Fin n)) :=
      I ∪ I.biUnion fun L => (Finset.univ : Finset (Fin n × Fin n)).image fun p => p :: L
    classical
    let coeff' : List (Fin n × Fin n) → Ksub n → ℂ := fun L' k =>
      (if L' ∈ I then leftRotK j (coeff L') k else 0) +
      ∑ L ∈ I, ∑ p : Fin n × Fin n,
        if L' = p :: L then coeff L k * cMat p.1 p.2 k else 0
    refine ⟨I', coeff', ?_, ?_, ?_⟩
    · intro L' hL'
      simp only [I', Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hL'
      rcases hL' with h1 | ⟨L, hL, p, rfl⟩
      · exact Nat.le_succ_of_le (hlen L' h1)
      · simp only [List.length_cons]; exact Nat.succ_le_succ (hlen L hL)
    · intro L' _
      have h1 : IsSmoothK (fun k => if L' ∈ I then leftRotK j (coeff L') k else 0) := by
        by_cases hL' : L' ∈ I
        · simp only [hL', ↓reduceIte]; exact isSmoothK_leftRotK j (hsm L' hL')
        · simp only [hL', ↓reduceIte]
          have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun _ : Ksub n => (0 : ℂ))))
              (fun _ => (0 : ℂ)) (Selberg.Automorphic.Arch.unitSet n) := by
            intro M hM; have hu : IsUnit (Matrix.of M) := hM
            simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt]
          exact contDiffOn_const.congr hflat
      have hadd_sm : ∀ (u v : Ksub n → ℂ), IsSmoothK u → IsSmoothK v → IsSmoothK (fun k => u k + v k) := by
        intro u v hu hv
        have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k => u k + v k)))
            (fun M => Selberg.Automorphic.Arch.ext (flatExt u) M + Selberg.Automorphic.Arch.ext (flatExt v) M)
            (Selberg.Automorphic.Arch.unitSet n) := by
          intro M hM; have hU : IsUnit (Matrix.of M) := hM
          simp only [Selberg.Automorphic.Arch.ext, hU, ↓reduceDIte, flatExt]
        exact (hu.add hv).congr hflat
      have hmul_sm : ∀ (u v : Ksub n → ℂ), IsSmoothK u → IsSmoothK v → IsSmoothK (fun k => u k * v k) := by
        intro u v hu hv
        have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k => u k * v k)))
            (fun M => Selberg.Automorphic.Arch.ext (flatExt u) M * Selberg.Automorphic.Arch.ext (flatExt v) M)
            (Selberg.Automorphic.Arch.unitSet n) := by
          intro M hM; have hU : IsUnit (Matrix.of M) := hM
          simp only [Selberg.Automorphic.Arch.ext, hU, ↓reduceDIte, flatExt]
        exact (hu.mul hv).congr hflat
      have hsum_sm : ∀ {α : Type} (s : Finset α) (F : α → Ksub n → ℂ),
          (∀ a ∈ s, IsSmoothK (F a)) → IsSmoothK (fun k => ∑ a ∈ s, F a k) := by
        intro α s F hF
        induction s using Finset.induction with
        | empty =>
          have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun _ : Ksub n => (0 : ℂ))))
              (fun _ => (0 : ℂ)) (Selberg.Automorphic.Arch.unitSet n) := by
            intro M hM; have hU : IsUnit (Matrix.of M) := hM
            simp only [Selberg.Automorphic.Arch.ext, hU, ↓reduceDIte, flatExt]
          have h0 : IsSmoothK (fun _ : Ksub n => (0 : ℂ)) := contDiffOn_const.congr hflat
          simpa using h0
        | insert a s ha ihs =>
          have heq' : (fun k => ∑ x ∈ insert a s, F x k) = fun k => F a k + ∑ x ∈ s, F x k := by
            funext k; exact Finset.sum_insert ha
          rw [heq']
          exact hadd_sm _ _ (hF a (Finset.mem_insert_self a s))
            (ihs fun x hx => hF x (Finset.mem_insert_of_mem hx))
      refine hadd_sm _ _ h1 (hsum_sm I _ fun L hL => hsum_sm Finset.univ _ fun p _ => ?_)
      by_cases heq' : L' = p :: L
      · simp only [heq', ↓reduceIte]
        exact hmul_sm _ _ (hsm L hL) (hcMat_sm p.1 p.2)
      · simp only [heq', ↓reduceIte]
        have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun _ : Ksub n => (0 : ℂ))))
            (fun _ => (0 : ℂ)) (Selberg.Automorphic.Arch.unitSet n) := by
          intro M hM; have hU : IsUnit (Matrix.of M) := hM
          simp only [Selberg.Automorphic.Arch.ext, hU, ↓reduceDIte, flatExt]
        exact contDiffOn_const.congr hflat
    · intro f hf k
      rw [Function.iterate_succ_apply']
      have hcurve : (fun θ : ℝ => ((leftRotK j)^[q] f) (emb2K j (rot2K θ) * k)) =
          fun θ => ∑ L ∈ I, coeff L (emb2K j (rot2K θ) * k) *
            lieIter L (flatExt f) ((emb2K j (rot2K θ) * k : Ksub n) : RealG n) := by
        funext θ; exact heq f hf _
      have hd_lhs : leftRotK j ((leftRotK j)^[q] f) k =
          deriv (fun θ : ℝ => ((leftRotK j)^[q] f) (emb2K j (rot2K θ) * k)) 0 := by
        have hd := hasDerivAt_rotCurve j (isSmoothK_leftRotK_iter j q hf) k 0
        rw [rot2K_zero, map_one, one_mul] at hd
        exact hd.deriv.symm
      rw [hd_lhs, hcurve]
      have hterm_d : ∀ L ∈ I,
          HasDerivAt (fun θ : ℝ => coeff L (emb2K j (rot2K θ) * k) *
              lieIter L (flatExt f) ((emb2K j (rot2K θ) * k : Ksub n) : RealG n))
            (leftRotK j (coeff L) k * lieIter L (flatExt f) (k : RealG n) +
              coeff L k * leftRotDeriv j (lieIter L (flatExt f)) (k : RealG n)) 0 := by
        intro L hL
        have h1 := hasDerivAt_rotCurve j (hsm L hL) k 0
        rw [rot2K_zero, map_one, one_mul] at h1
        have h2 : HasDerivAt (fun θ : ℝ => lieIter L (flatExt f) ((emb2K j (rot2K θ) * k : Ksub n) : RealG n))
            (leftRotDeriv j (lieIter L (flatExt f)) (k : RealG n)) 0 := by
          have := hasDerivAt_leftRotDeriv j (smooth_lieIter L hf) (k : RealG n)
          rwa [← leftRotDeriv_eq j (smooth_lieIter L hf) (k : RealG n)] at this
        have h12 : HasDerivAt (fun θ : ℝ => coeff L (emb2K j (rot2K θ) * k) *
              lieIter L (flatExt f) ((emb2K j (rot2K θ) * k : Ksub n) : RealG n))
            (leftRotK j (coeff L) k * lieIter L (flatExt f) ((emb2K j (rot2K 0) * k : Ksub n) : RealG n) +
              coeff L (emb2K j (rot2K 0) * k) * leftRotDeriv j (lieIter L (flatExt f)) (k : RealG n)) 0 :=
          h1.mul h2
        simpa [rot2K_zero, map_one, one_mul] using h12
      rw [(HasDerivAt.fun_sum hterm_d).deriv, Finset.sum_add_distrib]
      have hpart1 : ∑ L ∈ I, leftRotK j (coeff L) k * lieIter L (flatExt f) (k : RealG n) =
          ∑ L' ∈ I', (if L' ∈ I then leftRotK j (coeff L') k else 0) * lieIter L' (flatExt f) (k : RealG n) := by
        symm
        rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := I))]
        · refine Finset.sum_congr rfl fun L hL => by simp [hL]
        · intro L' _ hL'; simp [hL']
      have hpart2 : ∑ L ∈ I, coeff L k * leftRotDeriv j (lieIter L (flatExt f)) (k : RealG n) =
          ∑ L' ∈ I', (∑ L ∈ I, ∑ p : Fin n × Fin n, if L' = p :: L then coeff L k * cMat p.1 p.2 k else 0) *
            lieIter L' (flatExt f) (k : RealG n) := by
        have h1 : ∀ L ∈ I,
            coeff L k * leftRotDeriv j (lieIter L (flatExt f)) (k : RealG n) =
              ∑ p : Fin n × Fin n, (coeff L k * cMat p.1 p.2 k) * lieIter (p :: L) (flatExt f) (k : RealG n) := by
          intro L _
          rw [leftRotDeriv_eq_sum_soBasis j (smooth_lieIter L hf) k, Finset.mul_sum,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          change coeff L k * (cMat a b k * lieIter ((a, b) :: L) (flatExt f) (k : RealG n)) = _
          ring
        rw [Finset.sum_congr rfl h1]
        simp_rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L hL => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p :: L)]
        · simp
        · intro L' _ hne'; simp [hne']
        · intro hnot
          exfalso; apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩)
      simp_rw [coeff', add_mul, Finset.sum_add_distrib]
      rw [← hpart1, ← hpart2]

theorem differentiableOn_intertwineNorm_holoCurveK {n : ℕ} {U : Set ℂ}
    (hU : IsOpen U) (j : Fin (n - 1)) {e : ℕ} (he : e ≤ 1) {α : ℂ → ℂ} (hα : DifferentiableOn ℂ α U)
    (F : HoloCurveK n U) (k : Ksub n) :
    DifferentiableOn ℂ (fun z => intertwineNorm j e (α z) (F.toFun z) k) U := by
  intro z₀ hz₀
  let N : ℕ := intertwineN (α z₀) + 1
  have hre0 : -((2 * N + e : ℕ) : ℝ) < (α z₀).re := by
    have hfl : max 0 (-(α z₀).re) < (Nat.floor (max 0 (-(α z₀).re)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : -(α z₀).re ≤ max 0 (-(α z₀).re) := le_max_right _ _
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    have hfl0 : (0 : ℝ) ≤ (Nat.floor (max 0 (-(α z₀).re)) : ℝ) := Nat.cast_nonneg _
    simp only [N, intertwineN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hopen_re : IsOpen {z : ℂ | z ∈ U ∧ -((2 * N + e : ℕ) : ℝ) < (α z).re} := by
    have hcont_re : ContinuousOn (fun z => (α z).re) U :=
      Complex.continuous_re.comp_continuousOn hα.continuousOn
    exact hcont_re.isOpen_inter_preimage hU (isOpen_Ioi (a := -((2 * N + e : ℕ) : ℝ)))
  set V : Set ℂ := {z : ℂ | z ∈ U ∧ -((2 * N + e : ℕ) : ℝ) < (α z).re}
  have hz₀V : z₀ ∈ V := ⟨hz₀, hre0⟩
  have hV_sub : V ⊆ U := fun _ h => h.1
  have hsymH_diff : ∀ (q : ℕ) (u : ℝ),
      DifferentiableOn ℂ (fun z => symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k u) U := by
    intro q u
    obtain ⟨I, coeff, _, _, hsum⟩ := leftRotK_iter_eq_sum_lieIter (n := n) j q
    have hrot : ∀ θ : ℝ, DifferentiableOn ℂ (fun z => ((leftRotK j)^[q] (F.toFun z)) (emb2K j (rot2K θ) * k)) U := by
      intro θ
      have heq : Set.EqOn (fun z => ((leftRotK j)^[q] (F.toFun z)) (emb2K j (rot2K θ) * k))
          (fun z => ∑ L ∈ I, coeff L (emb2K j (rot2K θ) * k) *
            lieIter L (flatExt (F.toFun z)) ((emb2K j (rot2K θ) * k : Ksub n) : RealG n)) U :=
        fun z hz => hsum (F.toFun z) (F.smooth z hz) _
      exact (DifferentiableOn.fun_sum fun L _ =>
        (differentiableOn_const _).mul (F.diff_lie L _)).congr heq
    unfold symH
    exact (hrot u).add ((differentiableOn_const _).mul (hrot (-u)))
  have hsymH_bd : ∀ (q : ℕ) (w₀ : ℂ), w₀ ∈ U → ∃ r > 0, Metric.ball w₀ r ⊆ U ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ Metric.ball w₀ r, ∀ u : ℝ,
        ‖symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k u‖ ≤ B ∧
        ‖deriv (fun w => symH j (e + q) ((leftRotK j)^[q] (F.toFun w)) k u) z‖ ≤ B := by
    intro q w₀ hw₀
    obtain ⟨r, hr0, hrU, B₀, hB₀0, hB₀⟩ := F.bd_cm q w₀ hw₀
    obtain ⟨Cq, hCq0, hCq⟩ := exists_cmNorm_leftRotK_iter_le n 0 q
    let B₁ : ℝ := 2 * (Cq * B₀)
    have hB₁0 : 0 ≤ B₁ := by positivity
    have hbd1 : ∀ z ∈ Metric.ball w₀ r, ∀ u : ℝ,
        ‖symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k u‖ ≤ B₁ := by
      intro z hz u
      have hsm_q := isSmoothK_leftRotK_iter j q (F.smooth z (hrU hz))
      have hcm := hCq j (F.toFun z) (F.smooth z (hrU hz))
      simp only [zero_add] at hcm
      have hcm_le : cmNorm 0 ((leftRotK j)^[q] (F.toFun z)) ≤ Cq * B₀ :=
        hcm.trans (mul_le_mul_of_nonneg_left (hB₀ z hz) hCq0)
      unfold symH
      calc ‖_ + (-1 : ℂ) ^ (e + q) * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ (e + q) * _‖ := norm_add_le _ _
        _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ cmNorm 0 _ + cmNorm 0 _ := add_le_add (norm_apply_le_cmNorm 0 hsm_q _) (norm_apply_le_cmNorm 0 hsm_q _)
        _ ≤ Cq * B₀ + Cq * B₀ := add_le_add hcm_le hcm_le
        _ = B₁ := by simp only [B₁]; ring
    refine ⟨r / 2, by positivity, (Metric.ball_subset_ball (by linarith)).trans hrU,
      max B₁ ((4 / r) * B₁), by positivity, fun z hz u => ?_⟩
    have h1 := hbd1 z (Metric.ball_subset_ball (by linarith) hz) u
    have h2 := norm_deriv_le_of_norm_le_on_ball hr0 hB₁0
      ((hsymH_diff q u).mono hrU) (fun w hw => hbd1 w hw u) z hz
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hgam : DifferentiableOn ℂ (fun z => (Complex.Gammaℝ (α z + (e : ℂ)))⁻¹) V :=
    Complex.differentiable_Gammaℝ_inv.comp_differentiableOn
      ((hα.mono hV_sub).add (differentiableOn_const _))
  have hterm1 : DifferentiableOn ℂ (fun z =>
      ∫ u in (Real.pi / 4)..(Real.pi / 2),
        Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e (F.toFun z) k u) V := by
    refine differentiableOn_integral_Icc_holo hopen_re hpi4_le ?_ ?_ ?_
    · intro z hz
      have hH_cont : Continuous (symH j e (F.toFun z) k) :=
        (contDiff_rotCurve j (F.smooth z hz.1) k).continuous.add
          (continuous_const.mul ((contDiff_rotCurve j (F.smooth z hz.1) k).continuous.comp continuous_neg))
      refine (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp Real.continuous_sin.continuousOn fun u hu =>
            (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos])
              (by linarith [hu.2, Real.pi_pos])).ne')))).mul hH_cont.continuousOn
    · intro u _
      have h1 : DifferentiableOn ℂ (fun z => Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ))) V :=
        Complex.differentiable_exp.comp_differentiableOn
          (((hα.mono hV_sub).sub (differentiableOn_const _)).mul (differentiableOn_const _))
      exact h1.mul ((hsymH_diff 0 u).mono hV_sub)
    · intro w₀ hw₀
      obtain ⟨r₁, hr₁0, hr₁V⟩ := Metric.isOpen_iff.mp hopen_re w₀ hw₀
      obtain ⟨r₂, hr₂0, hr₂U, BH, hBH0, hBH⟩ := hsymH_bd 0 w₀ hw₀.1
      have hα_cont : ContinuousAt α w₀ := (hα.differentiableAt (hU.mem_nhds hw₀.1)).continuousAt
      have hαd_cont : ContinuousAt (deriv α) w₀ := ((hα.analyticOnNhd hU).deriv w₀ hw₀.1).continuousAt
      obtain ⟨r₃, hr₃0, hr₃⟩ := Metric.continuousAt_iff.mp hα_cont 1 zero_lt_one
      obtain ⟨r₄, hr₄0, hr₄⟩ := Metric.continuousAt_iff.mp hαd_cont 1 zero_lt_one
      let r : ℝ := min (min r₁ r₂) (min r₃ r₄)
      have hr0 : 0 < r := lt_min (lt_min hr₁0 hr₂0) (lt_min hr₃0 hr₄0)
      have hrV : Metric.ball w₀ r ⊆ V := (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))).trans hr₁V
      have hr2 : Metric.ball w₀ r ⊆ Metric.ball w₀ r₂ := Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))
      let D : ℝ := ‖deriv α w₀‖ + 1
      let E : ℝ := max (1 : ℝ) (cHalfPi ^ ((α w₀).re - 2))
      have hE0 : 0 ≤ E := le_trans zero_le_one (le_max_left _ _)
      have hD0 : 0 ≤ D := by dsimp only [D]; positivity
      refine ⟨r, hr0, hrV, D * |Real.log cHalfPi| * E * BH + E * BH, by positivity, fun z hz u hu => ?_⟩
      have hsin_ge : cHalfPi ≤ Real.sin u := by
        unfold cHalfPi; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.2 hu.1
      have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le cHalfPi_pos hsin_ge
      have hsin_le1 : Real.sin u ≤ 1 := Real.sin_le_one u
      have hda_α := (hα.differentiableAt (hU.mem_nhds (hrV hz).1)).hasDerivAt
      have hda_H : HasDerivAt (fun w => symH j e (F.toFun w) k u)
          (deriv (fun w => symH j e (F.toFun w) k u) z) z := by
        have := ((hsymH_diff 0 u).differentiableAt (hU.mem_nhds (hrV hz).1)).hasDerivAt
        simpa only [add_zero, Function.iterate_zero, id_eq] using this
      have hda_e : HasDerivAt (fun w => Complex.exp ((α w - 1) * (Real.log (Real.sin u) : ℂ)))
          (Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ)) * (deriv α z * (Real.log (Real.sin u) : ℂ))) z := by
        simpa [hda_α.deriv] using ((hda_α.sub_const 1).mul_const (Real.log (Real.sin u) : ℂ)).cexp
      have hda : HasDerivAt (fun w => Complex.exp ((α w - 1) * (Real.log (Real.sin u) : ℂ)) * symH j e (F.toFun w) k u)
          (Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ)) * (deriv α z * (Real.log (Real.sin u) : ℂ)) *
            symH j e (F.toFun z) k u +
          Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ)) *
            deriv (fun w => symH j e (F.toFun w) k u) z) z :=
        hda_e.mul hda_H
      rw [hda.deriv]
      have hre_z : (α w₀).re - 1 ≤ (α z).re := by
        have h3 : dist (α z) (α w₀) < 1 := hr₃ (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _)))
        rw [dist_eq_norm] at h3
        have hsub : |(α z).re - (α w₀).re| ≤ ‖α z - α w₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (α z - α w₀)
        linarith [(abs_le.mp (hsub.trans h3.le)).1]
      have hdα_le : ‖deriv α z‖ ≤ D := by
        have h4 : dist (deriv α z) (deriv α w₀) < 1 := hr₄ (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _ _)))
        rw [dist_eq_norm] at h4
        calc ‖deriv α z‖ = ‖(deriv α z - deriv α w₀) + deriv α w₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖deriv α z - deriv α w₀‖ + ‖deriv α w₀‖ := norm_add_le _ _
          _ ≤ D := by dsimp only [D]; linarith
      have hexp_le : ‖Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ))‖ ≤ E := by
        rw [Complex.norm_exp]
        have hre : ((α z - 1) * (Real.log (Real.sin u) : ℂ)).re = ((α z).re - 1) * Real.log (Real.sin u) := by
          simp [Complex.mul_re]
        rw [hre, mul_comm ((α z).re - 1), ← Real.rpow_def_of_pos hsin_pos]
        by_cases hp : 0 ≤ (α z).re - 1
        · exact (Real.rpow_le_rpow hsin_pos.le hsin_le1 hp).trans (by rw [Real.one_rpow]; exact le_max_left _ _)
        · push Not at hp
          exact (Real.rpow_le_rpow_of_nonpos cHalfPi_pos hsin_ge hp.le).trans
            ((Real.rpow_le_rpow_of_exponent_ge cHalfPi_pos cHalfPi_lt_one.le (by linarith)).trans (le_max_right _ _))
      have hlog_le : |Real.log (Real.sin u)| ≤ |Real.log cHalfPi| := by
        rw [abs_of_nonpos (Real.log_nonpos hsin_pos.le hsin_le1),
          abs_of_nonpos (Real.log_nonpos cHalfPi_pos.le cHalfPi_lt_one.le)]
        linarith [Real.log_le_log cHalfPi_pos hsin_ge]
      have hHz := hBH z (hr2 hz) u
      calc ‖Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ)) *
              (deriv α z * (Real.log (Real.sin u) : ℂ)) * symH j e (F.toFun z) k u +
            Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ)) *
              deriv (fun w => symH j e (F.toFun w) k u) z‖
          ≤ ‖Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ))‖ *
              (‖deriv α z‖ * |Real.log (Real.sin u)|) * ‖symH j e (F.toFun z) k u‖ +
            ‖Complex.exp ((α z - 1) * (Real.log (Real.sin u) : ℂ))‖ *
              ‖deriv (fun w => symH j e (F.toFun w) k u) z‖ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl
            · rw [norm_mul]
        _ ≤ E * (D * |Real.log cHalfPi|) * BH + E * BH := by
            refine add_le_add ?_ (mul_le_mul hexp_le hHz.2 (norm_nonneg _) hE0)
            have h1 : ‖deriv α z‖ * |Real.log (Real.sin u)| ≤ D * |Real.log cHalfPi| :=
              mul_le_mul hdα_le hlog_le (abs_nonneg _) hD0
            have h2 : ‖Complex.exp _‖ * (‖deriv α z‖ * |Real.log (Real.sin u)|) ≤ E * (D * |Real.log cHalfPi|) :=
              mul_le_mul hexp_le h1 (by positivity) hE0
            exact mul_le_mul h2 hHz.1 (norm_nonneg _) (by positivity)
        _ = D * |Real.log cHalfPi| * E * BH + E * BH := by ring
  have hterm2 : DifferentiableOn ℂ (fun z => ∑ m ∈ Finset.range N,
      ((Nat.factorial (2 * m + e) : ℝ) : ℂ)⁻¹ *
        iteratedDeriv (2 * m + e) (symG j e (F.toFun z) k) 0 *
        Complex.exp ((α z + (2 * m + e : ℂ)) * (Real.log cHalfPi : ℂ)) *
        invGammaRDiv m (α z + (e : ℂ))) V := by
    refine DifferentiableOn.fun_sum fun m _ => ?_
    have hd0 : DifferentiableOn ℂ (fun z => iteratedDeriv (2 * m + e) (symG j e (F.toFun z) k) 0) V := by
      have heq0 : Set.EqOn (fun z => iteratedDeriv (2 * m + e) (symG j e (F.toFun z) k) 0)
          (fun z => ∑ q ∈ Finset.range (2 * m + e + 1),
            (arcsinCoeff (2 * m + e) q 0 : ℂ) *
              symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k 0) V := fun z hz => by
        simpa [Real.arcsin_zero] using
          iteratedDeriv_symG j e (2 * m + e) (F.smooth z hz.1) k (t := 0) ⟨by norm_num, by norm_num⟩
      exact (DifferentiableOn.fun_sum fun q _ =>
        (differentiableOn_const _).mul ((hsymH_diff q 0).mono hV_sub)).congr heq0
    exact ((((differentiableOn_const _).mul hd0).mul
      (Complex.differentiable_exp.comp_differentiableOn
        (((hα.mono hV_sub).add (differentiableOn_const _)).mul (differentiableOn_const _)))).mul
      ((differentiable_invGammaRDiv m).comp_differentiableOn
        ((hα.mono hV_sub).add (differentiableOn_const _))))
  have hrem_diff : ∀ t ∈ Set.Icc (0 : ℝ) cHalfPi,
      DifferentiableOn ℂ (fun z => taylorRem (2 * N + e) (symG j e (F.toFun z) k) t) U := by
    intro t ht
    cases hM : 2 * N + e with
    | zero =>
      simp only [taylorRem, symG]
      exact (differentiableOn_const _).mul (hsymH_diff 0 (Real.arcsin t))
    | succ k' =>
      simp only [taylorRem]
      refine (differentiableOn_const _).mul (differentiableOn_integral_Icc_holo hU zero_le_one ?_ ?_ ?_)
      · intro z hz
        exact (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).pow k')).continuousOn.mul
          ((contDiffOn_iteratedDeriv_Ioo (contDiffOn_symG j e (F.smooth z hz) k) (k' + 1)).continuousOn.comp
            (continuous_const_mul t).continuousOn fun τ hτ =>
              ⟨by nlinarith [ht.1, hτ.1], by nlinarith [ht.1, ht.2, hτ.1, hτ.2, cHalfPi_lt_one]⟩)
      · intro τ hτ
        have htt : t * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨by nlinarith [ht.1, hτ.1], by nlinarith [ht.1, ht.2, hτ.1, hτ.2, cHalfPi_lt_one]⟩
        have heq : Set.EqOn (fun z => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e (F.toFun z) k) (t * τ))
            (fun z => (((1 - τ) ^ k' : ℝ) : ℂ) * ∑ q ∈ Finset.range (k' + 2),
              (arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
                symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k (Real.arcsin (t * τ))) U :=
          fun z hz => by dsimp only; rw [iteratedDeriv_symG j e (k' + 1) (F.smooth z hz) k htt]
        exact ((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun q _ =>
          (differentiableOn_const _).mul (hsymH_diff q (Real.arcsin (t * τ))))).congr heq
      · intro w₀ hw₀
        have hex_q : ∀ q : ℕ, ∃ rq > 0, Metric.ball w₀ rq ⊆ U ∧ ∃ Bq : ℝ, 0 ≤ Bq ∧
            ∀ z ∈ Metric.ball w₀ rq, ∀ u : ℝ,
              ‖symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k u‖ ≤ Bq ∧
              ‖deriv (fun w => symH j (e + q) ((leftRotK j)^[q] (F.toFun w)) k u) z‖ ≤ Bq :=
          fun q => hsymH_bd q w₀ hw₀
        choose rq hrq0 hrqU Bq hBq0 hBq using hex_q
        have hex_a : ∀ q : ℕ, ∃ Aq : ℝ, 0 ≤ Aq ∧ ∀ y ∈ Set.Icc (0 : ℝ) cHalfPi, |arcsinCoeff (k' + 1) q y| ≤ Aq := by
          intro q
          have hc : ContinuousOn (arcsinCoeff (k' + 1) q) (Set.Icc 0 cHalfPi) :=
            (contDiffOn_arcsinCoeff (k' + 1) q).continuousOn.mono
              fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 cHalfPi_lt_one⟩
          obtain ⟨Aq, hAq⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
          refine ⟨max Aq 0, le_max_right _ _, fun y hy => ?_⟩
          have hy' := hAq y hy; rw [Real.norm_eq_abs] at hy'; exact hy'.trans (le_max_left _ _)
        choose Aq hAq0 hAq using hex_a
        let r : ℝ := (Finset.range (k' + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ rq
        have hr0 : 0 < r := (Finset.lt_inf'_iff _).mpr fun q _ => hrq0 q
        have hr_le : ∀ q ∈ Finset.range (k' + 2), r ≤ rq q := fun q hq => Finset.inf'_le rq hq
        have hrU : Metric.ball w₀ r ⊆ U :=
          (Metric.ball_subset_ball (hr_le 0 (Finset.mem_range.mpr (Nat.succ_pos _)))).trans (hrqU 0)
        refine ⟨r, hr0, hrU, ∑ q ∈ Finset.range (k' + 2), Aq q * Bq q,
          Finset.sum_nonneg fun q _ => mul_nonneg (hAq0 q) (hBq0 q), fun z hz τ hτ => ?_⟩
        have htt_Icc : t * τ ∈ Set.Icc (0 : ℝ) cHalfPi :=
          ⟨mul_nonneg ht.1 hτ.1, by nlinarith [ht.1, ht.2, hτ.1, hτ.2]⟩
        have htt_Ioo : t * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [htt_Icc.1], lt_of_le_of_lt htt_Icc.2 cHalfPi_lt_one⟩
        have hev : (fun w => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e (F.toFun w) k) (t * τ)) =ᶠ[𝓝 z]
            fun w => (((1 - τ) ^ k' : ℝ) : ℂ) * ∑ q ∈ Finset.range (k' + 2),
              (arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
                symH j (e + q) ((leftRotK j)^[q] (F.toFun w)) k (Real.arcsin (t * τ)) := by
          filter_upwards [hU.mem_nhds (hrU hz)] with w hw
          rw [iteratedDeriv_symG j e (k' + 1) (F.smooth w hw) k htt_Ioo]
        rw [hev.deriv_eq]
        have hda : HasDerivAt (fun w => (((1 - τ) ^ k' : ℝ) : ℂ) * ∑ q ∈ Finset.range (k' + 2),
            (arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
              symH j (e + q) ((leftRotK j)^[q] (F.toFun w)) k (Real.arcsin (t * τ)))
            ((((1 - τ) ^ k' : ℝ) : ℂ) * ∑ q ∈ Finset.range (k' + 2),
              (arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
                deriv (fun w => symH j (e + q) ((leftRotK j)^[q] (F.toFun w)) k (Real.arcsin (t * τ))) z) z :=
          HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun q _ =>
            (((hsymH_diff q (Real.arcsin (t * τ))).differentiableAt (hU.mem_nhds (hrU hz))).hasDerivAt).const_mul _)
        rw [hda.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hτ.2]) _)]
        have h1τ : (1 - τ) ^ k' ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
        calc (1 - τ) ^ k' * ‖∑ q ∈ Finset.range (k' + 2), _‖
            ≤ 1 * ∑ q ∈ Finset.range (k' + 2),
              ‖(arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
                deriv (fun w => symH j (e + q) ((leftRotK j)^[q] (F.toFun w)) k (Real.arcsin (t * τ))) z‖ :=
              mul_le_mul h1τ (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ ∑ q ∈ Finset.range (k' + 2), Aq q * Bq q := by
              rw [one_mul]
              refine Finset.sum_le_sum fun q hq => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hAq q (t * τ) htt_Icc)
                (hBq q z (Metric.ball_subset_ball (hr_le q hq) hz) (Real.arcsin (t * τ))).2
                (norm_nonneg _) (hAq0 q)
  have hterm3 : DifferentiableOn ℂ (fun z =>
      ∫ t in (0 : ℝ)..cHalfPi,
        Complex.exp ((α z + (2 * N + e : ℂ) - 1) * (Real.log t : ℂ)) *
          taylorRem (2 * N + e) (symG j e (F.toFun z) k) t) V := by
    refine differentiableOn_integral_cexp_log_holo hopen_re cHalfPi_pos cHalfPi_lt_one
      (α := fun z => α z + (2 * N + e : ℂ))
      ((hα.mono hV_sub).add (differentiableOn_const _))
      (fun z hz => by
        have h2 := hz.2
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
        simp; linarith)
      (fun z hz => continuousOn_taylorRem_symG (2 * N + e) j e (F.smooth z hz.1) k)
      (fun t ht => (hrem_diff t ht).mono hV_sub)
      (fun w₀ hw₀ => ?_)
    obtain ⟨r₁, hr₁0, hr₁V⟩ := Metric.isOpen_iff.mp hopen_re w₀ hw₀
    obtain ⟨r₂, hr₂0, hr₂U, B₀, hB₀0, hB₀⟩ := F.bd_cm (2 * N + e) w₀ hw₀.1
    let r : ℝ := min r₁ r₂
    have hr0 : 0 < r := lt_min hr₁0 hr₂0
    have hrV : Metric.ball w₀ r ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁V
    have hr2 : Metric.ball w₀ r ⊆ Metric.ball w₀ r₂ := Metric.ball_subset_ball (min_le_right _ _)
    have hbd_rem : ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ z ∈ Metric.ball w₀ r, ∀ t ∈ Set.Icc (0 : ℝ) cHalfPi,
        ‖taylorRem (2 * N + e) (symG j e (F.toFun z) k) t‖ ≤ Cr := by
      cases hM : 2 * N + e with
      | zero =>
        have hc : ContinuousOn (fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹) (Set.Icc 0 cHalfPi) :=
          (contDiffOn_arcsinCoeff 0 0).continuousOn.mono
            fun x hx => ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 cHalfPi_lt_one⟩
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
        refine ⟨max C 0 * (2 * B₀), by positivity, fun z hz t ht => ?_⟩
        simp only [taylorRem, symG, norm_mul, ← Complex.ofReal_inv, Complex.norm_real]
        refine mul_le_mul ((hC t ht).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
        unfold symH
        have hcm0 : cmNorm 0 (F.toFun z) ≤ B₀ := by
          have := hB₀ z (hr2 hz); rwa [hM] at this
        have hsmz := F.smooth z (hrV hz).1
        calc ‖_ + (-1 : ℂ) ^ e * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ e * _‖ := norm_add_le _ _
          _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          _ ≤ cmNorm 0 _ + cmNorm 0 _ := add_le_add (norm_apply_le_cmNorm 0 hsmz _) (norm_apply_le_cmNorm 0 hsmz _)
          _ ≤ B₀ + B₀ := add_le_add hcm0 hcm0
          _ = 2 * B₀ := by ring
      | succ k' =>
        have hex_q : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (f : Ksub n → ℂ), IsSmoothK f →
            cmNorm 0 ((leftRotK j)^[q] f) ≤ Cq * cmNorm q f := fun q => by
          obtain ⟨Cq, hCq0, hCq⟩ := exists_cmNorm_leftRotK_iter_le n 0 q
          exact ⟨Cq, hCq0, fun f hf => by simpa using hCq j f hf⟩
        choose Cq hCq0 hCq using hex_q
        have hex_a : ∀ q : ℕ, ∃ Aq : ℝ, 0 ≤ Aq ∧ ∀ y ∈ Set.Icc (0 : ℝ) cHalfPi, |arcsinCoeff (k' + 1) q y| ≤ Aq := by
          intro q
          have hc : ContinuousOn (arcsinCoeff (k' + 1) q) (Set.Icc 0 cHalfPi) :=
            (contDiffOn_arcsinCoeff (k' + 1) q).continuousOn.mono
              fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 cHalfPi_lt_one⟩
          obtain ⟨Aq, hAq⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
          refine ⟨max Aq 0, le_max_right _ _, fun y hy => ?_⟩
          have hy' := hAq y hy; rw [Real.norm_eq_abs] at hy'; exact hy'.trans (le_max_left _ _)
        choose Aq hAq0 hAq using hex_a
        let Cr : ℝ := (Nat.factorial k' : ℝ)⁻¹ * (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * B₀
        have hCr0 : 0 ≤ Cr := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
          (Finset.sum_nonneg fun q _ => mul_nonneg (hAq0 q) (mul_nonneg zero_le_two (hCq0 q)))) hB₀0
        refine ⟨Cr, hCr0, fun z hz t ht => ?_⟩
        simp only [taylorRem, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        have hcm_z : cmNorm (k' + 1) (F.toFun z) ≤ B₀ := by
          have := hB₀ z (hr2 hz); rwa [hM] at this
        have hsmz := F.smooth z (hrV hz).1
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * B₀)
          (f := fun τ : ℝ => (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e (F.toFun z) k) (t * τ))
          fun τ hτ => ?_
        · have hbd' : ‖∫ τ in (0 : ℝ)..1,
              (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e (F.toFun z) k) (t * τ)‖ ≤
              (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * B₀ := by
            simpa [sub_zero, abs_one, mul_one] using hbd
          calc (Nat.factorial k' : ℝ)⁻¹ * ‖∫ τ in (0 : ℝ)..1,
                (((1 - τ) ^ k' : ℝ) : ℂ) * iteratedDeriv (k' + 1) (symG j e (F.toFun z) k) (t * τ)‖
              ≤ (Nat.factorial k' : ℝ)⁻¹ * ((∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * B₀) :=
                mul_le_mul_of_nonneg_left hbd' (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
            _ = Cr := by simp only [Cr]; ring
        · rw [Set.uIoc_of_le zero_le_one] at hτ
          have htt_Icc : t * τ ∈ Set.Icc (0 : ℝ) cHalfPi :=
            ⟨mul_nonneg ht.1 hτ.1.le, by nlinarith [ht.1, ht.2, hτ.1, hτ.2]⟩
          have htt_Ioo : t * τ ∈ Set.Ioo (-1 : ℝ) 1 :=
            ⟨by linarith [htt_Icc.1], lt_of_le_of_lt htt_Icc.2 cHalfPi_lt_one⟩
          rw [iteratedDeriv_symG j e (k' + 1) hsmz k htt_Ioo, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hτ.2]) _)]
          have h1τ : (1 - τ) ^ k' ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1])
          calc (1 - τ) ^ k' * ‖∑ q ∈ Finset.range (k' + 2), _‖
              ≤ 1 * ∑ q ∈ Finset.range (k' + 2),
                ‖(arcsinCoeff (k' + 1) q (t * τ) : ℂ) *
                  symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k (Real.arcsin (t * τ))‖ :=
                mul_le_mul h1τ (norm_sum_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ ∑ q ∈ Finset.range (k' + 2), (Aq q * (2 * Cq q)) * B₀ := by
                rw [one_mul]
                refine Finset.sum_le_sum fun q hq => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
                refine mul_le_mul (hAq q (t * τ) htt_Icc) ?_ (norm_nonneg _) (hAq0 q)
                have hsm_q := isSmoothK_leftRotK_iter j q hsmz
                have hle_q : q ≤ k' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
                have hsym : ‖symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k (Real.arcsin (t * τ))‖ ≤
                    2 * cmNorm 0 ((leftRotK j)^[q] (F.toFun z)) := by
                  unfold symH
                  calc ‖_ + (-1 : ℂ) ^ (e + q) * _‖ ≤ ‖_‖ + ‖(-1 : ℂ) ^ (e + q) * _‖ := norm_add_le _ _
                    _ = ‖_‖ + ‖_‖ := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
                    _ ≤ cmNorm 0 _ + cmNorm 0 _ := add_le_add (norm_apply_le_cmNorm 0 hsm_q _) (norm_apply_le_cmNorm 0 hsm_q _)
                    _ = 2 * cmNorm 0 _ := by ring
                calc ‖symH j (e + q) ((leftRotK j)^[q] (F.toFun z)) k (Real.arcsin (t * τ))‖
                    ≤ 2 * cmNorm 0 ((leftRotK j)^[q] (F.toFun z)) := hsym
                  _ ≤ 2 * (Cq q * cmNorm q (F.toFun z)) := mul_le_mul_of_nonneg_left (hCq q _ hsmz) zero_le_two
                  _ ≤ 2 * (Cq q * cmNorm (k' + 1) (F.toFun z)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cmNorm_mono hle_q hsmz) (hCq0 q)) zero_le_two
                  _ ≤ 2 * (Cq q * B₀) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcm_z (hCq0 q)) zero_le_two
                  _ = 2 * Cq q * B₀ := by ring
            _ = (∑ q ∈ Finset.range (k' + 2), Aq q * (2 * Cq q)) * B₀ := (Finset.sum_mul _ _ _).symm
    obtain ⟨Cr, hCr0, hCr⟩ := hbd_rem
    refine ⟨r / 2, by positivity, (Metric.ball_subset_ball (by linarith)).trans hrV,
      max Cr ((4 / r) * Cr), by positivity, fun z hz t ht => ?_⟩
    have h1 := hCr z (Metric.ball_subset_ball (by linarith) hz) t ht
    have h2 := norm_deriv_le_of_norm_le_on_ball hr0 hCr0
      ((hrem_diff t ht).mono (hrV.trans hV_sub)) (fun w hw => hCr w hw t ht) z hz
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  have hN_diff : DifferentiableAt ℂ (fun z => intertwineNormN N j e (α z) (F.toFun z) k) z₀ :=
    (((hgam.mul hterm1).add hterm2).add (hgam.mul hterm3)).differentiableAt (hopen_re.mem_nhds hz₀V)
  have hev : (fun z => intertwineNorm j e (α z) (F.toFun z) k) =ᶠ[𝓝 z₀]
      fun z => intertwineNormN N j e (α z) (F.toFun z) k := by
    filter_upwards [hopen_re.mem_nhds hz₀V] with z hz
    exact intertwineNorm_eq_N N j he (F.smooth z hz.1) k hz.2
  exact (hN_diff.congr_of_eventuallyEq hev).differentiableWithinAt

def HoloCurveInd.intertwineNormOp {n : ℕ} {ε : Fin n → Bool} {U : Set ℂ} (hU : IsOpen U)
    (j : Fin (n - 1)) {ν : ℂ → Fin n → ℂ} (hν : ∀ i : Fin n, DifferentiableOn ℂ (fun z => ν z i) U)
    (F : HoloCurveInd ε U) : HoloCurveInd (permAct (sPerm j) ε) U where
  toFun z := ArchModel.intertwineNormOp j (ν z) (F.toFun z)
  diff_lie L k := by
    intro z₀ hz₀
    set e : ℕ := relParity ε j
    have he : e ≤ 1 := relParity_le_one ε j
    let α : ℂ → ℂ := fun z => ν z (j0 j) - ν z (j1 j)
    have hα : DifferentiableOn ℂ α U := (hν (j0 j)).sub (hν (j1 j))
    let N : ℕ := intertwineN (α z₀) + 1
    have hre0 : -((2 * N + e : ℕ) : ℝ) < (α z₀).re := by
      have hfl : max 0 (-(α z₀).re) < (Nat.floor (max 0 (-(α z₀).re)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : -(α z₀).re ≤ max 0 (-(α z₀).re) := le_max_right _ _
      have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
      have hfl0 : (0 : ℝ) ≤ (Nat.floor (max 0 (-(α z₀).re)) : ℝ) := Nat.cast_nonneg _
      simp only [N, intertwineN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hopen_re : IsOpen {z : ℂ | z ∈ U ∧ -((2 * N + e : ℕ) : ℝ) < (α z).re} :=
      (Complex.continuous_re.comp_continuousOn hα.continuousOn).isOpen_inter_preimage hU
        (isOpen_Ioi (a := -((2 * N + e : ℕ) : ℝ)))
    have hdiff_L : DifferentiableAt ℂ
        (fun z => intertwineNorm j e (α z) ((F.toCurveK.lieIterCurve L).toFun z) k) z₀ :=
      (differentiableOn_intertwineNorm_holoCurveK hU j he hα (F.toCurveK.lieIterCurve L) k).differentiableAt
        (hU.mem_nhds hz₀)
    have hev : (fun z => lieIter L (flatExt (ArchModel.intertwineNormOp j (ν z) (F.toFun z)).toFun) (k : RealG n)) =ᶠ[𝓝 z₀]
        fun z => intertwineNorm j e (α z) ((F.toCurveK.lieIterCurve L).toFun z) k := by
      filter_upwards [hopen_re.mem_nhds ⟨hz₀, hre0⟩] with z hz
      have heq_f : (fun k' => intertwineNorm j e (α z) (F.toFun z).toFun k') =
          fun k' => intertwineNormN N j e (α z) (F.toFun z).toFun k' := by
        funext k'; exact intertwineNorm_eq_N N j he (F.toFun z).smooth k' hz.2
      change lieIter L (flatExt (fun k' => intertwineNorm j e (α z) (F.toFun z).toFun k')) (k : RealG n) = _
      rw [heq_f, lieIter_intertwineNormN L N j e hz.2 (F.toFun z).smooth k]
      exact (intertwineNorm_eq_N N j he ((F.toCurveK.lieIterCurve L).smooth z hz.1) k hz.2).symm
    exact (hdiff_L.congr_of_eventuallyEq hev).differentiableWithinAt
  bd_cm m z₀ hz₀ := by
    let α : ℂ → ℂ := fun z => ν z (j0 j) - ν z (j1 j)
    have hα : DifferentiableOn ℂ α U := (hν (j0 j)).sub (hν (j1 j))
    obtain ⟨r₁, hr₁0, hr₁U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    have hcl_sub : Metric.closedBall z₀ (r₁ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr₁U
    have hcomp_img : IsCompact (α '' Metric.closedBall z₀ (r₁ / 2)) :=
      (isCompact_closedBall z₀ (r₁ / 2)).image_of_continuousOn (hα.continuousOn.mono hcl_sub)
    obtain ⟨M, C, hC0, hC⟩ := exists_cmNorm_intertwineNorm_le n m j (relParity_le_one ε j) hcomp_img
    obtain ⟨r₂, hr₂0, hr₂U, B, hB0, hB⟩ := F.bd_cm M z₀ hz₀
    refine ⟨min (r₁ / 2) r₂, lt_min (by positivity) hr₂0,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂U, C * B, by positivity, fun z hz => ?_⟩
    have hz1 : z ∈ Metric.closedBall z₀ (r₁ / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hz2 : z ∈ Metric.ball z₀ r₂ := Metric.ball_subset_ball (min_le_right _ _) hz
    exact (hC (α z) ⟨z, hz1, rfl⟩ (F.toFun z).toFun (F.toFun z).smooth).trans
      (mul_le_mul_of_nonneg_left (hB z hz2) hC0)

theorem lieIter_exp_mul_poly {n : ℕ} (L : List (Fin n × Fin n))
    {φ g₀ : RealG n → ℂ} (hφ : ArchSmooth φ) (hg₀ : ArchSmooth g₀) :
    ∃ (c : Fin (L.length + 1) → RealG n → ℂ),
      (∀ r, ArchSmooth (c r)) ∧
      ∀ (z : ℂ) (g : RealG n),
        lieIter L (fun g' => Complex.exp (z * φ g') * g₀ g') g =
          Complex.exp (z * φ g) * ∑ r : Fin (L.length + 1), z ^ r.val * c r g := by
  induction L with
  | nil =>
    refine ⟨fun _ => g₀, fun _ => hg₀, fun z g => by simp [lieIter]⟩
  | cons p L ih =>
    obtain ⟨c, hc_sm, hc_eq⟩ := ih
    have hexp0 : expGL (0 : RM n) = 1 :=
      Units.ext (by change NormedSpace.exp (0 : RM n) = 1; simp)
    have hArchR_mul : ∀ {U V : RealG n → ℂ}, ArchSmooth U → ArchSmooth V → ∀ g : RealG n,
        ArchR (soBasis n p) (fun g' => U g' * V g') g =
          ArchR (soBasis n p) U g * V g + U g * ArchR (soBasis n p) V g := by
      intro U V hU hV g
      have h1 := Selberg.Automorphic.Arch.hasDerivAt_R hU (soBasis n p) g
      have h2 := Selberg.Automorphic.Arch.hasDerivAt_R hV (soBasis n p) g
      rw [← Selberg.Automorphic.Arch.R_eq hU (soBasis n p) g] at h1
      rw [← Selberg.Automorphic.Arch.R_eq hV (soBasis n p) g] at h2
      have hprod : HasDerivAt (fun t : ℝ => U (g * expGL (t • soBasis n p)) * V (g * expGL (t • soBasis n p)))
          (ArchR (soBasis n p) U g * V (g * expGL ((0 : ℝ) • soBasis n p)) +
            U (g * expGL ((0 : ℝ) • soBasis n p)) * ArchR (soBasis n p) V g) 0 :=
        h1.mul h2
      simp only [zero_smul, hexp0, mul_one] at hprod
      exact hprod.deriv
    have hArchR_exp : ∀ (z : ℂ) (g : RealG n),
        ArchR (soBasis n p) (fun g' => Complex.exp (z * φ g')) g =
          z * ArchR (soBasis n p) φ g * Complex.exp (z * φ g) := by
      intro z g
      have h1 := Selberg.Automorphic.Arch.hasDerivAt_R hφ (soBasis n p) g
      rw [← Selberg.Automorphic.Arch.R_eq hφ (soBasis n p) g] at h1
      have hexp := (h1.const_mul z).cexp
      simp only [zero_smul, hexp0, mul_one] at hexp
      rw [show ArchR (soBasis n p) (fun g' => Complex.exp (z * φ g')) g =
          deriv (fun t : ℝ => Complex.exp (z * φ (g * expGL (t • soBasis n p)))) 0 from rfl,
        hexp.deriv]
      ring
    let c' : Fin (L.length + 1 + 1) → RealG n → ℂ := fun r g =>
      (if h : r.val < L.length + 1 then ArchR (soBasis n p) (c ⟨r.val, h⟩) g else 0) +
      (if h : 0 < r.val then ArchR (soBasis n p) φ g * c ⟨r.val - 1, by have := r.isLt; omega⟩ g else 0)
    have hadd_sm : ∀ {U V : RealG n → ℂ}, ArchSmooth U → ArchSmooth V → ArchSmooth (fun g => U g + V g) := by
      intro U V hU hV
      have heq : Set.EqOn (Selberg.Automorphic.Arch.ext (fun g => U g + V g))
          (fun M => Selberg.Automorphic.Arch.ext U M + Selberg.Automorphic.Arch.ext V M)
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM; have hu : IsUnit (Matrix.of M) := hM
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
      exact (hU.add hV).congr heq
    have hmul_sm : ∀ {U V : RealG n → ℂ}, ArchSmooth U → ArchSmooth V → ArchSmooth (fun g => U g * V g) := by
      intro U V hU hV
      have heq : Set.EqOn (Selberg.Automorphic.Arch.ext (fun g => U g * V g))
          (fun M => Selberg.Automorphic.Arch.ext U M * Selberg.Automorphic.Arch.ext V M)
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM; have hu : IsUnit (Matrix.of M) := hM
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
      exact (hU.mul hV).congr heq
    have hzero_sm : ArchSmooth (fun _ : RealG n => (0 : ℂ)) := by
      have heq : Set.EqOn (Selberg.Automorphic.Arch.ext (fun _ : RealG n => (0 : ℂ)))
          (fun _ => (0 : ℂ)) (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM; have hu : IsUnit (Matrix.of M) := hM
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
      exact contDiffOn_const.congr heq
    refine ⟨c', fun r => ?_, fun z g => ?_⟩
    · refine hadd_sm ?_ ?_
      · by_cases h : r.val < L.length + 1
        · simp only [h, ↓reduceDIte]; exact Selberg.Automorphic.Arch.smooth_R (hc_sm _) _
        · simp only [h, ↓reduceDIte]; exact hzero_sm
      · by_cases h : 0 < r.val
        · simp only [h, ↓reduceDIte]
          exact hmul_sm (Selberg.Automorphic.Arch.smooth_R hφ _) (hc_sm _)
        · simp only [h, ↓reduceDIte]; exact hzero_sm
    · have hcons : ∀ V : RealG n → ℂ, lieIter (p :: L) V = ArchR (soBasis n p) (lieIter L V) := fun _ => rfl
      rw [hcons]
      have hfun : lieIter L (fun g' => Complex.exp (z * φ g') * g₀ g') =
          fun g' => Complex.exp (z * φ g') * ∑ r : Fin (L.length + 1), z ^ r.val * c r g' := by
        funext g'; exact hc_eq z g'
      rw [hfun]
      have hexp_sm : ArchSmooth (fun g' => Complex.exp (z * φ g')) := by
        have heq : Set.EqOn (Selberg.Automorphic.Arch.ext (fun g' => Complex.exp (z * φ g')))
            (fun M => Complex.exp (z * Selberg.Automorphic.Arch.ext φ M))
            (Selberg.Automorphic.Arch.unitSet n) := by
          intro M hM; have hu : IsUnit (Matrix.of M) := hM
          simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
        exact (Complex.differentiable_exp.contDiff.restrict_scalars ℝ |>.comp_contDiffOn
          (contDiffOn_const.mul hφ)).congr heq
      have hsum_sm : ArchSmooth (fun g' => ∑ r : Fin (L.length + 1), z ^ r.val * c r g') := by
        have heq : Set.EqOn (Selberg.Automorphic.Arch.ext (fun g' => ∑ r : Fin (L.length + 1), z ^ r.val * c r g'))
            (fun M => ∑ r : Fin (L.length + 1), z ^ r.val * Selberg.Automorphic.Arch.ext (c r) M)
            (Selberg.Automorphic.Arch.unitSet n) := by
          intro M hM; have hu : IsUnit (Matrix.of M) := hM
          simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte]
        exact (ContDiffOn.sum fun r _ => contDiffOn_const.mul (hc_sm r)).congr heq
      rw [hArchR_mul hexp_sm hsum_sm g, hArchR_exp z g]
      have hArchR_sum : ArchR (soBasis n p) (fun g' => ∑ r : Fin (L.length + 1), z ^ r.val * c r g') g =
          ∑ r : Fin (L.length + 1), z ^ r.val * ArchR (soBasis n p) (c r) g := by
        have hd : HasDerivAt (fun t : ℝ => ∑ r : Fin (L.length + 1), z ^ r.val * c r (g * expGL (t • soBasis n p)))
            (∑ r : Fin (L.length + 1), z ^ r.val * ArchR (soBasis n p) (c r) g) 0 := by
          refine HasDerivAt.fun_sum fun r _ => ?_
          have h1 := Selberg.Automorphic.Arch.hasDerivAt_R (hc_sm r) (soBasis n p) g
          rw [← Selberg.Automorphic.Arch.R_eq (hc_sm r) (soBasis n p) g] at h1
          exact h1.const_mul (z ^ r.val)
        exact hd.deriv
      rw [hArchR_sum]
      have hsplit : ∑ r : Fin (L.length + 1 + 1), z ^ r.val * c' r g =
          (∑ r : Fin (L.length + 1), z ^ r.val * ArchR (soBasis n p) (c r) g) +
          z * ArchR (soBasis n p) φ g * ∑ r : Fin (L.length + 1), z ^ r.val * c r g := by
        simp_rw [c', mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
            mul_zero, add_zero]
        · rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_succ]; ring
      change z * ArchR (soBasis n p) φ g * Complex.exp (z * φ g) * ∑ r : Fin (L.length + 1), z ^ r.val * c r g +
          Complex.exp (z * φ g) * ∑ r : Fin (L.length + 1), z ^ r.val * ArchR (soBasis n p) (c r) g =
        Complex.exp (z * φ g) * ∑ r : Fin (L.length + 1 + 1), z ^ r.val * c' r g
      rw [hsplit]
      ring

def holoCurveInd_indRight_update {n : ℕ} {ε : Fin n → Bool} (ν₀ : Fin n → ℂ) (idx : Fin n)
    (h : RealG n) (f : IndSpace n ε) : HoloCurveInd ε Set.univ where
  toFun z := indRight (Function.update ν₀ idx (ν₀ idx + z)) h f
  diff_lie L k := by
    let φ : RealG n → ℂ := fun g =>
      (Real.log ((tri (ort g * h) : RM n) idx idx) : ℂ)
    let g₀ : RealG n → ℂ := flatExt (indRight ν₀ h f).toFun
    have hφ_sm : ArchSmooth φ := by
      have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext φ)
          (fun M : Selberg.Automorphic.Arch.Mat n =>
            (Real.log ((tri (ort (asGL M) * h) : RM n) idx idx) : ℂ))
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM; have hu : IsUnit (Matrix.of M) := hM
        have has : asGL M = hu.unit := by simp [asGL, hu]
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, φ, has]
      refine ContDiffOn.congr ?_ hflat
      have hmul_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
          Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n))
          (Selberg.Automorphic.Arch.unitSet n) := by
        rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b
        simp only [Selberg.Automorphic.Arch.toMat, Units.val_mul, Matrix.mul_apply]
        exact ContDiffOn.sum fun l _ => ((iw_smooth a).2 l).mul contDiffOn_const
      have htri_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
          (tri (ort (asGL M) * h) : RM n) idx idx) (Selberg.Automorphic.Arch.unitSet n) := by
        have hcomp := (iw_smooth idx).1.comp hmul_sm fun M _ => Selberg.Automorphic.Arch.toMat_mem _
        refine hcomp.congr fun M _ => ?_
        have has : asGL (Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n)) =
            ort (asGL M) * h := by
          have hu : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n))) :=
            (ort (asGL M) * h).isUnit
          rw [asGL, dite_eq_left hu]
          exact Units.ext rfl
        simp only [Function.comp_apply, has]
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        (htri_sm.log fun M _ => ((tri_mem (ort (asGL M) * h)).2 idx).ne')
    obtain ⟨c, _, hc_eq⟩ := lieIter_exp_mul_poly L hφ_sm (indRight ν₀ h f).smooth
    have heq_f : ∀ z : ℂ,
        flatExt (indRight (Function.update ν₀ idx (ν₀ idx + z)) h f).toFun =
          fun g' => Complex.exp (z * φ g') * g₀ g' := by
      intro z
      funext g'
      simp only [flatExt, indRight, indExt, φ, g₀, borelChar]
      have hprod : (∏ i : Fin n, Complex.exp ((Function.update ν₀ idx (ν₀ idx + z) i + (rhoVal n i : ℂ)) *
            (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ))) =
          Complex.exp (z * (Real.log ((tri (ort g' * h) : RM n) idx idx) : ℂ)) *
            ∏ i : Fin n, Complex.exp ((ν₀ i + (rhoVal n i : ℂ)) *
              (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
        have hrest : (∏ i ∈ Finset.univ.erase idx,
            Complex.exp ((Function.update ν₀ idx (ν₀ idx + z) i + (rhoVal n i : ℂ)) *
              (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ))) =
            ∏ i ∈ Finset.univ.erase idx,
              Complex.exp ((ν₀ i + (rhoVal n i : ℂ)) *
                (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ)) :=
          Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hrest, Function.update_self, ← mul_assoc, ← Complex.exp_add]
        congr 2; ring
      rw [hprod]; ring
    have heq_z : (fun z : ℂ => lieIter L (flatExt (indRight (Function.update ν₀ idx (ν₀ idx + z)) h f).toFun) (k : RealG n)) =
        fun z => Complex.exp (z * φ (k : RealG n)) * ∑ r : Fin (L.length + 1), z ^ r.val * c r (k : RealG n) := by
      funext z; rw [heq_f z, hc_eq z (k : RealG n)]
    rw [heq_z]
    exact ((Complex.differentiable_exp.comp (differentiable_id.mul_const _)).mul
      (Differentiable.fun_sum fun r _ => (differentiable_id.pow r.val).mul_const _)).differentiableOn
  bd_cm m z₀ _ := by
    let φ : RealG n → ℂ := fun g =>
      (Real.log ((tri (ort g * h) : RM n) idx idx) : ℂ)
    let g₀ : RealG n → ℂ := flatExt (indRight ν₀ h f).toFun
    have hφ_sm : ArchSmooth φ := by
      have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext φ)
          (fun M : Selberg.Automorphic.Arch.Mat n =>
            (Real.log ((tri (ort (asGL M) * h) : RM n) idx idx) : ℂ))
          (Selberg.Automorphic.Arch.unitSet n) := by
        intro M hM; have hu : IsUnit (Matrix.of M) := hM
        have has : asGL M = hu.unit := by simp [asGL, hu]
        simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, φ, has]
      refine ContDiffOn.congr ?_ hflat
      have hmul_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
          Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n))
          (Selberg.Automorphic.Arch.unitSet n) := by
        rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro b
        simp only [Selberg.Automorphic.Arch.toMat, Units.val_mul, Matrix.mul_apply]
        exact ContDiffOn.sum fun l _ => ((iw_smooth a).2 l).mul contDiffOn_const
      have htri_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat n =>
          (tri (ort (asGL M) * h) : RM n) idx idx) (Selberg.Automorphic.Arch.unitSet n) := by
        have hcomp := (iw_smooth idx).1.comp hmul_sm fun M _ => Selberg.Automorphic.Arch.toMat_mem _
        refine hcomp.congr fun M _ => ?_
        have has : asGL (Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n)) =
            ort (asGL M) * h := by
          have hu : IsUnit (Matrix.of (Selberg.Automorphic.Arch.toMat ((ort (asGL M) * h : RealG n) : RM n))) :=
            (ort (asGL M) * h).isUnit
          rw [asGL, dite_eq_left hu]
          exact Units.ext rfl
        simp only [Function.comp_apply, has]
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        (htri_sm.log fun M _ => ((tri_mem (ort (asGL M) * h)).2 idx).ne')
    have hφ_cont : Continuous (fun k : Ksub n => φ (k : RealG n)) :=
      (continuous_of_archSmooth hφ_sm).comp continuous_subtype_val
    obtain ⟨Bφ, hBφ⟩ := isCompact_univ.exists_bound_of_continuousOn
      (s := Set.univ) hφ_cont.continuousOn
    have hex_w : ∀ w : SoWord n m, ∃ Bw : ℝ, 0 ≤ Bw ∧ ∀ z ∈ Metric.ball z₀ 1,
        supK (lieWord w (flatExt (indRight (Function.update ν₀ idx (ν₀ idx + z)) h f).toFun)) ≤ Bw := by
      intro w
      obtain ⟨c, hc_sm, hc_eq⟩ := lieIter_exp_mul_poly (List.ofFn w.2) hφ_sm (indRight ν₀ h f).smooth
      have hex_c : ∀ r : Fin ((List.ofFn w.2).length + 1), ∃ Br : ℝ, 0 ≤ Br ∧
          ∀ k : Ksub n, ‖c r (k : RealG n)‖ ≤ Br := by
        intro r
        have hcr_cont : Continuous (fun k : Ksub n => c r (k : RealG n)) :=
          (continuous_of_archSmooth (hc_sm r)).comp continuous_subtype_val
        obtain ⟨Br, hBr⟩ := isCompact_univ.exists_bound_of_continuousOn (s := Set.univ) hcr_cont.continuousOn
        exact ⟨max Br 0, le_max_right _ _, fun k => (hBr k (Set.mem_univ _)).trans (le_max_left _ _)⟩
      choose Br hBr0 hBr using hex_c
      let R : ℝ := ‖z₀‖ + 1
      let Bw : ℝ := Real.exp (R * max Bφ 0) * ∑ r : Fin ((List.ofFn w.2).length + 1), R ^ r.val * Br r
      have hBw0 : 0 ≤ Bw := mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg (by dsimp only [R]; positivity) _) (hBr0 r))
      refine ⟨Bw, hBw0, fun z hz => ?_⟩
      refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      have heq_f : flatExt (indRight (Function.update ν₀ idx (ν₀ idx + z)) h f).toFun =
          fun g' => Complex.exp (z * φ g') * g₀ g' := by
        funext g'
        simp only [flatExt, indRight, indExt, φ, g₀, borelChar]
        have hprod : (∏ i : Fin n, Complex.exp ((Function.update ν₀ idx (ν₀ idx + z) i + (rhoVal n i : ℂ)) *
              (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ))) =
            Complex.exp (z * (Real.log ((tri (ort g' * h) : RM n) idx idx) : ℂ)) *
              ∏ i : Fin n, Complex.exp ((ν₀ i + (rhoVal n i : ℂ)) *
                (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
          have hrest : (∏ i ∈ Finset.univ.erase idx,
              Complex.exp ((Function.update ν₀ idx (ν₀ idx + z) i + (rhoVal n i : ℂ)) *
                (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ))) =
              ∏ i ∈ Finset.univ.erase idx,
                Complex.exp ((ν₀ i + (rhoVal n i : ℂ)) *
                  (Real.log ((tri (ort g' * h) : RM n) i i) : ℂ)) :=
            Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
          rw [hrest, Function.update_self, ← mul_assoc, ← Complex.exp_add]
          congr 2; ring
        rw [hprod]; ring
      rw [lieWord, heq_f, hc_eq z (k : RealG n), norm_mul, Complex.norm_exp]
      have hzR : ‖z‖ ≤ R := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ R := by dsimp only [R]; linarith
      have hexp_bd : Real.exp (z * φ (k : RealG n)).re ≤ Real.exp (R * max Bφ 0) := by
        refine Real.exp_le_exp.mpr ?_
        calc (z * φ (k : RealG n)).re ≤ ‖z * φ (k : RealG n)‖ := Complex.re_le_norm _
          _ = ‖z‖ * ‖φ (k : RealG n)‖ := norm_mul _ _
          _ ≤ R * max Bφ 0 := mul_le_mul hzR ((hBφ k (Set.mem_univ _)).trans (le_max_left _ _))
              (norm_nonneg _) (by dsimp only [R]; positivity)
      have hsum_bd : ‖∑ r : Fin ((List.ofFn w.2).length + 1), z ^ r.val * c r (k : RealG n)‖ ≤
          ∑ r : Fin ((List.ofFn w.2).length + 1), R ^ r.val * Br r := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzR r.val) (hBr r k) (norm_nonneg _)
          (pow_nonneg (by dsimp only [R]; positivity) _)
      exact mul_le_mul hexp_bd hsum_bd (norm_nonneg _) (Real.exp_pos _).le
    choose Bw hBw0 hBw using hex_w
    refine ⟨1, zero_lt_one, Set.subset_univ _, ∑ w : SoWord n m, Bw w,
      Finset.sum_nonneg fun w _ => hBw0 w, fun z hz => Finset.sum_le_sum fun w _ => hBw w z hz⟩

theorem intertwineNormOp_right {n : ℕ} {ε : Fin n → Bool} (j : Fin (n - 1))
    (ν : Fin n → ℂ) (f : IndSpace n ε) (h : RealG n) (k : Ksub n) :
    (intertwineNormOp j ν (indRight ν h f)).toFun k =
      indExt (permAct (sPerm j) ν) (intertwineNormOp j ν f).toFun ((k : RealG n) * h) := by
  let νz : ℂ → Fin n → ℂ := fun z => Function.update ν (j0 j) (ν (j0 j) + z)
  have hνz_diff : ∀ i : Fin n, DifferentiableOn ℂ (fun z => νz z i) Set.univ := by
    intro i
    by_cases hi : i = j0 j
    · subst hi
      have heq : (fun z => νz z (j0 j)) = fun z => ν (j0 j) + z := by funext z; simp [νz]
      rw [heq]; exact (differentiable_const _ |>.add differentiable_id).differentiableOn
    · have heq : (fun z => νz z i) = fun _ => ν i := by funext z; simp [νz, hi]
      rw [heq]; exact differentiableOn_const _
  let F := holoCurveInd_indRight_update ν (j0 j) h f
  let FL : ℂ → ℂ := fun z => (intertwineNormOp j (νz z) (F.toFun z)).toFun k
  let FR : ℂ → ℂ := fun z => indExt (permAct (sPerm j) (νz z)) (intertwineNormOp j (νz z) f).toFun ((k : RealG n) * h)
  have hFL : Differentiable ℂ FL := by
    rw [← differentiableOn_univ]
    let C := F.intertwineNormOp isOpen_univ j hνz_diff
    simpa [C, HoloCurveInd.intertwineNormOp, FL, lieIter, flatExt_k] using C.diff_lie [] k
  have hFR : Differentiable ℂ FR := by
    have hbc : Differentiable ℂ (fun z => borelChar (permAct (sPerm j) (νz z)) (tri ((k : RealG n) * h))) := by
      unfold borelChar
      have hprod_eq : (fun z : ℂ => ∏ i : Fin n,
            Complex.exp ((permAct (sPerm j) (νz z) i + (rhoVal n i : ℂ)) *
              (Real.log ((tri ((k : RealG n) * h) : RM n) i i) : ℂ))) =
          ∏ i : Fin n, fun z : ℂ =>
            Complex.exp ((permAct (sPerm j) (νz z) i + (rhoVal n i : ℂ)) *
              (Real.log ((tri ((k : RealG n) * h) : RM n) i i) : ℂ)) := by
        funext z; simp
      rw [hprod_eq]
      refine Differentiable.finsetProd fun i _ => ?_
      have hi : Differentiable ℂ (fun z => permAct (sPerm j) (νz z) i) :=
        differentiableOn_univ.mp (hνz_diff ((sPerm j)⁻¹ i))
      exact Complex.differentiable_exp.comp ((hi.add (differentiable_const _)).mul_const _)
    have hM : Differentiable ℂ (fun z => (intertwineNormOp j (νz z) f).toFun ⟨ort ((k : RealG n) * h), ort_mem _⟩) := by
      have hne := j0_ne_j1 j
      have hdiff_s : ∀ z : ℂ, νz z (j0 j) - νz z (j1 j) = (ν (j0 j) - ν (j1 j)) + z := fun z => by
        simp only [νz, Function.update_self, Function.update_of_ne hne.symm]; ring
      change Differentiable ℂ (fun z => intertwineNorm j (relParity ε j) (νz z (j0 j) - νz z (j1 j)) f.toFun _)
      simp_rw [hdiff_s]
      exact (differentiable_intertwineNorm j (relParity_le_one ε j) f.smooth _).comp
        ((differentiable_const _).add differentiable_id)
    exact hbc.mul hM
  have heq : FL = FR := by
    funext z
    have h1 := eqOn_of_differentiableOn_halfPlane (c := -(|z.re| + |(ν (j0 j) - ν (j1 j)).re| + 2))
      hFL.differentiableOn hFR.differentiableOn (a := |(ν (j0 j) - ν (j1 j)).re| + 1)
      (by linarith [abs_nonneg z.re, abs_nonneg (ν (j0 j) - ν (j1 j)).re]) ?_
    · exact h1 (show -(|z.re| + |(ν (j0 j) - ν (j1 j)).re| + 2) < z.re by
        linarith [neg_abs_le z.re, abs_nonneg (ν (j0 j) - ν (j1 j)).re])
    · intro w hw
      have hne := j0_ne_j1 j
      have hre : 0 < (νz w (j0 j) - νz w (j1 j)).re := by
        simp only [νz, Function.update_self, Function.update_of_ne hne.symm, Complex.add_re, Complex.sub_re]
        linarith [neg_abs_le (ν (j0 j) - ν (j1 j)).re, show (ν (j0 j) - ν (j1 j)).re = (ν (j0 j)).re - (ν (j1 j)).re from Complex.sub_re _ _]
      exact intertwineNormOp_right_of_re_pos j hre f h k
  have hzero := congrFun heq 0
  have hν0 : νz 0 = ν := by
    funext i; by_cases hi : i = j0 j <;> simp [νz, hi]
  simpa [FL, FR, F, holoCurveInd_indRight_update, hν0] using hzero

theorem emb2_zero_two (g : RealG 2) : emb2 (0 : Fin 1) g = g := by
  apply Units.ext
  ext i l
  change emb2Mat (0 : Fin 1) (g : RM 2) i l = (g : RM 2) i l
  unfold emb2Mat
  fin_cases i <;> fin_cases l <;> simp [j0, j1]

theorem emb2K_zero_two (k : Ksub 2) : emb2K (0 : Fin 1) k = k :=
  Subtype.ext (emb2_zero_two (k : RealG 2))

theorem integrable_one_add_sq_rpow {p : ℝ} (hp : p < -1 / 2) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ p) := by
  have hpos : ∀ x : ℝ, (0 : ℝ) < 1 + x ^ 2 := fun x => by positivity
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ p) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (hpos x).ne'
  have hIoi : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ p) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ p) (Set.Ioc 0 1) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ p) (Set.Ioi 1) := by
      have hpow : IntegrableOn (fun x : ℝ => x ^ (2 * p)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine hpow.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      calc (1 + x ^ 2) ^ p ≤ (x ^ 2) ^ p :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxpos) (by linarith) (by linarith)
        _ = x ^ (2 * p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have hIic : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ p) (Set.Iic 0) := by
    have hIio : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ p) (Set.Iio 0) := by
      simpa [neg_sq] using hIoi.comp_neg
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  exact integrableOn_univ.mp (by rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi)

theorem integrable_one_add_sq_rpow_mul_log {p : ℝ} (hp : p < -1 / 2) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ p * Real.log (1 + x ^ 2)) := by
  let δ : ℝ := (-1 / 2 - p) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hpos : ∀ x : ℝ, (0 : ℝ) < 1 + x ^ 2 := fun x => by positivity
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ p * Real.log (1 + x ^ 2)) :=
    ((continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (hpos x).ne').mul
      ((continuous_const.add (continuous_pow 2)).log fun x => (hpos x).ne')
  have hdom : Integrable (fun x : ℝ => δ⁻¹ * (1 + x ^ 2) ^ (p + δ)) :=
    (integrable_one_add_sq_rpow (p := p + δ) (by dsimp only [δ]; linarith)).const_mul δ⁻¹
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith
  have hlog0 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg h1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hpos x).le _) hlog0)]
  have hlog_le : Real.log (1 + x ^ 2) ≤ δ⁻¹ * (1 + x ^ 2) ^ δ := by
    have hpow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (hpos x) δ)
    rw [Real.log_rpow (hpos x)] at hpow
    have hle : δ * Real.log (1 + x ^ 2) ≤ (1 + x ^ 2) ^ δ := by linarith
    calc Real.log (1 + x ^ 2) = δ⁻¹ * (δ * Real.log (1 + x ^ 2)) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * (1 + x ^ 2) ^ δ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
  calc (1 + x ^ 2) ^ p * Real.log (1 + x ^ 2)
      ≤ (1 + x ^ 2) ^ p * (δ⁻¹ * (1 + x ^ 2) ^ δ) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (hpos x).le _)
    _ = δ⁻¹ * ((1 + x ^ 2) ^ p * (1 + x ^ 2) ^ δ) := by ring
    _ = δ⁻¹ * (1 + x ^ 2) ^ (p + δ) := by rw [← Real.rpow_add (hpos x)]

def whit2Core (s : ℂ) (f : Ksub 2 → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) * f (rot2K (arccotR x))

def whit2Raw (ν : Fin 2 → ℂ) (ξ : ℝ) (f : Ksub 2 → ℂ) : ℂ :=
  ∫ x : ℝ, indExt ν f ((w2K : RealG 2) * u2 x) *
    Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))

theorem indExt_w2_u2 {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) (f : IndSpace 2 ε) (x : ℝ) :
    indExt ν f.toFun ((w2K : RealG 2) * u2 x) =
      (-1 : ℂ) ^ (ε 0).toNat * whit2Core (ν 0 - ν 1) f.toFun x := by
  have hd : ((d2Neg0K : RealG 2) : RM 2) = Matrix.diagonal ![-1, 1] := by
    ext i l; fin_cases i <;> fin_cases l <;> simp [d2Neg0K, d2Neg0Mat]
  rw [w2_eq_d2Neg0_mul_w2', mul_assoc, indExt_sign ν f.signEquiv hd]
  have hsc : signChar ε ![-1, 1] = (-1 : ℂ) ^ (ε 0).toNat := by
    unfold signChar; rw [Fin.prod_univ_two]; simp
  rw [hsc]
  congr 1
  have h1 := indExt_emb2_w2'_u2 (0 : Fin 1) ν f.toFun x 1
  rw [emb2_zero_two, Subgroup.coe_one, mul_one, emb2K_zero_two, mul_one] at h1
  simpa [whit2Core, j0, j1] using h1

def ibpCoeff : ℕ → ℕ → ℕ → ℕ → ℂ → ℂ
  | 0, a, d, q, _ => if a = 0 ∧ d = 0 ∧ q = 0 then 1 else 0
  | N + 1, a, d, q, s =>
      ((d + 1 : ℕ) : ℂ) * ibpCoeff N a (d + 1) q s +
      (if 1 ≤ a ∧ 1 ≤ d then -((s + 1) + 2 * ((a - 1 : ℕ) : ℂ)) * ibpCoeff N (a - 1) (d - 1) q s else 0) +
      (if 1 ≤ a ∧ 1 ≤ q then -ibpCoeff N (a - 1) d (q - 1) s else 0)

theorem differentiable_ibpCoeff (N a d q : ℕ) : Differentiable ℂ (ibpCoeff N a d q) := by
  induction N generalizing a d q with
  | zero =>
    change Differentiable ℂ (fun s => ibpCoeff 0 a d q s)
    simp only [ibpCoeff]
    split_ifs <;> exact differentiable_const _
  | succ N ih =>
    change Differentiable ℂ (fun s => ibpCoeff (N + 1) a d q s)
    simp only [ibpCoeff]
    refine ((differentiable_const _).mul (ih a (d + 1) q)).add ?_ |>.add ?_
    · split_ifs
      · exact (((differentiable_id.add (differentiable_const _)).add (differentiable_const _)).neg).mul
          (ih (a - 1) (d - 1) q)
      · exact differentiable_const _
    · split_ifs
      · exact (ih (a - 1) d (q - 1)).neg
      · exact differentiable_const _

theorem ibpCoeff_eq_zero_of_outside (N a d q : ℕ) (s : ℂ)
    (h : N < a ∨ N < d ∨ N < q ∨ 2 * a < N + d) : ibpCoeff N a d q s = 0 := by
  induction N generalizing a d q with
  | zero =>
    unfold ibpCoeff
    have hne : ¬(a = 0 ∧ d = 0 ∧ q = 0) := by omega
    simp [hne]
  | succ N ih =>
    unfold ibpCoeff
    have h1 : ibpCoeff N a (d + 1) q s = 0 := by
      apply ih; omega
    have h2 : (if 1 ≤ a ∧ 1 ≤ d then
        -((s + 1) + 2 * ((a - 1 : ℕ) : ℂ)) * ibpCoeff N (a - 1) (d - 1) q s else 0) = 0 := by
      split_ifs with h12
      · rw [ih (a - 1) (d - 1) q (by omega), mul_zero]
      · rfl
    have h3 : (if 1 ≤ a ∧ 1 ≤ q then -ibpCoeff N (a - 1) d (q - 1) s else 0) = 0 := by
      split_ifs with h13
      · rw [ih (a - 1) d (q - 1) (by omega), neg_zero]
      · rfl
    rw [h1, mul_zero, h2, h3, add_zero, add_zero]

theorem exists_norm_ibpCoeff_le (N a d q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖ibpCoeff N a d q s‖ ≤ C * (1 + ‖s‖) ^ N := by
  induction N generalizing a d q with
  | zero =>
    refine ⟨1, zero_le_one, fun s => ?_⟩
    unfold ibpCoeff
    split_ifs <;> simp
  | succ N ih =>
    obtain ⟨C1, hC10, hC1⟩ := ih a (d + 1) q
    obtain ⟨C2, hC20, hC2⟩ := ih (a - 1) (d - 1) q
    obtain ⟨C3, hC30, hC3⟩ := ih (a - 1) d (q - 1)
    let C : ℝ := ((d + 1 : ℕ) : ℝ) * C1 + (1 + 2 * ((a - 1 : ℕ) : ℝ)) * C2 + C3
    refine ⟨C, by positivity, fun s => ?_⟩
    unfold ibpCoeff
    have h1s : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have hpow : (1 + ‖s‖) ^ N ≤ (1 + ‖s‖) ^ (N + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by positivity) _) h1s
    have ht1 : ‖((d + 1 : ℕ) : ℂ) * ibpCoeff N a (d + 1) q s‖ ≤
        ((d + 1 : ℕ) : ℝ) * C1 * (1 + ‖s‖) ^ (N + 1) := by
      rw [norm_mul, Complex.norm_natCast]
      calc ((d + 1 : ℕ) : ℝ) * ‖ibpCoeff N a (d + 1) q s‖
          ≤ ((d + 1 : ℕ) : ℝ) * (C1 * (1 + ‖s‖) ^ N) :=
            mul_le_mul_of_nonneg_left (hC1 s) (Nat.cast_nonneg _)
        _ ≤ ((d + 1 : ℕ) : ℝ) * (C1 * (1 + ‖s‖) ^ (N + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC10) (Nat.cast_nonneg _)
        _ = ((d + 1 : ℕ) : ℝ) * C1 * (1 + ‖s‖) ^ (N + 1) := by ring
    have ht2 : ‖if 1 ≤ a ∧ 1 ≤ d then
        -((s + 1) + 2 * ((a - 1 : ℕ) : ℂ)) * ibpCoeff N (a - 1) (d - 1) q s else 0‖ ≤
        (1 + 2 * ((a - 1 : ℕ) : ℝ)) * C2 * (1 + ‖s‖) ^ (N + 1) := by
      split_ifs
      · rw [norm_mul, norm_neg]
        have hlin : ‖(s + 1) + 2 * ((a - 1 : ℕ) : ℂ)‖ ≤
            (1 + 2 * ((a - 1 : ℕ) : ℝ)) * (1 + ‖s‖) := by
          have htri : ‖(s + 1) + 2 * ((a - 1 : ℕ) : ℂ)‖ ≤ ‖s‖ + 1 + 2 * ((a - 1 : ℕ) : ℝ) := by
            calc ‖(s + 1) + 2 * ((a - 1 : ℕ) : ℂ)‖
                ≤ ‖s + 1‖ + ‖2 * ((a - 1 : ℕ) : ℂ)‖ := norm_add_le _ _
              _ ≤ (‖s‖ + ‖(1 : ℂ)‖) + ‖(2 : ℂ)‖ * ‖((a - 1 : ℕ) : ℂ)‖ := by
                  rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
              _ = ‖s‖ + 1 + 2 * ((a - 1 : ℕ) : ℝ) := by simp
          nlinarith [norm_nonneg s, Nat.cast_nonneg (α := ℝ) (a - 1)]
        calc ‖(s + 1) + 2 * ((a - 1 : ℕ) : ℂ)‖ * ‖ibpCoeff N (a - 1) (d - 1) q s‖
            ≤ ((1 + 2 * ((a - 1 : ℕ) : ℝ)) * (1 + ‖s‖)) * (C2 * (1 + ‖s‖) ^ N) :=
              mul_le_mul hlin (hC2 s) (norm_nonneg _) (by positivity)
          _ = (1 + 2 * ((a - 1 : ℕ) : ℝ)) * C2 * (1 + ‖s‖) ^ (N + 1) := by rw [pow_succ]; ring
      · rw [norm_zero]; positivity
    have ht3 : ‖if 1 ≤ a ∧ 1 ≤ q then -ibpCoeff N (a - 1) d (q - 1) s else 0‖ ≤
        C3 * (1 + ‖s‖) ^ (N + 1) := by
      split_ifs
      · rw [norm_neg]
        exact (hC3 s).trans (mul_le_mul_of_nonneg_left hpow hC30)
      · rw [norm_zero]; positivity
    calc ‖_‖ ≤ ‖((d + 1 : ℕ) : ℂ) * ibpCoeff N a (d + 1) q s + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (((d + 1 : ℕ) : ℝ) * C1 * (1 + ‖s‖) ^ (N + 1) +
            (1 + 2 * ((a - 1 : ℕ) : ℝ)) * C2 * (1 + ‖s‖) ^ (N + 1)) +
            C3 * (1 + ‖s‖) ^ (N + 1) := add_le_add (add_le_add ht1 ht2) ht3
      _ = C * (1 + ‖s‖) ^ (N + 1) := by dsimp only [C]; ring

def whit2Term (a d q : ℕ) (s : ℂ) (f : Ksub 2 → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ d * Complex.exp (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)) *
    ((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR x))

theorem hasDerivAt_arccotR (x : ℝ) : HasDerivAt arccotR (-(1 + x ^ 2)⁻¹) x := by
  unfold arccotR
  have h := (hasDerivAt_const x (Real.pi / 2)).fun_sub (Real.hasDerivAt_arctan x)
  simpa using h

theorem hasDerivAt_whit2Term (a d q : ℕ) (s : ℂ) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) (x : ℝ) :
    HasDerivAt (whit2Term a d q s f)
      ((if 1 ≤ d then (d : ℂ) * whit2Term a (d - 1) q s f x else 0) +
        (-((s + 1) + 2 * (a : ℂ)) * whit2Term (a + 1) (d + 1) q s f x) +
        (-whit2Term (a + 1) d (q + 1) s f x)) x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ d)
      (if 1 ≤ d then (d : ℂ) * (x : ℂ) ^ (d - 1) else 0) x := by
    cases d with
    | zero => simpa using hasDerivAt_const x (1 : ℂ)
    | succ d =>
      have hp := ((hasDerivAt_id x).ofReal_comp).fun_pow (d + 1)
      simpa [Nat.succ_eq_add_one] using hp
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2)) (2 * x / (1 + x ^ 2)) x := by
    have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)
      simpa using h
    simpa [div_eq_mul_inv] using hsq.log hpos.ne'
  have h2 : HasDerivAt
      (fun y : ℝ => Complex.exp (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + y ^ 2) : ℂ)))
      (-((s + 1) + 2 * (a : ℂ)) * (x : ℂ) *
        Complex.exp (-((s + 1) / 2 + ((a + 1 : ℕ) : ℂ)) * (Real.log (1 + x ^ 2) : ℂ))) x := by
    have hexp := (hlog.ofReal_comp.const_mul (-((s + 1) / 2 + (a : ℂ)))).cexp
    refine hexp.congr_deriv ?_
    have hinv : Complex.exp (-(Real.log (1 + x ^ 2) : ℂ)) = ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hpos]
    have hsplit : Complex.exp (-((s + 1) / 2 + ((a + 1 : ℕ) : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)) =
        Complex.exp (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)) *
          ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [← hinv, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hsplit]
    push_cast
    have hcpos : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp [hcpos]
  have h3 : HasDerivAt (fun y : ℝ => ((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR y)))
      (-(((1 + x ^ 2 : ℝ) : ℂ)⁻¹) * ((leftRotK (0 : Fin 1))^[q + 1] f) (rot2K (arccotR x))) x := by
    have hr := hasDerivAt_rotCurve (0 : Fin 1) (isSmoothK_leftRotK_iter (0 : Fin 1) q hf) 1 (arccotR x)
    have hr' : HasDerivAt (fun θ : ℝ => ((leftRotK (0 : Fin 1))^[q] f) (rot2K θ))
        (((leftRotK (0 : Fin 1))^[q + 1] f) (rot2K (arccotR x))) (arccotR x) := by
      have heq1 : (fun θ : ℝ => ((leftRotK (0 : Fin 1))^[q] f) (emb2K (0 : Fin 1) (rot2K θ) * 1)) =
          fun θ => ((leftRotK (0 : Fin 1))^[q] f) (rot2K θ) := by
        funext θ; rw [emb2K_zero_two, mul_one]
      rw [heq1, emb2K_zero_two, mul_one] at hr
      simpa [Function.iterate_succ_apply'] using hr
    have hcomp := HasDerivAt.scomp x hr' (hasDerivAt_arccotR x)
    refine hcomp.congr_deriv ?_
    simp [Complex.real_smul]
  have hall := (h1.fun_mul h2).fun_mul h3
  refine hall.congr_deriv ?_
  have hinv : Complex.exp (-(Real.log (1 + x ^ 2) : ℂ)) = ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hpos]
  have hsplit : Complex.exp (-((s + 1) / 2 + ((a + 1 : ℕ) : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)) =
      Complex.exp (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)) *
        ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [← hinv, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hpow : (x : ℂ) ^ (d + 1) = (x : ℂ) ^ d * (x : ℂ) := pow_succ (x : ℂ) d
  unfold whit2Term
  split_ifs with hd
  · rw [hsplit, hpow]; ring
  · rw [hsplit, hpow]; ring

def whit2Deriv (N : ℕ) (s : ℂ) (f : Ksub 2 → ℂ) (x : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
    ibpCoeff N a d q s * whit2Term a d q s f x

theorem whit2Deriv_zero (s : ℂ) (f : Ksub 2 → ℂ) (x : ℝ) :
    whit2Deriv 0 s f x = whit2Core s f x := by
  simp [whit2Deriv, ibpCoeff, whit2Term, whit2Core]

theorem hasDerivAt_whit2Deriv (N : ℕ) (s : ℂ) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) (x : ℝ) :
    HasDerivAt (whit2Deriv N s f) (whit2Deriv (N + 1) s f x) x := by
  have hd : HasDerivAt (whit2Deriv N s f)
      (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ibpCoeff N a d q s *
          ((if 1 ≤ d then (d : ℂ) * whit2Term a (d - 1) q s f x else 0) +
            (-((s + 1) + 2 * (a : ℂ)) * whit2Term (a + 1) (d + 1) q s f x) +
            (-whit2Term (a + 1) d (q + 1) s f x))) x := by
    unfold whit2Deriv
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun q _ => ?_
    exact (hasDerivAt_whit2Term a d q s hf x).const_mul (ibpCoeff N a d q s)
  refine hd.congr_deriv ?_
  unfold whit2Deriv
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hS : ∀ (F : ℕ → ℕ → ℕ → ℂ),
      (∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        (ibpCoeff (N + 1) a d q s) * F a d q) =
      (∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        ((d + 1 : ℕ) : ℂ) * ibpCoeff N a (d + 1) q s * F a d q) +
      (∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        (if 1 ≤ a ∧ 1 ≤ d then -((s + 1) + 2 * ((a - 1 : ℕ) : ℂ)) * ibpCoeff N (a - 1) (d - 1) q s else 0) * F a d q) +
      (∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        (if 1 ≤ a ∧ 1 ≤ q then -ibpCoeff N (a - 1) d (q - 1) s else 0) * F a d q) := by
    intro F
    simp_rw [ibpCoeff, add_mul, Finset.sum_add_distrib]
  rw [hS (fun a d q => whit2Term a d q s f x)]
  have h1 : (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ibpCoeff N a d q s * (if 1 ≤ d then (d : ℂ) * whit2Term a (d - 1) q s f x else 0)) =
      ∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        ((d + 1 : ℕ) : ℂ) * ibpCoeff N a (d + 1) q s * whit2Term a d q s f x := by
    rw [Finset.sum_range_succ (n := N + 1)]
    have ha_top : (∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        ((d + 1 : ℕ) : ℂ) * ibpCoeff N (N + 1) (d + 1) q s * whit2Term (N + 1) d q s f x) = 0 :=
      Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun q _ => by
        rw [ibpCoeff_eq_zero_of_outside N (N + 1) (d + 1) q s (Or.inl (Nat.lt_succ_self N))]; ring
    rw [ha_top, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ (n := N + 1)]
    have hd_top : (∑ q ∈ Finset.range (N + 2),
        ((N + 1 + 1 : ℕ) : ℂ) * ibpCoeff N a (N + 1 + 1) q s * whit2Term a (N + 1) q s f x) = 0 :=
      Finset.sum_eq_zero fun q _ => by
        rw [ibpCoeff_eq_zero_of_outside N a (N + 1 + 1) q s (Or.inr (Or.inl (by omega)))]; ring
    rw [hd_top, add_zero]
    rw [Finset.sum_range_succ' (n := N)]
    have h10 : ¬(1 ≤ 0) := by omega
    simp only [h10, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_range_succ (n := N)]
    have hd_last : (∑ q ∈ Finset.range (N + 2),
        ((N + 1 : ℕ) : ℂ) * ibpCoeff N a (N + 1) q s * whit2Term a N q s f x) = 0 :=
      Finset.sum_eq_zero fun q _ => by
        rw [ibpCoeff_eq_zero_of_outside N a (N + 1) q s (Or.inr (Or.inl (Nat.lt_succ_self N)))]; ring
    rw [hd_last, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_range_succ (n := N + 1)]
    have hq_top : ((d + 1 : ℕ) : ℂ) * ibpCoeff N a (d + 1) (N + 1) s * whit2Term a d (N + 1) s f x = 0 := by
      rw [ibpCoeff_eq_zero_of_outside N a (d + 1) (N + 1) s (Or.inr (Or.inr (Or.inl (Nat.lt_succ_self N))))]; ring
    rw [hq_top, add_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1d : 1 ≤ d + 1 := by omega
    simp only [h1d, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have h2 : (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ibpCoeff N a d q s * (-((s + 1) + 2 * (a : ℂ)) * whit2Term (a + 1) (d + 1) q s f x)) =
      ∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        (if 1 ≤ a ∧ 1 ≤ d then -((s + 1) + 2 * ((a - 1 : ℕ) : ℂ)) * ibpCoeff N (a - 1) (d - 1) q s else 0) *
          whit2Term a d q s f x := by
    rw [Finset.sum_range_succ' (n := N + 1)]
    have h10 : ¬(1 ≤ 0) := by omega
    simp only [h10, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ' (n := N + 1)]
    simp only [h10, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_range_succ (n := N + 1)]
    have hq_top : (if 1 ≤ a + 1 ∧ 1 ≤ d + 1 then
        -((s + 1) + 2 * ((a + 1 - 1 : ℕ) : ℂ)) * ibpCoeff N (a + 1 - 1) (d + 1 - 1) (N + 1) s else 0) *
        whit2Term (a + 1) (d + 1) (N + 1) s f x = 0 := by
      simp only [Nat.add_sub_cancel]
      split_ifs
      · rw [ibpCoeff_eq_zero_of_outside N a d (N + 1) s (Or.inr (Or.inr (Or.inl (Nat.lt_succ_self N))))]; ring
      · simp
    rw [hq_top, add_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1ad : 1 ≤ a + 1 ∧ 1 ≤ d + 1 := ⟨by omega, by omega⟩
    simp only [h1ad, and_self, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have h3 : (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ibpCoeff N a d q s * (-whit2Term (a + 1) d (q + 1) s f x)) =
      ∑ a ∈ Finset.range (N + 2), ∑ d ∈ Finset.range (N + 2), ∑ q ∈ Finset.range (N + 2),
        (if 1 ≤ a ∧ 1 ≤ q then -ibpCoeff N (a - 1) d (q - 1) s else 0) * whit2Term a d q s f x := by
    rw [Finset.sum_range_succ' (n := N + 1)]
    have h10 : ¬(1 ≤ 0) := by omega
    simp only [h10, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ (n := N + 1)]
    have hd_top : (∑ q ∈ Finset.range (N + 2),
        (if 1 ≤ a + 1 ∧ 1 ≤ q then -ibpCoeff N (a + 1 - 1) (N + 1) (q - 1) s else 0) *
          whit2Term (a + 1) (N + 1) q s f x) = 0 :=
      Finset.sum_eq_zero fun q _ => by
        simp only [Nat.add_sub_cancel]
        split_ifs
        · rw [ibpCoeff_eq_zero_of_outside N a (N + 1) (q - 1) s (Or.inr (Or.inl (Nat.lt_succ_self N)))]; ring
        · simp
    rw [hd_top, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_range_succ' (n := N + 1)]
    simp only [h10, and_false, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1aq : 1 ≤ a + 1 ∧ 1 ≤ q + 1 := ⟨by omega, by omega⟩
    simp only [h1aq, and_self, ↓reduceIte, Nat.add_sub_cancel]
    ring
  rw [h1, h2, h3]

theorem continuous_whit2Deriv (N : ℕ) (s : ℂ) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    Continuous (whit2Deriv N s f) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_whit2Deriv N s hf x).continuousAt

private theorem exists_norm_leftRotK2_iter_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Ksub 2 → ℂ}, IsSmoothK f → ∀ k : Ksub 2,
      ‖((leftRotK (0 : Fin 1))^[q] f) k‖ ≤ C * cmNorm q f := by
  obtain ⟨C, hC0, hC⟩ := exists_cmNorm_leftRotK_iter_le 2 0 q
  refine ⟨C, hC0, fun {f} hf k => ?_⟩
  have hsm : IsSmoothK ((leftRotK (0 : Fin 1))^[q] f) := isSmoothK_leftRotK_iter (n := 2) (0 : Fin 1) q hf
  have h1 : ‖((leftRotK (0 : Fin 1))^[q] f) k‖ ≤ cmNorm 0 ((leftRotK (0 : Fin 1))^[q] f) :=
    norm_apply_le_cmNorm 0 hsm k
  have h2 : cmNorm 0 ((leftRotK (0 : Fin 1))^[q] f) ≤ C * cmNorm q f := by
    simpa using hC (0 : Fin 1) f hf
  exact h1.trans h2

theorem exists_norm_whit2Deriv_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) {f : Ksub 2 → ℂ}, IsSmoothK f → ∀ x : ℝ,
      ‖whit2Deriv N s f x‖ ≤ C * (1 + ‖s‖) ^ N * cmNorm N f *
        (1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2) := by
  have hex_ibp : ∀ a d q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖ibpCoeff N a d q s‖ ≤ C * (1 + ‖s‖) ^ N :=
    fun a d q => exists_norm_ibpCoeff_le N a d q
  choose Cibp hCibp0 hCibp using hex_ibp
  choose Crot hCrot0 hCrot using exists_norm_leftRotK2_iter_le
  let C : ℝ := ∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
    Cibp a d q * Crot q
  refine ⟨C, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (hCibp0 a d q) (hCrot0 q), fun s f hf x => ?_⟩
  unfold whit2Deriv
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hge1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  set K := (1 + ‖s‖) ^ N * cmNorm N f * (1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2)
  have hterm : ∀ a ∈ Finset.range (N + 1), ∀ d ∈ Finset.range (N + 1), ∀ q ∈ Finset.range (N + 1),
      ‖ibpCoeff N a d q s * whit2Term a d q s f x‖ ≤ Cibp a d q * Crot q * K := by
    intro a _ d _ q hq
    by_cases hbad : 2 * a < N + d
    · rw [ibpCoeff_eq_zero_of_outside N a d q s (Or.inr (Or.inr (Or.inr hbad))), zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (hCibp0 a d q) (hCrot0 q))
        (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (cmNorm_nonneg N hf)) (Real.rpow_nonneg hpos.le _))
    · push Not at hbad
      rw [norm_mul, whit2Term, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hre : (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)).re =
          (-(s.re + 1) / 2 - (a : ℝ)) * Real.log (1 + x ^ 2) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.one_re, Complex.natCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      rw [hre, mul_comm (-(s.re + 1) / 2 - (a : ℝ)), ← Real.rpow_def_of_pos hpos]
      have hxpow : |x| ^ d ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
        have h1 : |x| ≤ Real.sqrt (1 + x ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith)
        calc |x| ^ d ≤ (Real.sqrt (1 + x ^ 2)) ^ d := pow_le_pow_left₀ (abs_nonneg x) h1 d
          _ = ((1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ d := by rw [Real.sqrt_eq_rpow]
          _ = ((1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
          _ = (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
              rw [← Real.rpow_mul hpos.le, show (1 : ℝ) / 2 * (d : ℝ) = (d : ℝ) / 2 by ring]
      have hpow_le : |x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ)) ≤
          (1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2) := by
        calc |x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ))
            ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2) * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ)) :=
              mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hpos.le _)
          _ = (1 + x ^ 2) ^ ((d : ℝ) / 2 + (-(s.re + 1) / 2 - (a : ℝ))) :=
              (Real.rpow_add hpos _ _).symm
          _ ≤ (1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2) := by
              refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
              have hbadR : (N : ℝ) + (d : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hbad
              linarith
      have hrot_le : ‖((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR x))‖ ≤ Crot q * cmNorm N f := by
        have hqle : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        exact (hCrot q hf (rot2K (arccotR x))).trans
          (mul_le_mul_of_nonneg_left (cmNorm_mono hqle hf) (hCrot0 q))
      have hmul1 : |x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ)) *
            ‖((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR x))‖ ≤
          (1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2) * (Crot q * cmNorm N f) :=
        mul_le_mul hpow_le hrot_le (norm_nonneg _) (Real.rpow_nonneg hpos.le _)
      calc ‖ibpCoeff N a d q s‖ *
            (|x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ)) *
              ‖((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR x))‖)
          ≤ (Cibp a d q * (1 + ‖s‖) ^ N) *
              ((1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2) * (Crot q * cmNorm N f)) :=
            mul_le_mul (hCibp a d q s) hmul1 (by positivity) (mul_nonneg (hCibp0 a d q) (pow_nonneg (by positivity) _))
        _ = Cibp a d q * Crot q * K := by dsimp only [K]; ring
  have hsum_K : (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        Cibp a d q * Crot q * K) = C * K := by
    dsimp only [C]
    simp_rw [← Finset.sum_mul]
  have h1 : ‖∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ibpCoeff N a d q s * whit2Term a d q s f x‖ ≤
      ∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        Cibp a d q * Crot q * K :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hterm a ha d hd q hq)))
  calc ‖∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ibpCoeff N a d q s * whit2Term a d q s f x‖
      ≤ ∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        Cibp a d q * Crot q * K := h1
    _ = C * K := hsum_K
    _ = C * (1 + ‖s‖) ^ N * cmNorm N f * (1 + x ^ 2) ^ (-(s.re + 1 + (N : ℝ)) / 2) := by
        dsimp only [K]; ring

theorem integrable_whit2Deriv (N : ℕ) {s : ℂ} (hs : -(N : ℝ) < s.re)
    {f : Ksub 2 → ℂ} (hf : IsSmoothK f) : Integrable (whit2Deriv N s f) := by
  obtain ⟨C, _, hC⟩ := exists_norm_whit2Deriv_le N
  have hdom := (integrable_one_add_sq_rpow (p := -(s.re + 1 + (N : ℝ)) / 2) (by linarith)).const_mul
    (C * (1 + ‖s‖) ^ N * cmNorm N f)
  refine hdom.mono' (continuous_whit2Deriv N s hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  exact hC s hf x

theorem tendsto_whit2Deriv_atTop_atBot (N : ℕ) {s : ℂ} (hs : -(N : ℝ) < s.re)
    {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    Tendsto (whit2Deriv N s f) atTop (𝓝 0) ∧ Tendsto (whit2Deriv N s f) atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_whit2Deriv_le N
  have hexp : 0 < (s.re + 1 + (N : ℝ)) / 2 := by linarith
  have h2 : Tendsto (fun u : ℝ => u ^ (-(s.re + 1 + (N : ℝ)) / 2)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).congr fun u => by rw [neg_div]
  have htop_sq : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hbot_sq : Tendsto (fun x : ℝ => 1 + x ^ 2) atBot atTop := by
    have hsq : Tendsto (fun x : ℝ => (-x) ^ 2) atBot atTop :=
      (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    exact tendsto_atTop_add_const_left atBot 1 (hsq.congr fun x => neg_sq x)
  constructor
  · exact squeeze_zero_norm' (Filter.Eventually.of_forall fun x => hC s hf x)
      (by simpa using (h2.comp htop_sq).const_mul (C * (1 + ‖s‖) ^ N * cmNorm N f))
  · exact squeeze_zero_norm' (Filter.Eventually.of_forall fun x => hC s hf x)
      (by simpa using (h2.comp hbot_sq).const_mul (C * (1 + ‖s‖) ^ N * cmNorm N f))

theorem integral_ibp_exp_fourier {g g' : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hg_deriv : ∀ x, HasDerivAt g (g' x) x) (hg'_cont : Continuous g')
    (hg_int : Integrable g) (hg'_int : Integrable g')
    (hg_top : Tendsto g atTop (𝓝 0)) (hg_bot : Tendsto g atBot (𝓝 0)) :
    ∫ x : ℝ, g x * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
      (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ *
        ∫ x : ℝ, g' x * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  set α : ℂ := 2 * Real.pi * Complex.I * (ξ : ℂ)
  have hα : α ≠ 0 := by
    simp only [α, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, hξ, or_self, not_false_eq_true]
  let e : ℝ → ℂ := fun x => Complex.exp (-(α * (x : ℂ)))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    simp only [e, α, Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  have he_deriv : ∀ x : ℝ, HasDerivAt e (-α * e x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => -(α * (y : ℂ))) (-α) x := by
      have h := ((hasDerivAt_id x).ofReal_comp.const_mul α).fun_neg
      simpa using h
    simpa [e, mul_comm] using h1.cexp
  have hge_int : Integrable (fun x => g x * e x) :=
    hg_int.norm.mono' (hg_int.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
  have hg'e_int : Integrable (fun x => g' x * e x) :=
    hg'_int.norm.mono' (hg'_int.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun y => -α⁻¹ * (g y * e y))
      (g x * e x - α⁻¹ * (g' x * e x)) x := fun x => by
    have h1 := ((hg_deriv x).fun_mul (he_deriv x)).const_mul (-α⁻¹)
    refine h1.congr_deriv ?_
    field_simp [hα]
    ring
  have hsub : ∀ R : ℝ,
      (∫ x in (-R)..R, g x * e x) - α⁻¹ * (∫ x in (-R)..R, g' x * e x) =
        -α⁻¹ * (g R * e R) - (-α⁻¹ * (g (-R) * e (-R))) := by
    intro R
    have h_int1 : IntervalIntegrable (fun x => g x * e x) volume (-R) R :=
      ((continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).mul he_cont).intervalIntegrable _ _
    have h_int2 : IntervalIntegrable (fun x => α⁻¹ * (g' x * e x)) volume (-R) R :=
      (continuous_const.mul (hg'_cont.mul he_cont)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h_int1 h_int2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x) (h_int1.sub h_int2)
  have htL : Tendsto (fun R : ℝ => (∫ x in (-R)..R, g x * e x) - α⁻¹ * (∫ x in (-R)..R, g' x * e x))
      atTop (𝓝 ((∫ x : ℝ, g x * e x) - α⁻¹ * (∫ x : ℝ, g' x * e x))) := by
    exact (intervalIntegral_tendsto_integral hge_int tendsto_neg_atTop_atBot tendsto_id).sub
      ((intervalIntegral_tendsto_integral hg'e_int tendsto_neg_atTop_atBot tendsto_id).const_mul α⁻¹)
  have htR : Tendsto (fun R : ℝ => -α⁻¹ * (g R * e R) - (-α⁻¹ * (g (-R) * e (-R))))
      atTop (𝓝 0) := by
    have hpos : Tendsto (fun R : ℝ => g R * e R) atTop (𝓝 0) :=
      squeeze_zero_norm' (Filter.Eventually.of_forall fun R => by rw [norm_mul, he_norm, mul_one])
        (by simpa using hg_top.norm)
    have hneg : Tendsto (fun R : ℝ => g (-R) * e (-R)) atTop (𝓝 0) :=
      squeeze_zero_norm' (Filter.Eventually.of_forall fun R => by rw [norm_mul, he_norm, mul_one])
        (by simpa using (hg_bot.comp tendsto_neg_atTop_atBot).norm)
    simpa using (hpos.const_mul (-α⁻¹)).sub (hneg.const_mul (-α⁻¹))
  have h0 : (∫ x : ℝ, g x * e x) - α⁻¹ * (∫ x : ℝ, g' x * e x) = 0 :=
    tendsto_nhds_unique (htL.congr hsub) htR
  exact sub_eq_zero.mp h0

def whit2CoreN (N : ℕ) (s : ℂ) (ξ : ℝ) (f : Ksub 2 → ℂ) : ℂ :=
  ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ N)⁻¹ *
    ∫ x : ℝ, whit2Deriv N s f x * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))

theorem whit2CoreN_step (N : ℕ) {s : ℂ} (hs : -(N : ℝ) < s.re) {ξ : ℝ} (hξ : ξ ≠ 0)
    {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    whit2CoreN N s ξ f = whit2CoreN (N + 1) s ξ f := by
  unfold whit2CoreN
  have htb := tendsto_whit2Deriv_atTop_atBot N hs hf
  rw [integral_ibp_exp_fourier hξ (hasDerivAt_whit2Deriv N s hf) (continuous_whit2Deriv (N + 1) s hf)
    (integrable_whit2Deriv N hs hf)
    (integrable_whit2Deriv (N + 1) (by push_cast; linarith) hf)
    htb.1 htb.2]
  rw [← mul_assoc, pow_succ, _root_.mul_inv_rev]
  ring

theorem whit2CoreN_eq_of_le {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) {s : ℂ} (hs : -(N₁ : ℝ) < s.re)
    {ξ : ℝ} (hξ : ξ ≠ 0) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    whit2CoreN N₁ s ξ f = whit2CoreN N₂ s ξ f := by
  induction hle with
  | refl => rfl
  | @step m hmn ih =>
    have hsm : -(m : ℝ) < s.re := by
      have : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmn
      linarith
    exact ih.trans (whit2CoreN_step m hsm hξ hf)

theorem differentiableOn_whit2CoreN (N : ℕ) (ξ : ℝ) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    DifferentiableOn ℂ (fun s => whit2CoreN N s ξ f) {s : ℂ | -(N : ℝ) < s.re} := by
  unfold whit2CoreN
  refine DifferentiableOn.const_mul ?_ _
  intro s₀ hs₀
  set δ : ℝ := (s₀.re + (N : ℝ)) / 2
  have hδ : 0 < δ := by dsimp only [δ]; change -(N : ℝ) < s₀.re at hs₀; linarith
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    simp only [e, Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  let F : ℂ → ℝ → ℂ := fun s x => whit2Deriv N s f x * e x
  let F' : ℂ → ℝ → ℂ := fun s x =>
    (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
      (deriv (ibpCoeff N a d q) s - ibpCoeff N a d q s * ((Real.log (1 + x ^ 2) : ℂ) / 2)) *
        whit2Term a d q s f x) * e x
  have hdiff : ∀ x : ℝ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun w => F w x) (F' s x) s := by
    intro x s _
    refine (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun q _ => ?_).mul_const (e x)
    have h1 : HasDerivAt (ibpCoeff N a d q) (deriv (ibpCoeff N a d q) s) s :=
      (differentiable_ibpCoeff N a d q s).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => whit2Term a d q w f x)
        (-((Real.log (1 + x ^ 2) : ℂ) / 2) * whit2Term a d q s f x) s := by
      unfold whit2Term
      have hexp : HasDerivAt (fun w : ℂ =>
          Complex.exp (-((w + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)))
          (-((Real.log (1 + x ^ 2) : ℂ) / 2) *
            Complex.exp (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ))) s := by
        have hlin : HasDerivAt (fun w : ℂ => -((w + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ))
            (-((Real.log (1 + x ^ 2) : ℂ) / 2)) s := by
          have := ((((hasDerivAt_id s).add_const (1 : ℂ)).div_const 2).add_const (a : ℂ)).neg.mul_const
            (Real.log (1 + x ^ 2) : ℂ)
          refine this.congr_deriv ?_; ring
        simpa [mul_comm] using hlin.cexp
      refine ((hexp.const_mul ((x : ℂ) ^ d)).mul_const _).congr_deriv ?_; ring
    refine (h1.mul h2).congr_deriv ?_; ring
  have hbd_ibp : ∀ a d q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Metric.ball s₀ δ,
      ‖ibpCoeff N a d q s‖ ≤ B ∧ ‖deriv (ibpCoeff N a d q) s‖ ≤ B := by
    intro a d q
    have hK : IsCompact (Metric.closedBall s₀ δ) := isCompact_closedBall s₀ δ
    obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn
      (differentiable_ibpCoeff N a d q).continuous.continuousOn
    have hder_cont : Continuous (deriv (ibpCoeff N a d q)) :=
      ((differentiable_ibpCoeff N a d q).contDiff (n := ∞)).continuous_deriv (by simp)
    obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn hder_cont.continuousOn
    refine ⟨max (max B1 B2) 0, le_max_right _ _, fun s hs => ?_⟩
    have hcl := Metric.ball_subset_closedBall hs
    exact ⟨(hB1 s hcl).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hB2 s hcl).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  choose Bibp hBibp0 hBibp using hbd_ibp
  choose Crot hCrot0 hCrot using exists_norm_leftRotK2_iter_le
  let p₀ : ℝ := -(s₀.re - δ + 1 + (N : ℝ)) / 2
  have hp₀ : p₀ < -1 / 2 := by dsimp only [p₀, δ]; change -(N : ℝ) < s₀.re at hs₀; linarith
  let M : ℝ := (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
    Bibp a d q * Crot q) * cmNorm N f
  let bound : ℝ → ℝ := fun x => M * ((1 + x ^ 2) ^ p₀ + (1 + x ^ 2) ^ p₀ * Real.log (1 + x ^ 2))
  have hbound_int : Integrable bound :=
    ((integrable_one_add_sq_rpow hp₀).add (integrable_one_add_sq_rpow_mul_log hp₀)).const_mul M
  have hF'_le : ∀ s ∈ Metric.ball s₀ δ, ∀ x : ℝ, ‖F' s x‖ ≤ bound x := by
    intro s hs x
    have hre_ge : s₀.re - δ ≤ s.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have := (Complex.abs_re_le_norm (s - s₀)).trans hs.le
      rw [Complex.sub_re] at this
      linarith [(abs_le.mp this).1]
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hge1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
    have hlog0 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg hge1
    simp only [F', norm_mul, he_norm, mul_one]
    set K := cmNorm N f * ((1 + x ^ 2) ^ p₀ + (1 + x ^ 2) ^ p₀ * Real.log (1 + x ^ 2))
    have hterm : ∀ a ∈ Finset.range (N + 1), ∀ d ∈ Finset.range (N + 1), ∀ q ∈ Finset.range (N + 1),
        ‖(deriv (ibpCoeff N a d q) s - ibpCoeff N a d q s * ((Real.log (1 + x ^ 2) : ℂ) / 2)) *
            whit2Term a d q s f x‖ ≤ Bibp a d q * Crot q * K := by
      intro a _ d _ q hq
      by_cases hbad : 2 * a < N + d
      · have hz0 : ibpCoeff N a d q = fun _ => 0 :=
          funext fun w => ibpCoeff_eq_zero_of_outside N a d q w (Or.inr (Or.inr (Or.inr hbad)))
        rw [hz0]; simp only [deriv_const', zero_mul, sub_zero, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (hBibp0 a d q) (hCrot0 q))
          (mul_nonneg (cmNorm_nonneg N hf)
            (add_nonneg (Real.rpow_nonneg hpos.le _) (mul_nonneg (Real.rpow_nonneg hpos.le _) hlog0)))
      · push Not at hbad
        rw [norm_mul]
        have hcoef : ‖deriv (ibpCoeff N a d q) s - ibpCoeff N a d q s * ((Real.log (1 + x ^ 2) : ℂ) / 2)‖ ≤
            Bibp a d q * (1 + Real.log (1 + x ^ 2)) := by
          have hb := hBibp a d q s hs
          calc ‖deriv (ibpCoeff N a d q) s - ibpCoeff N a d q s * ((Real.log (1 + x ^ 2) : ℂ) / 2)‖
              ≤ ‖deriv (ibpCoeff N a d q) s‖ + ‖ibpCoeff N a d q s‖ * ‖(Real.log (1 + x ^ 2) : ℂ) / 2‖ := by
                rw [← norm_mul]; exact norm_sub_le _ _
            _ ≤ Bibp a d q + Bibp a d q * (Real.log (1 + x ^ 2) / 2) := by
                have hln : ‖(Real.log (1 + x ^ 2) : ℂ) / 2‖ = Real.log (1 + x ^ 2) / 2 := by
                  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0,
                    Complex.norm_ofNat]
                rw [hln]
                exact add_le_add hb.2 (mul_le_mul_of_nonneg_right hb.1 (by positivity))
            _ ≤ Bibp a d q * (1 + Real.log (1 + x ^ 2)) := by
                nlinarith [hBibp0 a d q, hlog0]
        have hwt : ‖whit2Term a d q s f x‖ ≤ Crot q * cmNorm N f * (1 + x ^ 2) ^ p₀ := by
          rw [whit2Term, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (-((s + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ)).re =
              (-(s.re + 1) / 2 - (a : ℝ)) * Real.log (1 + x ^ 2) := by
            simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
              Complex.one_re, Complex.natCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            ring
          rw [hre, mul_comm (-(s.re + 1) / 2 - (a : ℝ)), ← Real.rpow_def_of_pos hpos]
          have hxpow : |x| ^ d ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
            have h1 : |x| ≤ Real.sqrt (1 + x ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
            calc |x| ^ d ≤ (Real.sqrt (1 + x ^ 2)) ^ d := pow_le_pow_left₀ (abs_nonneg x) h1 d
              _ = ((1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ d := by rw [Real.sqrt_eq_rpow]
              _ = ((1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
              _ = (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
                  rw [← Real.rpow_mul hpos.le, show (1 : ℝ) / 2 * (d : ℝ) = (d : ℝ) / 2 by ring]
          have hpow_le : |x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ)) ≤ (1 + x ^ 2) ^ p₀ := by
            calc |x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ))
                ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2 + (-(s.re + 1) / 2 - (a : ℝ))) := by
                  rw [Real.rpow_add hpos]
                  exact mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hpos.le _)
              _ ≤ (1 + x ^ 2) ^ p₀ := by
                  refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
                  have hbadR : (N : ℝ) + (d : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hbad
                  dsimp only [p₀]; linarith
          have hrot_le : ‖((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR x))‖ ≤ Crot q * cmNorm N f := by
            have hqle : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            exact (hCrot q hf (rot2K (arccotR x))).trans
              (mul_le_mul_of_nonneg_left (cmNorm_mono hqle hf) (hCrot0 q))
          calc |x| ^ d * (1 + x ^ 2) ^ (-(s.re + 1) / 2 - (a : ℝ)) *
                ‖((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR x))‖
              ≤ (1 + x ^ 2) ^ p₀ * (Crot q * cmNorm N f) :=
                mul_le_mul hpow_le hrot_le (norm_nonneg _) (Real.rpow_nonneg hpos.le _)
            _ = Crot q * cmNorm N f * (1 + x ^ 2) ^ p₀ := by ring
        calc _ ≤ (Bibp a d q * (1 + Real.log (1 + x ^ 2))) * (Crot q * cmNorm N f * (1 + x ^ 2) ^ p₀) :=
              mul_le_mul hcoef hwt (norm_nonneg _) (mul_nonneg (hBibp0 a d q) (by linarith))
          _ = Bibp a d q * Crot q * K := by dsimp only [K]; ring
    have hsum_K : (∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          Bibp a d q * Crot q * K) = bound x := by
      dsimp only [bound, M, K]
      simp_rw [← Finset.sum_mul]
      ring
    calc ‖_‖ ≤ ∑ a ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          Bibp a d q * Crot q * K :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hterm a ha d hd q hq)))
      _ = bound x := hsum_K
  have hF'_cont : Continuous (F' s₀) := by
    refine (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun d _ =>
      continuous_finsetSum _ fun q _ => ?_).mul he_cont
    have h1 : Continuous (fun x : ℝ =>
        deriv (ibpCoeff N a d q) s₀ - ibpCoeff N a d q s₀ * ((Real.log (1 + x ^ 2) : ℂ) / 2)) :=
      continuous_const.sub (continuous_const.mul ((Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_pow 2)).log fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')).div_const 2))
    have h2 : Continuous (whit2Term a d q s₀ f) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_whit2Term a d q s₀ hf x).continuousAt
    exact h1.mul h2
  have hd_int : HasDerivAt (fun s => ∫ x : ℝ, F s x) (∫ x : ℝ, F' s₀ x) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
      (F := F) (F' := F') (bound := bound) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        ((continuous_whit2Deriv N s hf).mul he_cont).aestronglyMeasurable
    · exact (integrable_whit2Deriv N hs₀ hf).norm.mono'
        ((continuous_whit2Deriv N s₀ hf).mul he_cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
    · exact hF'_cont.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => fun s hs => hF'_le s hs x
    · exact Filter.Eventually.of_forall fun x => fun s hs => hdiff x s hs
  exact hd_int.differentiableAt.differentiableWithinAt

def whit2CoreInt (s : ℂ) (ξ : ℝ) (f : Ksub 2 → ℂ) : ℂ :=
  whit2CoreN (Nat.floor (max 0 (-s.re)) + 1) s ξ f

theorem whit2CoreInt_eq_N {N : ℕ} {s : ℂ} (hs : -(N : ℝ) < s.re) {ξ : ℝ} (hξ : ξ ≠ 0)
    {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    whit2CoreInt s ξ f = whit2CoreN N s ξ f := by
  unfold whit2CoreInt
  set N₀ : ℕ := Nat.floor (max 0 (-s.re)) + 1
  have hN₀ : -(N₀ : ℝ) < s.re := by
    have h1 : max 0 (-s.re) < (N₀ : ℝ) := by simpa [N₀] using Nat.lt_floor_add_one (max 0 (-s.re))
    have h2 : -s.re ≤ max 0 (-s.re) := le_max_right _ _
    linarith
  rcases le_total N₀ N with hle | hle
  · exact whit2CoreN_eq_of_le hle hN₀ hξ hf
  · exact (whit2CoreN_eq_of_le hle hs hξ hf).symm

theorem whit2CoreInt_eq_integral {s : ℂ} (hs : 0 < s.re) {ξ : ℝ} (hξ : ξ ≠ 0)
    {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    whit2CoreInt s ξ f =
      ∫ x : ℝ, whit2Core s f x * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  rw [whit2CoreInt_eq_N (N := 0) (by simpa using hs) hξ hf]
  simp [whit2CoreN, whit2Deriv_zero]

theorem differentiable_whit2CoreInt {ξ : ℝ} (hξ : ξ ≠ 0) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    Differentiable ℂ (fun s => whit2CoreInt s ξ f) := by
  intro s₀
  set N : ℕ := Nat.floor (max 0 (-s₀.re)) + 2
  have hN : -(N : ℝ) < s₀.re := by
    have h1 : max 0 (-s₀.re) < (Nat.floor (max 0 (-s₀.re)) + 1 : ℝ) := Nat.lt_floor_add_one _
    have h2 : -s₀.re ≤ max 0 (-s₀.re) := le_max_right _ _
    have : (N : ℝ) = (Nat.floor (max 0 (-s₀.re)) + 1 : ℝ) + 1 := by simp only [N]; push_cast; ring
    linarith
  have hopen : IsOpen {s : ℂ | -(N : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableAt ℂ (fun s => whit2CoreN N s ξ f) s₀ :=
    (differentiableOn_whit2CoreN N ξ hf).differentiableAt (hopen.mem_nhds hN)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hN] with s hs
  exact whit2CoreInt_eq_N hs hξ hf

theorem whit2CoreInt_add (s : ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) {f g : Ksub 2 → ℂ}
    (hf : IsSmoothK f) (hg : IsSmoothK g) :
    whit2CoreInt s ξ (fun k => f k + g k) = whit2CoreInt s ξ f + whit2CoreInt s ξ g := by
  have hfg : IsSmoothK (fun k => f k + g k) := by
    have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k => f k + g k)))
        (fun M => Selberg.Automorphic.Arch.ext (flatExt f) M + Selberg.Automorphic.Arch.ext (flatExt g) M)
        (Selberg.Automorphic.Arch.unitSet 2) := by
      intro M hM; have hu : IsUnit (Matrix.of M) := hM
      simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt]
    exact (hf.add hg).congr hflat
  have hfun : (fun z : ℂ => whit2CoreInt z ξ (fun k => f k + g k)) =
      fun z => whit2CoreInt z ξ f + whit2CoreInt z ξ g := by
    refine eq_of_differentiable_of_re_pos (differentiable_whit2CoreInt hξ hfg)
      ((differentiable_whit2CoreInt hξ hf).add (differentiable_whit2CoreInt hξ hg)) ?_
    intro z hz
    rw [whit2CoreInt_eq_integral hz hξ hfg, whit2CoreInt_eq_integral hz hξ hf,
      whit2CoreInt_eq_integral hz hξ hg]
    have he_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖ = 1 := fun x => by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    have he_cont : Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    have hint : ∀ {h : Ksub 2 → ℂ}, IsSmoothK h →
        Integrable (fun x : ℝ => whit2Core z h x * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) := by
      intro h hh
      have h0 : Integrable (fun x : ℝ => whit2Core z h x) :=
        (integrable_whit2Deriv 0 (by simpa using hz) hh).congr (Filter.Eventually.of_forall fun x => whit2Deriv_zero z h x)
      exact h0.norm.mono' (h0.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
    rw [← MeasureTheory.integral_add (hint hf) (hint hg)]
    congr 1; funext x; unfold whit2Core; ring
  exact congrFun hfun s

theorem whit2CoreInt_smul (s : ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) (c : ℂ) {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    whit2CoreInt s ξ (fun k => c * f k) = c * whit2CoreInt s ξ f := by
  have hcf : IsSmoothK (fun k => c * f k) := by
    have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (fun k => c * f k)))
        (fun M => c * Selberg.Automorphic.Arch.ext (flatExt f) M)
        (Selberg.Automorphic.Arch.unitSet 2) := by
      intro M hM; have hu : IsUnit (Matrix.of M) := hM
      simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt]
    exact ((contDiffOn_const (c := c)).mul hf).congr hflat
  have hfun : (fun z : ℂ => whit2CoreInt z ξ (fun k => c * f k)) =
      fun z => c * whit2CoreInt z ξ f := by
    refine eq_of_differentiable_of_re_pos (differentiable_whit2CoreInt hξ hcf)
      ((differentiable_whit2CoreInt hξ hf).const_mul c) ?_
    intro z hz
    rw [whit2CoreInt_eq_integral hz hξ hcf, whit2CoreInt_eq_integral hz hξ hf,
      ← MeasureTheory.integral_const_mul]
    congr 1; funext x; unfold whit2Core; ring
  exact congrFun hfun s

theorem exists_norm_whit2CoreInt_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℂ}, -(N : ℝ) + δ ≤ s.re → ∀ {ξ : ℝ}, ξ ≠ 0 →
      ∀ {f : Ksub 2 → ℂ}, IsSmoothK f →
        ‖whit2CoreInt s ξ f‖ ≤ C * |ξ| ^ (-(N : ℤ)) * (1 + ‖s‖) ^ N * cmNorm N f := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_whit2Deriv_le N
  let I₀ : ℝ := ∫ x : ℝ, (1 + x ^ 2) ^ (-(1 + δ) / 2)
  have hI₀0 : 0 ≤ I₀ := MeasureTheory.integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
  let C : ℝ := ((2 * Real.pi) ^ N)⁻¹ * Cd * I₀
  refine ⟨C, by positivity, fun {s} hs {ξ} hξ {f} hf => ?_⟩
  rw [whit2CoreInt_eq_N (N := N) (by linarith) hξ hf]
  unfold whit2CoreN
  rw [norm_mul, norm_inv, norm_pow]
  have h2pi : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  rw [h2pi, mul_pow, mul_inv]
  have hint : ‖∫ x : ℝ, whit2Deriv N s f x *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖ ≤
      Cd * (1 + ‖s‖) ^ N * cmNorm N f * I₀ := by
    have hdom := (integrable_one_add_sq_rpow (p := -(1 + δ) / 2) (by linarith)).const_mul
      (Cd * (1 + ‖s‖) ^ N * cmNorm N f)
    have hle : ∀ x : ℝ, ‖whit2Deriv N s f x *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖ ≤
        Cd * (1 + ‖s‖) ^ N * cmNorm N f * (1 + x ^ 2) ^ (-(1 + δ) / 2) := by
      intro x
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one]
      refine (hCd s hf x).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hCd0 (pow_nonneg (by positivity) _))
        (cmNorm_nonneg N hf))
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    calc ‖∫ x : ℝ, whit2Deriv N s f x *
            Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖
        ≤ ∫ x : ℝ, ‖whit2Deriv N s f x *
            Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, Cd * (1 + ‖s‖) ^ N * cmNorm N f * (1 + x ^ 2) ^ (-(1 + δ) / 2) :=
          MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hdom (Filter.Eventually.of_forall hle)
      _ = Cd * (1 + ‖s‖) ^ N * cmNorm N f * I₀ := MeasureTheory.integral_const_mul _ _
  have hzpow : (|ξ| ^ N)⁻¹ = |ξ| ^ (-(N : ℤ)) := by rw [_root_.zpow_neg, zpow_natCast]
  calc ((2 * Real.pi) ^ N)⁻¹ * (|ξ| ^ N)⁻¹ * ‖∫ x : ℝ, _‖
      ≤ ((2 * Real.pi) ^ N)⁻¹ * (|ξ| ^ N)⁻¹ * (Cd * (1 + ‖s‖) ^ N * cmNorm N f * I₀) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C * |ξ| ^ (-(N : ℤ)) * (1 + ‖s‖) ^ N * cmNorm N f := by
        rw [hzpow]; dsimp only [C]; ring

def whit2 {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) (ξ : ℝ) (f : IndSpace 2 ε) : ℂ :=
  (-1 : ℂ) ^ (ε 0).toNat * whit2CoreInt (ν 0 - ν 1) ξ f.toFun

theorem whit2_eq_raw {ε : Fin 2 → Bool} {ν : Fin 2 → ℂ} (hs : 0 < (ν 0 - ν 1).re)
    {ξ : ℝ} (hξ : ξ ≠ 0) (f : IndSpace 2 ε) :
    whit2 ν ξ f = whit2Raw ν ξ f.toFun := by
  unfold whit2 whit2Raw
  rw [whit2CoreInt_eq_integral hs hξ f.smooth, ← MeasureTheory.integral_const_mul]
  congr 1; funext x
  rw [indExt_w2_u2 ν f x]; ring

theorem whit2_add {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) (f g : IndSpace 2 ε) :
    whit2 ν ξ (f + g) = whit2 ν ξ f + whit2 ν ξ g := by
  unfold whit2
  have h := whit2CoreInt_add (ν 0 - ν 1) hξ f.smooth g.smooth
  change (-1 : ℂ) ^ (ε 0).toNat * whit2CoreInt (ν 0 - ν 1) ξ (fun k => f.toFun k + g.toFun k) = _
  rw [h, mul_add]

theorem whit2_smul {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) (c : ℂ) (f : IndSpace 2 ε) :
    whit2 ν ξ (c • f) = c * whit2 ν ξ f := by
  unfold whit2
  have h := whit2CoreInt_smul (ν 0 - ν 1) hξ c f.smooth
  change (-1 : ℂ) ^ (ε 0).toNat * whit2CoreInt (ν 0 - ν 1) ξ (fun k => c * f.toFun k) = _
  rw [h]; ring

def hermitePoly (t : ℝ) : ℝ := 3 * (2 - t) ^ 2 - 2 * (2 - t) ^ 3

def hermiteCut (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 1 else if |u| ≤ 2 then hermitePoly |u| else 0

def hermiteCutDeriv (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 0 else if |u| ≤ 2 then
    (if 0 ≤ u then 1 else -1) * (-6 * (2 - |u|) + 6 * (2 - |u|) ^ 2) else 0

theorem hermiteCut_nonneg (u : ℝ) : 0 ≤ hermiteCut u := by
  unfold hermiteCut hermitePoly
  split_ifs with h1 h2
  · exact zero_le_one
  · have hv0 : 0 ≤ 2 - |u| := by linarith
    have hv1 : 2 - |u| ≤ 1 := by linarith
    nlinarith [sq_nonneg (2 - |u|)]
  · exact le_rfl

theorem hermiteCut_le_one (u : ℝ) : hermiteCut u ≤ 1 := by
  unfold hermiteCut hermitePoly
  split_ifs with h1 h2
  · exact le_rfl
  · have hv0 : 0 ≤ 2 - |u| := by linarith
    have hv1 : 2 - |u| ≤ 1 := by linarith
    have hfact : 1 - (3 * (2 - |u|) ^ 2 - 2 * (2 - |u|) ^ 3) =
        (1 - (2 - |u|)) ^ 2 * (1 + 2 * (2 - |u|)) := by ring
    nlinarith [sq_nonneg (1 - (2 - |u|))]
  · exact zero_le_one

theorem abs_hermiteCutDeriv_le (u : ℝ) : |hermiteCutDeriv u| ≤ 3 / 2 := by
  unfold hermiteCutDeriv
  split_ifs with h1 h2 h3
  · norm_num
  · have hv0 : 0 ≤ 2 - |u| := by linarith
    have hv1 : 2 - |u| ≤ 1 := by linarith
    rw [one_mul, abs_le]
    constructor
    · nlinarith [sq_nonneg ((2 - |u|) - 1 / 2)]
    · nlinarith
  · have hv0 : 0 ≤ 2 - |u| := by linarith
    have hv1 : 2 - |u| ≤ 1 := by linarith
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_le]
    constructor
    · nlinarith [sq_nonneg ((2 - |u|) - 1 / 2)]
    · nlinarith
  · norm_num

theorem hermiteCut_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : hermiteCut u = 1 := by
  simp [hermiteCut, hu]

theorem hermiteCut_eq_zero_of_two_le {u : ℝ} (hu : 2 ≤ |u|) : hermiteCut u = 0 := by
  unfold hermiteCut hermitePoly
  split_ifs with h1 h2
  · linarith
  · have : |u| = 2 := le_antisymm h2 hu
    rw [this]; norm_num
  · rfl

theorem hermiteCutDeriv_eq_zero_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : hermiteCutDeriv u = 0 := by
  simp [hermiteCutDeriv, hu]

theorem hermiteCutDeriv_eq_zero_of_two_le {u : ℝ} (hu : 2 ≤ |u|) : hermiteCutDeriv u = 0 := by
  unfold hermiteCutDeriv
  split_ifs with h1 h2 h3
  · rfl
  · have : |u| = 2 := le_antisymm h2 hu; rw [this]; norm_num
  · have : |u| = 2 := le_antisymm h2 hu; rw [this]; norm_num
  · rfl

theorem hasDerivAt_hermiteCut (u : ℝ) : HasDerivAt hermiteCut (hermiteCutDeriv u) u := by
  have hpoly_pos : ∀ x : ℝ, HasDerivAt (fun y => hermitePoly y) (-6 * (2 - x) + 6 * (2 - x) ^ 2) x := by
    intro x
    unfold hermitePoly
    have h1 : HasDerivAt (fun y : ℝ => 2 - y) (-1) x := by
      have h := (hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id x)
      simpa using h
    have h2 := ((h1.fun_pow 2).const_mul 3).fun_sub ((h1.fun_pow 3).const_mul 2)
    refine h2.congr_deriv ?_; ring
  have hpoly_neg : ∀ x : ℝ, HasDerivAt (fun y => hermitePoly (-y)) (-(-6 * (2 + x) + 6 * (2 + x) ^ 2)) x := by
    intro x
    have h1 := (hpoly_pos (-x)).comp x (hasDerivAt_neg x)
    refine h1.congr_deriv ?_; ring
  have heq_pos : ∀ y ∈ Set.Icc (1 : ℝ) 2, hermiteCut y = hermitePoly y := by
    intro y hy
    have habs : |y| = y := abs_of_nonneg (by linarith [hy.1])
    unfold hermiteCut
    split_ifs with h1 h2
    · have : y = 1 := le_antisymm (by rwa [habs] at h1) hy.1
      subst this; unfold hermitePoly; norm_num
    · rw [habs]
    · exfalso; exact h2 (by rw [habs]; exact hy.2)
  have heq_neg : ∀ y ∈ Set.Icc (-2 : ℝ) (-1), hermiteCut y = hermitePoly (-y) := by
    intro y hy
    have habs : |y| = -y := abs_of_nonpos (by linarith [hy.2])
    unfold hermiteCut
    split_ifs with h1 h2
    · have : y = -1 := le_antisymm hy.2 (by linarith [habs ▸ h1])
      subst this; unfold hermitePoly; norm_num
    · rw [habs]
    · exfalso; apply h2; rw [habs]; linarith [hy.1]
  have heq_mid : ∀ y ∈ Set.Icc (-1 : ℝ) 1, hermiteCut y = 1 := fun y hy =>
    hermiteCut_eq_one_of_abs_le (abs_le.mpr hy)
  have heq_hi : ∀ y ∈ Set.Ici (2 : ℝ), hermiteCut y = 0 := fun y hy =>
    hermiteCut_eq_zero_of_two_le (by rwa [abs_of_nonneg (by linarith [Set.mem_Ici.mp hy])])
  have heq_lo : ∀ y ∈ Set.Iic (-2 : ℝ), hermiteCut y = 0 := fun y hy =>
    hermiteCut_eq_zero_of_two_le (by rw [abs_of_nonpos (by linarith [Set.mem_Iic.mp hy])]; linarith [Set.mem_Iic.mp hy])
  by_cases hlt1 : |u| < 1
  · have hnhd : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds (by linarith [(abs_lt.mp hlt1).1]) (abs_lt.mp hlt1).2
    rw [hermiteCutDeriv_eq_zero_of_abs_le hlt1.le]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd heq_mid)
  · by_cases hgt2 : 2 < |u|
    · rw [hermiteCutDeriv_eq_zero_of_two_le hgt2.le]
      rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; subst h; norm_num at hgt2) with hu | hu
      · have hu' : u < -2 := by rw [abs_of_neg hu] at hgt2; linarith
        have hnhd : Set.Iic (-2 : ℝ) ∈ 𝓝 u := Iic_mem_nhds hu'
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd heq_lo)
      · have hu' : 2 < u := by rw [abs_of_pos hu] at hgt2; linarith
        have hnhd : Set.Ici (2 : ℝ) ∈ 𝓝 u := Ici_mem_nhds hu'
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd heq_hi)
    · by_cases hu1 : u = 1
      · subst hu1
        rw [hermiteCutDeriv_eq_zero_of_abs_le (by norm_num)]
        have hL : HasDerivWithinAt hermiteCut 0 (Set.Iic 1) 1 := by
          have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝[Set.Iic 1] (1 : ℝ) :=
            nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 1)) |> fun h =>
              Filter.inter_mem h self_mem_nhdsWithin
          exact (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem hmem heq_mid) (by norm_num [hermiteCut])
        have hR : HasDerivWithinAt hermiteCut 0 (Set.Ici 1) 1 := by
          have hmem : Set.Icc (1 : ℝ) 2 ∈ 𝓝[Set.Ici 1] (1 : ℝ) :=
            Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
          have hp := (hpoly_pos 1).hasDerivWithinAt (s := Set.Ici 1)
          have hval : -6 * (2 - (1 : ℝ)) + 6 * (2 - 1) ^ 2 = 0 := by norm_num
          rw [hval] at hp
          exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem hmem heq_pos) (by norm_num [hermiteCut, hermitePoly])
        exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR)
      · by_cases hum1 : u = -1
        · subst hum1
          rw [hermiteCutDeriv_eq_zero_of_abs_le (by norm_num)]
          have hR : HasDerivWithinAt hermiteCut 0 (Set.Ici (-1)) (-1) := by
            have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝[Set.Ici (-1)] (-1 : ℝ) :=
              Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
            exact (hasDerivAt_const (-1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
              (Filter.eventually_of_mem hmem heq_mid) (by norm_num [hermiteCut])
          have hL : HasDerivWithinAt hermiteCut 0 (Set.Iic (-1)) (-1) := by
            have hmem : Set.Icc (-2 : ℝ) (-1) ∈ 𝓝[Set.Iic (-1)] (-1 : ℝ) :=
              Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (-2 : ℝ) < -1))) self_mem_nhdsWithin
            have hp := (hpoly_neg (-1)).hasDerivWithinAt (s := Set.Iic (-1))
            have hval : -(-6 * (2 + (-1 : ℝ)) + 6 * (2 + (-1)) ^ 2) = 0 := by norm_num
            rw [hval] at hp
            exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem hmem heq_neg) (by norm_num [hermiteCut, hermitePoly])
          exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := (-1 : ℝ))]; exact hL.union hR)
        · by_cases hu2 : u = 2
          · subst hu2
            rw [hermiteCutDeriv_eq_zero_of_two_le (by norm_num)]
            have hL : HasDerivWithinAt hermiteCut 0 (Set.Iic 2) 2 := by
              have hmem : Set.Icc (1 : ℝ) 2 ∈ 𝓝[Set.Iic 2] (2 : ℝ) :=
                Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (1 : ℝ) < 2))) self_mem_nhdsWithin
              have hp := (hpoly_pos 2).hasDerivWithinAt (s := Set.Iic 2)
              have hval : -6 * (2 - (2 : ℝ)) + 6 * (2 - 2) ^ 2 = 0 := by norm_num
              rw [hval] at hp
              exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem hmem heq_pos) (by norm_num [hermiteCut, hermitePoly])
            have hR : HasDerivWithinAt hermiteCut 0 (Set.Ici 2) 2 :=
              (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
                (Filter.eventually_of_mem self_mem_nhdsWithin heq_hi) (by norm_num [hermiteCut, hermitePoly])
            exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := (2 : ℝ))]; exact hL.union hR)
          · by_cases hum2 : u = -2
            · subst hum2
              rw [hermiteCutDeriv_eq_zero_of_two_le (by norm_num)]
              have hL : HasDerivWithinAt hermiteCut 0 (Set.Iic (-2)) (-2) :=
                (hasDerivAt_const (-2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
                  (Filter.eventually_of_mem self_mem_nhdsWithin heq_lo) (by norm_num [hermiteCut, hermitePoly])
              have hR : HasDerivWithinAt hermiteCut 0 (Set.Ici (-2)) (-2) := by
                have hmem : Set.Icc (-2 : ℝ) (-1) ∈ 𝓝[Set.Ici (-2)] (-2 : ℝ) :=
                  Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (-2 : ℝ) < -1)))
                have hp := (hpoly_neg (-2)).hasDerivWithinAt (s := Set.Ici (-2))
                have hval : -(-6 * (2 + (-2 : ℝ)) + 6 * (2 + (-2)) ^ 2) = 0 := by norm_num
                rw [hval] at hp
                exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem hmem heq_neg) (by norm_num [hermiteCut, hermitePoly])
              exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := (-2 : ℝ))]; exact hL.union hR)
            · push Not at hlt1 hgt2
              rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; subst h; norm_num at hlt1) with hu | hu
              · have hu1' : -2 < u ∧ u < -1 := by
                  rw [abs_of_neg hu] at hlt1 hgt2
                  exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm hum2), lt_of_le_of_ne (by linarith) hum1⟩
                have hnhd : Set.Icc (-2 : ℝ) (-1) ∈ 𝓝 u := Icc_mem_nhds hu1'.1 hu1'.2
                have hdval : hermiteCutDeriv u = -(-6 * (2 + u) + 6 * (2 + u) ^ 2) := by
                  have habs : |u| = -u := abs_of_neg hu
                  have ha1 : ¬(|u| ≤ 1) := not_le.mpr (by rw [habs]; linarith [hu1'.2])
                  have ha2 : |u| ≤ 2 := by rw [habs]; linarith [hu1'.1]
                  have ha3 : ¬(0 ≤ u) := not_le.mpr hu
                  simp only [hermiteCutDeriv, ha1, ha2, ha3, ↓reduceIte]; rw [habs]; ring
                rw [hdval]
                exact (hpoly_neg u).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd heq_neg)
              · have hu1' : 1 < u ∧ u < 2 := by
                  rw [abs_of_pos hu] at hlt1 hgt2
                  exact ⟨lt_of_le_of_ne hlt1 (Ne.symm hu1), lt_of_le_of_ne hgt2 hu2⟩
                have hnhd : Set.Icc (1 : ℝ) 2 ∈ 𝓝 u := Icc_mem_nhds hu1'.1 hu1'.2
                have hdval : hermiteCutDeriv u = -6 * (2 - u) + 6 * (2 - u) ^ 2 := by
                  have habs : |u| = u := abs_of_pos hu
                  have ha1 : ¬(|u| ≤ 1) := not_le.mpr (by rw [habs]; linarith [hu1'.1])
                  have ha2 : |u| ≤ 2 := by rw [habs]; linarith [hu1'.2]
                  have ha3 : 0 ≤ u := hu.le
                  simp only [hermiteCutDeriv, ha1, ha2, ha3, ↓reduceIte]; rw [habs]; ring
                rw [hdval]
                exact (hpoly_pos u).congr_of_eventuallyEq (Filter.eventually_of_mem hnhd heq_pos)

theorem continuous_hermiteCutDeriv : Continuous hermiteCutDeriv := by
  have hc1 : ContinuousOn hermiteCutDeriv (Set.Iic (-2 : ℝ)) :=
    continuousOn_const.congr fun y hy =>
      hermiteCutDeriv_eq_zero_of_two_le (by rw [abs_of_nonpos (by linarith [Set.mem_Iic.mp hy])]; linarith [Set.mem_Iic.mp hy])
  have hc2 : ContinuousOn hermiteCutDeriv (Set.Icc (-2 : ℝ) (-1)) := by
    refine (show ContinuousOn (fun u : ℝ => -(-6 * (2 + u) + 6 * (2 + u) ^ 2)) (Set.Icc (-2) (-1)) by fun_prop).congr fun y hy => ?_
    unfold hermiteCutDeriv
    have habs : |y| = -y := abs_of_nonpos (by linarith [hy.2])
    split_ifs with ha hb hc
    · have : y = -1 := le_antisymm hy.2 (by linarith [habs ▸ ha]); subst this; norm_num
    · linarith [hy.2]
    · rw [habs]; ring
    · exfalso; exact hb (by rw [habs]; linarith [hy.1])
  have hc3 : ContinuousOn hermiteCutDeriv (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.congr fun y hy => hermiteCutDeriv_eq_zero_of_abs_le (abs_le.mpr hy)
  have hc4 : ContinuousOn hermiteCutDeriv (Set.Icc (1 : ℝ) 2) := by
    refine (show ContinuousOn (fun u : ℝ => -6 * (2 - u) + 6 * (2 - u) ^ 2) (Set.Icc 1 2) by fun_prop).congr fun y hy => ?_
    unfold hermiteCutDeriv
    have habs : |y| = y := abs_of_nonneg (by linarith [hy.1])
    split_ifs with ha hb hc
    · have : y = 1 := le_antisymm (by rwa [habs] at ha) hy.1; subst this; norm_num
    · rw [habs]; ring
    · linarith [hy.1]
    · exfalso; exact hb (by rw [habs]; exact hy.2)
  have hc5 : ContinuousOn hermiteCutDeriv (Set.Ici (2 : ℝ)) :=
    continuousOn_const.congr fun y hy =>
      hermiteCutDeriv_eq_zero_of_two_le (by rw [abs_of_nonneg (by linarith [Set.mem_Ici.mp hy])]; exact hy)
  have hu12 : ContinuousOn hermiteCutDeriv (Set.Iic (-2) ∪ Set.Icc (-2) (-1)) :=
    hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
  have hu123 : ContinuousOn hermiteCutDeriv ((Set.Iic (-2) ∪ Set.Icc (-2) (-1)) ∪ Set.Icc (-1) 1) :=
    hu12.union_of_isClosed hc3 (isClosed_Iic.union isClosed_Icc) isClosed_Icc
  have hu45 : ContinuousOn hermiteCutDeriv (Set.Icc 1 2 ∪ Set.Ici 2) :=
    hc4.union_of_isClosed hc5 isClosed_Icc isClosed_Ici
  have hall : ContinuousOn hermiteCutDeriv (((Set.Iic (-2) ∪ Set.Icc (-2) (-1)) ∪ Set.Icc (-1) 1) ∪ (Set.Icc 1 2 ∪ Set.Ici 2)) :=
    hu123.union_of_isClosed hu45 ((isClosed_Iic.union isClosed_Icc).union isClosed_Icc) (isClosed_Icc.union isClosed_Ici)
  have huniv : (((Set.Iic (-2 : ℝ) ∪ Set.Icc (-2) (-1)) ∪ Set.Icc (-1) 1) ∪ (Set.Icc 1 2 ∪ Set.Ici 2)) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h1 : x ≤ -2
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : x ≤ -1
      · exact Or.inl (Or.inl (Or.inr ⟨by linarith, h2⟩))
      · by_cases h3 : x ≤ 1
        · exact Or.inl (Or.inr ⟨by linarith, h3⟩)
        · by_cases h4 : x ≤ 2
          · exact Or.inr (Or.inl ⟨by linarith, h4⟩)
          · exact Or.inr (Or.inr (by linarith))
  rw [huniv] at hall
  exact continuousOn_univ.mp hall

theorem whit2CoreInt_cutoff_ibp {s : ℂ} (hs : -1 < s.re) {ξ : ℝ} (hξ : 0 < ξ)
    {f : Ksub 2 → ℂ} (hf : IsSmoothK f) :
    whit2CoreInt s ξ f =
      (∫ x : ℝ, (hermiteCut (ξ * x) : ℂ) * whit2Core s f x *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) +
      (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ *
        ∫ x : ℝ, ((-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x +
          ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 s f x) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    simp only [e, Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  have hχ_cont : Continuous (fun x : ℝ => (hermiteCut (ξ * x) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_hermiteCut u).continuousAt).comp
      (continuous_const.mul continuous_id))
  have hχ'_cont : Continuous (fun x : ℝ => (hermiteCutDeriv (ξ * x) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_hermiteCutDeriv.comp (continuous_const.mul continuous_id))
  have hL : DifferentiableOn ℂ (fun z => whit2CoreInt z ξ f) {z : ℂ | -1 < z.re} :=
    (differentiable_whit2CoreInt hξ.ne' hf).differentiableOn
  let G1 : ℂ → ℂ := fun z => ∫ x : ℝ, (hermiteCut (ξ * x) : ℂ) * whit2Core z f x * e x
  let G2 : ℂ → ℂ := fun z => ∫ x : ℝ, (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core z f x * e x
  let G3 : ℂ → ℂ := fun z => ∫ x : ℝ, ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 z f x * e x
  have hG1_diff : DifferentiableOn ℂ G1 {z : ℂ | -1 < z.re} := by
    intro z₀ _
    let F : ℂ → ℝ → ℂ := fun z x => (hermiteCut (ξ * x) : ℂ) * whit2Core z f x * e x
    let F' : ℂ → ℝ → ℂ := fun z x =>
      (hermiteCut (ξ * x) : ℂ) * (-((Real.log (1 + x ^ 2) : ℂ) / 2) * whit2Core z f x) * e x
    let R : ℝ := 2 / ξ
    have hR : 0 < R := by positivity
    let B : ℝ := (1 + R ^ 2) ^ (|z₀.re| + 2) * Real.log (1 + R ^ 2) * cmNorm 0 f
    let bound : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => B)
    have hbound_int : Integrable bound :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hsupp : ∀ z : ℂ, ∀ x : ℝ, x ∉ Set.Icc (-R) R → F z x = 0 ∧ F' z x = 0 := by
      intro z x hx
      have habs : 2 ≤ |ξ * x| := by
        rw [abs_mul, abs_of_pos hξ]
        have : R < |x| := by
          by_contra h; push Not at h; exact hx (abs_le.mp h)
        calc 2 = ξ * R := by dsimp only [R]; field_simp [hξ.ne']
          _ ≤ ξ * |x| := mul_le_mul_of_nonneg_left this.le hξ.le
      simp [F, F', hermiteCut_eq_zero_of_two_le habs]
    have hF_int : Integrable (F z₀) := by
      have hcont : Continuous (F z₀) := by
        have h0 : Continuous (whit2Core z₀ f) := by
          convert continuous_whit2Deriv 0 z₀ hf; funext x; exact (whit2Deriv_zero z₀ f x).symm
        exact (hχ_cont.mul h0).mul he_cont
      have hbd0 : Integrable ((Set.Icc (-R) R).indicator (fun _ => (1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f)) :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      refine hbd0.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, he_norm, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hermiteCut_nonneg _)]
        have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
        have hw : ‖whit2Core z₀ f x‖ ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f := by
          rw [whit2Core, norm_mul, Complex.norm_exp]
          have hre : (-((z₀ + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
              (-(z₀.re + 1) / 2) * Real.log (1 + x ^ 2) := by
            simp [Complex.mul_re, Complex.div_ofNat_re]; ring
          rw [hre, mul_comm (-(z₀.re + 1) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
          have hp1 : (1 + x ^ 2) ^ (-(z₀.re + 1) / 2) ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) := by
            calc (1 + x ^ 2) ^ (-(z₀.re + 1) / 2)
                ≤ (1 + x ^ 2) ^ (|z₀.re| + 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [neg_le_abs z₀.re, abs_nonneg z₀.re])
              _ ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) :=
                  Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          exact mul_le_mul hp1 (norm_apply_le_cmNorm 0 hf _) (norm_nonneg _) (by positivity)
        calc hermiteCut (ξ * x) * ‖whit2Core z₀ f x‖
            ≤ 1 * ((1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f) :=
              mul_le_mul (hermiteCut_le_one _) hw (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · rw [Set.indicator_of_notMem hx, (hsupp z₀ x hx).1, norm_zero]
    have hF'_cont : Continuous (F' z₀) := by
      have h0 : Continuous (whit2Core z₀ f) := by
        convert continuous_whit2Deriv 0 z₀ hf; funext x; exact (whit2Deriv_zero z₀ f x).symm
      have hlogc : Continuous (fun x : ℝ => -((Real.log (1 + x ^ 2) : ℂ) / 2)) :=
        ((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_pow 2)).log
          fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')).div_const 2).neg
      exact (hχ_cont.mul (hlogc.mul h0)).mul he_cont
    have hd : HasDerivAt G1 (∫ x : ℝ, F' z₀ x) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        (F := F) (F' := F') (bound := bound) ?_ hF_int hF'_cont.aestronglyMeasurable ?_ hbound_int ?_).2
      · exact Filter.Eventually.of_forall fun z => by
          have h0 : Continuous (whit2Core z f) := by
            convert continuous_whit2Deriv 0 z hf; funext x; exact (whit2Deriv_zero z f x).symm
          exact ((hχ_cont.mul h0).mul he_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x z hz => ?_
        by_cases hx : x ∈ Set.Icc (-R) R
        · rw [show bound x = B from Set.indicator_of_mem hx _]
          simp only [F', norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hermiteCut_nonneg _), norm_neg, norm_div, Complex.norm_ofNat]
          have hlog0 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
          rw [abs_of_nonneg hlog0]
          have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
          have hzre : |z.re| ≤ |z₀.re| + 1 := by
            rw [Metric.mem_ball, dist_eq_norm] at hz
            have h1 := (Complex.abs_re_le_norm (z - z₀)).trans hz.le
            rw [Complex.sub_re] at h1
            linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
          have hw : ‖whit2Core z f x‖ ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f := by
            rw [whit2Core, norm_mul, Complex.norm_exp]
            have hre : (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
                (-(z.re + 1) / 2) * Real.log (1 + x ^ 2) := by
              simp [Complex.mul_re, Complex.div_ofNat_re]; ring
            rw [hre, mul_comm (-(z.re + 1) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
            have hp1 : (1 + x ^ 2) ^ (-(z.re + 1) / 2) ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) := by
              calc (1 + x ^ 2) ^ (-(z.re + 1) / 2)
                  ≤ (1 + x ^ 2) ^ (|z₀.re| + 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [neg_le_abs z.re, hzre, abs_nonneg z₀.re])
                _ ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) :=
                    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
            exact mul_le_mul hp1 (norm_apply_le_cmNorm 0 hf _) (norm_nonneg _) (by positivity)
          have hln_le : Real.log (1 + x ^ 2) / 2 ≤ Real.log (1 + R ^ 2) := by
            have h1 : Real.log (1 + x ^ 2) ≤ Real.log (1 + R ^ 2) :=
              Real.log_le_log (by positivity) (by linarith)
            linarith
          calc hermiteCut (ξ * x) * (Real.log (1 + x ^ 2) / 2 * ‖whit2Core z f x‖)
              ≤ 1 * (Real.log (1 + R ^ 2) * ((1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f)) :=
                mul_le_mul (hermiteCut_le_one _)
                  (mul_le_mul hln_le hw (norm_nonneg _) (Real.log_nonneg (by nlinarith)))
                  (by positivity) zero_le_one
            _ = B := by dsimp only [B]; ring
        · rw [show bound x = 0 from Set.indicator_of_notMem hx _, (hsupp z x hx).2, norm_zero]
      · refine Filter.Eventually.of_forall fun x z _ => ?_
        have hexp : HasDerivAt (fun w : ℂ => whit2Core w f x)
            (-((Real.log (1 + x ^ 2) : ℂ) / 2) * whit2Core z f x) z := by
          unfold whit2Core
          have hlin : HasDerivAt (fun w : ℂ => -((w + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))
              (-((Real.log (1 + x ^ 2) : ℂ) / 2)) z := by
            have := (((hasDerivAt_id z).add_const (1 : ℂ)).div_const 2).neg.mul_const (Real.log (1 + x ^ 2) : ℂ)
            refine this.congr_deriv ?_; ring
          simpa [mul_comm, mul_assoc] using (hlin.cexp).mul_const (f (rot2K (arccotR x)))
        exact (hexp.const_mul (hermiteCut (ξ * x) : ℂ)).mul_const (e x)
    exact hd.differentiableAt.differentiableWithinAt
  have hG2_diff : DifferentiableOn ℂ G2 {z : ℂ | -1 < z.re} := by
    intro z₀ _
    let F : ℂ → ℝ → ℂ := fun z x => (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core z f x * e x
    let F' : ℂ → ℝ → ℂ := fun z x =>
      (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * (-((Real.log (1 + x ^ 2) : ℂ) / 2) * whit2Core z f x) * e x
    let R : ℝ := 2 / ξ
    have hR : 0 < R := by positivity
    let B : ℝ := (3 / 2 * ξ) * (1 + R ^ 2) ^ (|z₀.re| + 2) * Real.log (1 + R ^ 2) * cmNorm 0 f
    let bound : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => B)
    have hbound_int : Integrable bound := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hsupp : ∀ z : ℂ, ∀ x : ℝ, x ∉ Set.Icc (-R) R → F z x = 0 ∧ F' z x = 0 := by
      intro z x hx
      have habs : 2 ≤ |ξ * x| := by
        rw [abs_mul, abs_of_pos hξ]
        have : R < |x| := by by_contra h; push Not at h; exact hx (abs_le.mp h)
        calc 2 = ξ * R := by dsimp only [R]; field_simp [hξ.ne']
          _ ≤ ξ * |x| := mul_le_mul_of_nonneg_left this.le hξ.le
      simp [F, F', hermiteCutDeriv_eq_zero_of_two_le habs]
    have hcoef_bd : ∀ x : ℝ, ‖-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)‖ ≤ 3 / 2 * ξ := fun x => by
      rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hξ]
      linarith [mul_le_mul_of_nonneg_left (abs_hermiteCutDeriv_le (ξ * x)) hξ.le]
    have hF_int : Integrable (F z₀) := by
      have h0 : Continuous (whit2Core z₀ f) := by
        convert continuous_whit2Deriv 0 z₀ hf; funext x; exact (whit2Deriv_zero z₀ f x).symm
      have hcont : Continuous (F z₀) := ((continuous_const.mul hχ'_cont).mul h0).mul he_cont
      have hbd0 : Integrable ((Set.Icc (-R) R).indicator (fun _ => (3 / 2 * ξ) * (1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f)) :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      refine hbd0.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, he_norm, mul_one]
        have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
        have hw : ‖whit2Core z₀ f x‖ ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f := by
          rw [whit2Core, norm_mul, Complex.norm_exp]
          have hre : (-((z₀ + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
              (-(z₀.re + 1) / 2) * Real.log (1 + x ^ 2) := by
            simp [Complex.mul_re, Complex.div_ofNat_re]; ring
          rw [hre, mul_comm (-(z₀.re + 1) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
          have hp1 : (1 + x ^ 2) ^ (-(z₀.re + 1) / 2) ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) :=
            (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [neg_le_abs z₀.re, abs_nonneg z₀.re])).trans
              (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
          exact mul_le_mul hp1 (norm_apply_le_cmNorm 0 hf _) (norm_nonneg _) (by positivity)
        calc ‖-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)‖ * ‖whit2Core z₀ f x‖
            ≤ (3 / 2 * ξ) * ((1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f) :=
              mul_le_mul (hcoef_bd x) hw (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hx, (hsupp z₀ x hx).1, norm_zero]
    have hF'_cont : Continuous (F' z₀) := by
      have h0 : Continuous (whit2Core z₀ f) := by
        convert continuous_whit2Deriv 0 z₀ hf; funext x; exact (whit2Deriv_zero z₀ f x).symm
      have hlogc : Continuous (fun x : ℝ => -((Real.log (1 + x ^ 2) : ℂ) / 2)) :=
        ((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_pow 2)).log
          fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')).div_const 2).neg
      exact ((continuous_const.mul hχ'_cont).mul (hlogc.mul h0)).mul he_cont
    have hd : HasDerivAt G2 (∫ x : ℝ, F' z₀ x) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        (F := F) (F' := F') (bound := bound) ?_ hF_int hF'_cont.aestronglyMeasurable ?_ hbound_int ?_).2
      · exact Filter.Eventually.of_forall fun z => by
          have h0 : Continuous (whit2Core z f) := by
            convert continuous_whit2Deriv 0 z hf; funext x; exact (whit2Deriv_zero z f x).symm
          exact (((continuous_const.mul hχ'_cont).mul h0).mul he_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x z hz => ?_
        by_cases hx : x ∈ Set.Icc (-R) R
        · rw [show bound x = B from Set.indicator_of_mem hx _]
          simp only [F', norm_mul, he_norm, mul_one, norm_neg, norm_div, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs]
          have hlog0 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
          rw [abs_of_nonneg hlog0]
          have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
          have hzre : |z.re| ≤ |z₀.re| + 1 := by
            rw [Metric.mem_ball, dist_eq_norm] at hz
            have h1 := (Complex.abs_re_le_norm (z - z₀)).trans hz.le
            rw [Complex.sub_re] at h1
            linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
          have hw : ‖whit2Core z f x‖ ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f := by
            rw [whit2Core, norm_mul, Complex.norm_exp]
            have hre : (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
                (-(z.re + 1) / 2) * Real.log (1 + x ^ 2) := by
              simp [Complex.mul_re, Complex.div_ofNat_re]; ring
            rw [hre, mul_comm (-(z.re + 1) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
            have hp1 : (1 + x ^ 2) ^ (-(z.re + 1) / 2) ≤ (1 + R ^ 2) ^ (|z₀.re| + 2) :=
              (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [neg_le_abs z.re, hzre, abs_nonneg z₀.re])).trans
                (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
            exact mul_le_mul hp1 (norm_apply_le_cmNorm 0 hf _) (norm_nonneg _) (by positivity)
          have hln_le : Real.log (1 + x ^ 2) / 2 ≤ Real.log (1 + R ^ 2) := by
            linarith [Real.log_le_log (by positivity : (0 : ℝ) < 1 + x ^ 2) (by linarith : 1 + x ^ 2 ≤ 1 + R ^ 2)]
          have hc1 : |ξ| * |hermiteCutDeriv (ξ * x)| ≤ 3 / 2 * ξ := by
            rw [abs_of_pos hξ]; linarith [mul_le_mul_of_nonneg_left (abs_hermiteCutDeriv_le (ξ * x)) hξ.le]
          calc |ξ| * |hermiteCutDeriv (ξ * x)| * (Real.log (1 + x ^ 2) / 2 * ‖whit2Core z f x‖)
              ≤ (3 / 2 * ξ) * (Real.log (1 + R ^ 2) * ((1 + R ^ 2) ^ (|z₀.re| + 2) * cmNorm 0 f)) :=
                mul_le_mul hc1
                  (mul_le_mul hln_le hw (norm_nonneg _) (Real.log_nonneg (by nlinarith)))
                  (by positivity) (by positivity)
            _ = B := by dsimp only [B]; ring
        · rw [show bound x = 0 from Set.indicator_of_notMem hx _, (hsupp z x hx).2, norm_zero]
      · refine Filter.Eventually.of_forall fun x z _ => ?_
        have hexp : HasDerivAt (fun w : ℂ => whit2Core w f x)
            (-((Real.log (1 + x ^ 2) : ℂ) / 2) * whit2Core z f x) z := by
          unfold whit2Core
          have hlin : HasDerivAt (fun w : ℂ => -((w + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))
              (-((Real.log (1 + x ^ 2) : ℂ) / 2)) z := by
            have := (((hasDerivAt_id z).add_const (1 : ℂ)).div_const 2).neg.mul_const (Real.log (1 + x ^ 2) : ℂ)
            refine this.congr_deriv ?_; ring
          simpa [mul_comm, mul_assoc] using (hlin.cexp).mul_const (f (rot2K (arccotR x)))
        exact (hexp.const_mul (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ))).mul_const (e x)
    exact hd.differentiableAt.differentiableWithinAt
  have hG3_diff : DifferentiableOn ℂ G3 {z : ℂ | -1 < z.re} := by
    have hsplit : ∀ z ∈ {z : ℂ | -1 < z.re},
        G3 z = (2 * Real.pi * Complex.I * (ξ : ℂ)) * whit2CoreN 1 z ξ f -
          ∫ x : ℝ, (hermiteCut (ξ * x) : ℂ) * whit2Deriv 1 z f x * e x := by
      intro z hz
      have h1 : Integrable (fun x : ℝ => whit2Deriv 1 z f x * e x) :=
        (integrable_whit2Deriv 1 (by simpa using hz) hf).norm.mono'
          ((continuous_whit2Deriv 1 z hf).mul he_cont).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
      have h2 : Integrable (fun x : ℝ => (hermiteCut (ξ * x) : ℂ) * whit2Deriv 1 z f x * e x) :=
        h1.norm.mono' ((hχ_cont.mul (continuous_whit2Deriv 1 z hf)).mul he_cont).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hermiteCut_nonneg _)]
            calc hermiteCut (ξ * x) * ‖whit2Deriv 1 z f x‖ * ‖e x‖
                ≤ 1 * ‖whit2Deriv 1 z f x‖ * ‖e x‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hermiteCut_le_one _) (norm_nonneg _)) (norm_nonneg _)
              _ = ‖whit2Deriv 1 z f x‖ * ‖e x‖ := by ring)
      have hα : (2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ.ne']
      have hcore : (2 * Real.pi * Complex.I * (ξ : ℂ)) * whit2CoreN 1 z ξ f =
          ∫ x : ℝ, whit2Deriv 1 z f x * e x := by
        unfold whit2CoreN; simp only [pow_one]; rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
      rw [hcore, ← MeasureTheory.integral_sub h1 h2]
      dsimp only [G3]
      congr 1; funext x; push_cast; ring
    have hG3a : DifferentiableOn ℂ (fun z => (2 * Real.pi * Complex.I * (ξ : ℂ)) * whit2CoreN 1 z ξ f)
        {z : ℂ | -1 < z.re} := by
      have h := (differentiableOn_whit2CoreN 1 ξ hf).const_mul (2 * Real.pi * Complex.I * (ξ : ℂ))
      simpa using h
    have hG3b : DifferentiableOn ℂ (fun z => ∫ x : ℝ, (hermiteCut (ξ * x) : ℂ) * whit2Deriv 1 z f x * e x)
        {z : ℂ | -1 < z.re} := by
      intro z₀ _
      let F : ℂ → ℝ → ℂ := fun z x => (hermiteCut (ξ * x) : ℂ) * whit2Deriv 1 z f x * e x
      let F' : ℂ → ℝ → ℂ := fun z x =>
        (hermiteCut (ξ * x) : ℂ) *
          (∑ a ∈ Finset.range 2, ∑ d ∈ Finset.range 2, ∑ q ∈ Finset.range 2,
            (deriv (ibpCoeff 1 a d q) z - ibpCoeff 1 a d q z * ((Real.log (1 + x ^ 2) : ℂ) / 2)) *
              whit2Term a d q z f x) * e x
      let R : ℝ := 2 / ξ
      have hR : 0 < R := by positivity
      have hF'_cont : Continuous (fun p : ℂ × ℝ => F' p.1 p.2) := by
        refine ((hχ_cont.comp continuous_snd).mul ?_).mul (he_cont.comp continuous_snd)
        refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun d _ => continuous_finsetSum _ fun q _ => ?_
        have h1 : Continuous (fun p : ℂ × ℝ =>
            deriv (ibpCoeff 1 a d q) p.1 - ibpCoeff 1 a d q p.1 * ((Real.log (1 + p.2 ^ 2) : ℂ) / 2)) :=
          ((((differentiable_ibpCoeff 1 a d q).contDiff (n := ∞)).continuous_deriv (by simp)).comp continuous_fst).sub
            (((differentiable_ibpCoeff 1 a d q).continuous.comp continuous_fst).mul
              ((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_snd.pow 2)).log
                fun p => (by positivity : (0 : ℝ) < 1 + p.2 ^ 2).ne')).div_const 2))
        have h2 : Continuous (fun p : ℂ × ℝ => whit2Term a d q p.1 f p.2) := by
          unfold whit2Term
          have hc1 : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) ^ d) := (Complex.continuous_ofReal.comp continuous_snd).pow d
          have hc2 : Continuous (fun p : ℂ × ℝ => Complex.exp (-((p.1 + 1) / 2 + (a : ℂ)) * (Real.log (1 + p.2 ^ 2) : ℂ))) :=
            Complex.continuous_exp.comp
              ((((continuous_fst.add continuous_const).div_const 2).add continuous_const).neg.mul
                (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_snd.pow 2)).log
                  fun p => (by positivity : (0 : ℝ) < 1 + p.2 ^ 2).ne')))
          have hc3 : Continuous (fun p : ℂ × ℝ => ((leftRotK (0 : Fin 1))^[q] f) (rot2K (arccotR p.2))) := by
            have hr := (contDiff_rotCurve (0 : Fin 1) (isSmoothK_leftRotK_iter (0 : Fin 1) q hf) 1).continuous
            have heq : (fun θ => ((leftRotK (0 : Fin 1))^[q] f) (emb2K (0 : Fin 1) (rot2K θ) * 1)) =
                fun θ => ((leftRotK (0 : Fin 1))^[q] f) (rot2K θ) := by
              funext θ; rw [emb2K_zero_two, mul_one]
            rw [heq] at hr
            exact hr.comp ((continuous_const.sub Real.continuous_arctan).comp continuous_snd)
          exact (hc1.mul hc2).mul hc3
        exact h1.mul h2
      obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hF'_cont.continuousOn
      let bound : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => max B 0)
      have hbound_int : Integrable bound := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      have hsupp : ∀ z : ℂ, ∀ x : ℝ, x ∉ Set.Icc (-R) R → F z x = 0 ∧ F' z x = 0 := by
        intro z x hx
        have habs : 2 ≤ |ξ * x| := by
          rw [abs_mul, abs_of_pos hξ]
          have : R < |x| := by by_contra h; push Not at h; exact hx (abs_le.mp h)
          calc 2 = ξ * R := by dsimp only [R]; field_simp [hξ.ne']
            _ ≤ ξ * |x| := mul_le_mul_of_nonneg_left this.le hξ.le
        simp [F, F', hermiteCut_eq_zero_of_two_le habs]
      have hF_int : Integrable (F z₀) := by
        have hcont : Continuous (F z₀) := (hχ_cont.mul (continuous_whit2Deriv 1 z₀ hf)).mul he_cont
        obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hcont.continuousOn
        have hbd0 : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => max B0 0)) :=
          (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
        refine hbd0.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hx]; exact (hB0 x hx).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hx, (hsupp z₀ x hx).1, norm_zero]
      have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hd : HasDerivAt (fun z => ∫ x : ℝ, F z x) (∫ x : ℝ, F' z₀ x) z₀ := by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
          (F := F) (F' := F') (bound := bound) ?_ hF_int hF'_meas ?_ hbound_int ?_).2
        · exact Filter.Eventually.of_forall fun z =>
            ((hχ_cont.mul (continuous_whit2Deriv 1 z hf)).mul he_cont).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun x z hz => ?_
          by_cases hx : x ∈ Set.Icc (-R) R
          · rw [show bound x = max B 0 from Set.indicator_of_mem hx _]
            exact (hB (z, x) ⟨Metric.ball_subset_closedBall hz, hx⟩).trans (le_max_left _ _)
          · rw [show bound x = 0 from Set.indicator_of_notMem hx _, (hsupp z x hx).2, norm_zero]
        · refine Filter.Eventually.of_forall fun x z _ => ?_
          refine ((HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun q _ => ?_).const_mul _).mul_const _
          have h1 := (differentiable_ibpCoeff 1 a d q z).hasDerivAt
          have h2 : HasDerivAt (fun w : ℂ => whit2Term a d q w f x)
              (-((Real.log (1 + x ^ 2) : ℂ) / 2) * whit2Term a d q z f x) z := by
            unfold whit2Term
            have hlin : HasDerivAt (fun w : ℂ => -((w + 1) / 2 + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ))
                (-((Real.log (1 + x ^ 2) : ℂ) / 2)) z := by
              have := ((((hasDerivAt_id z).add_const (1 : ℂ)).div_const 2).add_const (a : ℂ)).neg.mul_const
                (Real.log (1 + x ^ 2) : ℂ)
              refine this.congr_deriv ?_; ring
            refine (((hlin.cexp).const_mul ((x : ℂ) ^ d)).mul_const _).congr_deriv ?_; ring
          refine (h1.mul h2).congr_deriv ?_; ring
      exact hd.differentiableAt.differentiableWithinAt
    exact (hG3a.sub hG3b).congr hsplit
  have hR_diff : DifferentiableOn ℂ (fun z => G1 z + (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ * (G2 z + G3 z))
      {z : ℂ | -1 < z.re} :=
    hG1_diff.add ((hG2_diff.add hG3_diff).const_mul _)
  have heq : Set.EqOn (fun z => whit2CoreInt z ξ f)
      (fun z => G1 z + (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ * (G2 z + G3 z))
      {z : ℂ | -1 < z.re} := by
    refine eqOn_of_differentiableOn_halfPlane (c := -1) hL hR_diff (a := 0) (by norm_num) ?_
    intro z hz
    rw [whit2CoreInt_eq_integral hz hξ.ne' hf]
    have h0_int : Integrable (fun x : ℝ => whit2Core z f x) :=
      (integrable_whit2Deriv 0 (by simpa using hz) hf).congr (Filter.Eventually.of_forall fun x => whit2Deriv_zero z f x)
    have h1_int : Integrable (whit2Deriv 1 z f) := integrable_whit2Deriv 1 (by push_cast; linarith) hf
    have hg1_int : Integrable (fun x : ℝ => (hermiteCut (ξ * x) : ℂ) * whit2Core z f x * e x) :=
      h0_int.norm.mono' ((hχ_cont.aestronglyMeasurable.mul h0_int.aestronglyMeasurable).mul he_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hermiteCut_nonneg _)]
          exact (mul_le_mul_of_nonneg_right (hermiteCut_le_one _) (norm_nonneg _)).trans (by rw [one_mul]))
    have hg_rem_int : Integrable (fun x : ℝ => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Core z f x) :=
      h0_int.norm.mono'
        ((Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_iff_continuousAt.mpr fun u =>
          (hasDerivAt_hermiteCut u).continuousAt).comp (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
          h0_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hermiteCut_le_one _))]
          exact (mul_le_mul_of_nonneg_right (show 1 - hermiteCut (ξ * x) ≤ 1 by linarith [hermiteCut_nonneg (ξ * x)])
            (norm_nonneg _)).trans (by rw [one_mul]))
    have hrem_e : Integrable (fun x : ℝ => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Core z f x * e x) :=
      hg_rem_int.norm.mono' (hg_rem_int.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
    have hsplit : (∫ x : ℝ, whit2Core z f x * e x) =
        G1 z + ∫ x : ℝ, ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Core z f x * e x := by
      rw [← MeasureTheory.integral_add hg1_int hrem_e]
      congr 1; funext x; push_cast; ring
    rw [hsplit]
    congr 1
    let g : ℝ → ℂ := fun x => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Core z f x
    let g' : ℝ → ℂ := fun x =>
      (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core z f x +
        ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 z f x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      have hc : HasDerivAt (fun y : ℝ => ((1 - hermiteCut (ξ * y) : ℝ) : ℂ))
          (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) x := by
        have h1 : HasDerivAt (fun y : ℝ => hermiteCut (ξ * y)) (hermiteCutDeriv (ξ * x) * ξ) x := by
          have hcomp := (hasDerivAt_hermiteCut (ξ * x)).comp x ((hasDerivAt_id x).const_mul ξ)
          simpa [Function.comp_def, mul_one] using hcomp
        have h2 := ((hasDerivAt_const x (1 : ℝ)).fun_sub h1).ofReal_comp
        refine h2.congr_deriv ?_; push_cast; ring
      have hw : HasDerivAt (whit2Core z f) (whit2Deriv 1 z f x) x := by
        have hd := hasDerivAt_whit2Deriv 0 z hf x
        convert hd using 1; funext y; exact (whit2Deriv_zero z f y).symm
      exact hc.fun_mul hw
    have hg'_cont : Continuous g' := by
      have h0c : Continuous (whit2Core z f) := by
        convert continuous_whit2Deriv 0 z hf; funext x; exact (whit2Deriv_zero z f x).symm
      have h1mc : Continuous (fun x : ℝ => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_iff_continuousAt.mpr fun u =>
          (hasDerivAt_hermiteCut u).continuousAt).comp (continuous_const.mul continuous_id)))
      exact ((continuous_const.mul hχ'_cont).mul h0c).add (h1mc.mul (continuous_whit2Deriv 1 z hf))
    have hg2_int : Integrable (fun x : ℝ => (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core z f x) :=
      (h0_int.norm.const_mul (3 / 2 * ξ)).mono'
        ((continuous_const.mul hχ'_cont).aestronglyMeasurable.mul h0_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hξ]
          exact mul_le_mul_of_nonneg_right
            (by linarith [mul_le_mul_of_nonneg_left (abs_hermiteCutDeriv_le (ξ * x)) hξ.le]) (norm_nonneg _))
    have hg3_int : Integrable (fun x : ℝ => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 z f x) :=
      h1_int.norm.mono'
        ((Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_iff_continuousAt.mpr fun u =>
          (hasDerivAt_hermiteCut u).continuousAt).comp (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
          h1_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hermiteCut_le_one _))]
          exact (mul_le_mul_of_nonneg_right (show 1 - hermiteCut (ξ * x) ≤ 1 by linarith [hermiteCut_nonneg (ξ * x)])
            (norm_nonneg _)).trans (by rw [one_mul]))
    have htb0 := tendsto_whit2Deriv_atTop_atBot 0 (by simpa using hz) hf
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have h0z : Tendsto (whit2Core z f) atTop (𝓝 0) := by
        convert htb0.1 using 1; funext x; exact (whit2Deriv_zero z f x).symm
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun x => ?_) (by simpa using h0z.norm)
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hermiteCut_le_one _))]
      exact (mul_le_mul_of_nonneg_right (show 1 - hermiteCut (ξ * x) ≤ 1 by linarith [hermiteCut_nonneg (ξ * x)])
        (norm_nonneg _)).trans (by rw [one_mul])
    have hg_bot : Tendsto g atBot (𝓝 0) := by
      have h0z : Tendsto (whit2Core z f) atBot (𝓝 0) := by
        convert htb0.2 using 1; funext x; exact (whit2Deriv_zero z f x).symm
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun x => ?_) (by simpa using h0z.norm)
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hermiteCut_le_one _))]
      exact (mul_le_mul_of_nonneg_right (show 1 - hermiteCut (ξ * x) ≤ 1 by linarith [hermiteCut_nonneg (ξ * x)])
        (norm_nonneg _)).trans (by rw [one_mul])
    have hibp := integral_ibp_exp_fourier hξ.ne' hg_deriv hg'_cont hg_rem_int (hg2_int.add hg3_int) hg_top hg_bot
    rw [hibp]
    congr 1
    have hg2e : Integrable (fun x : ℝ => (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core z f x * e x) :=
      hg2_int.norm.mono' (hg2_int.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
    have hg3e : Integrable (fun x : ℝ => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 z f x * e x) :=
      hg3_int.norm.mono' (hg3_int.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
    rw [← MeasureTheory.integral_add hg2e hg3e]
    congr 1; funext x; simp only [g']; ring
  have hfin := heq hs
  dsimp only at hfin
  rw [hfin]
  congr 1
  have h1_int : Integrable (whit2Deriv 1 s f) := integrable_whit2Deriv 1 (by push_cast; linarith) hf
  have h0c : Continuous (whit2Core s f) := by
    convert continuous_whit2Deriv 0 s hf; funext x; exact (whit2Deriv_zero s f x).symm
  have hg2e : Integrable (fun x : ℝ => (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x * e x) := by
    let R : ℝ := 2 / ξ
    have hcont : Continuous (fun x : ℝ => (-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x * e x) :=
      ((continuous_const.mul hχ'_cont).mul h0c).mul he_cont
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hcont.continuousOn
    have hbd0 : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => max B0 0)) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    refine hbd0.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx]; exact (hB0 x hx).trans (le_max_left _ _)
    · have habs : 2 ≤ |ξ * x| := by
        rw [abs_mul, abs_of_pos hξ]
        have : R < |x| := by by_contra h; push Not at h; exact hx (abs_le.mp h)
        calc 2 = ξ * R := by dsimp only [R]; field_simp [hξ.ne']
          _ ≤ ξ * |x| := mul_le_mul_of_nonneg_left this.le hξ.le
      rw [Set.indicator_of_notMem hx, hermiteCutDeriv_eq_zero_of_two_le habs]; simp
  have hg3e : Integrable (fun x : ℝ => ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 s f x * e x) :=
    h1_int.norm.mono'
      (((Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_iff_continuousAt.mpr fun u =>
        (hasDerivAt_hermiteCut u).continuousAt).comp (continuous_const.mul continuous_id)))).mul
        (continuous_whit2Deriv 1 s hf)).mul he_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hermiteCut_le_one _))]
        exact (mul_le_mul_of_nonneg_right (show 1 - hermiteCut (ξ * x) ≤ 1 by linarith [hermiteCut_nonneg (ξ * x)])
          (norm_nonneg _)).trans (by rw [one_mul]))
  congr 1
  rw [← MeasureTheory.integral_add hg2e hg3e]
  congr 1; funext x; ring

theorem exists_norm_whit2CoreInt_wall_le {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℂ}, -1 / 2 ≤ s.re → s.re ≤ 1 / 2 →
      ∀ {ξ : ℝ}, 0 < ξ → ∀ {f : Ksub 2 → ℂ}, IsSmoothK f →
        ‖whit2CoreInt s ξ f‖ ≤ C * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
  obtain ⟨Cd1, hCd10, hCd1⟩ := exists_norm_whit2Deriv_le 1
  let K1 : ℝ := max 4 (2 + 2 * (2 ^ (1 : ℝ) / ε'))
  let K2 : ℝ := 1 + 4
  let C : ℝ := (1 + 3 / (4 * Real.pi)) * K1 + (2 * Real.pi)⁻¹ * Cd1 * (2 * K2)
  refine ⟨C, by positivity, fun {s} hsL hsU {ξ} hξ {f} hf => ?_⟩
  rw [whit2CoreInt_cutoff_ibp (by linarith) hξ hf]
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    simp only [e, Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hR_pos : 0 < 2 / ξ := by positivity
  have hσ1 : 0 < s.re + 1 := by linarith
  have hexp_le : min 0 s.re - ε' ≤ 0 := by linarith [min_le_left (0 : ℝ) s.re]
  have hcm01 : cmNorm 0 f ≤ cmNorm 1 f := cmNorm_mono (Nat.zero_le 1) hf
  have hbd_core_x : ∀ x : ℝ, ‖whit2Core s f x‖ ≤ cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 1) / 2) := fun x => by
    rw [whit2Core, norm_mul, Complex.norm_exp]
    have hre : (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
        (-(s.re + 1) / 2) * Real.log (1 + x ^ 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]; ring
    rw [hre, mul_comm (-(s.re + 1) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2), mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_apply_le_cmNorm 0 hf _).trans hcm01)
      (Real.rpow_nonneg (by positivity) _)
  have hI_cut : ∫ x in Set.Icc (-(2 / ξ)) (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) ≤
      K1 * ξ ^ (min 0 s.re - ε') := by
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hle1 : ∀ x : ℝ, (1 + x ^ 2) ^ (-(s.re + 1) / 2) ≤ 1 := fun x =>
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
    by_cases hξ1 : 1 ≤ ξ
    · have h1 : ∫ x in Set.Icc (-(2 / ξ)) (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) ≤ 4 / ξ := by
        calc ∫ x in Set.Icc (-(2 / ξ)) (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2)
            ≤ ∫ _ in Set.Icc (-(2 / ξ)) (2 / ξ), (1 : ℝ) :=
              MeasureTheory.setIntegral_mono_on hcont.continuousOn.integrableOn_Icc
                (integrableOn_const (by simp)) measurableSet_Icc fun x _ => hle1 x
          _ = 4 / ξ := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
                Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
              ring
      have hpow : ξ⁻¹ ≤ ξ ^ (min 0 s.re - ε') := by
        rw [← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hξ1 ?_
        have : -1 / 2 ≤ min 0 s.re := le_min (by norm_num) hsL
        linarith
      calc _ ≤ 4 * ξ⁻¹ := by simpa [div_eq_mul_inv] using h1
        _ ≤ K1 * ξ ^ (min 0 s.re - ε') :=
          mul_le_mul (le_max_left _ _) hpow (inv_nonneg.mpr hξ.le) (by positivity)
    · push Not at hξ1
      have h2ξ : 1 ≤ 2 / ξ := by rw [le_div_iff₀ hξ]; linarith
      set α : ℝ := ε' - min 0 s.re
      have hα_pos : 0 < α := by dsimp only [α]; linarith [min_le_left (0 : ℝ) s.re]
      have hα_le1 : α ≤ 1 := by
        dsimp only [α]
        have : -1 / 2 ≤ min 0 s.re := le_min (by norm_num) hsL
        linarith
      have hsplit : ∫ x in Set.Icc (-(2 / ξ)) (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) =
          (∫ x in Set.Ioc (-(2 / ξ)) (-1), (1 + x ^ 2) ^ (-(s.re + 1) / 2)) +
          (∫ x in Set.Ioc (-1) 1, (1 + x ^ 2) ^ (-(s.re + 1) / 2)) +
          (∫ x in Set.Ioc 1 (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2)) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -(2 / ξ) ≤ 2 / ξ),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) (b := (1 : ℝ)),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) (b := (-1 : ℝ)),
          intervalIntegral.integral_of_le (by linarith : -(2 / ξ) ≤ -1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le h2ξ]
      have hmid : ∫ x in Set.Ioc (-1 : ℝ) 1, (1 + x ^ 2) ^ (-(s.re + 1) / 2) ≤ 2 := by
        calc _ ≤ ∫ _ in Set.Ioc (-1 : ℝ) 1, (1 : ℝ) :=
              MeasureTheory.setIntegral_mono_on (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                (integrableOn_const (by simp)) measurableSet_Ioc fun x _ => hle1 x
          _ = 2 := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
                Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
              norm_num
      have htail : ∫ x in Set.Ioc 1 (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) ≤
          (2 ^ (1 : ℝ) / ε') * ξ ^ (min 0 s.re - ε') := by
        have hdom_cont : ContinuousOn (fun x : ℝ => x ^ (α - 1)) (Set.Icc 1 (2 / ξ)) :=
          continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp only [id]; linarith [hx.1])
        have hmono : ∫ x in Set.Ioc 1 (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) ≤
            ∫ x in Set.Ioc 1 (2 / ξ), x ^ (α - 1) := by
          refine MeasureTheory.setIntegral_mono_on
            (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (hdom_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun x hx => ?_
          have hx1 : 1 ≤ x := hx.1.le
          have hx0 : 0 < x := by linarith
          calc (1 + x ^ 2) ^ (-(s.re + 1) / 2)
              ≤ (x ^ 2) ^ (-(s.re + 1) / 2) :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) (by linarith) (by linarith)
            _ = x ^ (-(s.re + 1)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
            _ ≤ x ^ (α - 1) := by
                refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
                dsimp only [α]; linarith [min_le_right (0 : ℝ) s.re]
        have heval : ∫ x in Set.Ioc 1 (2 / ξ), x ^ (α - 1) = ((2 / ξ) ^ α - 1) / α := by
          rw [← intervalIntegral.integral_of_le h2ξ,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1))]
          simp only [sub_add_cancel, Real.one_rpow]
        have h2a : (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1
        have hξa : (2 / ξ) ^ α = 2 ^ α * ξ ^ (min 0 s.re - ε') := by
          rw [Real.div_rpow zero_le_two hξ.le, div_eq_mul_inv, ← Real.rpow_neg hξ.le]
          congr 2; dsimp only [α]; ring
        calc _ ≤ ((2 / ξ) ^ α - 1) / α := hmono.trans_eq heval
          _ ≤ (2 / ξ) ^ α / α := by exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
          _ ≤ (2 / ξ) ^ α / ε' :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hε'0
                (by dsimp only [α]; linarith [min_le_left (0 : ℝ) s.re])
          _ = (2 ^ α / ε') * ξ ^ (min 0 s.re - ε') := by rw [hξa]; ring
          _ ≤ (2 ^ (1 : ℝ) / ε') * ξ ^ (min 0 s.re - ε') :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2a hε'0.le) (Real.rpow_nonneg hξ.le _)
      have hleft : ∫ x in Set.Ioc (-(2 / ξ)) (-1), (1 + x ^ 2) ^ (-(s.re + 1) / 2) =
          ∫ x in Set.Ioc 1 (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) := by
        rw [← intervalIntegral.integral_of_le (by linarith : -(2 / ξ) ≤ -1),
          ← intervalIntegral.integral_of_le h2ξ,
          ← intervalIntegral.integral_comp_neg (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2))]
        simp
      have h1ξ : (1 : ℝ) ≤ ξ ^ (min 0 s.re - ε') :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hξ hξ1.le hexp_le
      rw [hsplit, hleft]
      calc _ ≤ (2 ^ (1 : ℝ) / ε') * ξ ^ (min 0 s.re - ε') + 2 * ξ ^ (min 0 s.re - ε') +
            (2 ^ (1 : ℝ) / ε') * ξ ^ (min 0 s.re - ε') := by linarith
        _ = (2 + 2 * (2 ^ (1 : ℝ) / ε')) * ξ ^ (min 0 s.re - ε') := by ring
        _ ≤ K1 * ξ ^ (min 0 s.re - ε') :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ.le _)
  have hI_tail : ξ⁻¹ * ∫ x in {x : ℝ | 1 / ξ ≤ |x|}, (1 + x ^ 2) ^ (-(s.re + 2) / 2) ≤
      2 * K2 * ξ ^ (min 0 s.re - ε') := by
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 2) / 2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hint_all : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 2) / 2)) :=
      integrable_one_add_sq_rpow (p := -(s.re + 2) / 2) (by linarith)
    have hset_eq : {x : ℝ | 1 / ξ ≤ |x|} = Set.Iic (-(1 / ξ)) ∪ Set.Ici (1 / ξ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    have hdisj : Disjoint (Set.Iic (-(1 / ξ))) (Set.Ici (1 / ξ)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by
        have hpos : (0 : ℝ) < 1 / ξ := by positivity
        linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
    have hsym : ∫ x in Set.Iic (-(1 / ξ)), (1 + x ^ 2) ^ (-(s.re + 2) / 2) =
        ∫ x in Set.Ici (1 / ξ), (1 + x ^ 2) ^ (-(s.re + 2) / 2) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Ici]
      have hcomp := Measure.integral_comp_mul_left
        ((Set.Ici (1 / ξ)).indicator (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 2) / 2))) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hcomp
      rw [← hcomp]
      congr 1; funext x
      by_cases hx : x ∈ Set.Iic (-(1 / ξ))
      · have hx' : -x ∈ Set.Ici (1 / ξ) := by simp only [Set.mem_Ici, Set.mem_Iic] at hx ⊢; linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', neg_sq]
      · have hx' : -x ∉ Set.Ici (1 / ξ) := by simp only [Set.mem_Ici, Set.mem_Iic] at hx ⊢; linarith
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hset_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hint_all.integrableOn hint_all.integrableOn,
      hsym, ← two_mul, ← mul_assoc, mul_comm ξ⁻¹ 2, mul_assoc]
    have hpos_half : ξ⁻¹ * ∫ x in Set.Ici (1 / ξ), (1 + x ^ 2) ^ (-(s.re + 2) / 2) ≤
        K2 * ξ ^ (min 0 s.re - ε') := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
      have hint_rpow : ∀ a : ℝ, 0 < a →
          ∫ x in Set.Ioi a, x ^ (-(s.re + 2)) = a ^ (-(s.re + 1)) / (s.re + 1) := by
        intro a ha
        rw [integral_Ioi_rpow_of_lt (by linarith : -(s.re + 2) < -1) ha]
        have heq1 : -(s.re + 2) + 1 = -(s.re + 1) := by ring
        rw [heq1]; field_simp [hσ1.ne']
      have hdom_Ioi : ∀ a : ℝ, 0 < a →
          ∫ x in Set.Ioi a, (1 + x ^ 2) ^ (-(s.re + 2) / 2) ≤ a ^ (-(s.re + 1)) / (s.re + 1) := by
        intro a ha
        rw [← hint_rpow a ha]
        refine MeasureTheory.setIntegral_mono_on hint_all.integrableOn
          (integrableOn_Ioi_rpow_of_lt (by linarith) ha) measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := lt_trans ha hx
        calc (1 + x ^ 2) ^ (-(s.re + 2) / 2)
            ≤ (x ^ 2) ^ (-(s.re + 2) / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx0) (by linarith) (by linarith)
          _ = x ^ (-(s.re + 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
      by_cases hξ1 : 1 ≤ ξ
      · have h1ξ : 1 / ξ ≤ 1 := by rw [div_le_one hξ]; exact hξ1
        have hunion : Set.Ioi (1 / ξ) = Set.Ioc (1 / ξ) 1 ∪ Set.Ioi 1 :=
          (Set.Ioc_union_Ioi_eq_Ioi h1ξ).symm
        have hdisj2 : Disjoint (Set.Ioc (1 / ξ) 1) (Set.Ioi 1) :=
          Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2
        rw [hunion, MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
        have hp1 : ∫ x in Set.Ioc (1 / ξ) 1, (1 + x ^ 2) ^ (-(s.re + 2) / 2) ≤ 1 := by
          calc _ ≤ ∫ _ in Set.Ioc (1 / ξ) 1, (1 : ℝ) :=
                MeasureTheory.setIntegral_mono_on hint_all.integrableOn (integrableOn_const (by simp))
                  measurableSet_Ioc fun x _ => Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
            _ = 1 - 1 / ξ := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
                  Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
            _ ≤ 1 := by linarith [show (0 : ℝ) < 1 / ξ by positivity]
        have hp2 : ∫ x in Set.Ioi (1 : ℝ), (1 + x ^ 2) ^ (-(s.re + 2) / 2) ≤ 2 := by
          have h := hdom_Ioi 1 zero_lt_one
          rw [Real.one_rpow] at h
          have : 1 / (s.re + 1) ≤ 2 := by rw [div_le_iff₀ hσ1]; linarith
          exact h.trans this
        have hpow : ξ⁻¹ ≤ ξ ^ (min 0 s.re - ε') := by
          rw [← Real.rpow_neg_one]
          refine Real.rpow_le_rpow_of_exponent_le hξ1 ?_
          have : -1 / 2 ≤ min 0 s.re := le_min (by norm_num) hsL
          linarith
        calc ξ⁻¹ * ((∫ x in Set.Ioc (1 / ξ) 1, (1 + x ^ 2) ^ (-(s.re + 2) / 2)) +
              ∫ x in Set.Ioi (1 : ℝ), (1 + x ^ 2) ^ (-(s.re + 2) / 2))
            ≤ ξ⁻¹ * (1 + 2) := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (inv_nonneg.mpr hξ.le)
          _ ≤ K2 * ξ ^ (min 0 s.re - ε') := by
              have : (3 : ℝ) ≤ K2 := by dsimp only [K2]; norm_num
              calc ξ⁻¹ * (1 + 2) = 3 * ξ⁻¹ := by ring
                _ ≤ K2 * ξ ^ (min 0 s.re - ε') := mul_le_mul this hpow (inv_nonneg.mpr hξ.le) (by positivity)
      · push Not at hξ1
        have h := hdom_Ioi (1 / ξ) (by positivity)
        have hrpow : (1 / ξ) ^ (-(s.re + 1)) = ξ ^ (s.re + 1) := by
          rw [one_div, Real.inv_rpow hξ.le, ← Real.rpow_neg hξ.le, neg_neg]
        rw [hrpow] at h
        have hmul : ξ⁻¹ * (ξ ^ (s.re + 1) / (s.re + 1)) = ξ ^ s.re / (s.re + 1) := by
          rw [← mul_div_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hξ]
          congr 2; ring
        have hpow : ξ ^ s.re ≤ ξ ^ (min 0 s.re - ε') :=
          Real.rpow_le_rpow_of_exponent_ge hξ hξ1.le (by linarith [min_le_right (0 : ℝ) s.re])
        have hdiv : 1 / (s.re + 1) ≤ 2 := by rw [div_le_iff₀ hσ1]; linarith
        calc ξ⁻¹ * ∫ x in Set.Ioi (1 / ξ), (1 + x ^ 2) ^ (-(s.re + 2) / 2)
            ≤ ξ⁻¹ * (ξ ^ (s.re + 1) / (s.re + 1)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hξ.le)
          _ = (1 / (s.re + 1)) * ξ ^ s.re := by rw [hmul]; ring
          _ ≤ K2 * ξ ^ (min 0 s.re - ε') :=
              mul_le_mul (hdiv.trans (by dsimp only [K2]; norm_num)) hpow (Real.rpow_nonneg hξ.le _) (by positivity)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpos_half zero_le_two
  have hT1 : ‖∫ x : ℝ, (hermiteCut (ξ * x) : ℂ) * whit2Core s f x * e x‖ ≤
      K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    let dom : ℝ → ℝ := (Set.Icc (-(2 / ξ)) (2 / ξ)).indicator (fun x => cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 1) / 2))
    have hdom_int : Integrable dom :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        ((hcont.continuousOn.integrableOn_Icc).const_mul (cmNorm 1 f))
    calc ‖∫ x : ℝ, (hermiteCut (ξ * x) : ℂ) * whit2Core s f x * e x‖
        ≤ ∫ x : ℝ, ‖(hermiteCut (ξ * x) : ℂ) * whit2Core s f x * e x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, dom x := MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom_int
          (Filter.Eventually.of_forall fun x => by
            dsimp only
            by_cases hx : x ∈ Set.Icc (-(2 / ξ)) (2 / ξ)
            · rw [show dom x = cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 1) / 2) from Set.indicator_of_mem hx _,
                norm_mul, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hermiteCut_nonneg _)]
              exact (mul_le_mul_of_nonneg_right (hermiteCut_le_one _) (norm_nonneg _)).trans
                (by rw [one_mul]; exact hbd_core_x x)
            · have habs : 2 ≤ |ξ * x| := by
                rw [abs_mul, abs_of_pos hξ]
                have : 2 / ξ < |x| := by by_contra h; push Not at h; exact hx (abs_le.mp h)
                calc 2 = ξ * (2 / ξ) := by field_simp [hξ.ne']
                  _ ≤ ξ * |x| := mul_le_mul_of_nonneg_left this.le hξ.le
              rw [show dom x = 0 from Set.indicator_of_notMem hx _, hermiteCut_eq_zero_of_two_le habs]; simp)
      _ = cmNorm 1 f * ∫ x in Set.Icc (-(2 / ξ)) (2 / ξ), (1 + x ^ 2) ^ (-(s.re + 1) / 2) := by
          dsimp only [dom]
          rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul]
      _ ≤ cmNorm 1 f * (K1 * ξ ^ (min 0 s.re - ε')) :=
          mul_le_mul_of_nonneg_left hI_cut (cmNorm_nonneg 1 hf)
      _ = K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by ring
  have hT2 : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ *
      ∫ x : ℝ, ((-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x +
        ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 s f x) * e x‖ ≤
      ((3 / (4 * Real.pi)) * K1 + (2 * Real.pi)⁻¹ * Cd1 * (2 * K2)) *
        (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
    rw [norm_mul, norm_inv]
    have h2pi : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * ξ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        abs_of_pos hξ, mul_one]
    rw [h2pi]
    have hcont0 : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 1) / 2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const fun x => Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    have hint1 : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(s.re + 2) / 2)) :=
      integrable_one_add_sq_rpow (p := -(s.re + 2) / 2) (by linarith)
    let domA : ℝ → ℝ := (Set.Icc (-(2 / ξ)) (2 / ξ)).indicator
      (fun x => (3 / 2 * ξ) * cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 1) / 2))
    let domB : ℝ → ℝ := ({x : ℝ | 1 / ξ ≤ |x|}).indicator
      (fun x => Cd1 * (1 + ‖s‖) * cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 2) / 2))
    have hmeas_tail : MeasurableSet {x : ℝ | 1 / ξ ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hdomA_int : Integrable domA :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        ((hcont0.continuousOn.integrableOn_Icc).const_mul _)
    have hdomB_int : Integrable domB :=
      (MeasureTheory.integrable_indicator_iff hmeas_tail).mpr
        (hint1.integrableOn.const_mul _)
    have hpt : ∀ x : ℝ, ‖((-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x +
        ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 s f x) * e x‖ ≤ domA x + domB x := by
      intro x
      rw [norm_mul, he_norm, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hx : x ∈ Set.Icc (-(2 / ξ)) (2 / ξ)
        · rw [show domA x = (3 / 2 * ξ) * cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 1) / 2) from Set.indicator_of_mem hx _,
            norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hξ]
          calc ξ * |hermiteCutDeriv (ξ * x)| * ‖whit2Core s f x‖
              ≤ (3 / 2 * ξ) * (cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 1) / 2)) :=
                mul_le_mul (by linarith [mul_le_mul_of_nonneg_left (abs_hermiteCutDeriv_le (ξ * x)) hξ.le])
                  (hbd_core_x x) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        · have habs : 2 ≤ |ξ * x| := by
            rw [abs_mul, abs_of_pos hξ]
            have : 2 / ξ < |x| := by by_contra h; push Not at h; exact hx (abs_le.mp h)
            calc 2 = ξ * (2 / ξ) := by field_simp [hξ.ne']
              _ ≤ ξ * |x| := mul_le_mul_of_nonneg_left this.le hξ.le
          rw [show domA x = 0 from Set.indicator_of_notMem hx _, hermiteCutDeriv_eq_zero_of_two_le habs]; simp
      · by_cases hx : x ∈ {x : ℝ | 1 / ξ ≤ |x|}
        · rw [show domB x = Cd1 * (1 + ‖s‖) * cmNorm 1 f * (1 + x ^ 2) ^ (-(s.re + 2) / 2) from
              Set.indicator_of_mem hx _, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hermiteCut_le_one _))]
          have hd1 := hCd1 s hf x
          simp only [pow_one, Nat.cast_one] at hd1
          have heq_exp : -(s.re + 1 + 1) / 2 = -(s.re + 2) / 2 := by ring
          rw [heq_exp] at hd1
          exact (mul_le_mul_of_nonneg_right (show 1 - hermiteCut (ξ * x) ≤ 1 by linarith [hermiteCut_nonneg (ξ * x)])
            (norm_nonneg _)).trans (by rw [one_mul]; exact hd1)
        · have hxlt : |x| < 1 / ξ := not_le.mp hx
          have habs : |ξ * x| ≤ 1 := by
            rw [abs_mul, abs_of_pos hξ]
            calc ξ * |x| ≤ ξ * (1 / ξ) := mul_le_mul_of_nonneg_left hxlt.le hξ.le
              _ = 1 := by field_simp [hξ.ne']
          rw [show domB x = 0 from Set.indicator_of_notMem hx _,
            hermiteCut_eq_one_of_abs_le habs]; simp
    have hint_le : ‖∫ x : ℝ, ((-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x +
        ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 s f x) * e x‖ ≤
        (∫ x : ℝ, domA x) + ∫ x : ℝ, domB x := by
      calc _ ≤ ∫ x : ℝ, ‖((-(ξ : ℂ) * (hermiteCutDeriv (ξ * x) : ℂ)) * whit2Core s f x +
              ((1 - hermiteCut (ξ * x) : ℝ) : ℂ) * whit2Deriv 1 s f x) * e x‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (domA x + domB x) :=
            MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hdomA_int.add hdomB_int) (Filter.Eventually.of_forall hpt)
        _ = (∫ x : ℝ, domA x) + ∫ x : ℝ, domB x := MeasureTheory.integral_add hdomA_int hdomB_int
    have hA_val : (2 * Real.pi * ξ)⁻¹ * (∫ x : ℝ, domA x) ≤
        (3 / (4 * Real.pi)) * K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
      dsimp only [domA]
      rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_const_mul]
      have hcoef : (2 * Real.pi * ξ)⁻¹ * ((3 / 2 * ξ) * cmNorm 1 f) =
          (3 / (4 * Real.pi)) * cmNorm 1 f := by
        field_simp [hξ.ne', Real.pi_ne_zero]; ring
      rw [← mul_assoc, hcoef]
      calc (3 / (4 * Real.pi)) * cmNorm 1 f * ∫ x in Set.Icc (-(2 / ξ)) (2 / ξ), _
          ≤ (3 / (4 * Real.pi)) * cmNorm 1 f * (K1 * ξ ^ (min 0 s.re - ε')) :=
            mul_le_mul_of_nonneg_left hI_cut (mul_nonneg (by positivity) (cmNorm_nonneg 1 hf))
        _ = _ := by ring
    have hB_val : (2 * Real.pi * ξ)⁻¹ * (∫ x : ℝ, domB x) ≤
        (2 * Real.pi)⁻¹ * Cd1 * (2 * K2) * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
      dsimp only [domB]
      rw [MeasureTheory.integral_indicator hmeas_tail, MeasureTheory.integral_const_mul]
      have hrearr : (2 * Real.pi * ξ)⁻¹ * (Cd1 * (1 + ‖s‖) * cmNorm 1 f *
            ∫ x in {x : ℝ | 1 / ξ ≤ |x|}, (1 + x ^ 2) ^ (-(s.re + 2) / 2)) =
          (2 * Real.pi)⁻¹ * Cd1 * (1 + ‖s‖) * cmNorm 1 f *
            (ξ⁻¹ * ∫ x in {x : ℝ | 1 / ξ ≤ |x|}, (1 + x ^ 2) ^ (-(s.re + 2) / 2)) := by
        rw [mul_inv]; ring
      rw [hrearr]
      calc _ ≤ (2 * Real.pi)⁻¹ * Cd1 * (1 + ‖s‖) * cmNorm 1 f * (2 * K2 * ξ ^ (min 0 s.re - ε')) :=
            mul_le_mul_of_nonneg_left hI_tail
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCd10) (by positivity)) (cmNorm_nonneg 1 hf))
        _ = _ := by ring
    have h1s : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    calc (2 * Real.pi * ξ)⁻¹ * ‖∫ x : ℝ, _‖
        ≤ (2 * Real.pi * ξ)⁻¹ * ((∫ x : ℝ, domA x) + ∫ x : ℝ, domB x) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * Real.pi * ξ)⁻¹ * (∫ x : ℝ, domA x) + (2 * Real.pi * ξ)⁻¹ * (∫ x : ℝ, domB x) := mul_add _ _ _
      _ ≤ (3 / (4 * Real.pi)) * K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε') +
            (2 * Real.pi)⁻¹ * Cd1 * (2 * K2) * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') :=
          add_le_add hA_val hB_val
      _ ≤ (3 / (4 * Real.pi)) * K1 * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') +
            (2 * Real.pi)⁻¹ * Cd1 * (2 * K2) * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
          refine add_le_add ?_ le_rfl
          have hpos_rest : 0 ≤ cmNorm 1 f * ξ ^ (min 0 s.re - ε') :=
            mul_nonneg (cmNorm_nonneg 1 hf) (Real.rpow_nonneg hξ.le _)
          calc (3 / (4 * Real.pi)) * K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε')
              = ((3 / (4 * Real.pi)) * K1 * (cmNorm 1 f * ξ ^ (min 0 s.re - ε'))) * 1 := by ring
            _ ≤ ((3 / (4 * Real.pi)) * K1 * (cmNorm 1 f * ξ ^ (min 0 s.re - ε'))) * (1 + ‖s‖) :=
                mul_le_mul_of_nonneg_left h1s (mul_nonneg (by positivity) hpos_rest)
            _ = (3 / (4 * Real.pi)) * K1 * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by ring
      _ = _ := by ring
  have h1s : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε') +
          ((3 / (4 * Real.pi)) * K1 + (2 * Real.pi)⁻¹ * Cd1 * (2 * K2)) *
            (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := add_le_add hT1 hT2
    _ ≤ K1 * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') +
          ((3 / (4 * Real.pi)) * K1 + (2 * Real.pi)⁻¹ * Cd1 * (2 * K2)) *
            (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by
        refine add_le_add ?_ le_rfl
        have hpos_rest : 0 ≤ cmNorm 1 f * ξ ^ (min 0 s.re - ε') :=
          mul_nonneg (cmNorm_nonneg 1 hf) (Real.rpow_nonneg hξ.le _)
        calc K1 * cmNorm 1 f * ξ ^ (min 0 s.re - ε')
            = (K1 * (cmNorm 1 f * ξ ^ (min 0 s.re - ε'))) * 1 := by ring
          _ ≤ (K1 * (cmNorm 1 f * ξ ^ (min 0 s.re - ε'))) * (1 + ‖s‖) :=
              mul_le_mul_of_nonneg_left h1s (mul_nonneg (by positivity) hpos_rest)
          _ = K1 * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by ring
    _ = C * (1 + ‖s‖) * cmNorm 1 f * ξ ^ (min 0 s.re - ε') := by dsimp only [C]; ring

theorem exists_norm_whit2_wall_le {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : Fin 2 → Bool} {ν : Fin 2 → ℂ},
      -1 / 2 ≤ (ν 0 - ν 1).re → (ν 0 - ν 1).re ≤ 1 / 2 →
      ∀ {ξ : ℝ}, 0 < ξ → ∀ f : IndSpace 2 ε,
        ‖whit2 ν ξ f‖ ≤ C * (1 + ‖ν 0 - ν 1‖) * cmNorm 1 f.toFun * ξ ^ (min 0 (ν 0 - ν 1).re - ε') := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_whit2CoreInt_wall_le hε'0 hε'1
  refine ⟨C, hC0, fun {ε} {ν} hL hU {ξ} hξ f => ?_⟩
  unfold whit2
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hC hL hU hξ f.smooth

theorem ksub2_eq_rot2K_or_d2Neg0K (k : Ksub 2) :
    ∃ θ : ℝ, k = rot2K θ ∨ k = d2Neg0K * rot2K θ := by
  set c : ℝ := ((k : RealG 2) : RM 2) 1 1
  set s : ℝ := ((k : RealG 2) : RM 2) 1 0
  have hkkT : ((k : RealG 2) : RM 2) * ((k : RealG 2) : RM 2)ᵀ = 1 := mul_eq_one_comm.mp k.2
  have hsq : c ^ 2 + s ^ 2 = 1 := by
    have h11 := congrFun (congrFun hkkT 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h11
    nlinarith
  let z : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
  have hznorm : ‖z‖ = 1 := by
    have hns : Complex.normSq z = 1 := by
      simp [z, Complex.normSq_apply]; linarith
    rw [Complex.norm_def, hns, Real.sqrt_one]
  let θ : ℝ := Complex.arg z
  have hz_exp : Complex.exp ((θ : ℂ) * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hznorm, Complex.ofReal_one, one_mul] at this
    exact this
  have hcos : Real.cos θ = c := by
    have h := congrArg Complex.re hz_exp
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at h
    exact h
  have hsin : Real.sin θ = s := by
    have h := congrArg Complex.im hz_exp
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  let q : Ksub 2 := k * (rot2K θ)⁻¹
  have hq10 : ((q : RealG 2) : RM 2) 1 0 = 0 := by
    have hinv : (((rot2K θ)⁻¹ : Ksub 2) : RealG 2) = rot2 (-θ) :=
      congrArg Subtype.val (rot2K_neg θ).symm
    change (((k : RealG 2) : RM 2) * ((((rot2K θ)⁻¹ : Ksub 2) : RealG 2) : RM 2)) 1 0 = 0
    rw [hinv]
    change (((k : RealG 2) : RM 2) * rot2Mat (-θ)) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rot2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg, hcos, hsin]
    dsimp only [c, s]; ring
  have hq11 : ((q : RealG 2) : RM 2) 1 1 = 1 := by
    have hinv : (((rot2K θ)⁻¹ : Ksub 2) : RealG 2) = rot2 (-θ) :=
      congrArg Subtype.val (rot2K_neg θ).symm
    change (((k : RealG 2) : RM 2) * ((((rot2K θ)⁻¹ : Ksub 2) : RealG 2) : RM 2)) 1 1 = 1
    rw [hinv]
    change (((k : RealG 2) : RM 2) * rot2Mat (-θ)) 1 1 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rot2Mat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg, hcos, hsin]
    dsimp only [c, s]; linarith
  have hq01 : ((q : RealG 2) : RM 2) 0 1 = 0 := by
    have h11 := congrFun (congrFun q.2 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hq11] at h11
    nlinarith [sq_nonneg (((q : RealG 2) : RM 2) 0 1)]
  have hq00 : ((q : RealG 2) : RM 2) 0 0 = 1 ∨ ((q : RealG 2) : RM 2) 0 0 = -1 := by
    have h00 := congrFun (congrFun q.2 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hq10] at h00
    have hfac : (((q : RealG 2) : RM 2) 0 0 - 1) * (((q : RealG 2) : RM 2) 0 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  refine ⟨θ, ?_⟩
  rcases hq00 with h1 | hm1
  · left
    have hq1 : q = 1 := by
      apply Subtype.ext; apply Units.ext; ext i l
      fin_cases i <;> fin_cases l <;> simp [h1, hq01, hq10, hq11]
    exact eq_of_mul_inv_eq_one hq1
  · right
    have hqd : q = d2Neg0K := by
      apply Subtype.ext; apply Units.ext; ext i l
      fin_cases i <;> fin_cases l <;> simp [hm1, hq01, hq10, hq11, d2Neg0K, d2Neg0Mat]
    calc k = q * rot2K θ := by simp [q]
      _ = d2Neg0K * rot2K θ := by rw [hqd]

def mode2Fun (ε : Fin 2 → Bool) (m : ℤ) (k : Ksub 2) : ℂ :=
  ((Matrix.det ((k : RealG 2) : RM 2) : ℝ) : ℂ) ^ (ε 0).toNat *
    ((((k : RealG 2) : RM 2) 1 1 : ℂ) + Complex.I * (((k : RealG 2) : RM 2) 1 0 : ℂ)) ^ m

theorem mode2Fun_rot2K (ε : Fin 2 → Bool) (m : ℤ) (θ : ℝ) :
    mode2Fun ε m (rot2K θ) = Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
  unfold mode2Fun
  have hdet : Matrix.det ((rot2K θ : RealG 2) : RM 2) = 1 := by
    change Matrix.det (rot2Mat θ) = 1
    rw [rot2Mat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have he : ((((rot2K θ : RealG 2) : RM 2) 1 1 : ℂ) +
      Complex.I * (((rot2K θ : RealG 2) : RM 2) 1 0 : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    change ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [hdet, Complex.ofReal_one, one_pow, one_mul, he, ← Complex.exp_int_mul]
  congr 1; ring

theorem isSmoothK_mode2Fun (ε : Fin 2 → Bool) (m : ℤ) : IsSmoothK (mode2Fun ε m) := by
  unfold IsSmoothK ArchSmooth Selberg.Automorphic.Arch.Smooth
  have hflat : Set.EqOn (Selberg.Automorphic.Arch.ext (flatExt (mode2Fun ε m)))
      (fun M : Selberg.Automorphic.Arch.Mat 2 =>
        (((ort (asGL M) : RM 2) 0 0 * (ort (asGL M) : RM 2) 1 1 -
          (ort (asGL M) : RM 2) 0 1 * (ort (asGL M) : RM 2) 1 0 : ℝ) : ℂ) ^ (ε 0).toNat *
        ((((ort (asGL M) : RM 2) 1 1 : ℂ) + Complex.I * ((ort (asGL M) : RM 2) 1 0 : ℂ)) ^ m))
      (Selberg.Automorphic.Arch.unitSet 2) := by
    intro M hM
    have hu : IsUnit (Matrix.of M) := hM
    have has : asGL M = hu.unit := by simp [asGL, hu]
    simp only [Selberg.Automorphic.Arch.ext, hu, ↓reduceDIte, flatExt, mode2Fun, has, Matrix.det_fin_two]
  refine ContDiffOn.congr ?_ hflat
  have hdet_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat 2 =>
      (((ort (asGL M) : RM 2) 0 0 * (ort (asGL M) : RM 2) 1 1 -
        (ort (asGL M) : RM 2) 0 1 * (ort (asGL M) : RM 2) 1 0 : ℝ) : ℂ) ^ (ε 0).toNat)
      (Selberg.Automorphic.Arch.unitSet 2) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((iw_smooth 0).2 0).mul ((iw_smooth 1).2 1) |>.sub (((iw_smooth 0).2 1).mul ((iw_smooth 1).2 0)))).pow _
  have hbase_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat 2 =>
      (((ort (asGL M) : RM 2) 1 1 : ℂ) + Complex.I * ((ort (asGL M) : RM 2) 1 0 : ℂ)))
      (Selberg.Automorphic.Arch.unitSet 2) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((iw_smooth 1).2 1)).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ((iw_smooth 1).2 0)))
  have hbase_ne : ∀ M ∈ Selberg.Automorphic.Arch.unitSet 2,
      (((ort (asGL M) : RM 2) 1 1 : ℂ) + Complex.I * ((ort (asGL M) : RM 2) 1 0 : ℂ)) ≠ 0 := by
    intro M _ h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, mul_zero, zero_add, Complex.zero_im] at him
    have hkkT : (ort (asGL M) : RM 2) * (ort (asGL M) : RM 2)ᵀ = 1 := mul_eq_one_comm.mp (ort_mem _)
    have h11 := congrFun (congrFun hkkT 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hre, him] at h11
    norm_num at h11
  have hzpow_sm : ContDiffOn ℝ ∞ (fun M : Selberg.Automorphic.Arch.Mat 2 =>
      (((ort (asGL M) : RM 2) 1 1 : ℂ) + Complex.I * ((ort (asGL M) : RM 2) 1 0 : ℂ)) ^ m)
      (Selberg.Automorphic.Arch.unitSet 2) := by
    cases m with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast]
      exact hbase_sm.pow k
    | negSucc k =>
      simp only [zpow_negSucc]
      exact (hbase_sm.pow (k + 1)).inv fun M hM => pow_ne_zero _ (hbase_ne M hM)
  exact hdet_sm.mul hzpow_sm

theorem signEquiv_mode2Fun (ε : Fin 2 → Bool) (m : ℤ) (hm : m % 2 = (relParity ε 0 : ℤ)) :
    SignEquiv ε (mode2Fun ε m) := by
  intro d sv hd k
  have hsv2 : ∀ i : Fin 2, sv i * sv i = 1 := by
    intro i
    have hdt := congrArg (fun M : RM 2 => M i i) d.2
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdt
    have hterm : ∑ l : Fin 2, ((d : RealG 2) : RM 2)ᵀ i l * ((d : RealG 2) : RM 2) l i = sv i * sv i := by
      rw [Finset.sum_eq_single i]
      · simp [hd]
      · intro l _ hl; simp [hd, hl]
      · simp
    linarith
  have hs_cases : ∀ i : Fin 2, sv i = 1 ∨ sv i = -1 := fun i => by
    have : (sv i - 1) * (sv i + 1) = 0 := by linarith [hsv2 i]
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  unfold mode2Fun signChar
  rw [Fin.prod_univ_two, Subgroup.coe_mul, Units.val_mul, Matrix.det_mul, hd, Matrix.det_diagonal,
    Fin.prod_univ_two, Complex.ofReal_mul, Complex.ofReal_mul, mul_pow, mul_pow]
  have h11 : ((Matrix.diagonal sv * ((k : RealG 2) : RM 2)) 1 1 : ℂ) =
      (sv 1 : ℂ) * (((k : RealG 2) : RM 2) 1 1 : ℂ) := by
    simp [Matrix.diagonal_mul]
  have h10 : ((Matrix.diagonal sv * ((k : RealG 2) : RM 2)) 1 0 : ℂ) =
      (sv 1 : ℂ) * (((k : RealG 2) : RM 2) 1 0 : ℂ) := by
    simp [Matrix.diagonal_mul]
  rw [h11, h10]
  have hfact : (sv 1 : ℂ) * (((k : RealG 2) : RM 2) 1 1 : ℂ) +
      Complex.I * ((sv 1 : ℂ) * (((k : RealG 2) : RM 2) 1 0 : ℂ)) =
      (sv 1 : ℂ) * ((((k : RealG 2) : RM 2) 1 1 : ℂ) + Complex.I * (((k : RealG 2) : RM 2) 1 0 : ℂ)) := by ring
  rw [hfact, mul_zpow]
  have hs1_pow : (sv 1 : ℂ) ^ (ε 0).toNat * (sv 1 : ℂ) ^ m = (sv 1 : ℂ) ^ (ε 1).toNat := by
    rcases hs_cases 1 with h1 | hm1
    · simp [h1]
    · rw [hm1, Complex.ofReal_neg, Complex.ofReal_one]
      have hm_zpow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (relParity ε 0) := by
        have hdiv : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
        rw [hdiv, hm, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow, one_mul, zpow_natCast]
      rw [hm_zpow]
      cases h0 : ε 0 <;> cases h1 : ε 1 <;>
        simp [relParity, pairParity, j0, j1, h0, h1]
  calc ((sv 0 : ℂ) ^ (ε 0).toNat * (sv 1 : ℂ) ^ (ε 0).toNat) *
        ((Matrix.det ((k : RealG 2) : RM 2) : ℝ) : ℂ) ^ (ε 0).toNat *
        ((sv 1 : ℂ) ^ m * ((((k : RealG 2) : RM 2) 1 1 : ℂ) +
          Complex.I * (((k : RealG 2) : RM 2) 1 0 : ℂ)) ^ m)
      = (sv 0 : ℂ) ^ (ε 0).toNat * ((sv 1 : ℂ) ^ (ε 0).toNat * (sv 1 : ℂ) ^ m) *
          (((Matrix.det ((k : RealG 2) : RM 2) : ℝ) : ℂ) ^ (ε 0).toNat *
            ((((k : RealG 2) : RM 2) 1 1 : ℂ) +
              Complex.I * (((k : RealG 2) : RM 2) 1 0 : ℂ)) ^ m) := by ring
    _ = _ := by rw [hs1_pow]

def mode2 (ε : Fin 2 → Bool) (m : ℤ) (hm : m % 2 = (relParity ε 0 : ℤ)) : IndSpace 2 ε where
  toFun := mode2Fun ε m
  smooth := isSmoothK_mode2Fun ε m
  signEquiv := signEquiv_mode2Fun ε m hm

def parityOfInt (m : ℤ) : ℕ := Int.natAbs (m % 2)

theorem parityOfInt_le_one (m : ℤ) : parityOfInt m ≤ 1 := by
  unfold parityOfInt
  have h1 : 0 ≤ m % 2 := Int.emod_nonneg m (by norm_num)
  have h2 : m % 2 < 2 := Int.emod_lt_of_pos m (by norm_num)
  omega

theorem parityOfInt_cast (m : ℤ) : (parityOfInt m : ℤ) = m % 2 := by
  unfold parityOfInt
  exact Int.natAbs_of_nonneg (Int.emod_nonneg m (by norm_num))

theorem parityOfInt_add_two (m : ℤ) : parityOfInt (m + 2) = parityOfInt m := by
  unfold parityOfInt; simp

theorem parityOfInt_eq_relParity {ε : Fin 2 → Bool} {m : ℤ} (hm : m % 2 = (relParity ε 0 : ℤ)) :
    parityOfInt m = relParity ε 0 := by
  unfold parityOfInt; rw [hm]; exact Int.natAbs_natCast _

def epsOfInt (m : ℤ) : Fin 2 → Bool := fun i => if i = 0 then false else decide (m % 2 = 1)

theorem relParity_epsOfInt (m : ℤ) : relParity (epsOfInt m) 0 = parityOfInt m := by
  have h1 : 0 ≤ m % 2 := Int.emod_nonneg m (by norm_num)
  have h2 : m % 2 < 2 := Int.emod_lt_of_pos m (by norm_num)
  have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
  have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
  unfold relParity pairParity parityOfInt
  rw [hj0, hj1]
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [epsOfInt, ↓reduceIte, h10]
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h <;> simp [h]

def lambdaTilde (m : ℤ) (s : ℂ) : ℂ :=
  intertwineNorm (n := 2) (0 : Fin 1) (parityOfInt m) s (mode2Fun (epsOfInt m) m) 1

theorem differentiable_lambdaTilde (m : ℤ) : Differentiable ℂ (lambdaTilde m) :=
  differentiable_intertwineNorm (n := 2) (0 : Fin 1) (parityOfInt_le_one m) (isSmoothK_mode2Fun (epsOfInt m) m) 1

theorem lambdaTilde_eq_integral (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    lambdaTilde m s = (Complex.Gammaℝ (s + (parityOfInt m : ℂ)))⁻¹ *
      ∫ x : ℝ, Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
        Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) := by
  unfold lambdaTilde
  let ν : Fin 2 → ℂ := ![s, 0]
  have hν : ν (j0 (n := 2) (0 : Fin 1)) - ν (j1 (n := 2) (0 : Fin 1)) = s := by simp [ν, j0, j1]
  have hre : 0 < (ν (j0 (n := 2) (0 : Fin 1)) - ν (j1 (n := 2) (0 : Fin 1))).re := by rwa [hν]
  have hm : m % 2 = (relParity (epsOfInt m) 0 : ℤ) := by
    rw [relParity_epsOfInt, parityOfInt_cast]
  have h := intertwineNorm_eq_integral (ν := ν) (0 : Fin 1) hre
    (isSmoothK_mode2Fun (epsOfInt m) m) (signEquiv_mode2Fun (epsOfInt m) m hm) 1
  rw [hν, relParity_epsOfInt] at h
  rw [h]
  congr 1; congr 1; funext x
  rw [indExt_emb2_w2'_u2 (0 : Fin 1) ν _ x 1, hν, emb2K_zero_two, mul_one, mode2Fun_rot2K]

theorem relParity_permAct_zero (ε : Fin 2 → Bool) :
    relParity (permAct (sPerm (n := 2) (0 : Fin 1)) ε) 0 = relParity ε 0 := by
  have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
  have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
  unfold relParity pairParity permAct sPerm
  rw [hj0, hj1]
  simp only [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  cases ε 0 <;> cases ε 1 <;> rfl

theorem intertwineNormOp_mode2 (ε : Fin 2 → Bool) (m : ℤ) (hm : m % 2 = (relParity ε 0 : ℤ))
    (ν : Fin 2 → ℂ) :
    intertwineNormOp (0 : Fin 1) ν (mode2 ε m hm) =
      lambdaTilde m (ν 0 - ν 1) • mode2 (permAct (sPerm (0 : Fin 1)) ε) m (by rwa [relParity_permAct_zero]) := by
  have hrot : ∀ θ : ℝ,
      (intertwineNormOp (0 : Fin 1) ν (mode2 ε m hm)).toFun (rot2K θ) =
        lambdaTilde m (ν 0 - ν 1) * mode2Fun (permAct (sPerm (0 : Fin 1)) ε) m (rot2K θ) := by
    intro θ
    change intertwineNorm (n := 2) (0 : Fin 1) (relParity ε 0) (ν (j0 (n := 2) (0 : Fin 1)) - ν (j1 (n := 2) (0 : Fin 1)))
        (mode2Fun ε m) (rot2K θ) =
      lambdaTilde m (ν 0 - ν 1) * mode2Fun (permAct (sPerm (0 : Fin 1)) ε) m (rot2K θ)
    have hj0 : j0 (n := 2) (0 : Fin 1) = 0 := rfl
    have hj1 : j1 (n := 2) (0 : Fin 1) = 1 := rfl
    rw [hj0, hj1]
    have heq_fun : (fun s : ℂ => intertwineNorm (n := 2) (0 : Fin 1) (relParity ε 0) s (mode2Fun ε m) (rot2K θ)) =
        fun s => lambdaTilde m s * mode2Fun (permAct (sPerm (0 : Fin 1)) ε) m (rot2K θ) := by
      refine eq_of_differentiable_of_re_pos
        (differentiable_intertwineNorm (n := 2) (0 : Fin 1) (relParity_le_one ε 0) (isSmoothK_mode2Fun ε m) (rot2K θ))
        ((differentiable_lambdaTilde m).mul_const _) ?_
      intro s hs
      let νs : Fin 2 → ℂ := ![s, 0]
      have hνs : νs (j0 (n := 2) (0 : Fin 1)) - νs (j1 (n := 2) (0 : Fin 1)) = s := by simp [νs, j0, j1]
      have hre : 0 < (νs (j0 (n := 2) (0 : Fin 1)) - νs (j1 (n := 2) (0 : Fin 1))).re := by rwa [hνs]
      have hL := intertwineNorm_eq_integral (ν := νs) (0 : Fin 1) hre
        (isSmoothK_mode2Fun ε m) (signEquiv_mode2Fun ε m hm) (rot2K θ)
      rw [hνs] at hL
      rw [hL, lambdaTilde_eq_integral m hs, parityOfInt_eq_relParity hm, mul_assoc,
        ← MeasureTheory.integral_mul_const]
      congr 1; congr 1; funext x
      rw [indExt_emb2_w2'_u2 (0 : Fin 1) νs _ x (rot2K θ), hνs, emb2K_zero_two,
        rot2K_mul, mode2Fun_rot2K, mode2Fun_rot2K]
      have hex : Complex.exp ((m : ℂ) * ((arccotR x + θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hex]; ring
    exact congrFun heq_fun (ν 0 - ν 1)
  ext k
  obtain ⟨θ, rfl | rfl⟩ := ksub2_eq_rot2K_or_d2Neg0K k
  · exact hrot θ
  · have hd : ((d2Neg0K : RealG 2) : RM 2) = Matrix.diagonal ![-1, 1] := by
      ext i l; fin_cases i <;> fin_cases l <;> simp [d2Neg0K, d2Neg0Mat]
    have hse := (intertwineNormOp (0 : Fin 1) ν (mode2 ε m hm)).signEquiv d2Neg0K ![-1, 1] hd (rot2K θ)
    have hse2 := (mode2 (permAct (sPerm (0 : Fin 1)) ε) m (by rwa [relParity_permAct_zero])).signEquiv
      d2Neg0K ![-1, 1] hd (rot2K θ)
    change (intertwineNormOp (0 : Fin 1) ν (mode2 ε m hm)).toFun (d2Neg0K * rot2K θ) =
      lambdaTilde m (ν 0 - ν 1) * (mode2 (permAct (sPerm (0 : Fin 1)) ε) m _).toFun (d2Neg0K * rot2K θ)
    rw [hse, hse2, hrot θ]
    dsimp only [mode2]
    ring

private theorem integrableOn_bessel_kernel (a : ℝ) {b : ℝ} (hb0 : 0 ≤ b) :
    IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ b) (Set.Ioi 0) := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpi1 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hcont : ContinuousOn (fun t : ℝ => t ^ a * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ b) (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ a) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (Set.mem_Ioi.mp ht).ne'
    have h2 : ContinuousOn (fun t : ℝ => Real.exp (-t - Real.pi ^ 2 / t)) (Set.Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id fun t ht => (Set.mem_Ioi.mp ht).ne'))
    have h3 : ContinuousOn (fun t : ℝ => |Real.log t| ^ b) (Set.Ioi 0) :=
      (continuous_abs.comp_continuousOn (Real.continuousOn_log.mono fun t ht => (Set.mem_Ioi.mp ht).ne')).rpow_const
        fun _ _ => Or.inr hb0
    exact (h1.mul h2).mul h3
  have hI1 : IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ b) (Set.Ioi 1) := by
    have hexp_dom : IntegrableOn (fun t : ℝ => Real.exp (-t / 2)) (Set.Ioi 1) := by
      have h := integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0) (1 : ℝ)
      exact h.congr_fun (fun t _ => by dsimp only; congr 1; ring) measurableSet_Ioi
    set c : ℝ := max 0 a + b
    set m : ℕ := Nat.floor c + 1
    have hcm : c ≤ (m : ℝ) := by push_cast [m]; exact (Nat.lt_floor_add_one c).le
    refine (hexp_dom.const_mul ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (abs_nonneg _) _))]
    have hlog_le : |Real.log t| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg ht1)]; linarith [Real.log_le_sub_one_of_pos ht0]
    have hlb : |Real.log t| ^ b ≤ t ^ b := Real.rpow_le_rpow (abs_nonneg _) hlog_le hb0
    have hta : t ^ a ≤ t ^ (max 0 a) := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right 0 a)
    have hex : Real.exp (-t - Real.pi ^ 2 / t) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith [div_pos hpi2 ht0])
    have h2 : (t / 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (t / 2) :=
      Real.pow_div_factorial_le_exp (t / 2) (by positivity) m
    have h3 : t ^ m ≤ (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (t / 2) := by
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h2; linarith
    have hexp_eq : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_inv : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc t ^ a * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ b
        ≤ t ^ (max 0 a) * Real.exp (-t) * t ^ b :=
          mul_le_mul (mul_le_mul hta hex (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
            hlb (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = t ^ c * Real.exp (-t) := by rw [mul_right_comm, ← Real.rpow_add ht0]
      _ ≤ t ^ (m : ℝ) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 hcm) (Real.exp_pos _).le
      _ = t ^ m * (Real.exp (-t / 2) * Real.exp (-(t / 2))) := by rw [Real.rpow_natCast, hexp_eq]
      _ ≤ ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (t / 2)) * (Real.exp (-t / 2) * Real.exp (-(t / 2))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (-t / 2) * (Real.exp (t / 2) * Real.exp (-(t / 2))) := by ring
      _ = (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * Real.exp (-t / 2) := by rw [hexp_inv, mul_one]
  have hI0 : IntegrableOn (fun t : ℝ => t ^ a * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ b) (Set.Ioc 0 1) := by
    set c : ℝ := max 0 (-a) + b
    set m : ℕ := Nat.floor c + 1
    have hcm : c ≤ (m : ℝ) := by push_cast [m]; exact (Nat.lt_floor_add_one c).le
    refine (integrableOn_const (C := (Nat.factorial m : ℝ)) (by simp)).mono'
      ((hcont.mono fun t ht => ht.1).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hu1 : 1 ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1
    have hu0 : 0 < t⁻¹ := inv_pos.mpr ht0
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (abs_nonneg _) _))]
    have hlog_le : |Real.log t| ≤ t⁻¹ := by
      have hlogneg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
      rw [abs_of_nonpos hlogneg, ← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos hu0]
    have hlb : |Real.log t| ^ b ≤ (t⁻¹) ^ b := Real.rpow_le_rpow (abs_nonneg _) hlog_le hb0
    have hta : t ^ a ≤ (t⁻¹) ^ (max 0 (-a)) := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith [le_max_right (0 : ℝ) (-a)])
    have hex : Real.exp (-t - Real.pi ^ 2 / t) ≤ Real.exp (-(t⁻¹)) := by
      refine Real.exp_le_exp.mpr ?_
      have : t⁻¹ ≤ Real.pi ^ 2 / t := by rw [div_eq_mul_inv]; nlinarith [hu0]
      linarith
    have hfac : (t⁻¹) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (t⁻¹) :=
      Real.pow_div_factorial_le_exp t⁻¹ hu0.le m
    have hpow_le : (t⁻¹) ^ m * Real.exp (-(t⁻¹)) ≤ (Nat.factorial m : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hfac
      have hinv : Real.exp (t⁻¹) * Real.exp (-(t⁻¹)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (t⁻¹) ^ m * Real.exp (-(t⁻¹))
          ≤ ((Nat.factorial m : ℝ) * Real.exp (t⁻¹)) * Real.exp (-(t⁻¹)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (Nat.factorial m : ℝ) * (Real.exp (t⁻¹) * Real.exp (-(t⁻¹))) := by ring
        _ = (Nat.factorial m : ℝ) := by rw [hinv, mul_one]
    calc t ^ a * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ b
        ≤ (t⁻¹) ^ (max 0 (-a)) * Real.exp (-(t⁻¹)) * (t⁻¹) ^ b :=
          mul_le_mul (mul_le_mul hta hex (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))
            hlb (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (t⁻¹) ^ c * Real.exp (-(t⁻¹)) := by rw [mul_right_comm, ← Real.rpow_add hu0]
      _ ≤ (t⁻¹) ^ (m : ℝ) * Real.exp (-(t⁻¹)) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu1 hcm) (Real.exp_pos _).le
      _ = (t⁻¹) ^ m * Real.exp (-(t⁻¹)) := by rw [Real.rpow_natCast]
      _ ≤ (Nat.factorial m : ℝ) := hpow_le
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hI0.union hI1

def besselSym (β : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-β) *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))

theorem besselSym_neg (β : ℂ) : besselSym (-β) = besselSym β := by
  unfold besselSym
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos hpi
  let φ : ℝ → ℝ := fun u => Real.pi ^ 2 / u
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos hpi2 hu
    · intro ht; exact ⟨Real.pi ^ 2 / t, div_pos hpi2 ht, by field_simp [ht.ne']⟩
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun u₁ hu₁ u₂ hu₂ h => by
    simp only [φ] at h
    have hu1 : u₁ ≠ 0 := (Set.mem_Ioi.mp hu₁).ne'
    have hu2 : u₂ ≠ 0 := (Set.mem_Ioi.mp hu₂).ne'
    have hmul : Real.pi ^ 2 * u₂ = Real.pi ^ 2 * u₁ := by
      have := (div_eq_div_iff hu1 hu2).mp h; linarith
    exact (mul_left_cancel₀ hpi2.ne' hmul).symm
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-(Real.pi ^ 2 / u ^ 2)) (Set.Ioi 0) u := by
    intro u hu
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt φ (-(Real.pi ^ 2 / u ^ 2)) u := by
      have := (hasDerivAt_inv hu0).const_mul (Real.pi ^ 2)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
      · simp [φ, div_eq_mul_inv]
      · ring
    exact h1.hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t : ℝ => (t : ℂ) ^ (β - 1) * Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)))
  rw [himg] at hsub
  rw [hsub]
  have hrew : ∫ u in Set.Ioi (0 : ℝ),
        |-(Real.pi ^ 2 / u ^ 2)| •
          ((φ u : ℂ) ^ (β - 1) * Complex.exp (-(φ u : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (φ u : ℂ))) =
      ((Real.pi : ℂ) ^ (2 * β)) *
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (-β - 1) * Complex.exp (-(u : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    rw [abs_neg, abs_of_pos (div_pos hpi2 (sq_pos_of_pos hu0)), Complex.real_smul]
    simp only [φ, Complex.ofReal_div, Complex.ofReal_pow]
    have hcp1 : ((Real.pi : ℂ) ^ 2 / (u : ℂ)) ^ (β - 1) =
        ((Real.pi : ℂ) ^ 2) ^ (β - 1) * ((u : ℂ) ^ (-(β - 1))) := by
      rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hpi.ne'))
          (inv_ne_zero (by exact_mod_cast hu0.ne'))),
        Complex.cpow_def_of_ne_zero (pow_ne_zero 2 (by exact_mod_cast hpi.ne')),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hu0.ne'), ← Complex.exp_add]
      congr 1
      have hlog : Complex.log ((Real.pi : ℂ) ^ 2 * (u : ℂ)⁻¹) =
          Complex.log ((Real.pi : ℂ) ^ 2) - Complex.log (u : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          ← Complex.ofReal_log (by positivity), Real.log_mul hpi2.ne' (inv_pos.mpr hu0).ne',
          Real.log_inv, Complex.ofReal_add, Complex.ofReal_neg,
          Complex.ofReal_log hpi2.le, Complex.ofReal_log hu0.le]
        ring
      rw [hlog]; ring
    have hcp_pi : ((Real.pi : ℂ) ^ 2) ^ (β - 1) * (Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) ^ (2 * β) := by
      rw [Complex.cpow_def_of_ne_zero (pow_ne_zero 2 (by exact_mod_cast hpi.ne')),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hpi.ne'),
        ← Complex.ofReal_pow, ← Complex.ofReal_log hpi2.le, Real.log_pow, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_log hpi.le]
      have hsq : (Real.pi : ℂ) ^ 2 = Complex.exp (2 * Complex.log (Real.pi : ℂ)) := by
        rw [← Complex.ofReal_log hpi.le, show (2 : ℂ) * (Real.log Real.pi : ℂ) = (((2 : ℕ) * Real.log Real.pi : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Real.log_pow, Real.exp_log hpi2]; push_cast; rfl
      conv_lhs => rhs; rw [Complex.ofReal_pow, hsq]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcp_u : (u : ℂ) ^ (-(β - 1)) * ((u : ℂ) ^ 2)⁻¹ = (u : ℂ) ^ (-β - 1) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu0.ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hu0.ne'),
        ← Complex.ofReal_log hu0.le]
      have hinv2 : ((u : ℂ) ^ 2)⁻¹ = Complex.exp (-2 * (Real.log u : ℂ)) := by
        rw [show (-2 : ℂ) * (Real.log u : ℂ) = ((-((2 : ℕ) * Real.log u) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Real.exp_neg, ← Real.log_pow, Real.exp_log (sq_pos_of_pos hu0)]
        push_cast; rfl
      rw [hinv2, ← Complex.exp_add]; congr 1; ring
    have hexp_eq : -((Real.pi : ℂ) ^ 2 / (u : ℂ)) - (Real.pi : ℂ) ^ 2 / ((Real.pi : ℂ) ^ 2 / (u : ℂ)) =
        -(u : ℂ) - (Real.pi : ℂ) ^ 2 / (u : ℂ) := by
      have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      field_simp [hpc, huc]; ring
    rw [hcp1, hexp_eq, div_eq_mul_inv (Real.pi ^ 2 : ℂ) ((u : ℂ) ^ 2)]
    calc (Real.pi : ℂ) ^ 2 * ((u : ℂ) ^ 2)⁻¹ * (((Real.pi : ℂ) ^ 2) ^ (β - 1) * (u : ℂ) ^ (-(β - 1)) *
            Complex.exp (-(u : ℂ) - (Real.pi : ℂ) ^ 2 / (u : ℂ)))
        = (((Real.pi : ℂ) ^ 2) ^ (β - 1) * (Real.pi : ℂ) ^ 2) *
            ((u : ℂ) ^ (-(β - 1)) * ((u : ℂ) ^ 2)⁻¹) *
            Complex.exp (-(u : ℂ) - (Real.pi : ℂ) ^ 2 / (u : ℂ)) := by ring
      _ = (Real.pi : ℂ) ^ (2 * β) * ((u : ℂ) ^ (-β - 1) * Complex.exp (-(u : ℂ) - (Real.pi : ℂ) ^ 2 / (u : ℂ))) := by
          rw [hcp_pi, hcp_u]; ring
  rw [hrew, ← mul_assoc, neg_neg]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpi.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hpi.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hpi.ne'), ← Complex.exp_add]
  congr 1; ring

theorem differentiable_besselSym : Differentiable ℂ besselSym := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hpref : Differentiable ℂ (fun β : ℂ => (Real.pi : ℂ) ^ (-β)) := by
    have heq : (fun β : ℂ => (Real.pi : ℂ) ^ (-β)) = fun β => Complex.exp (Complex.log (Real.pi : ℂ) * (-β)) := by
      funext β; exact Complex.cpow_def_of_ne_zero hpi_ne (-β)
    rw [heq]
    exact Complex.differentiable_exp.comp (differentiable_id.neg.const_mul _)
  refine hpref.mul fun β₀ => ?_
  let F : ℂ → ℝ → ℂ := fun β t => (t : ℂ) ^ (β - 1) * Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun β t => (Real.log t : ℂ) * F β t
  let bound : ℝ → ℝ := fun t =>
    (t ^ (β₀.re - 2) * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ (1 : ℝ)) +
    (t ^ (β₀.re) * Real.exp (-t - Real.pi ^ 2 / t) * |Real.log t| ^ (1 : ℝ))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_bessel_kernel (β₀.re - 2) zero_le_one).add (integrableOn_bessel_kernel β₀.re zero_le_one)
  have hF_meas : ∀ β : ℂ, AEStronglyMeasurable (F β) (volume.restrict (Set.Ioi 0)) := by
    intro β
    have hc : ContinuousOn (F β) (Set.Ioi 0) := by
      have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (β - 1)) (Set.Ioi 0) := by
        have h : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (β - 1))
            (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (β - 1))) (Set.Ioi 0) := by
          intro t ht
          dsimp only
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Set.mem_Ioi.mp ht).ne'),
            ← Complex.ofReal_log (Set.mem_Ioi.mp ht).le]
        exact (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun t ht => (Set.mem_Ioi.mp ht).ne')).mul continuousOn_const)).congr h
      have h2 : ContinuousOn (fun t : ℝ => Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) (Set.Ioi 0) :=
        Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.continuousOn.neg).sub
            (continuousOn_const.div Complex.continuous_ofReal.continuousOn fun t ht => by exact_mod_cast (Set.mem_Ioi.mp ht).ne'))
      exact h1.mul h2
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F β₀) (volume.restrict (Set.Ioi 0)) := by
    have hdom := integrableOn_bessel_kernel (β₀.re - 1) le_rfl
    refine hdom.mono' (hF_meas β₀) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := ht
    simp only [F, norm_mul, Real.rpow_zero, mul_one]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re, Complex.norm_exp]
    have hre : (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)).re = -t - Real.pi ^ 2 / t := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [hre]
  have hF'_meas : AEStronglyMeasurable (F' β₀) (volume.restrict (Set.Ioi 0)) := by
    have hl : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => (Set.mem_Ioi.mp ht).ne')
    exact (hl.aestronglyMeasurable measurableSet_Ioi).mul (hF_meas β₀)
  have hd : HasDerivAt (fun β => ∫ t in Set.Ioi (0 : ℝ), F β t) (∫ t in Set.Ioi (0 : ℝ), F' β₀ t) β₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds β₀ zero_lt_one)
      (F := F) (F' := F') (bound := bound) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_).2
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht β hβ => ?_
      have ht0 : 0 < t := ht
      have hre_bd : β₀.re - 1 ≤ β.re ∧ β.re ≤ β₀.re + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hβ
        have h1 := (Complex.abs_re_le_norm (β - β₀)).trans hβ.le
        rw [Complex.sub_re, abs_le] at h1
        exact ⟨by linarith, by linarith⟩
      simp only [F', F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re, Complex.norm_exp]
      have hre : (- (t : ℂ)).re - (((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)).re = -t - Real.pi ^ 2 / t := by
        rw [← Complex.sub_re, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.ofReal_re]
      rw [hre]
      have htp : t ^ (β.re - 1) ≤ t ^ (β₀.re - 2) + t ^ β₀.re := by
        by_cases ht1 : 1 ≤ t
        · exact (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg ht0.le _))
        · exact (Real.rpow_le_rpow_of_exponent_ge ht0 (le_of_not_ge ht1) (by linarith)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg ht0.le _))
      calc |Real.log t| * (t ^ (β.re - 1) * Real.exp (-t - Real.pi ^ 2 / t))
          ≤ |Real.log t| * ((t ^ (β₀.re - 2) + t ^ β₀.re) * Real.exp (-t - Real.pi ^ 2 / t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp (Real.exp_pos _).le) (abs_nonneg _)
        _ = bound t := by simp only [bound, Real.rpow_one]; ring
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht β _ => ?_
      have ht0 : 0 < t := ht
      have hcp : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w - 1)) ((Real.log t : ℂ) * (t : ℂ) ^ (β - 1)) β := by
        have heq : (fun w : ℂ => (t : ℂ) ^ (w - 1)) = fun w => Complex.exp ((Real.log t : ℂ) * (w - 1)) := by
          funext w
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht0.ne'), ← Complex.ofReal_log ht0.le]
        rw [heq]
        have hlin : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (w - 1)) (Real.log t : ℂ) β := by
          simpa using ((hasDerivAt_id β).sub_const (1 : ℂ)).const_mul (Real.log t : ℂ)
        have hex := hlin.cexp
        refine hex.congr_deriv ?_
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht0.ne'), ← Complex.ofReal_log ht0.le]; ring
      refine (hcp.mul_const _).congr_deriv ?_
      simp only [F', F]; ring
  exact hd.differentiableAt

private theorem gamma_mul_rpow_neg {α : ℂ} (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) :
    Complex.Gamma α * Complex.exp (-α * (Real.log c : ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (α - 1) := by
  rw [Complex.Gamma_eq_integral hα, Complex.GammaIntegral]
  let φ : ℝ → ℝ := fun t => c * t
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hc ht
    · intro hu; exact ⟨u / c, div_pos hu hc, mul_div_cancel₀ u hc.ne'⟩
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun t₁ _ t₂ _ h => mul_left_cancel₀ hc.ne' h
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ c (Set.Ioi 0) t := fun t _ => by
    have : HasDerivAt φ c t := by simpa [φ] using (hasDerivAt_id t).const_mul c
    exact this.hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ => (Real.exp (-u) : ℂ) * (u : ℂ) ^ (α - 1))
  rw [himg] at hsub
  rw [hsub, ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  rw [abs_of_pos hc, Complex.real_smul]
  simp only [φ]
  have hcp : ((c * t : ℝ) : ℂ) ^ (α - 1) = (c : ℂ) ^ (α - 1) * (t : ℂ) ^ (α - 1) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (mul_pos hc ht0).ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast ht0.ne'), ← Complex.exp_add,
      ← Complex.ofReal_log (mul_pos hc ht0).le, ← Complex.ofReal_log hc.le, ← Complex.ofReal_log ht0.le,
      Real.log_mul hc.ne' ht0.ne', Complex.ofReal_add]
    congr 1; ring
  have hc_cancel : (c : ℂ) * (c : ℂ) ^ (α - 1) * Complex.exp (-α * (Real.log c : ℂ)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ← Complex.ofReal_log hc.le]
    have hc1 : (c : ℂ) = Complex.exp (Real.log c : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hc]
    conv_lhs => left; left; rw [hc1]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have : (Real.log c : ℂ) + (Real.log c : ℂ) * (α - 1) + -α * (Real.log c : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  rw [hcp]
  calc (c : ℂ) * ((Real.exp (-(c * t)) : ℂ) * ((c : ℂ) ^ (α - 1) * (t : ℂ) ^ (α - 1))) *
        Complex.exp (-α * (Real.log c : ℂ))
      = ((c : ℂ) * (c : ℂ) ^ (α - 1) * Complex.exp (-α * (Real.log c : ℂ))) *
          ((Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (α - 1)) := by
          have : -(c * t) = -c * t := by ring
          rw [this]; ring
    _ = (Real.exp (-c * t) : ℂ) * (t : ℂ) ^ (α - 1) := by rw [hc_cancel, one_mul]

private theorem integral_x_gaussian_fourier {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) =
      (-(Real.pi : ℂ) * Complex.I / (t : ℂ)) * (((Real.pi : ℂ) / (t : ℂ)) ^ ((1 : ℂ) / 2) *
        Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) := by
  let g : ℝ → ℂ := fun x => Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2)
  let g' : ℝ → ℂ := fun x => (-2 * (t : ℂ)) * ((x : ℂ) * g x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => -(t : ℂ) * (y : ℂ) ^ 2) (-2 * (t : ℂ) * (x : ℂ)) x := by
      have h := (((hasDerivAt_id x).ofReal_comp).fun_pow 2).const_mul (-(t : ℂ))
      refine h.congr_deriv ?_; simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.ofReal_one]; ring
    refine h1.cexp.congr_deriv ?_; simp only [g, g']; ring
  have hg'_cont : Continuous g' := by
    have hc : Continuous g := Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
    exact continuous_const.mul (Complex.continuous_ofReal.mul hc)
  have hg_int : Integrable g := by
    have h := integrable_exp_neg_mul_sq ht
    have hcont : Continuous g := Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
    refine h.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, Complex.norm_exp]
    have hre : (-(t : ℂ) * (x : ℂ) ^ 2).re = -t * x ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
  have hg'_int : Integrable g' := by
    have hdom : Integrable (fun x : ℝ => (2 * t) * ((1 + x ^ 2) * Real.exp (-(t * x ^ 2)))) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-(t / 2 * x ^ 2))) :=
        (integrable_exp_neg_mul_sq (by linarith : 0 < t / 2)).congr (Filter.Eventually.of_forall fun x => by
          dsimp only; congr 1; ring)
      refine (h1.const_mul ((2 * t) * (1 + 2 / t))).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : t / 2 * x ^ 2 ≤ Real.exp (t / 2 * x ^ 2) := by
        have := Real.add_one_le_exp (t / 2 * x ^ 2); linarith
      have hx2 : x ^ 2 ≤ (2 / t) * Real.exp (t / 2 * x ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / t by positivity)
        have : (2 / t) * (t / 2 * x ^ 2) = x ^ 2 := by field_simp [ht.ne']
        linarith
      have h1e : (1 : ℝ) ≤ Real.exp (t / 2 * x ^ 2) := Real.one_le_exp (by positivity)
      have hexp_eq : Real.exp (-(t * x ^ 2)) = Real.exp (-(t / 2 * x ^ 2)) * Real.exp (-(t / 2 * x ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv : Real.exp (t / 2 * x ^ 2) * Real.exp (-(t / 2 * x ^ 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (2 * t) * ((1 + x ^ 2) * Real.exp (-(t * x ^ 2)))
          ≤ (2 * t) * (((1 + 2 / t) * Real.exp (t / 2 * x ^ 2)) *
              (Real.exp (-(t / 2 * x ^ 2)) * Real.exp (-(t / 2 * x ^ 2)))) := by
            rw [← hexp_eq]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
            linarith
        _ = (2 * t) * (1 + 2 / t) * Real.exp (-(t / 2 * x ^ 2)) *
              (Real.exp (t / 2 * x ^ 2) * Real.exp (-(t / 2 * x ^ 2))) := by ring
        _ = (2 * t) * (1 + 2 / t) * Real.exp (-(t / 2 * x ^ 2)) := by rw [hinv, mul_one]
    refine hdom.mono' hg'_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp only [g', g, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Complex.norm_exp]
    have hre : (-(t : ℂ) * (x : ℂ) ^ 2).re = -(t * x ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hre]
    have hxle : |x| ≤ 1 + x ^ 2 := by
      rcases le_or_gt |x| 1 with h | h
      · linarith [sq_nonneg x]
      · have : |x| ≤ |x| ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
    have : 2 * t * (|x| * Real.exp (-(t * x ^ 2))) ≤ 2 * t * ((1 + x ^ 2) * Real.exp (-(t * x ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxle (Real.exp_pos _).le) (by positivity)
    linarith
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => t * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).const_mul_atTop ht
    have hex : Tendsto (fun x : ℝ => Real.exp (-(t * x ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun x => ?_) hex
    simp only [g, Complex.norm_exp]
    have hre : (-(t : ℂ) * (x : ℂ) ^ 2).re = -(t * x ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hre]
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => t * (-x) ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).const_mul_atTop ht
    have hex : Tendsto (fun x : ℝ => Real.exp (-(t * x ^ 2))) atBot (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).congr fun x => by simp
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun x => ?_) hex
    simp only [g, Complex.norm_exp]
    have hre : (-(t : ℂ) * (x : ℂ) ^ 2).re = -(t * x ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hre]
  have hibp := integral_ibp_exp_fourier (ξ := 1) one_ne_zero hg_deriv hg'_cont hg_int hg'_int hg_top hg_bot
  simp only [Complex.ofReal_one, mul_one] at hibp
  have hg_eval : ∫ x : ℝ, g x * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) =
      ((Real.pi : ℂ) / (t : ℂ)) ^ ((1 : ℂ) / 2) * Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)) := by
    have hfg := fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht) (-(2 * Real.pi : ℂ))
    have hrew : (fun x : ℝ => Complex.exp (Complex.I * -(2 * (Real.pi : ℂ)) * (x : ℂ)) *
          Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2)) =
        fun x : ℝ => g x * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) := by
      funext x; simp only [g]; rw [mul_comm]; congr 2; ring
    rw [hrew] at hfg
    rw [hfg]
    congr 2; push_cast; ring
  have hpull : ∫ x : ℝ, g' x * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) =
      (-2 * (t : ℂ)) * ∫ x : ℝ, (x : ℂ) * g x * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; simp only [g']; ring
  rw [hg_eval, hpull] at hibp
  have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hc_eq : (2 * Real.pi * Complex.I)⁻¹ * (-2 * (t : ℂ)) = -(t : ℂ) / (Real.pi * Complex.I) := by
    field_simp [hpi_ne, Complex.I_ne_zero, h2_ne]
  rw [← mul_assoc, hc_eq] at hibp
  have hsol := congrArg (fun z : ℂ => (-(Real.pi : ℂ) * Complex.I / (t : ℂ)) * z) hibp.symm
  rw [← mul_assoc] at hsol
  have hcancel : (-(Real.pi : ℂ) * Complex.I / (t : ℂ)) * (-(t : ℂ) / (Real.pi * Complex.I)) = 1 := by
    field_simp [ht_ne, hpi_ne, Complex.I_ne_zero]
  rw [hcancel, one_mul] at hsol
  exact hsol

private theorem schwinger_one_add_sq {α : ℂ} (hα : 1 / 2 < α.re) (ξ : ℝ) :
    Complex.Gamma α *
        ∫ x : ℝ, Complex.exp (-α * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
      (Real.sqrt Real.pi : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 3 / 2) *
          Complex.exp (-(t : ℂ) - ((Real.pi * ξ) ^ 2 : ℝ) / (t : ℂ)) := by
  have hα0 : 0 < α.re := by linarith
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    simp only [e, Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hLHS : Complex.Gamma α *
      ∫ x : ℝ, Complex.exp (-α * (Real.log (1 + x ^ 2) : ℂ)) * e x =
      ∫ x : ℝ, ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-(1 + x ^ 2) * t) : ℂ) * (t : ℂ) ^ (α - 1) * e x := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    rw [← mul_assoc, gamma_mul_rpow_neg hα0 (by positivity : (0 : ℝ) < 1 + x ^ 2),
      ← MeasureTheory.integral_mul_const]
  rw [hLHS]
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let G : ℝ × ℝ → ℂ := fun p => (Real.exp (-(1 + p.1 ^ 2) * p.2) : ℂ) * (p.2 : ℂ) ^ (α - 1) * e p.1
  have hG_int : Integrable G (volume.prod μt) := by
    have hmeas : AEStronglyMeasurable G (volume.prod μt) := by
      have hcont : ContinuousOn G (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => (Real.exp (-(1 + p.1 ^ 2) * p.2) : ℂ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          fun_prop
        have h2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (α - 1)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          have heq : Set.EqOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (α - 1))
              (fun p : ℝ × ℝ => Complex.exp ((Real.log p.2 : ℂ) * (α - 1))) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
            intro p hp
            dsimp only
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Set.mem_Ioi.mp hp.2).ne'),
              ← Complex.ofReal_log (Set.mem_Ioi.mp hp.2).le]
          exact (Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.comp continuousOn_snd fun p hp => (Set.mem_Ioi.mp hp.2).ne')).mul
              continuousOn_const)).congr heq
        have h3 : ContinuousOn (fun p : ℝ × ℝ => e p.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          unfold e; fun_prop
        exact (h1.mul h2).mul h3
      have hμ_ae : ∀ᵐ p ∂(volume.prod μt), p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
        change ∀ᵐ p ∂(volume.prod μt), ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) p
        rw [Measure.ae_prod_iff_ae_ae ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))]
        refine Filter.Eventually.of_forall fun _ => ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun t ht => ⟨Set.mem_univ _, ht⟩
      have h := hcont.aestronglyMeasurable (μ := volume.prod μt)
        ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))
      rwa [Measure.restrict_eq_self_of_ae_mem hμ_ae] at h
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht0 : 0 < t := ht
      have hdom : Integrable (fun x : ℝ => (Real.exp (-t) * t ^ (α.re - 1)) * Real.exp (-(t * x ^ 2))) :=
        ((integrable_exp_neg_mul_sq ht0).congr (Filter.Eventually.of_forall fun x => by
          dsimp only; congr 1; ring)).const_mul _
      refine hdom.mono' (by dsimp only [G, e]; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      simp only [G, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
      have hexp : Real.exp (-(1 + x ^ 2) * t) = Real.exp (-t) * Real.exp (-(t * x ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring_nf; exact le_rfl
    · have hfn : Set.EqOn (fun t : ℝ => ∫ x : ℝ, ‖G (x, t)‖)
          (fun t : ℝ => Real.sqrt Real.pi * (Real.exp (-t) * t ^ (α.re - 3 / 2))) (Set.Ioi 0) := by
        intro t ht
        have ht0 : 0 < t := ht
        have hrew : (fun x : ℝ => ‖G (x, t)‖) = fun x : ℝ => (Real.exp (-t) * t ^ (α.re - 1)) * Real.exp (-t * x ^ 2) := by
          funext x
          simp only [G, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
          have hexp : Real.exp (-(1 + x ^ 2) * t) = Real.exp (-t) * Real.exp (-t * x ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        dsimp only
        rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian t, Real.sqrt_div Real.pi_pos.le]
        have hsqrt : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]
        rw [div_eq_mul_inv, hsqrt]
        calc Real.exp (-t) * t ^ (α.re - 1) * (Real.sqrt Real.pi * t ^ (-(1 / 2 : ℝ)))
            = Real.sqrt Real.pi * (Real.exp (-t) * (t ^ (α.re - 1) * t ^ (-(1 / 2 : ℝ)))) := by ring
          _ = Real.sqrt Real.pi * (Real.exp (-t) * t ^ (α.re - 3 / 2)) := by
              rw [← Real.rpow_add ht0]; congr 3; ring
      have hgam : IntegrableOn (fun t : ℝ => Real.sqrt Real.pi * (Real.exp (-t) * t ^ (α.re - 3 / 2))) (Set.Ioi 0) := by
        have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((α.re - 1 / 2) - 1)) (Set.Ioi 0) :=
          Real.GammaIntegral_convergent (by linarith : 0 < α.re - 1 / 2)
        exact MeasureTheory.IntegrableOn.congr_fun (h1.const_mul (Real.sqrt Real.pi))
          (fun t _ => by
            have he : α.re - 1 / 2 - 1 = α.re - 3 / 2 := by ring
            rw [he]) measurableSet_Ioi
      exact hgam.congr_fun (fun t ht => (hfn ht).symm) measurableSet_Ioi
  rw [MeasureTheory.integral_integral_swap hG_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hinner : ∫ x : ℝ, (Real.exp (-(1 + x ^ 2) * t) : ℂ) * (t : ℂ) ^ (α - 1) * e x =
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (α - 1) *
        ∫ x : ℝ, Complex.exp (Complex.I * (-(2 * Real.pi * (ξ : ℂ))) * (x : ℂ)) *
          Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    have hexp : (Real.exp (-(1 + x ^ 2) * t) : ℂ) =
        (Real.exp (-t) : ℂ) * Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) := by
      have : -(1 + x ^ 2) * t = -t + -(t * x ^ 2) := by ring
      rw [this, Real.exp_add, Complex.ofReal_mul]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hexp]; simp only [e]
    have harg : Complex.I * -(2 * (Real.pi : ℂ) * (ξ : ℂ)) * (x : ℂ) =
        -(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by ring
    rw [harg]; ring
  rw [hinner, fourierIntegral_gaussian (b := (t : ℂ)) (by simpa using ht0) (-(2 * Real.pi * (ξ : ℂ)))]
  have hsqrt : ((Real.pi : ℂ) / (t : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
        (inv_ne_zero (by exact_mod_cast ht0.ne'))),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast ht0.ne'),
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_log (by positivity),
      Real.log_mul Real.pi_ne_zero (inv_pos.mpr ht0).ne', Real.log_inv,
      Complex.ofReal_add, Complex.ofReal_neg, add_mul, Complex.exp_add,
      ← Complex.ofReal_log ht0.le]
    have hsp : Complex.exp ((Real.log Real.pi : ℂ) * (1 / 2)) = (Real.sqrt Real.pi : ℂ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hsp]; congr 2; ring
  have htpow : (t : ℂ) ^ (α - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ) ^ (α - 3 / 2) := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast ht0.ne')]; congr 1; ring
  have hexp_comb : (Real.exp (-t) : ℂ) * Complex.exp (-(-(2 * (Real.pi : ℂ) * (ξ : ℂ))) ^ 2 / (4 * (t : ℂ))) =
      Complex.exp (-(t : ℂ) - ((Real.pi * ξ) ^ 2 : ℝ) / (t : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    push_cast; field_simp [ht_ne]; ring
  rw [hsqrt]
  calc (Real.exp (-t) : ℂ) * (t : ℂ) ^ (α - 1) *
        ((Real.sqrt Real.pi : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)) *
          Complex.exp (-(-(2 * (Real.pi : ℂ) * (ξ : ℂ))) ^ 2 / (4 * (t : ℂ))))
      = (Real.sqrt Real.pi : ℂ) * ((t : ℂ) ^ (α - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ))) *
          ((Real.exp (-t) : ℂ) * Complex.exp (-(-(2 * (Real.pi : ℂ) * (ξ : ℂ))) ^ 2 / (4 * (t : ℂ)))) := by ring
    _ = (Real.sqrt Real.pi : ℂ) * ((t : ℂ) ^ (α - 3 / 2) *
          Complex.exp (-(t : ℂ) - ((Real.pi * ξ) ^ 2 : ℝ) / (t : ℂ))) := by
        rw [htpow, hexp_comb]; ring

private theorem schwinger_x_one_add_sq {α : ℂ} (hα : 1 < α.re) :
    Complex.Gamma α *
        ∫ x : ℝ, (x : ℂ) * Complex.exp (-α * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) =
      (-(Real.pi : ℂ) * Complex.I * (Real.sqrt Real.pi : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 5 / 2) *
          Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)) := by
  have hα0 : 0 < α.re := by linarith
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    simp only [e, Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hLHS : Complex.Gamma α *
      ∫ x : ℝ, (x : ℂ) * Complex.exp (-α * (Real.log (1 + x ^ 2) : ℂ)) * e x =
      ∫ x : ℝ, ∫ t in Set.Ioi (0 : ℝ),
        (x : ℂ) * (Real.exp (-(1 + x ^ 2) * t) : ℂ) * (t : ℂ) ^ (α - 1) * e x := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    have hpull : Complex.Gamma α * ((x : ℂ) * Complex.exp (-α * (Real.log (1 + x ^ 2) : ℂ)) * e x) =
        (x : ℂ) * (Complex.Gamma α * Complex.exp (-α * (Real.log (1 + x ^ 2) : ℂ))) * e x := by ring
    rw [hpull, gamma_mul_rpow_neg hα0 (by positivity : (0 : ℝ) < 1 + x ^ 2),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
    congr 1; funext t; ring
  rw [hLHS]
  let μt : Measure ℝ := volume.restrict (Set.Ioi 0)
  let G : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * (Real.exp (-(1 + p.1 ^ 2) * p.2) : ℂ) * (p.2 : ℂ) ^ (α - 1) * e p.1
  have hG_int : Integrable G (volume.prod μt) := by
    have hmeas : AEStronglyMeasurable G (volume.prod μt) := by
      have hcont : ContinuousOn G (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * (Real.exp (-(1 + p.1 ^ 2) * p.2) : ℂ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          fun_prop
        have h2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (α - 1)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          have heq : Set.EqOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (α - 1))
              (fun p : ℝ × ℝ => Complex.exp ((Real.log p.2 : ℂ) * (α - 1))) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
            intro p hp
            dsimp only
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Set.mem_Ioi.mp hp.2).ne'),
              ← Complex.ofReal_log (Set.mem_Ioi.mp hp.2).le]
          exact (Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.comp continuousOn_snd fun p hp => (Set.mem_Ioi.mp hp.2).ne')).mul
              continuousOn_const)).congr heq
        have h3 : ContinuousOn (fun p : ℝ × ℝ => e p.1) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          unfold e; fun_prop
        exact (h1.mul h2).mul h3
      have hμ_ae : ∀ᵐ p ∂(volume.prod μt), p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
        change ∀ᵐ p ∂(volume.prod μt), ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) p
        rw [Measure.ae_prod_iff_ae_ae ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))]
        refine Filter.Eventually.of_forall fun _ => ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun t ht => ⟨Set.mem_univ _, ht⟩
      have h := hcont.aestronglyMeasurable (μ := volume.prod μt)
        ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))
      rwa [Measure.restrict_eq_self_of_ae_mem hμ_ae] at h
    have hint_abs_x : ∀ t : ℝ, 0 < t →
        Integrable (fun x : ℝ => |x| * Real.exp (-(t * x ^ 2))) ∧
          ∫ x : ℝ, |x| * Real.exp (-(t * x ^ 2)) = t⁻¹ := by
      intro t ht0
      have hpos_int : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(t * x ^ 2)) = (2 * t)⁻¹ := by
        have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 * t)⁻¹ * Real.exp (-(t * y ^ 2)))
            (x * Real.exp (-(t * x ^ 2))) x := fun x _ => by
          have h1 : HasDerivAt (fun y : ℝ => -(t * y ^ 2)) (-(2 * t * x)) x := by
            have := ((hasDerivAt_id x).fun_pow 2).const_mul t |>.fun_neg
            refine this.congr_deriv ?_; simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          refine (h1.exp.const_mul (-(2 * t)⁻¹)).congr_deriv ?_
          field_simp [ht0.ne']
        have htop : Tendsto (fun y : ℝ => -(2 * t)⁻¹ * Real.exp (-(t * y ^ 2))) atTop (𝓝 0) := by
          have hsq : Tendsto (fun y : ℝ => t * y ^ 2) atTop atTop :=
            (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).const_mul_atTop ht0
          simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul (-(2 * t)⁻¹)
        have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
          (fun x hx => mul_nonneg (Set.mem_Ioi.mp hx).le (Real.exp_pos _).le) htop
        simpa using h
      have hIoi : IntegrableOn (fun x : ℝ => |x| * Real.exp (-(t * x ^ 2))) (Set.Ioi 0) := by
        have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2 * t)⁻¹ * Real.exp (-(t * y ^ 2)))
            (x * Real.exp (-(t * x ^ 2))) x := fun x _ => by
          have h1 : HasDerivAt (fun y : ℝ => -(t * y ^ 2)) (-(2 * t * x)) x := by
            have := ((hasDerivAt_id x).fun_pow 2).const_mul t |>.fun_neg
            refine this.congr_deriv ?_; simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          refine (h1.exp.const_mul (-(2 * t)⁻¹)).congr_deriv ?_
          field_simp [ht0.ne']
        have htop : Tendsto (fun y : ℝ => -(2 * t)⁻¹ * Real.exp (-(t * y ^ 2))) atTop (𝓝 0) := by
          have hsq : Tendsto (fun y : ℝ => t * y ^ 2) atTop atTop :=
            (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).const_mul_atTop ht0
          simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul (-(2 * t)⁻¹)
        have h := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
          (fun x hx => mul_nonneg (Set.mem_Ioi.mp hx).le (Real.exp_pos _).le) htop
        exact h.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
      have hIic : IntegrableOn (fun x : ℝ => |x| * Real.exp (-(t * x ^ 2))) (Set.Iic 0) := by
        have hIio : IntegrableOn (fun x : ℝ => |x| * Real.exp (-(t * x ^ 2))) (Set.Iio (0 : ℝ)) := by
          have h1 := hIoi.comp_neg
          have hset : -(Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by ext x; simp
          rw [hset] at h1
          exact h1.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio
        exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
      have hall : Integrable (fun x : ℝ => |x| * Real.exp (-(t * x ^ 2))) :=
        integrableOn_univ.mp (by rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi)
      refine ⟨hall, ?_⟩
      have hsplit : ∫ x : ℝ, |x| * Real.exp (-(t * x ^ 2)) =
          (∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-(t * x ^ 2))) +
          ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-(t * x ^ 2)) := by
        rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          MeasureTheory.setIntegral_union (s := Set.Iic (0 : ℝ)) (t := Set.Ioi (0 : ℝ))
            (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1 h2)
            measurableSet_Ioi hIic hIoi]
      have hsym : ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-(t * x ^ 2)) =
          ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-(t * x ^ 2)) := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← MeasureTheory.integral_indicator measurableSet_Iio,
          ← MeasureTheory.integral_indicator measurableSet_Ioi]
        have hcomp := Measure.integral_comp_mul_left
          ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => |x| * Real.exp (-(t * x ^ 2)))) (-1 : ℝ)
        simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hcomp
        rw [← hcomp]
        congr 1; funext x
        by_cases hx : x ∈ Set.Iio (0 : ℝ)
        · have hx' : -x ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hx ⊢; linarith
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', abs_neg, neg_sq]
        · have hx' : -x ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hx ⊢; linarith
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-(t * x ^ 2)) = (2 * t)⁻¹ := by
        rw [← hpos_int]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
      rw [hsplit, hsym, hIoi_eq]
      field_simp [ht0.ne']; ring
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht0 : 0 < t := ht
      have hdom := (hint_abs_x t ht0).1.const_mul (Real.exp (-t) * t ^ (α.re - 1))
      refine hdom.mono' (by dsimp only [G, e]; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
      simp only [G, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
      have hexp : Real.exp (-(1 + x ^ 2) * t) = Real.exp (-t) * Real.exp (-(t * x ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring_nf; exact le_rfl
    · have hfn : Set.EqOn (fun t : ℝ => ∫ x : ℝ, ‖G (x, t)‖)
          (fun t : ℝ => Real.exp (-t) * t ^ ((α.re - 1) - 1)) (Set.Ioi 0) := by
        intro t ht
        have ht0 : 0 < t := ht
        have hrew : (fun x : ℝ => ‖G (x, t)‖) = fun x : ℝ => (Real.exp (-t) * t ^ (α.re - 1)) * (|x| * Real.exp (-(t * x ^ 2))) := by
          funext x
          simp only [G, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
          have hexp : Real.exp (-(1 + x ^ 2) * t) = Real.exp (-t) * Real.exp (-(t * x ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        dsimp only
        rw [hrew, MeasureTheory.integral_const_mul, (hint_abs_x t ht0).2, ← Real.rpow_neg_one]
        calc Real.exp (-t) * t ^ (α.re - 1) * t ^ (-1 : ℝ)
            = Real.exp (-t) * (t ^ (α.re - 1) * t ^ (-1 : ℝ)) := by ring
          _ = Real.exp (-t) * t ^ ((α.re - 1) - 1) := by
              have he : α.re - 1 + (-1 : ℝ) = (α.re - 1) - 1 := by ring
              rw [← Real.rpow_add ht0, he]
      exact (Real.GammaIntegral_convergent (by linarith : 0 < α.re - 1)).congr_fun
        (fun t ht => (hfn ht).symm) measurableSet_Ioi
  rw [MeasureTheory.integral_integral_swap hG_int, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hinner : ∫ x : ℝ, (x : ℂ) * (Real.exp (-(1 + x ^ 2) * t) : ℂ) * (t : ℂ) ^ (α - 1) * e x =
      (Real.exp (-t) : ℂ) * (t : ℂ) ^ (α - 1) *
        ∫ x : ℝ, (x : ℂ) * Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    have hexp : (Real.exp (-(1 + x ^ 2) * t) : ℂ) =
        (Real.exp (-t) : ℂ) * Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) := by
      have : -(1 + x ^ 2) * t = -t + -(t * x ^ 2) := by ring
      rw [this, Real.exp_add, Complex.ofReal_mul]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hexp]; simp only [e]; ring
  rw [hinner, integral_x_gaussian_fourier ht0]
  have hsqrt : ((Real.pi : ℂ) / (t : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
        (inv_ne_zero (by exact_mod_cast ht0.ne'))),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast ht0.ne'),
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_log (by positivity),
      Real.log_mul Real.pi_ne_zero (inv_pos.mpr ht0).ne', Real.log_inv,
      Complex.ofReal_add, Complex.ofReal_neg, add_mul, Complex.exp_add,
      ← Complex.ofReal_log ht0.le]
    have hsp : Complex.exp ((Real.log Real.pi : ℂ) * (1 / 2)) = (Real.sqrt Real.pi : ℂ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hsp]; congr 2; ring
  have htpow : (t : ℂ) ^ (α - 1) * (t : ℂ)⁻¹ * (t : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ) ^ (α - 5 / 2) := by
    have hinv : (t : ℂ)⁻¹ = (t : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.cpow_neg_one]
    rw [hinv, ← Complex.cpow_add _ _ (by exact_mod_cast ht0.ne'),
      ← Complex.cpow_add _ _ (by exact_mod_cast ht0.ne')]; congr 1; ring
  have hexp_comb : (Real.exp (-t) : ℂ) * Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)) =
      Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsqrt, div_eq_mul_inv (-(Real.pi : ℂ) * Complex.I) (t : ℂ)]
  calc (Real.exp (-t) : ℂ) * (t : ℂ) ^ (α - 1) *
        (-(Real.pi : ℂ) * Complex.I * (t : ℂ)⁻¹ *
          ((Real.sqrt Real.pi : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)) *
            Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))))
      = (-(Real.pi : ℂ) * Complex.I * (Real.sqrt Real.pi : ℂ)) *
          ((t : ℂ) ^ (α - 1) * (t : ℂ)⁻¹ * (t : ℂ) ^ (-(1 / 2 : ℂ))) *
          ((Real.exp (-t) : ℂ) * Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) := by ring
    _ = (-(Real.pi : ℂ) * Complex.I * (Real.sqrt Real.pi : ℂ)) *
          ((t : ℂ) ^ (α - 5 / 2) * Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) := by
        rw [htpow, hexp_comb]; ring

theorem integral_one_add_sq_neg {s : ℂ} (hs : 0 < s.re) :
    ∫ x : ℝ, Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) =
      Complex.Gammaℝ s / Complex.Gammaℝ (s + 1) := by
  have hα : 1 / 2 < ((s + 1) / 2).re := by
    simp [Complex.div_ofNat_re]; linarith
  have hsch := schwinger_one_add_sq hα 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    zero_pow two_ne_zero, zero_div, sub_zero] at hsch
  have hgam_rhs : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((s + 1) / 2 - 3 / 2) * Complex.exp (-(t : ℂ)) =
      Complex.Gamma (s / 2) := by
    rw [Complex.Gamma_eq_integral (by simp [Complex.div_ofNat_re]; linarith), Complex.GammaIntegral]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    congr 2; ring
  rw [hgam_rhs] at hsch
  have hGne : Complex.Gamma ((s + 1) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hGRne : Complex.Gammaℝ (s + 1) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp,
      Complex.cpow_def_of_ne_zero hpi_ne, ← Complex.ofReal_log Real.pi_pos.le]
    congr 1; push_cast; ring
  have hpi_ratio : (Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(s + 1) / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [hsqrt, ← Complex.cpow_sub _ _ hpi_ne]; congr 1; ring
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have hval : ∫ x : ℝ, Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma (s / 2) / Complex.Gamma ((s + 1) / 2) := by
    rw [eq_div_iff hGne, mul_comm]; exact hsch
  rw [hval, ← hpi_ratio]
  have hpi_p : (Real.pi : ℂ) ^ (-(s + 1) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _
  field_simp [hGne, hpi_p]

theorem lambdaTilde_zero (s : ℂ) : lambdaTilde 0 s = (Complex.Gammaℝ (s + 1))⁻¹ := by
  have hfun : lambdaTilde 0 = fun z => (Complex.Gammaℝ (z + 1))⁻¹ := by
    refine eq_of_differentiable_of_re_pos (differentiable_lambdaTilde 0)
      (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const 1))) ?_
    intro z hz
    rw [lambdaTilde_eq_integral 0 hz]
    simp only [parityOfInt, Int.zero_emod, Int.natAbs_zero, Nat.cast_zero, add_zero, Int.cast_zero,
      zero_mul, Complex.exp_zero, mul_one]
    rw [integral_one_add_sq_neg hz, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.Gammaℝ_ne_zero_of_re_pos hz), one_mul]
  exact congrFun hfun s

theorem lambdaTilde_one (s : ℂ) : lambdaTilde 1 s = Complex.I * (Complex.Gammaℝ (s + 2))⁻¹ := by
  have hfun : lambdaTilde 1 = fun z => Complex.I * (Complex.Gammaℝ (z + 2))⁻¹ := by
    refine eq_of_differentiable_of_re_pos (differentiable_lambdaTilde 1)
      ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const 2))).const_mul Complex.I) ?_
    intro z hz
    rw [lambdaTilde_eq_integral 1 hz]
    have hp1 : parityOfInt 1 = 1 := by decide
    simp only [hp1, Nat.cast_one, Int.cast_one, one_mul]
    have hsplit : ∀ x : ℝ,
        Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) * Complex.exp ((arccotR x : ℂ) * Complex.I) =
          (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) +
          Complex.I * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) := by
      intro x
      have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hex : Complex.exp ((arccotR x : ℂ) * Complex.I) =
          ((x : ℂ) + Complex.I) * Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arccotR, sin_arccotR]
        have hsq : Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) =
            ((Real.sqrt (1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
          rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos,
            Complex.ofReal_exp]
          congr 1; push_cast; ring
        rw [hsq, Real.sqrt_inv]
        push_cast; ring
      rw [hex, mul_left_comm, ← Complex.exp_add]
      have he : -((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ) + -(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ) =
          -(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ) := by ring
      rw [he]; ring
    simp_rw [hsplit]
    have hint_even : Integrable (fun x : ℝ => Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) := by
      have hdom := integrable_one_add_sq_rpow (p := -(z.re + 2) / 2) (by linarith)
      refine hdom.mono' (by
        have hcont : Continuous (fun x : ℝ => Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.add (continuous_pow 2)).log fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')))
        exact hcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      rw [Complex.norm_exp]
      have hre : (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
          (-(z.re + 2) / 2) * Real.log (1 + x ^ 2) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
      rw [hre, mul_comm (-(z.re + 2) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    have hint_odd : Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) := by
      have hdom := integrable_one_add_sq_rpow (p := -(z.re + 1) / 2) (by linarith)
      refine hdom.mono' (by
        have hcont : Continuous (fun x : ℝ => (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) :=
          Complex.continuous_ofReal.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.add (continuous_pow 2)).log fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'))))
        exact hcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hre : (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re =
          (-(z.re + 2) / 2) * Real.log (1 + x ^ 2) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
      rw [hre, mul_comm (-(z.re + 2) / 2), ← Real.rpow_def_of_pos hpos]
      have hx1 : |x| ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      calc |x| * (1 + x ^ 2) ^ (-(z.re + 2) / 2)
          ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) * (1 + x ^ 2) ^ (-(z.re + 2) / 2) :=
            mul_le_mul_of_nonneg_right hx1 (Real.rpow_nonneg hpos.le _)
        _ = (1 + x ^ 2) ^ (-(z.re + 1) / 2) := by rw [← Real.rpow_add hpos]; congr 1; ring
    have hodd_zero : ∫ x : ℝ, (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) = 0 := by
      have hneg := Measure.integral_comp_mul_left
        (fun x : ℝ => (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_sq,
        Complex.ofReal_neg, neg_mul] at hneg
      have hneg' : (∫ x : ℝ, -((x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)))) =
          ∫ x : ℝ, (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) := by
        simpa [neg_mul] using hneg
      have hneg2 : (∫ x : ℝ, -((x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)))) =
          -(∫ x : ℝ, (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) :=
        MeasureTheory.integral_neg _
      have hI : -(∫ x : ℝ, (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ))) =
          ∫ x : ℝ, (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) :=
        hneg2.symm.trans hneg'
      have : (2 : ℂ) * ∫ x : ℝ, (x : ℂ) * Complex.exp (-(((z + 1) + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) = 0 := by
        linear_combination -hI
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [MeasureTheory.integral_add hint_odd (hint_even.const_mul Complex.I), hodd_zero, zero_add,
      MeasureTheory.integral_const_mul, integral_one_add_sq_neg (by simp [Complex.add_re]; linarith)]
    have hz1 : z + 1 + 1 = z + 2 := by ring
    rw [hz1, div_eq_mul_inv]
    have hGR : Complex.Gammaℝ (z + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [Complex.add_re]; linarith)
    calc (Complex.Gammaℝ (z + 1))⁻¹ * (Complex.I * (Complex.Gammaℝ (z + 1) * (Complex.Gammaℝ (z + 2))⁻¹))
        = Complex.I * ((Complex.Gammaℝ (z + 1))⁻¹ * Complex.Gammaℝ (z + 1)) * (Complex.Gammaℝ (z + 2))⁻¹ := by ring
      _ = Complex.I * (Complex.Gammaℝ (z + 2))⁻¹ := by rw [inv_mul_cancel₀ hGR, mul_one]
  exact congrFun hfun s

private theorem hasDerivAt_mode_step (m : ℤ) (s : ℂ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => Complex.exp (-(s / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
        Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I))
      (((1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) - s) *
          (Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I))) -
        ((1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) + s) *
          (Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I)))) x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2)) (2 * x / (1 + x ^ 2)) x := by
    have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)
      simpa using h
    simpa [div_eq_mul_inv] using hsq.log hpos.ne'
  have h1 : HasDerivAt (fun y : ℝ => Complex.exp (-(s / 2) * (Real.log (1 + y ^ 2) : ℂ)))
      (-(s * (x : ℂ) / ((1 + x ^ 2 : ℝ) : ℂ)) * Complex.exp (-(s / 2) * (Real.log (1 + x ^ 2) : ℂ))) x := by
    have hd := (hlog.ofReal_comp.const_mul (-(s / 2))).cexp
    refine hd.congr_deriv ?_
    have hc : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast; field_simp [hc]
  have h2 : HasDerivAt (fun y : ℝ => Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I))
      ((-(((m + 1 : ℤ) : ℂ) * Complex.I) / ((1 + x ^ 2 : ℝ) : ℂ)) *
        Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I)) x := by
    have hlin : HasDerivAt (fun y : ℝ => ((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I)
        (((m + 1 : ℤ) : ℂ) * (-(((1 + x ^ 2 : ℝ) : ℂ)⁻¹)) * Complex.I) x := by
      have := ((hasDerivAt_arccotR x).ofReal_comp.const_mul ((m + 1 : ℤ) : ℂ)).mul_const Complex.I
      refine this.congr_deriv ?_; push_cast; ring
    refine hlin.cexp.congr_deriv ?_; rw [div_eq_mul_inv]; ring
  refine (h1.fun_mul h2).congr_deriv ?_
  have hinv_half : Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) =
      ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos,
      Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hinv_one : ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ =
      Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) * ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹ := by
    rw [hinv_half, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le]
  have hexp_shift : Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) =
      Complex.exp (-(s / 2) * (Real.log (1 + x ^ 2) : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he_p : Complex.exp ((arccotR x : ℂ) * Complex.I) =
      ((x : ℂ) + Complex.I) * ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arccotR, sin_arccotR]
    push_cast; ring
  have he_m : Complex.exp (-((arccotR x : ℂ) * Complex.I)) =
      ((x : ℂ) - Complex.I) * ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹ := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arccotR, sin_arccotR]
    push_cast; ring
  have hm2 : Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) =
      Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) * Complex.exp ((arccotR x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hm0 : Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) =
      Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) * Complex.exp (-((arccotR x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdiv : ∀ a : ℂ, a / ((1 + x ^ 2 : ℝ) : ℂ) =
      a * (Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) * ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹) :=
    fun a => by rw [div_eq_mul_inv, hinv_one]
  rw [hexp_shift, hm2, hm0, he_p, he_m, hdiv, hdiv]
  ring

theorem lambdaTilde_step (m : ℤ) (s : ℂ) :
    (((m + 1 : ℤ) : ℂ) + s) * lambdaTilde (m + 2) s =
      (((m + 1 : ℤ) : ℂ) - s) * lambdaTilde m s := by
  have hfun : (fun z : ℂ => (((m + 1 : ℤ) : ℂ) + z) * lambdaTilde (m + 2) z) =
      fun z : ℂ => (((m + 1 : ℤ) : ℂ) - z) * lambdaTilde m z := by
    refine eq_of_differentiable_of_re_pos
      (((differentiable_const _).add differentiable_id).mul (differentiable_lambdaTilde (m + 2)))
      (((differentiable_const _).sub differentiable_id).mul (differentiable_lambdaTilde m)) ?_
    intro z hz
    rw [lambdaTilde_eq_integral (m + 2) hz, lambdaTilde_eq_integral m hz, parityOfInt_add_two]
    rw [mul_left_comm, mul_left_comm ((((m + 1 : ℤ) : ℂ) - z))]
    congr 1
    let g : ℝ → ℂ := fun y => Complex.exp (-(z / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
      Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I)
    let g' : ℝ → ℂ := fun y =>
      ((1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) - z) *
        (Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
          Complex.exp ((m : ℂ) * (arccotR y : ℂ) * Complex.I))) -
      ((1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) + z) *
        (Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
          Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I)))
    have hint_k : ∀ k : ℤ, Integrable (fun y : ℝ =>
        Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
          Complex.exp ((k : ℂ) * (arccotR y : ℂ) * Complex.I)) := by
      intro k
      have hdom := integrable_one_add_sq_rpow (p := -(z.re + 1) / 2) (by linarith)
      have hcont : Continuous (fun y : ℝ =>
          Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp ((k : ℂ) * (arccotR y : ℂ) * Complex.I)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_pow 2)).log fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.sub Real.continuous_arctan))).mul continuous_const))
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)).re =
          (-(z.re + 1) / 2) * Real.log (1 + y ^ 2) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
      have hre2 : ((k : ℂ) * (arccotR y : ℂ) * Complex.I).re = 0 := by
        simp [Complex.mul_re]
      rw [hre1, hre2, Real.exp_zero, mul_one, mul_comm (-(z.re + 1) / 2),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)]
    have hg'_int : Integrable g' :=
      ((hint_k m).const_mul _).sub ((hint_k (m + 2)).const_mul _)
    have hg'_cont : Continuous g' := by
      have hc : ∀ k : ℤ, Continuous (fun y : ℝ =>
          Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp ((k : ℂ) * (arccotR y : ℂ) * Complex.I)) := fun k =>
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_pow 2)).log fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.sub Real.continuous_arctan))).mul continuous_const))
      exact (continuous_const.mul (hc m)).sub (continuous_const.mul (hc (m + 2)))
    have hg_zero : Tendsto (fun R : ℝ => g R - g (-R)) atTop (𝓝 0) := by
      have hnorm : ∀ y : ℝ, ‖g y‖ = (1 + y ^ 2) ^ (-(z.re / 2)) := fun y => by
        simp only [g, norm_mul, Complex.norm_exp]
        have hre1 : (-(z / 2) * (Real.log (1 + y ^ 2) : ℂ)).re = (-(z.re / 2)) * Real.log (1 + y ^ 2) := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
        have hre2 : (((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
        rw [hre1, hre2, Real.exp_zero, mul_one, mul_comm (-(z.re / 2)),
          ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)]
      have htop : Tendsto (fun R : ℝ => (1 + R ^ 2) ^ (-(z.re / 2))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < z.re / 2)).comp
          (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)))
      have hgR : Tendsto (fun R : ℝ => g R) atTop (𝓝 0) :=
        squeeze_zero_norm' (Filter.Eventually.of_forall fun R => (hnorm R).le) htop
      have hgmR : Tendsto (fun R : ℝ => g (-R)) atTop (𝓝 0) :=
        squeeze_zero_norm' (Filter.Eventually.of_forall fun R => by rw [hnorm (-R), neg_sq]) htop
      simpa using hgR.sub hgmR
    have hftc : ∀ R : ℝ, ∫ y in (-R)..R, g' y = g R - g (-R) := fun R =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_mode_step m z y)
        (hg'_cont.intervalIntegrable _ _)
    have hint0 : ∫ y : ℝ, g' y = 0 :=
      tendsto_nhds_unique
        ((intervalIntegral_tendsto_integral hg'_int tendsto_neg_atTop_atBot tendsto_id).congr hftc) hg_zero
    have hsplit : ∫ y : ℝ, g' y =
        (1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) - z) *
          (∫ y : ℝ, Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp ((m : ℂ) * (arccotR y : ℂ) * Complex.I)) -
        (1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) + z) *
          (∫ y : ℝ, Complex.exp (-((z + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I)) := by
      dsimp only [g']
      rw [MeasureTheory.integral_sub ((hint_k m).const_mul _) ((hint_k (m + 2)).const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hsplit] at hint0
    linear_combination -2 * hint0
  exact congrFun hfun s

private theorem eq_of_linear_mul_eq {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) (c : ℂ)
    (h : ∀ z : ℂ, (z - c) * F z = (z - c) * G z) : ∀ z : ℂ, F z = G z := by
  have heq : ∀ z : ℂ, z ≠ c → F z = G z := fun z hz => mul_left_cancel₀ (sub_ne_zero.mpr hz) (h z)
  intro z
  by_cases hz : z = c
  · subst hz
    have hne : ∀ᶠ w in 𝓝[≠] z, F w = G w := eventually_nhdsWithin_of_forall fun w hw => heq w hw
    exact tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne.mono fun _ h => h.symm))
  · exact heq z hz

theorem lambdaTilde_shift_even {m : ℤ} (hm : m % 2 = 0) (s : ℂ) :
    (1 - s) * lambdaTilde (m + 1) (s - 1) =
      Complex.I * (((m + 1 : ℤ) : ℂ) + s) * lambdaTilde (m + 2) s := by
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k := ⟨m / 2, by omega⟩
  have hbase : ∀ z : ℂ, (1 - z) * lambdaTilde 1 (z - 1) = Complex.I * (1 + z) * lambdaTilde 2 z := by
    intro z
    have hstep := lambdaTilde_step 0 z
    simp only [zero_add, Int.cast_one] at hstep
    rw [lambdaTilde_zero] at hstep
    rw [lambdaTilde_one]
    have h1 : z - 1 + 2 = z + 1 := by ring
    rw [h1]
    calc (1 - z) * (Complex.I * (Complex.Gammaℝ (z + 1))⁻¹)
        = Complex.I * ((1 - z) * (Complex.Gammaℝ (z + 1))⁻¹) := by ring
      _ = Complex.I * ((1 + z) * lambdaTilde 2 z) := by rw [← hstep]
      _ = Complex.I * (1 + z) * lambdaTilde 2 z := by ring
  have hrel : ∀ n : ℤ,
      (∀ z : ℂ, (1 - z) * lambdaTilde (2 * n + 1) (z - 1) =
          Complex.I * (((2 * n + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 2) z) ↔
      (∀ z : ℂ, (1 - z) * lambdaTilde (2 * (n + 1) + 1) (z - 1) =
          Complex.I * (((2 * (n + 1) + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * (n + 1) + 2) z) := by
    intro n
    have hcontL : Continuous (fun z : ℂ => (1 - z) * lambdaTilde (2 * (n + 1) + 1) (z - 1)) :=
      (continuous_const.sub continuous_id).mul ((differentiable_lambdaTilde _).continuous.comp (continuous_id.sub continuous_const))
    have hcontR : Continuous (fun z : ℂ => Complex.I * (((2 * (n + 1) + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * (n + 1) + 2) z) :=
      (continuous_const.mul (continuous_const.add continuous_id)).mul (differentiable_lambdaTilde _).continuous
    have hcontL0 : Continuous (fun z : ℂ => (1 - z) * lambdaTilde (2 * n + 1) (z - 1)) :=
      (continuous_const.sub continuous_id).mul ((differentiable_lambdaTilde _).continuous.comp (continuous_id.sub continuous_const))
    have hcontR0 : Continuous (fun z : ℂ => Complex.I * (((2 * n + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 2) z) :=
      (continuous_const.mul (continuous_const.add continuous_id)).mul (differentiable_lambdaTilde _).continuous
    have heq_alg : ∀ z : ℂ,
        (((2 * n + 1 : ℤ) : ℂ) + z) * ((1 - z) * lambdaTilde (2 * (n + 1) + 1) (z - 1)) =
          (((2 * n + 3 : ℤ) : ℂ) - z) * ((1 - z) * lambdaTilde (2 * n + 1) (z - 1)) ∧
        (((2 * n + 1 : ℤ) : ℂ) + z) * (Complex.I * (((2 * (n + 1) + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * (n + 1) + 2) z) =
          (((2 * n + 3 : ℤ) : ℂ) - z) * (Complex.I * (((2 * n + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 2) z) := by
      intro z
      have hs1 := lambdaTilde_step (2 * n + 1) (z - 1)
      have hs2 := lambdaTilde_step (2 * n + 2) z
      have hidx1 : (2 * n + 1) + 2 = 2 * (n + 1) + 1 := by ring
      have hidx2 : (2 * n + 2) + 2 = 2 * (n + 1) + 2 := by ring
      rw [hidx1] at hs1
      rw [hidx2] at hs2
      have hc1 : (((2 * n + 1 + 1 : ℤ) : ℂ) + (z - 1)) = (((2 * n + 1 : ℤ) : ℂ) + z) := by push_cast; ring
      have hc2 : (((2 * n + 1 + 1 : ℤ) : ℂ) - (z - 1)) = (((2 * n + 3 : ℤ) : ℂ) - z) := by push_cast; ring
      have hc3 : (((2 * n + 2 + 1 : ℤ) : ℂ) + z) = (((2 * (n + 1) + 1 : ℤ) : ℂ) + z) := by push_cast; ring
      have hc4 : (((2 * n + 2 + 1 : ℤ) : ℂ) - z) = (((2 * n + 3 : ℤ) : ℂ) - z) := by push_cast; ring
      rw [hc1, hc2] at hs1
      rw [hc3, hc4] at hs2
      constructor
      · linear_combination (1 - z) * hs1
      · linear_combination Complex.I * (((2 * n + 1 : ℤ) : ℂ) + z) * hs2
    constructor
    · intro ih
      refine eq_of_linear_mul_eq hcontL hcontR (-((2 * n + 1 : ℤ) : ℂ)) fun z => ?_
      have hs : z - -((2 * n + 1 : ℤ) : ℂ) = (((2 * n + 1 : ℤ) : ℂ) + z) := by ring
      rw [hs, (heq_alg z).1, (heq_alg z).2, ih z]
    · intro ih
      refine eq_of_linear_mul_eq hcontL0 hcontR0 (((2 * n + 3 : ℤ) : ℂ)) fun z => ?_
      have h1 := (heq_alg z).1
      have h2 := (heq_alg z).2
      rw [ih z] at h1
      have hdiff : (((2 * n + 3 : ℤ) : ℂ) - z) * ((1 - z) * lambdaTilde (2 * n + 1) (z - 1)) =
          (((2 * n + 3 : ℤ) : ℂ) - z) * (Complex.I * (((2 * n + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 2) z) :=
        h1.symm.trans h2
      linear_combination -hdiff
  have hall : ∀ k : ℤ, ∀ z : ℂ, (1 - z) * lambdaTilde (2 * k + 1) (z - 1) =
      Complex.I * (((2 * k + 1 : ℤ) : ℂ) + z) * lambdaTilde (2 * k + 2) z := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hbase
    | succ j ih =>
      have h := (hrel (j : ℤ)).mp ih
      intro z; simpa [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] using h z
    | pred j ih =>
      have h := (hrel (-(j : ℤ) - 1)).mpr (by simpa [sub_add_cancel] using ih)
      intro z; exact h z
  exact hall k s

theorem lambdaTilde_shift_odd {m : ℤ} (hm : m % 2 = 1) (s : ℂ) :
    (2 * Real.pi * Complex.I : ℂ) * lambdaTilde (m + 1) (s - 1) =
      (((m + 1 : ℤ) : ℂ) + s) * lambdaTilde (m + 2) s := by
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k - 1 := ⟨(m + 1) / 2, by omega⟩
  have hbase : ∀ z : ℂ, (2 * Real.pi * Complex.I : ℂ) * lambdaTilde 0 (z - 1) = z * lambdaTilde 1 z := by
    intro z
    have hcontL : Continuous (fun w : ℂ => (2 * Real.pi * Complex.I : ℂ) * lambdaTilde 0 (w - 1)) :=
      continuous_const.mul ((differentiable_lambdaTilde 0).continuous.comp (continuous_id.sub continuous_const))
    have hcontR : Continuous (fun w : ℂ => w * lambdaTilde 1 w) :=
      continuous_id.mul (differentiable_lambdaTilde 1).continuous
    refine eq_of_linear_mul_eq hcontL hcontR 0 (fun w => ?_) z
    rw [sub_zero, lambdaTilde_zero, lambdaTilde_one]
    have hsub : w - 1 + 1 = w := by ring
    rw [hsub]
    by_cases hw : w = 0
    · simp [hw]
    · rw [Complex.Gammaℝ_add_two hw]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      by_cases hG : Complex.Gammaℝ w = 0
      · simp [hG]
      · field_simp [hw, hpi, h2, hG]
  have hrel : ∀ n : ℤ,
      (∀ z : ℂ, (2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * n) (z - 1) =
          (((2 * n : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 1) z) ↔
      (∀ z : ℂ, (2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * (n + 1)) (z - 1) =
          (((2 * (n + 1) : ℤ) : ℂ) + z) * lambdaTilde (2 * (n + 1) + 1) z) := by
    intro n
    have hcontL : Continuous (fun z : ℂ => (2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * (n + 1)) (z - 1)) :=
      continuous_const.mul ((differentiable_lambdaTilde _).continuous.comp (continuous_id.sub continuous_const))
    have hcontR : Continuous (fun z : ℂ => (((2 * (n + 1) : ℤ) : ℂ) + z) * lambdaTilde (2 * (n + 1) + 1) z) :=
      (continuous_const.add continuous_id).mul (differentiable_lambdaTilde _).continuous
    have hcontL0 : Continuous (fun z : ℂ => (2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * n) (z - 1)) :=
      continuous_const.mul ((differentiable_lambdaTilde _).continuous.comp (continuous_id.sub continuous_const))
    have hcontR0 : Continuous (fun z : ℂ => (((2 * n : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 1) z) :=
      (continuous_const.add continuous_id).mul (differentiable_lambdaTilde _).continuous
    have heq_alg : ∀ z : ℂ,
        (((2 * n : ℤ) : ℂ) + z) * ((2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * (n + 1)) (z - 1)) =
          (((2 * n + 2 : ℤ) : ℂ) - z) * ((2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * n) (z - 1)) ∧
        (((2 * n : ℤ) : ℂ) + z) * ((((2 * (n + 1) : ℤ) : ℂ) + z) * lambdaTilde (2 * (n + 1) + 1) z) =
          (((2 * n + 2 : ℤ) : ℂ) - z) * ((((2 * n : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 1) z) := by
      intro z
      have hs1 := lambdaTilde_step (2 * n) (z - 1)
      have hs2 := lambdaTilde_step (2 * n + 1) z
      have hidx1 : (2 * n) + 2 = 2 * (n + 1) := by ring
      have hidx2 : (2 * n + 1) + 2 = 2 * (n + 1) + 1 := by ring
      rw [hidx1] at hs1
      rw [hidx2] at hs2
      have hc1 : (((2 * n + 1 : ℤ) : ℂ) + (z - 1)) = (((2 * n : ℤ) : ℂ) + z) := by push_cast; ring
      have hc2 : (((2 * n + 1 : ℤ) : ℂ) - (z - 1)) = (((2 * n + 2 : ℤ) : ℂ) - z) := by push_cast; ring
      have hc3 : (((2 * n + 1 + 1 : ℤ) : ℂ) + z) = (((2 * (n + 1) : ℤ) : ℂ) + z) := by push_cast; ring
      have hc4 : (((2 * n + 1 + 1 : ℤ) : ℂ) - z) = (((2 * n + 2 : ℤ) : ℂ) - z) := by push_cast; ring
      rw [hc1, hc2] at hs1
      rw [hc3, hc4] at hs2
      constructor
      · linear_combination (2 * Real.pi * Complex.I : ℂ) * hs1
      · linear_combination (((2 * n : ℤ) : ℂ) + z) * hs2
    constructor
    · intro ih
      refine eq_of_linear_mul_eq hcontL hcontR (-((2 * n : ℤ) : ℂ)) fun z => ?_
      have hs : z - -((2 * n : ℤ) : ℂ) = (((2 * n : ℤ) : ℂ) + z) := by ring
      rw [hs, (heq_alg z).1, (heq_alg z).2, ih z]
    · intro ih
      refine eq_of_linear_mul_eq hcontL0 hcontR0 (((2 * n + 2 : ℤ) : ℂ)) fun z => ?_
      have h1 := (heq_alg z).1
      have h2 := (heq_alg z).2
      rw [ih z] at h1
      have hdiff : (((2 * n + 2 : ℤ) : ℂ) - z) * ((2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * n) (z - 1)) =
          (((2 * n + 2 : ℤ) : ℂ) - z) * ((((2 * n : ℤ) : ℂ) + z) * lambdaTilde (2 * n + 1) z) :=
        h1.symm.trans h2
      linear_combination -hdiff
  have hall : ∀ k : ℤ, ∀ z : ℂ, (2 * Real.pi * Complex.I : ℂ) * lambdaTilde (2 * k) (z - 1) =
      (((2 * k : ℤ) : ℂ) + z) * lambdaTilde (2 * k + 1) z := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hbase
    | succ j ih =>
      have h := (hrel (j : ℤ)).mp ih
      intro z; simpa [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] using h z
    | pred j ih =>
      have h := (hrel (-(j : ℤ) - 1)).mpr (by simpa [sub_add_cancel] using ih)
      intro z; exact h z
  have h1 : (2 * k - 1) + 1 = 2 * k := by ring
  have h2 : (2 * k - 1) + 2 = 2 * k + 1 := by ring
  rw [h1, h2]
  exact hall k s

def whitModeInt (m : ℤ) (s : ℂ) : ℂ :=
  whit2CoreInt s 1 (mode2Fun (epsOfInt m) m)

theorem differentiable_whitModeInt (m : ℤ) : Differentiable ℂ (whitModeInt m) :=
  differentiable_whit2CoreInt one_ne_zero (isSmoothK_mode2Fun (epsOfInt m) m)

theorem whit2CoreInt_mode2Fun_eq (ε : Fin 2 → Bool) (m : ℤ) (s : ℂ) :
    whit2CoreInt s 1 (mode2Fun ε m) = whitModeInt m s := by
  have hfun : (fun z : ℂ => whit2CoreInt z 1 (mode2Fun ε m)) = whitModeInt m := by
    refine eq_of_differentiable_of_re_pos (differentiable_whit2CoreInt one_ne_zero (isSmoothK_mode2Fun ε m))
      (differentiable_whitModeInt m) ?_
    intro z hz
    unfold whitModeInt
    rw [whit2CoreInt_eq_integral hz one_ne_zero (isSmoothK_mode2Fun ε m),
      whit2CoreInt_eq_integral hz one_ne_zero (isSmoothK_mode2Fun (epsOfInt m) m)]
    congr 1; funext x
    simp only [whit2Core, mode2Fun_rot2K]
  exact congrFun hfun s

theorem whitModeInt_eq_integral (m : ℤ) {s : ℂ} (hs : 0 < s.re) :
    whitModeInt m s =
      ∫ x : ℝ, Complex.exp (-((s + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
        Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) := by
  unfold whitModeInt
  rw [whit2CoreInt_eq_integral hs one_ne_zero (isSmoothK_mode2Fun (epsOfInt m) m)]
  congr 1; funext x
  simp only [whit2Core, mode2Fun_rot2K, Complex.ofReal_one, mul_one]

theorem whitMode_zero_eq_bessel (s : ℂ) :
    whitModeInt 0 s = (Complex.Gammaℝ (s + 1))⁻¹ * besselSym (s / 2) := by
  have hfun : whitModeInt 0 = fun z => (Complex.Gammaℝ (z + 1))⁻¹ * besselSym (z / 2) := by
    refine eq_of_differentiable_of_re_pos (differentiable_whitModeInt 0)
      ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const 1))).mul
        (differentiable_besselSym.comp (differentiable_id.div_const 2))) ?_
    intro z hz
    rw [whitModeInt_eq_integral 0 hz]
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    have hα : 1 / 2 < ((z + 1) / 2).re := by simp [Complex.div_ofNat_re]; linarith
    have hsch := schwinger_one_add_sq hα 1
    simp only [Complex.ofReal_one, mul_one, mul_one] at hsch
    have hGne : Complex.Gamma ((z + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hGRne : Complex.Gammaℝ (z + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp,
        Complex.cpow_def_of_ne_zero hpi_ne, ← Complex.ofReal_log Real.pi_pos.le]
      congr 1; push_cast; ring
    have hpi_comb : (Real.pi : ℂ) ^ (-(z + 1) / 2) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (-(z / 2)) := by
      rw [hsqrt, ← Complex.cpow_add _ _ hpi_ne]; congr 1; ring
    have hLHS : Complex.Gammaℝ (z + 1) *
        ∫ x : ℝ, Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) = besselSym (z / 2) := by
      rw [Complex.Gammaℝ_def, mul_assoc, hsch, ← mul_assoc, hpi_comb]
      unfold besselSym
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 2; ring
    rw [← hLHS, ← mul_assoc, inv_mul_cancel₀ hGRne, one_mul]
  exact congrFun hfun s

theorem whitMode_base_zero (s : ℂ) :
    whitModeInt 0 s * (Complex.Gammaℝ (1 - s + (parityOfInt 0 : ℂ)))⁻¹ =
      Complex.I ^ parityOfInt 0 * lambdaTilde 0 s * whitModeInt 0 (-s) := by
  have hp0 : parityOfInt 0 = 0 := by decide
  rw [hp0, Nat.cast_zero, add_zero, pow_zero, one_mul, lambdaTilde_zero,
    whitMode_zero_eq_bessel s, whitMode_zero_eq_bessel (-s)]
  have h1 : -s + 1 = 1 - s := by ring
  have h2 : (-s) / 2 = -(s / 2) := by ring
  rw [h1, h2, besselSym_neg]
  ring

theorem whitMode_one_eq_bessel (s : ℂ) :
    whitModeInt 1 s =
      (Complex.Gammaℝ (s + 2))⁻¹ * Complex.I * (besselSym ((s + 1) / 2) - besselSym ((s - 1) / 2)) := by
  have hfun : whitModeInt 1 = fun z =>
      (Complex.Gammaℝ (z + 2))⁻¹ * Complex.I * (besselSym ((z + 1) / 2) - besselSym ((z - 1) / 2)) := by
    refine eq_of_differentiable_of_re_pos (differentiable_whitModeInt 1)
      (((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const 2))).mul_const _).mul
        ((differentiable_besselSym.comp ((differentiable_id.add (differentiable_const 1)).div_const 2)).sub
          (differentiable_besselSym.comp ((differentiable_id.sub (differentiable_const 1)).div_const 2)))) ?_
    intro z hz
    rw [whitModeInt_eq_integral 1 hz]
    simp only [Int.cast_one, one_mul]
    have hsplit : ∀ x : ℝ,
        Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp ((arccotR x : ℂ) * Complex.I) * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) =
        (x : ℂ) * Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) +
        Complex.I * (Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) := by
      intro x
      have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hex : Complex.exp ((arccotR x : ℂ) * Complex.I) =
          ((x : ℂ) + Complex.I) * Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arccotR, sin_arccotR]
        have hsq : Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) =
            ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos,
            Complex.ofReal_exp]
          congr 1; push_cast; ring
        rw [hsq]; push_cast; ring
      rw [hex]
      have he : Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) =
          Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            (((x : ℂ) + Complex.I) * Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))
          = ((x : ℂ) + Complex.I) *
              (Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
                Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) := by ring
        _ = _ := by rw [he]; ring
    simp_rw [hsplit]
    have he_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))‖ = 1 := fun x => by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    have he_cont : Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    have hint1 : Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) := by
      have hdom := integrable_one_add_sq_rpow (p := -(z.re + 1) / 2) (by linarith)
      have hcont : Continuous (fun x : ℝ => (x : ℂ) * Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) :=
        (Complex.continuous_ofReal.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_pow 2)).log fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'))))).mul he_cont
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
      have hre : (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re = (-(z.re + 2) / 2) * Real.log (1 + x ^ 2) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]; ring
      rw [hre, mul_comm (-(z.re + 2) / 2), ← Real.rpow_def_of_pos hpos]
      have hx1 : |x| ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      calc |x| * (1 + x ^ 2) ^ (-(z.re + 2) / 2)
          ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 2) * (1 + x ^ 2) ^ (-(z.re + 2) / 2) :=
            mul_le_mul_of_nonneg_right hx1 (Real.rpow_nonneg hpos.le _)
        _ = (1 + x ^ 2) ^ (-(z.re + 1) / 2) := by rw [← Real.rpow_add hpos]; congr 1; ring
    have hint2 : Integrable (fun x : ℝ => Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) := by
      have hdom := integrable_one_add_sq_rpow (p := -(z.re + 2) / 2) (by linarith)
      have hcont : Continuous (fun x : ℝ => Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_pow 2)).log fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne')))).mul he_cont
      refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, he_norm, mul_one, Complex.norm_exp]
      have hre : (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)).re = (-(z.re + 2) / 2) * Real.log (1 + x ^ 2) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]; ring
      rw [hre, mul_comm (-(z.re + 2) / 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2)]
    rw [MeasureTheory.integral_add hint1 (hint2.const_mul Complex.I), MeasureTheory.integral_const_mul]
    have hα : 1 < ((z + 2) / 2).re := by simp [Complex.div_ofNat_re]; linarith
    have hsch1 := schwinger_x_one_add_sq hα
    have hsch2 := schwinger_one_add_sq (by linarith : 1 / 2 < ((z + 2) / 2).re) 1
    simp only [Complex.ofReal_one, mul_one] at hsch2
    have hGRne : Complex.Gammaℝ (z + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp,
        Complex.cpow_def_of_ne_zero hpi_ne, ← Complex.ofReal_log Real.pi_pos.le]
      congr 1; push_cast; ring
    have hpi1 : (Real.pi : ℂ) ^ (-(z + 2) / 2) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (-((z + 1) / 2)) := by
      rw [hsqrt, ← Complex.cpow_add _ _ hpi_ne]; congr 1; ring
    have hpi2 : (Real.pi : ℂ) ^ (-(z + 2) / 2) * ((Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) =
        (Real.pi : ℂ) ^ (-((z - 1) / 2)) := by
      rw [hsqrt]
      have h1 : (Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 : ℂ) := (Complex.cpow_one _).symm
      conv_lhs => rhs; left; rw [h1]
      rw [← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne]; congr 1; ring
    have hLHS : Complex.Gammaℝ (z + 2) *
        ((∫ x : ℝ, (x : ℂ) * Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) +
          Complex.I * ∫ x : ℝ, Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) =
        Complex.I * (besselSym ((z + 1) / 2) - besselSym ((z - 1) / 2)) := by
      rw [mul_add, Complex.Gammaℝ_def, mul_assoc, hsch1]
      have hterm2 : (Real.pi : ℂ) ^ (-(z + 2) / 2) * Complex.Gamma ((z + 2) / 2) *
          (Complex.I * ∫ x : ℝ, Complex.exp (-((z + 2) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) =
          (Real.pi : ℂ) ^ (-(z + 2) / 2) * (Complex.I * ((Real.sqrt Real.pi : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) / 2 - 3 / 2) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)))) := by
        rw [← hsch2]; ring
      rw [hterm2]
      have ht1 : (Real.pi : ℂ) ^ (-(z + 2) / 2) *
          (-(Real.pi : ℂ) * Complex.I * (Real.sqrt Real.pi : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) / 2 - 5 / 2) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) =
          -(Complex.I * besselSym ((z - 1) / 2)) := by
        unfold besselSym
        have hrew : (Real.pi : ℂ) ^ (-(z + 2) / 2) *
            (-(Real.pi : ℂ) * Complex.I * (Real.sqrt Real.pi : ℂ)) =
            -(Complex.I * (Real.pi : ℂ) ^ (-((z - 1) / 2))) := by
          rw [← hpi2]; ring
        rw [← mul_assoc, hrew]
        have hint_eq : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) / 2 - 5 / 2) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) =
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z - 1) / 2 - 1) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 2; ring
        rw [hint_eq]; ring
      have ht2 : (Real.pi : ℂ) ^ (-(z + 2) / 2) *
          (Complex.I * ((Real.sqrt Real.pi : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) / 2 - 3 / 2) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)))) =
          Complex.I * besselSym ((z + 1) / 2) := by
        unfold besselSym
        have hrew : (Real.pi : ℂ) ^ (-(z + 2) / 2) * (Complex.I * (Real.sqrt Real.pi : ℂ)) =
            Complex.I * (Real.pi : ℂ) ^ (-((z + 1) / 2)) := by
          rw [← hpi1]; ring
        rw [← mul_assoc (Complex.I : ℂ), ← mul_assoc ((Real.pi : ℂ) ^ (-(z + 2) / 2)), hrew]
        have hint_eq : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) / 2 - 3 / 2) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ))) =
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 1) / 2 - 1) *
              Complex.exp (-(t : ℂ) - ((Real.pi ^ 2 : ℝ) : ℂ) / (t : ℂ)) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 2; ring
        rw [hint_eq]; ring
      rw [ht1, ht2]; ring
    have hsol := congrArg (fun u : ℂ => (Complex.Gammaℝ (z + 2))⁻¹ * u) hLHS
    rw [← mul_assoc, inv_mul_cancel₀ hGRne, one_mul] at hsol
    rw [hsol]; ring
  exact congrFun hfun s

theorem whitMode_base_one (s : ℂ) :
    whitModeInt 1 s * (Complex.Gammaℝ (1 - s + (parityOfInt 1 : ℂ)))⁻¹ =
      Complex.I ^ parityOfInt 1 * lambdaTilde 1 s * whitModeInt 1 (-s) := by
  have hp1 : parityOfInt 1 = 1 := by decide
  rw [hp1, Nat.cast_one, pow_one, lambdaTilde_one, whitMode_one_eq_bessel s, whitMode_one_eq_bessel (-s)]
  have h1 : 1 - s + 1 = 2 - s := by ring
  have h2 : -s + 2 = 2 - s := by ring
  have h3 : (-s + 1) / 2 = -((s - 1) / 2) := by ring
  have h4 : (-s - 1) / 2 = -((s + 1) / 2) := by ring
  rw [h1, h2, h3, h4, besselSym_neg, besselSym_neg]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (Complex.Gammaℝ (s + 2))⁻¹ * (Complex.Gammaℝ (2 - s))⁻¹ * Complex.I *
    (besselSym ((s + 1) / 2) - besselSym ((s - 1) / 2)) * hI2

theorem whitMode_rec2 (m : ℤ) (s : ℂ) :
    whitModeInt (m + 2) s - whitModeInt m s = 2 * Complex.I * whitModeInt (m + 1) (s + 1) := by
  have hfun : (fun z : ℂ => whitModeInt (m + 2) z - whitModeInt m z) =
      fun z => 2 * Complex.I * whitModeInt (m + 1) (z + 1) := by
    refine eq_of_differentiable_of_re_pos
      ((differentiable_whitModeInt (m + 2)).sub (differentiable_whitModeInt m))
      (((differentiable_whitModeInt (m + 1)).comp (differentiable_id.add (differentiable_const 1))).const_mul _) ?_
    intro z hz
    rw [whitModeInt_eq_integral (m + 2) hz, whitModeInt_eq_integral m hz,
      whitModeInt_eq_integral (m + 1) (by simp; linarith)]
    have he_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))‖ = 1 := fun x => by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    have he_cont : Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    have hint : ∀ k : ℤ, Integrable (fun x : ℝ =>
        Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp ((k : ℂ) * (arccotR x : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) := by
      intro k
      have h0 := integrable_whit2Deriv 0 (by simpa using hz) (isSmoothK_mode2Fun (epsOfInt k) k)
      have h1 : Integrable (fun x : ℝ => Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp ((k : ℂ) * (arccotR x : ℂ) * Complex.I)) :=
        h0.congr (Filter.Eventually.of_forall fun x => by simp [whit2Deriv_zero, whit2Core, mode2Fun_rot2K])
      exact h1.norm.mono' (h1.aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, he_norm, mul_one])
    rw [← MeasureTheory.integral_sub (hint (m + 2)) (hint m), ← MeasureTheory.integral_const_mul]
    congr 1; funext x
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hdiff_e : Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) -
        Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) =
        2 * Complex.I * Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) := by
      have hm2 : Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) =
          Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) * Complex.exp ((arccotR x : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hm0 : Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) =
          Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) * Complex.exp (-((arccotR x : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsin : Complex.exp ((arccotR x : ℂ) * Complex.I) - Complex.exp (-((arccotR x : ℂ) * Complex.I)) =
          2 * Complex.I * Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) := by
        rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_sin, sin_arccotR]
        have hsq : Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) =
            ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos,
            Complex.ofReal_exp]
          congr 1; push_cast; ring
        rw [hsq]; push_cast; ring
      rw [hm2, hm0, ← mul_sub, hsin]; ring
    have hexp_s : Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ)) =
        Complex.exp (-((z + 1 + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) -
        Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
          Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))
        = Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            (Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) -
              Complex.exp ((m : ℂ) * (arccotR x : ℂ) * Complex.I)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) := by ring
      _ = 2 * Complex.I * ((Complex.exp (-((z + 1) / 2) * (Real.log (1 + x ^ 2) : ℂ)) *
            Complex.exp (-(1 / 2 : ℂ) * (Real.log (1 + x ^ 2) : ℂ))) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR x : ℂ) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) := by rw [hdiff_e]; ring
      _ = _ := by rw [hexp_s]
  exact congrFun hfun s

theorem whitMode_rec1 (m : ℤ) (s : ℂ) :
    (((m + 1 : ℤ) : ℂ) - s) * whitModeInt m s - (((m + 1 : ℤ) : ℂ) + s) * whitModeInt (m + 2) s =
      (4 * Real.pi * Complex.I : ℂ) * whitModeInt (m + 1) (s - 1) := by
  have hfun : (fun z : ℂ => (((m + 1 : ℤ) : ℂ) - z) * whitModeInt m z -
        (((m + 1 : ℤ) : ℂ) + z) * whitModeInt (m + 2) z) =
      fun z => (4 * Real.pi * Complex.I : ℂ) * whitModeInt (m + 1) (z - 1) := by
    have hL : DifferentiableOn ℂ (fun z : ℂ => (((m + 1 : ℤ) : ℂ) - z) * whitModeInt m z -
        (((m + 1 : ℤ) : ℂ) + z) * whitModeInt (m + 2) z) Set.univ :=
      ((((differentiable_const _).sub differentiable_id).mul (differentiable_whitModeInt m)).sub
        (((differentiable_const _).add differentiable_id).mul (differentiable_whitModeInt (m + 2)))).differentiableOn
    have hR : DifferentiableOn ℂ (fun z : ℂ => (4 * Real.pi * Complex.I : ℂ) * whitModeInt (m + 1) (z - 1)) Set.univ :=
      (((differentiable_whitModeInt (m + 1)).comp (differentiable_id.sub (differentiable_const 1))).const_mul _).differentiableOn
    funext z
    have h1 := eqOn_of_differentiableOn_halfPlane (c := -(|z.re| + 2))
      (hL.mono (Set.subset_univ _)) (hR.mono (Set.subset_univ _)) (a := 1) (by linarith [abs_nonneg z.re]) ?_
    · exact h1 (show -(|z.re| + 2) < z.re by linarith [neg_abs_le z.re])
    · intro w hw
      have hw0 : 0 < w.re := by linarith
      have hwm1 : 0 < (w - 1).re := by simp; linarith
      rw [whitModeInt_eq_integral m hw0, whitModeInt_eq_integral (m + 2) hw0,
        whitModeInt_eq_integral (m + 1) hwm1]
      let g : ℝ → ℂ := fun y => Complex.exp (-(w / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
        Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I)
      let g' : ℝ → ℂ := fun y =>
        ((1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) - w) *
          (Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp ((m : ℂ) * (arccotR y : ℂ) * Complex.I))) -
        ((1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) + w) *
          (Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I)))
      have hint_base : ∀ (z0 : ℂ) (hz0 : 0 < z0.re) (k : ℤ),
          Integrable (fun y : ℝ => Complex.exp (-((z0 + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp ((k : ℂ) * (arccotR y : ℂ) * Complex.I)) := by
        intro z0 hz0 k
        exact (integrable_whit2Deriv 0 (by simpa using hz0) (isSmoothK_mode2Fun (epsOfInt k) k)).congr
          (Filter.Eventually.of_forall fun y => by simp [whit2Deriv_zero, whit2Core, mode2Fun_rot2K])
      have hg_int : Integrable g := by
        have h := hint_base (w - 1) hwm1 (m + 1)
        refine h.congr (Filter.Eventually.of_forall fun y => ?_)
        simp only [g, sub_add_cancel]
      have hg'_int : Integrable g' :=
        ((hint_base w hw0 m).const_mul _).sub ((hint_base w hw0 (m + 2)).const_mul _)
      have hg'_cont : Continuous g' := by
        have hc : ∀ k : ℤ, Continuous (fun y : ℝ =>
            Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
              Complex.exp ((k : ℂ) * (arccotR y : ℂ) * Complex.I)) := fun k =>
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.add (continuous_pow 2)).log fun y => (by positivity : (0 : ℝ) < 1 + y ^ 2).ne')))).mul
            (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.sub Real.continuous_arctan))).mul continuous_const))
        exact (continuous_const.mul (hc m)).sub (continuous_const.mul (hc (m + 2)))
      have htb := tendsto_whit2Deriv_atTop_atBot 0 (s := w - 1) (by simpa using hwm1) (isSmoothK_mode2Fun (epsOfInt (m + 1)) (m + 1))
      have hg_eq : g = whit2Deriv 0 (w - 1) (mode2Fun (epsOfInt (m + 1)) (m + 1)) := by
        funext y; simp [g, whit2Deriv_zero, whit2Core, mode2Fun_rot2K]
      rw [← hg_eq] at htb
      have hibp := integral_ibp_exp_fourier (ξ := 1) one_ne_zero (hasDerivAt_mode_step m w) hg'_cont
        hg_int hg'_int htb.1 htb.2
      simp only [Complex.ofReal_one, mul_one] at hibp
      have he_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))‖ = 1 := fun x => by
        rw [Complex.norm_exp]
        have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero]
      have he_cont : Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
      have hint_e : ∀ k : ℤ, Integrable (fun y : ℝ =>
          Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp ((k : ℂ) * (arccotR y : ℂ) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) := fun k =>
        (hint_base w hw0 k).norm.mono' ((hint_base w hw0 k).aestronglyMeasurable.mul he_cont.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by rw [norm_mul, he_norm, mul_one])
      have hg'_split : (∫ y : ℝ, g' y * Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) =
          (1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) - w) *
            (∫ y : ℝ, Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
              Complex.exp ((m : ℂ) * (arccotR y : ℂ) * Complex.I) *
              Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) -
          (1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) + w) *
            (∫ y : ℝ, Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
              Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I) *
              Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) := by
        have hrew : (fun y : ℝ => g' y * Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) =
            fun y => (1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) - w) *
                (Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
                  Complex.exp ((m : ℂ) * (arccotR y : ℂ) * Complex.I) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) -
              (1 / 2 : ℂ) * (((m + 1 : ℤ) : ℂ) + w) *
                (Complex.exp (-((w + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
                  Complex.exp (((m + 2 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I) *
                  Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ)))) := by
          funext y; simp only [g']; ring
        rw [hrew, MeasureTheory.integral_sub ((hint_e m).const_mul _) ((hint_e (m + 2)).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hg'_split] at hibp
      have hα : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul := congrArg (fun u : ℂ => (4 * Real.pi * Complex.I : ℂ) * u) hibp.symm
      have hcancel : (4 * Real.pi * Complex.I : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ = 2 := by
        field_simp [hα]; ring
      rw [← mul_assoc, hcancel] at hmul
      have hg_rew : ∫ y : ℝ, g y * Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ))) =
          ∫ y : ℝ, Complex.exp (-((w - 1 + 1) / 2) * (Real.log (1 + y ^ 2) : ℂ)) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * (arccotR y : ℂ) * Complex.I) *
            Complex.exp (-(2 * Real.pi * Complex.I * (y : ℂ))) := by
        congr 1; funext y; simp only [g, sub_add_cancel]
      rw [hg_rew] at hmul
      linear_combination hmul
  exact congrFun hfun s

theorem whitMode_fe_all (m : ℤ) (s : ℂ) :
    whitModeInt m s * (Complex.Gammaℝ (1 - s + (parityOfInt m : ℂ)))⁻¹ =
      Complex.I ^ parityOfInt m * lambdaTilde m s * whitModeInt m (-s) := by
  let P : ℤ → Prop := fun k => ∀ z : ℂ,
    whitModeInt k z * (Complex.Gammaℝ (1 - z + (parityOfInt k : ℂ)))⁻¹ =
      Complex.I ^ parityOfInt k * lambdaTilde k z * whitModeInt k (-z)
  have hstep : ∀ k : ℤ, P (k + 1) → (P k ↔ P (k + 2)) := by
    intro k hk1
    have hcontL : Continuous (fun z : ℂ => whitModeInt (k + 2) z * (Complex.Gammaℝ (1 - z + (parityOfInt (k + 2) : ℂ)))⁻¹) :=
      (differentiable_whitModeInt (k + 2)).continuous.mul
        ((Complex.differentiable_Gammaℝ_inv.continuous).comp ((continuous_const.sub continuous_id).add continuous_const))
    have hcontR : Continuous (fun z : ℂ => Complex.I ^ parityOfInt (k + 2) * lambdaTilde (k + 2) z * whitModeInt (k + 2) (-z)) :=
      ((differentiable_lambdaTilde (k + 2)).continuous.const_mul _).mul
        ((differentiable_whitModeInt (k + 2)).continuous.comp continuous_neg)
    have hcontL0 : Continuous (fun z : ℂ => whitModeInt k z * (Complex.Gammaℝ (1 - z + (parityOfInt k : ℂ)))⁻¹) :=
      (differentiable_whitModeInt k).continuous.mul
        ((Complex.differentiable_Gammaℝ_inv.continuous).comp ((continuous_const.sub continuous_id).add continuous_const))
    have hcontR0 : Continuous (fun z : ℂ => Complex.I ^ parityOfInt k * lambdaTilde k z * whitModeInt k (-z)) :=
      ((differentiable_lambdaTilde k).continuous.const_mul _).mul
        ((differentiable_whitModeInt k).continuous.comp continuous_neg)
    have hmid : ∀ z : ℂ,
        (4 * Real.pi * Complex.I : ℂ) * whitModeInt (k + 1) (z - 1) * (Complex.Gammaℝ (1 - z + (parityOfInt k : ℂ)))⁻¹ =
          -(2 * Complex.I * Complex.I ^ parityOfInt k * (((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z *
            whitModeInt (k + 1) (1 - z)) := by
      intro z
      have h1 := hk1 (z - 1)
      have hneg : -(z - 1) = 1 - z := by ring
      rw [hneg] at h1
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by
        have h0 := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
        omega
      rcases hmod with hk0 | hk1m
      · have hpk : parityOfInt k = 0 := by unfold parityOfInt; rw [hk0]; rfl
        have hpk1 : parityOfInt (k + 1) = 1 := by
          unfold parityOfInt; have : (k + 1) % 2 = 1 := by omega
          rw [this]; rfl
        rw [hpk, Nat.cast_zero, add_zero, pow_zero, mul_one]
        rw [hpk1, Nat.cast_one, pow_one] at h1
        have h3z : 1 - (z - 1) + 1 = (1 - z) + 2 := by ring
        rw [h3z] at h1
        have hsh := lambdaTilde_shift_even hk0 z
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hG_rel : (Complex.Gammaℝ (1 - z))⁻¹ =
            ((1 - z) / (2 * Real.pi)) * (Complex.Gammaℝ ((1 - z) + 2))⁻¹ := by
          by_cases hz1 : 1 - z = 0
          · have hG0 : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
            rw [hz1, hG0, _root_.inv_zero, zero_div, zero_mul]
          · rw [Complex.Gammaℝ_add_two hz1]
            have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
            have h2 : (2 : ℂ) ≠ 0 := by norm_num
            by_cases hG : Complex.Gammaℝ (1 - z) = 0
            · simp [hG]
            · field_simp [hz1, hpi, h2, hG]
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        calc (4 * Real.pi * Complex.I : ℂ) * whitModeInt (k + 1) (z - 1) * (Complex.Gammaℝ (1 - z))⁻¹
            = (4 * Real.pi * Complex.I : ℂ) * whitModeInt (k + 1) (z - 1) *
                (((1 - z) / (2 * Real.pi)) * (Complex.Gammaℝ ((1 - z) + 2))⁻¹) := by rw [hG_rel]
          _ = 2 * Complex.I * (1 - z) *
                (whitModeInt (k + 1) (z - 1) * (Complex.Gammaℝ ((1 - z) + 2))⁻¹) := by
              field_simp [hpi]; ring
          _ = 2 * Complex.I * (1 - z) *
                (Complex.I * lambdaTilde (k + 1) (z - 1) * whitModeInt (k + 1) (1 - z)) := by rw [h1]
          _ = 2 * Complex.I ^ 2 * ((1 - z) * lambdaTilde (k + 1) (z - 1)) * whitModeInt (k + 1) (1 - z) := by ring
          _ = -2 * (Complex.I * (((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z) * whitModeInt (k + 1) (1 - z) := by
              rw [hI2, hsh]; ring
          _ = -(2 * Complex.I * (((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z * whitModeInt (k + 1) (1 - z)) := by ring
      · have hpk : parityOfInt k = 1 := by unfold parityOfInt; rw [hk1m]; rfl
        have hpk1 : parityOfInt (k + 1) = 0 := by
          unfold parityOfInt; have : (k + 1) % 2 = 0 := by omega
          rw [this]; rfl
        rw [hpk, Nat.cast_one, pow_one]
        rw [hpk1, Nat.cast_zero, add_zero, pow_zero, one_mul] at h1
        have h2z : 1 - (z - 1) = 1 - z + 1 := by ring
        rw [h2z] at h1
        have hsh := lambdaTilde_shift_odd hk1m z
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        calc (4 * Real.pi * Complex.I : ℂ) * whitModeInt (k + 1) (z - 1) * (Complex.Gammaℝ (1 - z + 1))⁻¹
            = 2 * ((2 * Real.pi * Complex.I : ℂ) * (whitModeInt (k + 1) (z - 1) * (Complex.Gammaℝ (1 - z + 1))⁻¹)) := by ring
          _ = 2 * (((2 * Real.pi * Complex.I : ℂ) * lambdaTilde (k + 1) (z - 1)) * whitModeInt (k + 1) (1 - z)) := by
              rw [h1]; ring
          _ = 2 * ((((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z * whitModeInt (k + 1) (1 - z)) := by
              rw [hsh]
          _ = -(2 * Complex.I * Complex.I * (((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z *
                whitModeInt (k + 1) (1 - z)) := by
              linear_combination 2 * (((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z *
                whitModeInt (k + 1) (1 - z) * hI2
    have hmaster : ∀ z : ℂ,
        (((k + 1 : ℤ) : ℂ) + z) *
          (whitModeInt (k + 2) z * (Complex.Gammaℝ (1 - z + (parityOfInt (k + 2) : ℂ)))⁻¹ -
            Complex.I ^ parityOfInt (k + 2) * lambdaTilde (k + 2) z * whitModeInt (k + 2) (-z)) =
        (((k + 1 : ℤ) : ℂ) - z) *
          (whitModeInt k z * (Complex.Gammaℝ (1 - z + (parityOfInt k : ℂ)))⁻¹ -
            Complex.I ^ parityOfInt k * lambdaTilde k z * whitModeInt k (-z)) := by
      intro z
      rw [parityOfInt_add_two]
      have hr1 := whitMode_rec1 k z
      have hr2 := whitMode_rec2 k (-z)
      have hl := lambdaTilde_step k z
      have hm1 := hmid z
      have h1z : -z + 1 = 1 - z := by ring
      rw [h1z] at hr2
      linear_combination -(Complex.Gammaℝ (1 - z + (parityOfInt k : ℂ)))⁻¹ * hr1 - hm1 -
        Complex.I ^ parityOfInt k * whitModeInt k (-z) * hl -
        Complex.I ^ parityOfInt k * (((k + 1 : ℤ) : ℂ) + z) * lambdaTilde (k + 2) z * hr2
    constructor
    · intro hk
      refine eq_of_linear_mul_eq hcontL hcontR (-((k + 1 : ℤ) : ℂ)) fun z => ?_
      have h0 := hmaster z
      rw [hk z, sub_self, mul_zero] at h0
      have hs : z - -((k + 1 : ℤ) : ℂ) = (((k + 1 : ℤ) : ℂ) + z) := by ring
      rw [hs]
      linear_combination h0
    · intro hk2
      refine eq_of_linear_mul_eq hcontL0 hcontR0 (((k + 1 : ℤ) : ℂ)) fun z => ?_
      have h0 := hmaster z
      rw [hk2 z, sub_self, mul_zero] at h0
      linear_combination h0
  have hall : ∀ k : ℤ, P k ∧ P (k + 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨whitMode_base_zero, whitMode_base_one⟩
    | succ j ih =>
      exact ⟨ih.2, (hstep (j : ℤ) ih.2).mp ih.1⟩
    | pred j ih =>
      have hih1 : P (-(j : ℤ) - 1 + 1) := by simpa [sub_add_cancel] using ih.1
      have hih2 : P (-(j : ℤ) - 1 + 2) := by
        have h : -(j : ℤ) - 1 + 2 = -(j : ℤ) + 1 := by ring
        rw [h]; exact ih.2
      exact ⟨(hstep (-(j : ℤ) - 1) hih1).mpr hih2, hih1⟩
  exact (hall m).1 s

private theorem hasDerivAt_mul_rot2 (g : RealG 2) :
    HasDerivAt (fun t : ℝ => Selberg.Automorphic.Arch.toMat ((g * rot2 t : RealG 2) : RM 2))
      (Selberg.Automorphic.Arch.toMat ((g : RM 2) * rot2X (0 : Fin 1))) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro l
  simp only [Selberg.Automorphic.Arch.toMat, Units.val_mul, Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.const_mul ((g : RM 2) i a) ?_
  change HasDerivAt (fun t : ℝ => rot2Mat t a l) (rot2X (0 : Fin 1) a l) 0
  rw [rot2X_apply]
  have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
  have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
  rw [hj0, hj1]
  fin_cases a <;> fin_cases l
  · simpa [rot2Mat] using Real.hasDerivAt_cos (0 : ℝ)
  · simpa [rot2Mat] using (Real.hasDerivAt_sin (0 : ℝ)).fun_neg
  · simpa [rot2Mat] using Real.hasDerivAt_sin (0 : ℝ)
  · simpa [rot2Mat] using Real.hasDerivAt_cos (0 : ℝ)

private theorem hasDerivAt_archR_rot2X {V : RealG 2 → ℂ} (hV : ArchSmooth V) (g : RealG 2) :
    HasDerivAt (fun t : ℝ => V (g * rot2 t)) (ArchR (rot2X (0 : Fin 1)) V g) 0 := by
  have h1 := Selberg.Automorphic.Arch.hasDerivAt_R hV (rot2X (0 : Fin 1)) g
  have hR : ArchR (rot2X (0 : Fin 1)) V g =
      fderiv ℝ (Selberg.Automorphic.Arch.ext V) (Selberg.Automorphic.Arch.toMat (g : RM 2))
        (Selberg.Automorphic.Arch.toMat ((g : RM 2) * rot2X (0 : Fin 1))) := h1.deriv
  rw [hR]
  have hd : DifferentiableAt ℝ (Selberg.Automorphic.Arch.ext V)
      (Selberg.Automorphic.Arch.toMat (g : RM 2)) :=
    (hV.contDiffAt (Selberg.Automorphic.Arch.isOpen_unitSet.mem_nhds
      (Selberg.Automorphic.Arch.toMat_mem g))).differentiableAt (by simp)
  have hfun : (fun t : ℝ => V (g * rot2 t)) =
      Selberg.Automorphic.Arch.ext V ∘ fun t : ℝ =>
        Selberg.Automorphic.Arch.toMat ((g * rot2 t : RealG 2) : RM 2) := by
    funext t
    exact (Selberg.Automorphic.Arch.ext_toMat V (g * rot2 t)).symm
  have hrot0 : rot2 (0 : ℝ) = 1 := by
    apply Units.ext; ext i l; fin_cases i <;> fin_cases l <;> simp [rot2, rot2Mat]
  have h0 : Selberg.Automorphic.Arch.toMat ((g * rot2 (0 : ℝ) : RealG 2) : RM 2) =
      Selberg.Automorphic.Arch.toMat (g : RM 2) := by
    rw [hrot0, mul_one]
  rw [hfun]
  have hcomp := (h0.symm ▸ hd).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_mul_rot2 g)
  rwa [h0] at hcomp

private theorem archR_zero {n : ℕ} (V : RealG n → ℂ) (g : RealG n) :
    ArchR (0 : RM n) V g = 0 := by
  have h : (fun t : ℝ => V (g * expGL (t • (0 : RM n)))) = fun _ => V g := by
    funext t; rw [smul_zero, Selberg.Automorphic.Arch.expGL_zero, mul_one]
  change deriv (fun t : ℝ => V (g * expGL (t • (0 : RM n)))) 0 = 0
  rw [h, deriv_const]

private theorem archR_neg {n : ℕ} {V : RealG n → ℂ} (hV : ArchSmooth V) (X : RM n) (g : RealG n) :
    ArchR (-X) V g = -ArchR X V g := by
  have h1 := (Selberg.Automorphic.Arch.hasDerivAt_R hV (-X) g).deriv
  have h2 := (Selberg.Automorphic.Arch.hasDerivAt_R hV X g).deriv
  change ArchR (-X) V g = _ at h1
  change ArchR X V g = _ at h2
  rw [h1, h2]
  have hto : Selberg.Automorphic.Arch.toMat ((g : RM n) * (-X)) =
      -Selberg.Automorphic.Arch.toMat ((g : RM n) * X) := by
    funext i l; simp [Selberg.Automorphic.Arch.toMat]
  rw [hto, map_neg]

private theorem hasDerivAt_rot2K_curve {V : RealG 2 → ℂ} (hV : ArchSmooth V)
    (k₀ : Ksub 2) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => V ((k₀ * rot2K φ : Ksub 2) : RealG 2))
      (ArchR (rot2X (0 : Fin 1)) V ((k₀ * rot2K θ : Ksub 2) : RealG 2)) θ := by
  have h0 : HasDerivAt (fun t : ℝ => V (((k₀ * rot2K θ : Ksub 2) : RealG 2) * rot2 t))
      (ArchR (rot2X (0 : Fin 1)) V ((k₀ * rot2K θ : Ksub 2) : RealG 2)) ((fun φ : ℝ => φ - θ) θ) := by
    simpa [sub_self] using hasDerivAt_archR_rot2X hV ((k₀ * rot2K θ : Ksub 2) : RealG 2)
  have hshift : HasDerivAt (fun φ : ℝ => φ - θ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const θ
  have hcomp := HasDerivAt.scomp (h := fun φ : ℝ => φ - θ) θ h0 hshift
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ => ?_)).congr_deriv (one_smul _ _)
  dsimp only [Function.comp_apply]
  have hmul : ((k₀ * rot2K θ : Ksub 2) : RealG 2) * rot2 (φ - θ) =
      ((k₀ * rot2K φ : Ksub 2) : RealG 2) := by
    change ((k₀ : RealG 2) * (rot2K θ : RealG 2)) * (rot2K (φ - θ) : RealG 2) =
      (k₀ : RealG 2) * (rot2K φ : RealG 2)
    rw [mul_assoc, ← Subgroup.coe_mul, rot2K_mul, add_sub_cancel]
  rw [hmul]

private theorem contDiff_rot2K_curve {V : RealG 2 → ℂ} (hV : ArchSmooth V) (k₀ : Ksub 2) :
    ContDiff ℝ ∞ (fun φ : ℝ => V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) := by
  have hfun : (fun φ : ℝ => V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) =
      Selberg.Automorphic.Arch.ext V ∘ fun φ : ℝ =>
        Selberg.Automorphic.Arch.toMat (((k₀ * rot2K φ : Ksub 2) : RealG 2) : RM 2) := by
    funext φ; exact (Selberg.Automorphic.Arch.ext_toMat V _).symm
  rw [hfun]
  refine hV.comp_contDiff ?_ fun φ => Selberg.Automorphic.Arch.toMat_mem _
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro l
  simp only [Selberg.Automorphic.Arch.toMat, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  refine ContDiff.sum fun a _ => contDiff_const.mul ?_
  change ContDiff ℝ ∞ (fun φ : ℝ => rot2Mat φ a l)
  fin_cases a <;> fin_cases l
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.neg
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos

private theorem lieIter_rot2K_eq (L : List (Fin 2 × Fin 2)) {V : RealG 2 → ℂ} (hV : ArchSmooth V) :
    (∀ g, lieIter L V g = 0) ∨
      ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ (k₀ : Ksub 2) (θ : ℝ),
        lieIter L V ((k₀ * rot2K θ : Ksub 2) : RealG 2) =
          s * iteratedDeriv L.length (fun φ : ℝ => V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) θ := by
  induction L with
  | nil =>
    right
    exact ⟨1, by simp, fun k₀ θ => by simp [lieIter]⟩
  | cons p L ih =>
    have hsmL : ArchSmooth (lieIter L V) := smooth_lieIter L hV
    rcases ih with hzero | ⟨s, hs, heq⟩
    · left
      intro g
      simp only [lieIter, List.foldr_cons]
      have h0 : (fun t : ℝ => lieIter L V (g * expGL (t • soBasis 2 p))) = fun _ => 0 := by
        funext t; exact hzero _
      change deriv (fun t : ℝ => lieIter L V (g * expGL (t • soBasis 2 p))) 0 = 0
      rw [h0, deriv_const]
    · rcases p with ⟨a, b⟩
      have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
      have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
      fin_cases a <;> fin_cases b
      · left; intro g
        change ArchR (soBasis 2 (0, 0)) (lieIter L V) g = 0
        have h0 : soBasis 2 (0, 0) = 0 := by unfold soBasis; simp
        rw [h0, archR_zero]
      · right
        refine ⟨-s, by rwa [norm_neg], fun k₀ θ => ?_⟩
        change ArchR (soBasis 2 (0, 1)) (lieIter L V) ((k₀ * rot2K θ : Ksub 2) : RealG 2) =
          -s * iteratedDeriv (L.length + 1) (fun φ : ℝ => V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) θ
        have hso : soBasis 2 (0, 1) = -rot2X (0 : Fin 1) := by
          unfold rot2X; rw [hj0, hj1, neg_neg]
        rw [hso, archR_neg hsmL]
        have hd := (hasDerivAt_rot2K_curve hsmL k₀ θ).deriv
        rw [← hd]
        have hfn : (fun φ : ℝ => lieIter L V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) =
            fun φ => s * iteratedDeriv L.length (fun ψ : ℝ => V ((k₀ * rot2K ψ : Ksub 2) : RealG 2)) φ :=
          funext (heq k₀)
        rw [hfn, deriv_const_mul_field', iteratedDeriv_succ]
        ring
      · right
        refine ⟨s, hs, fun k₀ θ => ?_⟩
        change ArchR (soBasis 2 (1, 0)) (lieIter L V) ((k₀ * rot2K θ : Ksub 2) : RealG 2) =
          s * iteratedDeriv (L.length + 1) (fun φ : ℝ => V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) θ
        have hso : soBasis 2 (1, 0) = rot2X (0 : Fin 1) := by
          unfold rot2X soBasis; rw [hj0, hj1, neg_sub]
        rw [hso]
        have hd := (hasDerivAt_rot2K_curve hsmL k₀ θ).deriv
        rw [← hd]
        have hfn : (fun φ : ℝ => lieIter L V ((k₀ * rot2K φ : Ksub 2) : RealG 2)) =
            fun φ => s * iteratedDeriv L.length (fun ψ : ℝ => V ((k₀ * rot2K ψ : Ksub 2) : RealG 2)) φ :=
          funext (heq k₀)
        rw [hfn, deriv_const_mul_field', iteratedDeriv_succ]
      · left; intro g
        change ArchR (soBasis 2 (1, 1)) (lieIter L V) g = 0
        have h0 : soBasis 2 (1, 1) = 0 := by unfold soBasis; simp
        rw [h0, archR_zero]

private theorem cmNorm_le_of_iteratedDeriv_rot2K {ε : Fin 2 → Bool} (h : IndSpace 2 ε)
    (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ r ≤ N, ∀ θ : ℝ, ‖iteratedDeriv r (fun φ : ℝ => h.toFun (rot2K φ)) θ‖ ≤ B) :
    cmNorm N h.toFun ≤ (Fintype.card (SoWord 2 N) : ℝ) * B := by
  unfold cmNorm
  calc ∑ w : SoWord 2 N, supK (lieWord w (flatExt h.toFun))
      ≤ ∑ _w : SoWord 2 N, B := by
        refine Finset.sum_le_sum fun w _ => ?_
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        dsimp only
        unfold lieWord
        rcases lieIter_rot2K_eq (List.ofFn w.2) h.smooth with hzero | ⟨s, hs, heq⟩
        · rw [hzero, norm_zero]; exact hB
        · obtain ⟨θ, rfl | rfl⟩ := ksub2_eq_rot2K_or_d2Neg0K k
          · have h1 := heq 1 θ
            simp only [one_mul] at h1
            rw [h1, norm_mul, hs, one_mul, List.length_ofFn]
            have hfn : (fun φ : ℝ => flatExt h.toFun ((rot2K φ : Ksub 2) : RealG 2)) =
                fun φ => h.toFun (rot2K φ) := funext fun φ => flatExt_k h.toFun (rot2K φ)
            rw [hfn]
            exact hbd w.1.val (Nat.lt_succ_iff.mp w.1.2) θ
          · have h1 := heq d2Neg0K θ
            rw [h1, norm_mul, hs, one_mul, List.length_ofFn]
            have hd : ((d2Neg0K : RealG 2) : RM 2) = Matrix.diagonal ![-1, 1] := by
              ext i l; fin_cases i <;> fin_cases l <;> simp [d2Neg0K, d2Neg0Mat]
            have hfn : (fun φ : ℝ => flatExt h.toFun (((d2Neg0K * rot2K φ : Ksub 2) : RealG 2))) =
                fun φ => (-1 : ℂ) ^ (ε 0).toNat * h.toFun (rot2K φ) := by
              funext φ
              rw [flatExt_k h.toFun (d2Neg0K * rot2K φ), h.signEquiv d2Neg0K ![-1, 1] hd (rot2K φ)]
              unfold signChar; rw [Fin.prod_univ_two]; simp
            rw [hfn, iteratedDeriv_const_mul_field, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            exact hbd w.1.val (Nat.lt_succ_iff.mp w.1.2) θ
    _ = (Fintype.card (SoWord 2 N) : ℝ) * B := by simp

private theorem contDiff_iteratedDeriv_infty {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (r : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv r g) := by
  induction r with
  | zero => simpa using hg
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem periodic_iteratedDeriv {g : ℝ → ℂ} {T : ℝ} (hg : Function.Periodic g T) (r : ℕ) :
    Function.Periodic (iteratedDeriv r g) T := by
  induction r with
  | zero => simpa using hg
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hcomp : (fun y : ℝ => iteratedDeriv r g (y + T)) = iteratedDeriv r g := funext ih
    have h1 := deriv_comp_add_const (iteratedDeriv r g) T x
    rw [hcomp] at h1
    exact h1.symm

private theorem fourierCoeffOn_iteratedDeriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) {m : ℤ} (hm : m ≠ 0) (r : ℕ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (iteratedDeriv r g) m =
      (Complex.I * (m : ℂ)) ^ r * fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) g m := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  induction r with
  | zero => simp
  | succ r ih =>
    have hcr : ContDiff ℝ ∞ (iteratedDeriv r g) := contDiff_iteratedDeriv_infty hg r
    have hcr1 : ContDiff ℝ ∞ (iteratedDeriv (r + 1) g) := contDiff_iteratedDeriv_infty hg (r + 1)
    have hper_r := periodic_iteratedDeriv hper r
    have hstep := fourierCoeffOn_of_hasDerivAt h2pi hm
      (f := iteratedDeriv r g) (f' := iteratedDeriv (r + 1) g)
      (fun x _ => by
        rw [iteratedDeriv_succ]
        exact (hcr.differentiable (by simp) x).hasDerivAt)
      (hcr1.continuous.intervalIntegrable _ _)
    have hsub0 : iteratedDeriv r g (2 * Real.pi) - iteratedDeriv r g 0 = 0 := by
      have := hper_r 0; rw [zero_add] at this; rw [this, sub_self]
    rw [hsub0, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hstep
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hmul := congrArg (fun z : ℂ => (Complex.I * (m : ℂ)) * z) hstep
    have hcancel : (Complex.I * (m : ℂ)) * (1 / (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        -(((2 * Real.pi : ℝ) : ℂ) * fourierCoeffOn h2pi (iteratedDeriv (r + 1) g) m)) =
        fourierCoeffOn h2pi (iteratedDeriv (r + 1) g) m := by
      push_cast; field_simp [hpi, hm_ne, h2, Complex.I_ne_zero]
    rw [hcancel] at hmul
    rw [← hmul, ih, pow_succ]; ring

private theorem summable_inv_int_sq : Summable (fun m : ℤ => ((m : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)
    exact h.congr fun n => by rw [one_div, Real.rpow_two]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simp [hnat], by simp [hnat]⟩

private def fourierPartial {ε : Fin 2 → Bool} (c : ℤ → ℂ) (M : ℕ) : IndSpace 2 ε :=
  ∑ m ∈ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 2 = (relParity ε 0 : ℤ))).attach,
    c m.1 • mode2 ε m.1 (Finset.mem_filter.mp m.2).2

private theorem fourier_approx_cmNorm {ε : Fin 2 → Bool} (f : IndSpace 2 ε) :
    ∃ c : ℤ → ℂ,
      (∀ m : ℤ, m % 2 ≠ (relParity ε 0 : ℤ) → c m = 0) ∧
      ∀ N : ℕ, Tendsto (fun M : ℕ => cmNorm N (f - fourierPartial c M).toFun) atTop (𝓝 0) := by
  let g : ℝ → ℂ := fun φ => f.toFun (rot2K φ)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  let c : ℤ → ℂ := fun m => fourierCoeffOn h2pi g m
  have hg_smooth : ContDiff ℝ ∞ g := by
    have heq : g = fun φ : ℝ => flatExt f.toFun (((1 : Ksub 2) * rot2K φ : Ksub 2) : RealG 2) :=
      funext fun φ => by simp [g, one_mul, flatExt_k]
    rw [heq]
    exact contDiff_rot2K_curve f.smooth 1
  have hg_per : Function.Periodic g (2 * Real.pi) := fun φ => by
    simp only [g]
    congr 1
    apply Subtype.ext; apply Units.ext; ext i l
    change rot2Mat (φ + 2 * Real.pi) i l = rot2Mat φ i l
    fin_cases i <;> fin_cases l <;> simp [rot2Mat, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hg_half : ∀ φ : ℝ, g (φ + Real.pi) = (-1 : ℂ) ^ (relParity ε 0) * g φ := by
    intro φ
    let dNeg : Ksub 2 := ⟨⟨Matrix.diagonal ![-1, -1], Matrix.diagonal ![-1, -1],
      by ext i l; fin_cases i <;> fin_cases l <;> simp,
      by ext i l; fin_cases i <;> fin_cases l <;> simp⟩, by
      ext i l; fin_cases i <;> fin_cases l <;> simp⟩
    have hrot_pi : rot2K (φ + Real.pi) = dNeg * rot2K φ := by
      apply Subtype.ext; apply Units.ext; ext i l
      change rot2Mat (φ + Real.pi) i l = (Matrix.diagonal (![-1, -1] : Fin 2 → ℝ) * rot2Mat φ) i l
      fin_cases i <;> fin_cases l <;> simp [rot2Mat, Matrix.diagonal_mul, Real.cos_add_pi, Real.sin_add_pi]
    have hd : ((dNeg : RealG 2) : RM 2) = Matrix.diagonal ![-1, -1] := rfl
    change f.toFun (rot2K (φ + Real.pi)) = _
    rw [hrot_pi, f.signEquiv dNeg ![-1, -1] hd (rot2K φ)]
    congr 1
    unfold signChar relParity pairParity j0 j1
    rw [Fin.prod_univ_two]
    cases h0 : ε 0 <;> cases h1 : ε 1 <;> simp [h0, h1]
  have hc_parity : ∀ m : ℤ, m % 2 ≠ (relParity ε 0 : ℤ) → c m = 0 := by
    intro m hm
    unfold c
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_div, smul_eq_mul, Complex.real_smul]
    have hshift : ∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-m) (x : AddCircle (2 * Real.pi)) * g x =
        ∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-m) ((x + Real.pi : ℝ) : AddCircle (2 * Real.pi)) * g (x + Real.pi) := by
      have hper_int : Function.Periodic (fun x : ℝ => fourier (-m) (x : AddCircle (2 * Real.pi)) * g x) (2 * Real.pi) := by
        intro x
        dsimp only
        have h1 : ((x + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
          simp
        rw [h1, hg_per x]
      have h1 := hper_int.intervalIntegral_add_eq Real.pi 0
      rw [zero_add] at h1
      have h2 := intervalIntegral.integral_comp_add_right
        (fun x : ℝ => fourier (-m) (x : AddCircle (2 * Real.pi)) * g x) Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h2
      rw [← h1, h2]
    have hphase : ∀ x : ℝ, fourier (-m) ((x + Real.pi : ℝ) : AddCircle (2 * Real.pi)) * g (x + Real.pi) =
        ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (relParity ε 0)) * (fourier (-m) (x : AddCircle (2 * Real.pi)) * g x) := by
      intro x
      simp only [fourier_coe_apply, hg_half x]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * ((x + Real.pi : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
          2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (2 * Real.pi : ℝ) +
          ((-m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hpi]; ring
      have hinv_m : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
        have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul,
            show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow]
        exact inv_eq_of_mul_eq_one_left hsq
      rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, _root_.zpow_neg, hinv_m]
      ring
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (relParity ε 0) = -1 := by
      have hdiv : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
      have hm_mod : m % 2 = 0 ∨ m % 2 = 1 := by
        have := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2)
        omega
      have he_le : relParity ε 0 = 0 ∨ relParity ε 0 = 1 := by
        have := relParity_le_one ε 0; omega
      rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow, one_mul]
      rcases hm_mod with h1 | h1 <;> rcases he_le with h2 | h2
      · exfalso; exact hm (by omega)
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exfalso; exact hm (by omega)
    have hneg : ∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-m) (x : AddCircle (2 * Real.pi)) * g x =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-m) (x : AddCircle (2 * Real.pi)) * g x) := by
      conv_lhs => rw [hshift]
      simp_rw [hphase, hsign, neg_one_mul]
      rw [intervalIntegral.integral_neg]
    have hzero : ∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-m) (x : AddCircle (2 * Real.pi)) * g x = 0 := by
      have : (2 : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), fourier (-m) (x : AddCircle (2 * Real.pi)) * g x = 0 := by
        linear_combination hneg
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hcongr : ∫ x in (0 : ℝ)..(2 * Real.pi),
        (fourier (-m) (x : AddCircle (2 * Real.pi - 0)) : ℂ) * g x =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (fourier (-m) (x : AddCircle (2 * Real.pi)) : ℂ) * g x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      congr 1
      simp only [fourier_coe_apply, sub_zero]
    rw [hcongr, hzero, mul_zero]
  refine ⟨c, hc_parity, fun N => ?_⟩
  have hsum_r : ∀ r : ℕ, Summable (fun m : ℤ => ‖c m‖ * |(m : ℝ)| ^ r) := by
    intro r
    have hcr2 : Continuous (iteratedDeriv (r + 2) g) := (contDiff_iteratedDeriv_infty hg_smooth (r + 2)).continuous
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hcr2.continuousOn
    have hbd_m : ∀ m : ℤ, m ≠ 0 → ‖c m‖ * |(m : ℝ)| ^ r ≤ max 0 B * ((m : ℝ) ^ 2)⁻¹ := by
      intro m hm
      have hfcr := fourierCoeffOn_iteratedDeriv hg_smooth hg_per hm (r + 2)
      have hfc_le : ‖fourierCoeffOn h2pi (iteratedDeriv (r + 2) g) m‖ ≤ max 0 B := by
        rw [fourierCoeffOn_eq_integral, sub_zero, one_div, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr h2pi)]
        have hint_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-m) (x : AddCircle (2 * Real.pi)) • iteratedDeriv (r + 2) g x‖ ≤
            max 0 B * |2 * Real.pi - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
          rw [Set.uIoc_of_le h2pi.le] at hx
          rw [norm_smul]
          have hfnorm : ‖fourier (-m) (x : AddCircle (2 * Real.pi))‖ = 1 := by
            rw [fourier_coe_apply, Complex.norm_exp]
            have hre : (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ)).re = 0 := by
              have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
              have : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
                  ((((-m : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
                push_cast; field_simp [hpi]
              rw [this]; simp [Complex.mul_re]
            rw [hre, Real.exp_zero]
          rw [hfnorm, one_mul]
          exact (hB x ⟨hx.1.le, hx.2⟩).trans (le_max_right 0 B)
        rw [sub_zero, abs_of_pos h2pi] at hint_le
        calc (2 * Real.pi)⁻¹ * ‖∫ x in (0 : ℝ)..(2 * Real.pi), _‖
            ≤ (2 * Real.pi)⁻¹ * (max 0 B * (2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi.le)
          _ = max 0 B := by field_simp [h2pi.ne']
      rw [hfcr, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        pow_add, sq_abs] at hfc_le
      have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hm)
      calc ‖c m‖ * |(m : ℝ)| ^ r = (|(m : ℝ)| ^ r * (m : ℝ) ^ 2 * ‖c m‖) * ((m : ℝ) ^ 2)⁻¹ := by
            field_simp [hm2.ne']
        _ ≤ max 0 B * ((m : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hfc_le (inv_nonneg.mpr hm2.le)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (f := fun m : ℤ => if m = 0 then ‖c 0‖ * |(0 : ℝ)| ^ r else max 0 B * ((m : ℝ) ^ 2)⁻¹) ?_ ?_
    · intro m
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, ↓reduceIte]; exact hbd_m m hm
    · have h1 := summable_inv_int_sq.mul_left (max 0 B)
      refine h1.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun m hm => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
      by_contra hne
      exact hm (by simp [hne])
  have hhasSum_r : ∀ (r : ℕ) (φ : ℝ),
      HasSum (fun m : ℤ => c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I))
        (iteratedDeriv r g φ) := by
    intro r φ
    have hcr : ContDiff ℝ ∞ (iteratedDeriv r g) := contDiff_iteratedDeriv_infty hg_smooth r
    have hper_r := periodic_iteratedDeriv hg_per r
    let G : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨AddCircle.liftIoc (2 * Real.pi) 0 (iteratedDeriv r g),
        AddCircle.liftIoc_continuous (by simpa using (hper_r 0).symm) hcr.continuous.continuousOn⟩
    have hG_coeff : ∀ m : ℤ, fourierCoeff G m = (Complex.I * (m : ℂ)) ^ r * c m := by
      intro m
      change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (iteratedDeriv r g)) m = _
      rw [fourierCoeff_liftIoc_eq]
      have heq_on : fourierCoeffOn (lt_add_of_pos_right 0 hT.out) (iteratedDeriv r g) m =
          fourierCoeffOn h2pi (iteratedDeriv r g) m := by
        rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]; simp
      rw [heq_on]
      by_cases hm : m = 0
      · subst hm
        cases r with
        | zero => simp [c]
        | succ r =>
          simp only [Int.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero r), zero_mul]
          rw [fourierCoeffOn_eq_integral]
          simp only [neg_zero, fourier_zero, sub_zero, one_div, smul_eq_mul, Complex.real_smul]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
            (f := iteratedDeriv r g) (f' := iteratedDeriv (r + 1) g)
            (fun x _ => by
              rw [iteratedDeriv_succ]
              exact ((contDiff_iteratedDeriv_infty hg_smooth r).differentiable (by simp) x).hasDerivAt)
            (hcr.continuous.intervalIntegrable 0 (2 * Real.pi))
          have h0 := periodic_iteratedDeriv hg_per r 0
          rw [zero_add] at h0
          simp only [one_mul]
          rw [hftc, h0, sub_self, mul_zero]
      · exact fourierCoeffOn_iteratedDeriv hg_smooth hg_per hm r
    have hG_summ : Summable (fourierCoeff G) := by
      refine Summable.of_norm_bounded (hsum_r r) fun m => ?_
      rw [hG_coeff m, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_comm]
    have hpt := has_pointwise_sum_fourier_series_of_summable hG_summ (φ : AddCircle (2 * Real.pi))
    have hG_eval : G (φ : AddCircle (2 * Real.pi)) = iteratedDeriv r g φ := by
      let k : ℤ := Int.ceil (φ / (2 * Real.pi)) - 1
      let ψ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
      have hψ_mem : ψ ∈ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
        rw [zero_add]
        have h1 : φ / (2 * Real.pi) ≤ (Int.ceil (φ / (2 * Real.pi)) : ℝ) := Int.le_ceil _
        have h2 : (Int.ceil (φ / (2 * Real.pi)) : ℝ) - 1 < φ / (2 * Real.pi) := by
          have := Int.ceil_lt_add_one (φ / (2 * Real.pi)); linarith
        have hmul1 : φ ≤ (Int.ceil (φ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp h1
        have hmul2 : ((Int.ceil (φ / (2 * Real.pi)) : ℝ) - 1) * (2 * Real.pi) < φ := (lt_div_iff₀ h2pi).mp h2
        simp only [ψ, k, Int.cast_sub, Int.cast_one]
        constructor <;> linarith
      have hcoe : (φ : AddCircle (2 * Real.pi)) = (ψ : AddCircle (2 * Real.pi)) := by
        rw [QuotientAddGroup.eq, neg_add_eq_sub]
        have : ψ - φ = (-k) • (2 * Real.pi) := by simp [ψ, zsmul_eq_mul]
        rw [this]
        exact ⟨-k, rfl⟩
      have hper_k : iteratedDeriv r g ψ = iteratedDeriv r g φ := by
        have := hper_r.int_mul (-k) φ
        simpa [ψ, sub_eq_add_neg, neg_mul] using this
      change AddCircle.liftIoc (2 * Real.pi) 0 (iteratedDeriv r g) (φ : AddCircle (2 * Real.pi)) = _
      rw [hcoe, AddCircle.liftIoc_coe_apply hψ_mem, hper_k]
    rw [hG_eval] at hpt
    refine hpt.congr_fun fun m => ?_
    rw [hG_coeff m, smul_eq_mul, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (φ : ℂ) / (2 * Real.pi : ℝ) =
        (m : ℂ) * (φ : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    rw [harg]; ring
  have hiter_mode : ∀ (r : ℕ) (m : ℤ) (hm : m % 2 = (relParity ε 0 : ℤ)) (φ : ℝ),
      iteratedDeriv r (fun ψ : ℝ => (mode2 ε m hm).toFun (rot2K ψ)) φ =
        (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) := by
    intro r m hm
    have hfn : (fun ψ : ℝ => (mode2 ε m hm).toFun (rot2K ψ)) =
        fun ψ : ℝ => Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) := funext fun ψ => mode2Fun_rot2K ε m ψ
    rw [hfn]
    induction r with
    | zero => intro φ; simp
    | succ r ih =>
      intro φ
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv r (fun ψ : ℝ => Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I)) =
          fun ψ : ℝ => (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I) := funext ih
      rw [heq, deriv_const_mul_field']
      have hd : HasDerivAt (fun ψ : ℝ => Complex.exp ((m : ℂ) * (ψ : ℂ) * Complex.I))
          ((Complex.I * (m : ℂ)) * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) φ := by
        have h1 : HasDerivAt (fun ψ : ℝ => (m : ℂ) * (ψ : ℂ) * Complex.I) (Complex.I * (m : ℂ)) φ := by
          have := (((hasDerivAt_id φ).ofReal_comp.const_mul (m : ℂ)).mul_const Complex.I)
          refine this.congr_deriv ?_; simp only [Complex.ofReal_one]; ring
        simpa [mul_comm] using h1.cexp
      dsimp only
      rw [hd.deriv, pow_succ]; ring
  let tail : ℕ → ℝ := fun M =>
    ∑ r ∈ Finset.range (N + 1),
      ((∑' m : ℤ, ‖c m‖ * |(m : ℝ)| ^ r) - ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c m‖ * |(m : ℝ)| ^ r)
  have htail_nonneg : ∀ M : ℕ, 0 ≤ tail M := fun M =>
    Finset.sum_nonneg fun r _ => sub_nonneg.mpr
      ((hsum_r r).sum_le_tsum (Finset.Icc (-(M : ℤ)) (M : ℤ)) fun _ _ => by positivity)
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hterm : ∀ r : ℕ, Tendsto (fun M : ℕ =>
        (∑' m : ℤ, ‖c m‖ * |(m : ℝ)| ^ r) - ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c m‖ * |(m : ℝ)| ^ r)
        atTop (𝓝 0) := by
      intro r
      have hmono : Tendsto (fun M : ℕ => Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun S => ?_
        refine ⟨S.sup (fun m : ℤ => m.natAbs), fun M hM => ?_⟩
        intro m hm
        have hle : m.natAbs ≤ M := (Finset.le_sup (f := fun x : ℤ => x.natAbs) hm).trans hM
        rw [Finset.mem_Icc]
        omega
      have hconv := (hsum_r r).hasSum.comp hmono
      simpa using (tendsto_const_nhds (x := ∑' m : ℤ, ‖c m‖ * |(m : ℝ)| ^ r)).sub hconv
    simpa [tail] using tendsto_finsetSum (Finset.range (N + 1)) fun r _ => hterm r
  have htail_mul : Tendsto (fun M : ℕ => (Fintype.card (SoWord 2 N) : ℝ) * tail M) atTop (𝓝 0) := by
    have h := htail_zero.const_mul (Fintype.card (SoWord 2 N) : ℝ)
    rw [mul_zero] at h; exact h
  have hle_M : ∀ M : ℕ, cmNorm N (f - fourierPartial c M).toFun ≤ (Fintype.card (SoWord 2 N) : ℝ) * tail M := by
    intro M
    refine cmNorm_le_of_iteratedDeriv_rot2K (f - fourierPartial c M) N (htail_nonneg M) fun r hr φ => ?_
    let S_M : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    let F_M : Finset ℤ := S_M.filter (fun m => m % 2 = (relParity ε 0 : ℤ))
    have hdiff_eval :
        iteratedDeriv r (fun ψ : ℝ => (f - fourierPartial c M).toFun (rot2K ψ)) φ =
        iteratedDeriv r g φ - ∑ m ∈ S_M, c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) := by
      have hfn_sub : (fun ψ : ℝ => (f - fourierPartial c M).toFun (rot2K ψ)) =
          g - fun ψ : ℝ => ∑ m ∈ F_M.attach, c m.1 * (mode2 ε m.1 (Finset.mem_filter.mp m.2).2).toFun (rot2K ψ) := by
        funext ψ
        have heval : ∀ (S : Finset ℤ) (hS : ∀ m ∈ S, m % 2 = (relParity ε 0 : ℤ)),
            (∑ m ∈ S.attach, c m.1 • mode2 ε m.1 (hS m.1 m.2)).toFun (rot2K ψ) =
              ∑ m ∈ S.attach, c m.1 * (mode2 ε m.1 (hS m.1 m.2)).toFun (rot2K ψ) := by
          intro S hS
          classical
          induction S using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            have h1 : (∑ m ∈ (insert a s).attach, c m.1 • mode2 ε m.1 (hS m.1 m.2)) =
                c a • mode2 ε a (hS a (Finset.mem_insert_self a s)) +
                ∑ m ∈ s.attach, c m.1 • mode2 ε m.1 (hS m.1 (Finset.mem_insert_of_mem m.2)) := by
              rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image]
              intro x _ y _ hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
            have h2 : (∑ m ∈ (insert a s).attach, c m.1 * (mode2 ε m.1 (hS m.1 m.2)).toFun (rot2K ψ)) =
                c a * (mode2 ε a (hS a (Finset.mem_insert_self a s))).toFun (rot2K ψ) +
                ∑ m ∈ s.attach, c m.1 * (mode2 ε m.1 (hS m.1 (Finset.mem_insert_of_mem m.2))).toFun (rot2K ψ) := by
              rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image]
              intro x _ y _ hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
            rw [h1, h2]
            change c a * (mode2 ε a (hS a (Finset.mem_insert_self a s))).toFun (rot2K ψ) +
              (∑ m ∈ s.attach, c m.1 • mode2 ε m.1 (hS m.1 (Finset.mem_insert_of_mem m.2))).toFun (rot2K ψ) = _
            rw [ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))]
        change f.toFun (rot2K ψ) - (fourierPartial c M).toFun (rot2K ψ) = _
        unfold fourierPartial
        rw [heval F_M (fun m hm => (Finset.mem_filter.mp hm).2)]
        rfl
      rw [hfn_sub]
      have hsm_mode : ∀ (m : ℤ) (hm : m % 2 = (relParity ε 0 : ℤ)),
          ContDiff ℝ ∞ (fun ψ : ℝ => (mode2 ε m hm).toFun (rot2K ψ)) := fun m hm => by
        have heq : (fun ψ : ℝ => (mode2 ε m hm).toFun (rot2K ψ)) =
            fun ψ : ℝ => flatExt (mode2Fun ε m) (((1 : Ksub 2) * rot2K ψ : Ksub 2) : RealG 2) :=
          funext fun ψ => by simp [one_mul, flatExt_k, mode2]
        rw [heq]; exact contDiff_rot2K_curve (isSmoothK_mode2Fun ε m) 1
      have hsm_sum : ContDiff ℝ ∞ (fun ψ : ℝ =>
          ∑ m ∈ F_M.attach, c m.1 * (mode2 ε m.1 (Finset.mem_filter.mp m.2).2).toFun (rot2K ψ)) :=
        ContDiff.sum fun m _ => contDiff_const.mul (hsm_mode m.1 _)
      rw [iteratedDeriv_sub (hg_smooth.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).contDiffAt
        (hsm_sum.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).contDiffAt]
      congr 1
      have hiter_sum : ∀ (S : Finset ℤ) (hS : ∀ m ∈ S, m % 2 = (relParity ε 0 : ℤ)),
          iteratedDeriv r (fun ψ : ℝ => ∑ m ∈ S.attach, c m.1 * (mode2 ε m.1 (hS m.1 m.2)).toFun (rot2K ψ)) φ =
            ∑ m ∈ S.attach, c m.1 * iteratedDeriv r (fun ψ : ℝ => (mode2 ε m.1 (hS m.1 m.2)).toFun (rot2K ψ)) φ := by
        intro S hS
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hfn : (fun ψ : ℝ => ∑ m ∈ (insert a s).attach, c m.1 * (mode2 ε m.1 (hS m.1 m.2)).toFun (rot2K ψ)) =
              (fun ψ : ℝ => c a * (mode2 ε a (hS a (Finset.mem_insert_self a s))).toFun (rot2K ψ)) +
              fun ψ : ℝ => ∑ m ∈ s.attach, c m.1 * (mode2 ε m.1 (hS m.1 (Finset.mem_insert_of_mem m.2))).toFun (rot2K ψ) := by
            funext ψ
            rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]),
              Finset.sum_image (fun x _ y _ hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))]
            rfl
          have ha_sm : ContDiff ℝ ∞ (fun ψ : ℝ => c a * (mode2 ε a (hS a (Finset.mem_insert_self a s))).toFun (rot2K ψ)) :=
            contDiff_const.mul (hsm_mode a _)
          have hs_sm : ContDiff ℝ ∞ (fun ψ : ℝ => ∑ m ∈ s.attach, c m.1 * (mode2 ε m.1 (hS m.1 (Finset.mem_insert_of_mem m.2))).toFun (rot2K ψ)) :=
            ContDiff.sum fun m _ => contDiff_const.mul (hsm_mode m.1 _)
          rw [hfn, iteratedDeriv_add (ha_sm.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).contDiffAt
            (hs_sm.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).contDiffAt,
            iteratedDeriv_const_mul_field, ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))]
          rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image]
          intro x _ y _ hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
      rw [hiter_sum F_M (fun m hm => (Finset.mem_filter.mp hm).2)]
      simp_rw [hiter_mode, ← mul_assoc]
      rw [Finset.sum_attach (s := F_M) (f := fun m => c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hmS hmF => ?_
      have hne : m % 2 ≠ (relParity ε 0 : ℤ) := fun he => hmF (Finset.mem_filter.mpr ⟨hmS, he⟩)
      rw [hc_parity m hne, zero_mul, zero_mul]
    rw [hdiff_eval]
    have hbd_r : ‖iteratedDeriv r g φ -
          ∑ m ∈ S_M, c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖ ≤
        (∑' m : ℤ, ‖c m‖ * |(m : ℝ)| ^ r) - ∑ m ∈ S_M, ‖c m‖ * |(m : ℝ)| ^ r := by
      have htend : Tendsto (fun S : Finset ℤ =>
          ‖(∑ m ∈ S, c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) -
            ∑ m ∈ S_M, c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖)
          atTop (𝓝 ‖iteratedDeriv r g φ -
            ∑ m ∈ S_M, c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖) :=
        (Tendsto.sub (hhasSum_r r φ) tendsto_const_nhds).norm
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop S_M] with S hS
      rw [← Finset.sum_sdiff hS, add_sub_cancel_right]
      have hnorm_m : ∀ m : ℤ,
          ‖c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖ =
            ‖c m‖ * |(m : ℝ)| ^ r := fun m => by
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
          Complex.norm_exp]
        have hre : ((m : ℂ) * (φ : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
        rw [hre, Real.exp_zero, mul_one]
      calc ‖∑ m ∈ S \ S_M, c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖
          ≤ ∑ m ∈ S \ S_M, ‖c m * (Complex.I * (m : ℂ)) ^ r * Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)‖ :=
            norm_sum_le _ _
        _ = ∑ m ∈ S \ S_M, ‖c m‖ * |(m : ℝ)| ^ r := Finset.sum_congr rfl fun m _ => hnorm_m m
        _ = (∑ m ∈ S, ‖c m‖ * |(m : ℝ)| ^ r) - ∑ m ∈ S_M, ‖c m‖ * |(m : ℝ)| ^ r := by
            rw [← Finset.sum_sdiff hS, add_sub_cancel_right]
        _ ≤ (∑' m : ℤ, ‖c m‖ * |(m : ℝ)| ^ r) - ∑ m ∈ S_M, ‖c m‖ * |(m : ℝ)| ^ r :=
            sub_le_sub_right ((hsum_r r).sum_le_tsum S fun _ _ => by positivity) _
    exact hbd_r.trans (Finset.single_le_sum (f := fun r =>
        (∑' m : ℤ, ‖c m‖ * |(m : ℝ)| ^ r) - ∑ m ∈ S_M, ‖c m‖ * |(m : ℝ)| ^ r)
      (fun r _ => sub_nonneg.mpr ((hsum_r r).sum_le_tsum S_M fun _ _ => by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  exact squeeze_zero (fun M => cmNorm_nonneg N (f - fourierPartial c M).smooth) hle_M htail_mul

private theorem whit2_fe_lhs_bound {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) :
    ∃ N₁ : ℕ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h : IndSpace 2 ε,
      ‖whit2 ν 1 h * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹‖ ≤
        C₁ * cmNorm N₁ h.toFun := by
  let N₁ : ℕ := Nat.floor (max 0 (-(ν 0 - ν 1).re)) + 2
  have hre1 : -(N₁ : ℝ) + 1 / 2 ≤ (ν 0 - ν 1).re := by
    have hfl : max 0 (-(ν 0 - ν 1).re) < (Nat.floor (max 0 (-(ν 0 - ν 1).re)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : -(ν 0 - ν 1).re ≤ max 0 (-(ν 0 - ν 1).re) := le_max_right _ _
    simp only [N₁, Nat.cast_add, Nat.cast_ofNat]; linarith
  obtain ⟨Cw, hCw0, hCw⟩ := exists_norm_whit2CoreInt_le N₁ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨N₁, Cw * (1 + ‖ν 0 - ν 1‖) ^ N₁ * ‖(Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹‖,
    by positivity, fun h => ?_⟩
  simp only [whit2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hw := hCw hre1 one_ne_zero h.smooth
  simp only [abs_one, _root_.one_zpow, mul_one] at hw
  calc ‖whit2CoreInt (ν 0 - ν 1) 1 h.toFun‖ * ‖(Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹‖
      ≤ (Cw * (1 + ‖ν 0 - ν 1‖) ^ N₁ * cmNorm N₁ h.toFun) *
          ‖(Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = _ := by ring

private theorem whit2_fe_rhs_bound {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) :
    ∃ N₂ : ℕ, ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ h : IndSpace 2 ε,
      ‖Complex.I ^ (-(relParity ε 0 : ℤ)) *
          whit2 (permAct (sPerm (n := 2) (0 : Fin 1)) ν) 1 (intertwineNormOp (n := 2) (0 : Fin 1) ν h)‖ ≤
        C₂ * cmNorm N₂ h.toFun := by
  let ν' := permAct (sPerm (n := 2) (0 : Fin 1)) ν
  let N₀ : ℕ := Nat.floor (max 0 (-(ν' 0 - ν' 1).re)) + 2
  have hre0 : -(N₀ : ℝ) + 1 / 2 ≤ (ν' 0 - ν' 1).re := by
    have hfl : max 0 (-(ν' 0 - ν' 1).re) < (Nat.floor (max 0 (-(ν' 0 - ν' 1).re)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : -(ν' 0 - ν' 1).re ≤ max 0 (-(ν' 0 - ν' 1).re) := le_max_right _ _
    simp only [N₀, Nat.cast_add, Nat.cast_ofNat]; linarith
  obtain ⟨Cw, hCw0, hCw⟩ := exists_norm_whit2CoreInt_le N₀ (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M₂, Ci, hCi0, hCi⟩ := exists_cmNorm_intertwineNorm_le 2 N₀ (0 : Fin 1) (relParity_le_one ε 0)
    (isCompact_singleton (x := ν (j0 (n := 2) (0 : Fin 1)) - ν (j1 (n := 2) (0 : Fin 1))))
  refine ⟨M₂, Cw * (1 + ‖ν' 0 - ν' 1‖) ^ N₀ * Ci, by positivity, fun h => ?_⟩
  simp only [whit2, norm_mul, norm_zpow, Complex.norm_I, _root_.one_zpow, one_mul,
    norm_pow, norm_neg, norm_one, one_pow]
  have hw := hCw hre0 one_ne_zero (intertwineNormOp (n := 2) (0 : Fin 1) ν h).smooth
  simp only [abs_one, _root_.one_zpow, mul_one] at hw
  have hi := hCi (ν (j0 (n := 2) (0 : Fin 1)) - ν (j1 (n := 2) (0 : Fin 1))) (Set.mem_singleton _) h.toFun h.smooth
  calc ‖whit2CoreInt (ν' 0 - ν' 1) 1 (intertwineNormOp (n := 2) (0 : Fin 1) ν h).toFun‖
      ≤ Cw * (1 + ‖ν' 0 - ν' 1‖) ^ N₀ * cmNorm N₀ (intertwineNormOp (n := 2) (0 : Fin 1) ν h).toFun := hw
    _ ≤ Cw * (1 + ‖ν' 0 - ν' 1‖) ^ N₀ * (Ci * cmNorm M₂ h.toFun) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

private theorem whit2_fe_mode {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ)
    (m : ℤ) (hm : m % 2 = (relParity ε 0 : ℤ)) :
    whit2 ν 1 (mode2 ε m hm) * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹ =
      Complex.I ^ (-(relParity ε 0 : ℤ)) *
        whit2 (permAct (sPerm (n := 2) (0 : Fin 1)) ν) 1
          (intertwineNormOp (n := 2) (0 : Fin 1) ν (mode2 ε m hm)) := by
  rw [intertwineNormOp_mode2 ε m hm ν, whit2_smul _ one_ne_zero]
  unfold whit2
  have hsw_ν : permAct (sPerm (n := 2) (0 : Fin 1)) ν 0 - permAct (sPerm (n := 2) (0 : Fin 1)) ν 1 =
      -(ν 0 - ν 1) := by
    have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
    have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
    unfold permAct sPerm; rw [hj0, hj1]
    simp only [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hsw_ε : permAct (sPerm (n := 2) (0 : Fin 1)) ε 0 = ε 1 := by
    have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
    have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
    unfold permAct sPerm; rw [hj0, hj1]
    simp only [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_left]
  rw [hsw_ν, hsw_ε]
  change (-1 : ℂ) ^ (ε 0).toNat * whit2CoreInt (ν 0 - ν 1) 1 (mode2Fun ε m) *
      (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹ =
    Complex.I ^ (-(relParity ε 0 : ℤ)) *
      (lambdaTilde m (ν 0 - ν 1) *
        ((-1 : ℂ) ^ (ε 1).toNat * whit2CoreInt (-(ν 0 - ν 1)) 1 (mode2Fun _ m)))
  rw [whit2CoreInt_mode2Fun_eq, whit2CoreInt_mode2Fun_eq, mul_assoc, ← parityOfInt_eq_relParity hm,
    whitMode_fe_all m (ν 0 - ν 1), parityOfInt_eq_relParity hm]
  have hsign : (-1 : ℂ) ^ (ε 0).toNat * Complex.I ^ (relParity ε 0) =
      Complex.I ^ (-(relParity ε 0 : ℤ)) * (-1 : ℂ) ^ (ε 1).toNat := by
    have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
    have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
    unfold relParity pairParity; rw [hj0, hj1]
    cases ε 0 <;> cases ε 1 <;> simp
  calc (-1 : ℂ) ^ (ε 0).toNat * (Complex.I ^ relParity ε 0 * lambdaTilde m (ν 0 - ν 1) * whitModeInt m (-(ν 0 - ν 1)))
      = ((-1 : ℂ) ^ (ε 0).toNat * Complex.I ^ relParity ε 0) * lambdaTilde m (ν 0 - ν 1) * whitModeInt m (-(ν 0 - ν 1)) := by ring
    _ = (Complex.I ^ (-(relParity ε 0 : ℤ)) * (-1 : ℂ) ^ (ε 1).toNat) * lambdaTilde m (ν 0 - ν 1) * whitModeInt m (-(ν 0 - ν 1)) := by rw [hsign]
    _ = _ := by ring

theorem whit2_fe_entire {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) (f : IndSpace 2 ε) :
    whit2 ν 1 f * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹ =
      Complex.I ^ (-(relParity ε 0 : ℤ)) *
        whit2 (permAct (sPerm (n := 2) (0 : Fin 1)) ν) 1 (intertwineNormOp (n := 2) (0 : Fin 1) ν f) := by
  let L : IndSpace 2 ε → ℂ := fun h =>
    whit2 ν 1 h * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹
  let R : IndSpace 2 ε → ℂ := fun h =>
    Complex.I ^ (-(relParity ε 0 : ℤ)) *
      whit2 (permAct (sPerm (n := 2) (0 : Fin 1)) ν) 1 (intertwineNormOp (n := 2) (0 : Fin 1) ν h)
  have hLadd : ∀ x y : IndSpace 2 ε, L (x + y) = L x + L y := fun x y => by
    simp only [L, whit2_add _ one_ne_zero, add_mul]
  have hRadd : ∀ x y : IndSpace 2 ε, R (x + y) = R x + R y := fun x y => by
    simp only [R, map_add, whit2_add _ one_ne_zero, mul_add]
  have hLsm : ∀ (α : ℂ) (x : IndSpace 2 ε), L (α • x) = α * L x := fun α x => by
    simp only [L, whit2_smul _ one_ne_zero]; ring
  have hRsm : ∀ (α : ℂ) (x : IndSpace 2 ε), R (α • x) = α * R x := fun α x => by
    simp only [R, map_smul, whit2_smul _ one_ne_zero]; ring
  have hsub : ∀ g h : IndSpace 2 ε, (L g - R g) - (L h - R h) = L (g - h) - R (g - h) := fun g h => by
    have hneg : ∀ a : IndSpace 2 ε, L (-a) = -L a ∧ R (-a) = -R a := fun a => by
      have h1 : -a = (-1 : ℂ) • a := (neg_one_smul ℂ a).symm
      rw [h1, hLsm, hRsm]; exact ⟨by ring, by ring⟩
    rw [sub_eq_add_neg g h, hLadd, hRadd, (hneg h).1, (hneg h).2]; ring
  obtain ⟨N₁, C₁, hC₁0, hbd1⟩ := whit2_fe_lhs_bound (ε := ε) ν
  obtain ⟨N₂, C₂, hC₂0, hbd2⟩ := whit2_fe_rhs_bound (ε := ε) ν
  let N : ℕ := max N₁ N₂
  obtain ⟨c, _, happrox⟩ := fourier_approx_cmNorm f
  have hsum_eq : ∀ (S : Finset ℤ) (hS : ∀ m ∈ S, m % 2 = (relParity ε 0 : ℤ)),
      L (∑ m ∈ S.attach, c m.1 • mode2 ε m.1 (hS m.1 m.2)) =
      R (∑ m ∈ S.attach, c m.1 • mode2 ε m.1 (hS m.1 m.2)) := by
    intro S hS
    classical
    induction S using Finset.induction_on with
    | empty =>
      have h0 : L 0 = 0 ∧ R 0 = 0 := by
        have hzero : (0 : IndSpace 2 ε) = (0 : ℂ) • (0 : IndSpace 2 ε) := by simp
        rw [hzero, hLsm, hRsm]; simp
      simpa using h0.1.trans h0.2.symm
    | insert a s ha ih =>
      have h1 : (∑ m ∈ (insert a s).attach, c m.1 • mode2 ε m.1 (hS m.1 m.2)) =
          c a • mode2 ε a (hS a (Finset.mem_insert_self a s)) +
          ∑ m ∈ s.attach, c m.1 • mode2 ε m.1 (hS m.1 (Finset.mem_insert_of_mem m.2)) := by
        rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image]
        intro x _ y _ hxy; exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
      have hmode_a : L (mode2 ε a (hS a (Finset.mem_insert_self a s))) =
          R (mode2 ε a (hS a (Finset.mem_insert_self a s))) :=
        whit2_fe_mode ν a (hS a (Finset.mem_insert_self a s))
      rw [h1, hLadd, hRadd, hLsm, hRsm, hmode_a,
        ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))]
  have hnorm_le : ∀ M : ℕ, ‖L f - R f‖ ≤ (C₁ + C₂) * cmNorm N (f - fourierPartial c M).toFun := by
    intro M
    let F_M := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m => m % 2 = (relParity ε 0 : ℤ))
    have hfM_eq : L (fourierPartial c M) = R (fourierPartial c M) :=
      hsum_eq F_M (fun m hm => (Finset.mem_filter.mp hm).2)
    set g : IndSpace 2 ε := f - fourierPartial c M
    have hdiff : L f - R f = L g - R g := by
      have := hsub f (fourierPartial c M)
      rw [hfM_eq, sub_self, sub_zero] at this
      exact this
    rw [hdiff]
    have h1 : ‖L g‖ ≤ C₁ * cmNorm N₁ g.toFun := hbd1 g
    have h2 : ‖R g‖ ≤ C₂ * cmNorm N₂ g.toFun := hbd2 g
    have hm1 := cmNorm_mono (le_max_left N₁ N₂) g.smooth
    have hm2 := cmNorm_mono (le_max_right N₁ N₂) g.smooth
    calc ‖L g - R g‖
        ≤ ‖L g‖ + ‖R g‖ := norm_sub_le _ _
      _ ≤ C₁ * cmNorm N₁ g.toFun + C₂ * cmNorm N₂ g.toFun := add_le_add h1 h2
      _ ≤ C₁ * cmNorm N g.toFun + C₂ * cmNorm N g.toFun :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 hC₁0) (mul_le_mul_of_nonneg_left hm2 hC₂0)
      _ = (C₁ + C₂) * cmNorm N g.toFun := by ring
  have hlim : Tendsto (fun M : ℕ => (C₁ + C₂) * cmNorm N (f - fourierPartial c M).toFun) atTop (𝓝 0) := by
    have h := (happrox N).const_mul (C₁ + C₂)
    rw [mul_zero] at h; exact h
  have hzero : ‖L f - R f‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hnorm_le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

theorem differentiableOn_whit2CoreInt_holoCurveK {U : Set ℂ} (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ≠ 0)
    {α : ℂ → ℂ} (hα : DifferentiableOn ℂ α U) (F : HoloCurveK 2 U) :
    DifferentiableOn ℂ (fun z => whit2CoreInt (α z) ξ (F.toFun z)) U := by
  intro z₀ hz₀
  let N : ℕ := Nat.floor (max 0 (-(α z₀).re)) + 3
  have hα_cont : ContinuousAt α z₀ := (hα.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  obtain ⟨r₁, hr₁0, hr₁⟩ := Metric.continuousAt_iff.mp hα_cont (1 / 2 : ℝ) (by norm_num)
  obtain ⟨r₂, hr₂0, hr₂U, B₀, hB₀0, hB₀⟩ := F.bd_cm N z₀ hz₀
  let r : ℝ := min r₁ r₂
  have hr0 : 0 < r := lt_min hr₁0 hr₂0
  have hrU : Metric.ball z₀ r ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂U
  have hre_ball : ∀ z ∈ Metric.ball z₀ r, -(N : ℝ) + 1 ≤ (α z).re ∧ ‖α z‖ ≤ ‖α z₀‖ + 1 := by
    intro z hz
    have hdist : ‖α z - α z₀‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hr₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
    have hre_diff := (Complex.abs_re_le_norm (α z - α z₀)).trans hdist.le
    rw [Complex.sub_re, abs_le] at hre_diff
    have hfl : max 0 (-(α z₀).re) < (Nat.floor (max 0 (-(α z₀).re)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : -(α z₀).re ≤ max 0 (-(α z₀).re) := le_max_right _ _
    constructor
    · simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
    · have := norm_sub_norm_le (α z) (α z₀); linarith
  have heq_ball : ∀ z ∈ Metric.ball z₀ r,
      whit2CoreInt (α z) ξ (F.toFun z) = whit2CoreN N (α z) ξ (F.toFun z) := fun z hz =>
    whit2CoreInt_eq_N (N := N) (by linarith [(hre_ball z hz).1]) hξ (F.smooth z (hrU hz))
  have hdiff_N : DifferentiableAt ℂ (fun z => whit2CoreN N (α z) ξ (F.toFun z)) z₀ := by
    unfold whit2CoreN
    refine DifferentiableAt.const_mul ?_ _
    let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
    have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
      simp only [e, Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    have he_cont : Continuous e :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    let G : ℂ → ℝ → ℂ := fun z x => whit2Deriv N (α z) (F.toFun z) x * e x
    have hG_diff : ∀ x : ℝ, DifferentiableOn ℂ (fun z => G z x) (Metric.ball z₀ r) := by
      intro x
      refine DifferentiableOn.mul_const ?_ (e x)
      unfold whit2Deriv
      refine DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun d _ =>
        DifferentiableOn.fun_sum fun q _ => ?_
      have h1 : DifferentiableOn ℂ (fun z => ibpCoeff N a d q (α z)) (Metric.ball z₀ r) :=
        (differentiable_ibpCoeff N a d q).comp_differentiableOn (hα.mono hrU)
      have h2 : DifferentiableOn ℂ (fun z => whit2Term a d q (α z) (F.toFun z) x) (Metric.ball z₀ r) := by
        unfold whit2Term
        have hexp : DifferentiableOn ℂ (fun z =>
            Complex.exp (-(((α z + 1) / 2) + (a : ℂ)) * (Real.log (1 + x ^ 2) : ℂ))) (Metric.ball z₀ r) :=
          Complex.differentiable_exp.comp_differentiableOn
            (((((hα.mono hrU).add (differentiableOn_const _)).div_const 2).add (differentiableOn_const _)).neg.mul_const _)
        obtain ⟨I, coeff, _, _, hsum⟩ := leftRotK_iter_eq_sum_lieIter (n := 2) (0 : Fin 1) q
        have hrot : DifferentiableOn ℂ (fun z => ((leftRotK (0 : Fin 1))^[q] (F.toFun z)) (rot2K (arccotR x))) (Metric.ball z₀ r) := by
          have heq : Set.EqOn (fun z => ((leftRotK (0 : Fin 1))^[q] (F.toFun z)) (rot2K (arccotR x)))
              (fun z => ∑ L ∈ I, coeff L (rot2K (arccotR x)) *
                lieIter L (flatExt (F.toFun z)) ((rot2K (arccotR x) : Ksub 2) : RealG 2)) (Metric.ball z₀ r) :=
            fun z hz => hsum (F.toFun z) (F.smooth z (hrU hz)) _
          exact (DifferentiableOn.fun_sum fun L _ =>
            (differentiableOn_const _).mul ((F.diff_lie L _).mono hrU)).congr heq
        exact ((differentiableOn_const _).mul hexp).mul hrot
      exact h1.mul h2
    obtain ⟨Cd, hCd0, hCd⟩ := exists_norm_whit2Deriv_le N
    let M₀ : ℝ := Cd * (1 + (‖α z₀‖ + 1)) ^ N * B₀
    have hM₀0 : 0 ≤ M₀ := by positivity
    have hG_bd : ∀ x : ℝ, ∀ z ∈ Metric.ball z₀ r, ‖G z x‖ ≤ M₀ * (1 + x ^ 2) ^ (-(1 : ℝ)) := by
      intro x z hz
      rw [norm_mul, he_norm, mul_one]
      have h1 := hCd (α z) (F.smooth z (hrU hz)) x
      have h2 := hB₀ z (Metric.ball_subset_ball (min_le_right _ _) hz)
      have h3 : (1 + ‖α z‖) ^ N ≤ (1 + (‖α z₀‖ + 1)) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [(hre_ball z hz).2]) N
      have h4 : (1 + x ^ 2) ^ (-((α z).re + 1 + (N : ℝ)) / 2) ≤ (1 + x ^ 2) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [(hre_ball z hz).1])
      calc ‖whit2Deriv N (α z) (F.toFun z) x‖
          ≤ Cd * (1 + ‖α z‖) ^ N * cmNorm N (F.toFun z) * (1 + x ^ 2) ^ (-((α z).re + 1 + (N : ℝ)) / 2) := h1
        _ ≤ Cd * (1 + (‖α z₀‖ + 1)) ^ N * B₀ * (1 + x ^ 2) ^ (-(1 : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3 hCd0) h2 (cmNorm_nonneg N (F.smooth z (hrU hz))) (by positivity))
              h4 (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hG_meas : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (G z) volume := fun z hz =>
      ((continuous_whit2Deriv N (α z) (F.smooth z (hrU hz))).mul he_cont).aestronglyMeasurable
    have hG_int0 : Integrable (G z₀) volume := by
      have hdom := (integrable_one_add_sq_rpow (p := -1) (by norm_num)).const_mul M₀
      exact hdom.mono' (hG_meas z₀ (Metric.mem_ball_self hr0))
        (Filter.Eventually.of_forall fun x => hG_bd x z₀ (Metric.mem_ball_self hr0))
    let G' : ℂ → ℝ → ℂ := fun z x => deriv (fun w => G w x) z
    have hG'_meas : AEStronglyMeasurable (G' z₀) volume := by
      let seq : ℕ → ℝ → ℂ := fun k x =>
        (G (z₀ + (((r / 2) / ((k : ℝ) + 1) : ℝ) : ℂ)) x - G z₀ x) * ((((r / 2) / ((k : ℝ) + 1) : ℝ) : ℂ))⁻¹
      have hseq_meas : ∀ k : ℕ, AEStronglyMeasurable (seq k) volume := fun k => by
        have hmem : z₀ + (((r / 2) / ((k : ℝ) + 1) : ℝ) : ℂ) ∈ Metric.ball z₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          calc (r / 2) / ((k : ℝ) + 1) ≤ (r / 2) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
            _ < r := by linarith
        exact ((hG_meas _ hmem).sub (hG_meas z₀ (Metric.mem_ball_self hr0))).mul_const _
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hseq_meas (Filter.Eventually.of_forall fun x => ?_)
      have hd : HasDerivAt (fun w => G w x) (G' z₀ x) z₀ :=
        ((hG_diff x).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have harg : Tendsto (fun k : ℕ => z₀ + (((r / 2) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
        · have ht : Tendsto (fun k : ℕ => (r / 2) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
          exact (div_pos (by positivity) (by positivity)).ne'
      have hcomp := hd.comp harg
      refine hcomp.congr fun k => ?_
      simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, div_eq_mul_inv, seq]
    have hbound_int : Integrable (fun x : ℝ => (4 / r) * M₀ * (1 + x ^ 2) ^ (-(1 : ℝ))) volume :=
      (integrable_one_add_sq_rpow (p := -1) (by norm_num)).const_mul ((4 / r) * M₀)
    have hhas : HasDerivAt (fun z => ∫ x : ℝ, G z x) (∫ x : ℝ, G' z₀ x) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ (by positivity : 0 < r / 2))
        (F := G) (F' := G') (bound := fun x => (4 / r) * M₀ * (1 + x ^ 2) ^ (-(1 : ℝ)))
        (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hr0) hG_meas) hG_int0 hG'_meas ?_ hbound_int ?_).2
      · refine Filter.Eventually.of_forall fun x z hz => ?_
        have h := norm_deriv_le_of_norm_le_on_ball hr0
          (mul_nonneg hM₀0 (Real.rpow_nonneg (by positivity) _)) (hG_diff x) (fun w hw => hG_bd x w hw) z hz
        simpa only [G', mul_assoc] using h
      · refine Filter.Eventually.of_forall fun x z hz => ?_
        exact ((hG_diff x).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz))).hasDerivAt
    exact hhas.differentiableAt
  exact (hdiff_N.congr_of_eventuallyEq (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hr0) heq_ball)).differentiableWithinAt

theorem whit2_indRight_diag {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) {ξ : ℝ} (hξ : 0 < ξ) (f : IndSpace 2 ε) :
    whit2 ν 1 (indRight ν (leviB2 ξ 1 0 hξ zero_lt_one) f) =
      Complex.exp ((ν 1 + 1 / 2) * (Real.log ξ : ℂ)) * whit2 ν ξ f := by
  let aξ : RealG 2 := leviB2 ξ 1 0 hξ zero_lt_one
  let ν0 : Fin 2 → ℂ := ![ν 1, ν 1]
  let F : HoloCurveInd ε Set.univ := holoCurveInd_indRight_update ν0 0 aξ f
  have hfun : (fun s : ℂ => whit2 (Function.update ν0 0 (ν 1 + s)) 1 (F.toFun s)) =
      fun s => Complex.exp ((ν 1 + 1 / 2) * (Real.log ξ : ℂ)) * whit2 (Function.update ν0 0 (ν 1 + s)) ξ f := by
    have hL : Differentiable ℂ (fun s : ℂ => whit2 (Function.update ν0 0 (ν 1 + s)) 1 (F.toFun s)) := by
      unfold whit2
      refine Differentiable.const_mul ?_ _
      have hupd : ∀ s : ℂ, Function.update ν0 0 (ν 1 + s) 0 - Function.update ν0 0 (ν 1 + s) 1 = s := fun s => by
        simp [ν0]
      simp_rw [hupd]
      have hd := differentiableOn_whit2CoreInt_holoCurveK isOpen_univ one_ne_zero
        (α := id) differentiable_id.differentiableOn F.toCurveK
      exact differentiableOn_univ.mp hd
    have hR : Differentiable ℂ (fun s : ℂ =>
        Complex.exp ((ν 1 + 1 / 2) * (Real.log ξ : ℂ)) * whit2 (Function.update ν0 0 (ν 1 + s)) ξ f) := by
      unfold whit2
      have hupd : ∀ s : ℂ, Function.update ν0 0 (ν 1 + s) 0 - Function.update ν0 0 (ν 1 + s) 1 = s := fun s => by
        simp [ν0]
      simp_rw [hupd]
      exact ((differentiable_whit2CoreInt hξ.ne' f.smooth).const_mul _).const_mul _
    refine eq_of_differentiable_of_re_pos hL hR ?_
    intro s hs
    let μ : Fin 2 → ℂ := Function.update ν0 0 (ν 1 + s)
    have hμ0 : μ 0 = ν 1 + s := by simp [μ]
    have hμ1 : μ 1 = ν 1 := by simp [μ, ν0]
    have hμdiff : μ 0 - μ 1 = s := by rw [hμ0, hμ1]; ring
    have hre : 0 < (μ 0 - μ 1).re := by rwa [hμdiff]
    have hF_eq : F.toFun s = indRight μ aξ f := rfl
    rw [hF_eq, whit2_eq_raw hre one_ne_zero, whit2_eq_raw hre hξ.ne']
    unfold whit2Raw
    have hmat : ∀ x : ℝ, (w2K : RealG 2) * u2 x * aξ =
        leviB2 1 ξ 0 zero_lt_one hξ * ((w2K : RealG 2) * u2 (x / ξ)) := by
      intro x
      apply Units.ext; ext i l
      change (((w2Mat * u2Mat x) * !![ξ, 0; 0, 1]) i l) =
        ((!![1, 0; 0, ξ] * (w2Mat * u2Mat (x / ξ))) i l)
      fin_cases i <;> fin_cases l <;>
        simp [w2Mat, u2Mat, Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ _ hξ.ne']
    have hb_mem : leviB2 1 ξ 0 zero_lt_one hξ ∈ Bsub 2 := leviB2_mem_Bsub zero_lt_one hξ
    have hbc : borelChar μ (leviB2 1 ξ 0 zero_lt_one hξ) =
        Complex.exp ((ν 1 - 1 / 2) * (Real.log ξ : ℂ)) := by
      unfold borelChar
      rw [Fin.prod_univ_two]
      have h00 : ((leviB2 1 ξ 0 zero_lt_one hξ : RealG 2) : RM 2) 0 0 = 1 := by simp [leviB2]
      have h11 : ((leviB2 1 ξ 0 zero_lt_one hξ : RealG 2) : RM 2) 1 1 = ξ := by simp [leviB2]
      have hrho1 : rhoVal 2 1 = -(1 / 2 : ℝ) := by unfold rhoVal; norm_num
      rw [h00, h11, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hμ1, hrho1]
      congr 1; push_cast; ring
    have hpoint : ∀ x : ℝ, indExt μ (indRight μ aξ f).toFun ((w2K : RealG 2) * u2 x) =
        Complex.exp ((ν 1 - 1 / 2) * (Real.log ξ : ℂ)) * indExt μ f.toFun ((w2K : RealG 2) * u2 (x / ξ)) := by
      intro x
      rw [indExt_indRight, hmat x, indExt_b μ f.toFun hb_mem, hbc]
    simp_rw [hpoint, mul_assoc, Complex.ofReal_one, one_mul]
    rw [MeasureTheory.integral_const_mul]
    have hch := Measure.integral_comp_mul_left
      (fun y : ℝ => indExt μ f.toFun ((w2K : RealG 2) * u2 y) *
        Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ)))) ξ⁻¹
    rw [inv_inv, abs_of_pos hξ, Complex.real_smul] at hch
    have hrew : (fun x : ℝ => indExt μ f.toFun ((w2K : RealG 2) * u2 (x / ξ)) *
          Complex.exp (-(2 * (Real.pi * (Complex.I * (x : ℂ)))))) =
        fun x => indExt μ f.toFun ((w2K : RealG 2) * u2 (ξ⁻¹ * x)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * ((ξ⁻¹ * x : ℝ) : ℂ))) := by
      funext x
      have h1 : x / ξ = ξ⁻¹ * x := by ring
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((ξ⁻¹ * x : ℝ) : ℂ) =
          2 * ((Real.pi : ℂ) * (Complex.I * (x : ℂ))) := by
        push_cast; field_simp [hξ.ne']
      rw [h1, h2]
    rw [hrew, hch, ← mul_assoc]
    congr 1
    · have hξe : (ξ : ℂ) = Complex.exp (Real.log ξ : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hξ]
      rw [hξe, ← Complex.exp_add]; congr 1; ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      have harg : -(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) =
          -(2 * ((Real.pi : ℂ) * (Complex.I * ((ξ : ℂ) * (y : ℂ))))) := by ring
      rw [harg]
  have hev := congrFun hfun (ν 0 - ν 1)
  have hupd_eq : Function.update ν0 0 (ν 1 + (ν 0 - ν 1)) = ν := by
    ext i; fin_cases i
    · simp [ν0]
    · simp [ν0]
  have hF_eq : F.toFun (ν 0 - ν 1) = indRight ν aξ f := by
    ext k
    change (indRight (Function.update ν0 0 (ν 1 + (ν 0 - ν 1))) aξ f).toFun k = _
    rw [hupd_eq]
  rw [hupd_eq, hF_eq] at hev
  exact hev

theorem whit2_scaled_fe_entire {ε : Fin 2 → Bool} (ν : Fin 2 → ℂ) {ξ : ℝ} (hξ : 0 < ξ)
    (f : IndSpace 2 ε) :
    whit2 ν ξ f * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹ =
      Complex.I ^ (-(relParity ε 0 : ℤ)) * Complex.exp ((ν 0 - ν 1) * (Real.log ξ : ℂ)) *
        whit2 (permAct (sPerm (0 : Fin 1)) ν) ξ (intertwineNormOp (0 : Fin 1) ν f) := by
  let aξ : RealG 2 := leviB2 ξ 1 0 hξ zero_lt_one
  have h1 := whit2_fe_entire ν (indRight ν aξ f)
  have hcomm : intertwineNormOp (n := 2) (0 : Fin 1) ν (indRight ν aξ f) =
      indRight (permAct (sPerm (n := 2) (0 : Fin 1)) ν) aξ (intertwineNormOp (n := 2) (0 : Fin 1) ν f) := by
    ext k
    exact intertwineNormOp_right (n := 2) (0 : Fin 1) ν f aξ k
  rw [hcomm] at h1
  have hd1 := whit2_indRight_diag ν hξ f
  have hd2 := whit2_indRight_diag (permAct (sPerm (n := 2) (0 : Fin 1)) ν) hξ (intertwineNormOp (n := 2) (0 : Fin 1) ν f)
  change whit2 ν 1 (indRight ν aξ f) = _ at hd1
  change whit2 (permAct (sPerm (n := 2) (0 : Fin 1)) ν) 1
    (indRight (permAct (sPerm (n := 2) (0 : Fin 1)) ν) aξ (intertwineNormOp (n := 2) (0 : Fin 1) ν f)) = _ at hd2
  rw [hd1, hd2] at h1
  have hsw1 : permAct (sPerm (n := 2) (0 : Fin 1)) ν 1 = ν 0 := by
    have hj0 : j0 (n := 2) (0 : Fin 1) = (0 : Fin 2) := rfl
    have hj1 : j1 (n := 2) (0 : Fin 1) = (1 : Fin 2) := rfl
    unfold permAct sPerm; rw [hj0, hj1]
    simp only [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_right]
  rw [hsw1] at h1
  have h2 := congrArg (fun z : ℂ => Complex.exp (-((ν 1 + 1 / 2) * (Real.log ξ : ℂ))) * z) h1
  have hL : Complex.exp (-((ν 1 + 1 / 2) * (Real.log ξ : ℂ))) *
      (Complex.exp ((ν 1 + 1 / 2) * (Real.log ξ : ℂ)) * whit2 ν ξ f *
        (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹) =
      whit2 ν ξ f * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hR : Complex.exp (-((ν 1 + 1 / 2) * (Real.log ξ : ℂ))) *
      (Complex.I ^ (-(relParity ε 0 : ℤ)) *
        (Complex.exp ((ν 0 + 1 / 2) * (Real.log ξ : ℂ)) *
          whit2 (permAct (sPerm (0 : Fin 1)) ν) ξ (intertwineNormOp (0 : Fin 1) ν f))) =
      Complex.I ^ (-(relParity ε 0 : ℤ)) * Complex.exp ((ν 0 - ν 1) * (Real.log ξ : ℂ)) *
        whit2 (permAct (sPerm (0 : Fin 1)) ν) ξ (intertwineNormOp (0 : Fin 1) ν f) := by
    have hcomb : Complex.exp (-((ν 1 + 1 / 2) * (Real.log ξ : ℂ))) *
        Complex.exp ((ν 0 + 1 / 2) * (Real.log ξ : ℂ)) =
        Complex.exp ((ν 0 - ν 1) * (Real.log ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc _ = Complex.I ^ (-(relParity ε 0 : ℤ)) *
            (Complex.exp (-((ν 1 + 1 / 2) * (Real.log ξ : ℂ))) *
              Complex.exp ((ν 0 + 1 / 2) * (Real.log ξ : ℂ))) *
            whit2 (permAct (sPerm (0 : Fin 1)) ν) ξ (intertwineNormOp (0 : Fin 1) ν f) := by ring
      _ = _ := by rw [hcomb]
  rw [hL, hR] at h2
  exact h2

theorem whit2_scaled_fe {ε : Fin 2 → Bool} {ν : Fin 2 → ℂ} (hre : (ν 0 - ν 1).re < 1)
    {ξ : ℝ} (hξ : 0 < ξ) (f : IndSpace 2 ε) :
    whit2 ν ξ f =
      Complex.I ^ (-(relParity ε 0 : ℤ)) *
        Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)) *
        Complex.exp ((ν 0 - ν 1) * (Real.log ξ : ℂ)) *
        whit2 (permAct (sPerm (0 : Fin 1)) ν) ξ (intertwineNormOp (0 : Fin 1) ν f) := by
  have hGne : Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)) ≠ 0 := by
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    have he : (0 : ℝ) ≤ (relParity ε 0 : ℝ) := Nat.cast_nonneg _
    rw [Complex.sub_re] at hre
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    linarith
  have h := congrArg (fun z : ℂ => Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)) * z)
    (whit2_scaled_fe_entire ν hξ f)
  have hL : Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)) *
      (whit2 ν ξ f * (Complex.Gammaℝ (1 - (ν 0 - ν 1) + (relParity ε 0 : ℂ)))⁻¹) = whit2 ν ξ f := by
    rw [mul_left_comm, mul_inv_cancel₀ hGne, mul_one]
  rw [hL] at h
  rw [h]; ring

private theorem integral_Ioi_pow_mul_cexp_neg (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (-(a * (t : ℂ))) =
      (Nat.factorial n : ℂ) / a ^ (n + 1) := by
  have ha_ne : a ≠ 0 := fun h => by simp [h] at ha
  have hint_all : ∀ k : ℕ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(a * (t : ℂ)))) (Set.Ioi 0) := by
    intro k
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(a.re / 2) * t)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) (0 : ℝ)
    refine (hdom.const_mul ((2 / a.re) ^ k * (Nat.factorial k : ℝ))).mono'
      (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(a * (t : ℂ))))).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
    have hre : (-(a * (t : ℂ))).re = -(a.re * t) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    have h1 : (a.re / 2 * t) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a.re / 2 * t) :=
      Real.pow_div_factorial_le_exp (a.re / 2 * t) (by positivity) k
    have h2 : t ^ k ≤ (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (a.re / 2 * t) := by
      rw [mul_pow, div_le_iff₀ (by positivity)] at h1
      have hinv : (2 / a.re) ^ k * (a.re / 2) ^ k = 1 := by
        rw [← mul_pow]; field_simp [ha.ne']; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 / a.re) ^ k)
      calc t ^ k = ((2 / a.re) ^ k * (a.re / 2) ^ k) * t ^ k := by rw [hinv, one_mul]
        _ = (2 / a.re) ^ k * ((a.re / 2) ^ k * t ^ k) := by ring
        _ ≤ (2 / a.re) ^ k * (Real.exp (a.re / 2 * t) * (Nat.factorial k : ℝ)) := hmul
        _ = (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (a.re / 2 * t) := by ring
    have hexp : Real.exp (-(a.re * t)) = Real.exp (-(a.re / 2) * t) * Real.exp (-(a.re / 2 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv_e : Real.exp (a.re / 2 * t) * Real.exp (-(a.re / 2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc t ^ k * Real.exp (-(a.re * t))
        ≤ ((2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (a.re / 2 * t)) *
            (Real.exp (-(a.re / 2) * t) * Real.exp (-(a.re / 2 * t))) := by
          rw [← hexp]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(a.re / 2) * t) *
            (Real.exp (a.re / 2 * t) * Real.exp (-(a.re / 2 * t))) := by ring
      _ = (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(a.re / 2) * t) := by rw [hinv_e, mul_one]
  have htend_zero : ∀ k : ℕ, Tendsto (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(a * (t : ℂ)))) atTop (𝓝 0) := by
    intro k
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(a.re / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hlim : Tendsto (fun t : ℝ => ((2 / a.re) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(a.re / 2) * t))
        atTop (𝓝 0) := by
      have h := hexp0.const_mul ((2 / a.re) ^ k * (Nat.factorial k : ℝ))
      rw [mul_zero] at h; exact h
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩) hlim
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
    have hre : (-(a * (t : ℂ))).re = -(a.re * t) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    have h1 : (a.re / 2 * t) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a.re / 2 * t) :=
      Real.pow_div_factorial_le_exp (a.re / 2 * t) (by positivity) k
    have h2 : t ^ k ≤ (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (a.re / 2 * t) := by
      rw [mul_pow, div_le_iff₀ (by positivity)] at h1
      have hinv : (2 / a.re) ^ k * (a.re / 2) ^ k = 1 := by
        rw [← mul_pow]; field_simp [ha.ne']; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 / a.re) ^ k)
      calc t ^ k = ((2 / a.re) ^ k * (a.re / 2) ^ k) * t ^ k := by rw [hinv, one_mul]
        _ = (2 / a.re) ^ k * ((a.re / 2) ^ k * t ^ k) := by ring
        _ ≤ (2 / a.re) ^ k * (Real.exp (a.re / 2 * t) * (Nat.factorial k : ℝ)) := hmul
        _ = (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (a.re / 2 * t) := by ring
    have hexp : Real.exp (-(a.re * t)) = Real.exp (-(a.re / 2) * t) * Real.exp (-(a.re / 2 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv_e : Real.exp (a.re / 2 * t) * Real.exp (-(a.re / 2 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc t ^ k * Real.exp (-(a.re * t))
        ≤ ((2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (a.re / 2 * t)) *
            (Real.exp (-(a.re / 2) * t) * Real.exp (-(a.re / 2 * t))) := by
          rw [← hexp]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(a.re / 2) * t) *
            (Real.exp (a.re / 2 * t) * Real.exp (-(a.re / 2 * t))) := by ring
      _ = (2 / a.re) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(a.re / 2) * t) := by rw [hinv_e, mul_one]
      _ ≤ _ := le_rfl
  induction n with
  | zero =>
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ => -a⁻¹ * Complex.exp (-(a * (y : ℂ))))
          ((t : ℂ) ^ 0 * Complex.exp (-(a * (t : ℂ)))) t := fun t _ => by
      have h1 : HasDerivAt (fun y : ℝ => -(a * (y : ℂ))) (-a) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.const_mul a).fun_neg
      refine (h1.cexp.const_mul (-a⁻¹)).congr_deriv ?_
      simp only [pow_zero, one_mul]; field_simp [ha_ne]
    have htop : Tendsto (fun y : ℝ => -a⁻¹ * Complex.exp (-(a * (y : ℂ)))) atTop (𝓝 0) := by
      simpa using (htend_zero 0).const_mul (-a⁻¹)
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_all 0) htop
    simpa [div_eq_mul_inv] using h
  | succ k ih =>
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ => -a⁻¹ * ((y : ℂ) ^ (k + 1) * Complex.exp (-(a * (y : ℂ)))))
          ((t : ℂ) ^ (k + 1) * Complex.exp (-(a * (t : ℂ))) -
            (((k + 1 : ℕ) : ℂ) / a) * ((t : ℂ) ^ k * Complex.exp (-(a * (t : ℂ))))) t := fun t _ => by
      have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).fun_pow (k + 1)
      have h2 : HasDerivAt (fun y : ℝ => Complex.exp (-(a * (y : ℂ)))) (-a * Complex.exp (-(a * (t : ℂ)))) t := by
        have h := ((hasDerivAt_id t).ofReal_comp.const_mul a).fun_neg
        simpa [mul_comm] using h.cexp
      refine ((h1.fun_mul h2).const_mul (-a⁻¹)).congr_deriv ?_
      field_simp [ha_ne]; ring
    have htop : Tendsto (fun y : ℝ => -a⁻¹ * ((y : ℂ) ^ (k + 1) * Complex.exp (-(a * (y : ℂ))))) atTop (𝓝 0) := by
      simpa using (htend_zero (k + 1)).const_mul (-a⁻¹)
    have hint_diff : IntegrableOn (fun t : ℝ =>
        (t : ℂ) ^ (k + 1) * Complex.exp (-(a * (t : ℂ))) -
          (((k + 1 : ℕ) : ℂ) / a) * ((t : ℂ) ^ k * Complex.exp (-(a * (t : ℂ))))) (Set.Ioi 0) :=
      (hint_all (k + 1)).sub ((hint_all k).const_mul _)
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff htop
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero, sub_zero] at h
    rw [MeasureTheory.integral_sub (hint_all (k + 1)) ((hint_all k).const_mul _),
      MeasureTheory.integral_const_mul, ih] at h
    have hsol := sub_eq_zero.mp h
    rw [hsol, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [ha_ne]; ring

theorem cauchy_fourier_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (∫ x : ℝ, ((1 - Complex.I * (x : ℂ))⁻¹) ^ k *
      Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) ≠ 0 := by
  let φ : ℝ → ℂ := fun t => if 0 < t then (t : ℂ) ^ (k - 1) * Complex.exp (-(2 * Real.pi * (t : ℂ))) else 0
  have hφ_int : Integrable φ volume := by
    have hIoi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (k - 1) * Complex.exp (-((2 * Real.pi : ℂ) * (t : ℂ)))) (Set.Ioi 0) := by
      have ha : 0 < (2 * (Real.pi : ℂ)).re := by
        have : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp [Complex.mul_re]
        rw [this]; positivity
      have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(Real.pi : ℝ) * t)) (Set.Ioi 0) :=
        integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) (0 : ℝ)
      refine (hdom.const_mul ((Real.pi⁻¹) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ))).mono'
        (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) ^ (k - 1) * Complex.exp (-((2 * Real.pi : ℂ) * (t : ℂ))))).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
      have hre : (-((2 * (Real.pi : ℂ)) * (t : ℂ))).re = -(2 * Real.pi * t) := by
        simp [Complex.mul_re]
      rw [hre]
      have h1 : (Real.pi * t) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ) ≤ Real.exp (Real.pi * t) :=
        Real.pow_div_factorial_le_exp (Real.pi * t) (by positivity) (k - 1)
      have h2 : t ^ (k - 1) ≤ (Real.pi⁻¹) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * Real.exp (Real.pi * t) := by
        rw [mul_pow, div_le_iff₀ (by positivity)] at h1
        have hinv : (Real.pi⁻¹) ^ (k - 1) * Real.pi ^ (k - 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ Real.pi_ne_zero, one_pow]
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Real.pi⁻¹) ^ (k - 1))
        calc t ^ (k - 1) = ((Real.pi⁻¹) ^ (k - 1) * Real.pi ^ (k - 1)) * t ^ (k - 1) := by rw [hinv, one_mul]
          _ = (Real.pi⁻¹) ^ (k - 1) * (Real.pi ^ (k - 1) * t ^ (k - 1)) := by ring
          _ ≤ (Real.pi⁻¹) ^ (k - 1) * (Real.exp (Real.pi * t) * (Nat.factorial (k - 1) : ℝ)) := hmul
          _ = (Real.pi⁻¹) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * Real.exp (Real.pi * t) := by ring
      have hexp : Real.exp (-(2 * Real.pi * t)) = Real.exp (-Real.pi * t) * Real.exp (-(Real.pi * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv_e : Real.exp (Real.pi * t) * Real.exp (-(Real.pi * t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc t ^ (k - 1) * Real.exp (-(2 * Real.pi * t))
          ≤ ((Real.pi⁻¹) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * Real.exp (Real.pi * t)) *
              (Real.exp (-Real.pi * t) * Real.exp (-(Real.pi * t))) := by
            rw [← hexp]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (Real.pi⁻¹) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * Real.exp (-Real.pi * t) *
              (Real.exp (Real.pi * t) * Real.exp (-(Real.pi * t))) := by ring
        _ = (Real.pi⁻¹) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * Real.exp (-Real.pi * t) := by rw [hinv_e, mul_one]
    have hind : φ = (Set.Ioi (0 : ℝ)).indicator
        (fun t : ℝ => (t : ℂ) ^ (k - 1) * Complex.exp (-((2 * Real.pi : ℂ) * (t : ℂ)))) := by
      funext t
      by_cases ht : 0 < t
      · simp [φ, ht, mul_assoc]
      · simp [φ, ht]
    rw [hind]
    exact hIoi.integrable_indicator measurableSet_Ioi
  have hFinv : ∀ x : ℝ, FourierTransform.fourierInv φ x =
      ((Nat.factorial (k - 1) : ℂ) / (2 * Real.pi : ℂ) ^ k) * ((1 - Complex.I * (x : ℂ))⁻¹) ^ k := by
    intro x
    rw [Real.fourierInv_eq']
    have hind : (fun t : ℝ => Complex.exp ((((2 * Real.pi * (t * x) : ℝ) : ℂ) * Complex.I)) • φ t) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ =>
          (t : ℂ) ^ (k - 1) * Complex.exp (-((2 * Real.pi * (1 - Complex.I * (x : ℂ))) * (t : ℂ)))) := by
      funext t
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        simp only [φ, ht, ↓reduceIte, smul_eq_mul]
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht)]
        simp only [φ, ht, ↓reduceIte, smul_zero]
    have hrew : (fun t : ℝ => Complex.exp ((((2 * Real.pi * inner ℝ t x : ℝ) : ℂ) * Complex.I)) • φ t) =
        fun t : ℝ => Complex.exp ((((2 * Real.pi * (t * x) : ℝ) : ℂ) * Complex.I)) • φ t := by
      funext t; simp [RCLike.inner_apply, mul_comm]
    rw [hrew, hind, MeasureTheory.integral_indicator measurableSet_Ioi]
    have ha : 0 < (2 * (Real.pi : ℂ) * (1 - Complex.I * (x : ℂ))).re := by
      have : (2 * (Real.pi : ℂ) * (1 - Complex.I * (x : ℂ))).re = 2 * Real.pi := by
        simp [Complex.mul_re, Complex.sub_re]
      rw [this]; positivity
    rw [integral_Ioi_pow_mul_cexp_neg (k - 1) ha]
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    rw [hk1, mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, inv_pow]; ring
  have hF_int : Integrable (FourierTransform.fourier φ) volume := by
    have heq : FourierTransform.fourier φ = fun x : ℝ => FourierTransform.fourierInv φ (-x) := by
      funext x; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [heq]
    refine Integrable.comp_neg ?_
    have hrew : FourierTransform.fourierInv φ =
        fun x : ℝ => ((Nat.factorial (k - 1) : ℂ) / (2 * Real.pi : ℂ) ^ k) * ((1 - Complex.I * (x : ℂ))⁻¹) ^ k :=
      funext hFinv
    rw [hrew]
    have hkp : -((k : ℝ) / 2) < -1 / 2 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hdom := (integrable_one_add_sq_rpow (p := -((k : ℝ) / 2)) hkp).const_mul
      ‖(Nat.factorial (k - 1) : ℂ) / (2 * Real.pi : ℂ) ^ k‖
    have hcont : Continuous (fun x : ℝ =>
        ((Nat.factorial (k - 1) : ℂ) / (2 * Real.pi : ℂ) ^ k) * ((1 - Complex.I * (x : ℂ))⁻¹) ^ k) :=
      continuous_const.mul ((Continuous.inv₀ (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
        fun x => by
          intro h0; have := congrArg Complex.re h0; simp [Complex.sub_re, Complex.mul_re] at this).pow k)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_pow, norm_inv]
    have hnx : ‖1 - Complex.I * (x : ℂ)‖ = (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_rpow]
      congr 1
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
      ring
    rw [hnx, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hex : -((1 : ℝ) / 2) * (k : ℝ) = -((k : ℝ) / 2) := by ring
    rw [hex]
  have hcont1 : ContinuousAt φ 1 := by
    have hev : φ =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ => (t : ℂ) ^ (k - 1) * Complex.exp (-(2 * Real.pi * (t : ℂ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)] with t ht
      simp only [φ, Set.mem_Ioi.mp ht, ↓reduceIte]
    exact ContinuousAt.congr (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) ^ (k - 1) * Complex.exp (-(2 * Real.pi * (t : ℂ))))).continuousAt hev.symm
  have hinv := hφ_int.fourier_fourierInv_eq hF_int hcont1
  rw [Real.fourier_eq'] at hinv
  have hrew2 : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ x (1 : ℝ)) * Complex.I) • FourierTransform.fourierInv φ x) =
      fun x : ℝ => ((Nat.factorial (k - 1) : ℂ) / (2 * Real.pi : ℂ) ^ k) *
        (((1 - Complex.I * (x : ℂ))⁻¹) ^ k * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))) := by
    funext x
    rw [hFinv x, smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul]
    have harg : (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        -(2 * Real.pi * Complex.I * (x : ℂ)) := by push_cast; ring
    rw [harg]; ring
  rw [hrew2, MeasureTheory.integral_const_mul] at hinv
  have hφ1 : φ 1 = Complex.exp (-(2 * Real.pi : ℂ)) := by
    simp [φ, zero_lt_one]
  rw [hφ1] at hinv
  have hint_ne : ∫ x : ℝ, ((1 - Complex.I * (x : ℂ))⁻¹) ^ k * Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinv
    exact Complex.exp_ne_zero _ hinv.symm
  exact hint_ne

end Selberg.Induction.ArchModel
