module

public import SelbergDefinitions.Induction.ArchCasimir
public import SelbergOrthogonality.Automorphic.Arch.CasK
public import SelbergOrthogonality.Automorphic.Measure.Iwasawa
public import SelbergOrthogonality.Automorphic.HC.Newton
public import SelbergOrthogonality.Automorphic.HC.Cas
public import SelbergOrthogonality.Automorphic.Cusp.SatakeSplit
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open Finset Matrix PowerSeries
open Selberg Selberg.Automorphic.Arch Selberg.Automorphic.Measure Selberg.Automorphic.Cusp

namespace Selberg.Induction.ArchModel

section Scalar

theorem constantCoeff_one_sub_C_mul_X (c : ℂ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  simp

theorem constantCoeff_hcDenom (n : ℕ) (μ : Multiset ℂ) :
    PowerSeries.constantCoeff (hcDenom n μ) = 1 := by
  induction μ using Multiset.induction_on with
  | empty => simp [hcDenom]
  | cons a s ih =>
    simp only [hcDenom, Multiset.map_cons, Multiset.prod_cons, map_mul] at ih ⊢
    rw [constantCoeff_one_sub_C_mul_X, one_mul, ih]

theorem hcSeries_mul_denom (n : ℕ) (μ : Multiset ℂ) :
    (1 - hcSeries n μ) * hcDenom n μ = hcNumer n μ := by
  have h0 : PowerSeries.constantCoeff (hcDenom n μ) ≠ 0 := by
    rw [constantCoeff_hcDenom]
    exact one_ne_zero
  simp only [hcSeries, sub_sub_cancel, mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]

end Scalar

section Recovery

def diagE {n : ℕ} (lam : Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i _ => lam i + ((n : ℝ) - 1 - 2 * i.val) / 2

theorem cDiag_diagE {n : ℕ} (lam : Fin n → ℂ) (i : Fin n) :
    Selberg.Automorphic.HC.cDiag (diagE lam) i = hcShift n (lam i) := by
  simp only [Selberg.Automorphic.HC.cDiag, diagE, hcShift]
  push_cast
  ring

theorem borP_diagE {n : ℕ} (lam : Fin n → ℂ) :
    Selberg.Automorphic.HC.borP (diagE lam) = hcDenom n (univ.val.map lam) := by
  unfold Selberg.Automorphic.HC.borP hcDenom
  rw [Multiset.map_map]
  exact Finset.prod_congr rfl fun i _ => by simp [cDiag_diagE]

theorem hcSeries_map_eq {n : ℕ} (lam : Fin n → ℂ) :
    hcSeries n (univ.val.map lam) =
      PowerSeries.X * PowerSeries.mk (Selberg.Automorphic.HC.borH (diagE lam)) := by
  have h1 := Selberg.Automorphic.HC.borH_series (diagE lam)
  have hN : (∏ u : Fin n, (1 - PowerSeries.C (Selberg.Automorphic.HC.cDiag (diagE lam) u + 1) *
      PowerSeries.X)) = hcNumer n (univ.val.map lam) := by
    unfold hcNumer
    rw [Multiset.map_map]
    exact Finset.prod_congr rfl fun i _ => by simp [cDiag_diagE]
  rw [borP_diagE, hN] at h1
  have h2 := hcSeries_mul_denom n (univ.val.map lam)
  have h0 : PowerSeries.constantCoeff (hcDenom n (univ.val.map lam)) ≠ 0 := by
    rw [constantCoeff_hcDenom]
    exact one_ne_zero
  have h3 : (1 - hcSeries n (univ.val.map lam)) * hcDenom n (univ.val.map lam) =
      (1 - PowerSeries.X * PowerSeries.mk (Selberg.Automorphic.HC.borH (diagE lam))) *
        hcDenom n (univ.val.map lam) := h2.trans h1.symm
  have h4 := congrArg (· * (hcDenom n (univ.val.map lam))⁻¹) h3
  simp only [mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one] at h4
  exact sub_right_inj.mp h4

theorem hcScalar_eq_borH {n : ℕ} (k : ℕ) (lam : Fin n → ℂ) :
    hcScalar n k (univ.val.map lam) = Selberg.Automorphic.HC.borH (diagE lam) k := by
  rw [hcScalar, hcSeries_map_eq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

end Recovery

section Eigenvalue

def borelEigenChar {n : ℕ} (lam : Fin n → ℂ) (b : GL (Fin n) ℝ) : ℂ :=
  ∏ i : Fin n, Complex.exp
    ((lam i + ((n : ℝ) - 1 - 2 * i.val) / 2) * Real.log ((b : Matrix (Fin n) (Fin n) ℝ) i i))

theorem borelChar_eq_ofReal {n : ℕ} (lam : Fin n → ℂ) (b : GL (Fin n) ℝ) :
    borelEigenChar lam b = ∏ i : Fin n, Complex.exp
      ((lam i + ((((n : ℝ) - 1 - 2 * i.val) / 2 : ℝ) : ℂ)) *
        (Real.log ((b : Matrix (Fin n) (Fin n) ℝ) i i) : ℂ)) := by
  unfold borelEigenChar
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

theorem borelChar_ofReal_eq_rpow {n : ℕ} (μ : Fin n → ℝ) {b : GL (Fin n) ℝ} (hb : b ∈ Bsub n) :
    borelEigenChar (fun i => (μ i : ℂ)) b =
      ∏ i : Fin n, (((b : Matrix (Fin n) (Fin n) ℝ) i i ^
        (μ i + ((n : ℝ) - 1 - 2 * i.val) / 2) : ℝ) : ℂ) := by
  rw [borelChar_eq_ofReal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hb.2 i), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

def IsBorelEquiv {n : ℕ} (lam : Fin n → ℂ) (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∀ b ∈ Bsub n, ∀ g : GL (Fin n) ℝ, f (b * g) = borelEigenChar lam b * f g

theorem isBorelEquiv_R {n : ℕ} {lam : Fin n → ℂ} {f : GL (Fin n) ℝ → ℂ}
    (hf : IsBorelEquiv lam f) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsBorelEquiv lam (R X f) := by
  intro b hb g
  simp only [R]
  have heq : (fun t : ℝ => f (b * g * expGL (t • X))) =
      fun t => borelEigenChar lam b * f (g * expGL (t • X)) := by
    funext t
    rw [mul_assoc]
    exact hf b hb (g * expGL (t • X))
  rw [heq, deriv_const_mul_field']

theorem isBorelEquiv_rTr {n : ℕ} {lam : Fin n → ℂ} {f : GL (Fin n) ℝ → ℂ}
    (hf : IsBorelEquiv lam f) (h : GL (Fin n) ℝ) :
    IsBorelEquiv lam (rTr h f) := by
  intro b hb g
  simp only [rTr, mul_assoc]
  exact hf b hb (g * h)

def BorelSpace {n : ℕ} (lam : Fin n → ℂ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f | Smooth f ∧ IsBorelEquiv lam f}
  add_mem' {f₁ f₂} h₁ h₂ :=
    ⟨smooth_add h₁.1 h₂.1, fun b hb g => by
      simp only [Pi.add_apply, h₁.2 b hb g, h₂.2 b hb g, mul_add]⟩
  zero_mem' := ⟨smooth_zero, fun _ _ _ => by simp⟩
  smul_mem' c f hf :=
    ⟨smooth_smul c hf.1, fun b hb g => by
      simp only [Pi.smul_apply, smul_eq_mul, hf.2 b hb g]
      ring⟩

def casDlam {n : ℕ} (lam : Fin n → ℂ) (i j : Fin n) : Module.End ℂ (BorelSpace lam) where
  toFun f := ⟨R (Matrix.single i j (1 : ℝ)) f.1, smooth_R f.2.1 _, isBorelEquiv_R f.2.2 _⟩
  map_add' f₁ f₂ := Subtype.ext (R_add_fun f₁.2.1 f₂.2.1 _)
  map_smul' c f := Subtype.ext (R_smul_fun c f.1 _)

theorem single_mul_single_one {n : ℕ} (i j k l : Fin n) :
    Matrix.single i j (1 : ℝ) * Matrix.single k l (1 : ℝ) =
      if j = k then Matrix.single i l (1 : ℝ) else 0 := by
  ext a b
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hai : i = a <;> by_cases hbl : l = b <;> simp [hai, hbl]
    · intro c _ hcj
      simp [Ne.symm hcj]
    · simp
  · rw [ite_eq_right hjk, Matrix.zero_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hcj : j = c
    · subst hcj
      simp [Matrix.single_apply, Ne.symm hjk]
    · simp [Matrix.single_apply, hcj]

theorem R_sub {n : ℕ} {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V)
    (X Y : Matrix (Fin n) (Fin n) ℝ) : R (X - Y) V = R X V - R Y V := by
  rw [sub_eq_add_neg, R_add hV, show -Y = (-1 : ℝ) • Y by simp, R_smul hV]
  funext g
  simp [sub_eq_add_neg]

theorem glRel_casDlam {n : ℕ} (lam : Fin n → ℂ) :
    Selberg.Automorphic.HC.GlRel (casDlam lam) := by
  intro i j k l
  refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
  change R (Matrix.single i j (1 : ℝ)) (R (Matrix.single k l (1 : ℝ)) f.1) g -
      R (Matrix.single k l (1 : ℝ)) (R (Matrix.single i j (1 : ℝ)) f.1) g =
    ((if j = k then casDlam lam i l else 0) f).1 g - ((if l = i then casDlam lam k j else 0) f).1 g
  rw [R_comm f.2.1, single_mul_single_one, single_mul_single_one, R_sub f.2.1]
  simp only [Pi.sub_apply]
  congr 1
  · split_ifs
    · rfl
    · simp [R_zero_mat f.2.1]
  · split_ifs
    · rfl
    · simp [R_zero_mat f.2.1]

theorem single_sq_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    (t • Matrix.single i j (1 : ℝ)) ^ 2 = 0 := by
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, single_mul_single_one, ite_eq_right hij.symm,
    smul_zero, smul_zero]

theorem expGL_single_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    ((expGL (t • Matrix.single i j (1 : ℝ)) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      1 + t • Matrix.single i j (1 : ℝ) := by
  change NormedSpace.exp (t • Matrix.single i j (1 : ℝ)) = 1 + t • Matrix.single i j (1 : ℝ)
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have h2 : ∀ k : ℕ, 2 ≤ k → (t • Matrix.single i j (1 : ℝ)) ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, single_sq_eq_zero hij t, zero_mul]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [h2 k (by omega), smul_zero]

theorem expGL_single_lt_mem_Bsub {n : ℕ} {i j : Fin n} (hij : i < j) (t : ℝ) :
    expGL (t • Matrix.single i j (1 : ℝ)) ∈ Bsub n := by
  refine ⟨?_, ?_⟩
  · rw [expGL_single_ne hij.ne]
    intro a b hab
    have hne : a ≠ b := hab.ne'
    have hnot : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact (lt_trans hij hab).false
    simp [Matrix.one_apply_ne hne, hnot]
  · intro a
    rw [expGL_single_ne hij.ne]
    have hnot : ¬ (i = a ∧ j = a) := by
      rintro ⟨rfl, h⟩
      exact hij.ne h.symm
    simp [hnot]

theorem borelChar_expGL_single_lt {n : ℕ} (lam : Fin n → ℂ) {i j : Fin n} (hij : i < j) (t : ℝ) :
    borelEigenChar lam (expGL (t • Matrix.single i j (1 : ℝ))) = 1 := by
  unfold borelEigenChar
  refine Finset.prod_eq_one fun a _ => ?_
  rw [expGL_single_ne hij.ne]
  have hnot : ¬ (i = a ∧ j = a) := by
    rintro ⟨rfl, h⟩
    exact hij.ne h.symm
  simp [hnot]

theorem R_single_lt_one {n : ℕ} {lam : Fin n → ℂ} {f : GL (Fin n) ℝ → ℂ}
    (hf : IsBorelEquiv lam f) {i j : Fin n} (hij : i < j) :
    R (Matrix.single i j (1 : ℝ)) f 1 = 0 := by
  unfold R
  have heq : (fun t : ℝ => f (1 * expGL (t • Matrix.single i j (1 : ℝ)))) = fun _ => f 1 := by
    funext t
    rw [one_mul, ← mul_one (expGL (t • Matrix.single i j (1 : ℝ))),
      hf _ (expGL_single_lt_mem_Bsub hij t) 1, borelChar_expGL_single_lt lam hij t, one_mul]
  rw [heq, deriv_const]

theorem smul_single_diag {n : ℕ} (i : Fin n) (t : ℝ) :
    t • Matrix.single i i (1 : ℝ) = Matrix.diagonal fun a => if a = i then t else 0 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp
    · simp [hai, Ne.symm hai]
  · simp only [Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply_ne _ hab,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hab rfl

theorem expGL_single_eq {n : ℕ} (i : Fin n) (t : ℝ) :
    ((expGL (t • Matrix.single i i (1 : ℝ)) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun a => Real.exp (if a = i then t else 0) := by
  change NormedSpace.exp (t • Matrix.single i i (1 : ℝ)) = _
  rw [smul_single_diag, Matrix.exp_diagonal]
  congr 1
  funext a
  rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]

theorem expGL_single_eq_mem_Bsub {n : ℕ} (i : Fin n) (t : ℝ) :
    expGL (t • Matrix.single i i (1 : ℝ)) ∈ Bsub n := by
  refine ⟨?_, ?_⟩
  · rw [expGL_single_eq]
    exact Matrix.blockTriangular_diagonal _
  · intro a
    rw [expGL_single_eq, Matrix.diagonal_apply_eq]
    exact Real.exp_pos _

theorem borelChar_expGL_single_eq {n : ℕ} (lam : Fin n → ℂ) (i : Fin n) (t : ℝ) :
    borelEigenChar lam (expGL (t • Matrix.single i i (1 : ℝ))) =
      Complex.exp (diagE lam i i * (t : ℂ)) := by
  unfold borelEigenChar
  rw [Finset.prod_eq_single i]
  · rw [expGL_single_eq, Matrix.diagonal_apply_eq, ite_eq_left rfl, Real.log_exp]
    rfl
  · intro a _ hai
    rw [expGL_single_eq, Matrix.diagonal_apply_eq, ite_eq_right hai, Real.exp_zero, Real.log_one]
    simp
  · simp

theorem R_single_eq_one {n : ℕ} {lam : Fin n → ℂ} {f : GL (Fin n) ℝ → ℂ}
    (hf : IsBorelEquiv lam f) (i : Fin n) :
    R (Matrix.single i i (1 : ℝ)) f 1 = diagE lam i i * f 1 := by
  unfold R
  have heq : (fun t : ℝ => f (1 * expGL (t • Matrix.single i i (1 : ℝ)))) =
      fun t : ℝ => Complex.exp (diagE lam i i * (t : ℂ)) * f 1 := by
    funext t
    rw [one_mul, ← mul_one (expGL (t • Matrix.single i i (1 : ℝ))),
      hf _ (expGL_single_eq_mem_Bsub i t) 1, borelChar_expGL_single_eq]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (diagE lam i i * (t : ℂ)) * f 1)
      (diagE lam i i * f 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => diagE lam i i * (t : ℂ)) (diagE lam i i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (diagE lam i i)
    simpa using h1.cexp.mul_const (f 1)
  exact hd.deriv

def J1 {n : ℕ} (lam : Fin n → ℂ) : AddSubgroup (Module.End ℂ (BorelSpace lam)) where
  carrier := {T | ∀ f : BorelSpace lam, (T f).1 1 = 0}
  add_mem' {S T} hS hT f := by simp [hS f, hT f]
  zero_mem' f := rfl
  neg_mem' {T} hT f := by simp [hT f]

theorem borJ_casDlam {n : ℕ} (lam : Fin n → ℂ) :
    Selberg.Automorphic.HC.BorJ (casDlam lam) (J1 lam) where
  n_left i j hij x f := R_single_lt_one (x f).2.2 hij
  right x hx y f := hx (y f)
  b_left i j hij x hx f := by
    rcases hij.lt_or_eq with hlt | rfl
    · exact R_single_lt_one (x f).2.2 hlt
    · change R (Matrix.single i i (1 : ℝ)) (x f).1 1 = 0
      rw [R_single_eq_one (x f).2.2 i, hx f, mul_zero]

theorem borD_casDlam_apply_one {n : ℕ} (lam : Fin n → ℂ) :
    ∀ (r : ℕ) (i : Fin n) (f : BorelSpace lam),
      ((Selberg.Automorphic.HC.borD (casDlam lam) r i) f).1 1 =
        Selberg.Automorphic.HC.borD (diagE lam) r i * f.1 1
  | 0, i, f => by simp [Selberg.Automorphic.HC.borD]
  | r + 1, i, f => by
    simp only [Selberg.Automorphic.HC.borD, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.sum_apply, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_sum, Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
    have h1 : (casDlam lam i i (Selberg.Automorphic.HC.borD (casDlam lam) r i f)).1 1 =
        diagE lam i i * (Selberg.Automorphic.HC.borD (diagE lam) r i * f.1 1) := by
      change R (Matrix.single i i (1 : ℝ)) (Selberg.Automorphic.HC.borD (casDlam lam) r i f).1 1 = _
      rw [R_single_eq_one (Selberg.Automorphic.HC.borD (casDlam lam) r i f).2.2 i,
        borD_casDlam_apply_one lam r i f]
    have h2 : (((i : ℕ) : Module.End ℂ (BorelSpace lam))
        (Selberg.Automorphic.HC.borD (casDlam lam) r i f)).1 1 =
        ((i : ℕ) : ℂ) * (Selberg.Automorphic.HC.borD (diagE lam) r i * f.1 1) := by
      rw [Module.End.natCast_apply, SetLike.val_smul_of_tower, Pi.smul_apply, nsmul_eq_mul,
        borD_casDlam_apply_one lam r i f]
    have h3 : ∑ u ∈ Iio i, ((Selberg.Automorphic.HC.borD (casDlam lam) r u) f).1 1 =
        (∑ u ∈ Iio i, Selberg.Automorphic.HC.borD (diagE lam) r u) * f.1 1 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => borD_casDlam_apply_one lam r u f
    rw [h1, h2, h3]
    ring

theorem borH_casDlam_apply_one {n : ℕ} (lam : Fin n → ℂ) (r : ℕ) (f : BorelSpace lam) :
    ((Selberg.Automorphic.HC.borH (casDlam lam) r) f).1 1 =
      Selberg.Automorphic.HC.borH (diagE lam) r * f.1 1 := by
  simp only [Selberg.Automorphic.HC.borH, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => borD_casDlam_apply_one lam r i f

theorem Rw_single_eq {n : ℕ} (lam : Fin n → ℂ) :
    ∀ (L : List (Fin n × Fin n)) (f : BorelSpace lam),
      Rw (L.map fun p => Matrix.single p.1 p.2 (1 : ℝ)) f.1 =
        ((L.map fun p => casDlam lam p.1 p.2).prod f).1
  | [], f => rfl
  | p :: L, f => by
    simp only [List.map_cons, Rw_cons, List.prod_cons, Module.End.mul_apply]
    rw [Rw_single_eq lam L f]
    rfl

theorem casR_succ_eq_gtr {n : ℕ} (lam : Fin n → ℂ) (m : ℕ) (f : BorelSpace lam) :
    casR (m + 1) f.1 = ((Selberg.Automorphic.HC.gtr (casDlam lam) univ (m + 1)) f).1 := by
  rw [Selberg.Automorphic.HC.gtr_eq_sum_cterm, LinearMap.sum_apply, Submodule.coe_sum, casR]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : casWord (m + 1) i =
      (List.ofFn fun r : Fin (m + 1) => (i r, i (finRotate (m + 1) r))).map
        fun p => Matrix.single p.1 p.2 (1 : ℝ) := by
    rw [casWord, List.map_ofFn]
    rfl
  have h2 : Selberg.Automorphic.HC.cterm (casDlam lam) (m + 1) i =
      ((List.ofFn fun r : Fin (m + 1) => (i r, i (finRotate (m + 1) r))).map
        fun p => casDlam lam p.1 p.2).prod := by
    rw [Selberg.Automorphic.HC.cterm, List.map_ofFn]
    rfl
  rw [h1, h2, Rw_single_eq]

theorem casR_succ_apply_one {n : ℕ} (lam : Fin n → ℂ) (m : ℕ) (f : BorelSpace lam) :
    casR (m + 1) f.1 1 = hcScalar n (m + 1) (univ.val.map lam) * f.1 1 := by
  have hcongr := Selberg.Automorphic.HC.BorJ.gtr_congr (glRel_casDlam lam) (borJ_casDlam lam) (m + 1) f
  have hsub : ((Selberg.Automorphic.HC.gtr (casDlam lam) univ (m + 1)) f).1 1 -
      ((Selberg.Automorphic.HC.borH (casDlam lam) (m + 1)) f).1 1 = 0 := hcongr
  rw [casR_succ_eq_gtr lam m f, sub_eq_zero.mp hsub, borH_casDlam_apply_one, hcScalar_eq_borH]

theorem casR_eq_hcScalar_smul {n : ℕ} (lam : Fin n → ℂ) {f : GL (Fin n) ℝ → ℂ}
    (hf : Smooth f)
    (heq : ∀ b ∈ Bsub n, ∀ g : GL (Fin n) ℝ,
      f (b * g) = (∏ i : Fin n, Complex.exp ((lam i + ((n : ℝ) - 1 - 2 * i.val) / 2) *
        Real.log ((b : Matrix (Fin n) (Fin n) ℝ) i i))) * f g)
    {k : ℕ} (hk : 1 ≤ k) :
    casR k f = hcScalar n k (univ.val.map lam) • f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  funext g
  let fg : BorelSpace lam := ⟨rTr g f, smooth_rTr hf g, isBorelEquiv_rTr heq g⟩
  have h1 : casR (m + 1) f g = casR (m + 1) fg.1 1 := by
    change casR (m + 1) f g = casR (m + 1) (rTr g f) 1
    rw [casR_rTr hf g (m + 1)]
    simp [rTr]
  rw [h1, casR_succ_apply_one lam m fg]
  simp [fg, rTr]

end Eigenvalue

end Selberg.Induction.ArchModel
