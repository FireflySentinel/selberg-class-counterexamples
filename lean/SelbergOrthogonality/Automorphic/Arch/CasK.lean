module

public import SelbergDefinitions.Automorphic.Arch.CasK
public import SelbergOrthogonality.Automorphic.Arch.Radial

@[expose] public section

noncomputable section

open Finset Matrix

namespace Selberg.Automorphic.Arch

variable {n : ℕ}

def Ad (h : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X * (h : Matrix (Fin n) (Fin n) ℝ)

theorem expGL_Ad (h : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expGL (t • Ad h X) = h⁻¹ * expGL (t • X) * h := by
  apply Units.ext
  simp only [expGL, IsUnit.unit_spec, Units.val_mul, Ad]
  rw [show t • (((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X * (h : Matrix (Fin n) (Fin n) ℝ)) =
      ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (t • X) * (h : Matrix (Fin n) (Fin n) ℝ) by
    rw [Matrix.mul_smul, Matrix.smul_mul]]
  exact Matrix.exp_units_conj' h (t • X)

theorem R_rTr (h : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (V : GL (Fin n) ℝ → ℂ) :
    R X (rTr h V) = rTr h (R (Ad h X) V) := by
  funext g
  simp only [R, rTr]
  congr 1
  funext t
  rw [expGL_Ad, ← mul_assoc, ← mul_assoc, mul_assoc g h, mul_inv_cancel, mul_one]

theorem Rw_rTr (h : GL (Fin n) ℝ) (w : List (Matrix (Fin n) (Fin n) ℝ)) (V : GL (Fin n) ℝ → ℂ) :
    Rw w (rTr h V) = rTr h (Rw (w.map (Ad h)) V) := by
  induction w with
  | nil => rfl
  | cons X w ih => rw [Rw_cons, ih, R_rTr, List.map_cons, Rw_cons]

theorem rTr_sum {ι : Type*} (s : Finset ι) (h : GL (Fin n) ℝ) (V : ι → GL (Fin n) ℝ → ℂ) :
    rTr h (∑ i ∈ s, V i) = ∑ i ∈ s, rTr h (V i) := by
  funext g
  simp [rTr, Finset.sum_apply]

theorem smooth_sum {ι : Type*} (s : Finset ι) {V : ι → GL (Fin n) ℝ → ℂ}
    (hV : ∀ i, Smooth (V i)) : Smooth (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (smooth_zero (n := n))
  | insert a s ha ih => rw [sum_insert ha]; exact smooth_add (hV a) ih

theorem R_sum_fun {ι : Type*} (s : Finset ι) {V : ι → GL (Fin n) ℝ → ℂ}
    (hV : ∀ i, Smooth (V i)) (X : Matrix (Fin n) (Fin n) ℝ) :
    R X (∑ i ∈ s, V i) = ∑ i ∈ s, R X (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R_zero_fun X
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, R_add_fun (hV a) (smooth_sum s hV), ih]

theorem R_zero_mat {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) : R 0 V = 0 := by
  have := R_smul hV 0 0
  rw [zero_smul, zero_smul] at this
  exact this

theorem R_sum_mat {ι : Type*} (s : Finset ι) {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V)
    (X : ι → Matrix (Fin n) (Fin n) ℝ) : R (∑ i ∈ s, X i) V = ∑ i ∈ s, R (X i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R_zero_mat hV
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, R_add hV, ih]

theorem R_expand {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (X : Matrix (Fin n) (Fin n) ℝ) :
    R X V = ∑ a : Fin n × Fin n, ((X a.1 a.2 : ℝ) : ℂ) • R (single a.1 a.2 1) V := by
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [R_sum_mat _ hV, ← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [R_sum_mat _ hV]
  refine sum_congr rfl fun b _ => ?_
  rw [show single a b (X a b) = X a b • single a b (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], R_smul hV]
  funext g
  simp [Complex.real_smul]

theorem Rw_expand {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) :
    ∀ (b : ℕ) (X : Fin b → Matrix (Fin n) (Fin n) ℝ),
      Rw (List.ofFn X) V = ∑ p : Fin b → Fin n × Fin n,
        ((∏ q, X q (p q).1 (p q).2 : ℝ) : ℂ) •
          Rw (List.ofFn fun q => single (p q).1 (p q).2 (1 : ℝ)) V
  | 0, X => by
    rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_smul,
      List.ofFn_zero, List.ofFn_zero]
  | b + 1, X => by
    rw [List.ofFn_succ, Rw_cons, Rw_expand hV b,
      R_sum_fun _ (fun p => smooth_smul _ (smooth_Rw hV _)),
      ← (Fin.consEquiv fun _ : Fin (b + 1) => Fin n × Fin n).sum_comp, Fintype.sum_prod_type,
      sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [R_smul_fun, R_expand (smooth_Rw hV _), smul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, Rw_cons, smul_smul]
    congr 1
    push_cast
    ring

theorem Ad_single_apply (h : GL (Fin n) ℝ) (a b c d : Fin n) :
    Ad h (single a b (1 : ℝ)) c d =
      ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) c a * (h : Matrix (Fin n) (Fin n) ℝ) b d := by
  simp only [Ad, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_inv_mul (h : GL (Fin n) ℝ) (c d : Fin n) :
    ∑ a, ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) c a * (h : Matrix (Fin n) (Fin n) ℝ) a d =
      if c = d then 1 else 0 := by
  rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]

theorem sum_coef (h : GL (Fin n) ℝ) (b : ℕ) (p : Fin b → Fin n × Fin n) :
    ∑ i : Fin b → Fin n, ∏ q, Ad h (single (i q) (i (finRotate b q)) (1 : ℝ)) (p q).1 (p q).2 =
      if ∀ q, (p (finRotate b q)).1 = (p q).2 then 1 else 0 := by
  set A : Fin b → Fin n → ℝ := fun q a => ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (p q).1 a
  set B : Fin b → Fin n → ℝ := fun q a => (h : Matrix (Fin n) (Fin n) ℝ) a (p q).2
  have e1 : ∀ i : Fin b → Fin n,
      ∏ q, Ad h (single (i q) (i (finRotate b q)) (1 : ℝ)) (p q).1 (p q).2 =
        ∏ q, (A q (i q) * B ((finRotate b).symm q) (i q)) := by
    intro i
    simp only [Ad_single_apply]
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    have := Equiv.prod_comp (finRotate b) (fun q => B ((finRotate b).symm q) (i q))
    simp only [Equiv.symm_apply_apply] at this
    exact this
  rw [sum_congr rfl fun i _ => e1 i,
    (Fintype.prod_sum (fun q a => A q a * B ((finRotate b).symm q) a)).symm]
  simp only [A, B, sum_inv_mul]
  rw [prod_boole]
  congr 1
  apply propext
  constructor
  · intro H q
    have := H (finRotate b q) (mem_univ _)
    rw [Equiv.symm_apply_apply] at this
    exact this
  · intro H q _
    have := H ((finRotate b).symm q)
    rw [Equiv.apply_symm_apply] at this
    exact this

theorem casR_rTr {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (h : GL (Fin n) ℝ) (b : ℕ) :
    casR b (rTr h V) = rTr h (casR b V) := by
  simp only [casR, Rw_rTr, ← rTr_sum]
  congr 1
  have key : ∀ i : Fin b → Fin n, Rw ((casWord b i).map (Ad h)) V =
      ∑ p : Fin b → Fin n × Fin n,
        ((∏ q, Ad h (single (i q) (i (finRotate b q)) (1 : ℝ)) (p q).1 (p q).2 : ℝ) : ℂ) •
          Rw (List.ofFn fun q => single (p q).1 (p q).2 (1 : ℝ)) V := by
    intro i
    rw [casWord, List.map_ofFn]
    exact Rw_expand hV b _
  rw [sum_congr rfl fun i _ => key i, sum_comm]
  simp only [← sum_smul, ← Complex.ofReal_sum, sum_coef]
  simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, ite_smul,
    one_smul, zero_smul]
  rw [← sum_filter]
  refine sum_nbij' (fun p q => (p q).1) (fun c q => (c q, c (finRotate b q)))
    (fun _ _ => mem_univ _) (fun c _ => mem_filter.mpr ⟨mem_univ _, fun q => rfl⟩)
    (fun p hp => ?_) (fun c _ => rfl) (fun p hp => ?_)
  · funext q
    exact Prod.ext rfl ((mem_filter.mp hp).2 q)
  · have hp' : p = fun q => ((p q).1, (p (finRotate b q)).1) := by
      funext q
      exact Prod.ext rfl ((mem_filter.mp hp).2 q).symm
    conv_lhs => rw [hp']
    rfl

theorem whit_rTr {r : ℕ} {ε : ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Whit ε V)
    (h : GL (Fin (r + 1)) ℝ) : Whit ε (rTr h V) := fun u g hu => by
  simp only [rTr, mul_assoc]
  exact hV u (g * h) hu

theorem smooth_rTr {V : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (h : GL (Fin n) ℝ) :
    Smooth (rTr h V) := by
  have hmap : Set.MapsTo (fun M : Mat n => toMat (Matrix.of M * (h : Matrix (Fin n) (Fin n) ℝ)))
      (unitSet n) (unitSet n) := fun M hM => by
    show IsUnit (Matrix.of (toMat (Matrix.of M * (h : Matrix (Fin n) (Fin n) ℝ))))
    exact (show IsUnit (Matrix.of M) from hM).mul h.isUnit
  refine (hV.comp (contDiff_mulRight (h : Matrix (Fin n) (Fin n) ℝ)).contDiffOn hmap).congr ?_
  intro M hM
  have hM' : IsUnit (Matrix.of M) := hM
  have h2 : IsUnit (Matrix.of (toMat (Matrix.of M * (h : Matrix (Fin n) (Fin n) ℝ)))) := hmap hM
  simp only [Function.comp_apply, ext, rTr, hM', h2, ↓reduceDIte]
  congr 1
  exact Units.ext rfl

end Selberg.Automorphic.Arch
