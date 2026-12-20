module

public import SelbergOrthogonality.Automorphic.HC.PolyInj
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Finset MvPolynomial Filter
open scoped ContDiff Topology

namespace Selberg.Automorphic.HC

variable {n : ℕ}

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def bv (v : Fin n × Fin n) : Mat n := fun k l => if (k, l) = v then 1 else 0

def crd (v : Fin n × Fin n) : Mat n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) v.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) v.1))

theorem crd_apply (v : Fin n × Fin n) (y : Mat n) : crd v y = (y v.1 v.2 : ℂ) := rfl

theorem crd_bv (v u : Fin n × Fin n) : crd v (bv u) = if u = v then 1 else 0 := by
  rw [crd_apply, bv, Prod.mk.eta]
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h]

def ev (c : Pol n) (y : Mat n) : ℂ := aeval (fun v => crd v y) c

theorem ev_add (p q : Pol n) : ev (p + q) = ev p + ev q := by
  funext y; simp [ev]

theorem ev_mul (p q : Pol n) (y : Mat n) : ev (p * q) y = ev p y * ev q y := by
  simp [ev]

theorem ev_zero : ev (0 : Pol n) = 0 := by funext y; simp [ev]

theorem ev_contDiff (c : Pol n) : ContDiff ℝ ∞ (ev c) := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    have : ev (C a : Pol n) = fun _ => algebraMap ℚ ℂ a := by funext y; simp [ev]
    rw [this]; exact contDiff_const
  | add p q hp hq => rw [ev_add]; exact hp.add hq
  | mul_X p v hp =>
    have : ev (p * X v) = fun y => ev p y * crd v y := by funext y; simp [ev]
    rw [this]; exact hp.mul (crd v).contDiff

theorem ev_fderiv (c : Pol n) (y : Mat n) (v : Fin n × Fin n) :
    fderiv ℝ (ev c) y (bv v) = ev (pderiv v c) y := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    have : ev (C a : Pol n) = fun _ => algebraMap ℚ ℂ a := by funext y; simp [ev]
    rw [this, (hasFDerivAt_const _ y).fderiv]; simp [ev]
  | add p q hp hq =>
    rw [ev_add, fderiv_add ((ev_contDiff p).differentiable (by simp) y)
      ((ev_contDiff q).differentiable (by simp) y)]
    simp [hp, hq, ev_add]
  | mul_X p u hp =>
    have : ev (p * X u) = fun y => ev p y * crd u y := by funext y; simp [ev]
    rw [this, fderiv_fun_mul ((ev_contDiff p).differentiable (by simp) y)
      ((crd u).differentiableAt), (crd u).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp,
      crd_bv]
    rw [Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, ev_add, Pi.add_apply, ev_mul]
    have h1 : ev (X u : Pol n) y = crd u y := by simp [ev]
    rw [h1]
    by_cases h : v = u
    · subst h; simp [ev]
    · simp [Ne.symm h, h, ev]

def dW (w : List (Fin n × Fin n)) (F : Mat n → ℂ) : Mat n → ℂ :=
  w.foldr (fun v G y => fderiv ℝ G y (bv v)) F

theorem dW_nil (F : Mat n → ℂ) : dW [] F = F := rfl

theorem dW_cons (v : Fin n × Fin n) (w : List (Fin n × Fin n)) (F : Mat n → ℂ) :
    dW (v :: w) F = fun y => fderiv ℝ (dW w F) y (bv v) := rfl

def pdW (w : List (Fin n × Fin n)) (p : Pol n) : Pol n := w.foldr (fun v q => pderiv v q) p

theorem pdW_nil (p : Pol n) : pdW [] p = p := rfl

theorem pdW_cons (v : Fin n × Fin n) (w : List (Fin n × Fin n)) (p : Pol n) :
    pdW (v :: w) p = pderiv v (pdW w p) := rfl

variable {U : Set (Mat n)}

theorem dW_contDiffOn (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) :
    ∀ w, ContDiffOn ℝ ∞ (dW w F) U
  | [] => hF
  | v :: w => by
    rw [dW_cons]
    exact ((dW_contDiffOn hU hF w).fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
      (contDiffOn_const (c := bv v))

theorem dW_congr (hU : IsOpen U) {F G : Mat n → ℂ} (h : ∀ y ∈ U, F y = G y) :
    ∀ w, ∀ y ∈ U, dW w F y = dW w G y
  | [] => h
  | v :: w => by
    intro y hy
    have e : dW w F =ᶠ[𝓝 y] dW w G := by
      filter_upwards [hU.mem_nhds hy] with z hz using dW_congr hU h w z hz
    rw [dW_cons, dW_cons]
    simp only [e.fderiv_eq]

theorem dW_swap (hU : IsOpen U) {G : Mat n → ℂ} (hG : ContDiffOn ℝ ∞ G U) (u v : Fin n × Fin n)
    {y : Mat n} (hy : y ∈ U) : dW [u, v] G y = dW [v, u] G y := by
  have hG' : ContDiffAt ℝ ∞ G y := hG.contDiffAt (hU.mem_nhds hy)
  have hd : DifferentiableAt ℝ (fderiv ℝ G) y :=
    (hG'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ a b, fderiv ℝ (fun z => fderiv ℝ G z (bv b)) y (bv a) =
      fderiv ℝ (fderiv ℝ G) y (bv a) (bv b) := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const (bv b))]
    simp
  simp only [dW_cons, dW_nil]
  rw [h1, h1]
  exact (hG'.isSymmSndFDerivAt (by simp)) _ _

theorem dW_perm (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U)
    {w w' : List (Fin n × Fin n)} (h : w.Perm w') : ∀ y ∈ U, dW w F y = dW w' F y := by
  induction h with
  | nil => intro y _; rfl
  | @cons x l₁ l₂ _ ih =>
    intro y hy
    have e : dW l₁ F =ᶠ[𝓝 y] dW l₂ F := by
      filter_upwards [hU.mem_nhds hy] with z hz using ih z hz
    rw [dW_cons, dW_cons]
    simp only [e.fderiv_eq]
  | swap x x' l =>
    intro y hy
    have hG := dW_contDiffOn hU hF l
    have key : ∀ z ∈ U, dW (x' :: x :: l) F z = dW [x', x] (dW l F) z := fun z _ => rfl
    have key' : ∀ z ∈ U, dW (x :: x' :: l) F z = dW [x, x'] (dW l F) z := fun z _ => rfl
    rw [key y hy, key' y hy]
    exact dW_swap hU hG x' x hy
  | trans _ _ ih₁ ih₂ => intro y hy; rw [ih₁ y hy, ih₂ y hy]

abbrev Op (n : ℕ) := List (Fin n × Fin n) →₀ Pol n

def act (O : Op n) (F : Mat n → ℂ) (y : Mat n) : ℂ := O.sum fun w c => ev c y * dW w F y

def actP (O : Op n) (p : Pol n) : Pol n := O.sum fun w c => c * pdW w p

theorem act_add (A B : Op n) (F : Mat n → ℂ) (y : Mat n) :
    act (A + B) F y = act A F y + act B F y := by
  unfold act
  rw [Finsupp.sum_add_index' (by simp [ev_zero]) (by intro w c₁ c₂; rw [ev_add]; simp [add_mul])]

theorem act_single (w : List (Fin n × Fin n)) (c : Pol n) (F : Mat n → ℂ) (y : Mat n) :
    act (Finsupp.single w c) F y = ev c y * dW w F y := by
  unfold act
  rw [Finsupp.sum_single_index (by simp [ev_zero])]

theorem act_zero (F : Mat n → ℂ) (y : Mat n) : act 0 F y = 0 := by simp [act]

theorem actP_add (A B : Op n) (p : Pol n) : actP (A + B) p = actP A p + actP B p := by
  unfold actP
  rw [Finsupp.sum_add_index' (by simp) (by intro w c₁ c₂; rw [add_mul])]

theorem actP_single (w : List (Fin n × Fin n)) (c : Pol n) (p : Pol n) :
    actP (Finsupp.single w c) p = c * pdW w p := by
  unfold actP
  rw [Finsupp.sum_single_index (by simp)]

theorem actP_zero (p : Pol n) : actP 0 p = 0 := by simp [actP]

def dOp (v : Fin n × Fin n) (O : Op n) : Op n :=
  O.sum fun w c => Finsupp.single w (pderiv v c) + Finsupp.single (v :: w) c

theorem dOp_add (v : Fin n × Fin n) (A B : Op n) : dOp v (A + B) = dOp v A + dOp v B := by
  unfold dOp
  refine Finsupp.sum_add_index' (by simp) ?_
  intro w c₁ c₂
  simp only [map_add, Finsupp.single_add]
  abel

theorem dOp_single (v : Fin n × Fin n) (w : List (Fin n × Fin n)) (c : Pol n) :
    dOp v (Finsupp.single w c) = Finsupp.single w (pderiv v c) + Finsupp.single (v :: w) c := by
  unfold dOp
  rw [Finsupp.sum_single_index (by simp)]

theorem dOp_zero (v : Fin n × Fin n) : dOp v (0 : Op n) = 0 := by simp [dOp]

def mulOp (m : Pol n) (O : Op n) : Op n := O.sum fun w c => Finsupp.single w (m * c)

theorem mulOp_add (m : Pol n) (A B : Op n) : mulOp m (A + B) = mulOp m A + mulOp m B := by
  unfold mulOp
  rw [Finsupp.sum_add_index' (by simp) (by intro w c₁ c₂; rw [mul_add, Finsupp.single_add])]

theorem mulOp_single (m : Pol n) (w : List (Fin n × Fin n)) (c : Pol n) :
    mulOp m (Finsupp.single w c) = Finsupp.single w (m * c) := by
  unfold mulOp
  rw [Finsupp.sum_single_index (by simp)]

theorem mulOp_zero_left (O : Op n) : mulOp 0 O = 0 := by simp [mulOp]

theorem mulOp_add_left (m₁ m₂ : Pol n) (O : Op n) : mulOp (m₁ + m₂) O = mulOp m₁ O + mulOp m₂ O := by
  unfold mulOp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [add_mul, Finsupp.single_add]

def dWord (w : List (Fin n × Fin n)) (O : Op n) : Op n := w.foldr dOp O

def comp (A B : Op n) : Op n := A.sum fun w c => mulOp c (dWord w B)

theorem comp_add (A₁ A₂ B : Op n) : comp (A₁ + A₂) B = comp A₁ B + comp A₂ B := by
  unfold comp
  rw [Finsupp.sum_add_index' (by simp [mulOp_zero_left]) (by intro w c₁ c₂; rw [mulOp_add_left])]

theorem comp_single (w : List (Fin n × Fin n)) (c : Pol n) (B : Op n) :
    comp (Finsupp.single w c) B = mulOp c (dWord w B) := by
  unfold comp
  rw [Finsupp.sum_single_index (by simp [mulOp_zero_left])]

theorem actP_dOp (v : Fin n × Fin n) (O : Op n) (p : Pol n) :
    actP (dOp v O) p = pderiv v (actP O p) := by
  induction O using Finsupp.induction_linear with
  | zero => simp [dOp_zero, actP_zero]
  | add A B hA hB => rw [dOp_add, actP_add, actP_add, hA, hB, map_add]
  | single w c =>
    rw [dOp_single, actP_add, actP_single, actP_single, actP_single, pdW_cons,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem actP_dWord (O : Op n) (p : Pol n) :
    ∀ w, actP (dWord w O) p = pdW w (actP O p)
  | [] => rfl
  | v :: w => by
    rw [show dWord (v :: w) O = dOp v (dWord w O) from rfl, actP_dOp, actP_dWord O p w, pdW_cons]

theorem actP_mulOp (m : Pol n) (O : Op n) (p : Pol n) : actP (mulOp m O) p = m * actP O p := by
  induction O using Finsupp.induction_linear with
  | zero => simp [mulOp, actP_zero]
  | add A B hA hB => rw [mulOp_add, actP_add, actP_add, hA, hB, mul_add]
  | single w c => rw [mulOp_single, actP_single, actP_single, mul_assoc]

theorem actP_comp (A B : Op n) (p : Pol n) : actP (comp A B) p = actP A (actP B p) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [comp, actP_zero]
  | add A₁ A₂ h₁ h₂ => rw [comp_add, actP_add, actP_add, h₁, h₂]
  | single w c => rw [comp_single, actP_mulOp, actP_dWord, actP_single]

theorem act_contDiffOn (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) (O : Op n) :
    ContDiffOn ℝ ∞ (act O F) U := by
  induction O using Finsupp.induction_linear with
  | zero =>
    have : act 0 F = fun _ => 0 := by funext y; exact act_zero F y
    rw [this]; exact contDiffOn_const
  | add A B hA hB =>
    have : act (A + B) F = fun y => act A F y + act B F y := by funext y; exact act_add A B F y
    rw [this]; exact hA.add hB
  | single w c =>
    have : act (Finsupp.single w c) F = fun y => ev c y * dW w F y := by
      funext y; exact act_single w c F y
    rw [this]; exact (ev_contDiff c).contDiffOn.mul (dW_contDiffOn hU hF w)

theorem act_congr (hU : IsOpen U) {F G : Mat n → ℂ} (h : ∀ y ∈ U, F y = G y) (O : Op n) :
    ∀ y ∈ U, act O F y = act O G y := by
  intro y hy
  unfold act
  refine Finsupp.sum_congr fun w _ => ?_
  rw [dW_congr hU h w y hy]

theorem act_dOp (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) (v : Fin n × Fin n)
    (O : Op n) : ∀ y ∈ U, act (dOp v O) F y = fderiv ℝ (act O F) y (bv v) := by
  intro y hy
  have hdiff : ∀ O : Op n, DifferentiableAt ℝ (act O F) y := fun O =>
    ((act_contDiffOn hU hF O).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  induction O using Finsupp.induction_linear with
  | zero =>
    rw [dOp_zero, act_zero]
    have : act 0 F = fun _ => 0 := by funext y; exact act_zero F y
    rw [this]; simp
  | add A B hA hB =>
    rw [dOp_add, act_add, hA, hB]
    have : act (A + B) F = act A F + act B F := by funext y; exact act_add A B F y
    rw [this, fderiv_add (hdiff A) (hdiff B)]
    rfl
  | single w c =>
    rw [dOp_single, act_add, act_single, act_single]
    have : act (Finsupp.single w c) F = fun y => ev c y * dW w F y := by
      funext y; exact act_single w c F y
    have hdW : DifferentiableAt ℝ (dW w F) y :=
      ((dW_contDiffOn hU hF w).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    rw [this, fderiv_fun_mul ((ev_contDiff c).differentiable (by simp) y) hdW]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ev_fderiv, dW_cons]
    ring

theorem act_dWord (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) (O : Op n) :
    ∀ w, ∀ y ∈ U, act (dWord w O) F y = dW w (act O F) y
  | [] => fun _ _ => rfl
  | v :: w => by
    intro y hy
    have e : act (dWord w O) F =ᶠ[𝓝 y] dW w (act O F) := by
      filter_upwards [hU.mem_nhds hy] with z hz using act_dWord hU hF O w z hz
    rw [show dWord (v :: w) O = dOp v (dWord w O) from rfl, act_dOp hU hF v _ y hy, dW_cons]
    simp only [e.fderiv_eq]

theorem act_mulOp (m : Pol n) (O : Op n) (F : Mat n → ℂ) (y : Mat n) :
    act (mulOp m O) F y = ev m y * act O F y := by
  induction O using Finsupp.induction_linear with
  | zero => simp [mulOp, act_zero]
  | add A B hA hB => rw [mulOp_add, act_add, act_add, hA, hB, mul_add]
  | single w c => rw [mulOp_single, act_single, act_single, ev_mul, mul_assoc]

theorem act_comp (hU : IsOpen U) {F : Mat n → ℂ} (hF : ContDiffOn ℝ ∞ F U) (A B : Op n) :
    ∀ y ∈ U, act (comp A B) F y = act A (act B F) y := by
  intro y hy
  induction A using Finsupp.induction_linear with
  | zero => simp [comp, act_zero]
  | add A₁ A₂ h₁ h₂ => rw [comp_add, act_add, act_add, h₁, h₂]
  | single w c =>
    rw [comp_single, act_mulOp, act_dWord hU hF B w y hy, act_single]

end Selberg.Automorphic.HC
