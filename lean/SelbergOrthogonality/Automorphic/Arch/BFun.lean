module

public import SelbergOrthogonality.Automorphic.Arch.Radial
public import SelbergOrthogonality.Automorphic.Arch.Partial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff Matrix

namespace Selberg.Automorphic.Arch

variable {r : ℕ}

def Theta (i : Fin r) (u : (Fin (r + 1) → ℝ) → ℂ) : (Fin (r + 1) → ℝ) → ℂ :=
  ∑ l ∈ Finset.Iic i, pd l.castSucc u

def polyOp (p : Polynomial ℂ) (T : ((Fin (r + 1) → ℝ) → ℂ) → (Fin (r + 1) → ℝ) → ℂ)
    (u : (Fin (r + 1) → ℝ) → ℂ) : (Fin (r + 1) → ℝ) → ℂ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • T^[k] u

section Basic

def cj (u : (Fin (r + 1) → ℝ) → ℂ) : (Fin (r + 1) → ℝ) → ℂ := fun z => starRingEnd ℂ (u z)

theorem cj_add (u v : (Fin (r + 1) → ℝ) → ℂ) : cj (u + v) = cj u + cj v := by
  funext z
  simp [cj]

theorem cj_smul (c : ℂ) (u : (Fin (r + 1) → ℝ) → ℂ) : cj (c • u) = starRingEnd ℂ c • cj u := by
  funext z
  simp [cj]

theorem cj_zero : cj (0 : (Fin (r + 1) → ℝ) → ℂ) = 0 := by
  funext z
  simp [cj]

theorem cj_mul (u v : (Fin (r + 1) → ℝ) → ℂ) : cj (u * v) = cj u * cj v := by
  funext z
  simp [cj]

theorem cj_tmono (γ : Fin r → ℕ) : cj (tmono γ) = tmono γ := by
  funext z
  simp only [cj, tmono, ← Complex.exp_conj, Complex.conj_ofReal]

theorem contDiff_cj {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (cj u) :=
  Complex.conjCLE.contDiff.comp hu

theorem pd_cj {u : (Fin (r + 1) → ℝ) → ℂ} (hu : Differentiable ℝ u) (j : Fin (r + 1)) :
    pd j (cj u) = cj (pd j u) := by
  funext y
  have h := Complex.conjCLE.hasFDerivAt.comp y (hu y).hasFDerivAt
  simp only [pd]
  rw [show cj u = Complex.conjCLE ∘ u from rfl, h.fderiv]
  rfl

theorem Theta_add {u v : (Fin (r + 1) → ℝ) → ℂ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (i : Fin r) : Theta i (u + v) = Theta i u + Theta i v := by
  simp only [Theta, pd_add hu hv, sum_add_distrib]

theorem Theta_smul {u : (Fin (r + 1) → ℝ) → ℂ} (hu : Differentiable ℝ u) (c : ℂ) (i : Fin r) :
    Theta i (c • u) = c • Theta i u := by
  simp only [Theta, pd_smul hu, smul_sum]

theorem contDiff_Theta {u : (Fin (r + 1) → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (i : Fin r) :
    ContDiff ℝ ∞ (Theta i u) := by
  unfold Theta
  rw [Finset.sum_fn]
  exact ContDiff.sum fun l _ => contDiff_pd hu _

theorem sum_root_single (i j : Fin r) :
    ∑ l ∈ Iic i, ((if l = j then (1 : ℝ) else 0) - if l.castSucc = j.succ then 1 else 0) =
      if i = j then 1 else 0 := by
  rw [sum_sub_distrib, sum_ite_eq' (Iic i) j]
  have h2 : ∑ l ∈ Iic i, (if l.castSucc = j.succ then (1 : ℝ) else 0) =
      if j < i then 1 else 0 := by
    by_cases hji : j < i
    · have hr : j.val + 1 < r := by have := i.isLt; omega
      rw [ite_eq_left hji, sum_eq_single_of_mem (⟨j.val + 1, hr⟩ : Fin r)
        (mem_Iic.mpr (Fin.le_def.mpr (by simp; omega)))]
      · rw [ite_eq_left (Fin.ext (by simp))]
      · intro b _ hb
        rw [ite_eq_right]
        intro h
        apply hb
        have := congrArg Fin.val h
        simp at this
        exact Fin.ext (by simp; omega)
    · rw [ite_eq_right hji]
      refine sum_eq_zero fun l hl => ite_eq_right fun h => ?_
      have h1 := congrArg Fin.val h
      have h3 := Fin.le_def.mp (mem_Iic.mp hl)
      simp at h1
      exact hji (Fin.lt_def.mpr (by omega))
  rw [h2]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right hij]
    by_cases hji : j < i
    · rw [ite_eq_left (mem_Iic.mpr hji.le), ite_eq_left hji]
      ring
    · rw [ite_eq_right hji, ite_eq_right (fun h => hji (lt_of_le_of_ne (mem_Iic.mp h) (Ne.symm hij)))]
      ring

theorem rootForm_single_single (j l : Fin r) :
    rootForm (Pi.single j 1) (Pi.single l.castSucc 1 : Fin (r + 1) → ℝ) =
      (if l = j then 1 else 0) - if l.castSucc = j.succ then 1 else 0 := by
  simp only [rootForm, Pi.single_apply]
  rw [sum_eq_single j]
  · simp [Fin.castSucc_inj, eq_comm]
  · intro b _ hb
    simp [hb]
  · simp

theorem Theta_tmono_mul {v : (Fin (r + 1) → ℝ) → ℂ} (hv : Differentiable ℝ v) (i j : Fin r) :
    Theta i (tmono (Pi.single j 1) * v) =
      tmono (Pi.single j 1) * Theta i v + if i = j then tmono (Pi.single j 1) * v else 0 := by
  have ht : Differentiable ℝ (tmono (Pi.single j 1 : Fin r → ℕ)) :=
    (contDiff_tmono _).differentiable (by simp)
  simp only [Theta]
  simp only [pd_mul ht hv, pd_tmono, sum_add_distrib, mul_sum]
  have key : ∑ l ∈ Iic i, ((rootForm (Pi.single j 1) (Pi.single l.castSucc 1) : ℝ) : ℂ) •
      tmono (Pi.single j 1) * v = if i = j then tmono (Pi.single j 1) * v else 0 := by
    simp only [smul_mul_assoc]
    rw [← sum_smul]
    have : ∑ l ∈ Iic i, ((rootForm (Pi.single j 1) (Pi.single l.castSucc 1) : ℝ) : ℂ) =
        ((if i = j then 1 else 0 : ℝ) : ℂ) := by
      rw [← sum_root_single i j]
      push_cast
      refine sum_congr rfl fun l _ => ?_
      rw [rootForm_single_single]
      push_cast
      rfl
    rw [this]
    split_ifs <;> simp
  rw [key]
  exact add_comm _ _

end Basic

end Selberg.Automorphic.Arch
