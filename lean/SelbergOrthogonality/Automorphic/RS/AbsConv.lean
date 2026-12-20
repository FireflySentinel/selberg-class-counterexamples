module

public import SelbergOrthogonality.Automorphic.JPSS.Factor

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg.Automorphic.JPSS

variable {m n : ℕ}

theorem padv_self (l : Fin m → ℕ) : padv (n := m) l = l := funext fun i => by simp [padv]

theorem padv_eq_zero_iff (k : ℕ) {l : Fin m → ℕ} : padv (n := m + k) l = 0 ↔ l = 0 := by
  constructor
  · intro h
    funext i
    have := congrFun h (Fin.castAdd k i)
    simpa [padv] using this
  · rintro rfl
    exact padv_zero'

def pad1 (k : ℕ) (t : Fin m → ℕ) : Fin (m + k) → ℕ :=
  fun i => if h : (i : ℕ) < m then t ⟨i, h⟩ else 1

theorem prod_pad1 (k : ℕ) (t : Fin m → ℕ) : ∏ i, pad1 k t i = ∏ i, t i := by
  rw [Fin.prod_univ_add]
  simp [pad1]

theorem pad1_injective (k : ℕ) : Function.Injective (pad1 (m := m) k) := by
  intro a b h
  funext i
  have := congrFun h (Fin.castAdd k i)
  simpa [pad1] using this

theorem factorization_pad1 (k : ℕ) (t : Fin m → ℕ) (p : ℕ) :
    (fun i => (pad1 k t i).factorization p) =
      padv (n := m + k) (fun i => (t i).factorization p) := by
  funext i
  unfold pad1 padv
  split_ifs <;> simp

def aw (N : ℕ) (β : ℕ → Fin n → ℂ) (p : ℕ) (l : Fin n → ℕ) : ℝ :=
  open Classical in
  if N ≤ p then ‖sph p (β p) l‖ * √(p : ℝ) ^ cw l else if l = 0 then 1 else 0

theorem norm_jcoef (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ) {p : ℕ} (hp : p ≠ 0)
    (l : Fin m → ℕ) :
    ‖jcoef k N β γ p l‖ = aw N β p (padv (n := m + k) l) * aw N γ p l := by
  have hs : (√(p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hp)).ne'
  unfold jcoef aw
  by_cases hN : N ≤ p
  · simp only [hN, ↓reduceIte, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), zpow_add₀ hs]
    ring
  · simp only [hN, ↓reduceIte, padv_eq_zero_iff]
    split_ifs <;> simp

theorem jcoef_diag (N : ℕ) (β : ℕ → Fin n → ℂ) {p : ℕ} (hp : p ≠ 0) (l : Fin n → ℕ) :
    jcoef 0 N β β p l = ((aw N β p l ^ 2 : ℝ) : ℂ) := by
  have hs : (√(p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hp)).ne'
  have hpl : padv (n := n + 0) l = l := padv_self l
  unfold jcoef aw
  by_cases hN : N ≤ p
  · simp only [hN, ↓reduceIte, hpl]
    rw [mul_comm (sph p (β p) l), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      zpow_add₀ (by exact_mod_cast hs)]
    push_cast
    ring
  · simp only [hN, ↓reduceIte]
    split_ifs <;> simp

theorem eulerCoef_diag (N : ℕ) (β : ℕ → Fin n → ℂ) (t : Fin n → ℕ) :
    eulerCoef (jcoef 0 N β β) t =
      ((∏ p ∈ (∏ i, t i).primeFactors, aw N β p (fun i => (t i).factorization p) ^ 2 : ℝ) : ℂ) := by
  unfold eulerCoef
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun p hp => jcoef_diag N β (Nat.prime_of_mem_primeFactors hp).ne_zero _

theorem norm_eulerCoef_le (k N : ℕ) (β : ℕ → Fin (m + k) → ℂ) (γ : ℕ → Fin m → ℂ)
    (t : Fin m → ℕ) :
    ‖eulerCoef (jcoef k N β γ) t‖ ≤
      ((eulerCoef (jcoef 0 N β β) (pad1 k t)).re + (eulerCoef (jcoef 0 N γ γ) t).re) / 2 := by
  set P := (∏ i, t i).primeFactors
  set A := ∏ p ∈ P, aw N β p (padv (n := m + k) fun i => (t i).factorization p)
  set B := ∏ p ∈ P, aw N γ p (fun i => (t i).factorization p)
  have h1 : ‖eulerCoef (jcoef k N β γ) t‖ = A * B := by
    unfold eulerCoef
    rw [norm_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp =>
      norm_jcoef k N β γ (Nat.prime_of_mem_primeFactors hp).ne_zero _
  have h2 : (eulerCoef (jcoef 0 N β β) (pad1 k t)).re = A ^ 2 := by
    rw [eulerCoef_diag, Complex.ofReal_re]
    erw [prod_pad1]
    rw [← prod_pow]
    refine prod_congr rfl fun p _ => ?_
    erw [factorization_pad1]
  have h3 : (eulerCoef (jcoef 0 N γ γ) t).re = B ^ 2 := by
    rw [eulerCoef_diag, Complex.ofReal_re, ← prod_pow]
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (A - B)]

end Selberg.Automorphic.RS
