module

public import SelbergOrthogonality.DegreeOne.DegOneB

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.DegreeOne

def kA (A₁ A₂ : Archimedean) (δ : ℝ) : Fin (A₁.r + A₂.r + 1) → ℝ :=
  Fin.cons (-δ) (Fin.append (fun i => (A₁.shift i).re - A₁.weight i * δ)
    (fun j => (A₂.shift j).re - A₂.weight j * δ))

def kL (A₁ A₂ : Archimedean) : Fin (A₁.r + A₂.r + 1) → ℝ :=
  Fin.cons 1 (Fin.append A₁.weight A₂.weight)

def kE (A₁ A₂ : Archimedean) : Fin (A₁.r + A₂.r + 1) → ℤ :=
  Fin.cons 1 (Fin.append (fun _ => -1) (fun _ => 1))

def kB (A₁ A₂ : Archimedean) (δ : ℝ) : Fin (A₁.r + A₂.r) → ℝ :=
  Fin.append (fun i => A₁.weight i * (1 + δ) + (A₁.shift i).re)
    (fun j => A₂.weight j * (1 + δ) + (A₂.shift j).re)

def kN (A₁ A₂ : Archimedean) : Fin (A₁.r + A₂.r) → ℝ := Fin.append A₁.weight A₂.weight

def kF (A₁ A₂ : Archimedean) : Fin (A₁.r + A₂.r) → ℤ := Fin.append (fun _ => 1) (fun _ => -1)

theorem Rb_prod_eq (A : Archimedean) (hreal : ∀ j, (A.shift j).im = 0) (δ t : ℝ) :
    ∏ j, (Complex.Gamma (A.weight j * (1 - line (-δ) t) + conj (A.shift j)) *
      (Complex.Gamma (A.weight j * line (-δ) t + A.shift j))⁻¹) =
      (∏ j : Fin A.r, (Complex.Gamma (((A.shift j).re - A.weight j * δ : ℝ) +
        (A.weight j : ℂ) * t * I))⁻¹) *
      ∏ j : Fin A.r, (starRingEnd ℂ) (Complex.Gamma
        (((A.weight j * (1 + δ) + (A.shift j).re : ℝ) : ℂ) + (A.weight j : ℂ) * t * I)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm, ← Complex.Gamma_conj, shift_real hreal j, Complex.ofReal_re]
  congr 2
  · simp only [line]
    push_cast
    ring_nf
  · simp only [line, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

theorem Wratio_eq (A₁ A₂ : Archimedean) (h₁ : ∀ j, (A₁.shift j).im = 0)
    (h₂ : ∀ j, (A₂.shift j).im = 0) (κ₀ : ℂ) (δ t : ℝ) :
    κ₀ * Rb A₁ (line (-δ) t) * (Rb A₂ (line (-δ) t))⁻¹ * Complex.Gamma (line (-δ) t) =
      (κ₀ * ((A₁.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ) * ((A₂.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ))⁻¹)) *
        cexp (((-2 * (Real.log A₁.Q - Real.log A₂.Q) : ℝ) : ℂ) * t * I) *
        (∏ k, Complex.Gamma ((kA A₁ A₂ δ k : ℂ) + (kL A₁ A₂ k : ℂ) * t * I) ^ (kE A₁ A₂ k)) *
        ∏ l, (starRingEnd ℂ) (Complex.Gamma ((kB A₁ A₂ δ l : ℂ) + (kN A₁ A₂ l : ℂ) * t * I)) ^
          (kF A₁ A₂ l) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [kA, kL, kE, kB, kN, kF, Fin.cons_zero, Fin.cons_succ, Fin.append_left,
    Fin.append_right, zpow_one, zpow_neg]
  unfold Rb
  rw [cpow_line A₁.Q A₁.hQ δ t, cpow_line A₂.Q A₂.hQ δ t, Rb_prod_eq A₁ h₁, Rb_prod_eq A₂ h₂]
  have hE : cexp (((-2 * (Real.log A₁.Q - Real.log A₂.Q) : ℝ) : ℂ) * t * I) =
      cexp (((-2 * Real.log A₁.Q : ℝ) : ℂ) * t * I) *
        (cexp (((-2 * Real.log A₂.Q : ℝ) : ℂ) * t * I))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hl : (((-δ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * t * I) = line (-δ) t := by
    simp only [line]
    push_cast
    ring
  rw [hE, hl]
  simp only [Finset.prod_inv_distrib, mul_inv, inv_inv]
  ring

theorem Rb_ne_zero (A : Archimedean) (hreal : ∀ j, (A.shift j).im = 0) {u : ℂ} (hu : u.re < 1)
    (hi : u.im ≠ 0) : Rb A u ≠ 0 := by
  unfold Rb
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
    (Complex.Gamma_ne_zero_of_re_pos (re_pos_right A j hu)) (inv_ne_zero ?_))
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr A.hQ.ne')]
    exact Complex.exp_ne_zero _
  · refine Complex.Gamma_ne_zero fun m hm => hi ?_
    have := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, hreal j, Complex.neg_im, Complex.natCast_im, neg_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (A.hw j).ne'
    · exact h

theorem kern_ratio (A₁ A₂ : Archimedean) (h₁ : ∀ j, (A₁.shift j).im = 0)
    (h₂ : ∀ j, (A₂.shift j).im = 0) (hdeg : A₁.degree - A₂.degree = 1) {κ₀ : ℂ} (hκ₀ : κ₀ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℂ) (β t₀ C : ℝ), K ≠ 0 ∧ Kern (fun t => κ₀ * Rb A₁ (line (-δ) t) *
      (Rb A₂ (line (-δ) t))⁻¹ * Complex.Gamma (line (-δ) t)) K β t₀ C := by
  have hsum : ∑ i, A₁.weight i - ∑ j, A₂.weight j = 1 / 2 := by
    unfold Archimedean.degree at hdeg
    linarith
  have hcp : ∀ (Q : ℝ), 0 < Q → (Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ) ≠ 0 := fun Q hQ => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hQ.ne')]
    exact Complex.exp_ne_zero _
  have hκ : κ₀ * ((A₁.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ) *
      ((A₂.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ))⁻¹) ≠ 0 :=
    mul_ne_zero hκ₀ (mul_ne_zero (hcp _ A₁.hQ) (inv_ne_zero (hcp _ A₂.hQ)))
  have hWc : ContinuousOn (fun t : ℝ => κ₀ * Rb A₁ (line (-δ) t) *
      (Rb A₂ (line (-δ) t))⁻¹ * Complex.Gamma (line (-δ) t)) (Ici 1) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    have hre : (line (-δ) t).re < 1 := by simp; linarith
    have him : (line (-δ) t).im ≠ 0 := by simp; linarith
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_) ?_
    · exact ((diffAt_Rb A₁ hre).continuousAt).comp (continuous_line _).continuousAt
    · exact (((diffAt_Rb A₂ hre).continuousAt).comp (continuous_line _).continuousAt).inv₀
        (Rb_ne_zero A₂ h₂ hre him)
    · refine ((Complex.differentiableAt_Gamma _ fun k hk => ?_).continuousAt).comp
        (continuous_line _).continuousAt
      have := congrArg Complex.im hk
      simp at this
      linarith
  have hlam : ∀ k, 0 < kL A₁ A₂ k := fun k => Fin.cases (by simp [kL])
    (fun j => by
      simp only [kL, Fin.cons_succ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using A₁.hw i
      · simpa using A₂.hw i) k
  have hnu : ∀ l, 0 < kN A₁ A₂ l := fun l => Fin.addCases (fun i => by simpa [kN] using A₁.hw i)
    (fun i => by simpa [kN] using A₂.hw i) l
  exact kern_of_gammas _ hκ (-2 * (Real.log A₁.Q - Real.log A₂.Q)) (kA A₁ A₂ δ) (kL A₁ A₂)
    (kE A₁ A₂) hlam (kB A₁ A₂ δ) (kN A₁ A₂) (kF A₁ A₂) hnu
    (by
      simp only [kL, kE, kN, kF, Fin.sum_univ_succ, Fin.sum_univ_add, Fin.cons_zero,
        Fin.cons_succ, Fin.append_left, Fin.append_right]
      push_cast
      simp only [neg_one_mul, one_mul, Finset.sum_neg_distrib]
      linarith)
    (by
      simp only [kL, kE, kN, kF, Fin.sum_univ_succ, Fin.sum_univ_add, Fin.cons_zero,
        Fin.cons_succ, Fin.append_left, Fin.append_right]
      push_cast
      simp only [neg_one_mul, one_mul, Finset.sum_neg_distrib]
      ring)
    (by
      simp only [kA, kE, kB, kF, Fin.sum_univ_succ, Fin.sum_univ_add, Fin.cons_zero,
        Fin.cons_succ, Fin.append_left, Fin.append_right]
      push_cast
      have k1 : ∑ i, -1 * ((A₁.shift i).re - A₁.weight i * δ - 1 / 2) +
          ∑ i, 1 * (A₁.weight i * (1 + δ) + (A₁.shift i).re - 1 / 2) =
          (1 + 2 * δ) * ∑ i, A₁.weight i := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have k2 : ∑ i, 1 * ((A₂.shift i).re - A₂.weight i * δ - 1 / 2) +
          ∑ i, -1 * (A₂.weight i * (1 + δ) + (A₂.shift i).re - 1 / 2) =
          -((1 + 2 * δ) * ∑ i, A₂.weight i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have k3 : (1 + 2 * δ) * ∑ i, A₁.weight i - (1 + 2 * δ) * ∑ i, A₂.weight i =
          (1 + 2 * δ) * (1 / 2) := by rw [← hsum]; ring
      linarith)
    (W := fun t : ℝ => κ₀ * Rb A₁ (line (-δ) t) * (Rb A₂ (line (-δ) t))⁻¹ *
      Complex.Gamma (line (-δ) t)) (t₁ := 1) (fun t _ => Wratio_eq A₁ A₂ h₁ h₂ κ₀ δ t) hWc

end Selberg.DegreeOne
