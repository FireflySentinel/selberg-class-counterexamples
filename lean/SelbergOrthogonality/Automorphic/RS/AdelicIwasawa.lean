module

public import SelbergOrthogonality.Automorphic.RS.Hermite
public import SelbergOrthogonality.Automorphic.RS.EulerWhit

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Local Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem diag_mul_upper {p : ℕ} [Fact p.Prime] {A B : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k i h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem upper_mul_upper {p : ℕ} [Fact p.Prime] {A B : Matrix (Fin n) (Fin n) ℚ_[p]}
    (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0) :
    ∀ i j, j < i → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with h | h
  · rw [hA i k h, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij h), mul_zero]

theorem unip_inv {p : ℕ} [Fact p.Prime] {u : GL (Fin n) ℚ_[p]}
    (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[p])) :
    Unip ((u⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  have hinv : ((u⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]).IsUpperTriangular := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular (fun i j h => hu.2 i j h)
  refine ⟨fun i => ?_, fun i j h => hinv h⟩
  have h := diag_mul_upper (fun i j h => hu.2 i j h) (fun i j h => hinv h) i
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq, hu.1, one_mul] at h
  exact h.symm

theorem coe_pD_apply {p : ℕ} [Fact p.Prime] (μ : Fin n → ℤ) (i j : Fin n) :
    ((pD μ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i j =
      if i = j then (p : ℚ_[p]) ^ μ i else 0 := by
  rw [coe_pD, diagonal_apply]

theorem iwasawa_unique {p : ℕ} [Fact p.Prime] {u u' k k' : GL (Fin n) ℚ_[p]} {μ μ' : Fin n → ℤ}
    (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[p])) (hu' : Unip (u' : Matrix (Fin n) (Fin n) ℚ_[p]))
    (hk : k ∈ congr (p := p) n 0) (hk' : k' ∈ congr (p := p) n 0)
    (h : u * pD μ * k = u' * pD μ' * k') : μ = μ' := by
  set b : GL (Fin n) ℚ_[p] := (pD μ')⁻¹ * (u'⁻¹ * u) * pD μ
  have hb : b = k' * k⁻¹ := by
    have e : b = (pD μ')⁻¹ * u'⁻¹ * (u * pD μ * k) * k⁻¹ := by
      simp only [b]
      group
    rw [e, h]
    group
  have hbK : b ∈ congr (p := p) n 0 := hb ▸ mul_mem hk' (inv_mem hk)
  have hw : Unip (((u'⁻¹ * u : GL (Fin n) ℚ_[p])) : Matrix (Fin n) (Fin n) ℚ_[p]) := by
    have h1 := unip_inv hu'
    rw [Units.val_mul]
    exact ⟨fun i => by rw [diag_mul_upper h1.2 hu.2, h1.1, hu.1, one_mul], upper_mul_upper h1.2 hu.2⟩
  have hpinv : ∀ i j, j < i →
      (((pD μ')⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i j = 0 := by
    intro i j hij
    rw [coe_pD_inv, diagonal_apply, ite_eq_right (ne_of_gt hij)]
  have hpD : ∀ i j, j < i → ((pD μ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i j = 0 :=
    fun i j hij => by rw [coe_pD_apply, ite_eq_right (ne_of_gt hij)]
  have hup1 := upper_mul_upper hpinv hw.2
  have eb : (b : Matrix (Fin n) (Fin n) ℚ_[p]) =
      (((pD μ')⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) *
        ((u'⁻¹ * u : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) *
        ((pD μ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) := by
    simp only [b]
    rw [Units.val_mul, Units.val_mul]
  have hbii : ∀ i, (b : Matrix (Fin n) (Fin n) ℚ_[p]) i i = (p : ℚ_[p]) ^ (μ i - μ' i) := by
    intro i
    rw [eb, diag_mul_upper hup1 hpD, diag_mul_upper hpinv hw.2, hw.1, mul_one, coe_pD_inv,
      diagonal_apply_eq, coe_pD_apply, ite_eq_left rfl, zpow_sub₀ (p_ne_zero' (p := p)), div_eq_mul_inv,
      mul_comm, _root_.zpow_neg]
  have hbU : ∀ i j, j < i → (b : Matrix (Fin n) (Fin n) ℚ_[p]) i j = 0 := by
    rw [eb]
    exact upper_mul_upper hup1 hpD
  have hdet := norm_det_K hbK
  rw [det_of_isUpperTriangular (fun i j h => hbU i j h)] at hdet
  have hle : ∀ i, ‖(b : Matrix (Fin n) (Fin n) ℚ_[p]) i i‖ ≤ 1 := fun i => hbK.1.integral i i
  have hle' : ∀ i, ‖((b⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i i‖ ≤ 1 :=
    fun i => hbK.2.integral i i
  have hinvii : ∀ i, ((b⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) i i =
      (p : ℚ_[p]) ^ (μ' i - μ i) := by
    intro i
    have hbinv : ((b⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]).IsUpperTriangular := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular (fun i j h => hbU i j h)
    have e := diag_mul_upper hbU (fun i j h => hbinv h) i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq, hbii] at e
    rw [← neg_sub (μ i) (μ' i), _root_.zpow_neg]
    exact eq_inv_of_mul_eq_one_right e.symm
  funext i
  have h1 := hle i
  have h2 := hle' i
  rw [hbii, norm_zpow, Padic.norm_p] at h1
  rw [hinvii, norm_zpow, Padic.norm_p] at h2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [_root_.inv_zpow'] at h1 h2
  have a1 : 0 ≤ μ i - μ' i := by
    by_contra hc
    push Not at hc
    have : (1 : ℝ) < (p : ℝ) ^ (-(μ i - μ' i)) := one_lt_zpow₀ hp1 (by omega)
    linarith
  have a2 : 0 ≤ μ' i - μ i := by
    by_contra hc
    push Not at hc
    have : (1 : ℝ) < (p : ℝ) ^ (-(μ' i - μ i)) := one_lt_zpow₀ hp1 (by omega)
    linarith
  omega

end Selberg.Automorphic.RS
