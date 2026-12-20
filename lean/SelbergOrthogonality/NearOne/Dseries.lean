module

public import SelbergOrthogonality.NearOne.LocalAlg
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.LSeries.Convergence

@[expose] public section

noncomputable section

open Real Finset PowerSeries

namespace Selberg.NearOne

theorem tsum_mult_le {g : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ g n) (hz : g 0 = 0) (h₁ : g 1 = 1)
    (hm : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n)
    (hs : ∀ p : ℕ, p.Prime → Summable (fun j : ℕ => g (p ^ j)))
    {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 < κ)
    (hb : ∀ p : ℕ, p.Prime → ∑' j : ℕ, g (p ^ (j + 1)) ≤ D * (p : ℝ) ^ (-(1 + κ))) :
    Summable g ∧ ∑' n, g n ≤ exp (D * ∑' n : ℕ, (n : ℝ) ^ (-(1 + κ))) := by
  have hr : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + κ))) :=
    summable_nat_rpow.mpr (by linarith)
  have key : ∀ N, ∑ i ∈ range N, g i ≤ exp (D * ∑' n : ℕ, (n : ℝ) ^ (-(1 + κ))) := by
    intro N
    obtain ⟨hS₁, hS₂⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum h₁ hm
      (fun hp => (hs _ hp).congr fun j => (Real.norm_of_nonneg (h₀ _)).symm) N
    have hS : Summable ((N.smoothNumbers).indicator g) :=
      summable_subtype_iff_indicator.mp hS₁.of_norm
    calc ∑ i ∈ range N, g i = ∑ i ∈ range N, (N.smoothNumbers).indicator g i := by
          refine sum_congr rfl fun i hi => ?_
          rcases Nat.eq_zero_or_pos i with rfl | hi₀
          · simp [Set.indicator_apply, hz]
          · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hi₀ (mem_range.mp hi))]
      _ ≤ ∑' i, (N.smoothNumbers).indicator g i :=
          hS.sum_le_tsum _ (fun i _ => by
            rw [Set.indicator_apply]
            split_ifs
            exacts [h₀ i, le_rfl])
      _ = ∏ p ∈ N.primesBelow, ∑' j, g (p ^ j) := by
          rw [← _root_.tsum_subtype, hS₂.tsum_eq]
      _ ≤ ∏ p ∈ N.primesBelow, exp (D * (p : ℝ) ^ (-(1 + κ))) := by
          apply prod_le_prod₀ (fun p _ => tsum_nonneg fun j => h₀ _)
          intro p hp
          have hp' := (Nat.mem_primesBelow.mp hp).2
          rw [(hs p hp').tsum_eq_zero_add, pow_zero, h₁, add_comm]
          exact (add_le_add_left (hb p hp') 1).trans (add_one_le_exp _)
      _ = exp (D * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (-(1 + κ))) := by
          rw [mul_sum, exp_sum]
      _ ≤ _ := by
          gcongr
          exact hr.sum_le_tsum _ (fun n _ => by positivity)
  have hsum : Summable g := summable_of_sum_range_le h₀ key
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le key⟩

def qr : ℝ := (2 : ℝ) ^ (-(5 / 8 : ℝ))

theorem qr_pos : 0 < qr := by unfold qr; positivity

theorem qr_lt_one : qr < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem summable_shift_geom (a m : ℕ) :
    Summable fun j : ℕ => ((j : ℝ) + m) ^ a * qr ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one a
    (show ‖qr‖ < 1 by rw [Real.norm_of_nonneg qr_pos.le]; exact qr_lt_one)
  have h2 := (summable_nat_add_iff m).2 h
  refine (h2.mul_left (qr⁻¹ ^ m)).congr fun j => ?_
  simp only [Nat.cast_add]
  have hq : qr⁻¹ ^ m * qr ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ qr_pos.ne', one_pow]
  rw [pow_add]
  linear_combination ((j : ℝ) + m) ^ a * qr ^ j * hq

def Smaj (a : ℕ) : ℝ := ∑' j : ℕ, ((j : ℝ) + 3) ^ a * qr ^ j

def Tmaj (a : ℕ) : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ a * qr ^ j

theorem prime_rpow_le {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 5 / 8 ≤ σ) (j : ℕ) :
    ((p : ℝ) ^ (-σ)) ^ j ≤ qr ^ j := by
  refine pow_le_pow_left₀ (by positivity) ?_ j
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(5 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (2 : ℝ) ^ (-(5 / 8 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by norm_num)

theorem eulerCoeff_weighted_bound (a ℓ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P : ℕ → PowerSeries ℂ,
      (∀ p : ℕ, p.Prime → constantCoeff (P p) = 1) → (∀ p : ℕ, p.Prime → Maj (P p) a) →
      (∀ p : ℕ, p.Prime → p ≠ ℓ → coeff 1 (P p) = 0) → ∀ σ : ℝ, 5 / 8 ≤ σ →
      Summable (fun n : ℕ => ‖eulerCoeff P n‖ * (n : ℝ) ^ (-σ)) ∧
        ∑' n : ℕ, ‖eulerCoeff P n‖ * (n : ℝ) ^ (-σ) ≤ M := by
  set D := max (Smaj a) (Tmaj a * (ℓ : ℝ) ^ (1 + 1 / 4 : ℝ))
  have hS0 : 0 ≤ Smaj a := tsum_nonneg fun j => by have := qr_pos; positivity
  have hD : 0 ≤ D := le_max_of_le_left hS0
  refine ⟨exp (D * ∑' n : ℕ, (n : ℝ) ^ (-(1 + 1 / 4 : ℝ))), (exp_pos _).le,
    fun P h1 hmaj hlin σ hσ => ?_⟩
  set g : ℕ → ℝ := fun n => ‖eulerCoeff P n‖ * (n : ℝ) ^ (-σ)
  have hσ0 : 0 < σ := by linarith
  have hgp : ∀ p : ℕ, p.Prime → ∀ j : ℕ, g (p ^ j) = ‖coeff j (P p)‖ * ((p : ℝ) ^ (-σ)) ^ j := by
    intro p hp j
    simp only [g]
    rw [Boundary.eulerCoeff_prime_pow P hp (h1 p hp) j, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm (j : ℝ)]
  have hgle : ∀ p : ℕ, p.Prime → ∀ j : ℕ, g (p ^ j) ≤ ((j : ℝ) + 1) ^ a * qr ^ j := by
    intro p hp j
    rw [hgp p hp j]
    exact mul_le_mul (hmaj p hp j) (prime_rpow_le hp hσ j) (by positivity) (by positivity)
  have h₀ : ∀ n, 0 ≤ g n := fun n => by positivity
  have hs : ∀ p : ℕ, p.Prime → Summable (fun j : ℕ => g (p ^ j)) := by
    intro p hp
    refine Summable.of_nonneg_of_le (fun j => h₀ _) (hgle p hp) ?_
    simpa using summable_shift_geom a 1
  have hm : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := by
    intro m n hmn
    simp only [g]
    rw [(Boundary.eulerCoeff_isMultiplicative P).map_mul_of_coprime hmn, norm_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hz : g 0 = 0 := by simp [g]
  have h₁' : g 1 = 1 := by simp [g, Boundary.eulerCoeff_one_apply]
  refine tsum_mult_le h₀ hz h₁' hm hs hD (by norm_num : (0 : ℝ) < 1 / 4) fun p hp => ?_
  have hsum1 : Summable fun j : ℕ => g (p ^ (j + 1)) := (summable_nat_add_iff 1).2 (hs p hp)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hpl : p = ℓ
  · subst hpl
    have hT : ∑' j : ℕ, g (p ^ (j + 1)) ≤ Tmaj a := by
      refine hsum1.tsum_le_tsum (fun j => ?_) (summable_shift_geom a 2)
      refine (hgle p hp (j + 1)).trans ?_
      push_cast
      rw [pow_succ]
      have : ((j : ℝ) + 1 + 1) = (j : ℝ) + 2 := by ring
      rw [this]
      have hq := qr_lt_one
      have hq0 := qr_pos
      have : ((j : ℝ) + 2) ^ a * qr ^ j * qr ≤ ((j : ℝ) + 2) ^ a * qr ^ j :=
        mul_le_of_le_one_right (by positivity) hq.le
      linarith
    calc ∑' j : ℕ, g (p ^ (j + 1)) ≤ Tmaj a := hT
      _ = Tmaj a * (p : ℝ) ^ (1 + 1 / 4 : ℝ) * (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ D * (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hsum2 : Summable fun j : ℕ => g (p ^ (j + 2)) := (summable_nat_add_iff 2).2 (hs p hp)
    rw [hsum1.tsum_eq_zero_add]
    have hg1 : g (p ^ (0 + 1)) = 0 := by
      rw [zero_add, hgp p hp 1, hlin p hp hpl, norm_zero, zero_mul]
    rw [hg1, zero_add]
    have hpσ : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(5 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hp2σ : ((p : ℝ) ^ (-σ)) ^ 2 ≤ (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) := by
      calc ((p : ℝ) ^ (-σ)) ^ 2 ≤ ((p : ℝ) ^ (-(5 / 8 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hpσ 2
        _ = (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
    calc ∑' j : ℕ, g (p ^ (j + 1 + 1)) ≤ ∑' j : ℕ, ((j : ℝ) + 3) ^ a * qr ^ j *
          (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) := by
          refine hsum2.tsum_le_tsum (fun j => ?_) ((summable_shift_geom a 3).mul_right _)
          rw [hgp p hp (j + 2)]
          have hc := hmaj p hp (j + 2)
          push_cast at hc
          have e1 : ((p : ℝ) ^ (-σ)) ^ (j + 2) = ((p : ℝ) ^ (-σ)) ^ j * ((p : ℝ) ^ (-σ)) ^ 2 :=
            pow_add _ _ _
          have e2 : (j : ℝ) + 2 + 1 = (j : ℝ) + 3 := by ring
          rw [e2] at hc
          rw [e1]
          have h3 := prime_rpow_le hp hσ j
          calc ‖coeff (j + 2) (P p)‖ * (((p : ℝ) ^ (-σ)) ^ j * ((p : ℝ) ^ (-σ)) ^ 2)
              ≤ ((j : ℝ) + 3) ^ a * (qr ^ j * (p : ℝ) ^ (-(1 + 1 / 4 : ℝ))) :=
                mul_le_mul hc (mul_le_mul h3 hp2σ (by positivity) (by have := qr_pos; positivity))
                  (by positivity) (by positivity)
            _ = _ := by ring
      _ = Smaj a * (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) := by rw [tsum_mul_right]; rfl
      _ ≤ D * (p : ℝ) ^ (-(1 + 1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Selberg.NearOne
