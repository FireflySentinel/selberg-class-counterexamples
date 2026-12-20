module

public import SelbergOrthogonality.NearOne.StartBound
public import SelbergOrthogonality.Positive.Loc

@[expose] public section

noncomputable section

open Finset PowerSeries Real

namespace Selberg.NearOne

theorem inv_coeff_le {P : PowerSeries ℂ} (h0 : constantCoeff P = 1) {a R : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1) (hR : 0 ≤ R) (hP : ∀ k, 1 ≤ k → ‖coeff k P‖ ≤ a * R ^ k) :
    ∀ k, 1 ≤ k → ‖coeff k P⁻¹‖ ≤ a * (2 * R) ^ k := by
  have hmul : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P (by rw [h0]; exact one_ne_zero)
  have hQ0 : coeff 0 P⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, h0, inv_one]
  have hrec : ∀ k, 1 ≤ k →
      coeff k P⁻¹ = -∑ i ∈ range k, coeff (i + 1) P * coeff (k - (i + 1)) P⁻¹ := by
    intro k hk
    have hc := congrArg (coeff k) hmul
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', coeff_one,
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hc
    simp only [coeff_zero_eq_constantCoeff_apply, h0, one_mul, Nat.sub_zero] at hc
    linear_combination hc
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hb : ∀ j < k, ‖coeff j P⁻¹‖ ≤ (2 * R) ^ j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hQ0, norm_one, pow_zero]
      · exact (ih j hj hj0).trans (mul_le_of_le_one_left (by positivity) ha)
    have hgeo : ∑ i ∈ range k, (2 : ℝ) ^ (k - 1 - i) ≤ 2 ^ k := by
      have := Finset.sum_range_reflect (fun j => (2 : ℝ) ^ j) k
      rw [this, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    rw [hrec k hk, norm_neg]
    calc ‖∑ i ∈ range k, coeff (i + 1) P * coeff (k - (i + 1)) P⁻¹‖
        ≤ ∑ i ∈ range k, a * R ^ (i + 1) * (2 * R) ^ (k - (i + 1)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          have hi' := mem_range.mp hi
          rw [norm_mul]
          exact mul_le_mul (hP (i + 1) (by omega)) (hb _ (by omega)) (norm_nonneg _)
            (by positivity)
      _ = a * R ^ k * ∑ i ∈ range k, (2 : ℝ) ^ (k - 1 - i) := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range.mp hi
          rw [mul_pow, show k - (i + 1) = k - 1 - i by omega]
          have e : R ^ k = R ^ (i + 1) * R ^ (k - 1 - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [e]
          ring
      _ ≤ a * R ^ k * 2 ^ k := mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = a * (2 * R) ^ k := by rw [mul_pow]; ring

theorem summable_maj {P : ℕ → PowerSeries ℂ} (h1 : ∀ p : ℕ, p.Prime → constantCoeff (P p) = 1)
    {a : ℕ → ℝ} {R K θ σ : ℝ} (ha0 : ∀ p, 0 ≤ a p) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hκ : 1 < θ + σ) (hP : ∀ p : ℕ, p.Prime → ∀ k, 1 ≤ k → ‖coeff k (P p)‖ ≤ a p * R ^ k)
    (ha : ∀ p : ℕ, p.Prime → a p ≤ K * (p : ℝ) ^ (-θ))
    (hq : ∀ p : ℕ, p.Prime → a p ≠ 0 → R * (p : ℝ) ^ (-σ) ≤ 1 / 2) :
    Summable (fun n : ℕ => ‖eulerCoeff P n‖ * (n : ℝ) ^ (-σ)) := by
  set g : ℕ → ℝ := fun n => ‖eulerCoeff P n‖ * (n : ℝ) ^ (-σ)
  have hgp : ∀ p : ℕ, p.Prime → ∀ j : ℕ, g (p ^ j) = ‖coeff j (P p)‖ * ((p : ℝ) ^ (-σ)) ^ j := by
    intro p hp j
    simp only [g]
    rw [Boundary.eulerCoeff_prime_pow P hp (h1 p hp) j, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm (j : ℝ)]
  have h₀ : ∀ n, 0 ≤ g n := fun n => by positivity
  have hgle : ∀ p : ℕ, p.Prime → ∀ j, 1 ≤ j → g (p ^ j) ≤ a p * (R * (p : ℝ) ^ (-σ)) ^ j := by
    intro p hp j hj
    rw [hgp p hp j, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hP p hp j hj) (by positivity)
  have hm : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := by
    intro m n hmn
    simp only [g]
    rw [(Boundary.eulerCoeff_isMultiplicative P).map_mul_of_coprime hmn, norm_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hz : g 0 = 0 := by simp [g]
  have h₁' : g 1 = 1 := by simp [g, Boundary.eulerCoeff_one_apply]
  have hloc : ∀ p : ℕ, p.Prime → Summable (fun j => g (p ^ (j + 1))) ∧
      ∑' j, g (p ^ (j + 1)) ≤ 2 * K * R * (p : ℝ) ^ (-(1 + (θ + σ - 1))) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    by_cases hap : a p = 0
    · have hz' : ∀ j, g (p ^ (j + 1)) = 0 := fun j =>
        le_antisymm (by simpa [hap] using hgle p hp (j + 1) (by omega)) (h₀ _)
      simp only [hz', tsum_zero]
      exact ⟨summable_zero, by positivity⟩
    · set q := R * (p : ℝ) ^ (-σ) with hqdef
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 / 2 := hq p hp hap
      have hgeo : Summable (fun j : ℕ => a p * q ^ (j + 1)) :=
        ((summable_geometric_of_lt_one hq0 (by linarith)).mul_left (a p * q)).congr
          fun j => by ring
      have hs1 : Summable (fun j => g (p ^ (j + 1))) :=
        Summable.of_nonneg_of_le (fun j => h₀ _) (fun j => hgle p hp (j + 1) (by omega)) hgeo
      have h2 : (1 - q)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      refine ⟨hs1, ?_⟩
      calc ∑' j, g (p ^ (j + 1)) ≤ ∑' j, a p * q ^ (j + 1) :=
            hs1.tsum_le_tsum (fun j => hgle p hp (j + 1) (by omega)) hgeo
        _ = a p * q * (1 - q)⁻¹ := by
            rw [show (fun j : ℕ => a p * q ^ (j + 1)) = fun j => a p * q * q ^ j from
              funext fun j => by ring, tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
        _ ≤ a p * q * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (ha0 p) hq0)
        _ ≤ K * (p : ℝ) ^ (-θ) * q * 2 := by
            have := ha p hp
            gcongr
        _ = 2 * K * R * (p : ℝ) ^ (-(1 + (θ + σ - 1))) := by
            rw [hqdef, show -(1 + (θ + σ - 1)) = -θ + -σ by ring, Real.rpow_add hp0]
            ring
  have hs : ∀ p : ℕ, p.Prime → Summable (fun j => g (p ^ j)) := fun p hp =>
    (summable_nat_add_iff 1).1 (hloc p hp).1
  exact (tsum_mult_le h₀ hz h₁' hm hs (by positivity : (0 : ℝ) ≤ 2 * K * R)
    (by linarith : (0 : ℝ) < θ + σ - 1) fun p hp => (hloc p hp).2).1

theorem Bu_props {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ}
    (H : Positive.LocFam W rad CW) {L : ℝ} {u : ℕ → Fin Positive.JJ → ℝ} {K θ σ : ℝ}
    (hK : 0 ≤ K) (hκ : 1 < θ + σ)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → |Positive.cu L u p| ≤ rad p ∧
      |Positive.cu L u p| ≤ K * (p : ℝ) ^ (-θ) ∧ |Positive.cu L u p| ≤ 1)
    (hL : ∀ p : ℕ, p.Prime → L ≤ p → 4 * max 1 CW * (p : ℝ) ^ (-σ) ≤ 1) :
    (∀ s : ℂ, σ ≤ s.re → LSeriesSummable (Positive.Bu W L u) s) ∧
      (∀ s : ℂ, σ < s.re → DifferentiableAt ℂ (LSeries (Positive.Bu W L u)) s) ∧
      (∀ s : ℂ, σ ≤ s.re → LSeries (Positive.Bu W L u) s ≠ 0) := by
  set R : ℝ := max 1 CW with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  set a : ℕ → ℝ := fun p => if (p : ℝ) < L then 0 else |Positive.cu L u p| with hadef
  have ha0 : ∀ p, 0 ≤ a p := fun p => by
    simp only [hadef]
    split_ifs <;> positivity
  have ha1 : ∀ p : ℕ, p.Prime → a p ≤ 1 := fun p hp => by
    simp only [hadef]
    split_ifs with h
    · norm_num
    · exact (hc p hp (not_lt.mp h)).2.2
  have haK : ∀ p : ℕ, p.Prime → a p ≤ K * (p : ℝ) ^ (-θ) := fun p hp => by
    simp only [hadef]
    split_ifs with h
    · positivity
    · exact (hc p hp (not_lt.mp h)).2.1
  have haL : ∀ p : ℕ, p.Prime → a p ≠ 0 → L ≤ p := fun p hp h => by
    by_contra h'
    exact h (by simp only [hadef, not_le.mp h', ↓reduceIte])
  have hc0 : ∀ p : ℕ, constantCoeff (Positive.Bfac W L u p) = 1 := fun p => by
    unfold Positive.Bfac
    split_ifs
    · exact map_one _
    · exact H.c0 p _
  have hPb : ∀ p : ℕ, p.Prime → ∀ k, 1 ≤ k →
      ‖coeff k (Positive.Bfac W L u p)‖ ≤ a p * R ^ k := by
    intro p hp k hk
    unfold Positive.Bfac
    split_ifs with hpL
    · rw [coeff_one]
      simp only [show k ≠ 0 by omega, ↓reduceIte, norm_zero]
      exact mul_nonneg (ha0 p) (by positivity)
    · have hLp : L ≤ p := not_lt.mp hpL
      have hap : a p = |Positive.cu L u p| := by simp only [hadef, hpL, ↓reduceIte]
      rw [hap]
      obtain ⟨hcr, -, -⟩ := hc p hp hLp
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [H.c1 p _ hcr, Complex.norm_real, Real.norm_eq_abs, pow_one]
        exact le_mul_of_one_le_right (abs_nonneg _) hR1
      · have h := H.lip p (Positive.cu L u p) 0 k hcr (by rw [abs_zero]; exact H.rad0 p) hk2
        rw [H.zero p k hk2, sub_zero, sub_zero] at h
        refine h.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.cw (le_max_right _ _) k)
          (abs_nonneg _)
  have hIb : ∀ p : ℕ, p.Prime → ∀ k, 1 ≤ k →
      ‖coeff k (Positive.Bfac W L u p)⁻¹‖ ≤ a p * (2 * R) ^ k := fun p hp =>
    inv_coeff_le (hc0 p) (ha0 p) (ha1 p hp) hR0 (hPb p hp)
  have hq : ∀ p : ℕ, p.Prime → a p ≠ 0 → (2 * R) * (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro p hp h
    have := hL p hp (haL p hp h)
    linarith
  have hq' : ∀ p : ℕ, p.Prime → a p ≠ 0 → R * (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
    intro p hp h
    have := hq p hp h
    have : 0 ≤ R * (p : ℝ) ^ (-σ) := by positivity
    linarith
  have hS := summable_maj (fun p _ => hc0 p) ha0 hK hR0 hκ hPb haK hq'
  have hS' := summable_maj (P := fun p => (Positive.Bfac W L u p)⁻¹)
    (fun p _ => by rw [constantCoeff_inv, hc0, inv_one]) ha0 hK (by positivity) hκ hIb haK hq
  have hsum : ∀ (P : ℕ → PowerSeries ℂ),
      Summable (fun n : ℕ => ‖eulerCoeff P n‖ * (n : ℝ) ^ (-σ)) →
      ∀ s : ℂ, σ ≤ s.re → LSeriesSummable (eulerCoeff P) s := by
    intro P hP s hs
    refine LSeriesSummable.of_re_le_re (s := (σ : ℂ)) (by simpa using hs) ?_
    exact (weighted_LSeries (s := (σ : ℂ)) (by simpa using hP)).1
  have hE := hsum _ hS
  have hE' := hsum _ hS'
  refine ⟨hE, fun s hs => ?_, fun s hs => ?_⟩
  · have hab : LSeries.abscissaOfAbsConv (Positive.Bu W L u) ≤ (σ : ℝ) := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
      exact hE (y : ℂ) (by simpa using hy.le)
    refine (LSeries_hasDerivAt (lt_of_le_of_lt hab ?_)).differentiableAt
    exact_mod_cast hs
  · have e1 := ArithmeticFunction.LSeries_mul' (f := Positive.Bu W L u)
      (g := eulerCoeff fun p => (Positive.Bfac W L u p)⁻¹) (hE s hs) (hE' s hs)
    have hone : Positive.Bu W L u * eulerCoeff (fun p => (Positive.Bfac W L u p)⁻¹) = 1 := by
      rw [Positive.Bu, eulerCoeff_mul' (fun p _ => hc0 p)
        fun p _ => by rw [constantCoeff_inv, hc0, inv_one]]
      have : (fun p => Positive.Bfac W L u p * (Positive.Bfac W L u p)⁻¹) = fun _ => 1 := by
        funext p
        exact PowerSeries.mul_inv_cancel _ (by rw [hc0]; exact one_ne_zero)
      rw [this, eulerCoeff_one']
    rw [hone, ArithmeticFunction.one_eq_delta, LSeries_delta, Pi.one_apply] at e1
    exact left_ne_zero_of_mul_eq_one e1.symm

end Selberg.NearOne
