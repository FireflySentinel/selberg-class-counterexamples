module

public import SelbergOrthogonality.Positive.Loc
public import SelbergOrthogonality.Positive.Ev

@[expose] public section

noncomputable section
open Real Filter Finset

namespace Selberg.Positive

theorem dyadic_sum' (g : ℕ → ℝ) {L : ℕ} (A : ℕ) :
    ∑ n ∈ Ico L (2 ^ A * L), g n =
      ∑ a ∈ range A, ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), g n := by
  induction A with
  | zero => simp
  | succ A ih =>
    have h1 : L ≤ 2 ^ A * L := Nat.le_mul_of_pos_left L (by positivity)
    have h2 : 2 ^ A * L ≤ 2 ^ (A + 1) * L :=
      Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ A))
    rw [← sum_Ico_consecutive _ h1 h2, ih, sum_range_succ]

theorem mB_one (C θ L : ℝ) : mB C θ L 1 = 1 := by
  unfold mB FixedPoint.maj
  simp [Nat.not_prime_one, FixedPoint.mstar_one]

theorem Lnat_ge {L : ℝ} (_hL : 0 ≤ L) : L ≤ Lnat L := Nat.le_ceil L

theorem evw_small {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : n < Lnat L) (h1 : n ≠ 1) : evw L n = 0 := by
  unfold evw
  rw [ite_eq_right]
  rintro (h | h)
  · exact h1 h
  · have := (lt_Lnat_iff hL n).mp hn
    linarith

theorem block_mass {C θ κ : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ) (hθκ : θ < κ) (hκ : κ < 1 / 1500) :
    ∃ L0 : ℕ, ∀ L : ℝ, 2 ≤ L → L0 ≤ Lnat L → ∀ a : ℕ,
      ∑ n ∈ Ico (2 ^ a * Lnat L) (2 ^ (a + 1) * Lnat L), mB C θ L n * evw L n ≤
        ((2 ^ a * Lnat L : ℕ) : ℝ) ^ (-(1/25 : ℝ)) := by
  obtain ⟨L0, hL02, hL0⟩ := FixedPoint.short_mass (C := 2 * C) (C0 := 0) (by linarith) le_rfl hθ hθκ hκ
    (le_refl (1:ℝ)) 1 one_pos
  refine ⟨max L0 3, fun L hL hLn a => ?_⟩
  set N := Lnat L
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hLn
  set X : ℝ := ((2 ^ a * N : ℕ) : ℝ)
  have hXN : (N : ℝ) ≤ X := by
    simp only [X]; push_cast
    have : (1:ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have : (0:ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have hX3 : (3:ℝ) ≤ X := le_trans (by exact_mod_cast hN3) hXN
  have hX0 : 0 < X := by linarith
  set S := (Ico (2 ^ a * N) (2 ^ (a + 1) * N)).filter (fun n => ¬ n.Prime)
  have hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < X + X ∧ ¬ n.Prime := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    refine ⟨by simp only [X]; exact_mod_cast hn.1.1, ?_, hn.2⟩
    have : n < 2 * (2 ^ a * N) := by rw [pow_succ] at hn; linarith [hn.1.2]
    have : (n : ℝ) < 2 * X := by simp only [X]; exact_mod_cast this
    linarith
  have hX03 : X ^ (0.3 : ℝ) / 1 ≤ X := by
    rw [div_one]; exact rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hm := hL0 N ((le_max_left _ _).trans hLn) X X hXN hX03 le_rfl S hS
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX3
  have hm' : ∑ n ∈ S, FixedPoint.maj (2 * C) 0 θ N n ≤ X := by
    refine hm.trans ?_
    have h1 : X ^ (-θ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h2 : 1 ≤ Real.log X ^ 4 := one_le_pow₀ hlog
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ X ^ (-θ) := rpow_nonneg hX0.le _
    nlinarith
  have hL0' : 0 ≤ L := by linarith
  have hsplit : ∑ n ∈ Ico (2 ^ a * N) (2 ^ (a + 1) * N), mB C θ L n * evw L n ≤
      ∑ n ∈ S, FixedPoint.maj (2 * C) 0 θ N n * X ^ (-(26/25 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n : ℕ => ¬ n.Prime)]
    have e0 : ∑ n ∈ (Ico (2 ^ a * N) (2 ^ (a + 1) * N)).filter (fun n => ¬ ¬ n.Prime),
        mB C θ L n * evw L n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_filter, not_not] at hn
      simp [mB, hn.2]
    rw [e0, add_zero]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' := hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hnX : X ≤ n := by simp only [X]; exact_mod_cast hn.1.1
    have hLn' : L ≤ n := le_trans (Lnat_ge hL0') (le_trans hXN hnX)
    simp only [mB, ite_eq_right hn.2, evw, hLn', or_true, ite_true]
    refine mul_le_mul_of_nonneg_left ?_ (FixedPoint.maj_nonneg (by linarith) n)
    exact rpow_le_rpow_of_nonpos hX0 hnX (by norm_num)
  refine hsplit.trans ?_
  rw [← Finset.sum_mul]
  calc (∑ n ∈ S, FixedPoint.maj (2 * C) 0 θ N n) * X ^ (-(26/25 : ℝ)) ≤ X * X ^ (-(26/25 : ℝ)) :=
        mul_le_mul_of_nonneg_right hm' (rpow_nonneg hX0.le _)
    _ = X ^ (-(1/25 : ℝ)) := by
        nth_rewrite 1 [← rpow_one X]
        rw [← rpow_add hX0]; norm_num

def M1c : ℝ := 1 + 1 / (1 - 2 ^ (-(1/25 : ℝ)))

theorem two_rpow_lt : (2:ℝ) ^ (-(1/25 : ℝ)) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem mass_ev {C θ κ : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ) (hθκ : θ < κ) (hκ : κ < 1 / 1500) :
    ∃ L0 : ℕ, ∀ L : ℝ, 2 ≤ L → L0 ≤ Lnat L →
      Summable (fun n => mB C θ L n * evw L n) ∧ ∑' n, mB C θ L n * evw L n ≤ M1c := by
  obtain ⟨L0, hL0⟩ := block_mass hC hθ hθκ hκ
  refine ⟨max L0 3, fun L hL hLn => ?_⟩
  have hL0' : 0 ≤ L := by linarith
  set N := Lnat L
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hLn
  have hg0 : ∀ n, 0 ≤ mB C θ L n * evw L n := fun n =>
    mul_nonneg (mB_nonneg (by linarith) n) (evw_nonneg L n)
  have hq := two_rpow_lt
  have hq0 : (0:ℝ) ≤ 2 ^ (-(1/25 : ℝ)) := by positivity
  have hbound : ∀ M, ∑ i ∈ range M, mB C θ L i * evw L i ≤ M1c := by
    intro M
    have hMle : M ≤ 2 ^ M * N := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      nlinarith
    calc ∑ i ∈ range M, mB C θ L i * evw L i ≤ ∑ i ∈ range (2 ^ M * N), mB C θ L i * evw L i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hMle)
            (fun i _ _ => hg0 i)
      _ = ∑ i ∈ range N, mB C θ L i * evw L i +
          ∑ i ∈ Ico N (2 ^ M * N), mB C θ L i * evw L i := by
          rw [Finset.sum_range_add_sum_Ico _ (Nat.le_mul_of_pos_left N (by positivity))]
      _ ≤ 1 + 1 / (1 - 2 ^ (-(1/25 : ℝ))) := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [Finset.sum_eq_single 1]
            · rw [mB_one]; simp [evw]
            · intro n hn h1
              rw [evw_small hL0' (Finset.mem_range.mp hn) h1, mul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [dyadic_sum']
            calc ∑ a ∈ range M, ∑ n ∈ Ico (2 ^ a * N) (2 ^ (a + 1) * N), mB C θ L n * evw L n
                ≤ ∑ a ∈ range M, ((2:ℝ) ^ (-(1/25 : ℝ))) ^ a := by
                  refine Finset.sum_le_sum fun a _ => (hL0 L hL ((le_max_left _ _).trans hLn) a).trans ?_
                  have : ((2 ^ a * N : ℕ) : ℝ) ^ (-(1/25 : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) ^ (-(1/25 : ℝ)) := by
                    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
                    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
                  refine this.trans (le_of_eq ?_)
                  push_cast
                  rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num),
                    ← rpow_mul (by norm_num), mul_comm]
              _ ≤ 1 / (1 - 2 ^ (-(1/25 : ℝ))) := by
                  rw [geom_sum_eq hq.ne]
                  set q : ℝ := (2:ℝ) ^ (-(1/25 : ℝ))
                  have hq1 : 0 < 1 - q := by linarith
                  have : 0 ≤ q ^ M := pow_nonneg hq0 M
                  rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
                    rw [← neg_div_neg_eq]; ring_nf]
                  rw [div_le_div_iff_of_pos_right hq1]
                  linarith
      _ = M1c := rfl
  exact ⟨summable_of_sum_range_le hg0 hbound, Real.tsum_le_of_sum_range_le hg0 hbound⟩

end Selberg.Positive
