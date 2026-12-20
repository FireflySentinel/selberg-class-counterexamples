module

public import SelbergDefinitions.Positive.Ev
public import SelbergOrthogonality.Positive.K

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter

namespace Selberg.Positive

theorem evw_nonneg (L : ℝ) (n : ℕ) : 0 ≤ evw L n := by
  unfold evw; split_ifs <;> positivity

theorem evFun_bound {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) {f : ℝ → ℝ} (hf : N0OK f) (n : ℕ) :
    |evFun d Q cA ρA n f| ≤ kEE d βA KA * Q ^ (-(1/50 : ℝ)) * evw (Q ^ (7/20 : ℝ)) n * N0 f := by
  have hKA := P.hA.K_nonneg
  have h1 := paperCReflection_nonneg d hKA P.βA1
  have h2 := paperCTest_nonneg hKA
  have h3 := paperFarConst_nonneg d hKA P.βA1
  have hq : 0 ≤ Q ^ (-(1/50 : ℝ)) := rpow_nonneg (by linarith) _
  have hN := N0_nonneg f
  unfold evFun evw
  by_cases hn : n = 1
  · subst hn
    simp only [true_or, ite_true, Nat.cast_one, one_rpow, mul_one]
    refine (paperE_at_one P.hA P.βA0 P.βA1 d hQ P.hd hf).trans ?_
    unfold kEE
    have : 0 ≤ paperFarConst d βA KA * Q ^ (-(1/50 : ℝ)) * N0 f := by positivity
    nlinarith
  · by_cases hn2 : Q ^ (7/20 : ℝ) ≤ n
    · simp only [hn2, or_true, ite_true]
      refine (paperE_far P.hA P.βA1 d hQ P.hd hg hf hn2).trans ?_
      have hw : 0 ≤ (n : ℝ) ^ (-(26/25 : ℝ)) := by positivity
      unfold kEE
      have : 0 ≤ (paperCReflection d βA KA + paperCTest KA) * Q ^ (-(1/50 : ℝ)) * (n : ℝ) ^ (-(26/25 : ℝ)) * N0 f := by
        positivity
      nlinarith
    · simp only [hn, hn2, or_self, ite_false, abs_zero, mul_zero, zero_mul, le_refl]

def EvLin {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q) (n : ℕ) :
    Sp τ →ₗ[ℝ] ℝ where
  toFun f := evFun d Q cA ρA n f
  map_add' f g := by
    unfold evFun
    split_ifs with h
    · have hn : (0:ℝ) < n := by
        rcases h with h | h
        · subst h; norm_num
        · exact lt_of_lt_of_le (rpow_pos_of_pos (by linarith) _) h
      rw [paperE_congr d Q cA ρA (Sp.coe_add f g)]
      exact paperE_add P.hA P.βA1 d (by linarith) P.hd (Sp.n0ok f) (Sp.n0ok g) hn
    · simp
  map_smul' k f := by
    unfold evFun
    split_ifs with h
    · rw [paperE_congr d Q cA ρA (Sp.coe_smul k f), paperE_smul, RingHom.id_apply, smul_eq_mul]
    · simp

def Ev {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (n : ℕ) : Sp τ →L[ℝ] ℝ :=
  (EvLin P hQ n).mkContinuous (kEE d βA KA * Q ^ (-(1/50 : ℝ)) * evw (Q ^ (7/20 : ℝ)) n)
    fun f => by
      rw [Real.norm_eq_abs]
      exact (evFun_bound P hQ hg (Sp.n0ok f) n).trans (mul_le_mul_of_nonneg_left (Sp.N0_le f)
        (mul_nonneg (mul_nonneg (by
          have := P.hA.K_nonneg
          unfold kEE
          have := paperCReflection_nonneg d this P.βA1
          have := paperCTest_nonneg P.hA.K_nonneg
          have := paperFarConst_nonneg d P.hA.K_nonneg P.βA1
          positivity) (rpow_nonneg (by linarith) _)) (evw_nonneg _ _)))

theorem Ev_apply {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (n : ℕ) (f : Sp τ) :
    Ev P hQ hg n f = evFun d Q cA ρA n f := rfl

theorem abs_Ev_le {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (n : ℕ) (f : Sp τ) :
    |Ev P hQ hg n f| ≤ kEE d βA KA * Q ^ (-(1/50 : ℝ)) * evw (Q ^ (7/20 : ℝ)) n * ‖f‖ := by
  rw [Ev_apply]
  refine (evFun_bound P hQ hg (Sp.n0ok f) n).trans (mul_le_mul_of_nonneg_left (Sp.N0_le f) ?_)
  have := P.hA.K_nonneg
  have := paperCReflection_nonneg d this P.βA1
  have := paperCTest_nonneg P.hA.K_nonneg
  have := paperFarConst_nonneg d P.hA.K_nonneg P.βA1
  have : 0 ≤ Q ^ (-(1/50 : ℝ)) := rpow_nonneg (by linarith) _
  have := evw_nonneg (Q ^ (7/20 : ℝ)) n
  unfold kEE
  positivity

end Selberg.Positive
