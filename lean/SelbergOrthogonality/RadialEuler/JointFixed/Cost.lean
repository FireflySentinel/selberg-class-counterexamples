module

public import SelbergOrthogonality.RadialEuler.JointFixed.Defs

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

namespace JFCost

theorem tDy_of_mem {m : ℕ} {j : ℤ} (hj : j ∈ rngT m) : tDy j = m := by
  simp only [rngT, dyadicRange, Finset.mem_filter] at hj
  obtain ⟨-, h1, h2⟩ := hj
  have hnn : (0 : ℤ) ≤ 1 + |j| := by positivity
  have hn : (((1 + |j|).toNat : ℕ) : ℝ) = 1 + |(j : ℝ)| := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    push_cast
    rfl
  unfold tDy
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · have : ((2 ^ m : ℕ) : ℝ) ≤ (((1 + |j|).toNat : ℕ) : ℝ) := by
      rw [hn]
      push_cast
      exact h1
    exact_mod_cast this
  · have : (((1 + |j|).toNat : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by
      rw [hn]
      push_cast
      rw [pow_succ]
      linarith
    exact_mod_cast this

theorem card_incl_le (D : Levels) {η₀ : ℝ} (hη₀ : 0 < η₀) (i₀ m : ℕ) :
    ((incl D η₀ i₀ m).card : ℝ) ≤ ((D.M : ℝ) + 1) * ((1 + η₀) / D.u 0 + 1) * ((m : ℝ) + 1) := by
  have hc : (incl D η₀ i₀ m).card ≤ (⌊(1 + η₀) / D.u 0 * m⌋₊ + 1) * (D.M + 1) := by
    unfold incl
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_product]
  have hnn : 0 ≤ (1 + η₀) / D.u 0 := div_nonneg (by linarith) D.nonneg
  have hfl : (⌊(1 + η₀) / D.u 0 * m⌋₊ : ℝ) ≤ (1 + η₀) / D.u 0 * m :=
    Nat.floor_le (mul_nonneg hnn (Nat.cast_nonneg m))
  have hM : (0 : ℝ) ≤ D.M + 1 := by positivity
  calc ((incl D η₀ i₀ m).card : ℝ)
      ≤ (((⌊(1 + η₀) / D.u 0 * m⌋₊ + 1) * (D.M + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((⌊(1 + η₀) / D.u 0 * m⌋₊ : ℝ) + 1) * ((D.M : ℝ) + 1) := by push_cast; ring
    _ ≤ ((1 + η₀) / D.u 0 * m + 1) * ((D.M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hM
    _ ≤ ((D.M : ℝ) + 1) * ((1 + η₀) / D.u 0 + 1) * ((m : ℝ) + 1) := by
        nlinarith [mul_nonneg hM (add_nonneg hnn (Nat.cast_nonneg m))]

theorem absorb {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ (1 / 2 - η) ≤
      1 / min 1 (η / 2 * Real.log 2) * ((2 : ℝ) ^ m) ^ (1 / 2 - η / 2) := by
  have ha0 : 0 < η / 2 * Real.log 2 := mul_pos (by linarith) (Real.log_pos one_lt_two)
  have hm0 : 0 < min 1 (η / 2 * Real.log 2) := lt_min one_pos ha0
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hexp : ((2 : ℝ) ^ m) ^ (η / 2) = Real.exp (η / 2 * Real.log 2 * m) := by
    rw [Real.rpow_def_of_pos h2m, Real.log_pow]
    congr 1
    ring
  have hlin : min 1 (η / 2 * Real.log 2) * ((m : ℝ) + 1) ≤ ((2 : ℝ) ^ m) ^ (η / 2) := by
    rw [hexp]
    have he := Real.add_one_le_exp (η / 2 * Real.log 2 * m)
    have h1 : min 1 (η / 2 * Real.log 2) ≤ 1 := min_le_left _ _
    have h2 : min 1 (η / 2 * Real.log 2) ≤ η / 2 * Real.log 2 := min_le_right _ _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_le_mul_of_nonneg_right h2 hm]
  have hsplit : ((2 : ℝ) ^ m) ^ (1 / 2 - η / 2) =
      ((2 : ℝ) ^ m) ^ (1 / 2 - η) * ((2 : ℝ) ^ m) ^ (η / 2) := by
    rw [← Real.rpow_add h2m]
    congr 1
    ring
  have ht : 0 ≤ ((2 : ℝ) ^ m) ^ (1 / 2 - η) := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (η / 2 * Real.log 2) := ⟨_, rfl⟩
  rw [← hc] at hlin hm0 ⊢
  rw [hsplit, div_mul_eq_mul_div, one_mul, le_div_iff₀ hm0]
  calc ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ (1 / 2 - η) * c
      = ((2 : ℝ) ^ m) ^ (1 / 2 - η) * (c * ((m : ℝ) + 1)) := by ring
    _ ≤ ((2 : ℝ) ^ m) ^ (1 / 2 - η) * ((2 : ℝ) ^ m) ^ (η / 2) :=
        mul_le_mul_of_nonneg_left hlin ht

end JFCost

theorem cost (hRH : _root_.RiemannHypothesis) (U : Setup) (hd : 3 < U.d)
    (hb : max (1 / U.d) (1 / (2 * (U.d - 2))) < U.b) (hb' : U.b < 1 / 2) (hcW : 0 < U.cW)
    (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1) (K : ℝ → ℝ) :
    ∃ κ η C₂ : ℝ, 0 < κ ∧ 0 < η ∧ 0 ≤ C₂ ∧ ∃ Q₀ : ℝ, ∀ ξ Q : ℝ, Q₀ ≤ Q →
      ∀ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q) (hinit : InitAdm U.gp.D (pstar Q))
        (hlev : LevelAdm U.gp.D (pstar Q)) (x : ℕ ⊕ ℤ → ℝ),
        BlockSpec U.b (lvOf U.gp) K Q (jData U ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x) →
        ∀ m : ℕ, ∑ j ∈ rngT m, U.dNew ξ (jS U.gp (by linarith) hQ h2 hinit hlev) x j ≤
          capT κ η C₂ Q m := by
  have hb1 : 1 / U.d < U.b := lt_of_le_of_lt (le_max_left _ _) hb
  have hb2 : 1 / (2 * (U.d - 2)) < U.b := lt_of_le_of_lt (le_max_right _ _) hb
  have hη0 : 0 < U.gp.η0 := U.gp.η0_pos
  have hu0 : 0 < U.gp.D.u 0 := lt_of_lt_of_le (by norm_num) U.gp.u0_ge
  have hu : ∀ l : Fin (U.gp.D.M + 1), U.gp.D.u 0 ≤ U.gp.D.u l :=
    fun l => U.gp.D.mono.monotone (Nat.zero_le _)
  have hC1 : 0 < cOne U.gp.D U.gp.η0 := by
    unfold cOne
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  have hc₀ : 0 < 1 / (32 * cOne U.gp.D U.gp.η0) := by positivity
  have hK : 0 < max (K 0) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbc := fun l : Fin (U.gp.D.M + 1) =>
    block_cost hRH (u := U.gp.D.u l) (ρ := min 1 (U.gp.c1 * U.gp.D.u l))
      (c₀ := 1 / (32 * cOne U.gp.D U.gp.η0)) (K := max (K 0) 1) hd hb1 hb2 hb' hcW hϑ0 hϑ1
      (U.gp.u0_ge.trans (hu l))
      (le_min zero_le_one (mul_nonneg (by linarith [U.gp.c1_gt]) (hu0.le.trans (hu l))))
      (min_le_left _ _) hη0 U.gp.δ_pos
      (fun y h0 h1 => by
        have := U.gp.grid l (Nat.lt_succ_iff.mp l.2) y ⟨h0, h1⟩
        rw [mul_div_assoc]
        exact this)
      hc₀ hK
  choose κf ηf Cf Qf hκf hηf hf using hbc
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = Finset.univ.inf' Finset.univ_nonempty κf := ⟨_, rfl⟩
  obtain ⟨η₁, hη₁d⟩ : ∃ η₁, η₁ = Finset.univ.inf' Finset.univ_nonempty ηf := ⟨_, rfl⟩
  obtain ⟨Cm, hCmd⟩ : ∃ Cm, Cm = ∑ l, |Cf l| := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀d⟩ : ∃ Q₀, Q₀ = 1 + ∑ l, |Qf l| := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = ((U.gp.D.M : ℝ) + 1) * ((1 + U.gp.η0) / U.gp.D.u 0 + 1) :=
    ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = 1 / min 1 (η₁ / 2 * Real.log 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := hκd ▸ (Finset.lt_inf'_iff _).2 fun l _ => hκf l
  have hη₁ : 0 < η₁ := hη₁d ▸ (Finset.lt_inf'_iff _).2 fun l _ => hηf l
  have hκle : ∀ l, κ ≤ κf l := fun l => hκd ▸ Finset.inf'_le _ (Finset.mem_univ l)
  have hη₁le : ∀ l, η₁ ≤ ηf l := fun l => hη₁d ▸ Finset.inf'_le _ (Finset.mem_univ l)
  have hCm0 : 0 ≤ Cm := hCmd ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCmle : ∀ l, Cf l ≤ Cm := fun l => hCmd ▸ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |Cf l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  have hQsum : 0 ≤ ∑ l, |Qf l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ₀1 : 1 ≤ Q₀ := by rw [hQ₀d]; linarith
  have hQ₀le : ∀ l, Qf l ≤ Q₀ := fun l => by
    rw [hQ₀d]
    have := (le_abs_self (Qf l)).trans
      (Finset.single_le_sum (f := fun l => |Qf l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    linarith
  have hA0 : 0 ≤ A := by rw [hAd]; positivity
  have hB0 : 0 ≤ B := by
    rw [hBd]
    exact (one_div_pos.2 (lt_min one_pos (mul_pos (by linarith) (Real.log_pos one_lt_two)))).le
  refine ⟨κ, η₁ / 2, 16 * A * Cm * B, hκ, by linarith, by positivity, Q₀, ?_⟩
  intro ξ Q hQQ hQ h2 hinit hlev x hX m
  generalize jS U.gp (by linarith) hQ h2 hinit hlev = σ at hX ⊢
  obtain ⟨-, hcardX, hbndX, -, -⟩ := hX
  have hQ1 : 1 ≤ Q := hQ₀1.trans hQQ
  have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have hblock : ∀ il ∈ incl U.gp.D U.gp.η0 (i0 Q) m,
      ∑ j ∈ rngT m, max 0 (excessU Q U.d U.cW U.ϑ U.b (U.blk ξ σ x il.1 il.2) j -
          thT (cOne U.gp.D U.gp.η0) m) ≤
        Cm * Q ^ (-κ) * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁) := by
    rintro ⟨i, l⟩ hil
    obtain ⟨-, hi, hPT⟩ := Finset.mem_filter.mp hil
    have hth : thT (cOne U.gp.D U.gp.η0) m =
        1 / (32 * cOne U.gp.D U.gp.η0) / Real.log (2 * (2 : ℝ) ^ m) := by
      rw [div_div]
      rfl
    have hlog : 0 ≤ Real.log (2 * (2 : ℝ) ^ i) := by
      have := one_le_pow₀ (M₀ := ℝ) one_le_two (n := i)
      exact Real.log_nonneg (by linarith)
    rw [hth]
    refine (hf l Q ((hQ₀le l).trans hQQ) ((2 : ℝ) ^ m) hT1 (2 ^ i) Nat.one_le_two_pow ?_
      (U.ba ξ σ x i l) (U.bv ξ σ x i l) (hbndX i l hi).2.2 ?_ ?_ ?_ ?_).trans ?_
    · simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact hPT
    · intro n
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact ((hbndX i l hi).1 n).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog)
    · simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact (hcardX i l hi).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro y
      exact ((hbndX i l hi).2.1 y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact (hcardX i l hi).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have h1 : Q ^ (-κf l) ≤ Q ^ (-κ) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (neg_le_neg (hκle l))
      have h2 : ((2 : ℝ) ^ m) ^ (1 / 2 - ηf l) ≤ ((2 : ℝ) ^ m) ^ (1 / 2 - η₁) :=
        Real.rpow_le_rpow_of_exponent_le hT1 (sub_le_sub_left (hη₁le l) _)
      calc Cf l * Q ^ (-κf l) * ((2 : ℝ) ^ m) ^ (1 / 2 - ηf l)
          ≤ Cm * Q ^ (-κf l) * ((2 : ℝ) ^ m) ^ (1 / 2 - ηf l) := by
            gcongr
            exact hCmle l
        _ ≤ Cm * Q ^ (-κ) * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm0) h2 (by positivity)
              (mul_nonneg hCm0 (by positivity))
  have hswap : ∑ j ∈ rngT m, U.dNew ξ σ x j =
      16 * ∑ il ∈ incl U.gp.D U.gp.η0 (i0 Q) m, ∑ j ∈ rngT m,
        max 0 (excessU Q U.d U.cW U.ϑ U.b (U.blk ξ σ x il.1 il.2) j -
          thT (cOne U.gp.D U.gp.η0) m) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Setup.dNew, JFCost.tDy_of_mem hj]
  have hsum := Finset.sum_le_card_nsmul _ _ _ hblock
  rw [nsmul_eq_mul] at hsum
  have hcard := JFCost.card_incl_le U.gp.D hη0 (i0 Q) m
  rw [← hAd] at hcard
  have hX0 : 0 ≤ Cm * Q ^ (-κ) * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁) :=
    mul_nonneg (mul_nonneg hCm0 (by positivity)) (by positivity)
  have habs := JFCost.absorb hη₁ m
  rw [← hBd] at habs
  calc ∑ j ∈ rngT m, U.dNew ξ σ x j
      = 16 * ∑ il ∈ incl U.gp.D U.gp.η0 (i0 Q) m, ∑ j ∈ rngT m,
        max 0 (excessU Q U.d U.cW U.ϑ U.b (U.blk ξ σ x il.1 il.2) j -
          thT (cOne U.gp.D U.gp.η0) m) := hswap
    _ ≤ 16 * (((incl U.gp.D U.gp.η0 (i0 Q) m).card : ℝ) *
          (Cm * Q ^ (-κ) * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 16 * (A * ((m : ℝ) + 1) * (Cm * Q ^ (-κ) * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hX0) (by norm_num)
    _ = 16 * A * Cm * Q ^ (-κ) * (((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁)) := by ring
    _ ≤ 16 * A * Cm * Q ^ (-κ) * (B * ((2 : ℝ) ^ m) ^ (1 / 2 - η₁ / 2)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = capT κ (η₁ / 2) (16 * A * Cm * B) Q m := by
        unfold capT
        ring

end Selberg.RadialEuler
