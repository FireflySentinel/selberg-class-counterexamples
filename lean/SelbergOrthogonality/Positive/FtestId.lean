module

public import SelbergOrthogonality.Positive.BuSum
public import SelbergOrthogonality.Positive.GFtest
public import SelbergOrthogonality.Positive.Fix

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Selberg.Positive

theorem sum_primesIn_partial {L : ℝ} (hL : 1 ≤ L) (F : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, ∑ p ∈ primesIn L i, F p =
      ∑ n ∈ Finset.range (⌈Xs L j⌉₊), (if n.Prime ∧ L ≤ n then F n else 0) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine (Finset.sum_eq_zero fun n hn => ?_).symm
    have hn' : n < ⌈Xs L 0⌉₊ := Finset.mem_range.mp hn
    have : (n : ℝ) < L := Nat.lt_ceil.mp hn'
    rw [ite_eq_right (fun h => absurd h.2 (not_le.mpr this))]
  | succ j ih =>
    have hmono : ⌈Xs L j⌉₊ ≤ ⌈Xs L (j + 1)⌉₊ := Nat.ceil_mono (Xs_lt_succ hL j).le
    rw [Finset.sum_range_succ, ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hmono]
    congr 1
    rw [primesIn, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have h1 : Xs L j ≤ n := Nat.ceil_le.mp hn.1
    have hLn : L ≤ n := (L_le_Xs hL j).trans h1
    by_cases hp : n.Prime
    · rw [ite_eq_left hp, ite_eq_left ⟨hp, hLn⟩]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]

theorem summable_zm {L : ℝ} (hL : 1 ≤ L) (g : ℝ → ℝ) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {F : ℕ → ℝ} (hF : Summable F) (hF0 : ∀ n, 0 ≤ F n)
    (hb : ∀ n : ℕ, n.Prime → L ≤ n → (JJ : ℝ) * (|g n| * w (idx L n)) ≤ F n) :
    Summable (fun p : ℕ × Fin JJ => |zm L p.1 g p.2| * w p.1) := by
  refine summable_of_sum_le (c := ∑' n, F n) (fun p => mul_nonneg (abs_nonneg _) (hw _))
    fun s => ?_
  obtain ⟨j, hj⟩ : ∃ j, ∀ p ∈ s, p.1 < j :=
    ⟨s.sup (fun p => p.1) + 1, fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × Fin JJ => p.1) hp)⟩
  have hsub : s ⊆ Finset.range j ×ˢ Finset.univ := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hj p hp), Finset.mem_univ _⟩
  calc ∑ p ∈ s, |zm L p.1 g p.2| * w p.1
      ≤ ∑ p ∈ Finset.range j ×ˢ Finset.univ, |zm L p.1 g p.2| * w p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => mul_nonneg (abs_nonneg _) (hw _))
    _ = ∑ i ∈ Finset.range j, ∑ r : Fin JJ, |zm L i g r| * w i := Finset.sum_product _ _ _
    _ ≤ ∑ i ∈ Finset.range j, ∑ p ∈ primesIn L i, (JJ : ℝ) * (|g p| * w (idx L p)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ∑ r : Fin JJ, |zm L i g r| * w i
            ≤ ∑ _r : Fin JJ, (∑ p ∈ primesIn L i, |g p|) * w i := by
              refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (hw i)
              unfold zm
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
              obtain ⟨-, h1, h2⟩ := mem_primesIn.mp hp
              have hv := vv_mem hL h1 h2.le
              rw [abs_mul, abs_pow, abs_of_nonneg hv.1]
              calc vv L i p ^ (r : ℕ) * |g p| ≤ 1 * |g p| :=
                    mul_le_mul_of_nonneg_right (pow_le_one₀ hv.1 hv.2) (abs_nonneg _)
                _ = |g p| := one_mul _
          _ = ∑ p ∈ primesIn L i, (JJ : ℝ) * (|g p| * w (idx L p)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨-, h1, h2⟩ := mem_primesIn.mp hp
              rw [idx_eq hL h1 h2]
    _ = ∑ n ∈ Finset.range (⌈Xs L j⌉₊),
          (if n.Prime ∧ L ≤ n then (JJ : ℝ) * (|g n| * w (idx L n)) else 0) :=
        sum_primesIn_partial hL _ j
    _ ≤ ∑ n ∈ Finset.range (⌈Xs L j⌉₊), F n := by
        refine Finset.sum_le_sum fun n _ => ?_
        split_ifs with h
        · exact hb n h.1 h.2
        · exact hF0 n
    _ ≤ ∑' n, F n := hF.sum_le_tsum _ (fun n _ => hF0 n)

theorem one_le_log_of_two_lt {n : ℕ} (hn : (2 : ℝ) < n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by
    have : 2 < n := by exact_mod_cast hn
    exact_mod_cast this
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3

theorem rhoB_idx_le {C θ L : ℝ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hL : 2 < L) {n : ℕ}
    (hn : L ≤ n) : (JJ : ℝ) * rhoB C θ L (idx L n) ≤ C * (n : ℝ) ^ (-θ) := by
  refine (rhoB_le hC hθ0 hθ1 hL.le hn).trans ?_
  have hl := one_le_log_of_two_lt (by linarith : (2 : ℝ) < n)
  have h1 : Real.log n ^ (-(3 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  have h2 : 0 ≤ (n : ℝ) ^ (-θ) := by positivity
  calc (n : ℝ) ^ (-θ) * (C * Real.log n ^ (-(3 : ℝ))) ≤ (n : ℝ) ^ (-θ) * (C * 1) := by gcongr
    _ = C * (n : ℝ) ^ (-θ) := by ring

theorem Bkv_nonneg {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) : 0 ≤ Bkv βB KB εB τ L i := by
  have h1 := CJJ_nonneg P
  have h2 := CH_nonneg
  have hX := one_le_Xs hL i
  have h3 : 0 ≤ Real.log (Xs L i) := Real.log_nonneg hX
  unfold Bkv
  have : (0 : ℝ) ≤ JJ := Nat.cast_nonneg _
  positivity

theorem Bkv_idx_le {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) {n : ℕ} (hn : L ≤ n) :
    Bkv βB KB εB τ L (idx L n) ≤
      CJJ βB KB εB τ * JJ * CH * 2 * ((n : ℝ) ^ (-(3 * τ / 16)) * Real.log n) := by
  obtain ⟨h1, h2⟩ := idx_spec hL hn
  set X := Xs L (idx L n)
  have hX1 : 1 ≤ X := one_le_Xs hL _
  have hn2 : (n : ℝ) ≤ 2 * X := h2.le.trans (Xs_succ_le hL _)
  have hn0 : (0 : ℝ) < n := by linarith
  have hτ : 0 ≤ τ := by linarith [P.βB0, P.βBτ]
  have hτ1 : 3 * τ / 16 ≤ 1 := by linarith [P.τϖ, show varpi = 1 / 500 from rfl]
  have hc : 0 ≤ CJJ βB KB εB τ * JJ * CH := by
    have := CJJ_nonneg P
    have := CH_nonneg
    have : (0 : ℝ) ≤ JJ := Nat.cast_nonneg _
    positivity
  have hpow : X ^ (-(3 * τ / 16)) ≤ 2 * (n : ℝ) ^ (-(3 * τ / 16)) := by
    have e1 : X ^ (-(3 * τ / 16)) ≤ ((n : ℝ) / 2) ^ (-(3 * τ / 16)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.div_rpow hn0.le (by norm_num)] at e1
    have e2 : (2 : ℝ) ^ (-(3 * τ / 16)) ≠ 0 := by positivity
    have e3 : ((2 : ℝ) ^ (-(3 * τ / 16)))⁻¹ ≤ 2 := by
      rw [← Real.rpow_neg (by norm_num), neg_neg]
      calc (2 : ℝ) ^ (3 * τ / 16) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ1
        _ = 2 := Real.rpow_one 2
    calc X ^ (-(3 * τ / 16)) ≤ (n : ℝ) ^ (-(3 * τ / 16)) / 2 ^ (-(3 * τ / 16)) := e1
      _ = (n : ℝ) ^ (-(3 * τ / 16)) * ((2 : ℝ) ^ (-(3 * τ / 16)))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (n : ℝ) ^ (-(3 * τ / 16)) * 2 := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = 2 * (n : ℝ) ^ (-(3 * τ / 16)) := mul_comm _ _
  have hlog : Real.log X ≤ Real.log n := Real.log_le_log (by linarith) h1
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  unfold Bkv
  calc CJJ βB KB εB τ * JJ * CH * (X ^ (-(3 * τ / 16)) * Real.log X)
      ≤ CJJ βB KB εB τ * JJ * CH * ((2 * (n : ℝ) ^ (-(3 * τ / 16))) * Real.log n) := by
        gcongr
    _ = _ := by ring

theorem summable_rpow_neg {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℕ => c * (n : ℝ) ^ (-(1 + a))) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c

theorem log_le_rpow' {n : ℕ} {a : ℝ} (ha : 0 < a) : Real.log n ≤ (n : ℝ) ^ a / a :=
  Real.log_le_rpow_div (Nat.cast_nonneg n) ha

theorem rhoB_nonneg {C θ L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (i : ℕ) : 0 ≤ rhoB C θ L i := by
  have hX := one_le_Xs hL i
  have h3 : 0 ≤ Real.log (Xs L i) := Real.log_nonneg hX
  unfold rhoB
  have : (0 : ℝ) < JJ := JJ_pos
  positivity

theorem ftest_bu {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) (hd3 : 3 ≤ d)
    {Q : ℝ} (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ)
    (hU : ‖U‖ ≤ 1/2)
    (hUs : ∀ f : Sp τ, (U f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f)
    (V : Sp τ →L[ℝ] ℝ) {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW C θ : ℝ}
    (H : LocH W rad CW C θ (Q ^ (7/20 : ℝ))) {u : ℕ → Fin JJ → ℝ}
    (hu : InBall (rhoB C θ (Q ^ (7/20 : ℝ))) u)
    (hfix : Tmap V (kv (JH.of_PK P) (L_gt hQ).le U hU)
        (fun n i r => Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n)
        (Ru W (Q ^ (7/20 : ℝ))) u = u)
    (hrow : ∀ i r, Summable fun n => mB C θ (Q ^ (7/20 : ℝ)) n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n|)
    (hrowle : ∀ i r, ∑' n, mB C θ (Q ^ (7/20 : ℝ)) n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n| ≤
          rhoB C θ (Q ^ (7/20 : ℝ)) i / 2)
    (hBu : Summable fun n : ℕ => ‖Bu W (Q ^ (7/20 : ℝ)) u n‖ * (n : ℝ) ^ (-(1 - θ / 2)))
    {δ : ℝ} (hδθ : δ < θ / 2) (hδτ : δ < 3 * τ / 16)
    {w : ℝ} (hw : 0 < w) (hf : SpOK τ (ftest d Q w)) {g : ℝ → ℝ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgA : ∀ x, 0 < x → Tendsto (fun T => sInt cA ρA 0 T (fun m => ftest d Q w (m * x))) atTop
      (𝓝 (g x)))
    (hgB : ∀ x, 0 < x → Tendsto (fun T => sInt cB ρB 0 T (fun m => g (m * x))) atTop
      (𝓝 (ftest d Q w x)))
    (hgb : ∀ x, 0 < x → |g x| ≤ Cg * x ^ (-(1 - δ))) :
    ∑' n : ℕ, (Bu W (Q ^ (7/20 : ℝ)) u n).re * SB cA ρA (ftest d Q w) n = V (Sp.mk _ hf) := by
  have hL1 : 1 < Q ^ (7/20 : ℝ) := L_gt hQ
  set L := Q ^ (7/20 : ℝ) with hLdef
  have hQ0 : 0 < Q := by linarith
  have hk : 1 < kapR d := by
    have := P.hd
    have : (0 : ℝ) ≤ JJ := Nat.cast_nonneg _
    linarith
  have hθ0 := H.θ0
  have hC0 : 0 ≤ C := by linarith [H.c1]
  have hJ : (0 : ℝ) < JJ := JJ_pos
  have hτ0 : 0 ≤ τ := by linarith [P.βB0, P.βBτ]
  have hδ0 : δ < θ := by linarith
  have hrad : ∀ p : ℕ, L ≤ p → |cu L u p| ≤ rad p := fun p hp =>
    (abs_cu_le hL1.le hu hp).trans ((rhoB_le hC0 hθ0 H.θ1 H.L2.le hp).trans (H.rad p hp))
  have hUf : (U (Sp.mk (ftest d Q w) hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB (ftest d Q w) := by
    have := hUs (Sp.mk (ftest d Q w) hf)
    rwa [paperU_congr d Q cA ρA cB ρB (Sp.mk_ae hf)] at this
  have hρb : ∀ n : ℕ, L ≤ n → |g n| * ((JJ : ℝ) * rhoB C θ L (idx L n)) ≤
      Cg * C * (n : ℝ) ^ (-(1 + (θ - δ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by linarith
    calc |g n| * ((JJ : ℝ) * rhoB C θ L (idx L n)) ≤ (Cg * (n : ℝ) ^ (-(1 - δ))) *
          (C * (n : ℝ) ^ (-θ)) :=
          mul_le_mul (hgb n hn0) (rhoB_idx_le hC0 hθ0 H.θ1 H.L2 hn)
            (mul_nonneg hJ.le (rhoB_nonneg hC0 hL1.le _)) (by positivity)
      _ = Cg * C * (n : ℝ) ^ (-(1 + (θ - δ))) := by
          rw [show -(1 + (θ - δ)) = -(1 - δ) + -θ by ring, Real.rpow_add hn0]
          ring
  have hzρ : Summable (fun p : ℕ × Fin JJ => |zm L p.1 g p.2| * rhoB C θ L p.1) := by
    refine summable_zm hL1.le g (rhoB_nonneg hC0 hL1.le)
      (summable_rpow_neg (by linarith : 0 < θ - δ) (Cg * C))
      (fun n => by positivity) fun n _ hn => ?_
    calc (JJ : ℝ) * (|g n| * rhoB C θ L (idx L n)) =
        |g n| * ((JJ : ℝ) * rhoB C θ L (idx L n)) := by ring
      _ ≤ _ := hρb n hn
  set a : ℝ := 3 * τ / 16 - δ with ha
  have ha0 : 0 < a := by linarith
  set K2 : ℝ := CJJ βB KB εB τ * JJ * CH * 2 with hK2
  have hK2 : 0 ≤ K2 := by
    have := CJJ_nonneg (JH.of_PK P)
    have := CH_nonneg
    positivity
  have hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm L p.1 g p.2| * Bkv βB KB εB τ L p.1) := by
    refine summable_zm hL1.le g (Bkv_nonneg (JH.of_PK P) hL1.le)
      (summable_rpow_neg (half_pos ha0) (JJ * Cg * K2 * (2 / a)))
      (fun n => by positivity) fun n _ hn => ?_
    have hn0 : (0 : ℝ) < n := by linarith
    have hB := Bkv_idx_le (JH.of_PK P) hL1.le hn
    have hlog := log_le_rpow' (n := n) (half_pos ha0)
    have hB' : Bkv βB KB εB τ L (idx L n) ≤
        K2 * ((n : ℝ) ^ (-(3 * τ / 16)) * ((n : ℝ) ^ (a / 2) / (a / 2))) :=
      hB.trans (by gcongr)
    calc (JJ : ℝ) * (|g n| * Bkv βB KB εB τ L (idx L n)) ≤ (JJ : ℝ) *
          ((Cg * (n : ℝ) ^ (-(1 - δ))) *
            (K2 * ((n : ℝ) ^ (-(3 * τ / 16)) * ((n : ℝ) ^ (a / 2) / (a / 2))))) := by
          gcongr
          · exact Bkv_nonneg (JH.of_PK P) hL1.le _
          · exact hgb n hn0
      _ = JJ * Cg * K2 * (2 / a) * (n : ℝ) ^ (-(1 + a / 2)) := by
          rw [show -(1 + a / 2) = -(1 - δ) + -(3 * τ / 16) + a / 2 by rw [ha]; ring,
            Real.rpow_add hn0, Real.rpow_add hn0]
          field_simp
  have hzu : Summable (fun p : ℕ × Fin JJ => zm L p.1 g p.2 * u p.1 p.2) := by
    refine Summable.of_norm_bounded hzρ fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hu p.1 p.2) (abs_nonneg _)
  have hGs : Summable (fun n : ℕ => if n.Prime ∧ L ≤ n then cu L u n * g n else 0) := by
    refine Summable.of_norm_bounded (summable_rpow_neg (by linarith : 0 < θ - δ) (Cg * C))
      fun n => ?_
    split_ifs with h
    · have hn0 : (0 : ℝ) < n := by linarith [h.2]
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (abs_cu_le hL1.le hu h.2) (abs_nonneg _)).trans
        (hρb n h.2)
    · rw [norm_zero]
      positivity
  have hRs : Summable (fun n : ℕ => Ru W L u n * (if n = 1 ∨ L ≤ n then g n else 0)) := by
    refine Summable.of_norm_bounded (hBu.mul_left Cg) fun n => ?_
    split_ifs with h
    · have hn1 : (1 : ℝ) ≤ n := by
        rcases h with h | h
        · rw [h]; norm_num
        · linarith
      have hn0 : (0 : ℝ) < n := by linarith
      have hR : |Ru W L u n| ≤ ‖Bu W L u n‖ := by
        unfold Ru
        split_ifs
        · rw [abs_zero]; exact norm_nonneg _
        · exact Complex.abs_re_le_norm _
      have hg' : |g n| ≤ Cg * (n : ℝ) ^ (-(1 - θ / 2)) :=
        (hgb n hn0).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hCg)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Ru W L u n| * |g n| ≤ ‖Bu W L u n‖ * (Cg * (n : ℝ) ^ (-(1 - θ / 2))) :=
            mul_le_mul hR hg' (abs_nonneg _) (norm_nonneg _)
        _ = Cg * (‖Bu W L u n‖ * (n : ℝ) ^ (-(1 - θ / 2))) := by ring
    · rw [mul_zero, norm_zero]
      positivity
  have hbu := bu_identity P hQ hg U hU V H.fam hfix (abs_Ru_le H hu) (mB_nonneg hC0) hrow hrowle
    hrad (ftest_N0OK hd3 hQ0 hw) hf (fun y hy => Rop_ftest hd3 hk hQ0 hw hy)
    (fun j y hy => Et_ftest P.hA P.βA1 hd3 hQ0 hw P.hd j hy (hgA y hy))
    (fun x hx => hgB x (by linarith)) hUf hsum hzρ hzu hGs hRs
  rw [← hbu]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Bu]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [g_eq_SB P.hA P.βA1 hd3 hQ0 hw hn0 (hgA n hn0)]

end Selberg.Positive
