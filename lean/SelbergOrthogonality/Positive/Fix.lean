module

public import SelbergDefinitions.Positive.Fix
public import SelbergOrthogonality.Positive.Maj

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter

namespace Selberg.Positive

theorem qv_ev1 (L : ℝ) (i : ℕ) (r r' : Fin JJ) : qv L i (ev1 r) r' = (Gm L i)⁻¹ r' r := by
  unfold qv ev1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem sum_qv_ev1_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) (r : Fin JJ) :
    ∑ r', |qv L i (ev1 r) r'| ≤ JJ * (Real.log (Xs L i) / Hs L i * CH) := by
  obtain ⟨_, hb⟩ := good_gram hL hg
  calc ∑ r', |qv L i (ev1 r) r'| ≤ ∑ _r' : Fin JJ, Real.log (Xs L i) / Hs L i * CH :=
        Finset.sum_le_sum fun r' _ => by rw [qv_ev1]; exact hb r' r
    _ = _ := by simp

theorem abs_dv_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) (r : Fin JJ) (y : ℝ) :
    |Dloc L i (ev1 r) y| ≤ JJ * (Real.log (Xs L i) / Hs L i * CH) := by
  have hS := sum_qv_ev1_le hL hg r
  have h0 : 0 ≤ JJ * (Real.log (Xs L i) / Hs L i * CH) := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hS
  unfold Dloc
  by_cases hy : y ∈ Ico (Xs L i) (Xs L (i + 1))
  · rw [indicator_of_mem hy]
    have hv := vv_mem hL.le hy.1 hy.2.le
    exact (abs_Dz_le_q i _ hv.1 hv.2).trans hS
  · rw [indicator_of_notMem hy, abs_zero]; exact h0

theorem CJJ_nonneg {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) :
    0 ≤ CJJ βB KB εB τ := by
  have := P.hB.K_nonneg
  have := P.hB.eps_nn
  have h1 : 0 < varpi - βB := by linarith [P.βBτ, P.τϖ]
  have h2 : 0 < τ - βB := by linarith [P.βBτ]
  have h3 : 0 < 1/5 - varpi := by norm_num [varpi]
  have h4 : 0 < 1/5 - τ := by linarith [P.τϖ]
  have hβ0 := P.βB0
  have h5 : 0 < varpi + εB := by linarith
  have h6 : 0 < τ + εB := by linarith
  unfold CJJ CJ CG
  have : (0:ℝ) ≤ JJ := Nat.cast_nonneg _
  positivity

theorem Jvec_ev1_norm {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) {i : ℕ} (hg : Good L i) (r : Fin JJ) :
    ‖Jvec P hL.le i (ev1 r)‖ ≤
      CJJ βB KB εB τ * JJ * CH * (Xs L i ^ (-(3 * τ / 16)) * Real.log (Xs L i)) := by
  refine (Jvec_norm P hL.le i (ev1 r)).trans ?_
  have hH : 0 < Hs L i := by linarith [one_le_Hs hL.le i]
  have hX1 : 1 ≤ Xs L i := one_le_Xs hL.le i
  have hCJJ : 0 ≤ CJJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) :=
    mul_nonneg (CJJ_nonneg P) (rpow_nonneg (by linarith) _)
  calc CJJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) * (Hs L i * ∑ r', |qv L i (ev1 r) r'|)
      ≤ CJJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) *
          (Hs L i * (JJ * (Real.log (Xs L i) / Hs L i * CH))) := by
        gcongr; exact sum_qv_ev1_le hL hg r
    _ = _ := by field_simp

def Bkv (βB KB εB τ L : ℝ) (i : ℕ) : ℝ :=
  CJJ βB KB εB τ * JJ * CH * (Xs L i ^ (-(3 * τ / 16)) * Real.log (Xs L i))

theorem kv_norm {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) {i : ℕ} (hg : Good L i) (r : Fin JJ) :
    ‖kv P hL.le U hU i r‖ ≤ 2 * Bkv βB KB εB τ L i :=
  (Kop_norm U hU _).trans (by unfold Bkv; linarith [Jvec_ev1_norm P hL hg r])

theorem L_gt {Q : ℝ} (hQ : 1 < Q) : 1 < Q ^ (7/20 : ℝ) := one_lt_rpow hQ (by norm_num)

def Sint (L : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈Xs L i⌉₊ ⌈Xs L (i + 1)⌉₊).filter (fun n => ¬ n.Prime)

theorem fixed_exists {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (V : Sp τ →L[ℝ] ℝ) {CV : ℝ} (hV : ‖V‖ ≤ CV)
    {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW C θ D : ℝ}
    (H : LocH W rad CW C θ (Q ^ (7/20 : ℝ))) (hD : 0 ≤ D) (hDC : D ≤ C)
    (hM1 : Summable (fun n => mB C θ (Q ^ (7/20 : ℝ)) n * evw (Q ^ (7/20 : ℝ)) n) ∧
      ∑' n, mB C θ (Q ^ (7/20 : ℝ)) n * evw (Q ^ (7/20 : ℝ)) n ≤ M1c)
    {δ : ℝ} (hshort : ∀ i, ∑ n ∈ Sint (Q ^ (7/20 : ℝ)) i, FixedPoint.maj (2 * C) 0 θ
      (Lnat (Q ^ (7/20 : ℝ))) n ≤ δ * Xs (Q ^ (7/20 : ℝ)) i ^ (-θ) * (2 * Hs (Q ^ (7/20 : ℝ)) i) /
        Real.log (Xs (Q ^ (7/20 : ℝ)) i) ^ 4)
    (hδ : 2 * JJ * CH * δ ≤ D / (64 * JJ))
    (hbig : ∀ i, (CV + kEE d βA KA * M1c) * (2 * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) i) ≤
      rhoB D θ (Q ^ (7/20 : ℝ)) i / 4) :
    ∃ u, InBall (rhoB C θ (Q ^ (7/20 : ℝ))) u ∧ InBall (rhoB D θ (Q ^ (7/20 : ℝ))) u ∧
      Tmap V (kv (JH.of_PK P) (L_gt hQ).le U hU)
        (fun n i r => Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n)
        (Ru W (Q ^ (7/20 : ℝ))) u = u ∧
      (∀ i r, Summable fun n => mB C θ (Q ^ (7/20 : ℝ)) n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n|) ∧
      (∀ i r, ∑' n, mB C θ (Q ^ (7/20 : ℝ)) n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n| ≤
          rhoB C θ (Q ^ (7/20 : ℝ)) i / 2) := by
  set L := Q ^ (7/20 : ℝ)
  have hL : 1 < L := L_gt hQ
  set k := kv (JH.of_PK P) hL.le U hU
  have hC0 : 0 ≤ C := by linarith [H.c1]
  have hJ := JJ_pos
  have hCH := CH_nonneg
  have hQ1 : Q ^ (-(1/50 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hQ.le (by norm_num)
  have hQ0 : 0 ≤ Q ^ (-(1/50 : ℝ)) := rpow_nonneg (by linarith) _
  have hkEE : 0 ≤ kEE d βA KA := by
    have := P.hA.K_nonneg
    have := paperCReflection_nonneg d this P.βA1
    have := paperCTest_nonneg P.hA.K_nonneg
    have := paperFarConst_nonneg d P.hA.K_nonneg P.βA1
    unfold kEE; positivity
  have hCV : 0 ≤ CV := (norm_nonneg _).trans hV
  have hM1c : 0 ≤ M1c := by
    have := two_rpow_lt
    unfold M1c
    have : 0 < 1 - (2:ℝ) ^ (-(1/25 : ℝ)) := by linarith
    positivity
  have hdvsupp : ∀ i r n, n ∉ Finset.Ico ⌈Xs L i⌉₊ ⌈Xs L (i + 1)⌉₊ → Dloc L i (ev1 r) n = 0 := by
    intro i r n hn
    unfold Dloc
    refine indicator_of_notMem (fun h => hn ?_) _
    rw [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.mpr h.1, Nat.lt_ceil.mpr h.2⟩
  have hdvsum : ∀ i r, Summable (fun n => mB C θ L n * |Dloc L i (ev1 r) n|) := by
    intro i r
    refine summable_of_ne_finset_zero (s := Finset.Ico ⌈Xs L i⌉₊ ⌈Xs L (i + 1)⌉₊) fun n hn => ?_
    rw [hdvsupp i r n hn, abs_zero, mul_zero]
  have hdvle : ∀ i r, ∑' n, mB C θ L n * |Dloc L i (ev1 r) n| ≤ rhoB D θ L i / 4 := by
    intro i r
    rw [tsum_eq_sum (s := Finset.Ico ⌈Xs L i⌉₊ ⌈Xs L (i + 1)⌉₊)
      (fun n hn => by rw [hdvsupp i r n hn, abs_zero, mul_zero])]
    have hX2 : 2 ≤ Xs L i := H.L2.le.trans (L_le_Xs hL.le i)
    have hlX : 0 < Real.log (Xs L i) := Real.log_pos (by linarith)
    have hH0 : 0 < Hs L i := by linarith [one_le_Hs hL.le i]
    set B := (JJ:ℝ) * (Real.log (Xs L i) / Hs L i * CH)
    have hB0 : 0 ≤ B := by positivity
    calc ∑ n ∈ Finset.Ico ⌈Xs L i⌉₊ ⌈Xs L (i + 1)⌉₊, mB C θ L n * |Dloc L i (ev1 r) n|
        ≤ ∑ n ∈ Sint L i, FixedPoint.maj (2 * C) 0 θ (Lnat L) n * B := by
          rw [Sint, Finset.sum_filter]
          refine Finset.sum_le_sum fun n _ => ?_
          unfold mB
          split_ifs with h
          · simp
          · exact mul_le_mul_of_nonneg_left (abs_dv_le hL (hg i) r n)
              (FixedPoint.maj_nonneg (by linarith) n)
      _ = (∑ n ∈ Sint L i, FixedPoint.maj (2 * C) 0 θ (Lnat L) n) * B := by rw [Finset.sum_mul]
      _ ≤ (δ * Xs L i ^ (-θ) * (2 * Hs L i) / Real.log (Xs L i) ^ 4) * B :=
          mul_le_mul_of_nonneg_right (hshort i) hB0
      _ = (2 * JJ * CH * δ) * (Xs L i ^ (-θ) * Real.log (Xs L i) ^ (-(3:ℝ))) := by
          simp only [B]
          rw [rpow_neg hlX.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
          field_simp
      _ ≤ D / (64 * JJ) * (Xs L i ^ (-θ) * Real.log (Xs L i) ^ (-(3:ℝ))) :=
          mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = rhoB D θ L i / 4 := by unfold rhoB; field_simp; ring
  have hEvle : ∀ i r n, |Ev P hQ hg n (k i r)| ≤
      kEE d βA KA * evw L n * (2 * Bkv βB KB εB τ L i) := by
    intro i r n
    refine (abs_Ev_le P hQ hg n (k i r)).trans ?_
    have h1 := kv_norm (JH.of_PK P) hL U hU (hg i) r
    have hw := evw_nonneg L n
    calc kEE d βA KA * Q ^ (-(1/50 : ℝ)) * evw L n * ‖k i r‖
        ≤ kEE d βA KA * 1 * evw L n * (2 * Bkv βB KB εB τ L i) := by gcongr
      _ = _ := by ring
  have hpt : ∀ i r n, mB C θ L n * |Ev P hQ hg n (k i r) + Dloc L i (ev1 r) n| ≤
      kEE d βA KA * (2 * Bkv βB KB εB τ L i) * (mB C θ L n * evw L n) +
        mB C θ L n * |Dloc L i (ev1 r) n| := by
    intro i r n
    have hm : 0 ≤ mB C θ L n := mB_nonneg hC0 n
    have h1 := mul_le_mul_of_nonneg_left (abs_add_le (Ev P hQ hg n (k i r)) (Dloc L i (ev1 r) n)) hm
    have h2 := mul_le_mul_of_nonneg_left (hEvle i r n) hm
    nlinarith
  have hs : ∀ i r, Summable fun n => mB C θ L n *
      |Ev P hQ hg n (k i r) + Dloc L i (ev1 r) n| := fun i r =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (mB_nonneg hC0 n) (abs_nonneg _))
      (hpt i r) ((hM1.1.mul_left _).add (hdvsum i r))
  have hρle (i : ℕ) : rhoB D θ L i ≤ rhoB C θ L i := by
    have hX2 : 2 ≤ Xs L i := H.L2.le.trans (L_le_Xs hL.le i)
    have hlX : 0 < Real.log (Xs L i) := Real.log_pos (by linarith)
    unfold rhoB
    gcongr
  have hball (u : ℕ → Fin JJ → ℝ) (hu : InBall (rhoB D θ L) u) : InBall (rhoB C θ L) u :=
    fun i r => (hu i r).trans (hρle i)
  have hρ0 : ∀ i, 0 ≤ rhoB D θ L i := by
    intro i
    have hX2 : 2 ≤ Xs L i := H.L2.le.trans (L_le_Xs hL.le i)
    have hlX : 0 < Real.log (Xs L i) := Real.log_pos (by linarith)
    unfold rhoB
    have : 0 ≤ Xs L i ^ (-θ) := rpow_nonneg (by linarith) _
    have : 0 ≤ Real.log (Xs L i) ^ (-(3:ℝ)) := rpow_nonneg hlX.le _
    have : (0:ℝ) ≤ 16 * JJ := by positivity
    exact div_nonneg (by positivity) this
  have hrow : ∀ i r, ∑' n, mB C θ L n * |Ev P hQ hg n (k i r) + Dloc L i (ev1 r) n| ≤
      rhoB D θ L i / 2 := by
    intro i r
    have hB0 : 0 ≤ 2 * Bkv βB KB εB τ L i := (norm_nonneg _).trans (kv_norm (JH.of_PK P) hL U hU (hg i) r)
    calc ∑' n, mB C θ L n * |Ev P hQ hg n (k i r) + Dloc L i (ev1 r) n|
        ≤ ∑' n, (kEE d βA KA * (2 * Bkv βB KB εB τ L i) * (mB C θ L n * evw L n) +
            mB C θ L n * |Dloc L i (ev1 r) n|) := by
          exact (hs i r).tsum_le_tsum (hpt i r) ((hM1.1.mul_left _).add (hdvsum i r))
      _ = kEE d βA KA * (2 * Bkv βB KB εB τ L i) * ∑' n, mB C θ L n * evw L n +
            ∑' n, mB C θ L n * |Dloc L i (ev1 r) n| := by
          rw [(hM1.1.mul_left _).tsum_add (hdvsum i r), tsum_mul_left]
      _ ≤ kEE d βA KA * (2 * Bkv βB KB εB τ L i) * M1c + rhoB D θ L i / 4 := by
          gcongr
          · exact hM1.2
          · exact hdvle i r
      _ ≤ rhoB D θ L i / 4 + rhoB D θ L i / 4 := by
          gcongr
          have := hbig i
          nlinarith
      _ = rhoB D θ L i / 2 := by ring
  have hseed : ∀ i r, |V (k i r)| ≤ rhoB D θ L i / 2 := by
    intro i r
    have hB0 : 0 ≤ 2 * Bkv βB KB εB τ L i := (norm_nonneg _).trans (kv_norm (JH.of_PK P) hL U hU (hg i) r)
    calc |V (k i r)| ≤ ‖V‖ * ‖k i r‖ := by
          rw [← Real.norm_eq_abs]; exact V.le_opNorm _
      _ ≤ CV * (2 * Bkv βB KB εB τ L i) := by
          gcongr; exact kv_norm (JH.of_PK P) hL U hU (hg i) r
      _ ≤ rhoB D θ L i / 4 := by
          have := hbig i
          have : 0 ≤ kEE d βA KA * M1c * (2 * Bkv βB KB εB τ L i) := by positivity
          nlinarith
      _ ≤ rhoB D θ L i / 2 := by
          have : 0 ≤ rhoB D θ L i := by
            have hX2 : 2 ≤ Xs L i := H.L2.le.trans (L_le_Xs hL.le i)
            have hlX : 0 < Real.log (Xs L i) := Real.log_pos (by linarith)
            unfold rhoB
            have : 0 ≤ Xs L i ^ (-θ) := rpow_nonneg (by linarith) _
            have : 0 ≤ Real.log (Xs L i) ^ (-(3:ℝ)) := rpow_nonneg hlX.le _
            positivity
          linarith
  obtain ⟨u, hu1, hu2⟩ := afp V k _ (Ru W L) (rhoB D θ L) (mB C θ L) hρ0
    (fun u hu n => abs_Ru_le H (hball u hu) n)
    (fun u u' hu hu' t ht hd n => abs_Ru_sub_le H (hball u hu) (hball u' hu') ht
      (fun i r => (hd i r).trans (mul_le_mul_of_nonneg_left (hρle i) ht)) n)
    hs hrow hseed
  exact ⟨u, hball u hu1, hu1, hu2, hs,
    fun i r => (hrow i r).trans (div_le_div_of_nonneg_right (hρle i) (by norm_num))⟩

end Selberg.Positive
