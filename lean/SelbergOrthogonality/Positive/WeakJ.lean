module

public import SelbergOrthogonality.Positive.WeakSA

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set Finset
open scoped Topology

namespace Selberg.Positive

theorem measurable_Dfun (L : ℝ) (g : ℝ → ℝ) : Measurable (Dfun L g) := by
  unfold Dfun
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  let G : ℝ × ℕ → ℝ := fun p => Dz L p.2 (zm L p.2 g) p.1
  have hG : Measurable G := measurable_from_prod_countable_left fun i => by
    show Measurable fun x => Dz L i (zm L i g) x
    exact measurable_Dz L i _
  have he : (fun x => Dz L (idx L x) (zm L (idx L x) g) x) = G ∘ fun x => (x, idx L x) := rfl
  rw [he]
  exact hG.comp (measurable_id.prodMk (measurable_idx L))

theorem integrableOn_of_supp {Z : ℝ} {F : ℝ → ℝ} (hZ : 0 < Z) (hc : ContinuousOn F (Ioi 0))
    (hs : ∀ x, x < Z ∨ 4 * Z < x → F x = 0) : IntegrableOn F (Ioi 0) := by
  have h1 : IntegrableOn F (Icc Z (4 * Z)) :=
    (hc.mono fun x hx => lt_of_lt_of_le hZ hx.1).integrableOn_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun x hx => hs x ?_
  have : ¬ (Z ≤ x ∧ x ≤ 4 * Z) := hx.2
  rw [not_and_or, not_le, not_le] at this
  exact this

theorem test_integrableOn {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0)) : IntegrableOn (fun x => φ x * f x) (Ioi 0) :=
  integrableOn_of_supp hZ (hφ.mul (hf.continuous hZ).continuousOn) fun x hx => by
    rw [hf.supp x hx, mul_zero]

theorem Hs_rpow_le {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (i : ℕ) :
    Hs L i * Xs L i ^ (-(1 + δ)) ≤ 2 ^ (1 + δ) / δ * (Xs L i ^ (-δ) - Xs L (i + 1) ^ (-δ)) := by
  have hX1 := one_le_Xs hL i
  have hX0 : 0 < Xs L i := by linarith
  have hlt := Xs_lt_succ hL i
  have hX2 := Xs_succ_le hL i
  have hY0 : 0 < Xs L (i + 1) := by linarith
  have h0 : (0:ℝ) ∉ uIcc (Xs L i) (Xs L (i + 1)) := by
    rw [uIcc_of_le hlt.le]; intro h; linarith [h.1]
  have hint : ∫ x in Xs L i..Xs L (i + 1), x ^ (-(1 + δ)) =
      (Xs L i ^ (-δ) - Xs L (i + 1) ^ (-δ)) / δ := by
    rw [integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩), show -(1 + δ) + 1 = -δ by ring,
      div_neg, ← neg_div, neg_sub]
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + δ))) (uIcc (Xs L i) (Xs L (i + 1))) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (fun h => h0 (h ▸ hx))
  have hlow : (Xs L (i + 1) - Xs L i) * Xs L (i + 1) ^ (-(1 + δ)) ≤
      ∫ x in Xs L i..Xs L (i + 1), x ^ (-(1 + δ)) := by
    have := intervalIntegral.integral_mono_on hlt.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Xs L (i + 1) ^ (-(1 + δ))) volume _ _)
      hcont.intervalIntegrable
      (fun x hx => rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hH : Xs L (i + 1) - Xs L i = Hs L i := by rw [Xs_succ]; ring
  have h2 : Xs L i ^ (-(1 + δ)) ≤ 2 ^ (1 + δ) * Xs L (i + 1) ^ (-(1 + δ)) := by
    have a : (2 * Xs L i) ^ (-(1 + δ)) ≤ Xs L (i + 1) ^ (-(1 + δ)) :=
      rpow_le_rpow_of_nonpos hY0 hX2 (by linarith)
    rw [mul_rpow (by norm_num) hX0.le, rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at a
    have h2p : 0 < (2:ℝ) ^ (1 + δ) := by positivity
    have := mul_le_mul_of_nonneg_left a h2p.le
    rwa [← mul_assoc, mul_inv_cancel₀ h2p.ne', one_mul] at this
  have hHn : 0 ≤ Hs L i := by linarith [one_le_Hs hL i]
  calc Hs L i * Xs L i ^ (-(1 + δ)) ≤ Hs L i * (2 ^ (1 + δ) * Xs L (i + 1) ^ (-(1 + δ))) :=
        mul_le_mul_of_nonneg_left h2 hHn
    _ = 2 ^ (1 + δ) * ((Xs L (i + 1) - Xs L i) * Xs L (i + 1) ^ (-(1 + δ))) := by rw [hH]; ring
    _ ≤ 2 ^ (1 + δ) * ((Xs L i ^ (-δ) - Xs L (i + 1) ^ (-δ)) / δ) := by
        rw [← hint]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring

theorem summable_Hs {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) :
    Summable (fun i => Hs L i * Xs L i ^ (-(1 + δ))) := by
  have hb0 : ∀ i, 0 ≤ Xs L i ^ (-δ) - Xs L (i + 1) ^ (-δ) := fun i => by
    have := rpow_le_rpow_of_nonpos (by linarith [one_le_Xs hL i]) (Xs_lt_succ hL i).le
      (by linarith : -δ ≤ 0)
    linarith
  have hbs : Summable (fun i => Xs L i ^ (-δ) - Xs L (i + 1) ^ (-δ)) := by
    refine summable_of_sum_range_le hb0 (c := Xs L 0 ^ (-δ)) fun n => ?_
    rw [Finset.sum_range_sub']
    have : 0 ≤ Xs L n ^ (-δ) := rpow_nonneg (by linarith [one_le_Xs hL n]) _
    linarith
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => Hs_rpow_le hL hδ i) (hbs.mul_left _)
  exact mul_nonneg (by linarith [one_le_Hs hL i]) (rpow_nonneg (by linarith [one_le_Xs hL i]) _)

theorem zm_sum_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) {g : ℝ → ℝ} {Cg β : ℝ}
    (hCg : 0 ≤ Cg) (hβ : β < 1) (hdec : ∀ y : ℝ, 1 ≤ y → |g y| ≤ Cg * y ^ (-(1 - β))) :
    ∑ r, |zm L i g r| ≤
      JJ * (1 + epsH) * Cg / Real.log (Xs L i) * (Hs L i * Xs L i ^ (-(1 - β))) := by
  have hX1 := one_le_Xs hL.le i
  have hX0 : 0 < Xs L i := by linarith
  have hS0 : 0 ≤ Cg * Xs L i ^ (-(1 - β)) := by positivity
  have h := sum_abs_zm_le hL hg hS0 (g := g) fun p hp => by
    obtain ⟨_, hp1, _⟩ := mem_primesIn.mp hp
    refine (hdec p (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hCg)
    exact rpow_le_rpow_of_nonpos hX0 hp1 (by linarith)
  refine h.trans (le_of_eq ?_)
  ring

theorem summable_zw {L : ℝ} (hL : 1 < L) (hg : ∀ i, Good L i) {g : ℝ → ℝ} {Cg β : ℝ}
    (hCg : 0 ≤ Cg) (hβ : β < 1) (hdec : ∀ y : ℝ, 1 ≤ y → |g y| ≤ Cg * y ^ (-(1 - β)))
    {w : ℕ → ℝ} {Cw θ : ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ Cw * (Xs L i ^ (-θ) * Real.log (Xs L i))) (hβθ : β < θ) :
    Summable (fun p : ℕ × Fin JJ => |zm L p.1 g p.2| * w p.1) := by
  have hnn : ∀ p : ℕ × Fin JJ, 0 ≤ |zm L p.1 g p.2| * w p.1 := fun p =>
    mul_nonneg (abs_nonneg _) (hw0 _)
  refine (summable_prod_of_nonneg hnn).mpr ⟨fun i => Summable.of_finite, ?_⟩
  simp only [tsum_fintype]
  have hs := (summable_Hs hL.le (show 0 < θ - β by linarith)).mul_left
    ((JJ:ℝ) * (1 + epsH) * Cg * Cw)
  refine Summable.of_nonneg_of_le (fun i => Finset.sum_nonneg fun r _ => hnn (i, r)) (fun i => ?_) hs
  rw [← Finset.sum_mul]
  have hX1 := one_le_Xs hL.le i
  have hX0 : 0 < Xs L i := by linarith
  have hlog : 0 < Real.log (Xs L i) := Real.log_pos (lt_of_lt_of_le hL (L_le_Xs hL.le i))
  have h1 := zm_sum_le hL (hg i) hCg hβ hdec
  have he := epsH_pos
  have hH := one_le_Hs hL.le i
  calc (∑ r, |zm L i g r|) * w i ≤
        (JJ * (1 + epsH) * Cg / Real.log (Xs L i) * (Hs L i * Xs L i ^ (-(1 - β)))) *
          (Cw * (Xs L i ^ (-θ) * Real.log (Xs L i))) :=
        mul_le_mul h1 (hw i) (hw0 i) (by positivity)
    _ = JJ * (1 + epsH) * Cg * Cw * (Hs L i * Xs L i ^ (-(1 + (θ - β)))) := by
        rw [show -(1 + (θ - β)) = -(1 - β) + -θ by ring, rpow_add hX0]
        field_simp

theorem summable_cu {L : ℝ} (hL : 1 < L) {u : ℕ → Fin JJ → ℝ} {ρ : ℕ → ℝ} (hu : InBall ρ u)
    {Cρ θ : ℝ} (hCρ : 0 ≤ Cρ) (hρ : ∀ i, ρ i ≤ Cρ * Xs L i ^ (-θ)) (hθ0 : 0 ≤ θ)
    {g : ℝ → ℝ} {Cg β : ℝ} (hCg : 0 ≤ Cg) (hdec : ∀ y : ℝ, 1 ≤ y → |g y| ≤ Cg * y ^ (-(1 - β)))
    (hβθ : β < θ) :
    Summable (fun n : ℕ => if n.Prime ∧ L ≤ n then cu L u n * g n else 0) := by
  set C := (JJ:ℝ) * Cρ * 2 ^ θ * Cg with hC
  have hC0 : 0 ≤ C := by positivity
  refine Summable.of_norm_bounded
    ((Real.summable_nat_rpow.mpr (show -(1 + (θ - β)) < -1 by linarith)).mul_left C) fun n => ?_
  rw [Real.norm_eq_abs]
  split_ifs with hn
  · obtain ⟨_, hLn⟩ := hn
    have hn0 : (0:ℝ) < n := by linarith
    obtain ⟨h1, h2⟩ := idx_spec hL.le hLn
    have hX0 : 0 < Xs L (idx L n) := by linarith [one_le_Xs hL.le (idx L n)]
    have hv := vv_mem hL.le h1 h2.le
    have hρi : 0 ≤ ρ (idx L n) := (abs_nonneg _).trans (hu _ ⟨0, by norm_num [JJ]⟩)
    have hcu : |cu L u n| ≤ JJ * ρ (idx L n) := by
      simp only [cu, hLn, ↓reduceIte]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin JJ, |u (idx L n) r * vv L (idx L n) n ^ (r : ℕ)| ≤ ∑ r : Fin JJ, ρ (idx L n) :=
            Finset.sum_le_sum fun r _ => by
              rw [abs_mul, abs_pow, abs_of_nonneg hv.1]
              calc |u (idx L n) r| * vv L (idx L n) n ^ (r : ℕ) ≤ |u (idx L n) r| * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one₀ hv.1 hv.2) (abs_nonneg _)
                _ ≤ ρ (idx L n) := by rw [mul_one]; exact hu _ r
        _ = JJ * ρ (idx L n) := by simp
    have hXn : (n:ℝ) / 2 ≤ Xs L (idx L n) := by
      have := Xs_succ_le hL.le (idx L n); linarith
    have hρn : ρ (idx L n) ≤ Cρ * 2 ^ θ * (n:ℝ) ^ (-θ) := by
      refine (hρ _).trans ?_
      have a : Xs L (idx L n) ^ (-θ) ≤ ((n:ℝ) / 2) ^ (-θ) :=
        rpow_le_rpow_of_nonpos (by positivity) hXn (by linarith)
      have b : ((n:ℝ) / 2) ^ (-θ) = 2 ^ θ * (n:ℝ) ^ (-θ) := by
        rw [div_rpow hn0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
      rw [b] at a
      calc Cρ * Xs L (idx L n) ^ (-θ) ≤ Cρ * (2 ^ θ * (n:ℝ) ^ (-θ)) := mul_le_mul_of_nonneg_left a hCρ
        _ = _ := by ring
    have hgn := hdec n (by linarith)
    rw [abs_mul]
    calc |cu L u n| * |g n| ≤ (JJ * (Cρ * 2 ^ θ * (n:ℝ) ^ (-θ))) * (Cg * (n:ℝ) ^ (-(1 - β))) :=
          mul_le_mul (hcu.trans (mul_le_mul_of_nonneg_left hρn (by positivity))) hgn
            (abs_nonneg _) (by positivity)
      _ = C * (n:ℝ) ^ (-(1 + (θ - β))) := by
          rw [show -(1 + (θ - β)) = -θ + -(1 - β) by ring, rpow_add hn0, hC]; ring
  · rw [abs_zero]; positivity

theorem rhoB_le_Xs {C θ L : ℝ} (hC : 0 ≤ C) (hL : 1 < L) (i : ℕ) :
    rhoB C θ L i ≤ C / (16 * JJ) * Real.log L ^ (-(3:ℝ)) * Xs L i ^ (-θ) := by
  unfold rhoB
  have := JJ_pos
  have hX : 0 < Xs L i := by linarith [one_le_Xs hL.le i]
  have hl : 0 < Real.log L := Real.log_pos hL
  have hlX : Real.log L ≤ Real.log (Xs L i) := Real.log_le_log (by linarith) (L_le_Xs hL.le i)
  have h3 : Real.log (Xs L i) ^ (-(3:ℝ)) ≤ Real.log L ^ (-(3:ℝ)) :=
    rpow_le_rpow_of_nonpos hl hlX (by norm_num)
  have hp : 0 ≤ C * Xs L i ^ (-θ) / (16 * JJ) := by positivity
  calc C * Xs L i ^ (-θ) * Real.log (Xs L i) ^ (-(3:ℝ)) / (16 * JJ) =
        C * Xs L i ^ (-θ) / (16 * JJ) * Real.log (Xs L i) ^ (-(3:ℝ)) := by ring
    _ ≤ C * Xs L i ^ (-θ) / (16 * JJ) * Real.log L ^ (-(3:ℝ)) :=
        mul_le_mul_of_nonneg_left h3 hp
    _ = _ := by ring

theorem rhoB_le_log {C θ L : ℝ} (hC : 0 ≤ C) (hL : 1 < L) (i : ℕ) :
    rhoB C θ L i ≤ C / (16 * JJ) * Real.log L ^ (-(3:ℝ)) / Real.log L *
      (Xs L i ^ (-θ) * Real.log (Xs L i)) := by
  have := JJ_pos
  have hX : 0 < Xs L i := by linarith [one_le_Xs hL.le i]
  have hl : 0 < Real.log L := Real.log_pos hL
  have hlX : Real.log L ≤ Real.log (Xs L i) := Real.log_le_log (by linarith) (L_le_Xs hL.le i)
  have hc : 0 ≤ C / (16 * JJ) * Real.log L ^ (-(3:ℝ)) * Xs L i ^ (-θ) := by positivity
  refine (rhoB_le_Xs hC hL i).trans ?_
  have e : C / (16 * JJ) * Real.log L ^ (-(3:ℝ)) / Real.log L * (Xs L i ^ (-θ) * Real.log (Xs L i)) =
      C / (16 * JJ) * Real.log L ^ (-(3:ℝ)) * Xs L i ^ (-θ) * (Real.log (Xs L i) / Real.log L) := by
    field_simp
  rw [e]
  exact le_mul_of_one_le_right hc ((one_le_div hl).mpr hlX)

theorem test_summables {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ)
    {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z) {L : ℝ} (hL : 1 < L)
    (hg : ∀ i, Good L i) {C θ : ℝ} (hC : 0 ≤ C) (hβθ : βA < θ) (hβτ : βA < 3 * τ / 16)
    {u : ℕ → Fin JJ → ℝ} (hu : InBall (rhoB C θ L) u) :
    Summable (fun p : ℕ × Fin JJ => |zm L p.1 (SB cA ρA f) p.2| * Bkv βB KB εB τ L p.1) ∧
      Summable (fun p : ℕ × Fin JJ => |zm L p.1 (SB cA ρA f) p.2| * rhoB C θ L p.1) ∧
      Summable (fun p : ℕ × Fin JJ => zm L p.1 (SB cA ρA f) p.2 * u p.1 p.2) ∧
      Summable (fun n : ℕ => if n.Prime ∧ L ≤ n then cu L u n * SB cA ρA f n else 0) := by
  have hK := P.hA.K_nonneg
  have hN := hf.N_nonneg
  have hβ0 := P.βA0
  have hβ1 : βA < 1 := by linarith [P.βA1]
  have h1β : 0 < 1 - βA := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hCg : 0 ≤ 5 * KA * N / (1 - βA) * (1 + 5 * Z) ^ 2 := by positivity
  have hdec : ∀ y : ℝ, 1 ≤ y → |SB cA ρA f y| ≤
      5 * KA * N / (1 - βA) * (1 + 5 * Z) ^ 2 * y ^ (-(1 - βA)) :=
    fun y hy => SB_test_decay P.hA hβ0 hβ1 hf hZ hy
  have hJ := CJJ_nonneg (JH.of_PK P)
  have hJJ := JJ_pos
  have hCH := CH_nonneg
  have hB0 : ∀ i, 0 ≤ Bkv βB KB εB τ L i := fun i => by
    unfold Bkv
    have : 0 < Xs L i := by linarith [one_le_Xs hL.le i]
    have : 0 ≤ Real.log (Xs L i) := Real.log_nonneg (one_le_Xs hL.le i)
    positivity
  have hs1 := summable_zw hL hg hCg hβ1 hdec hB0 (fun i => le_of_eq rfl) hβτ
  have hρ0 : ∀ i, 0 ≤ rhoB C θ L i := fun i => by
    unfold rhoB
    have : 0 < Xs L i := by linarith [one_le_Xs hL.le i]
    have : 0 < Real.log (Xs L i) := Real.log_pos (by linarith [L_le_Xs hL.le i])
    positivity
  have hs2 := summable_zw hL hg hCg hβ1 hdec hρ0 (rhoB_le_log hC hL) hβθ
  refine ⟨hs1, hs2, ?_, summable_cu hL hu (by have := Real.log_pos hL; positivity)
    (rhoB_le_Xs hC hL) hθ0 hCg hdec hβθ⟩
  refine Summable.of_norm_bounded hs2 fun p => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hu p.1 p.2) (abs_nonneg _)

end Selberg.Positive
