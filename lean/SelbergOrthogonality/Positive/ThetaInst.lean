module

public import SelbergOrthogonality.ShortPrimes.Main
public import SelbergOrthogonality.Radial.Counts
public import SelbergOrthogonality.Positive.Fix
public import SelbergOrthogonality.Positive.VOp
public import SelbergOrthogonality.Positive.Primes
public import SelbergOrthogonality.NearOne.StartSM

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology

namespace Selberg.Positive

theorem theta_global :
    ∃ Cθ : ℝ, ∀ x : ℝ, 1 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * x ^ (51/100 : ℝ) := by
  obtain ⟨B, hB, hθ⟩ := ShortPrimes.theta_bound
  obtain ⟨X, _, hX⟩ := Radial.sl_le_rpow (by norm_num : (0 : ℝ) < 1 / 100) B hB
  have h4 : 0 < Real.log 4 + 1 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 4); linarith
  refine ⟨1 + (Real.log 4 + 1) * max X 1 ^ (49/100 : ℝ), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hp : 0 ≤ x ^ (51/100 : ℝ) := rpow_nonneg hx0.le _
  have hM : 0 ≤ (Real.log 4 + 1) * max X 1 ^ (49/100 : ℝ) * x ^ (51/100 : ℝ) :=
    mul_nonneg (mul_nonneg h4.le (rpow_nonneg (by positivity) _)) hp
  rcases le_total X x with hXx | hxX
  · have hxθ : |Chebyshev.theta x - x| ≤ B * Radial.sl x := hθ x hx0.le
    have hmono := mul_le_mul_of_nonneg_left
      (Radial.sl_mono hx0.le (show x ≤ 3 * x by linarith)) hB
    have hpow := hX x hXx
    rw [show (1 / 2 : ℝ) + 1 / 100 = 51 / 100 by norm_num] at hpow
    rw [add_mul, one_mul]
    linarith only [hxθ, hmono, hpow, hM]
  · have h1 : |Chebyshev.theta x - x| ≤ (Real.log 4 + 1) * x := by
      have := Chebyshev.theta_nonneg x
      have := Chebyshev.theta_le_log4_mul_x hx0.le
      rw [abs_le]; constructor <;> nlinarith
    have h2 : x = x ^ (49/100 : ℝ) * x ^ (51/100 : ℝ) := by
      rw [← rpow_add hx0]; norm_num
    have h3 : x ^ (49/100 : ℝ) ≤ max X 1 ^ (49/100 : ℝ) :=
      rpow_le_rpow hx0.le (hxX.trans (le_max_left _ _)) (by norm_num)
    calc |Chebyshev.theta x - x| ≤ (Real.log 4 + 1) * x := h1
      _ = (Real.log 4 + 1) * x ^ (49/100 : ℝ) * x ^ (51/100 : ℝ) := by rw [mul_assoc, ← h2]
      _ ≤ (Real.log 4 + 1) * max X 1 ^ (49/100 : ℝ) * x ^ (51/100 : ℝ) := by gcongr
      _ ≤ _ := by nlinarith

theorem good_ev : ∀ᶠ L : ℝ in atTop, ∀ i, Good L i := by
  obtain ⟨Cθ, hθ⟩ := theta_global
  exact (good_of_theta hθ).mono fun _ h => h.2

theorem maj_anti {C C0 θ : ℝ} (hC : 0 ≤ C) {L L' : ℕ} (hL : L ≤ L') (n : ℕ) :
    FixedPoint.maj C C0 θ L' n ≤ FixedPoint.maj C C0 θ L n := by
  unfold FixedPoint.maj FixedPoint.mstar
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun p _ => FixedPoint.mloc_nonneg hC _ _) fun p _ => ?_) (rpow_nonneg (Nat.cast_nonneg n) _)
  by_cases hp : p < L'
  · conv_lhs => rw [FixedPoint.mloc]; simp only [hp, ↓reduceIte]
    exact FixedPoint.mloc_nonneg hC _ _
  · have : ¬ p < L := by omega
    simp only [FixedPoint.mloc, hp, this, ↓reduceIte, le_refl]

theorem two_Hs_ev : ∀ᶠ X : ℝ in atTop, 2 * X ^ ex88 ≤ X := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/25)).eventually_ge_atTop 2,
    eventually_gt_atTop 0] with X h2 hX0
  have e : X = X ^ ex88 * X ^ (3/25 : ℝ) := by
    rw [← rpow_add hX0, ex88]; norm_num
  have := rpow_nonneg hX0.le ex88
  calc 2 * X ^ ex88 ≤ X ^ ex88 * X ^ (3/25 : ℝ) := by nlinarith
    _ = X := e.symm

theorem short_ev {C θ κ δ : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ) (hθκ : θ < κ) (hκ : κ < 1 / 1500)
    (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ i, ∑ n ∈ Sint L i, FixedPoint.maj (2 * C) 0 θ (Lnat L) n ≤
      δ * Xs L i ^ (-θ) * (2 * Hs L i) / Real.log (Xs L i) ^ 4 := by
  obtain ⟨L0, -, hL0⟩ := FixedPoint.short_mass (C := 2 * C) (C0 := 0) (by linarith) le_rfl hθ
    hθκ hκ (le_refl (1:ℝ)) δ hδ
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp two_Hs_ev
  filter_upwards [eventually_ge_atTop (L0 : ℝ), eventually_ge_atTop X2,
    eventually_ge_atTop (1:ℝ)] with L hL0' hL2 hL1 i
  have hX1 : 1 ≤ Xs L i := one_le_Xs hL1 i
  have hLX : L ≤ Xs L i := L_le_Xs hL1 i
  have hH1 : 1 ≤ Hs L i := one_le_Hs hL1 i
  refine (Finset.sum_le_sum fun n _ => maj_anti (C := 2 * C) (by linarith)
    (Nat.floor_le_ceil L) n).trans ?_
  refine hL0 ⌊L⌋₊ (Nat.le_floor hL0') (Xs L i) (2 * Hs L i)
    ((Nat.floor_le (by linarith)).trans hLX) ?_ (hX2 _ (hL2.trans hLX)) (Sint L i) ?_
  · have : Xs L i ^ (0.3 : ℝ) ≤ Hs L i :=
      rpow_le_rpow_of_exponent_le hX1 (by norm_num [ex88])
    rw [div_one]; linarith
  · intro n hn
    simp only [Sint, Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine ⟨Nat.ceil_le.mp h1, ?_, h3⟩
    have := (Nat.lt_ceil.mp h2).le
    rw [Xs_succ] at this
    linarith

theorem big_ev (A B C τ : ℝ) (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ X : ℝ in atTop, A * (2 * (B * (X ^ (-(3 * τ / 16)) * Real.log X))) ≤
      C * X ^ (-(τ / 8)) * Real.log X ^ (-(3:ℝ)) / (16 * JJ) / 4 := by
  have hJ := JJ_pos
  set M := 128 * JJ * |A * B| / C + 1
  have hM : 0 < M := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by positivity : 0 < τ / 16)).bound
    (inv_pos.mpr hM)
  filter_upwards [hlo, eventually_ge_atTop (Real.exp 1)] with X hX hXe
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hl1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hl0 : 0 < Real.log X := by linarith
  have ha : 0 < X ^ (-(τ / 8)) := rpow_pos_of_pos hX0 _
  have hb : 0 < X ^ (τ / 16) := rpow_pos_of_pos hX0 _
  have e1 : X ^ (-(3 * τ / 16)) = X ^ (-(τ / 8)) / X ^ (τ / 16) := by
    rw [← rpow_sub hX0]; congr 1; ring
  have e2 : Real.log X ^ (-(3:ℝ)) = (Real.log X ^ 3)⁻¹ := by
    rw [rpow_neg hl0.le]; norm_cast
  have h4 : Real.log X ^ 4 ≤ M⁻¹ * X ^ (τ / 16) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hl0.le _),
      abs_of_nonneg hb.le] at hX
    have e4 : Real.log X ^ (4:ℝ) = Real.log X ^ 4 := by norm_cast
    rwa [e4] at hX
  have hCM : 128 * JJ * |A * B| * M⁻¹ ≤ C := by
    rw [mul_inv_le_iff₀ hM]
    have : C * M = 128 * JJ * |A * B| + C := by
      simp only [M]; field_simp
    linarith
  have key : 128 * JJ * |A * B| * Real.log X ^ 4 ≤ C * X ^ (τ / 16) := by
    calc 128 * JJ * |A * B| * Real.log X ^ 4
        ≤ 128 * JJ * |A * B| * (M⁻¹ * X ^ (τ / 16)) := by gcongr
      _ = (128 * JJ * |A * B| * M⁻¹) * X ^ (τ / 16) := by ring
      _ ≤ C * X ^ (τ / 16) := by gcongr
  rw [e1, e2]
  set l := Real.log X
  set a := X ^ (-(τ / 8))
  set b := X ^ (τ / 16)
  have hfac : 0 ≤ a / (64 * JJ * l ^ 3 * b) := by positivity
  calc A * (2 * (B * (a / b * l))) ≤ |A * B| * (2 * a * l / b) := by
        have : A * (2 * (B * (a / b * l))) = (A * B) * (2 * a * l / b) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = (128 * JJ * |A * B| * l ^ 4) * (a / (64 * JJ * l ^ 3 * b)) := by
        field_simp; ring
    _ ≤ (C * b) * (a / (64 * JJ * l ^ 3 * b)) := mul_le_mul_of_nonneg_right key hfac
    _ = C * a * (l ^ 3)⁻¹ / (16 * JJ) / 4 := by
        field_simp; ring

theorem hbig_ev (A βB KB εB τ C : ℝ) (hC : 0 < C) (hτ : 0 < τ) :
    ∀ᶠ L : ℝ in atTop, ∀ i, A * (2 * Bkv βB KB εB τ L i) ≤ rhoB C (τ / 8) L i / 4 := by
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (big_ev A (CJJ βB KB εB τ * JJ * CH) C τ hC hτ)
  filter_upwards [eventually_ge_atTop X1, eventually_ge_atTop (1:ℝ)] with L hL hL1 i
  have := hX1 _ (hL.trans (L_le_Xs hL1 i))
  unfold Bkv rhoB
  exact this

theorem small_ev (M : ℝ) : ∀ᶠ Q : ℝ in atTop, M * Q ^ (-(1/50 : ℝ)) ≤ 1/2 := by
  have h : Tendsto (fun Q : ℝ => M * Q ^ (-(1/50 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/50)).const_mul M
  exact h.eventually (ge_mem_nhds (by norm_num))

def FixOut {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) (C θ Q : ℝ)
    (W : ℕ → ℝ → PowerSeries ℂ) : Prop :=
  ∃ hQ : 1 < Q, ∃ hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i, ∃ U : Sp τ →L[ℝ] Sp τ, ∃ hU : ‖U‖ ≤ 1/2,
    (∀ f : Sp τ, (U f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f) ∧
    ∃ V : Sp τ →L[ℝ] ℝ,
      (∀ (f : ℝ → ℝ) (hf : SpOK τ f), V (Sp.mk f hf) = ∫ x in Ioi 0, Vfun d Q τ x * f x) ∧
    ∃ u : ℕ → Fin JJ → ℝ, InBall (rhoB C θ (Q ^ (7/20 : ℝ))) u ∧
      Tmap V (kv (JH.of_PK P) (L_gt hQ).le U hU)
        (fun n i r => Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n)
        (Ru W (Q ^ (7/20 : ℝ))) u = u ∧
      (∀ i r, Summable fun n => mB C θ (Q ^ (7/20 : ℝ)) n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n|) ∧
      (∀ i r, ∑' n, mB C θ (Q ^ (7/20 : ℝ)) n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n| ≤ rhoB C θ (Q ^ (7/20 : ℝ)) i / 2) ∧
      ∀ p : ℕ, Q ^ (7/20 : ℝ) ≤ p →
        |cu (Q ^ (7/20 : ℝ)) u p| ≤ (p : ℝ) ^ (-θ) * (C * Real.log p ^ (-(3 : ℝ)))

theorem fix_ev {d : ℕ} (hd : 3 ≤ d) {εA βA KA εB βB KB τ C θ : ℝ} (hτ : 0 < τ)
    (hτd : τ ≤ 1 / (2 * d)) (hθτ : θ = τ / 8) (hθ : θ < 1 / 1500) (hC : 1 ≤ C) :
    ∀ᶠ Q : ℝ in atTop, ∀ (cA : ℕ → ℝ) (ρA : ℝ → ℝ) (cB : ℕ → ℝ) (ρB : ℝ → ℝ)
      (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) (W : ℕ → ℝ → PowerSeries ℂ) (rad : ℕ → ℝ)
      (CW : ℝ), LocH W rad CW C θ (Q ^ (7/20 : ℝ)) → FixOut P C θ Q W := by
  subst hθτ
  obtain ⟨CV, hCV0, hVb⟩ := Vfun_bound hd hτ.le hτd
  have hθ0 : 0 ≤ τ / 8 := by positivity
  obtain ⟨L1, hL1⟩ := mass_ev hC hθ0 (show τ / 8 < (τ / 8 + 1 / 1500) / 2 by linarith)
    (show (τ / 8 + 1 / 1500) / 2 < 1 / 1500 by linarith)
  have hJ := JJ_pos
  have hCH := CH_nonneg
  have hδ0 : 0 < C / (128 * JJ * JJ * (CH + 1)) := by
    have : (0:ℝ) < C := by linarith
    positivity
  have hδ : 2 * JJ * CH * (C / (128 * JJ * JJ * (CH + 1))) ≤ C / (64 * JJ) := by
    calc 2 * JJ * CH * (C / (128 * JJ * JJ * (CH + 1))) = C / (64 * JJ) * (CH / (CH + 1)) := by
          field_simp; ring
      _ ≤ C / (64 * JJ) := mul_le_of_le_one_right (by positivity)
          (by rw [div_le_one (by positivity)]; linarith)
  have hLev : ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧ (∀ i, Good L i) ∧
      (Summable (fun n => mB C (τ / 8) L n * evw L n) ∧ ∑' n, mB C (τ / 8) L n * evw L n ≤ M1c) ∧
      (∀ i, ∑ n ∈ Sint L i, FixedPoint.maj (2 * C) 0 (τ / 8) (Lnat L) n ≤
        C / (128 * JJ * JJ * (CH + 1)) * Xs L i ^ (-(τ / 8)) * (2 * Hs L i) /
          Real.log (Xs L i) ^ 4) ∧
      ∀ i, (CV + kEE d βA KA * M1c) * (2 * Bkv βB KB εB τ L i) ≤ rhoB C (τ / 8) L i / 4 := by
    filter_upwards [eventually_ge_atTop (2:ℝ), good_ev, eventually_ge_atTop (L1 : ℝ),
      short_ev hC hθ0 (show τ / 8 < (τ / 8 + 1 / 1500) / 2 by linarith)
        (show (τ / 8 + 1 / 1500) / 2 < 1 / 1500 by linarith) hδ0,
      hbig_ev (CV + kEE d βA KA * M1c) βB KB εB τ C (by linarith) hτ] with L h2 hg hL hs hb
    refine ⟨h2, hg, hL1 L h2 ?_, hs, hb⟩
    exact_mod_cast hL.trans (Lnat_ge (by linarith))
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/20)).eventually hLev,
    eventually_gt_atTop (1:ℝ), small_ev (paperUConst d βA KA εB βB KB τ)]
    with Q ⟨hL2, hg, hM1, hshort, hbig⟩ hQ hUs cA ρA cB ρB P W rad CW H
  obtain ⟨U, hUf, hUn⟩ := paperExists_U P hQ hg
  have hU : ‖U‖ ≤ 1/2 := hUn.trans hUs
  have hQ0 : 0 < Q := by linarith
  obtain ⟨u, hu, -, hfix, hrow, hrowle⟩ := fixed_exists P hQ hg U hU (Vop hd hQ0 hτ.le (hVb Q hQ0))
    (Vop_norm hd hQ0 hτ.le hCV0 (hVb Q hQ0)) H (show 0 ≤ C by linarith) le_rfl hM1 hshort hδ hbig
  refine ⟨hQ, hg, U, hU, hUf, Vop hd hQ0 hτ.le (hVb Q hQ0),
    fun f hf => Vop_mk hd hQ0 hτ.le _ hf, u, hu, hfix, hrow, hrowle, fun p hp => ?_⟩
  exact (abs_cu_le (by linarith) hu hp).trans
    (rhoB_le (by linarith) hθ0 (by linarith) hL2 hp)

end Selberg.Positive
