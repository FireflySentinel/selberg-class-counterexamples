module

public import SelbergOrthogonality.Positive.WeakMaster
public import SelbergOrthogonality.Positive.WeakD
public import SelbergOrthogonality.Positive.R0Base

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Selberg.Positive

def Jz {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ} (hL : 1 ≤ L)
    (z : ℕ → Fin JJ → ℝ) : Sp τ :=
  ∑' p : ℕ × Fin JJ, z p.1 p.2 • Jvec P hL p.1 (ev1 p.2)

theorem hasSum_Jz {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (hg : ∀ i, Good L i) (z : ℕ → Fin JJ → ℝ)
    (hsum : Summable fun p : ℕ × Fin JJ => |z p.1 p.2| * Bkv βB KB εB τ L p.1) :
    HasSum (fun p : ℕ × Fin JJ => z p.1 p.2 • Jvec P hL.le p.1 (ev1 p.2)) (Jz P hL.le z) := by
  refine (Summable.of_norm_bounded hsum fun p => ?_).hasSum
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Jvec_ev1_norm P hL (hg p.1) p.2) (abs_nonneg _)

theorem Kz_eq {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (hg : ∀ i, Good L i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (z : ℕ → Fin JJ → ℝ) (hsum : Summable fun p : ℕ × Fin JJ => |z p.1 p.2| * Bkv βB KB εB τ L p.1) :
    Kz P hL.le U hU z = Kop U hU (Jz P hL.le z) := by
  have h := (hasSum_Jz P hL hg z hsum).mapL (Kop U hU)
  refine (hasSum_Kz P hL hg U hU z hsum).unique ?_
  have he : (fun p : ℕ × Fin JJ => z p.1 p.2 • kv P hL.le U hU p.1 p.2) =
      fun p => Kop U hU (z p.1 p.2 • Jvec P hL.le p.1 (ev1 p.2)) :=
    funext fun p => by rw [map_smul]; rfl
  rw [he]
  exact h

theorem Jz_ae {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (hg : ∀ i, Good L i) (g : ℝ → ℝ)
    (hsum : Summable fun p : ℕ × Fin JJ => |zm L p.1 g p.2| * Bkv βB KB εB τ L p.1) {T : ℝ → ℝ}
    (hT : ∀ᵐ x ∂(volume.restrict (Ioi L)), Tendsto (fun j => ∑ i ∈ Finset.range j,
        SB cB ρB (DlocIoc L i (zm L i g)) x) atTop (𝓝 (T x))) :
    (Jz P hL.le (fun i r => zm L i g r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi L).indicator T := by
  have hS := hasSum_Jz P hL hg (fun i r => zm L i g r) hsum
  have hst : Tendsto (fun j : ℕ => Finset.range j ×ˢ (Finset.univ : Finset (Fin JJ))) atTop
      atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) (fun p => ⟨p.1 + 1, ?_⟩)
    · exact Finset.product_subset_product (Finset.range_mono hab) le_rfl
    · simp
  have hTS := hS.comp hst
  have hpart : ∀ j, ∑ p ∈ Finset.range j ×ˢ (Finset.univ : Finset (Fin JJ)),
      zm L p.1 g p.2 • Jvec P hL.le p.1 (ev1 p.2) =
        ∑ i ∈ Finset.range j, Jvec P hL.le i (zm L i g) := fun j => by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Jvec_sum_ev1 P hL.le i _
  have hcoe : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), ∀ j,
      (∑ p ∈ Finset.range j ×ˢ (Finset.univ : Finset (Fin JJ)),
        zm L p.1 g p.2 • Jvec P hL.le p.1 (ev1 p.2) : Sp τ) x =
        ∑ i ∈ Finset.range j, Jf L cB ρB i (zm L i g) x := by
    rw [ae_all_iff]
    intro j
    have hJ : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), ∀ i,
        (Jvec P hL.le i (zm L i g) : ℝ → ℝ) x = Jf L cB ρB i (zm L i g) x := by
      rw [ae_all_iff]
      exact fun i => Jvec_ae P hL.le i _
    filter_upwards [Sp.coe_sum (Finset.range j) (fun i => Jvec P hL.le i (zm L i g)), hJ]
      with x h1 h2
    rw [hpart, h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hTS).exists_seq_tendsto_ae
  have hae' := (ac_wμ τ).ae_le hae
  have hT' : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), L < x →
      Tendsto (fun j => ∑ i ∈ Finset.range j, SB cB ρB (DlocIoc L i (zm L i g)) x) atTop
        (𝓝 (T x)) :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp hT)
  filter_upwards [hae', hcoe, hT'] with x h1 h2 h3
  have hlim : Tendsto (fun j => ∑ i ∈ Finset.range j, Jf L cB ρB i (zm L i g) x) atTop
      (𝓝 ((Ioi L).indicator T x)) := by
    by_cases hxL : L < x
    · rw [indicator_of_mem (show x ∈ Ioi L from hxL)]
      refine (h3 hxL).congr fun j => Finset.sum_congr rfl fun i _ => ?_
      rw [Jf, indicator_of_mem (show x ∈ Ioi L from hxL)]
    · rw [indicator_of_notMem (show x ∉ Ioi L from hxL)]
      have hz : ∀ j, ∑ i ∈ Finset.range j, Jf L cB ρB i (zm L i g) x = 0 := fun j =>
        Finset.sum_eq_zero fun i _ => by
          rw [Jf, indicator_of_notMem (show x ∉ Ioi L from hxL)]
      simp only [hz]
      exact tendsto_const_nhds
  have h1' : Tendsto (fun k => ∑ i ∈ Finset.range (ns k), Jf L cB ρB i (zm L i g) x) atTop
      (𝓝 ((Jz P hL.le (fun i r => zm L i g r) : Sp τ) x)) := h1.congr fun k => h2 (ns k)
  exact tendsto_nhds_unique h1' (hlim.comp hns.tendsto_atTop)

theorem Jz_test_ae {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (hg : ∀ i, Good L i) {f : ℝ → ℝ} (hfm : Measurable f)
    (hsum : Summable fun p : ℕ × Fin JJ => |zm L p.1 (SB cA ρA f) p.2| * Bkv βB KB εB τ L p.1)
    (hSBSA : ∀ x, L < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => SB cA ρA f (m * x))) atTop (𝓝 (f x)))
    (hint : IntegrableOn (fun y => |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ (-τ) *
      gS L τ βB εB y) (Ioi 0)) :
    (Jz (JH.of_PK P) hL.le (fun i r => zm L i (SB cA ρA f) r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi L).indicator (fun x => f x - SB cB ρB (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) x) := by
  have hYm : Measurable (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) :=
    (measurable_SB cA P.hA.meas hfm).sub (measurable_Dfun L _)
  have hτ1 : τ + εB ≤ 1 := by
    have := P.εBτ; have := P.τϖ; have := P.hB.eps_nn
    have : varpi ≤ 1 / 500 := by norm_num [varpi]
    linarith
  have hae := SB_ae P.hB (σ := τ) P.βB0 P.βBτ hτ1 (a := L) (by linarith) hYm hint
  refine Jz_ae (JH.of_PK P) hL hg (SB cA ρA f) hsum ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_avoid_Xs L)] with x hsi hxL ha
  obtain ⟨hs, hi⟩ := hsi
  have hxL' : L < x := hxL
  have hx : 0 < x := by linarith
  have hT := Xs_div_tendsto hL.le hx
  have h1 := (hSBSA x hxL').comp hT
  have h2 := (sInt_tendsto_SB (Y := fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y)
    P.hB.zero hs hi).comp hT
  have heq : ∀ j : ℕ, sInt cB ρB 0 (Xs L j / x) (fun m => SB cA ρA f (m * x)) -
      sInt cB ρB 0 (Xs L j / x)
        (fun m => SB cA ρA f (m * x) - Dfun L (SB cA ρA f) (m * x)) =
      ∑ i ∈ Finset.range j, SB cB ρB (DlocIoc L i (zm L i (SB cA ρA f))) x := by
    intro j
    have hq : 0 ≤ Xs L j / x := div_nonneg (by linarith [one_le_Xs hL.le j]) hx.le
    have hφ : IntervalIntegrable
        (fun m => ρB m * (SB cA ρA f (m * x) - Dfun L (SB cA ρA f) (m * x))) volume 0
        (Xs L j / x) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
      exact hi.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    obtain ⟨hψ, hD⟩ := Dfun_ii P.hB hL.le (SB cA ρA f) hx j ha
    rw [sInt_congr hq (ψ := fun m => (SB cA ρA f (m * x) - Dfun L (SB cA ρA f) (m * x)) +
      Dfun L (SB cA ρA f) (m * x)) (fun m _ _ => (sub_add_cancel _ _).symm),
      sInt_add hφ hψ, hD]
    ring
  exact (h1.sub h2).congr fun j => heq j

theorem test_spOK {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    IntegrableOn (fun x => |f x| * x ^ (-σ)) (Ioi 0) ∧
      ∫ x in Ioi 0, |f x| * x ^ (-σ) ≤ 3 * N * Z ^ (1 - σ) := by
  have hN := hf.N_nonneg
  have hc : ContinuousOn (fun x => |f x| * x ^ (-σ)) (Icc Z (4 * Z)) :=
    (hf.continuous hZ).abs.continuousOn.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le hZ hx.1)))
  have hI : IntegrableOn (fun x => |f x| * x ^ (-σ)) (Icc Z (4 * Z)) :=
    hc.integrableOn_compact isCompact_Icc
  have hsub : Icc Z (4 * Z) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hZ hx.1
  have hdiff : ∀ x ∈ Ioi 0 \ Icc Z (4 * Z), |f x| * x ^ (-σ) = 0 := by
    intro x hx
    have : x < Z ∨ 4 * Z < x := by
      rcases lt_or_ge x Z with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun h' => hx.2 ⟨h, h'⟩)
    rw [hf.supp x this, abs_zero, zero_mul]
  refine ⟨hI.of_forall_sdiff_eq_zero measurableSet_Ioi hdiff, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hdiff]
  have hpt : ∀ x ∈ Icc Z (4 * Z), |f x| * x ^ (-σ) ≤ N * Z ^ (-σ) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hZ hx.1
    exact mul_le_mul (hf.abs_le hx0) (rpow_le_rpow_of_nonpos hZ hx.1 (by linarith))
      (by positivity) hN
  calc ∫ x in Icc Z (4 * Z), |f x| * x ^ (-σ) ≤ ∫ x in Icc Z (4 * Z), N * Z ^ (-σ) :=
        setIntegral_mono_on hI (integrableOn_const (by simp)) measurableSet_Icc hpt
    _ = (4 * Z - Z) * (N * Z ^ (-σ)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_const, smul_eq_mul]
    _ = 3 * N * Z ^ (1 - σ) := by
        rw [show (1 - σ) = 1 + -σ by ring, rpow_add hZ, rpow_one]
        ring

theorem SpOK_test {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z) {τ : ℝ}
    (hτ : 0 ≤ τ) : SpOK τ f := by
  refine ⟨(hf.continuous hZ).measurable.aestronglyMeasurable, ?_⟩
  have h := ((test_spOK hf hZ varpi_pos.le).1.add (test_spOK hf hZ hτ).1)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, wfun]
  ring

theorem N0_test {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z) :
    N0 f ≤ 3 * N * Z ^ (1 - varpi) :=
  (test_spOK hf hZ varpi_pos.le).2

theorem test_small {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {Z N : ℝ}
    {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z) {L b : ℝ} (hL : 1 ≤ L) (hLZ : L ≤ Z)
    (hb0 : 0 ≤ b) (hb : b < 1/5) :
    IntegrableOn (fun y => 5 * K * N * 5 ^ (4/5 : ℝ) * Z ^ (4/5 : ℝ) * y ^ (-(4/5 : ℝ) - b))
        (Ioc 0 L) ∧
      (∀ y ∈ Ioc 0 L, |SB c ρ f y| * y ^ (-b) ≤
        5 * K * N * 5 ^ (4/5 : ℝ) * Z ^ (4/5 : ℝ) * y ^ (-(4/5 : ℝ) - b)) ∧
      ∫ y in Ioc 0 L, 5 * K * N * 5 ^ (4/5 : ℝ) * Z ^ (4/5 : ℝ) * y ^ (-(4/5 : ℝ) - b) ≤
        5 * K * 5 ^ (4/5 : ℝ) / (1/5 - b) * (N * Z ^ (4/5 : ℝ) * L ^ (1/5 : ℝ)) := by
  have hK := h.K_nonneg
  have hN := hf.N_nonneg
  have hL0 : 0 < L := by linarith
  have hr : -1 < -(4/5 : ℝ) - b := by linarith
  refine ⟨(integrableOn_Ioc_rpow hL0.le hr).const_mul _, fun y hy => ?_, ?_⟩
  · have hy0 : 0 < y := hy.1
    have hyZ : y ≤ Z := hy.2.trans hLZ
    have h5 : 1 ≤ 5 * Z / y := by rw [le_div_iff₀ hy0]; linarith
    have hb := SB_test_le h hf hZ hy0
    rw [max_eq_right h5] at hb
    have e : (5 * Z / y) ^ (4/5 : ℝ) * y ^ (-b) = 5 ^ (4/5 : ℝ) * Z ^ (4/5 : ℝ) *
        y ^ (-(4/5 : ℝ) - b) := by
      rw [div_rpow (by positivity) hy0.le, mul_rpow (by norm_num) hZ.le,
        show -(4/5 : ℝ) - b = -(4/5 : ℝ) + -b by ring, rpow_add hy0, rpow_neg hy0.le (4/5 : ℝ)]
      ring
    calc |SB c ρ f y| * y ^ (-b) ≤ 5 * K * N * (5 * Z / y) ^ (4/5 : ℝ) * y ^ (-b) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 5 * K * N * ((5 * Z / y) ^ (4/5 : ℝ) * y ^ (-b)) := by ring
      _ = _ := by rw [e]; ring
  · rw [integral_const_mul, integral_Ioc_rpow hL0.le hr]
    have hLb : L ^ (-(4/5 : ℝ) - b + 1) ≤ L ^ (1/5 : ℝ) :=
      rpow_le_rpow_of_exponent_le hL (by linarith)
    have hd : 0 < -(4/5 : ℝ) - b + 1 := by linarith
    have hd' : -(4/5 : ℝ) - b + 1 = 1/5 - b := by ring
    rw [hd']
    rw [hd'] at hLb
    have h5 : (0:ℝ) ≤ 5 ^ (4/5 : ℝ) := by positivity
    have hZ5 : (0:ℝ) ≤ Z ^ (4/5 : ℝ) := by positivity
    have hpos : 0 < 1/5 - b := by linarith
    calc 5 * K * N * 5 ^ (4/5 : ℝ) * Z ^ (4/5 : ℝ) * (L ^ (1/5 - b) / (1/5 - b))
        = 5 * K * 5 ^ (4/5 : ℝ) / (1/5 - b) * (N * Z ^ (4/5 : ℝ) * L ^ (1/5 - b)) := by
          field_simp
      _ ≤ _ := by gcongr

theorem Y_int {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hZ : 0 < Z) (hLZ : L ≤ Z)
    {σ : ℝ} (hσ1 : βB < σ) (hσ2 : σ ≤ varpi)
    (hb2 : IntegrableOn (fun y => |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ εB) (Ioi L)) :
    IntegrableOn (fun y => |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ (-σ) *
        gS L σ βB εB y) (Ioi 0) ∧
      ∫ y in Ioi 0, |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ (-σ) * gS L σ βB εB y ≤
        5 * KA * 5 ^ (4/5 : ℝ) / (1/5 - βB) * (N * Z ^ (4/5 : ℝ) * L ^ (1/5 : ℝ)) +
          ∫ y in Ioi L, |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ εB := by
  have hL0 : 0 < L := by linarith
  have hβB0 := P.βB0
  have hεB0 := P.hB.eps_nn
  have hβB5 : βB < 1/5 := by
    have := varpi_lt
    have : varpi ≤ 1/500 := by norm_num [varpi]
    linarith
  set Y : ℝ → ℝ := fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y with hY
  have hYm : Measurable Y := (measurable_SB cA P.hA.meas (hf.continuous hZ).measurable).sub
    (measurable_Dfun L _)
  have hFm : Measurable (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y) :=
    (hYm.norm.mul (measurable_id.pow_const _)).mul (measurable_gS L σ βB εB)
  obtain ⟨iS, pS, bS⟩ := test_small P.hA hf hZ hL hLZ hβB0 hβB5
  have hsmall : ∀ y ∈ Ioc 0 L, y ≠ L → |Y y| * y ^ (-σ) * gS L σ βB εB y ≤
      5 * KA * N * 5 ^ (4/5 : ℝ) * Z ^ (4/5 : ℝ) * y ^ (-(4/5 : ℝ) - βB) := by
    intro y hy hne
    have hy0 : 0 < y := hy.1
    have hYy : Y y = SB cA ρA f y := by
      simp only [hY, Dfun_of_lt _ (lt_of_le_of_ne hy.2 hne), sub_zero]
    have hg := gS_le_small (σ := σ) (β := βB) (ε := εB) hL hy0 hy.2 hσ1.le hβB0 hεB0
    calc |Y y| * y ^ (-σ) * gS L σ βB εB y = |Y y| * (y ^ (-σ) * gS L σ βB εB y) := by ring
      _ ≤ |Y y| * y ^ (-βB) := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      _ ≤ _ := by rw [hYy]; exact pS y hy
  have hlarge : ∀ y ∈ Ioi L, |Y y| * y ^ (-σ) * gS L σ βB εB y ≤ |Y y| * y ^ εB := by
    intro y hy
    have hg := gS_le_large (σ := σ) (β := βB) (ε := εB) hL (le_of_lt hy) hσ1.le (by linarith)
      hβB0 hεB0
    calc |Y y| * y ^ (-σ) * gS L σ βB εB y = |Y y| * (y ^ (-σ) * gS L σ βB εB y) := by ring
      _ ≤ |Y y| * y ^ εB := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  have hnn : ∀ y, 0 < y → 0 ≤ |Y y| * y ^ (-σ) * gS L σ βB εB y := fun y hy => by
    have := gS_nonneg L σ βB εB hy.le hL0.le
    positivity
  have i1 : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y) (Ioc 0 L) := by
    refine iS.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne L)] with y hy hne
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn y hy.1)]
    exact hsmall y hy hne
  have i2 : IntegrableOn (fun y => |Y y| * y ^ (-σ) * gS L σ βB εB y) (Ioi L) := by
    refine hb2.mono' hFm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hL0.trans hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn y hy0)]
    exact hlarge y hy
  have hsplit : Ioi (0:ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL0.le).symm
  refine ⟨by rw [hsplit]; exact i1.union i2, ?_⟩
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  refine add_le_add ((integral_mono_ae i1 iS ?_).trans bS)
    (setIntegral_mono_on i2 hb2 measurableSet_Ioi hlarge)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne L)] with y hy hne
  exact hsmall y hy hne

theorem CG_nonneg {σ β ε : ℝ} (hβσ : β < σ) (hσε : 0 < σ + ε) : 0 ≤ CG σ β ε := by
  unfold CG
  have : 0 < σ - β := by linarith
  positivity

theorem Jz_test_norm {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (hg : ∀ i, Good L i) {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f')
    (hZ : 0 < Z) (hLZ : L ≤ Z) (hfS : SpOK τ f)
    (hsum : Summable fun p : ℕ × Fin JJ => |zm L p.1 (SB cA ρA f) p.2| * Bkv βB KB εB τ L p.1)
    (hSBSA : ∀ x, L < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => SB cA ρA f (m * x))) atTop (𝓝 (f x)))
    (hb2 : IntegrableOn (fun y => |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ εB) (Ioi L)) :
    ‖Jz (JH.of_PK P) hL.le (fun i r => zm L i (SB cA ρA f) r) - Sp.mk f hfS‖ ≤
      KB * (CG varpi βB εB + CG τ βB εB) *
        (5 * KA * 5 ^ (4/5 : ℝ) / (1/5 - βB) * (N * Z ^ (4/5 : ℝ) * L ^ (1/5 : ℝ)) +
          ∫ y in Ioi L, |SB cA ρA f y - Dfun L (SB cA ρA f) y| * y ^ εB) := by
  have hL0 : 0 < L := by linarith
  have hβϖ : βB < varpi := lt_of_lt_of_le P.βBτ P.τϖ
  have hεB0 := P.hB.eps_nn
  have hεB := P.hB.eps_le
  have hv : varpi ≤ 1/500 := by norm_num [varpi]
  have hτ0 : 0 ≤ τ := le_of_lt (lt_of_le_of_lt P.βB0 P.βBτ)
  have hYm : Measurable (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) := (measurable_SB cA P.hA.meas (hf.continuous hZ).measurable).sub
    (measurable_Dfun L _)
  obtain ⟨i1, b1⟩ := Y_int P hL.le hf hZ hLZ hβϖ le_rfl hb2
  obtain ⟨i2, b2⟩ := Y_int P hL.le hf hZ hLZ P.βBτ P.τϖ hb2
  obtain ⟨s1, t1⟩ := SB_int_le P.hB P.βB0 hβϖ (by linarith) hL0 hYm i1
  obtain ⟨s2, t2⟩ := SB_int_le P.hB P.βB0 P.βBτ (by linarith [P.τϖ]) hL0 hYm i2
  have hJ := Jz_test_ae P hL hg (hf.continuous hZ).measurable hsum hSBSA i2
  have hne : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), x ∉ ({L} : Set ℝ) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton L))
  set J := Jz (JH.of_PK P) hL.le (fun i r => zm L i (SB cA ρA f) r)
  have hcoe : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), |(J - Sp.mk f hfS : Sp τ) x| * wfun τ x =
      (Ioi L).indicator (fun x => |SB cB ρB (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) x| * x ^ (-varpi) +
        |SB cB ρB (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) x| * x ^ (-τ)) x := by
    filter_upwards [Sp.coe_sub J (Sp.mk f hfS), hJ, Sp.mk_ae hfS, hne] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases hxL : L < x
    · rw [indicator_of_mem (show x ∈ Ioi L from hxL), indicator_of_mem (show x ∈ Ioi L from hxL),
        show f x - SB cB ρB (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) x - f x = -SB cB ρB (fun y => SB cA ρA f y - Dfun L (SB cA ρA f) y) x by ring, abs_neg, wfun]
      ring
    · rw [indicator_of_notMem (show x ∉ Ioi L from hxL),
        indicator_of_notMem (show x ∉ Ioi L from hxL)]
      have hxL' : x < L := lt_of_le_of_ne (not_lt.mp hxL) (fun h => h4 (by rw [h]; rfl))
      rw [hf.supp x (Or.inl (lt_of_lt_of_le hxL' hLZ))]
      simp
  rw [Sp_norm, integral_congr_ae hcoe, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hL0.le), integral_add s1 s2]
  have hKB := P.hB.K_nonneg
  have hC1 := CG_nonneg (ε := εB) hβϖ (by linarith [varpi_pos])
  have hC2 := CG_nonneg (ε := εB) P.βBτ (by linarith [lt_of_le_of_lt P.βB0 P.βBτ])
  exact (add_le_add (t1.trans (mul_le_mul_of_nonneg_left b1 (mul_nonneg hKB hC1)))
    (t2.trans (mul_le_mul_of_nonneg_left b2 (mul_nonneg hKB hC2)))).trans_eq (by ring)

theorem paperUConst_nonneg {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) :
    0 ≤ paperUConst d βA KA εB βB KB τ := by
  unfold paperUConst
  have := cAR_nonneg d
  have := paperSBConst_nonneg P (P.βBτ.trans_le P.τϖ)
  have := paperSBConst_nonneg P P.βBτ
  positivity

theorem kEE_nonneg {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) : 0 ≤ kEE d βA KA := by
  have := P.hA.K_nonneg
  have := paperCReflection_nonneg d this P.βA1
  have := paperCTest_nonneg P.hA.K_nonneg
  have := paperFarConst_nonneg d P.hA.K_nonneg P.βA1
  unfold kEE
  positivity

theorem U_norm_N0 {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ)
    (hUf : ∀ h : Sp τ, (U h : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB h) (h : Sp τ) :
    ‖U h‖ ≤ paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) * N0 h := by
  rw [Sp_norm]
  have he : (fun x => |(U h : ℝ → ℝ) x| * wfun τ x) =ᵐ[volume.restrict (Ioi 0)]
      fun x => |paperU d Q cA ρA cB ρB h x| * wfun τ x := by
    filter_upwards [hUf h] with x hx
    rw [hx]
  rw [integral_congr_ae he]
  exact (paperU_bound P hQ hg (Sp.n0ok h)).2

theorem Ev_sum_le {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) {R m : ℕ → ℝ} (hR : ∀ n, |R n| ≤ m n)
    (hM1 : Summable fun n => m n * evw (Q ^ (7/20 : ℝ)) n) (h : Sp τ) :
    Summable (fun n => R n * Ev P hQ hg n h) ∧
      |∑' n, R n * Ev P hQ hg n h| ≤
        kEE d βA KA * Q ^ (-(1/50 : ℝ)) * (∑' n, m n * evw (Q ^ (7/20 : ℝ)) n) * N0 h := by
  have hc : 0 ≤ kEE d βA KA * Q ^ (-(1/50 : ℝ)) * N0 h :=
    mul_nonneg (mul_nonneg (kEE_nonneg P) (rpow_nonneg (by linarith) _)) (N0_nonneg h)
  have hb : ∀ n, ‖R n * Ev P hQ hg n h‖ ≤
      kEE d βA KA * Q ^ (-(1/50 : ℝ)) * N0 h * (m n * evw (Q ^ (7/20 : ℝ)) n) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, Ev_apply]
    have h1 := evFun_bound P hQ hg (Sp.n0ok h) n
    have h2 := evw_nonneg (Q ^ (7/20 : ℝ)) n
    have hm : 0 ≤ m n := (abs_nonneg _).trans (hR n)
    calc |R n| * |evFun d Q cA ρA n h| ≤ m n *
          (kEE d βA KA * Q ^ (-(1/50 : ℝ)) * evw (Q ^ (7/20 : ℝ)) n * N0 h) :=
          mul_le_mul (hR n) h1 (abs_nonneg _) hm
      _ = _ := by ring
  have hS := (hM1.mul_left (kEE d βA KA * Q ^ (-(1/50 : ℝ)) * N0 h)).hasSum
  refine ⟨Summable.of_norm_bounded hS.summable hb, ?_⟩
  have := tsum_of_norm_bounded hS hb
  rw [Real.norm_eq_abs, tsum_mul_left] at this
  refine this.trans_eq ?_
  ring

theorem weak_core {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (hUf : ∀ h : Sp τ, (U h : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB h)
    (V : Sp τ →L[ℝ] ℝ) {CV : ℝ} (hV : ‖V‖ ≤ CV) {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ}
    {CW : ℝ} (Hf : LocFam W rad CW) {u : ℕ → Fin JJ → ℝ} {m ρ : ℕ → ℝ}
    (hfix : Tmap V (kv (JH.of_PK P) (L_gt hQ).le U hU)
        (fun n i r => Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n)
        (Ru W (Q ^ (7/20 : ℝ))) u = u)
    (hR : ∀ n, |Ru W (Q ^ (7/20 : ℝ)) u n| ≤ m n) (hm : ∀ n, 0 ≤ m n)
    (hrow : ∀ i r, Summable fun n => m n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n|)
    (hrowle : ∀ i r, ∑' n, m n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n| ≤
          ρ i / 2)
    (hrad : ∀ p : ℕ, Q ^ (7/20 : ℝ) ≤ p → |cu (Q ^ (7/20 : ℝ)) u p| ≤ rad p)
    (hM1 : Summable fun n => m n * evw (Q ^ (7/20 : ℝ)) n)
    {Z N : ℝ} {f f' : ℝ → ℝ} (hf : TestFn Z N f f') (hLZ : Q ^ (7/20 : ℝ) ≤ Z) (hfS : SpOK τ f)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 (SB cA ρA f) p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1))
    (hzρ : Summable (fun p : ℕ × Fin JJ => |zm (Q ^ (7/20 : ℝ)) p.1 (SB cA ρA f) p.2| * ρ p.1))
    (hzu : Summable (fun p : ℕ × Fin JJ => zm (Q ^ (7/20 : ℝ)) p.1 (SB cA ρA f) p.2 * u p.1 p.2))
    (hGs : Summable (fun n : ℕ => if n.Prime ∧ Q ^ (7/20 : ℝ) ≤ n then
      cu (Q ^ (7/20 : ℝ)) u n * SB cA ρA f n else 0))
    (hRs : Summable (fun n : ℕ => Ru W (Q ^ (7/20 : ℝ)) u n *
      (if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0)))
    (hSBSA : ∀ x, Q ^ (7/20 : ℝ) < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => SB cA ρA f (m * x))) atTop (𝓝 (f x)))
    {B1 B2 : ℝ}
    (hb1 : Summable (fun n : ℕ => Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n)) ∧
      |∑' n : ℕ, Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n)| ≤ B1)
    (hb2 : IntegrableOn (fun y => |SB cA ρA f y - Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) y| * y ^ εB)
        (Ioi (Q ^ (7/20 : ℝ))) ∧
      ∫ y in Ioi (Q ^ (7/20 : ℝ)),
        |SB cA ρA f y - Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) y| * y ^ εB ≤ B2) :
    |∑' n, (Bu W (Q ^ (7/20 : ℝ)) u n).re * SB cA ρA f n - V (Sp.mk f hfS)| ≤
      B1 + (CV + kEE d βA KA * Q ^ (-(1/50 : ℝ)) * ∑' n, m n * evw (Q ^ (7/20 : ℝ)) n) *
        (2 * (KB * (CG varpi βB εB + CG τ βB εB) *
          (5 * KA * 5 ^ (4/5 : ℝ) / (1/5 - βB) * (N * Z ^ (4/5 : ℝ) * (Q ^ (7/20 : ℝ)) ^ (1/5 : ℝ)) +
            B2) + paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) * (3 * N * Z ^ (1 - varpi)))) +
        kEE d βA KA * Q ^ (-(1/50 : ℝ)) * (∑' n, m n * evw (Q ^ (7/20 : ℝ)) n) *
          (3 * N * Z ^ (1 - varpi)) := by
  have hL1 : 1 < Q ^ (7/20 : ℝ) := L_gt hQ
  have hZ : 0 < Z := by linarith
  have hwm := weak_master P hQ hg U hU V Hf hfix hR hm hrow hrowle hrad (SB cA ρA f) hsum hzρ hzu
    hGs hRs
  have hD : ∀ n : ℕ, DzAt (Q ^ (7/20 : ℝ)) (fun i r => zm (Q ^ (7/20 : ℝ)) i (SB cA ρA f) r) n =
      Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n := fun n => rfl
  simp only [hD] at hwm
  have hKe := Kz_eq (JH.of_PK P) hL1 hg U hU (fun i r => zm (Q ^ (7/20 : ℝ)) i (SB cA ρA f) r) hsum
  set K := Kz (JH.of_PK P) hL1.le U hU (fun i r => zm (Q ^ (7/20 : ℝ)) i (SB cA ρA f) r) with hK
  set J := Jz (JH.of_PK P) hL1.le (fun i r => zm (Q ^ (7/20 : ℝ)) i (SB cA ρA f) r) with hJ
  set F := Sp.mk f hfS with hF
  have hFK : F = Kop U hU (F - U F) := Kop_unique U hU (sub_add_cancel F (U F)).symm
  have hKF : ‖K - F‖ ≤ 2 * (‖J - F‖ + ‖U F‖) := by
    have e : K - F = Kop U hU ((J - F) + U F) := by
      rw [hKe]
      conv_lhs => rw [hFK]
      rw [← map_sub]
      congr 1
      abel
    rw [e]
    refine (Kop_norm U hU _).trans ?_
    gcongr
    exact norm_add_le _ _
  have hJF := Jz_test_norm P hL1 hg hf hZ hLZ hfS hsum hSBSA hb2.1
  have hKB := P.hB.K_nonneg
  have hβϖ : βB < varpi := lt_of_lt_of_le P.βBτ P.τϖ
  have hC1 := CG_nonneg (ε := εB) hβϖ (by linarith [varpi_pos, P.hB.eps_nn])
  have hC2 := CG_nonneg (ε := εB) P.βBτ (by linarith [lt_of_le_of_lt P.βB0 P.βBτ, P.hB.eps_nn])
  have hJF' : ‖J - F‖ ≤ KB * (CG varpi βB εB + CG τ βB εB) *
      (5 * KA * 5 ^ (4/5 : ℝ) / (1/5 - βB) * (N * Z ^ (4/5 : ℝ) * (Q ^ (7/20 : ℝ)) ^ (1/5 : ℝ)) +
        B2) :=
    hJF.trans (mul_le_mul_of_nonneg_left (add_le_add_right hb2.2 _)
      (mul_nonneg hKB (add_nonneg hC1 hC2)))
  have hN0F : N0 F ≤ 3 * N * Z ^ (1 - varpi) := by
    rw [N0_congr (Sp.mk_ae hfS)]
    exact N0_test hf hZ
  have hkU := paperUConst_nonneg P
  have hQ0 : 0 ≤ Q ^ (-(1/50 : ℝ)) := rpow_nonneg (by linarith) _
  have hUF : ‖U F‖ ≤ paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) * (3 * N * Z ^ (1 - varpi)) :=
    (U_norm_N0 P hQ hg U hUf F).trans (mul_le_mul_of_nonneg_left hN0F (mul_nonneg hkU hQ0))
  have hKF' : ‖K - F‖ ≤ 2 * (KB * (CG varpi βB εB + CG τ βB εB) *
      (5 * KA * 5 ^ (4/5 : ℝ) / (1/5 - βB) * (N * Z ^ (4/5 : ℝ) * (Q ^ (7/20 : ℝ)) ^ (1/5 : ℝ)) +
        B2) + paperUConst d βA KA εB βB KB τ * Q ^ (-(1/50 : ℝ)) * (3 * N * Z ^ (1 - varpi))) := by
    refine hKF.trans ?_
    gcongr
  obtain ⟨sF, bF⟩ := Ev_sum_le P hQ hg hR hM1 F
  obtain ⟨sKF, bKF⟩ := Ev_sum_le P hQ hg hR hM1 (K - F)
  have sK : Summable (fun n => Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n K) := by
    refine (sF.add sKF).congr fun n => ?_
    rw [map_sub]
    ring
  have eK : ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n K =
      ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n F +
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n (K - F) := by
    rw [← sF.tsum_add sKF]
    refine tsum_congr fun n => ?_
    rw [map_sub]
    ring
  have sD : Summable (fun n : ℕ => Ru W (Q ^ (7/20 : ℝ)) u n *
      Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n) := by
    refine (hRs.sub hb1.1).congr fun n => ?_
    ring
  have e1 : ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n *
      (Ev P hQ hg n K + Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n) =
      ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n K +
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n := by
    rw [← sK.tsum_add sD]
    refine tsum_congr fun n => ?_
    ring
  have e2 : ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n *
      (if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
      ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n =
      ∑' n : ℕ, Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n) := by
    rw [← hRs.tsum_sub sD]
    refine tsum_congr fun n => ?_
    ring
  have hVKF : |V K - V F| ≤ CV * ‖K - F‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have hM0 : 0 ≤ ∑' n, m n * evw (Q ^ (7/20 : ℝ)) n :=
    tsum_nonneg fun n => mul_nonneg (hm n) (evw_nonneg _ n)
  have hcM : 0 ≤ kEE d βA KA * Q ^ (-(1/50 : ℝ)) * ∑' n, m n * evw (Q ^ (7/20 : ℝ)) n :=
    mul_nonneg (mul_nonneg (kEE_nonneg P) hQ0) hM0
  have hbKF : |∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n (K - F)| ≤
      kEE d βA KA * Q ^ (-(1/50 : ℝ)) * (∑' n, m n * evw (Q ^ (7/20 : ℝ)) n) * ‖K - F‖ :=
    bKF.trans (mul_le_mul_of_nonneg_left (Sp.N0_le _) hcM)
  have hbF : |∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n F| ≤
      kEE d βA KA * Q ^ (-(1/50 : ℝ)) * (∑' n, m n * evw (Q ^ (7/20 : ℝ)) n) *
        (3 * N * Z ^ (1 - varpi)) :=
    bF.trans (mul_le_mul_of_nonneg_left hN0F hcM)
  have hCV : 0 ≤ CV := (norm_nonneg _).trans hV
  have hmain : ∑' n, (Bu W (Q ^ (7/20 : ℝ)) u n).re * SB cA ρA f n - V F =
      (V K - V F) + ∑' n : ℕ, Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n) -
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n F -
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n (K - F) := by
    rw [hwm, e1, eK, ← e2]
    ring
  rw [hmain]
  have t1 := abs_sub (V K - V F + ∑' n : ℕ, Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n) -
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n F)
      (∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n (K - F))
  have t2 := abs_sub (V K - V F + ∑' n : ℕ, Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n))
      (∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * Ev P hQ hg n F)
  have t3 := abs_add_le (V K - V F) (∑' n : ℕ, Ru W (Q ^ (7/20 : ℝ)) u n *
        ((if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then SB cA ρA f n else 0) -
          Dfun (Q ^ (7/20 : ℝ)) (SB cA ρA f) n))
  have hX := mul_le_mul_of_nonneg_left hKF' (add_nonneg hCV hcM)
  nlinarith [hb1.2, hVKF, hbKF, hbF, norm_nonneg (K - F)]

end Selberg.Positive
