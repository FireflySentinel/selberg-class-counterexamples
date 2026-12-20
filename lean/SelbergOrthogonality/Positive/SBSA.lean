module

public import SelbergOrthogonality.Positive.Fix
public import SelbergOrthogonality.Positive.Et

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Selberg.Positive

def Dfun (L : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if L ≤ y then Dz L (idx L y) (zm L (idx L y) g) y else 0

theorem zm_congr_pos {L : ℝ} (_hL : 1 ≤ L) (i : ℕ) {g h : ℝ → ℝ} (hgh : ∀ y, 0 < y → g y = h y) :
    zm L i g = zm L i h :=
  zm_congr fun p hp => hgh p (by exact_mod_cast (mem_primesIn.mp hp).1.pos)

theorem paperE_eq_of {d : ℕ} {Q : ℝ} {c : ℕ → ℝ} {ρ : ℝ → ℝ} {f g : ℝ → ℝ}
    (hL : 1 ≤ paperCutoff Q) (hEt : ∀ j y, 0 < y → paperEt d Q c ρ j f y = g y) {y : ℝ} (hy : 0 < y) :
    paperE d Q c ρ f y = g y - Dfun (paperCutoff Q) g y := by
  by_cases h : paperCutoff Q ≤ y
  · simp only [paperE, Dfun, ite_eq_left h, hEt _ _ hy, zm_congr_pos hL _ (hEt _)]
  · simp only [paperE, Dfun, ite_eq_right h, hEt _ _ hy, sub_zero]

theorem sInt_zero_fun (c : ℕ → ℝ) (ρ : ℝ → ℝ) (a b : ℝ) : sInt c ρ a b (fun _ => 0) = 0 := by
  simp [sInt]

private theorem sInt_congr_interior {c : ℕ → ℝ} {ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {φ ψ : ℝ → ℝ}
    (hnat : ∀ n : ℕ, 0 < n → (n : ℝ) ≠ b)
    (h : ∀ m, a < m → m < b → φ m = ψ m) : sInt c ρ a b φ = sInt c ρ a b ψ := by
  unfold sInt
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have ha : a < n := by
      rcases lt_or_ge a 0 with h0 | h0
      · exact lt_of_lt_of_le h0 (Nat.cast_nonneg n)
      · exact (Nat.floor_lt h0).mp hn.1
    have hb : (n : ℝ) ≤ b := by
      have h0 : 0 ≤ b := by
        rcases lt_or_ge b 0 with h0 | h0
        · exfalso
          have : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        · exact h0
      exact (Nat.le_floor_iff h0).mp hn.2
    rw [h n ha (lt_of_le_of_ne hb (hnat n (lt_of_le_of_lt (Nat.zero_le _) hn.1)))]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne b] with m hmb hm
    rw [Set.uIoc_of_le hab] at hm
    rw [h m hm.1 (lt_of_le_of_ne hm.2 hmb)]

theorem Dfun_of_mem {L : ℝ} (hL : 1 ≤ L) (g : ℝ → ℝ) {i : ℕ} {y : ℝ} (h1 : Xs L i ≤ y)
    (h2 : y < Xs L (i + 1)) : Dfun L g y = Dz L i (zm L i g) y := by
  rw [Dfun, ite_eq_left ((L_le_Xs hL i).trans h1), idx_eq hL h1 h2]

theorem Dfun_of_lt {L : ℝ} (g : ℝ → ℝ) {y : ℝ} (h : y < L) : Dfun L g y = 0 := by
  rw [Dfun, ite_eq_right (not_le.mpr h)]

theorem ae_avoid_Xs (L : ℝ) :
    ∀ᵐ x ∂volume, ∀ n : ℕ, 0 < n → ∀ j, (n : ℝ) * x ≠ Xs L j := by
  rw [ae_all_iff]
  intro n
  by_cases hn : 0 < n
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hf : ∀ᵐ x ∂volume, ∀ j, (n : ℝ) * x ≠ Xs L j := by
      rw [ae_all_iff]
      intro j
      filter_upwards [volume.ae_ne (Xs L j / n)] with x hx
      exact fun h => hx ((eq_div_iff hn').mpr ((mul_comm x _).trans h))
    exact hf.mono fun _ hh _ => hh
  · exact Eventually.of_forall fun _ h => (hn h).elim

theorem paperD_ii {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {L : ℝ} (hL : 1 ≤ L)
    (z : ℕ → Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    IntervalIntegrable (fun m => ρ m * paperD L z (m * x)) volume 0 (Xs L j / x) ∧
      ((∀ n : ℕ, 0 < n → ∀ i, (n : ℝ) * x ≠ Xs L i) →
      sInt c ρ 0 (Xs L j / x) (fun m => paperD L z (m * x)) =
        ∑ i ∈ Finset.range j, SB c ρ (DlocIoc L i (z i)) x) := by
  have hn {i : ℕ} (ha : ∀ n : ℕ, 0 < n → ∀ i, (n : ℝ) * x ≠ Xs L i) (n : ℕ) (hn : 0 < n) :
      (n : ℝ) ≠ Xs L i / x := fun e => ha n hn i ((eq_div_iff hx.ne').mp e)
  induction j with
  | zero =>
    have hL0 : 0 ≤ Xs L 0 / x := div_nonneg (by simp [Xs]; linarith) hx.le
    have hz : ∀ m, 0 < m → m < Xs L 0 / x → paperD L z (m * x) = 0 := fun m _ hm => by
      have ht : m * x < L := (lt_div_iff₀ hx).mp hm
      rw [paperD, ite_eq_right (not_le.mpr ht)]
    refine ⟨?_, fun ha => ?_⟩
    · refine (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0
        (Xs L 0 / x)).congr_ae ?_
      rw [uIoc_of_le hL0]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (Xs L 0 / x))]
        with m hm hne
      rw [hz m hm.1 (lt_of_le_of_ne hm.2 hne), mul_zero]
    · rw [sInt_congr_interior hL0 (ψ := fun _ => 0) (hn ha) hz, sInt_zero_fun]
      simp
  | succ j ih =>
    have hX0 : 0 < Xs L j := by linarith [one_le_Xs hL j]
    have hq : 0 ≤ Xs L j / x := div_nonneg hX0.le hx.le
    have hqr : Xs L j / x ≤ Xs L (j + 1) / x :=
      div_le_div_of_nonneg_right (Xs_lt_succ hL j).le hx.le
    have hpt : ∀ m, Xs L j / x < m → m < Xs L (j + 1) / x →
        paperD L z (m * x) = Dz L j (z j) (m * x) := fun m h1 h2 => by
      rw [div_lt_iff₀ hx] at h1
      rw [lt_div_iff₀ hx] at h2
      rw [paperD, ite_eq_left ((L_le_Xs hL j).trans h1.le), idx_eq hL h1.le h2]
    have hii : IntervalIntegrable (fun m => ρ m * paperD L z (m * x)) volume
        (Xs L j / x) (Xs L (j + 1) / x) := by
      refine (rho_Dz_ii h hL j (z j) hx).congr_ae ?_
      rw [uIoc_of_le hqr]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (volume.ae_ne (Xs L (j + 1) / x))] with m hm hne
      rw [hpt m hm.1 (lt_of_le_of_ne hm.2 hne)]
    refine ⟨ih.1.trans hii, fun ha => ?_⟩
    rw [← sInt_split hq hqr ih.1 hii, ih.2 ha, Finset.sum_range_succ,
      sInt_congr_interior hqr (ψ := fun m => Dz L j (z j) (m * x)) (hn ha) hpt,
      SB_DlocIoc_eq c ρ hL j _ hx]

theorem Dfun_ii {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {L : ℝ} (hL : 1 ≤ L)
    (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (j : ℕ) (ha : ∀ n : ℕ, 0 < n → ∀ i, (n : ℝ) * x ≠ Xs L i) :
    IntervalIntegrable (fun m => ρ m * Dfun L g (m * x)) volume 0 (Xs L j / x) ∧
      sInt c ρ 0 (Xs L j / x) (fun m => Dfun L g (m * x)) =
        ∑ i ∈ Finset.range j, SB c ρ (DlocIoc L i (zm L i g)) x := by
  have hD := paperD_ii h hL (fun i => zm L i g) hx j
  exact ⟨hD.1, hD.2 ha⟩

theorem sum_range_succ_Ioc (F : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), F n = F 0 + ∑ n ∈ Finset.Ioc 0 N, F n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
    ← Finset.Ico_add_one_add_one_eq_Ioc]
  rfl

theorem sInt_tendsto_SB {c : ℕ → ℝ} (hc0 : c 0 = 0) {ρ Y : ℝ → ℝ} {x : ℝ}
    (hs : Summable fun n : ℕ => c n * Y (n * x))
    (hi : Integrable (fun m => ρ m * Y (m * x)) (volume.restrict (Ioi 0))) :
    Tendsto (fun T => sInt c ρ 0 T (fun m => Y (m * x))) atTop (𝓝 (SB c ρ Y x)) := by
  have e : ∀ T : ℝ, sInt c ρ 0 T (fun m => Y (m * x)) =
      (∑ n ∈ Finset.range (⌊T⌋₊ + 1), c n * Y (n * x)) - ∫ m in (0 : ℝ)..T, ρ m * Y (m * x) := by
    intro T
    unfold sInt
    rw [sum_range_succ_Ioc, hc0, zero_mul, zero_add, Nat.floor_zero]
  simp_rw [e]
  unfold SB
  refine Tendsto.sub ?_ (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
  have hfl : Tendsto (fun T : ℝ => ⌊T⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  exact hs.hasSum.tendsto_sum_nat.comp hfl

theorem Xs_div_tendsto {L : ℝ} (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j : ℕ => Xs L j / x) atTop atTop := by
  refine Tendsto.atTop_div_const hx ?_
  refine tendsto_atTop_mono (fun j => Xs_ge hL j) ?_
  exact tendsto_atTop_add_const_left _ L tendsto_natCast_atTop_atTop

theorem ae_Jsum_tendsto {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) {f g : ℝ → ℝ} (hf : N0OK f)
    (hEt : ∀ j y, 0 < y → paperEt d Q cA ρA j f y = g y)
    (hgB : ∀ x, Q ^ (7/20 : ℝ) < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => g (m * x))) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂(volume.restrict (Ioi (Q ^ (7/20 : ℝ)))),
      Tendsto (fun j => ∑ i ∈ Finset.range j,
        SB cB ρB (DlocIoc (Q ^ (7/20 : ℝ)) i (zm (Q ^ (7/20 : ℝ)) i g)) x) atTop
        (𝓝 (f x - paperU d Q cA ρA cB ρB f x)) := by
  set L := Q ^ (7/20 : ℝ)
  have hL : 1 < L := L_gt hQ
  have hE := paperE_gS P hQ hg hf (σ := τ) P.βBτ P.τϖ
  have hY : Measurable (paperE d Q cA ρA f) := measurable_paperE d Q cA P.hA.meas hf.1
  have hτ1 : τ + εB ≤ 1 := by
    have := P.εBτ; have := P.τϖ; have := P.hB.eps_nn
    have : varpi ≤ 1 / 500 := by norm_num [varpi]
    linarith
  have hae := SB_ae P.hB (σ := τ) P.βB0 P.βBτ hτ1 (a := L) (by linarith) hY hE.1
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_avoid_Xs L)] with x hsi hxL ha
  obtain ⟨hs, hi⟩ := hsi
  have hxL' : L < x := hxL
  have hx : 0 < x := by linarith
  have hT := Xs_div_tendsto hL.le hx
  have h1 := (hgB x hxL').comp hT
  have h2 := (sInt_tendsto_SB P.hB.zero hs hi).comp hT
  have heq : ∀ j : ℕ, sInt cB ρB 0 (Xs L j / x) (fun m => g (m * x)) -
      sInt cB ρB 0 (Xs L j / x) (fun m => paperE d Q cA ρA f (m * x)) =
      ∑ i ∈ Finset.range j, SB cB ρB (DlocIoc L i (zm L i g)) x := by
    intro j
    have hq : 0 ≤ Xs L j / x := div_nonneg (by linarith [one_le_Xs hL.le j]) hx.le
    have hφ : IntervalIntegrable (fun m => ρB m * paperE d Q cA ρA f (m * x)) volume 0
        (Xs L j / x) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq]
      exact hi.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    obtain ⟨hψ, hD⟩ := Dfun_ii P.hB hL.le g hx j ha
    rw [sInt_congr hq (ψ := fun m => paperE d Q cA ρA f (m * x) + Dfun L g (m * x))
      (fun m h1 _ => by rw [paperE_eq_of hL.le hEt (mul_pos h1 hx)]; ring),
      sInt_add hφ hψ, hD]
    ring
  have hU : paperU d Q cA ρA cB ρB f x = SB cB ρB (paperE d Q cA ρA f) x := by
    rw [paperU, ite_eq_left hxL'.le]
  rw [hU]
  exact (h1.sub h2).congr fun j => heq j

theorem Jvec_add {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w w' : Fin JJ → ℝ) :
    Jvec P hL i (w + w') = Jvec P hL i w + Jvec P hL i w' := by
  refine Sp.ext_ae ?_
  filter_upwards [Jvec_ae P hL i (w + w'), Jvec_ae P hL i w, Jvec_ae P hL i w',
    Sp.coe_add (Jvec P hL i w) (Jvec P hL i w'), ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3 h4 hx
  rw [h1, h4, Pi.add_apply, h2, h3, Jf_add P hL i w w' hx]

theorem Jvec_smul {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (k : ℝ) (w : Fin JJ → ℝ) :
    Jvec P hL i (k • w) = k • Jvec P hL i w := by
  refine Sp.ext_ae ?_
  filter_upwards [Jvec_ae P hL i (k • w), Jvec_ae P hL i w, Sp.coe_smul k (Jvec P hL i w),
    ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3 hx
  rw [h1, h3, Pi.smul_apply, h2, Jf_smul hL i k w hx, smul_eq_mul]

def JvecL {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) : (Fin JJ → ℝ) →ₗ[ℝ] Sp τ where
  toFun := Jvec P hL i
  map_add' := Jvec_add P hL i
  map_smul' := Jvec_smul P hL i

theorem sum_ev1 (w : Fin JJ → ℝ) : ∑ r, w r • ev1 r = w := by
  funext r'
  simp [ev1, Finset.sum_apply, Pi.single_apply]

theorem Jvec_sum_ev1 {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) :
    ∑ r, w r • Jvec P hL i (ev1 r) = Jvec P hL i w := by
  have h := map_sum (JvecL P hL i) (fun r => w r • ev1 r) Finset.univ
  simp only [map_smul, sum_ev1] at h
  exact h.symm

theorem Sp.coe_sum {τ : ℝ} {ι : Type*} (s : Finset ι) (F : ι → Sp τ) :
    ((∑ i ∈ s, F i : Sp τ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x => ∑ i ∈ s, (F i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [(ac_wμ τ).ae_le (Lp.coeFn_zero (E := ℝ) (p := 1) (μ := wμ τ))] with x hx
    rw [hx]
    rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Sp.coe_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

theorem hasSum_Jvec {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) {f g : ℝ → ℝ} (hf0 : N0OK f) (hf : SpOK τ f)
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y)
    (hEt : ∀ j y, 0 < y → paperEt d Q cA ρA j f y = g y)
    (hgB : ∀ x, Q ^ (7/20 : ℝ) < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => g (m * x))) atTop (𝓝 (f x)))
    (U : Sp τ →L[ℝ] Sp τ)
    (hUf : (U (Sp.mk f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1)) :
    HasSum (fun p : ℕ × Fin JJ => zm (Q ^ (7/20 : ℝ)) p.1 g p.2 •
      Jvec (JH.of_PK P) (L_gt hQ).le p.1 (ev1 p.2)) (Sp.mk f hf - U (Sp.mk f hf)) := by
  set L := Q ^ (7/20 : ℝ) with hLdef
  have hL1 : 1 < L := L_gt hQ
  set P' := JH.of_PK P
  set F : ℕ × Fin JJ → Sp τ := fun p => zm L p.1 g p.2 • Jvec P' hL1.le p.1 (ev1 p.2) with hF
  have hnorm : ∀ p, ‖F p‖ ≤ |zm L p.1 g p.2| * Bkv βB KB εB τ L p.1 := fun p => by
    rw [hF, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Jvec_ev1_norm P' hL1 (hg p.1) p.2) (abs_nonneg _)
  have hs : Summable F := Summable.of_norm_bounded hsum hnorm
  set S := ∑' p, F p
  set s : ℕ → Finset (ℕ × Fin JJ) := fun j => Finset.range j ×ˢ Finset.univ
  have hst : Tendsto s atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) (fun p => ⟨p.1 + 1, ?_⟩)
    · exact Finset.product_subset_product (Finset.range_mono hab) le_rfl
    · simp [s]
  have hT : Tendsto (fun j => ∑ p ∈ s j, F p) atTop (𝓝 S) := hs.hasSum.comp hst
  have hpart : ∀ j, ∑ p ∈ s j, F p = ∑ i ∈ Finset.range j, Jvec P' hL1.le i (zm L i g) := fun j => by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Jvec_sum_ev1 P' hL1.le i _
  have hcoe : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), ∀ j,
      (∑ p ∈ s j, F p : Sp τ) x = ∑ i ∈ Finset.range j, Jf L cB ρB i (zm L i g) x := by
    rw [ae_all_iff]
    intro j
    have hJ : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), ∀ i,
        (Jvec P' hL1.le i (zm L i g) : ℝ → ℝ) x = Jf L cB ρB i (zm L i g) x := by
      rw [ae_all_iff]
      exact fun i => Jvec_ae P' hL1.le i _
    filter_upwards [Sp.coe_sum (Finset.range j) (fun i => Jvec P' hL1.le i (zm L i g)), hJ]
      with x h1 h2
    rw [hpart, h1]
    exact Finset.sum_congr rfl fun i _ => h2 i
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hae' := (ac_wμ τ).ae_le hae
  have hJae := ae_Jsum_tendsto P hQ hg hf0 hEt hgB
  have hJae' : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), L < x →
      Tendsto (fun j => ∑ i ∈ Finset.range j, SB cB ρB (DlocIoc L i (zm L i g)) x) atTop
        (𝓝 (f x - paperU d Q cA ρA cB ρB f x)) :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp hJae)
  have hSeq : (S : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] (Sp.mk f hf - U (Sp.mk f hf) : Sp τ) := by
    filter_upwards [hae', hcoe, hJae', hUf, Sp.mk_ae hf, Sp.coe_sub (Sp.mk f hf) (U (Sp.mk f hf)),
      ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (volume.ae_ne L)] with x h1 h2 h3 h4 h5 h6 hx hne
    have hx0 : (0:ℝ) < x := hx
    rw [h6, Pi.sub_apply, h4, h5]
    have hlim : Tendsto (fun j => ∑ i ∈ Finset.range j, Jf L cB ρB i (zm L i g) x) atTop
        (𝓝 (f x - paperU d Q cA ρA cB ρB f x)) := by
      by_cases hxL : L < x
      · refine (h3 hxL).congr fun j => Finset.sum_congr rfl fun i _ => ?_
        rw [Jf, indicator_of_mem (show x ∈ Ioi L from hxL)]
      · have hz : ∀ j, ∑ i ∈ Finset.range j, Jf L cB ρB i (zm L i g) x = 0 := fun j =>
          Finset.sum_eq_zero fun i _ => by
            rw [Jf, indicator_of_notMem (show x ∉ Ioi L from hxL)]
        have hU0 : f x - paperU d Q cA ρA cB ρB f x = 0 := by
          rw [paperU, ite_eq_right (not_le.mpr (lt_of_le_of_ne (not_lt.mp hxL) hne)), hR x hx0]
          ring
        rw [hU0]
        simp only [hz]
        exact tendsto_const_nhds
    have h1' : Tendsto (fun k => ∑ i ∈ Finset.range (ns k), Jf L cB ρB i (zm L i g) x) atTop
        (𝓝 (S x)) := h1.congr fun k => h2 (ns k)
    exact tendsto_nhds_unique h1' (hlim.comp hns.tendsto_atTop)
  have hSe : S = Sp.mk f hf - U (Sp.mk f hf) := Sp.ext_ae hSeq
  rw [← hSe]
  exact hs.hasSum

theorem hasSum_kv {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) {f g : ℝ → ℝ} (hf0 : N0OK f) (hf : SpOK τ f)
    (hR : ∀ y, 0 < y → Rop d Q f y = -f y)
    (hEt : ∀ j y, 0 < y → paperEt d Q cA ρA j f y = g y)
    (hgB : ∀ x, Q ^ (7/20 : ℝ) < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => g (m * x))) atTop (𝓝 (f x)))
    (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (hUf : (U (Sp.mk f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1)) :
    HasSum (fun p : ℕ × Fin JJ => zm (Q ^ (7/20 : ℝ)) p.1 g p.2 •
      kv (JH.of_PK P) (L_gt hQ).le U hU p.1 p.2) (Sp.mk f hf) := by
  have h := (hasSum_Jvec P hQ hg hf0 hf hR hEt hgB U hUf hsum).mapL (Kop U hU)
  have e : Kop U hU (Sp.mk f hf - U (Sp.mk f hf)) = Sp.mk f hf :=
    (Kop_unique U hU (sub_add_cancel _ _).symm).symm
  rw [e] at h
  have he : (fun p : ℕ × Fin JJ => zm (Q ^ (7/20 : ℝ)) p.1 g p.2 •
      kv (JH.of_PK P) (L_gt hQ).le U hU p.1 p.2) = fun p => Kop U hU
        (zm (Q ^ (7/20 : ℝ)) p.1 g p.2 • Jvec (JH.of_PK P) (L_gt hQ).le p.1 (ev1 p.2)) :=
    funext fun p => by rw [map_smul]; rfl
  rw [he]
  exact h

end Selberg.Positive
