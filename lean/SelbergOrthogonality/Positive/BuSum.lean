module

public import SelbergOrthogonality.Positive.Master
public import SelbergOrthogonality.Boundary.EulerFactor

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Selberg.Positive

theorem Bfac_c0 {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ} (H : LocFam W rad CW)
    (L : ℝ) (u : ℕ → Fin JJ → ℝ) (p : ℕ) : PowerSeries.constantCoeff (Bfac W L u p) = 1 := by
  unfold Bfac
  split_ifs
  · simp
  · exact H.c0 _ _

theorem Bu_one (W : ℕ → ℝ → PowerSeries ℂ) (L : ℝ) (u : ℕ → Fin JJ → ℝ) : Bu W L u 1 = 1 :=
  Boundary.eulerCoeff_one_apply _

theorem Bu_prime {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ} (H : LocFam W rad CW)
    {L : ℝ} {u : ℕ → Fin JJ → ℝ} {p : ℕ} (hp : p.Prime) (hrad : L ≤ p → |cu L u p| ≤ rad p) :
    Bu W L u p = if (p : ℝ) < L then 0 else (cu L u p : ℂ) := by
  have h := Boundary.eulerCoeff_prime_pow (Bfac W L u) hp (Bfac_c0 H L u p) 1
  rw [pow_one] at h
  rw [Bu, h, Bfac]
  split_ifs with hpL
  · simp
  · exact H.c1 _ _ (hrad (not_lt.mp hpL))

theorem Bu_small {W : ℕ → ℝ → PowerSeries ℂ} {L : ℝ} {u : ℕ → Fin JJ → ℝ} {n : ℕ}
    (hn : 1 < n) (hnL : (n : ℝ) < L) : Bu W L u n = 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [Bu, Boundary.eulerCoeff_apply_of_ne_zero _ hn0, Finsupp.prod]
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  refine Finset.prod_eq_zero (i := n.minFac) ?_ ?_
  · rw [Nat.support_factorization]
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩
  · have hle : (n.minFac : ℝ) < L :=
      lt_of_le_of_lt (by exact_mod_cast Nat.minFac_le (by omega)) hnL
    have hk := hp.factorization_pos_of_dvd hn0 hdvd
    rw [Bfac, ite_eq_left hle, PowerSeries.coeff_one, ite_eq_right (by omega)]

theorem Bu_im {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ} (H : LocFam W rad CW)
    (L : ℝ) (u : ℕ → Fin JJ → ℝ) (n : ℕ) : (Bu W L u n).im = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [Bu, Boundary.eulerCoeff_apply_of_ne_zero _ hn0, Finsupp.prod]
  refine Finset.prod_induction _ (fun z : ℂ => z.im = 0) (fun a b ha hb => by
    simp [Complex.mul_im, ha, hb]) (by simp) fun p _ => ?_
  unfold Bfac
  split_ifs
  · rw [PowerSeries.coeff_one]; split_ifs <;> simp
  · exact H.real _ _ _

theorem Bu_re_eq {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ} (H : LocFam W rad CW)
    {L : ℝ} (_hL : 0 ≤ L) {u : ℕ → Fin JJ → ℝ} (hrad : ∀ p : ℕ, L ≤ p → |cu L u p| ≤ rad p)
    (g : ℝ → ℝ) (n : ℕ) :
    (Bu W L u n).re * g n = Ru W L u n * (if n = 1 ∨ L ≤ n then g n else 0) +
      (if n.Prime ∧ L ≤ n then cu L u n * g n else 0) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Ru, Nat.not_prime_zero]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [Ru, Bu_one, Nat.not_prime_one]
  by_cases hp : n.Prime
  · have hB := Bu_prime H hp (hrad n)
    by_cases hnL : L ≤ (n : ℝ)
    · simp [Ru, hp, hnL, hB, not_lt.mpr hnL]
    · simp [Ru, hp, hnL, hB, not_le.mp hnL]
  · have hRu : Ru W L u n = (Bu W L u n).re := by simp [Ru, hp]
    rw [hRu]
    by_cases hnL : L ≤ (n : ℝ)
    · simp [hp, hnL]
    · rw [Bu_small (W := W) (u := u) (by omega) (not_le.mp hnL)]
      simp [hp]

theorem sum_zu_partial {L : ℝ} (hL : 1 ≤ L) (u : ℕ → Fin JJ → ℝ) (g : ℝ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, ∑ r : Fin JJ, zm L i g r * u i r =
      ∑ n ∈ Finset.range (⌈Xs L j⌉₊),
        (if n.Prime ∧ L ≤ n then cu L u n * g n else 0) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine (Finset.sum_eq_zero fun n hn => ?_).symm
    have hn' : n < ⌈Xs L 0⌉₊ := Finset.mem_range.mp hn
    have : (n : ℝ) < L := Nat.lt_ceil.mp hn'
    rw [ite_eq_right (fun h => absurd h.2 (not_le.mpr this))]
  | succ j ih =>
    have hmono : ⌈Xs L j⌉₊ ≤ ⌈Xs L (j + 1)⌉₊ := Nat.ceil_mono (Xs_lt_succ hL j).le
    rw [Finset.sum_range_succ, ih]
    · rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hmono]
      congr 1
      have e1 : ∑ r : Fin JJ, zm L j g r * u j r =
          ∑ p ∈ primesIn L j, g p * ∑ r : Fin JJ, u j r * vv L j p ^ (r : ℕ) := by
        simp only [zm, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
      rw [e1, primesIn, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have h1 : Xs L j ≤ n := Nat.ceil_le.mp hn.1
      have h2 : (n : ℝ) < Xs L (j + 1) := Nat.lt_ceil.mp hn.2
      have hLn : L ≤ n := (L_le_Xs hL j).trans h1
      have hidx := idx_eq hL h1 h2
      by_cases hp : n.Prime
      · rw [ite_eq_left hp, ite_eq_left ⟨hp, hLn⟩, cu, ite_eq_left hLn, hidx]
        ring
      · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]

theorem tsum_zu_eq {L : ℝ} (hL : 1 ≤ L) (u : ℕ → Fin JJ → ℝ) (g : ℝ → ℝ)
    (hzu : Summable (fun p : ℕ × Fin JJ => zm L p.1 g p.2 * u p.1 p.2))
    (hG : Summable (fun n : ℕ => if n.Prime ∧ L ≤ n then cu L u n * g n else 0)) :
    ∑' p : ℕ × Fin JJ, zm L p.1 g p.2 * u p.1 p.2 =
      ∑' n : ℕ, (if n.Prime ∧ L ≤ n then cu L u n * g n else 0) := by
  set s : ℕ → Finset (ℕ × Fin JJ) := fun j => Finset.range j ×ˢ Finset.univ
  have hst : Tendsto s atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) (fun p => ⟨p.1 + 1, ?_⟩)
    · exact Finset.product_subset_product (Finset.range_mono hab) le_rfl
    · simp [s]
  have h1 := hzu.hasSum.comp hst
  have hfl : Tendsto (fun j : ℕ => ⌈Xs L j⌉₊) atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    refine tendsto_atTop_mono (fun j => Xs_ge hL j) ?_
    exact tendsto_atTop_add_const_left _ L tendsto_natCast_atTop_atTop
  have h2 := hG.hasSum.tendsto_sum_nat.comp hfl
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  simp only [Function.comp_apply, s]
  rw [← sum_zu_partial hL u g j, Finset.sum_product]

theorem bu_identity {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (V : Sp τ →L[ℝ] ℝ) {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ}
    (Hf : LocFam W rad CW) {u : ℕ → Fin JJ → ℝ} {m ρ : ℕ → ℝ}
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
    {f g : ℝ → ℝ} (hf0 : N0OK f) (hf : SpOK τ f)
    (hRf : ∀ y, 0 < y → Rop d Q f y = -f y)
    (hEt : ∀ j y, 0 < y → paperEt d Q cA ρA j f y = g y)
    (hgB : ∀ x, Q ^ (7/20 : ℝ) < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => g (m * x))) atTop (𝓝 (f x)))
    (hUf : (U (Sp.mk f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1))
    (hzρ : Summable (fun p : ℕ × Fin JJ => |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * ρ p.1))
    (hzu : Summable (fun p : ℕ × Fin JJ => zm (Q ^ (7/20 : ℝ)) p.1 g p.2 * u p.1 p.2))
    (hGs : Summable (fun n : ℕ => if n.Prime ∧ Q ^ (7/20 : ℝ) ≤ n then
      cu (Q ^ (7/20 : ℝ)) u n * g n else 0))
    (hRs : Summable (fun n : ℕ => Ru W (Q ^ (7/20 : ℝ)) u n *
      (if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then g n else 0))) :
    ∑' n : ℕ, (Bu W (Q ^ (7/20 : ℝ)) u n).re * g n = V (Sp.mk f hf) := by
  have hL1 : 1 < Q ^ (7/20 : ℝ) := L_gt hQ
  have hmi := master_id P hQ hg U hU V hfix hR hm hrow hrowle hf0 hf hRf hEt hgB hUf hsum hzρ
  have ht := tsum_zu_eq hL1.le u g hzu hGs
  rw [tsum_congr (Bu_re_eq Hf (by linarith) hrad g), hRs.tsum_add hGs, ← ht, hmi]
  ring

end Selberg.Positive
