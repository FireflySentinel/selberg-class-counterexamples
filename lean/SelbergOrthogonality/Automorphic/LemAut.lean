module

public import SelbergDefinitions.Automorphic.LemAut
public import SelbergOrthogonality.Automorphic.RankinPole
public import SelbergOrthogonality.ShortPrimes.Mertens

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic

theorem mertens_bound : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ‖primeSumTo (fun _ => 1) x - Real.log (Real.log x)‖ ≤ C := by
  obtain ⟨B, hB⟩ := Selberg.ShortPrimes.mertens_second
  refine ⟨|B| + 1, ?_⟩
  filter_upwards [hB.eventually (Metric.ball_mem_nhds B one_pos)] with x hx
  rw [Real.dist_eq] at hx
  have he : primeSumTo (fun _ => 1) x - Real.log (Real.log x) =
      (((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) : ℝ) : ℂ) := by
    simp [primeSumTo]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  have := abs_sub_abs_le_abs_sub
    ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x)) B
  linarith

theorem norm_mul_conj_rpow {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) {p : ℕ} (hp : 0 < p) (s : ℝ) :
    ‖α * conj β * (p : ℂ) ^ (-(s : ℂ))‖ = (p : ℝ) ^ (-s) := by
  rw [norm_mul, norm_mul, Complex.norm_conj, hα, hβ, Complex.norm_natCast_cpow_of_pos hp]
  simp

theorem rankinFactor_ne_zero {d : ℕ} {S T : ParameterSystem} (hS : UnitSystem d S)
    (hT : UnitSystem d T) {p : ℕ} (hp : Nat.Prime p) {s : ℝ} (hs : 1 ≤ s) :
    rankinFactor S T p s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨α, hα, e⟩ := Multiset.mem_map.mp h0
  refine Multiset.prod_ne_zero (fun h1 => ?_) e
  obtain ⟨β, hβ, e'⟩ := Multiset.mem_map.mp h1
  refine inv_one_sub_ne_zero ?_ e'
  rw [norm_mul_conj_rpow ((hS p hp).2 α hα) ((hT p hp).2 β hβ) hp.pos]
  exact prime_rpow_le_half hp hs

theorem norm_multiset_sum_unit {d : ℕ} {S : ParameterSystem} (hS : UnitSystem d S) {p : ℕ}
    (hp : Nat.Prime p) : ‖(S p).sum‖ ≤ d := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl fun α hα => (hS p hp).2 α hα, Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  exact_mod_cast (hS p hp).1

def pairCoeff (S T : ParameterSystem) (k : ℕ) : ℂ :=
  if Nat.Prime k then (S k).sum * conj (T k).sum else 0

theorem primeSumTo_pairCoeff (S T : ParameterSystem) (x : ℝ) :
    primeSumTo (pairCoeff S T) x = primeSumTo (fun p => (S p).sum * conj (T p).sum) x := by
  unfold primeSumTo
  refine Finset.sum_congr rfl fun p hp => ?_
  simp [pairCoeff, (Finset.mem_filter.mp hp).2]

theorem coeff_eq_pole {d : ℕ} {S T : ParameterSystem} {K : ℕ} (hP : HasRankinPole S T K)
    (hS : UnitSystem d S) (hT : UnitSystem d T) {c : ℂ}
    (hlaw : ∃ C, ∀ᶠ x : ℝ in atTop,
      ‖primeSumTo (fun p => (S p).sum * conj (T p).sum) x - c * Real.log (Real.log x)‖ ≤ C) :
    c.re = K := by
  obtain ⟨N, C0, hP⟩ := hP.exists
  have hB : ∀ k, ‖pairCoeff S T k‖ ≤ (d : ℝ) * d := by
    intro k
    unfold pairCoeff
    split_ifs with hk
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_multiset_sum_unit hS hk) (norm_multiset_sum_unit hT hk)
        (norm_nonneg _) (Nat.cast_nonneg _)
    · simp only [norm_zero]
      positivity
  have hlaw' : ∃ C, ∀ᶠ x : ℝ in atTop,
      ‖primeSumTo (pairCoeff S T) x - c * Real.log (Real.log x)‖ ≤ C := by
    simpa only [primeSumTo_pairCoeff] using hlaw
  set L : ℝ → ℝ := fun s => Real.log ‖∏' p : primesFrom N, rankinFactor S T p s‖
  have hsum2 : Summable fun k : ℕ => (k : ℝ) ^ (-2 : ℝ) := Real.summable_nat_rpow.mpr (by norm_num)
  refine re_eq_of_log_asymptotics (pairCoeff S T) c _ hB hlaw' mertens_bound N K L
    ⟨(d : ℝ) * d * ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ), ?_⟩ ?_
  · filter_upwards [hP, self_mem_nhdsWithin] with s hF hs
    obtain ⟨F, hprod, hR, -⟩ := hF
    have hs' : 1 < s := hs
    show |Real.log ‖∏' p : primesFrom N, rankinFactor S T p s‖ - _| ≤ _
    rw [hprod.tprod_eq]
    have hlog := hasSum_log_norm hprod hR fun p =>
      rankinFactor_ne_zero hS hT p.prop.1 hs'.le
    have hlog' := (hasSum_subtype_iff_indicator (s := primesFrom N)
      (f := fun k : ℕ => Real.log ‖rankinFactor S T k s‖)).mp hlog
    set g : ℕ → ℝ := (primesFrom N).indicator fun k => (pairCoeff S T k).re * (k : ℝ) ^ (-s)
    have hgs : Summable g := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (d : ℝ) * d * (k : ℝ) ^ (-s))
        ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)).mul_left _) fun k => ?_
      simp only [g]
      by_cases hk : k ∈ primesFrom N
      · rw [Set.indicator_of_mem hk, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hB k))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · rw [Set.indicator_of_notMem hk, norm_zero]
        positivity
    have hdiff := hlog'.sub hgs.hasSum
    have hterm : ∀ k : ℕ, |(primesFrom N).indicator
        (fun k => Real.log ‖rankinFactor S T k s‖) k - g k| ≤ (d : ℝ) * d * (k : ℝ) ^ (-2 : ℝ) := by
      intro k
      simp only [g]
      by_cases hk : k ∈ primesFrom N
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        have hkp : Nat.Prime k := hk.1
        have hb := rankinFactor_log_bound S T k s (hS k hkp).2 (hT k hkp).2
          (prime_rpow_le_half hkp hs'.le)
        have hpc : (pairCoeff S T k).re = ((S k).sum * conj (T k).sum).re := by
          simp [pairCoeff, hkp]
        rw [hpc]
        refine hb.trans ?_
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkp.one_lt.le
        have hsq : ((k : ℝ) ^ (-s)) ^ 2 ≤ (k : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          exact Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
        have hc1 : (Multiset.card (S k) : ℝ) ≤ d := by exact_mod_cast (hS k hkp).1
        have hc2 : (Multiset.card (T k) : ℝ) ≤ d := by exact_mod_cast (hT k hkp).1
        have h0 : 0 ≤ ((k : ℝ) ^ (-s)) ^ 2 := sq_nonneg _
        calc (Multiset.card (S k) : ℝ) * Multiset.card (T k) * ((k : ℝ) ^ (-s)) ^ 2
            ≤ d * d * ((k : ℝ) ^ (-s)) ^ 2 := by gcongr
          _ ≤ d * d * (k : ℝ) ^ (-2 : ℝ) := by gcongr
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, sub_zero, abs_zero]
        positivity
    have hsumabs : Summable fun k : ℕ => |(primesFrom N).indicator
        (fun k => Real.log ‖rankinFactor S T k s‖) k - g k| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (hsum2.mul_left _)
    rw [← hdiff.tsum_eq]
    calc |∑' k, ((primesFrom N).indicator (fun k => Real.log ‖rankinFactor S T k s‖) k - g k)|
        ≤ ∑' k, |(primesFrom N).indicator (fun k => Real.log ‖rankinFactor S T k s‖) k - g k| := by
          have := norm_tsum_le_tsum_norm (f := fun k : ℕ => (primesFrom N).indicator
            (fun k => Real.log ‖rankinFactor S T k s‖) k - g k)
            (by simpa only [Real.norm_eq_abs] using hsumabs)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' k : ℕ, (d : ℝ) * d * (k : ℝ) ^ (-2 : ℝ) :=
          Summable.tsum_le_tsum hterm hsumabs (hsum2.mul_left _)
      _ = (d : ℝ) * d * ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ) := tsum_mul_left
  · refine ⟨C0, ?_⟩
    filter_upwards [hP] with s hF
    obtain ⟨F, hprod, -, hb⟩ := hF
    show |Real.log ‖∏' p : primesFrom N, rankinFactor S T p s‖ - _| ≤ _
    rw [hprod.tprod_eq]
    exact hb

theorem blocks_pos {S : ParameterSystem} {k : ℕ} {τ : Fin k → ParameterSystem}
    (hS : AgreeAE S (unionSystem τ)) (hne : ∀ p, Nat.Prime p → S p ≠ 0) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨p, hp, _, h⟩ := exists_prime_of_eventually hS
  exact hne p hp ((h hp).trans (by simp [unionSystem]))

theorem le_poleOrder_self {k : ℕ} (τ : Fin k → ParameterSystem) : k ≤ poleOrder τ τ := by
  classical
  unfold poleOrder
  rw [Fintype.sum_prod_type]
  calc k = ∑ i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, if AgreeAE (τ i) (τ j) then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := Finset.single_le_sum (f := fun j : Fin k => if AgreeAE (τ i) (τ j) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simpa [AgreeAE.refl] using this

theorem lem_aut_self (C : CuspData) {d : ℕ} {S : ParameterSystem} (hS : Decomposes C S)
    (hSu : UnitSystem d S) (hne : ∀ p, Nat.Prime p → S p ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ HasRankinPole S S K ∧ ∀ c : ℂ, PairLaw S S c → c.re = K := by
  obtain ⟨k, ν, τ, hτ, hSa⟩ := decomposes_cusp C hS hSu
  have hP := rankin_pole_of_blocks C hτ hτ hSa hSa
  refine ⟨_, ?_, hP, fun c hc => coeff_eq_pole hP hSu hSu hc⟩
  exact lt_of_lt_of_le (blocks_pos hSa hne) (le_poleOrder_self τ)

theorem not_decomposes_of_law (C : CuspData) {d : ℕ} {S : ParameterSystem} (hSu : UnitSystem d S)
    (hne : ∀ p, Nat.Prime p → S p ≠ 0) {c : ℂ} (hc : PairLaw S S c)
    (hcK : ∀ K : ℕ, 0 < K → c.re ≠ K) : ¬ Decomposes C S := by
  intro hS
  obtain ⟨K, hK, -, hlaw⟩ := lem_aut_self C hS hSu hne
  exact hcK K hK (hlaw c hc)

theorem pairLaw_zero_of_summable {S : ParameterSystem}
    (h : Summable fun p : Nat.Primes => ‖(S p).sum‖ ^ 2 / (p : ℝ)) : PairLaw S S 0 := by
  set g : ℕ → ℝ := fun n => ‖(S n).sum‖ ^ 2 / (n : ℝ)
  have hg : Summable ({p : ℕ | p.Prime}.indicator g) :=
    (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime}) (f := g)).mp h
  refine ⟨∑' n, {p : ℕ | p.Prime}.indicator g n, Eventually.of_forall fun x => ?_⟩
  rw [zero_mul, sub_zero]
  unfold primeSumTo
  refine (norm_sum_le _ _).trans ?_
  have he : ∀ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ‖(S p).sum * conj (S p).sum / (p : ℂ)‖ = {p : ℕ | p.Prime}.indicator g p := by
    intro p hp
    rw [Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from (Finset.mem_filter.mp hp).2)]
    simp only [g]
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast, sq]
  rw [Finset.sum_congr rfl he]
  exact hg.sum_le_tsum _ fun n _ => Set.indicator_nonneg (fun n _ => by positivity) n

theorem agree_of_unit_laws (C : CuspData) {d : ℕ} {S T : ParameterSystem} (hS : Decomposes C S)
    (hT : Decomposes C T) (hSu : UnitSystem d S) (hTu : UnitSystem d T)
    (hSne : ∀ p, Nat.Prime p → S p ≠ 0) (hTne : ∀ p, Nat.Prime p → T p ≠ 0)
    (h11 : PairLaw S S 1) (h22 : PairLaw T T 1) (h12 : PairLaw S T 1) : AgreeAE S T := by
  classical
  obtain ⟨k, ν, τ, hτ, hSa⟩ := decomposes_cusp C hS hSu
  obtain ⟨k', ν', τ', hτ', hTa⟩ := decomposes_cusp C hT hTu
  have e11 := coeff_eq_pole (rankin_pole_of_blocks C hτ hτ hSa hSa) hSu hSu h11
  have e22 := coeff_eq_pole (rankin_pole_of_blocks C hτ' hτ' hTa hTa) hTu hTu h22
  have e12 := coeff_eq_pole (rankin_pole_of_blocks C hτ hτ' hSa hTa) hSu hTu h12
  have q11 : poleOrder τ τ = 1 := by
    have : (poleOrder τ τ : ℝ) = 1 := by rw [← e11]; simp
    exact_mod_cast this
  have q22 : poleOrder τ' τ' = 1 := by
    have : (poleOrder τ' τ' : ℝ) = 1 := by rw [← e22]; simp
    exact_mod_cast this
  have q12 : poleOrder τ τ' = 1 := by
    have : (poleOrder τ τ' : ℝ) = 1 := by rw [← e12]; simp
    exact_mod_cast this
  have hk : k = 1 := le_antisymm (q11 ▸ le_poleOrder_self τ) (blocks_pos hSa hSne)
  have hk' : k' = 1 := le_antisymm (q22 ▸ le_poleOrder_self τ') (blocks_pos hTa hTne)
  subst hk hk'
  have hag : AgreeAE (τ 0) (τ' 0) := by
    by_contra hn
    rw [poleOrder, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one, ite_eq_right hn] at q12
    exact absurd q12 (by norm_num)
  have hu : ∀ σ : Fin 1 → ParameterSystem, unionSystem σ = σ 0 := by
    intro σ
    funext p
    simp [unionSystem]
  rw [hu] at hSa hTa
  exact hSa.trans (hag.trans hTa.symm)

end Selberg.Automorphic
