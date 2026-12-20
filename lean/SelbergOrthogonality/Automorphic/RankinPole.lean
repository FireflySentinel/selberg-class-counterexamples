module

public import SelbergOrthogonality.Automorphic.PrimeAbel

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic

theorem AgreeAE.refl (S : ParameterSystem) : AgreeAE S S := Eventually.of_forall fun _ _ => rfl

theorem AgreeAE.symm {S T : ParameterSystem} (h : AgreeAE S T) : AgreeAE T S :=
  h.mono fun _ hp hpr => (hp hpr).symm

theorem AgreeAE.trans {S T U : ParameterSystem} (h : AgreeAE S T) (h' : AgreeAE T U) :
    AgreeAE S U :=
  (h.and h').mono fun _ hp hpr => (hp.1 hpr).trans (hp.2 hpr)

theorem exists_prime_of_eventually {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) :
    ∃ p, Nat.Prime p ∧ 2 ≤ p ∧ P p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (N + 2)
  exact ⟨p, hp2, by omega, hN p (by omega)⟩

theorem norm_multiset_prod_eq (m : Multiset ℂ) : ‖m.prod‖ = (m.map fun x => ‖x‖).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

theorem shift_re_zero {m : Multiset ℂ} {p : ℕ} (hp : Nat.Prime p) (hz : ‖m.prod‖ = 1)
    (hm : m ≠ 0) (s : ℂ) (hu : ∀ α ∈ m.map fun α => α * (p : ℂ) ^ (-s), ‖α‖ = 1) :
    s.re = 0 := by
  have hn : Multiset.card m ≠ 0 := fun h => hm (Multiset.card_eq_zero.mp h)
  have hprod : ‖(m.map fun α => α * (p : ℂ) ^ (-s)).prod‖ = 1 := by
    rw [norm_multiset_prod_eq]
    rw [Multiset.map_congr rfl fun α hα => hu α hα, Multiset.map_const', Multiset.prod_replicate,
      one_pow]
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hshift : (m.map fun α => α * (p : ℂ) ^ (-s)).prod =
      m.prod * ((p : ℂ) ^ (-s)) ^ Multiset.card m := by
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.map_id']
  rw [hshift, norm_mul, hz, one_mul, norm_pow, Complex.norm_natCast_cpow_of_pos hp.pos] at hprod
  have h1 : (p : ℝ) ^ (-s).re = 1 :=
    (pow_eq_one_iff_of_nonneg (Real.rpow_nonneg hpos.le _) hn).mp hprod
  have h2 : (-s).re = 0 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rcases lt_trichotomy (-s).re 0 with hlt | heq | hgt
    · have := Real.rpow_lt_one_of_one_lt_of_neg hp1 hlt
      linarith
    · exact heq
    · have := Real.one_lt_rpow hp1 hgt
      linarith
  simpa using h2

theorem shift_absorb (C : CuspData) {n : ℕ} {σ : ParameterSystem} (hσ : σ ∈ C.Cusp n) (s : ℂ)
    (hu : ∀ᶠ p in atTop, Nat.Prime p → ∀ α ∈ shiftSystem σ s p, ‖α‖ = 1) :
    ∃ τ ∈ C.Cusp n, AgreeAE (shiftSystem σ s) τ := by
  by_cases h0 : ∀ᶠ p in atTop, Nat.Prime p → σ p = 0
  · exact ⟨σ, hσ, h0.mono fun p hp hpr => by simp [shiftSystem, hp hpr]⟩
  · rw [Filter.not_eventually] at h0
    obtain ⟨p, ⟨hz, hu⟩, hne⟩ := (((C.central n σ hσ).and hu).and_frequently h0).exists
    have hpr : Nat.Prime p := by
      by_contra h
      exact hne fun h' => absurd h' h
    have hne' : σ p ≠ 0 := fun h => hne fun _ => h
    have hre := shift_re_zero hpr (hz hpr) hne' s (hu hpr)
    have : s = s.im * Complex.I := by
      apply Complex.ext <;> simp [hre]
    refine ⟨shiftSystem σ (s.im * Complex.I), C.twist n σ hσ s.im, ?_⟩
    rw [← this]
    exact AgreeAE.refl _

theorem unionSystem_congr {k : ℕ} {τ τ' : Fin k → ParameterSystem} (h : ∀ i, AgreeAE (τ i) (τ' i)) :
    AgreeAE (unionSystem τ) (unionSystem τ') := by
  have := (Filter.eventually_all.mpr h)
  refine this.mono fun p hp hpr => ?_
  simp only [unionSystem]
  exact Finset.sum_congr rfl fun i _ => hp i hpr

theorem mem_unionSystem {k : ℕ} {τ : Fin k → ParameterSystem} {p : ℕ} {α : ℂ} (i : Fin k)
    (h : α ∈ τ i p) : α ∈ unionSystem τ p := by
  simp only [unionSystem]
  exact Multiset.mem_of_le (Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨i, mem_univ_val i, rfl⟩))
    h

theorem decomposes_cusp (C : CuspData) {d : ℕ} {S : ParameterSystem} (hS : Decomposes C S)
    (hu : UnitSystem d S) :
    ∃ (k : ℕ) (ν : Fin k → ℕ) (τ : Fin k → ParameterSystem),
      (∀ i, τ i ∈ C.Cusp (ν i)) ∧ AgreeAE S (unionSystem τ) := by
  obtain ⟨k, ν, σ, s, hσ, hag⟩ := hS
  have hblock : ∀ i, ∃ τ ∈ C.Cusp (ν i), AgreeAE (shiftSystem (σ i) (s i)) τ := by
    intro i
    refine shift_absorb C (hσ i) (s i) (hag.mono fun p hp hpr α hα => ?_)
    have hmem : α ∈ S p := by
      rw [hp hpr]
      exact mem_unionSystem i hα
    exact (hu p hpr).2 α hmem
  choose τ hτ hτa using hblock
  exact ⟨k, ν, τ, hτ, hag.trans (unionSystem_congr hτa)⟩

theorem map_finset_sum {ι : Type*} (s : Finset ι) (A : ι → Multiset ℂ) (f : ℂ → ℂ) :
    (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) A s

theorem multiset_prod_map_finset_prod {ι : Type*} (s : Finset ι) (m : Multiset ℂ) (f : ℂ → ι → ℂ) :
    (m.map fun a => ∏ i ∈ s, f a i).prod = ∏ i ∈ s, (m.map fun a => f a i).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih, Finset.prod_mul_distrib]

theorem rankinFactor_union {k k' : ℕ} (τ : Fin k → ParameterSystem) (τ' : Fin k' → ParameterSystem)
    (p : ℕ) (s : ℂ) :
    rankinFactor (unionSystem τ) (unionSystem τ') p s =
      ∏ ij : Fin k × Fin k', rankinFactor (τ ij.1) (τ' ij.2) p s := by
  simp only [rankinFactor, unionSystem, map_finset_sum, Multiset.prod_sum]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact multiset_prod_map_finset_prod _ _ _

theorem rankinFactor_congr {S S' T T' : ParameterSystem} {p : ℕ} (hS : S p = S' p)
    (hT : T p = T' p) (s : ℂ) : rankinFactor S T p s = rankinFactor S' T' p s := by
  simp only [rankinFactor, hS, hT]

open scoped Classical in
def poleOrder {k k' : ℕ} (τ : Fin k → ParameterSystem) (τ' : Fin k' → ParameterSystem) : ℕ :=
  ∑ ij : Fin k × Fin k', if AgreeAE (τ ij.1) (τ' ij.2) then 1 else 0

def HasRankinPole (S T : ParameterSystem) (K : ℕ) : Prop :=
  ∀ᶠ N in atTop, LogPole S T N K

open scoped Classical in
theorem rankin_pole_of_blocks (C : CuspData) {S T : ParameterSystem} {k k' : ℕ}
    {ν : Fin k → ℕ} {ν' : Fin k' → ℕ} {τ : Fin k → ParameterSystem} {τ' : Fin k' → ParameterSystem}
    (hτ : ∀ i, τ i ∈ C.Cusp (ν i)) (hτ' : ∀ j, τ' j ∈ C.Cusp (ν' j))
    (hS : AgreeAE S (unionSystem τ)) (hT : AgreeAE T (unionSystem τ')) :
    HasRankinPole S T (poleOrder τ τ') := by
  have hpair : ∀ ij : Fin k × Fin k', ∀ᶠ N in atTop,
      LogPole (τ ij.1) (τ' ij.2) N (if AgreeAE (τ ij.1) (τ' ij.2) then 1 else 0) :=
    fun ij => C.rankin _ _ _ (hτ ij.1) _ (hτ' ij.2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hS.and hT)
  filter_upwards [Filter.eventually_all.mpr hpair, eventually_ge_atTop N₀] with N hN hN0
  choose D hD using hN
  refine ⟨∑ ij, D ij, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hD] with s hs
  choose L hL hL0 hLb using hs
  refine ⟨∏ ij, L ij, ?_, Finset.prod_ne_zero_iff.mpr fun ij _ => hL0 ij, ?_⟩
  · have hprod := hasProd_prod (s := (univ : Finset (Fin k × Fin k'))) fun ij _ => hL ij
    refine hprod.congr_fun fun p => ?_
    obtain ⟨hpN, hpr⟩ := (show (p : ℕ) ∈ primesFrom N from p.prop)
    have hag := hN₀ p (hN0.trans hpr)
    rw [rankinFactor_congr (hag.1 hpN) (hag.2 hpN), rankinFactor_union]
  · have hnorm : ‖∏ ij, L ij‖ = ∏ ij, ‖L ij‖ := norm_prod _ _
    rw [hnorm, Real.log_prod (fun ij _ => norm_ne_zero_iff.mpr (hL0 ij))]
    have hpo : ((poleOrder τ τ' : ℕ) : ℝ) * Real.log (1 / (s - 1)) =
        ∑ ij : Fin k × Fin k', ((if AgreeAE (τ ij.1) (τ' ij.2) then 1 else 0 : ℕ) : ℝ) *
          Real.log (1 / (s - 1)) := by
      unfold poleOrder
      rw [Nat.cast_sum, Finset.sum_mul]
    rw [hpo, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => hLb ij)

end Selberg.Automorphic
