module

public import SelbergOrthogonality.Automorphic.Input
public import SelbergOrthogonality.Automorphic.Laws
public import SelbergOrthogonality.Automorphic.Unramified

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace Selberg.Automorphic

open Selberg

open Classical in
def cuspOfInput (h : RankinSelbergInput) : CuspData where
  Cusp := h.choose
  central := h.choose_spec.2.1
  twist := fun n σ hσ t => h.choose_spec.2.2.1 n σ hσ t
  rankin := by
    intro n n' σ hσ σ' hσ'
    exact h.choose_spec.2.2.2 n n' σ hσ σ' hσ'

theorem decomposes_of_input (h : RankinSelbergInput) {S : ParameterSystem}
    (hS : NearlyAutomorphic S) : Decomposes (cuspOfInput h) S := by
  obtain ⟨k, ν, σ, s, hσ, hag⟩ := h.choose_spec.1 S hS
  exact ⟨k, ν, σ, s, hσ, hag⟩

theorem not_nearly_of_law (h : RankinSelbergInput) {d : ℕ} {S : ParameterSystem}
    (hSu : UnitSystem d S) (hne : ∀ p, Nat.Prime p → S p ≠ 0) {c : ℂ} (hc : PairLaw S S c)
    (hcK : ∀ K : ℕ, 0 < K → c.re ≠ K) : ¬ NearlyAutomorphic S := fun hS =>
  not_decomposes_of_law (cuspOfInput h) hSu hne hc hcK (decomposes_of_input h hS)

theorem not_both_nearly (h : RankinSelbergInput) {d : ℕ} {S T : ParameterSystem}
    (hSu : UnitSystem d S) (hTu : UnitSystem d T)
    (hSne : ∀ p, Nat.Prime p → S p ≠ 0) (hTne : ∀ p, Nat.Prime p → T p ≠ 0)
    (h11 : PairLaw S S 1) (h22 : PairLaw T T 1) (h12 : PairLaw S T 1)
    (hdist : ∀ χ : PrimChar, twist (eulerCoeff fun p => LParam.localFactor (S p)) χ ≠
      twist (eulerCoeff fun p => LParam.localFactor (T p)) χ) :
    ¬ (NearlyAutomorphic S ∧ NearlyAutomorphic T) := fun hST =>
  not_both_decompose (cuspOfInput h) (decomposes_of_input h hST.1) (decomposes_of_input h hST.2)
    hSu hTu hSne hTne h11 h22 h12 hdist

theorem unitFactor_eq_localFactor {d : ℕ} (α : ℕ → Fin d → ℂ) (p : ℕ) :
    unitFactor (α p) = LParam.localFactor (satakeOf α p) := by
  unfold unitFactor LParam.localFactor satakeOf
  rw [Multiset.map_map]
  rfl

theorem unitEuler_eq {d : ℕ} {G : Coeff} {α : ℕ → Fin d → ℂ} (hG : UnitEuler d G α) :
    G = eulerCoeff fun p => LParam.localFactor (satakeOf α p) := by
  rw [hG.2]
  congr 1
  funext p
  exact unitFactor_eq_localFactor α p

theorem unitSystem_satakeOf {d : ℕ} {G : Coeff} {α : ℕ → Fin d → ℂ} (hG : UnitEuler d G α) :
    UnitSystem d (satakeOf α) := by
  intro p hp
  refine ⟨by simp [satakeOf], fun a ha => ?_⟩
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp ha
  exact (hG.1 p hp).1 j

theorem satakeOf_ne_zero {d : ℕ} (hd : 1 ≤ d) (α : ℕ → Fin d → ℂ) (p : ℕ) : satakeOf α p ≠ 0 := by
  intro h
  have := congrArg Multiset.card h
  simp [satakeOf] at this
  omega

theorem not_nearly_of_summable (h : RankinSelbergInput) {d : ℕ} (hd : 1 ≤ d) {G : Coeff}
    {α : ℕ → Fin d → ℂ} (hG : UnitEuler d G α)
    (hs : Summable fun p : Nat.Primes => ‖G p‖ ^ 2 / (p : ℝ)) :
    ¬ NearlyAutomorphic (satakeOf α) := by
  have e : ∀ p : Nat.Primes, G p = (satakeOf α p).sum := fun p => by
    rw [unitEuler_eq hG, eulerCoeff_localFactor_prime _ p.2]
  simp only [e] at hs
  refine not_nearly_of_law h (unitSystem_satakeOf hG) (fun p _ => satakeOf_ne_zero hd α p)
    (pairLaw_zero_of_summable hs) fun K hK hre => ?_
  have h' : (0 : ℝ) = K := by simpa using hre
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  linarith

theorem unitSystem_of_repProps {d : ℕ} {P : LParam} (hP : P.RepProps d) : UnitSystem d P.satake :=
  fun p hp => ⟨(hP.1.1 p hp).le, hP.2.2.2.1.1 p hp⟩

theorem satake_ne_zero_of_repProps {d : ℕ} (hd : 1 ≤ d) {P : LParam} (hP : P.RepProps d) {p : ℕ}
    (hp : p.Prime) : P.satake p ≠ 0 := by
  intro h
  have := hP.1.1 p hp
  rw [h, Multiset.card_zero] at this
  omega

theorem twists_pick (h : RankinSelbergInput) {d : ℕ} (hd : 1 ≤ d) (P : Fin 3 → LParam)
    (hrep : ∀ i, (P i).RepProps d)
    (hlaw : ∀ i j, SumAsymp (P i).finiteL (P j).finiteL 1 loglog)
    (hdist : ∀ i j, i ≠ j → ∀ χ : PrimChar, twist (P i).finiteL χ ≠ twist (P j).finiteL χ) :
    ∃ f : Bool → Fin 3, f true ≠ f false ∧ ∀ b, ¬ NearlyAutomorphic (P (f b)).satake := by
  have hb : ∀ i j, i ≠ j → ¬ (NearlyAutomorphic (P i).satake ∧ NearlyAutomorphic (P j).satake) :=
    fun i j hij => not_both_nearly h (unitSystem_of_repProps (hrep i))
      (unitSystem_of_repProps (hrep j)) (fun p hp => satake_ne_zero_of_repProps hd (hrep i) hp)
      (fun p hp => satake_ne_zero_of_repProps hd (hrep j) hp) (pairLaw_of_sumAsymp (hlaw i i))
      (pairLaw_of_sumAsymp (hlaw j j)) (pairLaw_of_sumAsymp (hlaw i j)) (hdist i j hij)
  by_cases h0 : NearlyAutomorphic (P 0).satake
  · refine ⟨fun b => if b then 1 else 2, by decide, fun b => ?_⟩
    cases b
    · exact fun h2 => hb 0 2 (by decide) ⟨h0, h2⟩
    · exact fun h1 => hb 0 1 (by decide) ⟨h0, h1⟩
  · by_cases h1 : NearlyAutomorphic (P 1).satake
    · refine ⟨fun b => if b then 0 else 2, by decide, fun b => ?_⟩
      cases b
      · exact fun h2 => hb 1 2 (by decide) ⟨h1, h2⟩
      · exact h0
    · exact ⟨fun b => if b then 0 else 1, by decide, fun b => by cases b <;> assumption⟩

end Selberg.Automorphic
