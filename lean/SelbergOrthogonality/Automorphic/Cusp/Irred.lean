module

public import SelbergOrthogonality.Automorphic.Cusp.Dichotomy

@[expose] public section

noncomputable section

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def hull (φ : Fn n) : Submodule ℂ (Fn n) := sInf {U | IsStable U ∧ φ ∈ U}

theorem stable_sInf {S : Set (Submodule ℂ (Fn n))} (hS : ∀ U ∈ S, IsStable U) :
    IsStable (sInf S) := by
  refine ⟨fun ψ hψ h => ?_, fun ψ hψ k hk => ?_, fun ψ hψ X => ?_⟩
  · rw [Submodule.mem_sInf] at hψ ⊢
    exact fun U hU => (hS U hU).1 ψ (hψ U hU) h
  · rw [Submodule.mem_sInf] at hψ ⊢
    exact fun U hU => (hS U hU).2.1 ψ (hψ U hU) k hk
  · rw [Submodule.mem_sInf] at hψ ⊢
    exact fun U hU => (hS U hU).2.2 ψ (hψ U hU) X

theorem mem_hull (φ : Fn n) : φ ∈ hull φ := Submodule.mem_sInf.mpr fun _ hU => hU.2

theorem hull_le {φ : Fn n} {U : Submodule ℂ (Fn n)} (hU : IsStable U) (hφ : φ ∈ U) : hull φ ≤ U :=
  sInf_le ⟨hU, hφ⟩

theorem stable_hull (φ : Fn n) : IsStable (hull φ) := stable_sInf fun _ hU => hU.1

theorem stable_bot : IsStable (⊥ : Submodule ℂ (Fn n)) := by
  refine ⟨fun ψ hψ h => ?_, fun ψ hψ k _ => ?_, fun ψ hψ X => ?_⟩
  · rw [Submodule.mem_bot] at hψ ⊢
    subst hψ
    rfl
  · rw [Submodule.mem_bot] at hψ ⊢
    subst hψ
    rfl
  · rw [Submodule.mem_bot] at hψ ⊢
    subst hψ
    exact lieDeriv_zero X

theorem exists_irredPair_above {φ : Fn n} (hs : ∀ ψ ∈ hull φ, LieSmooth ψ)
    {B : Submodule ℂ (Fn n)} (hB : IsStable B) (hBV : B ≤ hull φ) (hφ : φ ∉ B) :
    ∃ Y, IrredPair (hull φ) Y ∧ φ ∉ Y ∧ B ≤ Y := by
  set s : Set (Submodule ℂ (Fn n)) := {U | IsStable U ∧ U ≤ hull φ ∧ φ ∉ U} with hs_def
  have ih : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    have hmem : ∀ x, x ∈ sSup c ↔ ∃ U ∈ c, x ∈ U := fun x =>
      Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn
    refine ⟨sSup c, ⟨⟨fun ψ hψ h => ?_, fun ψ hψ k hk => ?_, fun ψ hψ X => ?_⟩,
      sSup_le fun U hU => (hcs hU).2.1, fun h => ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨U, hU, hx⟩ := (hmem _).mp hψ
      exact (hmem _).mpr ⟨U, hU, (hcs hU).1.1 _ hx h⟩
    · obtain ⟨U, hU, hx⟩ := (hmem _).mp hψ
      exact (hmem _).mpr ⟨U, hU, (hcs hU).1.2.1 _ hx k hk⟩
    · obtain ⟨U, hU, hx⟩ := (hmem _).mp hψ
      exact (hmem _).mpr ⟨U, hU, (hcs hU).1.2.2 _ hx X⟩
    · obtain ⟨U, hU, hx⟩ := (hmem _).mp h
      exact (hcs hU).2.2 hx
  obtain ⟨Y, hBY, hY⟩ := zorn_le_nonempty₀ s ih B ⟨hB, hBV, hφ⟩
  refine ⟨Y, ⟨stable_hull φ, hY.1.1, lt_of_le_of_ne hY.1.2.1 fun e => hY.1.2.2 (e ▸ mem_hull φ),
    fun U hU hYU hUZ => ?_, hs⟩, hY.1.2.2, hBY⟩
  by_cases hφU : φ ∈ U
  · exact Or.inr (le_antisymm hUZ (hull_le hU hφU))
  · exact Or.inl (le_antisymm (hY.2 ⟨hU, hUZ, hφU⟩ hYU) hYU)

theorem exists_irredPair {A : Submodule ℂ (Fn n)} (hA : IsStable A) (hs : ∀ ψ ∈ A, LieSmooth ψ)
    {φ : Fn n} (hφA : φ ∈ A) (hφ : φ ≠ 0) :
    ∃ Y, IrredPair (hull φ) Y ∧ φ ∉ Y ∧ hull φ ≤ A := by
  have hZA := hull_le hA hφA
  obtain ⟨Y,hY,hn,-⟩ := exists_irredPair_above (φ := φ) (fun ψ hψ => hs ψ (hZA hψ))
    stable_bot bot_le (by rw [Submodule.mem_bot]; exact hφ)
  exact ⟨Y,hY,hn,hZA⟩

end Selberg.Automorphic.Cusp
