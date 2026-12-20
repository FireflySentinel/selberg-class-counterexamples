module

public import SelbergOrthogonality.Automorphic.Cusp.ParForm
public import SelbergOrthogonality.Automorphic.Cusp.Reduction
public import SelbergOrthogonality.Automorphic.HC.Input

@[expose] public section

noncomputable section

open Finset Filter

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem intertwines_smPer {Z : Submodule ℂ (Fn n)} {a : ℕ} (hZ : ∀ φ ∈ Z, φ ∈ HC.smPer n a) :
    Intertwines (ctL n a) Z where
  fin φ hφ h := by
    rw [ctL_apply ((HC.smPer_nice (hZ φ hφ)).rightFinite h), ctL_apply (HC.smPer_nice (hZ φ hφ))]
    exact ct_rightFinite (HC.smPer_nice (hZ φ hφ)) h
  real φ hφ k _ := by
    rw [ctL_apply ((HC.smPer_nice (hZ φ hφ)).rightReal k), ctL_apply (HC.smPer_nice (hZ φ hφ))]
    exact ct_rightReal (HC.smPer_nice (hZ φ hφ)) k
  lie φ hφ X := by
    rw [ctL_apply (HC.smPer_nice (HC.smPer_lieDeriv (hZ φ hφ) X)),
      ctL_apply (HC.smPer_nice (hZ φ hφ))]
    exact ct_lieDeriv (hZ φ hφ).1 (hZ φ hφ).2 X
  smooth φ hφ := by
    rw [ctL_apply (HC.smPer_nice (hZ φ hφ))]
    exact ct_lieSmooth (hZ φ hφ).1 (hZ φ hφ).2

structure CtFacts (n : ℕ) : Prop where
  par : ∀ {C : Finset ℕ} {d : ℕ} {φ : Fn n}, IsParForm C φ → 0 < d → d < n →
    IsParForm (insert d C) (ct d φ)
  smPer : ∀ {C : Finset ℕ} {φ : Fn n}, IsParForm C φ → ∀ d, φ ∈ HC.smPer n d
  comm : ∀ {c d : ℕ} {φ : Fn n}, φ ∈ HC.smPer n c → φ ∈ HC.smPer n d → ct c (ct d φ) = ct d (ct c φ)

structure ParState (Z Y : Submodule ℂ (Fn n)) (C D : Finset ℕ) : Prop where
  pair : IrredPair Z Y
  par : ∀ φ ∈ Z, IsParForm C φ
  cusp : ∀ φ ∈ Z, ∀ d ∈ D, ct d φ = 0

theorem ct_zero' (d : ℕ) : ct d (0 : Fn n) = 0 := by
  rw [← ctL_apply (nice_zero d), map_zero]

theorem ParState.step (hF : CtFacts n) {Z Y : Submodule ℂ (Fn n)} {C D : Finset ℕ}
    (hS : ParState Z Y C D) {d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
    ∃ Z' Y' : Submodule ℂ (Fn n), (ParState Z' Y' C (insert d D) ∨ ParState Z' Y' (insert d C) D) ∧
      ∀ p β, SatakeAt Z Y p β → SatakeAt Z' Y' p β := by
  have hsm : ∀ φ ∈ Z, φ ∈ HC.smPer n d := fun φ hφ => hF.smPer (hS.par φ hφ) d
  have hc := intertwines_smPer hsm
  rcases hS.pair.dichotomy hc with ⟨hK, hcov⟩ | ⟨hIm, hker⟩
  · refine ⟨_, _, Or.inl ⟨hK, fun φ hφ => hS.par φ hφ.1, fun φ hφ d' hd' => ?_⟩, fun p β h =>
      satakeAt_restrict hS.pair.stableY.1 hK.stableZ.1 inf_le_left hcov h⟩
    rcases Finset.mem_insert.mp hd' with rfl | hd'
    · rw [← ctL_apply (HC.smPer_nice (hsm φ hφ.1))]
      exact LinearMap.mem_ker.mp hφ.2
    · exact hS.cusp φ hφ.1 d' hd'
  · refine ⟨_, _, Or.inr ⟨hIm, ?_, ?_⟩, fun p β h => satakeAt_map hS.pair.stableZ.1 hc.commutes hker h⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      rw [ctL_apply (HC.smPer_nice (hsm φ hφ))]
      exact hF.par (hS.par φ hφ) hd0 hdn
    · rintro _ ⟨φ, hφ, rfl⟩ d' hd'
      rw [ctL_apply (HC.smPer_nice (hsm φ hφ)), hF.comm (hF.smPer (hS.par φ hφ) d')
        (hsm φ hφ), hS.cusp φ hφ d' hd', ct_zero']

theorem par_reduce (hF : CtFacts n) {Z Y : Submodule ℂ (Fn n)} (hS : ParState Z Y ∅ ∅) :
    ∀ m : ℕ, ∃ (Z' Y' : Submodule ℂ (Fn n)) (C D : Finset ℕ), ParState Z' Y' C D ∧
      (∀ d, 0 < d → d < m → d < n → d ∈ C ∨ d ∈ D) ∧ (∀ c ∈ C, 0 < c ∧ c < n) ∧
      ∀ p β, SatakeAt Z Y p β → SatakeAt Z' Y' p β
  | 0 => ⟨Z, Y, ∅, ∅, hS, fun d _ h _ => absurd h (Nat.not_lt_zero d), by simp,
      fun _ _ h => h⟩
  | m + 1 => by
    obtain ⟨Z', Y', C, D, hS', hcov, hC, hsat⟩ := par_reduce hF hS m
    by_cases hm : 0 < m ∧ m < n
    · obtain ⟨Z'', Y'', hS'', hsat'⟩ := hS'.step hF hm.1 hm.2
      rcases hS'' with h | h
      · refine ⟨Z'', Y'', C, insert m D, h, fun d hd0 hdm hdn => ?_, hC,
          fun p β hb => hsat' p β (hsat p β hb)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hdm with hlt | rfl
        · exact (hcov d hd0 hlt hdn).imp id (Finset.mem_insert_of_mem)
        · exact Or.inr (Finset.mem_insert_self _ _)
      · refine ⟨Z'', Y'', insert m C, D, h, fun d hd0 hdm hdn => ?_, fun c hc => ?_,
          fun p β hb => hsat' p β (hsat p β hb)⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hdm with hlt | rfl
          · exact (hcov d hd0 hlt hdn).imp (Finset.mem_insert_of_mem) id
          · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp hc with rfl | hc
          · exact hm
          · exact hC c hc
    · refine ⟨Z', Y', C, D, hS', fun d hd0 hdm hdn => ?_, hC, hsat⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hdm with hlt | rfl
      · exact hcov d hd0 hlt hdn
      · exact absurd ⟨hd0, hdn⟩ hm

theorem par_final (hF : CtFacts n) {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) :
    ∃ (Z Y : Submodule ℂ (Fn n)) (C : Finset ℕ), IrredPair Z Y ∧
      (∀ φ ∈ Z, IsParForm C φ ∧ ∀ d, 0 < d → d < n → d ∉ C → ct d φ = 0) ∧
      (∀ c ∈ C, 0 < c ∧ c < n) ∧ ∀ p β, SatakeAt V W p β → SatakeAt Z Y p β := by
  have hS : ParState V W ∅ ∅ :=
    ⟨IrredPair.of_automorphicRep hVW (fun φ hφ => (hVW.1 φ hφ).lieSmooth), fun φ hφ => (hVW.1 φ hφ).isParForm, fun _ _ d hd => by simp at hd⟩
  obtain ⟨Z, Y, C, D, hS', hcov, hC, hsat⟩ := par_reduce hF hS n
  refine ⟨Z, Y, C, hS'.pair, fun φ hφ => ⟨hS'.par φ hφ, fun d hd0 hdn hdC => ?_⟩, hC, hsat⟩
  exact hS'.cusp φ hφ d ((hcov d hd0 hdn hdn).resolve_left hdC)

end Selberg.Automorphic.Cusp
