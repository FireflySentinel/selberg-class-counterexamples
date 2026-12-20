module

public import SelbergOrthogonality.Automorphic.Cusp.Irred
public import SelbergOrthogonality.Automorphic.Cusp.Propagate
public import SelbergOrthogonality.Automorphic.Cusp.Exact

@[expose] public section

noncomputable section

open Finset Filter Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem satakeAt_of_exact {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y) {φ : Fn n} (hφ : φ ∈ Z)
    (hφY : φ ∉ Y) {p : ℕ} {β : Fin n → ℂ} (he : ExactAt φ p β) : SatakeAt Z Y p β := by
  refine satakeAt_of_eigen hP hφ hφY (fun v hv κ hκ => ?_) (fun v hv k hk1 hkn => ?_)
  · rw [(he v hv).1 κ hκ, sub_self]
    exact Y.zero_mem
  · obtain rfl := pr_eq hv
    refine ⟨adR v n k, isCosetReps_adR v hkn, ?_⟩
    rw [← heckeL_apply, (he v hv).2 k hk1 hkn _ (isCosetReps_adR v hkn), satakeCoef, sub_self]
    exact Y.zero_mem

theorem cusp_of_exact (hn : 1 ≤ n) {A : Submodule ℂ (Fn n)} (hA : IsStable A)
    (hAa : ∀ ψ ∈ A, IsAutomorphicForm ψ) (hAc : ∀ ψ ∈ A, IsCuspForm ψ) {φ : Fn n} (hφA : φ ∈ A)
    (hφ0 : φ ≠ 0) {β : ℕ → Fin n → ℂ} (he : ∀ᶠ p in atTop, p.Prime → ExactAt φ p (β p)) :
    ∃ σ ∈ CuspSet n, ∃ s : ℂ, ∀ᶠ p in atTop, p.Prime →
      univ.val.map (β p) = (σ p).map (· * (p : ℂ) ^ (-s)) := by
  obtain ⟨Y, hP, hφY, hle⟩ := exists_irredPair hA (fun ψ hψ => (hAa ψ hψ).lieSmooth) hφA hφ0
  refine cusp_branch hn hP (fun ψ hψ => hAa ψ (hle hψ)) (fun ψ hψ => hAc ψ (hle hψ)) ?_
  filter_upwards [he] with p hp hpr
  exact ⟨β p, rfl, satakeAt_of_exact hP (mem_hull φ) hφY (hp hpr)⟩

end Selberg.Automorphic.Cusp
