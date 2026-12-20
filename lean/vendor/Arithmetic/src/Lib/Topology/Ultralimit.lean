module

public import Mathlib

@[expose] public section

open Filter Topology

theorem Ultrafilter.tendsto_limUnder_of_norm_le {I F : Type*} [SeminormedAddGroup F] [ProperSpace F]
    (𝒰 : Ultrafilter I) {u : I → F} {M : ℝ} (bounded : ∀ᶠ i in 𝒰, ‖u i‖ ≤ M) :
    Tendsto u 𝒰 (𝓝 (limUnder 𝒰 u)) :=
  have ⟨a, _, ha⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds' (𝒰.map u)
    (bounded.mono fun _ ↦ mem_closedBall_zero_iff.2)
  tendsto_nhds_limUnder ⟨a, ha⟩
