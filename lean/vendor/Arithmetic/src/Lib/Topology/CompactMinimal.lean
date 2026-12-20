module

public import Mathlib

@[expose] public section

theorem IsCompact.exists_le_minimal {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {s : Set α} (hs : IsCompact s) {x : α} (hx : x ∈ s) :
    ∃ m ≤ x, Minimal (· ∈ s) m := by
  refine zorn_ge_nonempty₀ s (fun c subset chain y hy => ?_) x hx
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have directed : Directed (· ≥ ·) fun x : c => x.1 := chain.directedOn.directed_val
  obtain ⟨b, hb, le⟩ := hs.inter_iInter_nonempty (fun x : c => Set.Iic x.1) (fun _ => isClosed_Iic)
    fun u => (directed.finset_le u).elim fun b le => ⟨b.1, subset b.2, Set.mem_iInter₂.2 le⟩
  exact ⟨b, hb, fun x hx => Set.mem_iInter.1 le ⟨x, hx⟩⟩
