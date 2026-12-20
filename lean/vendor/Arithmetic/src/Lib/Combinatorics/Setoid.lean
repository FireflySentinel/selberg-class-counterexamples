module

public import Mathlib

@[expose] public section

namespace Setoid

variable {α β : Type*} {ι : Sort*}

theorem iInf_iff {Y : ι → Setoid α} {a b : α} : (⨅ i, Y i) a b ↔ ∀ i, Y i a b := by
  rw [← sInf_range, sInf_iff, Set.forall_mem_range]

theorem comap_iInf (f : α → β) (Y : ι → Setoid β) : (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f :=
  gc_map_comap.u_iInf

abbrev refineFibers (c : α → β) (Y : β → Setoid α) : Setoid α where
  r s t := c s = c t ∧ Y (c s) s t
  iseqv := ⟨fun _ => ⟨rfl, (Y _).refl' _⟩, fun ⟨eq, h⟩ => ⟨eq.symm, eq ▸ (Y _).symm' h⟩,
    fun ⟨eq, h⟩ ⟨eq', h'⟩ => ⟨eq.trans eq', (Y _).trans' h (eq ▸ h')⟩⟩

end Setoid
