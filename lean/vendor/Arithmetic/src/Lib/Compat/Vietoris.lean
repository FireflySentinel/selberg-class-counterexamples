module

public import Mathlib

@[expose] public section

open Set

namespace TopologicalSpace

variable {α : Type*} [TopologicalSpace α]

attribute [local instance] TopologicalSpace.vietoris

theorem vietoris.isClosed_supersets [T1Space α] (s : Set α) : IsClosed {t | s ⊆ t} := by
  simp_rw [Set.subset_def, Set.ofPred_forall]
  refine isClosed_biInter fun x _ => ?_
  simp_rw [← inter_singleton_nonempty]
  exact vietoris.isClosed_inter_nonempty_of_isClosed isClosed_singleton

instance [T2Space α] : OrderClosedTopology (Compacts α) where
  isClosed_le' := by
    simp_rw [← sup_eq_right]
    exact isClosed_eq (by fun_prop) (by fun_prop)

theorem NonemptyCompacts.isClosed_supersets [T1Space α] (s : Set α) :
    IsClosed {K : NonemptyCompacts α | s ⊆ ↑K} :=
  (vietoris.isClosed_supersets s).preimage NonemptyCompacts.continuous_coe

instance [T1Space α] : ClosedIciTopology (NonemptyCompacts α) where
  isClosed_Ici _ := NonemptyCompacts.isClosed_supersets _

instance [T2Space α] : OrderClosedTopology (NonemptyCompacts α) where
  isClosed_le' := isClosed_le_prod.preimage <|
    NonemptyCompacts.continuous_toCompacts.prodMap NonemptyCompacts.continuous_toCompacts

theorem NonemptyCompacts.isClosed_setOfPred_mem [T2Space α] :
    IsClosed {p : α × NonemptyCompacts α | p.1 ∈ p.2} := by
  simp_rw [← NonemptyCompacts.singleton_le_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

end TopologicalSpace
