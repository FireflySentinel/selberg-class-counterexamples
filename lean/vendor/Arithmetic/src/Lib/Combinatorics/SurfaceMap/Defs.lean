module

public import Mathlib

@[expose] public section

namespace PlaneNet

variable {E V : Type}

abbrev Dart (E : Type) := E × Bool

def Dart.flip (d : Dart E) : Dart E := (d.1, !d.2)

def legDarts (A : Type) (q : ℕ) : List (Dart (Fin q ⊕ A)) := .ofFn fun i => (.inl i, false)

abbrev renameEdges {Λ A A' : Type} (f : A → A') :
    Dart (Λ ⊕ A) → Dart (Λ ⊕ A') := Prod.map (.map id f) id

abbrev dartsOf (k : Multiset (List (Dart E))) : Multiset (Dart E) := k.bind .ofList

open Classical in

structure HasBoundary {α : Type} (σ : α → α) (m o : Multiset α) : Prop where
  nodup : m.Nodup
  eq_filter : o = m.filter (σ · ∉ m)

abbrev IsCombinatorialMap (k : Multiset (List (Dart E))) (out : List (Dart E)) : Prop :=
  HasBoundary Dart.flip (dartsOf k) out

def IsAdjacent (M : V → List (Dart E)) (u v : V) : Prop := ∃ d ∈ M u, d.flip ∈ M v

def HasConnectedClusters {N : Type} (M : V → List (Dart E)) (a : V → N) : Prop :=
  ∀ u v, a u = a v → Relation.ReflTransGen (fun x y => a x = a y ∧ IsAdjacent M x y) u v

section Group
open Pointwise
variable {G : Type} [Group G]

variable (G) in

def normalSubsets : Submonoid (Set G) where
  carrier := {S | ∀ a, ∀ g ∈ S, a * g * a⁻¹ ∈ S}
  one_mem' := by simp
  mul_mem' := by
    rintro S T hS hT a _ ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, hS a s hs, _, hT a t ht, by group⟩

instance : CommMonoid (normalSubsets G) where
  mul_comm :=
    have le (S T : normalSubsets G) : S * T ≤ T * S :=
      Set.mul_subset_iff.2 fun s hs t ht => ⟨_, T.2 s t ht, s, hs, by simp⟩
    fun S T => (le S T).antisymm (le T S)

instance : IsOrderedMonoid (normalSubsets G) where
  mul_le_mul_left _ _ h _ := Set.mul_subset_mul_right h

def conjClass (g : G) : normalSubsets G :=
  ⟨conjugatesOf g, fun a _ hh => hh.trans (isConj_iff.2 ⟨a, rfl⟩)⟩

variable (G) in

def commutators : normalSubsets G := ⟨commutatorSet G, by
  rintro a _ ⟨x, y, rfl⟩
  exact ⟨_, _, (conjugate_commutatorElement ..).symm⟩⟩

end Group

def GenusLE (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] ⦃f : Dart E → G⦄, f.Semiconj Dart.flip Inv.inv →
    conjClass (out.map f).prod ≤ (k.map fun l => conjClass (l.map f).prod).prod * commutators G ^ γ

@[mk_iff] structure IsMapOfGenus (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) :
    Prop extends toIsCombinatorialMap : IsCombinatorialMap k out where
  genusLE : GenusLE k out γ

abbrev IsDisc {A : Type} {q : ℕ} (k : Multiset (List (Dart (Fin q ⊕ A)))) : Prop :=
  IsMapOfGenus k (legDarts A q) 0

end PlaneNet
