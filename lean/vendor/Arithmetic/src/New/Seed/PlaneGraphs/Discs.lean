module

public import Lib.Combinatorics.SurfaceMap.Basic

@[expose] public section

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E H A : Type} {e : ℕ}

theorem card_dartsOf_le {M : H → List (Dart E)} (deg : ∀ h, (M h).length ≤ 4) (m : Multiset H) :
    (dartsOf (m.map M)).card ≤ 4 * m.card := by
  simpa [mul_comm] using! Multiset.sum_le_card_nsmul (m.map (M · |>.length)) 4 (by simp [deg])

theorem nodup_of_nodup_dartsOf {M : H → List (Dart E)} (ne : ∀ h, M h ≠ []) {m : Multiset H}
    (once : (dartsOf (m.map M)).Nodup) : m.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 fun s rest twice => ?_
  have mem := List.head_mem (ne s)
  rw [twice, Multiset.map_cons] at once
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 once
  exact apart _ mem _ (by simp) mem

variable {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}

variable (k) in

@[mk_iff] structure ClosesInside : Prop where
  inner : InnerDartsPairUp k
  leg : excess Dart.flip (dartsOf k) (.inl 0, false) ≤ 1
  ne_zero : k ≠ 0

theorem closesInside_of_eq_one (inner : InnerDartsPairUp k)
    (once : excess Dart.flip (dartsOf k) (.inl 0, false) = 1) : ClosesInside k :=
  ⟨inner, once.le, fun empty => by simp [empty] at once⟩

def FormsDiscs (M : H → List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  ∀ m : Multiset H, ClosesInside (m.map M) → IsDisc (m.map M)

theorem FormsDiscs.eq_zero {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {S}
    (members : ∀ l ∈ S, l ∈ Set.range M) (inner : InnerDartsPairUp S)
    (rootless : (.inl 0, false) ∉ dartsOf S) : S = 0 := by
  have leg : excess Dart.flip (dartsOf S) (.inl 0, false) ≤ 1 := by
    rw [excess_flip, Multiset.count_eq_zero.2 rootless]
    lia
  have : CanLift _ H M (· ∈ Set.range M) := ⟨fun _ => id⟩
  lift S to Multiset H using members
  exact by_contra fun ne => rootless ((h S ⟨inner, leg, ne⟩).leg_mem 0)

theorem FormsDiscs.ne_nil {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) (v) :
    M v ≠ [] := fun empty => by
  simpa [InnerDartsPairUp, empty] using h.eq_zero (S := {M v}) (by simp)

theorem FormsDiscs.comp {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {H' : Type} {M'}
    (g : H' → H) (eq : ∀ h, M' h = M (g h)) : FormsDiscs M' := by
  obtain rfl := funext eq
  exact fun m => by simpa using h (m.map g)

theorem formsDiscs_legDarts : FormsDiscs fun _ : Unit => legDarts Empty (e + 1) := by
  rintro m ⟨-, once, ne⟩
  have count : excess Dart.flip (dartsOf (m.map fun _ => legDarts Empty (e + 1))) (.inl 0, false) =
      m.card := by
    simp [Multiset.bind, Multiset.join, excess_flip, legDarts, Dart.flip, List.ofFn_succ,
      List.count_eq_zero_of_not_mem, List.mem_ofFn, Fin.succ_ne_zero]
  have some : 0 < m.card := Multiset.card_pos.2 (mt Multiset.map_eq_zero.2 ne)
  have one : m.card = 1 := by lia
  simpa [one] using isDisc_legDarts

end PlaneNet
