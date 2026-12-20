module

public import Lib.Circuit.Local
public import Lib.Circuit.FirstOrder
public import Lib.Circuit.Shellsort

@[expose] public section

open Finset Shellsort
open Fintype (card)
open scoped Fin.CommRing Fin.IntCast

namespace Circuit

variable {α V : Type} {ℓ k b s : ℕ} {σ : GrowthScale}

@[fun_prop] theorem HasCircuitOfLevel.extend [HasCode V] [LinearOrder V] [BoundedOrder V] (i : ℤ) :
    HasCircuitOfLevel ℓ σ s fun y : Fin b → V => extend y i := by
  unfold Shellsort.extend
  split_ifs <;> fun_prop

theorem map_univ_eq_iff {J : Type} [Fintype J] {x y : J → Option V} :
    univ.val.map x = univ.val.map y ↔ items x = items y := by
  refine ⟨fun eq => ?_, fun eq => ?_⟩
  · simpa [items, Multiset.filterMap_map] using congr(($eq).filterMap id)
  have split (x : J → Option V) : univ.val.map x + (items x).map (fun _ => none) =
      (items x).map some + univ.val.map fun _ : J => none := by
    simp only [map_univ_eq_items, items_eq_sum, Multiset.map_finsetSum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by cases x j <;> simp [add_comm]
  exact add_right_cancel ((split x).trans (by rw [eq, split]))

theorem exists_isLocal_sum_eq [HasCode α] [HasCode V] {m : Bool → Node k × α → Multiset V}
    (listed : ∀ c, IsListed ℓ σ s (σ s) (m c)) (hk : k ≤ σ s) (few : b ≤ σ s)
    (short : size V ≤ σ s) (lines : b ≤ 2 ^ k) {w} (fits : 2 * (b * (1 + size V)) ≤ w) :
    ∃ T : _ → _ → Prop, IsLocal ℓ σ (s + 300) w (12 * k ^ 2 + 1) T ∧
      ∀ x, (∀ c j, (m c (j, x j)).card ≤ b) →
        ((∀ j, T x j) ↔ ∑ j, m true (j, x j) = ∑ j, m false (j, x j)) := by
  choose g writes lists using fun c => (listed c).pack few short
  let := codeOrder (Option V)
  let := Fintype.toBoundedOrder (Option V)
  have places : b * 2 ^ k ≤ 2 ^ (2 * k) := by grw [lines, two_mul, pow_add]
  obtain ⟨l, length, sorts⟩ := exists_passes_eq_iff (V := Option V) places
  let after (l : List ℕ) (x : Node k → α) (j c) := l.foldr pass (fun i => g c (i, x i)) j
  let Tables := Bool → Fin b → Option V
  let step (h : ℕ) := fun (((j, _), y) : (Node k × α) × (Fin 3 → Tables)) c i =>
    let read (d) (δ : ℤ) :=
      extend (y d c) (Fin.val i + δ / (2 ^ k : ℕ) + if j + δ < j then 1 else 0)
    max (read 0 (-h)) (min (y 1 c i) (read 2 h))
  have reads (h l) : after (h :: l) =
      fun x j => step h ((j, x j), fun d => after l x (j + ![-↑h, 0, ↑h] d)) := by
    simp only [after, funext_iff, List.foldr_cons, Shellsort.pass, sub_eq_add_neg, row_add]
    simp [step]
  have entry : size (Option V) ≤ σ (s + 1) := by level
  have steps (h) : HasCircuitOfLevel ℓ σ (s + 300) (step h) := by
    simp only [step, max_def_lt, min_def_lt, add_ite, apply_ite (extend _)]
    first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) entry]
  replace fits : size Tables ≤ w := by simpa [Tables]
  have sorting (l) : IsLocal ℓ σ (s + 300) w (3 * l.length) (after l) := by
    induction l with
    | nil => exact .start (.mono (.pi writes (σ.two_le _)) (by omega))
    | cons h l ih => exact reads h l ▸ ih.round fits _ (steps h)
  have compares : HasCircuitOfLevel ℓ σ (s + 300)
      fun ((_, y) : (Node k × α) × (Fin 1 → Tables)) => y 0 true = y 0 false := by
    first_order
  refine ⟨_, ((sorting l).round fits 0 compares).mono (by lia), fun x small => ?_⟩
  let table (c j) := g c (j, x j)
  calc _ ↔ entries (table true) = entries (table false) := by
        simp [← sorts, after, table, funext_iff]
    _ ↔ items ↿(table true) = items ↿(table false) := map_univ_eq_iff
    _ ↔ _ := by
        simp only [← fun c j => lists c _ (small c j), items_eq_sum, Fintype.sum_prod_type]
        rfl

end Circuit
