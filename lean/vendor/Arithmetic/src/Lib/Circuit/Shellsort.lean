module

public import Mathlib

@[expose] public section

open Finset
open scoped Fin.CommRing Fin.IntCast

namespace Shellsort

variable {V : Type} [LinearOrder V] [BoundedOrder V] {J : ℕ} [NeZero J] {b g h n t : ℕ}
  {y : Fin J → Fin b → V}

def extend (z : Fin b → V) (i : ℤ) : V :=
  if i < 0 then ⊥ else if lt : i.toNat < b then z ⟨_, lt⟩ else ⊤

variable (y) in

def row (u : ℤ) : V := extend (y u) (u / J)

theorem row_add (j : Fin J) (i δ : ℤ) : row y (j.1 + J * i + δ) =
    extend (y (j + δ)) (i + δ / J + if j + δ < j then 1 else 0) := by
  have quotient : (j.1 + δ) / J = δ / J + if (J : ℤ) ≤ j.1 + δ % J then 1 else 0 := by
    simp [Int.add_ediv_of_pos, NeZero.pos J, ← Int.natCast_ediv, ← Int.natCast_emod,
      Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
  have carry : (J : ℤ) ≤ j.1 + δ % J ↔ j + δ < j := by
    grind [Fin.val_intCast, Fin.val_add_eq_ite]
  simp [row, add_right_comm _ _ δ, Int.add_mul_ediv_left, NeZero.ne, quotient, carry]
  ring_nf

@[simp] theorem row_place (j : Fin J) (i : Fin b) : row y (j.1 + J * i.1) = y j i := by
  simpa [extend, not_lt_of_ge] using row_add (y := y) j i.1 0

theorem row_of_neg {u : ℤ} (neg : u < 0) : row y u = ⊥ := by
  have : u / J < 0 := Int.ediv_neg_of_neg_of_pos neg (mod_cast NeZero.pos J)
  grind [row, extend]

theorem row_of_le {u : ℤ} (le : b * J ≤ u) : row y u = ⊤ := by
  have : b ≤ u / J := Int.le_ediv_of_mul_le (mod_cast NeZero.pos J) le
  grind [row, extend]

abbrev entries (y : Fin J → Fin b → V) : Multiset V := univ.val.map ↿y

theorem map_row : univ.val.map (fun u : Fin (b * J) => row y u.1) = entries y := by
  rw [← Multiset.map_univ_val_equiv ((Equiv.prodComm ..).trans finProdFinEquiv), Multiset.map_map]
  exact Multiset.map_congr rfl fun (j, i) _ => row_place j i

variable (g y) in

def Ordered : Prop := ∀ u, row y u ≤ row y (u + g)

theorem Ordered.le (ordered : Ordered g y) {u v : ℤ} (apart : u + g = v) : row y u ≤ row y v :=
  apart ▸ ordered u

theorem ordered_of_le (le : b * J ≤ g) : Ordered g y := fun u => by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg]
  · simp [row_of_le (show b * J ≤ u + g by lia)]

theorem Ordered.eq_of_entries_eq {x} (hx : Ordered 1 x) (hy : Ordered 1 y)
    (eq : entries x = entries y) : x = y := by
  let list (z : Fin J → Fin b → V) := List.ofFn fun u : Fin (b * J) => row z u.1
  have sorted {z} (hz : Ordered 1 z) : (list z).SortedLE := Monotone.sortedLE_ofFn fun u v le =>
    monotone_int_of_le_succ hz (Int.ofNat_le.2 le)
  have perm : (list x).Perm (list y) := by
    simp only [list, ← Multiset.coe_eq_coe, ← Fin.univ_val_map, map_row, eq]
  have rows : list x = list y := perm.eq_of_sortedLE (sorted hx) (sorted hy)
  ext j i
  simpa using congrFun (List.ofFn_inj.1 rows) (finProdFinEquiv (i, j))

theorem Ordered.two_mul (ordered : Ordered g y) : Ordered (2 * g) y := fun u =>
  (ordered u).trans (ordered.le (by lia))

variable (h y) in

def pass (j : Fin J) (i : Fin b) : V :=
  let u : ℤ := j.1 + J * i.1
  max (row y (u - h)) (min (y j i) (row y (u + h)))

theorem row_pass (u : ℤ) :
    row (pass h y) u = max (row y (u - h)) (min (row y u) (row y (u + h))) := by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg, row_of_neg (show u - h < 0 by omega)]
  obtain le | lt := le_or_gt (b * J : ℤ) u
  · simp [row_of_le le, row_of_le (show b * J ≤ u + h by omega)]
  obtain ⟨⟨i, j⟩, eq⟩ := finProdFinEquiv.surjective (⟨u.toNat, by lia⟩ : Fin (b * J))
  obtain rfl : j.1 + J * i.1 = u := by grind [finProdFinEquiv]
  simp [pass]

theorem Ordered.pass (ordered : Ordered g y) : Ordered g (pass h y) := fun u => by
  simp only [row_pass, add_sub_right_comm, add_right_comm u g]
  gcongr <;> apply ordered

theorem Ordered.foldr_pass (ordered : Ordered g y) (l : List ℕ) :
    Ordered g (l.foldr Shellsort.pass y) :=
  l.rec ordered fun _ _ => .pass

theorem ordered_pass_self (two : Ordered (2 * h) y) (three : Ordered (3 * h) y) :
    Ordered h (pass h y) := fun u => by
  have third : row y (u - h) ≤ row y (u + h) := two.le (by lia)
  have fourth : row y (u - h) ≤ row y (u + h + h) := three.le (by lia)
  rw [row_pass, row_pass, add_sub_cancel_right, max_comm]
  exact max_le_max (min_le_left ..) (le_min third fourth)

theorem entries_pass (two : Ordered (2 * h) y) : entries (pass h y) = entries y := by
  let x := row y
  have apart (u) : x (u - h) ≤ x (u + h) := two.le (by lia)
  let partner (u : ℤ) := if x u < x (u - h) then u - h else if x (u + h) < x u then u + h else u
  have back (u) : partner (partner u) = u := by grind [apart (u - h), apart (u + h), apart u]
  have takes (u) : row (pass h y) u = x (partner u) := by
    have := apart u
    simp only [row_pass, partner]
    split_ifs <;> order
  let inside := univ.image fun u : Fin (b * J) => (u.1 : ℤ)
  have moved (u) (ne : partner u ≠ u) : u ∈ inside := by
    have : 0 ≤ u ∧ u < b * J := by grind [takes u, row_of_neg, row_of_le]
    exact mem_image.2 ⟨⟨u.toNat, by lia⟩, by simpa using this.1⟩
  have total (z : Fin J → Fin b → V) : entries z = ∑ u ∈ inside, {row z u} := by
    rw [sum_image (by simp [Set.InjOn, Fin.ext_iff]), ← map_row]
    exact (Multiset.bind_singleton ..).symm
  simpa only [total, takes] using! (Function.Involutive.toPerm _ back).sum_comp _ ({x ·}) moved

theorem ordered_foldr_iterate (far : b * J ≤ 2 ^ n * h) (three : Ordered (3 * h) y) :
    let z := (List.iterate (2 * ·) h n).foldr pass y
    Ordered h z ∧ entries z = entries y := by
  induction n generalizing h with
  | zero => exact ⟨ordered_of_le (by simpa using far), rfl⟩
  | succ n ih =>
    obtain ⟨two, same⟩ := ih (h := 2 * h) (by rwa [← mul_assoc])
      (by simpa only [mul_left_comm] using three.two_mul)
    exact ⟨ordered_pass_self two (three.foldr_pass _), (entries_pass two).trans same⟩

theorem exists_passes_ordered (far : b * J ≤ 2 ^ n * h) :
    ∃ l : List ℕ, l.length ≤ n ^ 2 ∧ ∀ y : Fin J → Fin b → V,
      Ordered h (l.foldr pass y) ∧ entries (l.foldr pass y) = entries y := by
  induction n generalizing h with
  | zero => exact ⟨[], le_rfl, fun y => ⟨ordered_of_le (by simpa using far), rfl⟩⟩
  | succ n ih =>
    obtain ⟨l, length, sorts⟩ := ih (h := 3 * h) (far.trans (by nlinarith [pow_succ 2 n]))
    refine ⟨.iterate (2 * ·) h (n + 1) ++ l, by grind [List.length_iterate], fun y => ?_⟩
    obtain ⟨three, same⟩ := sorts y
    rw [List.foldr_append, ← same]
    exact ordered_foldr_iterate far three

theorem exists_passes_eq_iff (hN : b * J ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ x y : Fin J → Fin b → V,
      l.foldr pass x = l.foldr pass y ↔ entries x = entries y := by
  obtain ⟨l, length, sorts⟩ := exists_passes_ordered (V := V) (hN.trans_eq (mul_one _).symm)
  refine ⟨l, length, fun x y => ?_⟩
  rw [← (sorts x).2, ← (sorts y).2]
  exact ⟨congrArg entries, (sorts x).1.eq_of_entries_eq (sorts y).1⟩

end Shellsort
