module

public import Lib.Combinatorics.SurfaceMap.Basic

@[expose] public section

open Finset commutatorElement

namespace PlaneNet

variable {E V C : Type} {M : V → List (Dart E)} {out : List (Dart E)} {γ : ℕ}

structure IsQuasimorphism {G : Type} [Group G] (φ : G → ℤ) (D : ℤ) : Prop where
  add_le : ∀ g h, φ g + φ h ≤ φ (g * h) + D
  inv : ∀ g, φ g⁻¹ = -φ g

theorem IsQuasimorphism.sum_le {G ι : Type} [Group G] {φ : G → ℤ} {D : ℤ}
    (hφ : IsQuasimorphism φ D) {s : Finset ι} {r : ι → G} {g : G}
    (hg : g ∈ ((∏ i ∈ s, conjClass (r i)) * commutators G ^ γ).1) :
    ∑ i ∈ s, φ (r i) ≤ φ g + (3 * #s + 4 * γ) * D := by
  have conj (a b) : φ b ≤ φ (a * b * a⁻¹) + 2 * D := by
    linear_combination hφ.add_le a b + hφ.add_le (a * b) a⁻¹ - hφ.inv a
  have commutator (a b : G) : 0 ≤ φ ⁅a, b⁆ + 3 * D := by
    rw [commutatorElement_def]
    linear_combination conj a b + hφ.add_le (a * b * a⁻¹) b⁻¹ - hφ.inv b
  have handles (n : ℕ) : ∀ c ∈ (commutators G ^ n).1, 0 ≤ φ c + 4 * n * D := by
    induction n with
    | zero =>
      rintro _ rfl
      grind [hφ.inv 1, inv_one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      rintro _ ⟨c, hc, _, ⟨a, b, rfl⟩, rfl⟩
      linear_combination ih c hc + commutator a b + hφ.add_le c ⁅a, b⁆
  induction s using cons_induction generalizing g with
  | empty => simpa using handles γ g (by simpa using hg)
  | cons i s hi ih =>
    rw [prod_cons, mul_assoc] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨a, rfl⟩ := isConj_iff.1 hx
    rw [sum_cons, card_cons, Nat.cast_succ]
    linear_combination conj a (r i) + ih hy + hφ.add_le (a * r i * a⁻¹) y

section Changes
open FreeGroup
variable [DecidableEq C]

def changes : List C → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

theorem changes_append (l m : List C) :
    changes l + changes m ≤ changes (l ++ m) ∧ changes (l ++ m) ≤ changes l + changes m + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [changes]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> cases m <;> grind [changes]

theorem card_toFinset_le_changes (l : List C) : #l.toFinset ≤ changes l + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [List.toFinset_cons, card_insert_le a (b :: l).toFinset]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> simp_all

theorem changes_eq_zero {l : List C} {a} (same : ∀ b ∈ l, b = a) : changes l = 0 := by
  fun_induction changes l <;> simp_all

theorem exists_cancel {l m : List (Dart E)} (hl : IsReduced (invRev l)) (hm : IsReduced m) :
    ∃ x y z, l = y ++ x ∧ m = y ++ z ∧ IsReduced (invRev x ++ z) := by
  induction l generalizing m with
  | nil => exact ⟨[], [], m, rfl, rfl, hm⟩
  | cons a l ih =>
    by_cases same : a ∈ m.head?
    ·
      obtain ⟨m, rfl⟩ := List.head?_eq_some_iff.1 same
      obtain ⟨x, y, z, rfl, rfl, reduced⟩ :=
        ih (hl.infix ⟨[], _, invRev_cons.symm⟩) (hm.infix (List.suffix_cons ..).isInfix)
      exact ⟨x, a :: y, z, rfl, rfl, reduced⟩
    ·
      exact ⟨_, [], m, rfl, rfl, List.isChain_append.2 ⟨hl, hm, by simp [invRev]; grind⟩⟩

variable (colour : Dart E → C)

def countingQuasimorphism (l : List (Dart E)) : ℤ :=
  changes ((invRev l).map colour) - changes (l.map colour)

theorem isQuasimorphism_countingQuasimorphism [DecidableEq E] :
    IsQuasimorphism (fun g : FreeGroup E => countingQuasimorphism colour g.toWord) 3 := by
  let ψ := countingQuasimorphism colour
  have odd (l) : ψ (invRev l) = -ψ l := by simp [ψ, countingQuasimorphism]
  have junction (l m) : ψ l + ψ m ≤ ψ (l ++ m) + 1 ∧ ψ (l ++ m) ≤ ψ l + ψ m + 1 := by
    have forwards := changes_append (l.map colour) (m.map colour)
    have backwards := changes_append ((invRev m).map colour) ((invRev l).map colour)
    simp only [ψ, countingQuasimorphism, invRev_append, List.map_append]
    lia
  refine ⟨inv_surjective.forall.2 fun g h => ?_, fun g => by simpa only [toWord_inv] using odd _⟩
  obtain ⟨x, y, z, hg, hh, reduced⟩ :=
    exists_cancel (l := g.toWord) (by simp [← toWord_inv, isReduced_toWord]) h.isReduced_toWord
  have product : (g⁻¹ * h).toWord = invRev x ++ z := by
    rw [← reduced.reduce_eq, ← toWord_mk, ← g.mk_toWord, ← h.mk_toWord, hg, hh]
    simp [← mul_mk, ← inv_mk, mul_assoc]
  rw [toWord_inv, hg, hh, product, invRev_append]
  linear_combination
    (junction (invRev x) (invRev y)).2 + (junction y z).2 + (junction (invRev x) z).1 + odd y

theorem card_colours_le_countingQuasimorphism {l : List (Dart E)} {own : C}
    (same : ∀ d ∈ l, colour d = own) :
    #(l.map (colour ·.flip)).toFinset ≤ countingQuasimorphism colour l + 1 := by
  have partners := card_toFinset_le_changes ((invRev l).map colour)
  rw [countingQuasimorphism, changes_eq_zero (l := l.map colour) (List.forall_mem_map.2 same)]
  simpa [invRev, Function.comp_def, Dart.flip, ← Nat.cast_le (α := ℤ)] using partners

end Changes

open Classical FreeGroup in

theorem IsMapOfGenus.card_le [Fintype V] [Nonempty V] (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (U : Finset V) :
    #{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2} ≤ 12 * (#U + γ) := by
  have once := hγ.nodup
  have apart := eq_of_nodup_dartsOf once
  let Kept (d : Dart E) := ∃ v ∈ U, ∃ u ∈ U, v ≠ u ∧ d ∈ M v ∧ d.flip ∈ M u
  have closed (d) : Kept d → Kept d.flip := by grind [d.flip_flip]
  let W (v) := (M v).filter Kept
  have legs : out.filter Kept = [] := List.filter_eq_nil_iff.2 fun d leg kept => by
    obtain ⟨v, hv, u, hu, ne, here, there⟩ := of_decide_eq_true kept
    exact hγ.flip_notMem leg (by simpa using ⟨u, there⟩)
  have empty (v) (hv : v ∉ U) : W v = [] := List.filter_eq_nil_iff.2 (by grind)
  have null : 1 ≤ (∏ v ∈ U, conjClass (FreeGroup.mk (W v))) * commutators _ ^ γ := by
    rw [prod_subset U.subset_univ (by simp +contextual [empty, ← one_eq_mk])]
    simpa only [Multiset.map_map, Function.comp, legs, ← one_eq_mk, conjClass_one] using!
      (hγ.filter closed).genusLE.conjClass_mk_le
  let φ := countingQuasimorphism (vertexOf M)
  let near (v) := {u ∈ U | v ≠ u ∧ IsAdjacent M v u}
  have seen (v) (hv : v ∈ U) : near v ⊆ ((W v).map (vertexOf M ·.flip)).toFinset := fun u hu => by
    obtain ⟨hu, ne, d, here, there⟩ := mem_filter.1 hu
    have kept : Kept d := ⟨v, hv, u, hu, ne, here, there⟩
    simpa [W, -Prod.exists] using ⟨d, ⟨here, kept⟩, vertexOf_eq once there⟩
  have few (v) (hv : v ∈ U) : #(near v) ≤ φ (W v) + 1 := by
    grw [seen v hv]
    exact card_colours_le_countingQuasimorphism _ fun _ hd => vertexOf_eq once
      (List.mem_of_mem_filter hd)
  have loopless (v) : ∀ d ∈ W v, d.flip ∉ W v := by grind
  have reduced (v) : reduce (W v) = W v := (isReduced_of_flip_notMem (loopless v)).reduce_eq
  have total : ∑ v ∈ U, φ (W v) ≤ (3 * #U + 4 * γ) * 3 := by
    simpa [reduced, φ, countingQuasimorphism] using
      (isQuasimorphism_countingQuasimorphism (vertexOf M)).sum_le (null rfl)
  zify
  calc _ = ∑ v ∈ U, (#(near v) : ℤ) := by simp only [near, card_filter, sum_product, Nat.cast_sum]
    _ ≤ ∑ v ∈ U, φ (W v) + #U := by simpa [sum_add_distrib] using sum_le_sum few
    _ ≤ _ := by linarith [total]

theorem sum_eq_sum_card_lt {α : Type} {S : Finset α} {f : α → ℕ} {B : ℕ} (le : ∀ x, f x ≤ B) :
    ∑ x ∈ S, f x = ∑ t ∈ range B, #{x ∈ S | t < f x} := by
  have below (x) : {t ∈ range B | t < f x} = range (f x) := by grind
  simpa [bipartiteAbove, below] using!
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := range B) (f · > ·)

open Classical in

theorem IsMapOfGenus.sum_min_le [Fintype V] [Nonempty V] {w : V → ℕ} {B : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (hB : ∀ v, w v ≤ B) :
    ∑ p : V × V with p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2, min (w p.1) (w p.2) ≤
      12 * (∑ v, w v + γ * B) := by
  rw [sum_eq_sum_card_lt hB, sum_eq_sum_card_lt fun _ => inf_le_of_left_le (hB _)]
  calc _ ≤ ∑ t ∈ range B, 12 * (#{v | t < w v} + γ) :=
        sum_le_sum fun t _ => (card_le_card (by grind)).trans (hγ.card_le _)
    _ = _ := by simp [sum_add_distrib, ← mul_sum, mul_comm B]

end PlaneNet
