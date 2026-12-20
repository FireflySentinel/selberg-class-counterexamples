module

public import New.Seed.PlaneGraphs.Discs
public import Lib.Combinatorics.SurfaceMap.Tour

@[expose] public section

open Finset Classical

namespace PlaneNet

variable {A V : Type} {e : ℕ} {c : Dart A → ℕ × ℕ}

variable (c) in

def PassesPlanarityTest (l : List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  (.inl 0, true) ∉ l ∧
    if (.inl 0, false) ∈ l then
      ∃ x y n, l = x ++ (.inl 0, false) :: y ∧
        IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n)
    else HasEntry (certifiedState c) l

variable {M : V → List (Dart (Fin (e + 1) ⊕ A))}
  {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}
  {l x y : List (Dart (Fin (e + 1) ⊕ A))} {K : Multiset V}

theorem passes_map {A' : Type} {w : A → A'} {c : Dart A' → ℕ × ℕ} :
    PassesPlanarityTest c (l.map (renameEdges w)) ↔ PassesPlanarityTest (c ∘ Prod.map w id) l := by
  let f := renameEdges (Λ := Fin (e + 1)) w
  have states : certifiedState (c ∘ Prod.map w id) = certifiedState c ∘ f := by
    ext1 ⟨_ | _, _⟩ <;> rfl
  have comm : f.Semiconj Dart.flip Dart.flip := fun _ => rfl
  have leg (d b) : f d = (.inl 0, b) ↔ d = (.inl 0, b) := by obtain ⟨_ | _, _⟩ := d <;> simp [f]
  have entry : HasEntry (certifiedState c) (l.map f) ↔ HasEntry (certifiedState c ∘ f) l := by
    simp [HasEntry, List.map_eq_append_iff, List.map_eq_cons_iff, ← isRun_map comm, comm _,
      -Prod.exists]
  change PassesPlanarityTest c (l.map f) ↔ _
  simp [PassesPlanarityTest, entry, states, ← isRun_map comm, List.map_eq_append_iff,
    List.map_eq_cons_iff, leg, (leg _ _).2 rfl, -Prod.exists]

theorem forall_passes_iff (closes : ClosesInside (l ::ₘ k)) (root : l = x ++ (.inl 0, false) :: y)
    (outer : (.inl 0, true) ∉ dartsOf (l ::ₘ k)) :
    (∀ m ∈ l ::ₘ k, PassesPlanarityTest c m) ↔
      ∃ n, IsCertified (certifiedState c) ((.inl 0, false) :: (y ++ x)) k (0, n) [] := by
  have once : (dartsOf (l ::ₘ k)).count (.inl 0, false) ≤ 1 := by
    grind [closes.leg, excess_flip, Dart.flip, Multiset.count_eq_zero]
  subst root
  obtain ⟨before, after, alone⟩ :
      (.inl 0, false) ∉ x ∧ (.inl 0, false) ∉ y ∧ (.inl 0, false) ∉ dartsOf k := by
    simpa +arith [List.count_eq_zero, and_assoc, -Multiset.mem_bind] using once
  have others (m) (hm : m ∈ k) : PassesPlanarityTest c m ↔ HasEntry (certifiedState c) m := by
    simp_all [PassesPlanarityTest]
  have root : PassesPlanarityTest c (x ++ (.inl 0, false) :: y) ↔
      ∃ n, IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n) := by
    simp_all [PassesPlanarityTest, List.append_cons_inj_of_notMem before after]
  rw [Multiset.forall_mem_cons, forall₂_congr others, root]
  have inner : InnerDartsPairUp (((.inl 0, false) :: (y ++ x) ++ []) ::ₘ k) := by
    simpa only [InnerDartsPairUp, dartsOf_rotate (x := x), List.append_nil] using! closes.inner
  exact ⟨fun ⟨⟨n, run⟩, entered⟩ => ⟨n, fun _ _ => rfl, run, rfl, entered, inner⟩,
    fun ⟨n, h⟩ => ⟨⟨n, h.run⟩, h.entered⟩⟩

theorem formsDiscs_of_passes (passes : ∀ v, PassesPlanarityTest c (M v)) : FormsDiscs M := by
  intro K closes
  replace passes : ∀ m ∈ K.map M, PassesPlanarityTest c m := by simp [passes]
  have root : (.inl 0, false) ∈ dartsOf (K.map M) := by
    by_contra none
    have entered : ∀ m ∈ K.map M, HasEntry (certifiedState c) m := by
      grind [PassesPlanarityTest, Multiset.mem_bind, Multiset.mem_coe]
    have legs : HasLegStates (e := e) (certifiedState c) := fun _ _ => rfl
    have empty : IsCertified (certifiedState c) [] (K.map M) (e + 1, 0) (legDarts A (e + 1)) :=
      ⟨legs, .nil, legs.isStack, entered, by simpa [InnerDartsPairUp] using closes.inner⟩
    exact closes.ne_zero (isCertified_nil.1 empty).1
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) := by
    simpa using fun v hv => (passes _ (K.mem_map_of_mem M hv)).1
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons root
  rw [eq] at closes passes outer ⊢
  obtain ⟨n, certified⟩ := (forall_passes_iff closes rfl outer).1 passes
  exact isMapOfGenus_rotate.2 (by simpa using certified.isDisc_and_notMem.1)

theorem FormsDiscs.exists_passes_iff (h : FormsDiscs M) (closes : ClosesInside (K.map M)) :
    ∃ c₀ : Dart A → ℕ × ℕ, (∀ d, time (c₀ d) ≤ (dartsOf (K.map M)).card + e + 1) ∧
      ∀ c, (∀ m ∈ K.map M, PassesPlanarityTest c m) ↔
        AgreeOn (dartsOf (K.map M)) (certifiedState c) (certifiedState c₀) := by
  have disc := h K closes
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons (disc.leg_mem 0)
  have connected (S) (part : S ≤ k) (inner : InnerDartsPairUp S) : S = 0 := by
    obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 (eq ▸ disc.nodup)
    have member {l} (mem : l ∈ S) : l ∈ K.map M := by simp [eq, Multiset.mem_of_le part mem]
    have rootless : (.inl 0, false) ∉ dartsOf S := by
      simpa using fun l mem => apart _ (by simp) l (Multiset.mem_of_le part mem)
    exact h.eq_zero (by grind [Multiset.mem_map]) inner rootless
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) :=
    disc.flip_notMem (a := (.inl 0, false)) (by simp [legDarts])
  rw [eq] at closes disc outer ⊢
  have walk : HasUniqueCertificate ((.inl 0, false) :: (y ++ x)) k [] :=
    IsMapOfGenus.hasUniqueCertificate (by simpa using isMapOfGenus_rotate.1 disc) .nil (by simp)
      connected
  obtain ⟨c₀, ⟨f, n⟩, small, unique⟩ := walk.exists_time_le
  obtain rfl : f = 0 := ((unique _ _).2 ⟨rfl, fun _ _ _ => rfl⟩).last
  rw [dartsOf_rotate]
  refine ⟨c₀, small, fun c => ?_⟩
  rw [forall_passes_iff closes rfl outer]
  simp [unique, -Multiset.cons_bind]

end PlaneNet
