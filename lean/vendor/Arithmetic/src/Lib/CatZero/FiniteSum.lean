module

public import Lib.CatZero.Associativity

@[expose] public section

open Set Filter Topology NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {ι : Type*} {s : Finset ι} {u : ι → X}

noncomputable def coneSum (s : Finset ι) (u : ι → X) : X :=
  (s.toList.map u).foldr (· ∔ ·) 0

@[simp] theorem coneSum_singleton (a : ι) (u : ι → X) : coneSum {a} u = u a := by
  simp [coneSum]

theorem coneSum_induction_on₂ {Y : Type*} [CatZeroCone Y] {w : ι → Y} {P : Finset ι → X → Y → Prop}
    (s : Finset ι) (zero : P ∅ 0 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x y, P t x y → P (t.cons i hi) (u i ∔ x) (w i ∔ y)) :
    P s (coneSum s u) (coneSum s w) := by
  have of_list (l : List ι) (nodup : l.Nodup) (mem : ∀ i ∈ l, i ∈ s) :
      P ⟨l, nodup⟩ ((l.map u).foldr (· ∔ ·) 0) ((l.map w).foldr (· ∔ ·) 0) := by
    induction l with
    | nil => exact zero
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 mem
      exact step i hi ⟨l, nodup.of_cons⟩ nodup.notMem _ _ (ih nodup.of_cons hl)
  simpa [coneSum] using of_list s.toList s.nodup_toList (by simp)

@[elab_as_elim]
theorem coneSum_induction_on {P : Finset ι → X → Prop} (s : Finset ι) (zero : P ∅ 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x, P t x → P (t.cons i hi) (u i ∔ x)) :
    P s (coneSum s u) :=
  coneSum_induction_on₂ (w := u) (P := fun t x _ => P t x) s zero fun i hi t ht x _ =>
    step i hi t ht x

theorem coneSum_eq_single {a : ι} (ha : a ∈ s) (h : ∀ i ≠ a, u i = 0) : coneSum s u = u a := by
  classical
  refine (coneSum_induction_on (P := fun t x => x = if a ∈ t then u a else 0) s (by simp)
    ?_).trans (ite_eq_left ha)
  rintro i - t hi _ rfl
  obtain rfl | hia := eq_or_ne i a
  · simp [hi]
  · simp [h i hia, hia.symm]

theorem coneSum_single [Fintype ι] [DecidableEq ι] (i : ι) (x : X) :
    coneSum .univ (Pi.single i x) = x :=
  (coneSum_eq_single (Finset.mem_univ i) fun _ ne => by simp [ne]).trans (by simp)

theorem map_coneSum {Y : Type*} [CatZeroCone Y] {f : X → Y}
    (map_zero : f 0 = 0) (map_coneAdd : ∀ x y, f (x ∔ y) = f x ∔ f y) (s : Finset ι) (u : ι → X) :
    f (coneSum s u) = coneSum s fun i => f (u i) :=
  coneSum_induction_on₂ (P := fun _ x y => f x = y) s map_zero fun _ _ _ _ _ _ ih => by
    rw [map_coneAdd, ih]

theorem sum_inner_le_inner_coneSum (z : X) (s : Finset ι) (u : ι → X) :
    ∑ i ∈ s, ⟪z, u i⟫ ≤ ⟪z, coneSum s u⟫ := by
  refine coneSum_induction_on (P := fun t x => ∑ i ∈ t, ⟪z, u i⟫ ≤ ⟪z, x⟫) s (by simp) ?_
  intro i _ t hi x ih
  grw [Finset.sum_cons, ih, inner_add_inner_le]

end CatZeroCone
