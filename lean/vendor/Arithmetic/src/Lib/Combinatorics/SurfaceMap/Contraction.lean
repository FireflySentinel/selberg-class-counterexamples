module

public import Lib.Combinatorics.SurfaceMap.Basic

@[expose] public section

open Finset

namespace PlaneNet

variable {E V G : Type} [Group G] {M : V → List (Dart E)} {k p : Multiset (List (Dart E))}
  {out l x y z : List (Dart E)} {d : Dart E} {γ : ℕ}

theorem mem_dartsOf_cons : d ∈ dartsOf (l ::ₘ k) ↔ d ∈ l ∨ d ∈ dartsOf k := by
  simp [-Multiset.mem_bind]

theorem excess_cons_cons_flip {D} : excess Dart.flip (d ::ₘ d.flip ::ₘ D) = excess Dart.flip D := by
  simp [excess_eq_iff, d.flip_flip, Multiset.cons_swap]

theorem nodup_cons_cons_flip {D} :
    (d ::ₘ d.flip ::ₘ D).Nodup ↔ D.Nodup ∧ ∀ a ∈ D, a.1 ≠ d.1 := by
  obtain ⟨e, _ | _⟩ := d <;> simp [Dart.flip] <;> grind

theorem dartsOf_loop {c} :
    dartsOf ((x ++ d :: c :: y) ::ₘ k) = d ::ₘ c ::ₘ dartsOf ((x ++ y) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe]

theorem isMapOfGenus_loop : IsMapOfGenus ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ∧ ∀ a ∈ dartsOf ((x ++ y) ::ₘ k), a.1 ≠ d.1 := by
  have genus : GenusLE ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔ GenusLE ((x ++ y) ::ₘ k) out γ :=
    forall₄_congr fun G _ f odd => by simp [odd d]
  simp only [isMapOfGenus_iff_nodup, genus, dartsOf_loop, nodup_cons_cons_flip]
  tauto

theorem dartsOf_contract {c} : dartsOf ((l ++ d :: z) ::ₘ (x ++ c :: y) ::ₘ k) =
    d ::ₘ c ::ₘ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe, add_assoc, add_comm, add_left_comm]

theorem isMapOfGenus_contract : IsMapOfGenus ((l ++ d :: z) ::ₘ (x ++ d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((l ++ (y ++ x) ++ z) ::ₘ k) out γ ∧
      ∀ a ∈ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k), a.1 ≠ d.1 := by
  constructor
  · intro map
    obtain ⟨genus, once, reduced⟩ := isMapOfGenus_iff_nodup.1 map
    rw [dartsOf_contract, nodup_cons_cons_flip] at once
    refine ⟨GenusLE.isMapOfGenus (fun G _ f odd => ?_) once.1 reduced, once.2⟩
    obtain ⟨g, inverse, edge, same⟩ := exists_semiconj_apply_eq odd d ((y ++ x).map f).prod
    have boundary : out.map g = out.map f :=
      same _ (by simp [← Multiset.mem_coe (l := out), map.eq_filter, d.flip_flip])
    have unchanged (w) (hw : w ∈ [l, x, y, z] ∨ w ∈ k) : w.map g = w.map f :=
      same w (by grind [mem_dartsOf_cons, Multiset.mem_bind, Multiset.mem_coe, Dart.flip])
    obtain ⟨value, one⟩ : ((l ++ d :: z).map g).prod = ((l ++ (y ++ x) ++ z).map f).prod ∧
        ((x ++ d.flip :: y).map g).prod = 1 := by
      simp [unchanged, inverse d, edge, mul_assoc]
    have others : (k.map fun w => conjClass (w.map g).prod) =
        k.map fun w => conjClass (w.map f).prod :=
      Multiset.map_congr rfl fun w hw => by rw [unchanged w (.inr hw)]
    simpa only [Multiset.map_cons, Multiset.prod_cons, boundary, value, one, others, conjClass_one,
      one_mul] using genus inverse
  · simp only [isMapOfGenus_iff_nodup, dartsOf_contract, nodup_cons_cons_flip]
    refine fun ⟨⟨genus, once, reduced⟩, absent⟩ => ⟨fun G _ f odd => ?_, ⟨once, absent⟩, reduced⟩
    have insert : conjClass ((l ++ (y ++ x) ++ z).map f).prod ≤
        conjClass ((l ++ d :: z).map f).prod * conjClass ((x ++ d.flip :: y).map f).prod := by
      simpa [odd d, conjClass_mul_comm (x.map f).prod, mul_assoc] using conjClass_insert_le
        ((l ++ [d]).map f).prod ((d.flip :: y ++ x).map f).prod (z.map f).prod
    grw [genus odd, Multiset.map_cons, Multiset.prod_cons, insert]
    simp [mul_assoc]

theorem IsMapOfGenus.eq_of_isReduced (map : IsMapOfGenus {d :: l} (d :: x) 0)
    (reduced : FreeGroup.IsReduced l) : l = x := by
  classical
  obtain ⟨genus, once, legs⟩ := isMapOfGenus_iff_nodup.1 map
  obtain ⟨g, odd, edge, kept⟩ :=
    exists_semiconj_apply_eq (f := (FreeGroup.mk [·])) (fun _ => rfl) d (FreeGroup.mk l)⁻¹
  have vertex : d ∉ l ∧ d.flip ∉ l :=
    ⟨by simp_all, fun mem => map.flip_notMem (.head x) (by simp [mem])⟩
  have rim : d ∉ x ∧ d.flip ∉ x :=
    ⟨(List.nodup_cons.1 map.nodup_boundary).1, fun mem => legs d (.head x) (.tail d mem)⟩
  have one : (FreeGroup.mk l)⁻¹ * FreeGroup.mk x = 1 := by
    simpa [edge, kept l vertex, kept x rim, prod_map_mk, conjClass_le, -FreeGroup.inv_mk] using
      genus odd
  have boundary : FreeGroup.IsReduced x := (isReduced_of_flip_notMem legs).tail
  rw [← reduced.reduce_eq, ← boundary.reduce_eq, FreeGroup.reduce.sound (inv_mul_eq_one.1 one)]

theorem exists_eq_append_cons (mem : d ∈ dartsOf k) : ∃ x y k', k = (x ++ d :: y) ::ₘ k' := by
  obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 mem
  obtain ⟨x, y, rfl⟩ := List.append_of_mem there
  exact ⟨x, y, Multiset.exists_cons_of_mem hl⟩

theorem dartsOf_rotate : dartsOf ((x ++ y) ::ₘ k) = dartsOf ((y ++ x) ::ₘ k) := by
  simp only [Multiset.cons_bind, ← Multiset.coe_add, add_comm]

theorem isMapOfGenus_rotate :
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ↔ IsMapOfGenus ((y ++ x) ::ₘ k) out γ := by
  simp only [isMapOfGenus_iff, dartsOf_rotate (x := x), GenusLE, Multiset.map_cons, List.map_append,
    List.prod_append, conjClass_mul_comm]

variable (p l) in

def IsReplacedBy : Prop :=
  ∀ k out γ, IsMapOfGenus (p + k) out γ → IsMapOfGenus (l ::ₘ k) out γ

open Classical in

theorem IsMapOfGenus.filter_loops (map : IsMapOfGenus (l ::ₘ k) out γ) :
    IsMapOfGenus (l.filter (·.flip ∉ l) ::ₘ k) out γ := by
  let Open (d : Dart E) := d ∉ l ∨ d.flip ∉ l
  have closed (d) : Open d → Open d.flip := by grind [d.flip_flip]
  have vertex : l.filter Open = l.filter (·.flip ∉ l) :=
    List.filter_congr (by simp +contextual [Open])
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 map.nodup
  have kept {w : List (Dart E)} (all : ∀ d ∈ w, Open d) : w.filter Open = w :=
    List.filter_eq_self.2 (by simpa using all)
  have others : k.map (·.filter Open) = k.map id :=
    k.map_congr rfl fun w hw => kept fun d hd => .inl (apart d · w hw hd)
  have boundary : out.filter Open = out :=
    kept fun d leg => .inr fun mem => map.flip_notMem leg (by simpa using .inl mem)
  simpa only [Multiset.map_cons, vertex, others, boundary, k.map_id] using map.filter closed

section
variable {N : Type} [Fintype V] [DecidableEq N] {a : V → N}

theorem HasConnectedClusters.exists_merged (h : HasConnectedClusters M a) (n) :
    let p := (univ.filter (a · = n)).1.map M
    ∃ w, .ofList w = dartsOf p ∧ IsReplacedBy p w := by
  set S := univ.filter (a · = n)
  obtain empty | ⟨r, hr⟩ := S.eq_empty_or_nonempty
  · exact ⟨[], by simp [empty, IsReplacedBy, isMapOfGenus_iff, GenusLE]⟩
  let Merges (K : Finset V) :=
    K ⊆ S ∧ ∃ w, .ofList w = dartsOf (K.1.map M) ∧ IsReplacedBy (K.1.map M) w
  obtain ⟨K, root, ⟨part, w, darts, merges⟩, maximal⟩ :=
    Finite.exists_le_maximal (p := Merges) (a := {r}) ⟨by simpa, M r, by simp [IsReplacedBy]⟩
  suffices union : ∀ v, a r = a v → v ∈ K by
    obtain rfl : K = S := part.antisymm fun v hv => union v (by grind)
    exact ⟨w, darts, merges⟩
  refine fun v same => (h r v same).rec (root (by simp)) ?_
  intro u v _ ⟨same, joined⟩ (hu : u ∈ K)
  have member : v ∈ S := by simpa [S, same] using part hu
  by_contra hv
  obtain ⟨d, near, far⟩ := joined
  have mem : d ∈ Multiset.ofList w := by simpa [darts] using ⟨u, hu, near⟩
  obtain ⟨l, z, rfl⟩ := List.append_of_mem mem
  obtain ⟨x, y, eq⟩ := List.append_of_mem far
  have more : Merges (cons v K hv) := by
    refine ⟨cons_subset.2 ⟨member, part⟩, l ++ (y ++ x) ++ d :: d.flip :: z, ?_,
      fun k out γ map => ?_⟩
    · simpa [← darts, eq, add_comm] using dartsOf_loop.trans (dartsOf_contract (k := 0)).symm
    · exact isMapOfGenus_loop.2 (isMapOfGenus_contract.1 (merges _ out γ (by simpa [eq] using map)))
  exact hv (maximal more (subset_cons hv) (mem_cons_self v K))

variable (p out) in

structure ContractsTo : Prop extends toIsCombinatorialMap : IsCombinatorialMap p out where
  replaces : IsReplacedBy p out

theorem HasConnectedClusters.exists_contractsTo (h : HasConnectedClusters M a)
    (once : (dartsOf (univ.1.map M)).Nodup) (n) :
    ∃ out, ContractsTo ((univ.filter (a · = n)).1.map M) out := by
  classical
  obtain ⟨w, darts, merges⟩ := h.exists_merged n
  have part : dartsOf ((univ.filter (a · = n)).1.map M) ≤ dartsOf (univ.1.map M) := by
    simpa only [Multiset.bind_map] using! sum_le_sum_of_subset (subset_univ _)
  refine ⟨w.filter (·.flip ∉ w), ⟨Multiset.nodup_of_le part once, ?_⟩,
    fun k out γ map => (merges k out γ map).filter_loops⟩
  rw [← darts, Multiset.filter_coe]
  exact congrArg _ (List.filter_congr (by simp))

end

theorem IsMapOfGenus.contract {C : Type} {S : Multiset C} {P o}
    (h : ∀ c, IsReplacedBy (P c) (o c))
    (map : IsMapOfGenus (S.bind P) out γ) : IsMapOfGenus (S.map o) out γ := by
  suffices ∀ k, IsMapOfGenus (S.bind P + k) out γ → IsMapOfGenus (S.map o + k) out γ by
    simpa [map] using this 0
  clear map
  induction S using Multiset.induction with
  | empty => exact fun _ => id
  | cons c S ih =>
    intro k map
    have first : IsMapOfGenus (o c ::ₘ (S.bind P + k)) out γ :=
      h c _ out γ (by simpa [add_assoc] using map)
    simpa using ih (o c ::ₘ k) (by simpa using first)

end PlaneNet
