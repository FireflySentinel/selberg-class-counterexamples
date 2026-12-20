module

public import New.Seed.PlaneGraphs.Discs

@[expose] public section

open Finset Classical
open Fintype (card)

theorem Multiset.count_sigma {α : Type} {β : α → Type} [DecidableEq (Sigma β)] [DecidableEq α]
    {a : α} [DecidableEq (β a)] (s : Multiset α) (t : ∀ a, Multiset (β a)) (b : β a) :
    (s.sigma t).count ⟨a, b⟩ = s.count a * (t a).count b := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a' s ih =>
    obtain rfl | ne := eq_or_ne a a'
    · simp [ih, count_map_eq_count' _ _ sigma_mk_injective, add_mul, add_comm]
    · simp [ih, ne, ne.symm]

namespace PlaneNet

variable {E I : Type} {n q : ℕ}

section
variable (port : Fin q → Dart E) (name : I → E)

def graft : Dart (Fin q ⊕ I) → Dart E
  | (.inl i, b) => (port i).map id (· ^^ b)
  | (.inr a, b) => (name a, b)

theorem semiconj_graft : (graft port name).Semiconj Dart.flip Dart.flip := by
  rintro ⟨_ | _, _⟩ <;> simp [graft, Dart.flip, Prod.map]

@[simp] theorem map_graft_legDarts : (legDarts I q).map (graft port name) = .ofFn port := by
  simp [legDarts, graft, Function.comp_def, Prod.map]

@[simp] theorem fst_graft (d) : (graft port name d).1 = d.1.elim (port · |>.1) name := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

end

theorem GenusLE.bind {C : Type} {S : Multiset C} {o : C → List (Dart E)} {P out γ}
    (h : GenusLE (S.map o) out γ) (parts : ∀ c, GenusLE (P c) (o c) 0) :
    GenusLE (S.bind P) out γ := by
  intro G _ f odd
  grw [h odd, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
  gcongr ?_ * _
  exact Multiset.prod_map_le_prod_map _ _ fun c _ => by simpa using parts c odd

variable (q) in

structure PlaneGraph where
  Edge : Type
  Vertex : Type
  [fintypeEdge : Fintype Edge]
  [fintypeVertex : Fintype Vertex]
  [nonempty : Nonempty Vertex]
  darts : Vertex → List (Dart (Fin q ⊕ Edge))
  dartsOf_eq :
    dartsOf (univ.1.map darts) = .ofList (legDarts Edge q) + ∑ b, univ.1.map (.inr ·, b)
  connected (v w) : Relation.ReflTransGen
    (fun v w => ∃ a b, (.inr a, b) ∈ darts v ∧ (.inr a, !b) ∈ darts w) v w
  planar : GenusLE (univ.1.map darts) (legDarts Edge q) 0
  length_le (v) : (darts v).length ≤ 4

attribute [instance] PlaneGraph.fintypeEdge PlaneGraph.fintypeVertex PlaneGraph.nonempty

namespace PlaneGraph
variable (Γ : PlaneGraph q)

theorem exists_mem (a) : ∃ v, (a, false) ∈ Γ.darts v := by
  have all := congr((a, false) ∈ $Γ.dartsOf_eq)
  cases a <;> simpa [legDarts] using all

theorem card_edge_le : card Γ.Edge ≤ 2 * card Γ.Vertex := by
  have darts := calc q + 2 * card Γ.Edge
    _ = (dartsOf (univ.1.map Γ.darts)).card := by simp [Γ.dartsOf_eq, legDarts, two_mul]
    _ ≤ 4 * card Γ.Vertex := card_dartsOf_le Γ.length_le _
  lia

theorem sum_map_graft (port : Fin q → Dart E) (name : Γ.Edge → E) :
    ∑ v, Multiset.ofList ((Γ.darts v).map (graft port name)) =
      .ofList (.ofFn port) + ∑ b, univ.1.map (name ·, b) := by
  simpa [Multiset.map_bind, Multiset.bind_map, graft, Function.comp_def] using!
    congr(Multiset.map (graft port name) $Γ.dartsOf_eq)

end PlaneGraph

variable {C A : Type} {e : ℕ} {M : C → List (Dart (Fin (e + 1) ⊕ A))}
  (Γ : ∀ c, PlaneGraph (M c).length)

abbrev oldDart {Λ B : Type} : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B) := renameEdges .inl

theorem injective_oldDart {Λ B : Type} : (oldDart : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B)).Injective :=
  (Function.injective_id.sumMap Sum.inl_injective).prodMap Function.injective_id

abbrev placeDart (c : C) :=
  graft (E := Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) (oldDart ∘ (M c).get) (.inr <| .inr ⟨c, ·⟩)

abbrev substitute (p : Σ c, (Γ c).Vertex) := ((Γ p.1).darts p.2).map (placeDart Γ p.1)

abbrev copies (k : Multiset C) : Multiset (Σ c, (Γ c).Vertex) := k.sigma fun _ => univ.1

variable {Γ} {m : Multiset (Σ c, (Γ c).Vertex)} {k : Multiset C}

theorem dartsOf_copies : dartsOf ((copies Γ k).map (substitute Γ)) =
    (dartsOf (k.map M)).map oldDart + ∑ b, (k.sigma fun _ => univ.1).map (.inr <| .inr ·, b) := by
  have graph (c) : dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) =
      .ofList ((M c).map oldDart) + ∑ b, univ.1.map fun a => (.inr (.inr ⟨c, a⟩), b) := by
    simp only [dartsOf_univ, substitute, PlaneGraph.sum_map_graft, ← List.map_ofFn, List.ofFn_get]
  calc _ = k.bind fun c => dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) := by
        simp [Multiset.sigma, Multiset.map_bind, Multiset.bind_assoc]
    _ = _ := by
        simp [graph, Multiset.sigma, Multiset.map_bind, Multiset.bind_map (m := k)]

theorem count_oldDart_copies (d) :
    (dartsOf ((copies Γ k).map (substitute Γ))).count (oldDart d) =
      (dartsOf (k.map M)).count d := by
  rw [dartsOf_copies, Multiset.count_add, Multiset.count_map_eq_count' _ _ injective_oldDart,
    add_eq_left, Multiset.count_eq_zero]
  obtain ⟨_ | _, _⟩ := d <;> simp [Prod.ext_iff]

variable [Fintype C]

theorem count_new_dartsOf {c v a b} (mem : (.inr a, b) ∈ (Γ c).darts v) :
    (dartsOf (m.map (substitute Γ))).count (.inr (.inr ⟨c, a⟩), b) = m.count ⟨c, v⟩ := by
  let times (p) := (Multiset.ofList (substitute Γ p)).count (.inr (.inr ⟨c, a⟩), b)
  have once : ∑ p, times p = 1 := by
    rw [← Multiset.count_sum', ← dartsOf_univ, show univ.1 = copies Γ univ.1 from rfl,
      dartsOf_copies]
    cases b <;> simp [Multiset.count_map, Prod.ext_iff, Multiset.filter_eq, Multiset.count_sigma]
  have here : times ⟨c, v⟩ ≠ 0 :=
    Multiset.count_ne_zero.2 (List.mem_map_of_mem (f := placeDart Γ c) mem)
  have only (p) : times p ≠ 0 → ⟨c, v⟩ = p ∧ times ⟨c, v⟩ = 1 :=
    sum_le_one_iff.1 once.le _ p (mem_univ _) (mem_univ _) here
  calc _ = (m.map times).sum := by rw [dartsOf, Multiset.bind_map, Multiset.count_bind]
    _ = m.count ⟨c, v⟩ • times ⟨c, v⟩ := Multiset.sum_map_eq_nsmul_single _ (by grind)
    _ = _ := by simp [(only _ here).2]

theorem exists_eq_copies (closes : ClosesInside (m.map (substitute Γ))) : ∃ k, m = copies Γ k := by
  let times (c) := m.count ⟨c, Classical.arbitrary _⟩
  have same (c v) : m.count ⟨c, v⟩ = times c := by
    refine ((Γ c).connected (Classical.arbitrary _) v).rec rfl fun _ ⟨a, b, hv, hw⟩ eq => ?_
    rw [← eq, ← count_new_dartsOf hv, ← count_new_dartsOf hw]
    exact excess_flip_eq_zero.1 (closes.inner _ b)
  refine ⟨∑ c, times c • {c}, Multiset.ext.2 fun ⟨c, v⟩ => ?_⟩
  simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton, same]

variable (Γ) (h : FormsDiscs M)
include h

omit [Fintype C] in

theorem FormsDiscs.isDisc_copies (closes : ClosesInside ((copies Γ k).map (substitute Γ))) :
    IsDisc (k.map M) := by
  obtain ⟨inner, once, ne⟩ := closes
  refine h k ⟨fun a b => ?_, ?_, fun empty => ne (by simp_all)⟩
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! inner (.inl a) b
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! once

protected theorem FormsDiscs.substitute : FormsDiscs (substitute Γ) := by
  intro m closes
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have disc := h.isDisc_copies Γ closes
  have once : k.Nodup := nodup_of_nodup_dartsOf h.ne_nil disc.nodup
  have edges : (k.sigma fun c => (univ (α := (Γ c).Edge)).1).Nodup :=
    once.sigma fun _ => univ.nodup
  have nodup : (dartsOf ((copies Γ k).map (substitute Γ))).Nodup := by
    simp [dartsOf_copies, Multiset.nodup_add, disc.nodup.map injective_oldDart,
      Multiset.nodup_map_iff_inj_on edges, Multiset.disjoint_map_map, Prod.ext_iff]
  have renamed :
      GenusLE (k.map (M · |>.map oldDart)) (legDarts (A ⊕ Σ c, (Γ c).Edge) (e + 1)) 0 := by
    simpa [legDarts, Function.comp_def] using disc.genusLE.map (f := oldDart) fun _ => rfl
  have rim (c) : GenusLE (univ.1.map fun v => substitute Γ ⟨c, v⟩) ((M c).map oldDart) 0 := by
    simpa only [map_graft_legDarts, ← List.map_ofFn, List.ofFn_get, Multiset.map_map] using!
      (Γ c).planar.map (f := placeDart Γ c) (semiconj_graft _ _)
  refine GenusLE.isDisc ?_ nodup
  simpa only [Multiset.sigma, Multiset.map_bind, Multiset.map_map] using! renamed.bind rim

theorem FormsDiscs.card_le_of_substitute [Fintype A] (few : ∀ c, card (Γ c).Vertex ≤ n)
    (closes : ClosesInside (m.map (PlaneNet.substitute Γ))) :
    m.card ≤ n * card (Dart (Fin (e + 1) ⊕ A)) := by
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have graph (c) : card (Γ c).Vertex ≤ n * (M c).length :=
    (few c).trans (Nat.le_mul_of_pos_right _ (List.length_pos_iff.2 (h.ne_nil _)))
  calc _ = (k.map fun c => card (Γ c).Vertex).sum := by simp
    _ ≤ (k.map fun c => n * (M c).length).sum := Multiset.sum_map_le_sum_map _ _ fun c _ => graph c
    _ ≤ _ := by
        grw [← card_le_univ ⟨_, (h.isDisc_copies Γ closes).nodup⟩]
        simp [Multiset.sum_map_mul_left, Function.comp_def]

end PlaneNet
