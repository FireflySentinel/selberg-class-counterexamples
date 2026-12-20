module

public import New.Seed.PlaneGraphs.Discs

@[expose] public section

open Finset
open Fintype (card)

namespace PlaneNet

section Paired
variable {E D : Type}

abbrev flipLetter : Dart E × D → Dart E × D := Prod.map Dart.flip id

theorem flipLetter_flipLetter :
    (flipLetter : Dart E × D → _).Involutive := fun l => Prod.ext l.1.flip_flip rfl

end Paired

theorem excess_bind_map_eq {α β S T : Type} {σ : α → α} {τ : β → β} {shown : S → Multiset α}
    {shown' : T → Multiset β} {π : S → T} {m : Multiset S} {o : Multiset α} {o'} (f : α → β)
    (comm : f.Semiconj σ τ) (pieces : ∀ s, shown' (π s) = (shown s).map f) (boundary : o.map f = o')
    (h : excess σ (m.bind shown) = excess σ o) :
    excess τ ((m.map π).bind shown') = excess τ o' := by
  simpa only [Multiset.bind_map, pieces, Multiset.map_bind, boundary] using excess_map_eq comm h

theorem _root_.Set.BijOn.sum_filter_eq {S T M : Type} [Fintype S] [Fintype T] [AddCommMonoid M]
    {p : S → Prop} {q : T → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {i : S → T}
    {f : S → M} {g : T → M} (bij : Set.BijOn i {s | p s} {t | q t})
    (eq : ∀ s, p s → f s = g (i s)) : ∑ s with p s, f s = ∑ t with q t, g t := by
  simpa only [← finsum_mem_coe_finset, coe_filter_univ] using finsum_mem_eq_of_bijOn i bij eq

structure VertexModel (E D : Type) where
  Site : Type
  [fintypeSite : Fintype Site]
  lettersAt : Site → List (Dart E × D)

attribute [instance] VertexModel.fintypeSite

section
variable {E D Λ A : Type} [Fintype Λ]

def portLetters (port : Λ → Dart E) (δ : Λ → D) : Multiset (Dart E × D) :=
  univ.1.map fun i => (port i, δ i)

abbrev legLetters (x : Λ → D) : Multiset (Dart (Λ ⊕ A) × D) := portLetters (.inl ·, false) x

abbrev PairsUp (l o : Multiset (Dart E × D)) : Prop := excess flipLetter l = excess flipLetter o

end

namespace VertexModel

variable {E D R : Type} [CommRing R] (𝒮 : VertexModel E D)

abbrev lettersOf (m : Multiset 𝒮.Site) : Multiset (Dart E × D) := m.bind (𝒮.lettersAt ·)

def darts (s : 𝒮.Site) : List (Dart E) := (𝒮.lettersAt s).map Prod.fst

def HasEdgeData {Λ : Type} (port : Λ → Dart E) (δ : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  ∃ η : E → D, (∀ s ∈ m, ∀ c ∈ 𝒮.lettersAt s, c.2 = η c.1.1) ∧ ∀ i, η (port i).1 = δ i

variable {𝒮} {m : Multiset 𝒮.Site}

theorem map_fst_lettersOf : (𝒮.lettersOf m).map Prod.fst = dartsOf (m.map 𝒮.darts) := by
  simp [darts, Multiset.map_bind, Multiset.bind_map]

theorem pairsUp_bind {T : Type} {φ : T → Multiset 𝒮.Site} {o}
    (h : ∀ q, PairsUp (𝒮.lettersOf (φ q)) (o q)) (L : Finset T) :
    PairsUp (𝒮.lettersOf (L.1.bind φ)) (L.1.bind o) := by
  rw [lettersOf, Multiset.bind_assoc]
  exact excess_bind_congr h

theorem HasEdgeData.hasBoundary {q} {port : Fin q → Dart E} {δ}
    (data : 𝒮.HasEdgeData port δ m) (map : IsCombinatorialMap (m.map 𝒮.darts) (.ofFn port)) :
    HasBoundary flipLetter (𝒮.lettersOf m) (portLetters port δ) := by
  obtain ⟨η, inside, outside⟩ := data
  let f (d : Dart E) := (d, η d.1)
  have injective : f.Injective := fun _ _ => congrArg Prod.fst
  have restores (c) (hc : c ∈ 𝒮.lettersOf m) : f c.1 = c := by
    obtain ⟨s, hs, mem⟩ := Multiset.mem_bind.1 hc
    simp [f, ← inside s hs c mem]
  have letters : 𝒮.lettersOf m = (dartsOf (m.map 𝒮.darts)).map f := by
    simp [← map_fst_lettersOf, Multiset.map_congr rfl restores]
  have ports : portLetters port δ = .map f (List.ofFn port) := by
    simp [portLetters, f, Function.comp_def, outside]
  rw [letters, ports]
  exact map.map (fun _ => rfl) injective

variable {Λ A : Type} [Fintype Λ] (𝒮 : VertexModel (Λ ⊕ A) D)

def IsConfiguration (x : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  PairsUp (𝒮.lettersOf m) (legLetters x)

open Classical in

noncomputable def partitionFunction (t : 𝒮.Site → R) (x : Λ → D) : R :=
  ∑ K : Finset 𝒮.Site with 𝒮.IsConfiguration x K.1, ∏ s ∈ K, t s

structure FormsMaps (γ : ℕ) : Prop where
  ne_nil (s) : 𝒮.darts s ≠ []
  isMap {x m} : 𝒮.IsConfiguration x m → ∃ out, IsMapOfGenus (m.map 𝒮.darts) out γ

variable {𝒮} {x : Λ → D} {m : Multiset 𝒮.Site} (hm : 𝒮.IsConfiguration x m)
include hm

theorem IsConfiguration.excess_dartsOf : excess Dart.flip (dartsOf (m.map 𝒮.darts)) =
    excess Dart.flip (univ.1.map (.inl ·, false)) :=
  excess_bind_map_eq Prod.fst (fun _ => rfl) (fun _ => rfl) (Multiset.map_map ..) hm

open Classical in

theorem IsConfiguration.excess_inr_and_inl :
    (∀ a b, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inr a, b) = 0) ∧
      ∀ l, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inl l, false) = 1 := by
  rw [hm.excess_dartsOf]
  simp [excess_flip, Dart.flip, Multiset.count_map, Multiset.filter_eq]

theorem IsConfiguration.exists_mem_lettersAt_leg (i) :
    ∃ s ∈ m, ((.inl i, false), x i) ∈ 𝒮.lettersAt s := by
  simpa [portLetters, Dart.flip] using
    mem_or_mem_of_excess_eq flipLetter_flipLetter hm.symm (a := ((.inl i, false), x i))

theorem IsConfiguration.exists_edge_data [Nonempty Λ] (once : (dartsOf (m.map 𝒮.darts)).Nodup) :
    𝒮.HasEdgeData (.inl ·, false) x m := by
  have := ‹Nonempty Λ›.map x
  let all := 𝒮.lettersOf m
  have first : ∀ c ∈ all, ((c.1.1, false), c.2) ∈ all
    | ((_, false), _), mem => mem
    | ((_, true), _), mem => (mem_or_mem_of_excess_eq flipLetter_flipLetter hm mem).resolve_right
        (by simp [portLetters])
  choose! η hη using fun e (h : ∃ a, ((e, false), a) ∈ all) => h
  have once : (all.map Prod.fst).Nodup := map_fst_lettersOf ▸ once
  have data (c) (mem : c ∈ all) : c.2 = η c.1.1 := by
    simpa using Multiset.inj_on_of_nodup_map once _ (first c mem) _ (hη _ ⟨_, first c mem⟩)
  exact ⟨η, fun s hs c mem => data c (Multiset.mem_bind.2 ⟨s, hs, mem⟩),
    fun i => (data _ (Multiset.mem_bind.2 (hm.exists_mem_lettersAt_leg i))).symm⟩

namespace FormsMaps
variable {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps

theorem nodup_dartsOf : (dartsOf (m.map 𝒮.darts)).Nodup :=
  (maps.isMap hm).elim fun _ map => map.nodup

theorem nodup : m.Nodup :=
  nodup_of_nodup_dartsOf maps.ne_nil (maps.nodup_dartsOf hm)

theorem eq_zero_of_pairsUp_zero {m'} (le : m' ≤ m) (closed : PairsUp (𝒮.lettersOf m') 0) :
    m' = 0 := by
  have double : 𝒮.IsConfiguration x (m' + m) := by
    rw [IsConfiguration, PairsUp, lettersOf, Multiset.add_bind, map_add, closed, hm, map_zero,
      zero_add]
  obtain ⟨-, -, apart : Disjoint m' m⟩ := Multiset.nodup_add.1 (maps.nodup double)
  exact apart.eq_bot_of_le le

theorem eq_of_mem_lettersAt_leg {s i a} (hs : s ∈ m) (mem : ((.inl i, false), a) ∈ 𝒮.lettersAt s) :
    a = x i := by
  have := Nonempty.intro i
  obtain ⟨η, inside, outside⟩ := hm.exists_edge_data (maps.nodup_dartsOf hm)
  exact (inside s hs _ mem).trans (outside i)

end FormsMaps

end VertexModel

section
variable {A D : Type} {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D}

theorem VertexModel.IsConfiguration.closesInside {x m} (hm : 𝒮.IsConfiguration x m) :
    ClosesInside (m.map 𝒮.darts) :=
  closesInside_of_eq_one hm.excess_inr_and_inl.1 (hm.excess_inr_and_inl.2 0)

theorem FormsDiscs.formsMaps (discs : FormsDiscs 𝒮.darts) : 𝒮.FormsMaps 0 where
  ne_nil := discs.ne_nil
  isMap hm := ⟨_, discs _ hm.closesInside⟩

end

end PlaneNet
