module

public import New.Seed.VertexModels.Defs
public import New.Seed.PlaneGraphs.Substitution

@[expose] public section

open Finset Classical

namespace PlaneNet

variable {J N I : Type} [AddCommGroup J] {ρ w e γ : ℕ}

abbrev NodeBit (ρ w : ℕ) := Fin ρ ⊕ (Fin ρ × Fin w) × Bool

variable {δ : Fin ρ → J} {ε : Fin (e + 1) ≃ NodeBit ρ w} {number : Fin ρ × Fin w ⊕ I ↪ N}

variable (δ) in

def nodeDart (wire : Fin ρ × Fin w → N) (j : J) : NodeBit ρ w → Dart (J × Fin ρ ⊕ J × N)
  | .inl r => (.inl (j, r), false)
  | .inr (a, b) => (.inr (j + if b then δ a.1 else 0, wire a), b)

variable (δ) in

structure AgreesOnWires (x : J × Fin ρ → Bool) (u : J → NodeBit ρ w → Bool) : Prop where
  own (j r) : u j (.inl r) = x (j, r)
  received (j a) : u j (.inr (a, true)) = u (j + δ a.1) (.inr (a, false))

variable (δ ε number) in

def glue (j : J) : Dart (Fin (e + 1) ⊕ I) → Dart (J × Fin ρ ⊕ J × N) :=
  graft (nodeDart δ (number ∘ .inl) j ∘ ε) fun a => .inr (j, number (.inr a))

theorem semiconj_glue (j) : (glue δ ε number j).Semiconj Dart.flip Dart.flip :=
  semiconj_graft _ _

theorem eq_or_wire_of_glue_eq {j j' d d'} (same : glue δ ε number j d = glue δ ε number j' d') :
    j = j' ∧ d = d' ∨ ∃ i i' b, d = (.inl i, b) ∧ d' = (.inl i', !b) ∧ (ε i).isRight := by
  have apart (j i b j' a) : (glue δ ε number j (.inl i, b)).1 ≠ .inr (j', number (.inr a)) := by
    cases h : ε i <;> simp [glue, nodeDart, h]
  obtain ⟨⟨i | a, b⟩, i' | a', b'⟩ := d, d'
  case inl.inr => exact absurd congr($same.1) (apart _ _ _ _ _)
  case inr.inl => exact absurd congr($same.1).symm (apart _ _ _ _ _)
  case inr.inr => simp_all [glue, graft]
  let dart := nodeDart δ (number ∘ .inl)
  obtain rfl | rfl := Bool.eq_or_eq_not b' b
  ·
    have eq : dart j (ε i) = dart j' (ε i') := by simpa [glue, graft, Prod.ext_iff] using same
    have tells (c c') : dart j c = dart j' c' → j = j' ∧ c = c' := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> grind [nodeDart, number.injective.eq_iff]
    exact .inl (by simpa using tells _ _ eq)
  ·
    have eq : dart j (ε i) = (dart j' (ε i')).flip := by
      cases b <;> simpa [glue, graft, Prod.ext_iff, Dart.flip] using same
    have wire (c c') : dart j c = (dart j' c').flip → c.isRight := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> simp [dart, nodeDart, Dart.flip]
    exact .inr ⟨i, i', b, rfl, rfl, wire _ _ eq⟩

variable [Fintype J]

namespace VertexModel

variable {D R : Type} [CommRing R] {bit : Bool ↪ D} {𝒟 : VertexModel (Fin (e + 1) ⊕ I) D}

variable (bit) in

def HasLegDataIn (s : 𝒟.Site) : Prop :=
  ∀ i a, ((.inl i, false), a) ∈ 𝒟.lettersAt s → a ∈ Set.range bit

variable (δ ε number 𝒟) in

noncomputable abbrev glued : VertexModel (J × Fin ρ ⊕ J × N) D where
  Site := Σ _ : J, 𝒟.Site
  lettersAt s := (𝒟.lettersAt s.2).map (.map (glue δ ε number s.1) id)

theorem darts_glued (s) : (glued δ ε number 𝒟).darts s =
    (𝒟.darts s.2).map (glue δ ε number s.1) := by
  simp [darts]

variable {φ : J → Multiset 𝒟.Site}

theorem dartsOf_glued : dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts) =
    (univ.1.sigma fun j => dartsOf ((φ j).map 𝒟.darts)).map fun p => glue δ ε number p.1 p.2 := by
  simp [Multiset.sigma, Multiset.bind_map, Multiset.bind_assoc, Multiset.map_bind, darts_glued,
    Function.comp_def]

theorem nodup_dartsOf_glued (disc : ∀ j, IsDisc ((φ j).map 𝒟.darts)) :
    (dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)).Nodup := by
  have outer (j i) : (.inl i, true) ∉ dartsOf ((φ j).map 𝒟.darts) :=
    (disc j).flip_notMem (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [dartsOf_glued]
  refine (univ.nodup.sigma fun j => (disc j).nodup).map_on fun ⟨j, d⟩ hd ⟨j', d'⟩ hd' same => ?_
  obtain ⟨rfl, rfl⟩ | ⟨i, i', b, rfl, rfl, -⟩ := eq_or_wire_of_glue_eq same
  · rfl
  ·
    cases b <;> grind [Multiset.mem_sigma]

theorem IsConfiguration.isDisc_at_node {x}
    (hφ : (glued δ ε number 𝒟).IsConfiguration x (univ.1.sigma φ))
    (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts) (j) :
    IsDisc ((φ j).map 𝒟.darts) := by
  obtain ⟨r, input⟩ : ∃ r, ε 0 = .inl r := Sum.isLeft_iff.1 input
  let here := dartsOf ((φ j).map 𝒟.darts)
  let all := dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)
  have count (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      here.count d = all.count (glue δ ε number j d) := by
    have only (p : Σ _, _) : glue δ ε number j d = glue δ ε number p.1 p.2 ↔ ⟨j, d⟩ = p := by
      grind [eq_or_wire_of_glue_eq]
    simp only [all, dartsOf_glued, Multiset.count_map, only]
    simp [here, ← Multiset.count_eq_card_filter_eq, Multiset.count_sigma]
  have same (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      excess Dart.flip here d = excess Dart.flip all (glue δ ε number j d) := by
    rw [excess_flip, excess_flip, count d hd, count d.flip hd, semiconj_glue]
  refine discs _ (closesInside_of_eq_one
    (fun a b => (same _ (by simp)).trans ?_) ((same _ (by simp)).trans ?_))
  · exact hφ.excess_inr_and_inl.1 _ b
  · simpa [glue, graft, input, nodeDart] using hφ.excess_inr_and_inl.2 (j, r)

variable {x : J × Fin ρ → Bool}

theorem isConfiguration_glued {u} (agrees : AgreesOnWires δ x u)
    (hφ : ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j)) :
    (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ) := by
  let letter (j c) := (nodeDart δ (number ∘ .inl) j c, bit (u j c))
  have node (j) : PairsUp ((glued δ ε number 𝒟).lettersOf ((φ j).map (⟨j, ·⟩)))
      (univ.1.map fun i => letter j (ε i)) := by
    let f : _ × D → _ := Prod.map (glue δ ε number j) id
    have comm : f.Semiconj flipLetter flipLetter := fun c => Prod.ext (semiconj_glue j c.1) rfl
    have ends : (legLetters (bit ∘ u j ∘ ε)).map f = univ.1.map fun i => letter j (ε i) := by
      simp [portLetters, letter, f, glue, graft, Prod.map, -Fin.univ_val_map]
    exact excess_bind_map_eq f comm (fun _ => rfl) ends (hφ j)
  have wire (a) : ∑ j, excess flipLetter {letter j (.inr (a, true))} =
      ∑ j, -excess flipLetter {letter j (.inr (a, false))} :=
    Fintype.sum_equiv (.addRight (δ a.1)) _ _ fun j => by
      simp [← excess_map_self flipLetter_flipLetter, letter, nodeDart, agrees.received, Dart.flip]
  refine (pairsUp_bind node univ).trans ?_
  simp only [portLetters, ← Multiset.bind_singleton]
  calc excess flipLetter (∑ j, ∑ i, {letter j (ε i)})
    _ = ∑ c, ∑ j, excess flipLetter {letter j c} := by
        simp only [map_sum, ← ε.sum_comp, sum_comm (γ := J)]
    _ = ∑ r, ∑ j, excess flipLetter {letter j (.inl r)} := by
        simp [Fintype.sum_prod_type (α₂ := Bool), wire]
    _ = excess flipLetter (∑ l, {((.inl l, false), bit (x l))}) := by
        simp [Fintype.sum_prod_type_right, letter, nodeDart, agrees.own]

variable (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts)
include input discs

theorem formsMaps_glued {legs : List _}
    (genus : GenusLE (univ.1.map fun j => .ofFn (nodeDart δ (number ∘ .inl) j ∘ ε))
      (legs.map (.inl ·, false)) γ) :
    (glued δ ε number 𝒟).FormsMaps γ := by
  refine ⟨fun s => by simpa [darts_glued] using discs.ne_nil s.2, fun {x m} hm => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, m = univ.1.sigma φ := by
    refine ⟨fun j => ∑ s, m.count ⟨j, s⟩ • {s}, Multiset.ext.2 fun ⟨j, s⟩ => ?_⟩
    simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton]
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hm.isDisc_at_node input discs j
  refine ⟨legs.map (.inl ·, false),
    GenusLE.isMapOfGenus ?_ (nodup_dartsOf_glued disc) (by simp [Dart.flip])⟩
  rw [Multiset.sigma, Multiset.map_bind]
  refine genus.bind fun j => ?_
  simpa [Function.comp_def, darts_glued, glue] using
    (disc j).genusLE.map (semiconj_glue (δ := δ) (ε := ε) (number := number) j)

variable (legData : ∀ s : 𝒟.Site, HasLegDataIn bit s)
include legData

theorem exists_agreesOnWires
    (hφ : (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ)) :
    ∃ u, AgreesOnWires δ x u ∧ ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j) := by
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hφ.isDisc_at_node input discs j
  have := Nonempty.intro ((0 : J), (ε 0).getLeft input)
  obtain ⟨η, inside, outside⟩ := hφ.exists_edge_data (nodup_dartsOf_glued disc)
  let datum (j a) := η (glue δ ε number j (a, false)).1
  have data (j) : 𝒟.HasEdgeData (.inl ·, false) (datum j ∘ .inl) (φ j) := by
    refine ⟨datum j, fun s hs c hc => ?_, fun _ => rfl⟩
    calc c.2 = η (glue δ ε number j c.1).1 :=
          inside ⟨j, s⟩ (by simpa [Multiset.mem_sigma]) _ (List.mem_map_of_mem hc)
      _ = _ := congrArg η (by simp only [glue, fst_graft])
  have paired (j) : 𝒟.IsConfiguration (datum j ∘ .inl) (φ j) :=
    ((data j).hasBoundary (disc j).toIsCombinatorialMap).excess_eq flipLetter_flipLetter
  have bits (j c) : η (nodeDart δ (number ∘ .inl) j c).1 ∈ Set.range bit := by
    obtain ⟨i, rfl⟩ := ε.surjective c
    obtain ⟨s, -, shown⟩ := (paired j).exists_mem_lettersAt_leg i
    exact legData s i _ shown
  choose u hu using bits
  have agrees : AgreesOnWires δ x u :=
    { own j r := bit.injective ((hu ..).trans (outside _))
      received j a := bit.injective (by simp [hu, nodeDart]) }
  have legs (j) : bit ∘ u j ∘ ε = datum j ∘ .inl := funext fun i => hu j (ε i)
  exact ⟨u, agrees, fun j => legs j ▸ paired j⟩

theorem partitionFunction_glued (t : 𝒟.Site → R) :
    (glued δ ε number 𝒟).partitionFunction (t ·.2) (bit ∘ x) =
      ∑ u with AgreesOnWires δ x u, ∏ j, 𝒟.partitionFunction t (bit ∘ u j ∘ ε) := by
  simp only [partitionFunction, prod_univ_sum, sum_sigma']
  refine .symm (sum_bij (fun p _ => univ.sigma p.2) ?maps ?injective ?onto ?terms) <;>
    simp only [mem_sigma, Fintype.mem_piFinset, mem_filter_univ, Sigma.forall, and_imp]
  case terms => simp [prod_sigma]
  case maps => exact fun u φ => isConfiguration_glued
  case onto =>
    intro K hK
    obtain ⟨φ, rfl⟩ : ∃ φ, univ.sigma φ = K := ⟨_, sigma_preimage_mk_of_subset K (subset_univ _)⟩
    obtain ⟨u, hu⟩ := exists_agreesOnWires input discs legData hK
    exact ⟨⟨u, φ⟩, hu, rfl⟩
  rintro u φ - hφ u' φ' - hφ' same
  obtain rfl : φ = φ' := funext fun j => Finset.ext fun s => by simpa using congr(⟨j, s⟩ ∈ $same)
  refine congrArg (Sigma.mk · φ) (funext fun j => funext (ε.surjective.forall.2 fun i => ?_))
  obtain ⟨s, hs, shown⟩ := (hφ j).exists_mem_lettersAt_leg i
  exact bit.injective (discs.formsMaps.eq_of_mem_lettersAt_leg (hφ' j) hs shown)

end VertexModel

end PlaneNet
