module

public import New.Seed.VertexModels.Defs

@[expose] public section

open Finset Classical

namespace PlaneNet

variable {E D D' R : Type} [CommRing R]

theorem sum_sections {S T M : Type} [Fintype S] [DecidableEq T] [AddCommMonoid M] (π : S → T)
    (K : Finset T) (f : Multiset S → M) :
    ∑ p : ∀ r : K, {s // π s = r}, f (univ.1.map (p · |>.1)) =
      ∑ L : Finset S with L.1.map π = K.1, f L.1 := by
  have inj (p : ∀ r : K, {s // π s = r}) : Function.Injective (p · |>.1) :=
    fun r r' eq => Subtype.ext (by grind)
  let range (p) : Finset S := univ.map ⟨_, inj p⟩
  have lies_over (p) : (range p).1.map π = K.1 := by
    simpa [range, (p _).2, -Multiset.attach_map_val] using K.1.attach_map_val
  have chosen (p r) : (p r).1 ∈ range p := mem_map_of_mem _ (mem_univ r)
  refine sum_nbij range (fun p _ => (mem_filter_univ _).2 (lies_over p))
    (fun p _ p' _ same => funext fun r => ?injective) (fun L hL => ?onto) fun _ _ => rfl
  case injective =>
    have injOn : Set.InjOn π (range p) := Multiset.inj_on_of_nodup_map (lies_over p ▸ K.nodup)
    exact Subtype.ext (injOn (chosen p r) (same ▸ chosen p' r) (by grind))
  case onto =>
    have image : L.1.map π = K.1 := (mem_filter.1 hL).2
    have exists_above (r : K) : ∃ s ∈ L, π s = r := Multiset.mem_map.1 (image ▸ r.2)
    choose σ mem above using exists_above
    have card_eq : #L = #K := by simpa using congr(($image).card)
    exact ⟨fun r => ⟨σ r, above r⟩, mem_univ _,
      eq_of_subset_of_card_le (forall_mem_map.2 fun r _ => mem r) (by simp [range, card_eq])⟩

section
variable {S T : Type} (part : T → Finset S) (K : Finset S)

abbrev IsCoveredBy : Prop := ∀ s ∈ K, ∃ q, part q ⊆ K ∧ s ∈ part q

abbrev IsPartitionedBy : Prop := ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q

end

theorem bind_filter_subset {S T : Type} [Fintype T] {part : T → Finset S} {K : Finset S}
    (once : IsPartitionedBy part K) :
    (univ.filter (part · ⊆ K)).1.bind (part · |>.1) = K.1 := by
  have apart : Set.PairwiseDisjoint (univ.filter (part · ⊆ K)) part := fun q hq q' hq' ne =>
    disjoint_left.2 fun s hs hs' => ne ((once s (by grind)).unique (by grind) (by grind))
  rw [← disjiUnion_val _ _ apart, val_inj]
  grind [ExistsUnique]

namespace VertexModel

section
variable {Λ A : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {γ : ℕ} {x : Λ → D}
  (maps : 𝒮.FormsMaps γ)
include maps

theorem FormsMaps.bijOn_parts {T : Type} [Fintype T]
    {part : T → Finset 𝒮.Site} {shown}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (shown q))
    (ne : ∀ q, (part q).Nonempty) :
    let 𝒦 := {K : Finset 𝒮.Site | 𝒮.IsConfiguration x K.1 ∧ IsCoveredBy part K}
    (∀ K ∈ 𝒦, IsPartitionedBy part K) →
      Set.BijOn (fun K => univ.filter (part · ⊆ K)) 𝒦
        {L | PairsUp (L.1.bind shown) (legLetters x)} := by
  have union (L : Finset T) : PairsUp (𝒮.lettersOf (L.1.bind (part · |>.1))) (L.1.bind shown) :=
    pairsUp_bind boundary L
  intro 𝒦 once
  have covered (L : Finset T) (hL : PairsUp (L.1.bind shown) (legLetters x)) :
      L.biUnion part ∈ 𝒦 := by
    have paired : 𝒮.IsConfiguration x _ := (union L).trans hL
    exact ⟨by rwa [biUnion_val, (maps.nodup paired).dedup], by grind⟩
  refine Set.InvOn.bijOn ⟨fun K hK => ?left, fun L hL => ?right⟩ (fun K hK => ?maps) covered
  case maps =>
    rw [Set.mem_ofPred, PairsUp, ← union, bind_filter_subset (once K hK)]
    exact hK.1
  case left =>
    ext s
    simpa using ⟨fun ⟨q, sub, hs⟩ => sub hs, hK.2 s⟩
  case right =>
    refine Finset.ext fun q => (mem_filter_univ q).trans ⟨fun sub => ?_, subset_biUnion_of_mem _⟩
    obtain ⟨s, hs⟩ := ne q
    obtain ⟨q', hq', hs'⟩ := mem_biUnion.1 (sub hs)
    rwa [(once _ (covered L hL) s (sub hs)).unique ⟨sub, hs⟩ ⟨subset_biUnion_of_mem _ hq', hs'⟩]

theorem FormsMaps.partitionFunction_eq_of_isPartitionedBy
    {𝒬 : VertexModel (Λ ⊕ A) D} {part : 𝒬.Site → Finset 𝒮.Site}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (𝒬.lettersAt q))
    (ne : ∀ q, (part q).Nonempty)
    (once : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → IsPartitionedBy part K) (t : 𝒮.Site → R) :
    𝒮.partitionFunction t x = 𝒬.partitionFunction (∏ s ∈ part ·, t s) x := by
  have bij := maps.bijOn_parts boundary ne fun K hK => once K hK.1
  have covered (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : IsCoveredBy part K :=
    fun s hs => (once K hK s hs).exists
  simp only [and_iff_left_of_imp (covered _)] at bij
  refine bij.sum_filter_eq fun K hK => ?_
  rw [prod_eq_multiset_prod K, ← bind_filter_subset (once K hK), Multiset.map_bind,
    Multiset.prod_bind]
  rfl

variable {A' : Type} {𝒯 : VertexModel (Λ ⊕ A') D'} {x' : Λ → D'} (π : 𝒯.Site → 𝒮.Site)
  {f : Dart (Λ ⊕ A) × D → Dart (Λ ⊕ A') × D'}
  (injective : f.Injective) (comm : f.Semiconj flipLetter flipLetter)
  (legs : ∀ i, f ((.inl i, false), x i) = ((.inl i, false), x' i))
  (letters : ∀ u, 𝒯.lettersAt u = (𝒮.lettersAt (π u)).map f) {t : 𝒮.Site → R} {t' : 𝒯.Site → R}
include injective comm legs letters

theorem FormsMaps.partitionFunction_eq_of_sum_fibre [DecidableEq 𝒮.Site]
    (entries : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, ∑ u with π u = s, t' u = t s) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  let 𝒦 := (univ.filter (𝒮.IsConfiguration x ·.1)).map ⟨val, val_injective⟩
  have above (L : Finset 𝒯.Site) : 𝒯.IsConfiguration x' L.1 ↔ L.1.map π ∈ 𝒦 := by
    trans 𝒮.IsConfiguration x (L.1.map π)
    · simp only [IsConfiguration, PairsUp, ← excess_map_eq_iff comm injective]
      simp [lettersOf, letters, legs, portLetters, Multiset.map_bind, Multiset.bind_map]
    · simpa [𝒦] using ⟨fun paired => ⟨⟨_, maps.nodup paired⟩, paired, rfl⟩, by grind⟩
  have expand (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) :
      ∏ s ∈ K, t s = ∑ L : Finset 𝒯.Site with L.1.map π = K.1, ∏ u ∈ L, t' u := by
    have fibre (s) (hs : s ∈ K) : t s = ∑ u : {u // π u = s}, t' u :=
      (entries _ hK s hs).symm.trans (sum_subtype _ (by simp) t')
    rw [prod_congr rfl fibre, ← prod_coe_sort K, Fintype.prod_sum]
    simpa only [Multiset.map_map] using! sum_sections π K (·.map t' |>.prod)
  simp only [partitionFunction, above, ← sum_fiberwise_eq_sum_filter, 𝒦, sum_map]
  exact sum_congr rfl fun K hK => (expand K (mem_filter.1 hK).2).symm

theorem FormsMaps.partitionFunction_eq_of_injective (hπ : π.Injective) (same : ∀ u, t' u = t (π u))
    (dropped : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, t s ≠ 0 → s ∈ Set.range π) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  refine maps.partitionFunction_eq_of_sum_fibre π injective comm legs letters fun m hm s hs => ?_
  obtain zero | ne := eq_or_ne (t s) 0
  · exact (sum_eq_zero (by simp +contextual [same, zero])).trans zero.symm
  · obtain ⟨u, rfl⟩ := dropped m hm s hs ne
    simp [sum_filter, hπ.eq_iff, same]

end

variable {H : Type} [Fintype H] [Fintype D] {M : H → List (Dart E)}

variable (D M) in

noncomputable abbrev ofShapes : VertexModel E D where
  Site := Σ h, Fin (M h).length → D
  lettersAt r := .ofFn fun i => ((M r.1).get i, r.2 i)

@[simp] theorem darts_ofShapes (r) : (ofShapes D M).darts r = M r.1 :=
  List.map_ofFn.trans (List.ofFn_get _)

protected theorem _root_.PlaneNet.FormsDiscs.ofShapes {A : Type} {e : ℕ}
    {M : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs M) :
    FormsDiscs (ofShapes D M).darts :=
  discs.comp Sigma.fst darts_ofShapes

end VertexModel

end PlaneNet
