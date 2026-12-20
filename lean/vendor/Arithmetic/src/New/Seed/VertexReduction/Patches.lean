module

public import New.Seed.VertexModels.Grouping
public import New.Seed.VertexModels.Labels
public import New.Seed.VertexReduction.Defs
public import Lib.Combinatorics.SurfaceMap.Division

@[expose] public section

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D N V : Type} [Fintype V] {g : ℕ}

section
variable {C : Type} {e : ℕ}

theorem FormsDiscs.contract {H : Type} {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M)
    {site : C → Multiset H} (ne : ∀ c, site c ≠ 0) {o}
    (contracts : ∀ c, ContractsTo ((site c).map M) (o c)) : FormsDiscs o := by
  intro S closes
  have same : excess Dart.flip (dartsOf ((S.bind site).map M)) =
      excess Dart.flip (dartsOf (S.map o)) := by
    rw [Multiset.map_bind, dartsOf, Multiset.bind_assoc, dartsOf, Multiset.bind_map]
    exact excess_bind_congr fun c => (contracts c).excess_eq Dart.flip_flip
  have empty {S : Multiset C} : S.bind site = 0 ↔ S = 0 := by
    induction S using Multiset.induction <;> simp [ne]
  have disc := h (S.bind site) <| by
    simpa only [closesInside_iff, InnerDartsPairUp, same, Ne, Multiset.map_eq_zero, empty]
      using closes
  rw [Multiset.map_bind] at disc
  exact disc.contract fun c => (contracts c).replaces

end

variable (g) in

def massBound : ℕ := 4 * (2 ^ g + 1) * 49 ^ (192 * g)

variable (N g) in

abbrev VertexLabel := ClusterLabel N (192 * g)

variable (N g) in

abbrev EndLabels := Bool → VertexLabel N g

variable (Λ A N g) in

abbrev LabelledVertex := VertexLabel N g × ShortList (Dart (Λ ⊕ A) × EndLabels N g)

abbrev LabelledVertex.darts (v : LabelledVertex Λ A N g) := v.2.val.map Prod.fst

def LabelledVertex.dartLabels (v : LabelledVertex Λ A N g) :=
  ((Multiset.ofList v.2.val).filter (·.1.1.isRight)).map fun (d, c) => (c d.2, c d.flip.2)

variable [LinearOrder N]

@[mk_iff] structure IsPatch (ν : Multiset (LabelledVertex Λ A N g)) : Prop where
  card_pos : 0 < ν.card
  valid : ∀ v ∈ ν, ∀ q ∈ v.dartLabels, q.1 = v.1
  obeys : ObeysClusterRules (2 ^ g) (ν.map Prod.fst) (ν.bind (·.dartLabels))

variable {γ : ℕ}

theorem mem_innerDarts_iff [Fintype Λ] [Nonempty V] {M : V → List (Dart (Λ ⊕ A))}
    (map : HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false))) {v d} :
    d ∈ innerDarts M ∧ vertexOf M d = v ↔ d ∈ M v ∧ d.1.isRight := by
  have unpaired (d) : (∃ u, d ∈ M u) ∧ (¬∃ u, d.flip ∈ M u) ↔ d.1.isLeft ∧ d.2 = false := by
    have legs := map.mem_out d
    obtain ⟨_ | _, _ | _⟩ := d <;> simpa using legs.symm
  have partner (hd : d ∈ M v) : (∃ u, d.flip ∈ M u) ↔ d.1.isRight := by
    grind [unpaired d, unpaired d.flip, d.flip_flip, Dart.flip]
  grind [mem_innerDarts, vertexOf_eq map.nodup]

namespace VertexModel

open LabelledSite Matrix

variable [Fintype N] {𝒮 : VertexModel (Λ ⊕ A) D} {x : Λ → D}

variable (𝒮 N g) in

noncomputable abbrev clusterLabelled := 𝒮.labelled (EndLabels N g) (Fin (192 * g) → N)

variable (name : 𝒮.Site → N)

def LabelledSite.vertex (u : (𝒮.clusterLabelled N g).Site) : LabelledVertex Λ A N g :=
  (vecCons (name u.site) u.siteLabel, u.letters.map (.map id Prod.snd))

omit [LinearOrder N] in

theorem dartLabels_vertex_labelling [Nonempty N] {K : Finset 𝒮.Site} (deg y w v) :
    (vertex (g := g) name (labelling (K := K) deg y w v)).dartLabels =
      ((Multiset.ofList (𝒮.darts v)).filter (·.1.isRight)).map fun d =>
        (label w d.1 d.2, label w d.1 d.flip.2) := by
  simp [LabelledVertex.dartLabels, vertex, labelling, ShortList.map, darts, List.filter_map,
    Function.comp_def]

omit [LinearOrder N] in

theorem LabelledSite.darts_vertex (u : (𝒮.clusterLabelled N g).Site) :
    (vertex name u).darts = darts _ u := by
  simp [darts, LabelledVertex.darts, vertex, ShortList.map]

variable (g) in

@[ext] structure Patch where
  vertices : Finset (LabelledVertex Λ A N g)
  isPatch : IsPatch vertices.1
  four_mul_card_le : 4 * #vertices ≤ massBound g
  contracts : ∃ o, ContractsTo (vertices.1.map (·.darts)) o
  filled : ∃ S : Multiset _, S.map (vertex name) = vertices.1

variable {name}

noncomputable instance [Fintype Λ] [Fintype A] : Fintype (Patch g name) :=
  .ofInjective (·.vertices) fun _ _ => Patch.ext

namespace Patch
variable (P : Patch g name)

noncomputable def ports : List (Dart (Λ ⊕ A)) := P.contracts.choose

theorem contractsTo : ContractsTo (P.vertices.1.map (·.darts)) P.ports := P.contracts.choose_spec

theorem card_le : #P.vertices ≤ massBound g := by grind [P.four_mul_card_le]

theorem length_le : P.ports.length ≤ massBound g := by
  grw [← Multiset.coe_card, P.contractsTo.le, card_dartsOf_le (by simp)]
  exact P.four_mul_card_le

end Patch

abbrev PatchConfiguration (P : Patch g name) (δ) := {S : Finset (𝒮.clusterLabelled N g).Site //
  S.1.map (vertex name) = P.vertices.1 ∧ HasEdgeData _ P.ports.get δ S.1}

noncomputable instance (P : Patch g name) (δ) : Fintype (PatchConfiguration P δ) := inferInstance

theorem PatchConfiguration.hasBoundary {P : Patch g name} {δ} (S : PatchConfiguration P δ) :
    HasBoundary flipLetter (lettersOf _ S.val.1) (portLetters P.ports.get δ) := by
  obtain ⟨S, fills, data⟩ := S
  refine data.hasBoundary ?_
  simpa only [← fills, Multiset.map_map, Function.comp_def, darts_vertex, List.ofFn_get] using!
    P.contractsTo.toIsCombinatorialMap

variable (name) in

structure IsPatchFamily {T : Type} (part : T → Finset (𝒮.clusterLabelled N g).Site)
    (shown : T → Multiset (Dart (Λ ⊕ A) × D × EndLabels N g)) : Prop where
  injective : part.Injective
  isPatch (q) : IsPatch ((part q).1.map (vertex name))
  hasBoundary (q) : HasBoundary flipLetter (lettersOf _ (part q).1) (shown q)
  mem_range (P : Patch g name) (δ) (S : PatchConfiguration P δ) : S.1 ∈ Set.range part

section
variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown) (q : T)
include parts

theorem IsPatchFamily.pairsUp : PairsUp (lettersOf _ (part q).1) (shown q) :=
  (parts.hasBoundary q).excess_eq flipLetter_flipLetter

theorem IsPatchFamily.nonempty : (part q).Nonempty :=
  card_pos.1 ((parts.isPatch q).card_pos.trans_eq (Multiset.card_map ..))

theorem IsPatchFamily.card_pos [Fintype Λ] (maps : 𝒮.FormsMaps γ) {L : Finset T} {y}
    (paired : PairsUp (L.1.bind shown) (legLetters y)) (hq : q ∈ L) : 0 < (shown q).card := by
  refine Multiset.card_pos.2 fun portless => (parts.nonempty q).ne_empty (val_eq_zero.1 ?_)
  have union : IsConfiguration _ y (L.1.bind (part · |>.1)) :=
    (pairsUp_bind parts.pairsUp L).trans paired
  exact maps.labelled.eq_zero_of_pairsUp_zero union (Multiset.le_bind _ hq)
    (by simpa only [portless] using parts.pairsUp q)

end

variable (g name) in

theorem isPatchFamily_patchConfiguration [Fintype Λ] [Fintype A] [Fintype D] :
    let 𝒯 := ofShapes (D × EndLabels N g) fun P : Patch g name => P.ports
    IsPatchFamily name (fun q : Σ r : 𝒯.Site, PatchConfiguration r.1 r.2 => q.2.val)
      (𝒯.lettersAt ·.1) where
  injective := by
    rintro ⟨⟨P, δ⟩, S, hS⟩ ⟨⟨P', δ'⟩, S', vertices, η, inside, outside⟩ (rfl : S = S')
    obtain rfl : P = P' := Patch.ext (val_injective (hS.1.symm.trans vertices))
    obtain rfl : δ = δ' := funext fun i => by
      obtain ⟨u, hu, mem⟩ : ∃ u ∈ S, (P.ports.get i, δ i) ∈ u.letters.1 :=
        Multiset.mem_bind.1 <| Multiset.mem_of_le (PatchConfiguration.hasBoundary ⟨S, hS⟩).le
          (Multiset.mem_map_of_mem _ (mem_univ_val i))
      exact (inside u hu _ mem).trans (outside i)
    rfl
  isPatch := fun ⟨⟨P, _⟩, _, vertices, _⟩ => (congrArg IsPatch vertices).mpr P.isPatch
  hasBoundary q := by simpa only [portLetters, Fin.univ_val_map] using! q.2.hasBoundary
  mem_range P δ S := ⟨⟨⟨P, δ⟩, S⟩, rfl⟩

section Graph
variable [Fintype Λ] [Nonempty N] {K : Finset 𝒮.Site} [Nonempty K]
  (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)

local notation "M" => fun v : K => darts 𝒮 v
local notation "τ" => vertexOf M
local notation "lab" => clusterLabel (2 ^ g) (192 * g) M fun v => name v
local notation "c" => cluster (2 ^ g) M (fun v => name v) (192 * g)

noncomputable def labelledBy (ℓ : K → VertexLabel N g) : K ↪ (𝒮.clusterLabelled N g).Site :=
  labelling deg (vecTail ∘ ℓ) fun a b => ℓ (τ (.inr a, b))

local notation "ι" => labelledBy deg lab

variable (g name) in

noncomputable abbrev lastCluster (v : K) : Finset (𝒮.clusterLabelled N g).Site :=
  (univ.filter (c · = c v)).map ι

variable (maps : 𝒮.FormsMaps γ) (hK : 𝒮.IsConfiguration x K.1)
include maps hK

omit [Nonempty K] in

theorem FormsMaps.hasBoundary :
    HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false)) :=
  K.1.attach_map_val' 𝒮.darts ▸ .of_excess_eq Dart.flip_flip (maps.nodup_dartsOf hK)
    hK.excess_dartsOf (by simp [Dart.flip])

theorem isPatch_labelledBy_iff {ℓ : K → VertexLabel N g} (start : ∀ v, ℓ v 0 = name v)
    {S : Finset K} {v} (hv : v ∈ S) : IsPatch (S.1.map (vertex name ∘ labelledBy deg ℓ)) ↔
      ObeysClusterRulesOn (2 ^ g) M ℓ S := by
  have map := maps.hasBoundary hK
  let m := vertex name ∘ labelledBy deg ℓ
  let inner (v) := {d ∈ innerDarts M | τ d = v}.1
  have own (v) : (m v).1 = ℓ v := (congrArg (vecCons · _) (start v).symm).trans (cons_head_tail _)
  have distinct (v) : (Multiset.ofList (M v)).Nodup :=
    (Multiset.nodup_bind.1 map.nodup).1 _ (Multiset.mem_map_of_mem _ (mem_univ v))
  have darts (v) : inner v = (Multiset.ofList (M v)).filter (·.1.isRight) :=
    ((nodup _).ext ((distinct v).filter _)).2 fun d => by
      simp [mem_innerDarts_iff map]
  have ends (v) : (m v).dartLabels = (inner v).map fun d => (ℓ (τ d), ℓ (τ d.flip)) := by
    rw [darts]
    refine (dartLabels_vertex_labelling name deg _ _ v).trans (Multiset.map_congr rfl ?_)
    rintro ⟨_ | a, b⟩ hd
    · simp at hd
    · rfl
  have nonempty : 0 < (S.1.map m).card := by simpa [card_pos] using ⟨v, hv⟩
  have valid : ∀ u ∈ S.1.map m, ∀ q ∈ u.dartLabels, q.1 = u.1 := by
    simp only [Multiset.forall_mem_map_iff, ends, own]
    exact fun v _ d hd => congrArg ℓ (mem_filter.1 hd).2
  have labels : (S.1.map m).map Prod.fst = S.1.map ℓ := by
    simp only [Multiset.map_map, ← own, Function.comp]
  have sorted : S.1.bind inner = {d ∈ innerDarts M | τ d ∈ S}.1 :=
    congrArg val (disjiUnion_filter_eq (innerDarts M) S τ)
  have seen : (S.1.map m).bind (·.dartLabels) = dartLabels M ℓ S := by
    simp only [Multiset.bind_map, ends, ← Multiset.map_bind, sorted, dartLabels]
    congr!
  rw [isPatch_iff, and_iff_right nonempty, and_iff_right valid, labels, seen]

variable (names : Function.Injective fun v : K => name v)
include names

theorem isPatch_iff_eq_cluster {S v} (sub : S ⊆ univ.map ι) (hv : ι v ∈ S) :
    IsPatch (S.1.map (vertex name)) ↔ S = lastCluster g name deg v := by
  obtain ⟨S, -, rfl⟩ := subset_map_iff.1 sub
  have own : v ∈ S := by simpa using hv
  rw [map_inj, map_val, Multiset.map_map, isPatch_labelledBy_iff deg maps hK (fun _ => rfl) own,
    obeysClusterRules_clusterLabel_iff (maps.hasBoundary hK).nodup names own]
  simp [Finset.ext_iff]

variable (g) in

theorem exists_patch (v : K) :
    ∃ P : Patch g name, (lastCluster g name deg v).1.map (vertex name) = P.vertices.1 := by
  let m := vertex name ∘ ι
  have injective : m.Injective := fun u u' eq => names congr(($eq).1 0)
  let P := (univ.filter (c · = c v)).map ⟨m, injective⟩
  have contracts : ∃ o, ContractsTo (P.1.map (·.darts)) o := by
    simpa [P, m, darts_vertex, darts_labelled] using!
      (hasConnectedClusters_cluster names).exists_contractsTo (maps.hasBoundary hK).nodup (c v)
  have vertices : (lastCluster g name deg v).1.map (vertex name) = P.1 := Multiset.map_map ..
  have patch : IsPatch P.1 := vertices ▸ (isPatch_iff_eq_cluster deg maps hK names
    (map_subset_map.2 (subset_univ _)) (v := v) (by simp)).2 rfl
  have small := calc 4 * #P
    _ ≤ clusterMass (2 ^ g) M c (c v) := le_add_right (by rw [card_map])
    _ ≤ massBound g := clusterMass_le names (by simp [VertexModel.darts, deg]) ..
  exact ⟨⟨P, patch, small, contracts, _, vertices⟩, vertices⟩

variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown)
include parts

theorem labelling_eq_labelledBy_clusterLabel {y w}
    (covered : IsCoveredBy part (univ.map (labelling deg y w))) : labelling deg y w = ι := by
  have map := maps.hasBoundary hK
  have cover (v) : ∃ S : Finset K, v ∈ S ∧ IsPatch (S.1.map (vertex name ∘ labelling deg y w)) := by
    obtain ⟨q, sub, mem⟩ := covered _ (mem_map_of_mem _ (mem_univ v))
    obtain ⟨S, -, eq : part q = S.map (labelling deg y w)⟩ := subset_map_iff.1 sub
    exact ⟨S, by simpa [eq] using mem, by simpa [eq] using parts.isPatch q⟩
  let ℓ (v : K) : VertexLabel N g := vecCons (name v) (y v)
  have records (v a b) (dart : (.inr a, b) ∈ M v) : w a b = ℓ v := by
    obtain ⟨S, mem, passes⟩ := cover v
    have valid : ∀ p ∈ (vertex name (labelling deg y w v)).dartLabels, p.1 = ℓ v :=
      passes.valid _ (Multiset.mem_map_of_mem _ mem)
    rw [dartLabels_vertex_labelling, Multiset.forall_mem_map_iff] at valid
    exact valid (.inr a, b) (Multiset.mem_filter.2 ⟨dart, rfl⟩)
  have ends : labelling deg y w = labelledBy deg ℓ := labelling_congr deg y fun v a b dart => by
    obtain ⟨near, far⟩ := mem_innerDarts.1 ((mem_innerDarts_iff map).2 ⟨dart, rfl⟩).1
    ext1 b'
    obtain rfl | rfl := Bool.eq_or_eq_not b' b
    exacts [records _ _ _ near, records _ _ _ far]
  rw [ends] at cover ⊢
  have labels : ℓ = lab := eq_clusterLabel map.nodup names (fun _ => rfl) fun v => by
    obtain ⟨S, mem, passes⟩ := cover v
    exact ⟨S, mem, (isPatch_labelledBy_iff deg maps hK (fun _ => rfl) mem).1 passes⟩
  rw [labels]

theorem isPartitionedBy_clusterLabel [Nonempty Λ] : IsPartitionedBy part (univ.map ι) := by
  refine forall_mem_map.2 fun v _ => ?_
  obtain ⟨P, vertices⟩ := exists_patch g deg maps hK names v
  have paired : IsConfiguration _ (labelledLegs x) (univ.map ι).1 := hK.map_labelling deg ..
  obtain ⟨η, inside, -⟩ := paired.exists_edge_data (maps.labelled.nodup_dartsOf paired)
  let S := lastCluster g name deg v
  have fits : HasEdgeData _ P.ports.get (fun i => η (P.ports.get i).1) S.1 :=
    ⟨η, fun u hu => inside u (map_subset_map.2 (subset_univ _) hu), fun _ => rfl⟩
  obtain ⟨q, eq⟩ : S ∈ Set.range part := parts.mem_range P _ ⟨S, vertices, fits⟩
  refine ⟨q, by simp [eq, S], fun q' ⟨sub, mem⟩ => parts.injective ?_⟩
  rw [eq, (isPatch_iff_eq_cluster deg maps hK names sub mem).1 (parts.isPatch q')]

theorem mem_legs_or_cluster_ne {q z} (sub : part q ⊆ univ.map ι) (hz : z ∈ shown q) :
    (∃ i, (.inl i, false) = z.1) ∨ z.1 ∈ innerDarts M ∧ c (τ z.1) ≠ c (τ z.1.flip) := by
  obtain ⟨⟨_, hv, near⟩, alone⟩ : (∃ u ∈ part q, z ∈ u.letters.1) ∧
      ∀ u ∈ part q, flipLetter z ∉ u.letters.1 := by
    simpa [(parts.hasBoundary q).mem_out] using hz
  obtain ⟨v, -, rfl⟩ := mem_map.1 (sub hv)
  have paired : IsConfiguration _ (labelledLegs x) (univ.map ι).1 := hK.map_labelling deg ..
  obtain ⟨u, far⟩ | leg :
      (∃ u, flipLetter z ∈ (ι u).letters.1) ∨ z ∈ legLetters (labelledLegs x) := by
    simpa [-Subtype.exists, -univ_eq_attach] using mem_or_mem_of_excess_eq flipLetter_flipLetter
      paired (Multiset.mem_bind.2 ⟨ι v, sub hv, near⟩)
  case inr => exact .inl ((Multiset.mem_map.1 leg).imp fun _ h => congrArg Prod.fst h.2)
  have here : z.1 ∈ 𝒮.darts v := darts_labelled (ι v) ▸ List.mem_map_of_mem near
  have there : z.1.flip ∈ 𝒮.darts u := darts_labelled (ι u) ▸ List.mem_map_of_mem far
  have whole : part q = lastCluster g name deg v :=
    (isPatch_iff_eq_cluster deg maps hK names sub hv).1 (parts.isPatch q)
  have apart : c v ≠ c u := fun same => alone (ι u) (by simp [whole, same]) far
  have once := (maps.hasBoundary hK).nodup
  rw [mem_innerDarts, vertexOf_eq once here, vertexOf_eq once there]
  exact .inr ⟨⟨here, there⟩, apart⟩

theorem mul_sum_card_ports_le [Nonempty Λ] [Fintype T] : 2 ^ g * ∑ q with part q ⊆ univ.map ι,
    (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  let L : Finset T := {q | part q ⊆ univ.map ι}
  have among : L.1.bind shown ≤ lettersOf _ (univ.map ι).1 := by
    rw [← bind_filter_subset (isPartitionedBy_clusterLabel deg maps hK names parts), lettersOf,
      Multiset.bind_assoc]
    exact sum_le_sum fun q _ => (parts.hasBoundary q).le
  let darts := (L.1.bind shown).map Prod.fst
  have distinct : darts.Nodup := Multiset.nodup_of_le (Multiset.map_le_map among) <| by
    rw [map_fst_lettersOf]
    exact maps.labelled.nodup_dartsOf (hK.map_labelling deg ..)
  let legs : Multiset (Dart (Λ ⊕ A)) := univ.1.map (.inl ·, false)
  let cut := {d ∈ innerDarts M | c (τ d) ≠ c (τ d.flip)}
  have le : darts ≤ legs + cut.1 := by
    refine (Multiset.le_iff_subset distinct).2 (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
    obtain ⟨q, hq, port⟩ := Multiset.mem_bind.1 hz
    simpa [legs, cut] using mem_legs_or_cluster_ne deg maps hK names parts (mem_filter.1 hq).2 port
  have few : 2 ^ g * #cut ≤ 8 * #K + γ * massBound g := by
    obtain ⟨out, hγ⟩ := maps.isMap hK
    rw [← K.1.attach_map_val' 𝒮.darts] at hγ
    rw [← Fintype.card_coe K]
    exact card_cut_le names (by simp [VertexModel.darts, deg]) hγ rfl
  calc _ = 2 ^ g * darts.card := by simp [darts, L]
    _ ≤ 2 ^ g * (legs + cut.1).card := by grw [le]
    _ = 2 ^ g * (card Λ + #cut) := by simp [legs]
    _ ≤ _ := by linear_combination few

end Graph

theorem exists_bijOn_patches [Fintype Λ] [Nonempty Λ] [Nonempty N]
    (maps : 𝒮.FormsMaps γ) (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)
    (named : 𝒮.darts.FactorsThrough name) (x) {T : Type}
    {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
    (parts : IsPatchFamily name part shown) {R : Type} [AddCommMonoid R] (τ : 𝒮.Site → R) :
    let 𝒦 := {K : Finset _ | 𝒮.IsConfiguration x K.1}
    ∃ patches, Set.BijOn patches 𝒦
        {L : Finset T | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} ∧
      ∀ K ∈ 𝒦, ∑ q ∈ patches K, ∑ u ∈ part q, τ u.site = ∑ s ∈ K, τ s ∧
        2 ^ g * ∑ q ∈ patches K, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  intro 𝒦
  have := Fintype.ofInjective part parts.injective
  have divided (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ (y : K → _) (w : _),
      let J := univ.map (labelling deg y w)
      (∀ y' w', IsCoveredBy part (univ.map (labelling deg y' w')) →
        labelling deg y' w' = labelling deg y w) ∧ IsPartitionedBy part J ∧
      2 ^ g * ∑ q with part q ⊆ J, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
    have : Nonempty K :=
      (hK.exists_mem_lettersAt_leg (Classical.arbitrary Λ)).elim fun s h => ⟨s, h.1⟩
    have names : Function.Injective fun v : K => name v := fun u v same => by
      obtain ⟨d, mem⟩ := List.exists_mem_of_ne_nil _ (maps.ne_nil u)
      exact eq_of_nodup_dartsOf (maps.hasBoundary hK).nodup u v d mem (by rwa [← named same])
    exact ⟨_, _, fun _ _ => labelling_eq_labelledBy_clusterLabel deg maps hK names parts,
      isPartitionedBy_clusterLabel deg maps hK names parts,
      mul_sum_card_ports_le deg maps hK names parts⟩
  choose! y w unique once few using divided
  let lift (K) := univ.map (labelling deg (y K) (w K))
  let 𝒥 := {J : Finset _ | IsConfiguration _ (labelledLegs x) J.1 ∧ IsCoveredBy part J}
  have labelled : Set.BijOn lift 𝒦 𝒥 :=
    maps.bijOn_labelling deg (fun K hK u hu => (once K hK u hu).exists) unique
  have grouped : Set.BijOn (fun J => univ.filter (part · ⊆ J)) 𝒥
      {L | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} :=
    maps.labelled.bijOn_parts parts.pairsUp parts.nonempty (labelled.forall.2 once)
  refine ⟨fun K => {q | part q ⊆ lift K}, grouped.comp labelled, fun K hK => ⟨?_, few K hK⟩⟩
  rw [sum_eq_multiset_sum K, ← map_site_labelling deg (y K) (w K), ← bind_filter_subset (once K hK)]
  simp [Multiset.map_bind, Multiset.sum_bind, lift]

variable {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} {name : 𝒮.Site → N}

theorem formsDiscs_ports (discs : FormsDiscs 𝒮.darts) :
    FormsDiscs fun P : Patch g name => P.ports := by
  choose S fills using Patch.filled (g := g) (name := name)
  let sites (P) : Multiset 𝒮.Site := (S P).map site
  have nonempty (P) : 0 < (sites P).card := by simpa [sites, ← fills] using P.isPatch.card_pos
  have same (P) : (sites P).map 𝒮.darts = P.vertices.1.map (·.darts) := by
    simp [sites, ← fills, darts_vertex, darts_labelled]
  exact discs.contract (fun P => Multiset.card_pos.1 (nonempty P)) fun P => same P ▸ P.contractsTo

end VertexModel

open Weight VertexModel LabelledSite

variable {e t c : ℕ} (𝒟 : DiscModel e t c)

abbrev DiscModel.VertexName :=
  ShortList (Dart (Fin (e + 1) ⊕ 𝒟.Name)) × Icc (-(2 ^ t : ℕ) : Exponent (c + 2)) (2 ^ t : ℕ)

noncomputable instance : LinearOrder 𝒟.VertexName := WellOrderingRel.isWellOrder.linearOrder

def DiscModel.vertexName (s : 𝒟.vertexModel.Site) : 𝒟.VertexName :=
  (⟨𝒟.vertexModel.darts s, by simp [darts, 𝒟.length_le]⟩,
    ⟨_, Exponent.mem_Icc.2 (𝒟.abs_le s)⟩)

variable (g) (h : ℕ)

noncomputable abbrev DiscModel.patchValue (x : Bits (e + 1)) : Weight (c + 3) :=
  (ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g)
      fun P : Patch g 𝒟.vertexName => P.ports).partitionFunction
    (fun ⟨P, δ⟩ => (card (PatchConfiguration P δ) : ℤ) •
      portTerm (h * P.ports.length) (∑ v ∈ P.vertices, (v.1 0).2))
    (labelledLegs (constantString ∘ x))

theorem DiscModel.exists_patchValue_eq (x : Bits (e + 1)) : ∃ cut : Finset 𝒟.vertexModel.Site → ℕ,
    (∀ K ∈ 𝒟.configurations x, 2 ^ g * cut K ≤ 8 * #K + 2 ^ g * (e + 1)) ∧
      𝒟.patchValue g h x =
        ∑ K ∈ 𝒟.configurations x, portTerm (h * cut K) (∑ s ∈ K, 𝒟.exponent s) := by
  let name := 𝒟.vertexName
  let 𝒯 := ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g) fun P : Patch g name => P.ports
  let 𝒬 : VertexModel _ _ :=
    { Site := Σ r : 𝒯.Site, PatchConfiguration r.1 r.2, lettersAt q := 𝒯.lettersAt q.1 }
  let ports (r : 𝒯.Site) := r.1.ports.length
  let data : _ → Bits (t ^ 4 + 1) := constantString ∘ x
  have named : 𝒟.vertexModel.darts.FactorsThrough name := fun _ _ same => congr($same.1)
  obtain ⟨patches, bij, facts⟩ := exists_bijOn_patches 𝒟.formsDiscs.formsMaps 𝒟.length_le named
    data (isPatchFamily_patchConfiguration g name) 𝒟.exponent
  choose exponents few using fun K (hK : K ∈ 𝒟.configurations x) => facts K (mem_filter.1 hK).2
  refine ⟨fun K => ∑ q ∈ patches K, ports q.1, by simpa [ports] using few, ?_⟩
  let entry (q : 𝒬.Site) := portTerm (h * ports q.1) (∑ u ∈ q.2.val, 𝒟.exponent u.site)
  have entry_eq (r s) : entry ⟨r, s⟩ = portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    rw [sum_eq_multiset_sum r.1.vertices, ← s.prop.1, Multiset.map_map]
    rfl
  have fibre (r) : ∑ q with q.1 = r, entry q = (card (PatchConfiguration r.1 r.2) : ℤ) •
      portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    simp [𝒬, sum_filter, Fintype.sum_sigma (ι := 𝒯.Site), entry_eq]
    exact (Finset.sum_eq_single r (fun b _ hb => ite_eq_right hb) (by simp)).trans (ite_eq_left rfl)
  have maps : 𝒯.FormsMaps 0 := (formsDiscs_ports 𝒟.formsDiscs).ofShapes.formsMaps
  calc _ = 𝒬.partitionFunction entry (labelledLegs data) := .symm <|
        maps.partitionFunction_eq_of_sum_fibre Sigma.fst Function.injective_id (fun _ => rfl)
          (legs := fun _ => rfl) (letters := by simp [𝒬]) fun _ _ r _ => fibre r
    _ = ∑ K ∈ 𝒟.configurations x, ∏ q ∈ patches K, entry q :=
        .symm (bij.sum_filter_eq fun _ _ => rfl)
    _ = _ := sum_congr rfl fun K hK => by rw [prod_portTerm, ← mul_sum, exponents K hK]

end PlaneNet
