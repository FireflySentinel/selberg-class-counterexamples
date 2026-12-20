module

public import New.Seed.VertexModels.Grouping
public import New.Seed.Uncrossing.PlanarContraction

@[expose] public section

open Finset Classical
open Fintype (card)

namespace PlaneNet

open VertexModel

variable {R A D H : Type} [CommRing R] [Fintype D] {q e : ℕ}

theorem partitionFunction_legDarts (t : _ → R) (x) :
    (ofShapes D fun _ : Unit => legDarts Empty (q + 1)).partitionFunction t x =
      t ⟨(), x ∘ .cast List.length_ofFn⟩ := by
  let 𝒯 := ofShapes D fun _ : Unit => legDarts Empty (q + 1)
  let r : 𝒯.Site := ⟨(), x ∘ .cast List.length_ofFn⟩
  have letters : 𝒯.lettersOf {r} = legLetters x := by
    rw [lettersOf, Multiset.singleton_bind, legLetters, portLetters, Fin.univ_val_map]
    refine congrArg _ (List.ext_getElem ?_ ?_) <;> simp [𝒯, r, legDarts, -List.ofFn_succ]
  have only (K : Finset _) : 𝒯.IsConfiguration x K.1 ↔ K = {r} := by
    refine ⟨fun hK => ?_, fun eq => by simp [eq, IsConfiguration, letters]⟩
    have same : ∀ s ∈ K, s = r := fun ⟨_, δ⟩ hs => congrArg (Sigma.mk ()) <| funext fun i =>
      formsDiscs_legDarts.ofShapes.formsMaps.eq_of_mem_lettersAt_leg hK hs
        (List.mem_ofFn.2 ⟨i, Prod.ext (List.get_ofFn ..) rfl⟩)
    obtain ⟨s, hs, -⟩ := hK.exists_mem_lettersAt_leg 0
    exact eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨s, hs⟩, same⟩
  show 𝒯.partitionFunction t x = t r
  simp [partitionFunction, only, filter_eq']

variable [Fintype H] {M : H → List (Dart (Fin (e + 1) ⊕ A))} {T : H → Type} [∀ h, Fintype (T h)]
  {Γ : ∀ c : Sigma T, PlaneGraph (M c.1).length}

local notation "𝒮" => ofShapes D (PlaneNet.substitute Γ)

section
variable {c : Sigma T} (y : Fin (M c.1).length ⊕ (Γ c).Edge → D)

def graphSite : (Γ c).Vertex ↪ Σ p, Fin (substitute Γ p).length → D where
  toFun v := ⟨⟨c, v⟩, fun i => y (((Γ c).darts v).get (i.cast (List.length_map _))).1⟩
  inj' _ _ eq := by simpa using congr($eq.1)

theorem lettersAt_graphSite (v) :
    (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map fun d => (placeDart Γ c d, y d.1) :=
  List.ext_getElem (by simp [graphSite, DFunLike.coe]) (by simp [graphSite, DFunLike.coe])

theorem ofFn_graphSite (v) : .ofFn (graphSite y v).2 = ((Γ c).darts v).map (y ·.1) := by
  simpa [Function.comp_def] using congr($(lettersAt_graphSite y v).map Prod.snd)

end

variable (D Γ) in

noncomputable abbrev wholeGraphs : VertexModel (Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) D where
  Site := Σ r : (ofShapes D M).Site, Σ ν, (Γ ⟨r.1, ν⟩).Edge → D
  lettersAt q := ((ofShapes D M).lettersAt q.1).map (.map oldDart id)

noncomputable abbrev graphSites : (wholeGraphs D Γ).Site → Finset (𝒮).Site :=
  fun ⟨⟨_, δ⟩, _, η⟩ => univ.map (graphSite (Sum.elim δ η))

theorem pairsUp_graphSites (q) :
    PairsUp ((𝒮).lettersOf (graphSites q).1) ((wholeGraphs D Γ).lettersAt q) := by
  obtain ⟨⟨h, δ⟩, ν, η⟩ := q
  let c : Sigma T := ⟨h, ν⟩
  let y := Sum.elim δ η
  let letter (d) := (placeDart Γ c d, y d.1)
  have flip_letter : Function.Semiconj letter Dart.flip flipLetter :=
    fun d => Prod.ext (semiconj_graft _ _ d) rfl
  have legs : (legDarts (Γ c).Edge (M c.1).length).map letter =
      (wholeGraphs D Γ).lettersAt ⟨⟨h, δ⟩, ν, η⟩ := by
    simp [legDarts, letter, y, c, graft, Function.comp_def, Prod.map, renameEdges, oldDart]
  have sites (v) : (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map letter :=
    lettersAt_graphSite y v
  have closes : excess Dart.flip (dartsOf (univ.1.map (Γ c).darts)) =
      excess Dart.flip (.ofList (legDarts ..)) := (Γ c).planar.excess_eq
  rw [dartsOf, Multiset.bind_map] at closes
  exact excess_bind_map_eq letter flip_letter (congrArg _ <| sites ·) (congrArg _ legs) closes

theorem isPartitionedBy_graphSites {x} (maps : (𝒮).FormsMaps 0) (K : Finset _)
    (hK : (𝒮).IsConfiguration x K.1) : IsPartitionedBy graphSites K := by
  rintro ⟨⟨c, v⟩, l⟩ hs
  obtain ⟨η, hη, -⟩ := hK.exists_edge_data (maps.nodup_dartsOf hK)
  let y (a) := η (placeDart Γ c (a, false)).1
  have data {w l} (hs : ⟨⟨c, w⟩, l⟩ ∈ K) : graphSite y w = ⟨⟨c, w⟩, l⟩ :=
    congrArg (Sigma.mk _) <| funext fun i => by
      have shown := hη _ hs _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      simpa [y] using! shown.symm
  obtain ⟨k, eq⟩ : ∃ k, K.1.map (·.1) = copies Γ k := exists_eq_copies <| by
    simpa only [Multiset.map_map, funext darts_ofShapes] using! hK.closesInside
  have whole (w) : graphSite y w ∈ K := by
    have occurs : ⟨c, w⟩ ∈ K.1.map (·.1) := by
      simpa [eq] using Multiset.mem_map_of_mem (·.1) hs
    obtain ⟨⟨p, l⟩, mem, rfl : p = ⟨c, w⟩⟩ := Multiset.mem_map.1 occurs
    exact data mem ▸ mem
  refine ⟨⟨⟨_, y ∘ .inl⟩, _, y ∘ .inr⟩, by simpa [subset_iff, whole] using ⟨v, data hs⟩, ?_⟩
  rintro ⟨⟨h, δ⟩, ν, ζ⟩ ⟨inside, mem⟩
  obtain ⟨_, -, ⟨⟩⟩ := mem_map.1 mem
  let c : Sigma T := ⟨h, ν⟩
  let y' := Sum.elim δ ζ
  suffices same : y' = y by simp [← same, y']
  ext a
  obtain ⟨w, hw⟩ := (Γ c).exists_mem a
  have shown : (placeDart Γ c (a, false), y' a) ∈ (𝒮).lettersAt (graphSite y' w) :=
    lettersAt_graphSite y' w ▸ List.mem_map_of_mem hw
  show y' a = η (placeDart Γ c (a, false)).1
  exact hη _ (inside (mem_map_of_mem _ (mem_univ w))) _ shown

theorem FormsDiscs.partitionFunction_substitute (discs : FormsDiscs M)
    (table : ∀ c, (Γ c).Vertex → List D → R) (x) :
    (𝒮).partitionFunction (fun s => table s.1.1 s.1.2 (.ofFn s.2)) x =
      (ofShapes D M).partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x := by
  let 𝒯 := ofShapes D M
  let 𝒬 := wholeGraphs D Γ
  let entry (s : (𝒮).Site) := table s.1.1 s.1.2 (.ofFn s.2)
  have maps : (𝒮).FormsMaps 0 :=
    ((discs.comp Sigma.fst fun _ => rfl).substitute Γ).ofShapes.formsMaps
  let product (q : 𝒬.Site) := ∏ s ∈ graphSites q, entry s
  have sum_eq (h δ) := calc ∑ q with q.1 = ⟨h, δ⟩, product q
    _ = ∑ ν, ∑ η, product ⟨⟨h, δ⟩, ν, η⟩ := by
      rw [sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single ⟨h, δ⟩] <;>
        simp +contextual [Fintype.sum_sigma]
    _ = ∑ ν, (Γ ⟨h, ν⟩).signature (table _) δ := by
      simp only [product, prod_map, entry, ofFn_graphSite]
      rfl
  calc (𝒮).partitionFunction entry x
    _ = 𝒬.partitionFunction product x :=
      maps.partitionFunction_eq_of_isPartitionedBy pairsUp_graphSites
        (fun _ => univ_nonempty.map) (isPartitionedBy_graphSites maps) entry
    _ = 𝒯.partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x :=
      discs.ofShapes.formsMaps.partitionFunction_eq_of_sum_fibre Sigma.fst (f := .map oldDart id)
        (injective_oldDart.prodMap Function.injective_id) (comm := fun _ => rfl)
        (legs := fun _ => rfl) (letters := fun _ => rfl) (entries := fun _ _ r _ => sum_eq r.1 r.2)

end PlaneNet
