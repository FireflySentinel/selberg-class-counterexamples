module

public import New.Seed.VertexReduction.Patches
public import New.Seed.Diagonalization.Listing

@[expose] public section

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {α : Type} {g k ρ n c v ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ}

abbrev CodedSite (k ρ n g : ℕ) := VertexLabel (Node k × Node n) g ×
  ShortList (Dart (PeriodicEdge k ρ) × Bits (n + 1) × EndLabels (Node k × Node n) g)

def CodedSite.vertex (u : CodedSite k ρ n g) :
    LabelledVertex (Node k × Fin ρ) (Node k × Node k) (Node k × Node n) g :=
  u.map id (.map (.map id Prod.snd))

abbrev PatchTable (k ρ n g : ℕ) := ShortList (CodedSite k ρ n g) (massBound g)

def lettersOf (F : PatchTable k ρ n g) := (Multiset.ofList F.1).bind (Multiset.ofList ·.2.val)

noncomputable def portsOf (F : PatchTable k ρ n g) :=
  (lettersOf F).filter (flipLetter · ∉ lettersOf F)

noncomputable local instance : LinearOrder (Node k × Node n) := codeOrder _

namespace PeriodicVertexModel
open VertexModel LabelledSite
variable [HasCode (Fin ρ)] (𝒬 : PeriodicVertexModel k ρ n c)

def name : 𝒬.Site ↪ Node k × Node n :=
  ⟨fun s => (s.1, s.2), fun ⟨_, _⟩ ⟨_, _⟩ => by simp +contextual [Subtype.ext_iff]⟩

variable (g) in

def encode : (𝒬.vertexModel.clusterLabelled (Node k × Node n) g).Site ↪ CodedSite k ρ n g :=
  ⟨fun u => (Matrix.vecCons (𝒬.name u.site) u.siteLabel, u.letters), fun _ _ eq =>
    LabelledSite.ext (𝒬.name.injective congr($eq.1 0)) congr(Matrix.vecTail $eq.1) congr($eq.2)⟩

omit [HasCode (Fin ρ)] in

theorem mem_range_encode {u : CodedSite k ρ n g} : u ∈ Set.range (𝒬.encode g) ↔
    (𝒬 (u.1 0).2).1.val ≠ [] ∧ (𝒬 (u.1 0).2).lettersAt (u.1 0).1 = u.2.map (.map id Prod.fst) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.site.2.prop, Subtype.ext v.lettersAt_eq⟩
  ·
    rintro ⟨used, shows⟩
    let v : (𝒬.vertexModel.clusterLabelled (Node k × Node n) g).Site :=
      { site := ⟨(u.1 0).1, (u.1 0).2, used⟩
        siteLabel := Matrix.vecTail u.1
        letters := u.2
        lettersAt_eq := congrArg Subtype.val shows }
    exact ⟨v, Prod.ext (Matrix.cons_head_tail u.1) rfl⟩

variable (g) in

@[mk_iff] structure IsPatchTable (F : PatchTable k ρ n g) : Prop where
  sorted : F.1.Pairwise (codeOrder _).lt
  coded : ∀ u ∈ F.1, u ∈ Set.range (𝒬.encode g)
  isPatch : IsPatch ((Multiset.ofList F.1).map (·.vertex))
  nodup : (lettersOf F).Nodup

variable (g)

theorem exists_isPatchFamily : ∃ part : Subtype (𝒬.IsPatchTable g) → Finset _,
    (∀ F, F.1.1 = (part F).1.map (𝒬.encode g)) ∧
      IsPatchFamily (𝒮 := 𝒬.vertexModel) 𝒬.name part (portsOf ·.1) := by
  let := codeOrder (CodedSite k ρ n g)
  have sites (F : Subtype (𝒬.IsPatchTable g)) : ∃ S : Finset _, F.1.1 = S.1.map (𝒬.encode g) := by
    have coded : ⟨F.1.1, F.2.sorted.nodup⟩ ⊆ univ.map (𝒬.encode g) :=
      fun u hu => by simpa using F.2.coded u hu
    obtain ⟨S, -, eq⟩ := subset_map_iff.1 coded
    exact ⟨S, congrArg val eq⟩
  choose part entries using sites
  have vertices {F : PatchTable k ρ n g} {S : Finset _} (lists : F.1 = S.1.map (𝒬.encode g)) :
      (Multiset.ofList F.1).map (·.vertex) = S.1.map (vertex 𝒬.name) := by
    rw [lists, Multiset.map_map]
    rfl
  have letters {F : PatchTable k ρ n g} {S : Finset _} (lists : F.1 = S.1.map (𝒬.encode g)) :
      lettersOf F = VertexModel.lettersOf _ S.1 := by
    rw [lettersOf, lists, Multiset.bind_map]
    rfl
  refine ⟨part, entries, fun F F' eq => ?injective, fun F => ?isPatch, fun F => ?hasBoundary,
    fun P δ S => ?mem_range⟩
  case injective =>
    have perm : F.1.1.Perm F'.1.1 := by rw [← Multiset.coe_eq_coe, entries, entries, eq]
    exact Subtype.ext (Subtype.ext (perm.eq_of_pairwise' F.2.sorted F'.2.sorted))
  case isPatch => exact vertices (entries F) ▸ F.2.isPatch
  case hasBoundary =>
    have ports : HasBoundary flipLetter (lettersOf F.1) (portsOf F.1) := ⟨F.2.nodup, by congr!⟩
    rwa [letters (entries F)] at ports
  have nodup : (VertexModel.lettersOf _ S.val.1).Nodup := S.hasBoundary.nodup
  obtain ⟨S, fills : S.1.map (vertex 𝒬.name) = P.vertices.1, _⟩ := S
  have few : #S ≤ massBound g :=
    calc #S = #P.vertices := by simpa using congrArg Multiset.card fills
      _ ≤ massBound g := P.card_le
  let F : PatchTable k ρ n g := ⟨(S.map (𝒬.encode g)).sort (codeOrder _).le, by simpa⟩
  have lists : F.1 = S.1.map (𝒬.encode g) := sort_eq ..
  have test : 𝒬.IsPatchTable g F :=
    { sorted := (sortedLT_sort _).pairwise
      coded := by simp [F]
      isPatch := by simpa only [vertices lists, fills] using P.isPatch
      nodup := by rwa [letters lists] }
  have same : (part ⟨F, test⟩).1.map (𝒬.encode g) = S.1.map (𝒬.encode g) :=
    (entries _).symm.trans lists
  exact ⟨⟨F, test⟩, val_injective (Multiset.map_injective (𝒬.encode g).injective same)⟩

variable [HasCode α]

variable (α) in

noncomputable def patchModel : OrderedVertexModel k c α (PatchTable k ρ n g) (PeriodicEdge k ρ)
    (Bits (n + 1) × EndLabels (Node k × Node n) g) where
  Precedes := (codeOrder _).lt
  letters F := (portsOf F).filter fun _ => 𝒬.IsPatchTable g F
  boundary y := portLetters (fun i => (.inl (y.1, i), false))
    fun i => (fun _ => paddedCode ρ y i, Classical.arbitrary _)
  exponent F := ((Multiset.ofList F.1).map fun u => (𝒬 (u.1 0).2).2).sum

theorem patchModel_imitates {a : ℕ} (surface : 𝒬.IsSurface cap v)
    (room : 8 * v + 2 ^ g * ρ + ρ * massBound g ≤ 2 ^ g * a)
    (x : Node k → α) : (𝒬.patchModel α g).Imitates a cap 𝒬 x := by
  let 𝓘 := 𝒬.patchModel α g
  let 𝒦 := {K | 𝒬.IsConfiguration x K}
  let Table := Subtype (𝒬.IsPatchTable g)
  let ports (F : Table) := portsOf F.1
  let bits : Node k × Fin ρ → Bits (n + 1) := constantString ∘ inputBits x
  obtain ⟨part, entries, parts⟩ := 𝒬.exists_isPatchFamily g
  let paired := {L : Finset Table | PairsUp (L.1.bind ports) (legLetters (labelledLegs bits))}
  let τ (s : 𝒬.Site) := (𝒬 s.2).2
  obtain ⟨patches, divides, few⟩ : ∃ patches, Set.BijOn patches 𝒦 paired ∧ ∀ K ∈ 𝒦,
      ∑ F ∈ patches K, ∑ u ∈ part F, τ u.site = ∑ s ∈ K, τ s ∧
      2 ^ g * ∑ F ∈ patches K, (ports F).card ≤
        8 * #K + 2 ^ g * card (Node k × Fin ρ) + 2 ^ k * ρ * massBound g :=
    exists_bijOn_patches surface.formsMaps (fun _ => ShortList.length_le _)
      (𝒬.name.injective.factorsThrough _) bits parts τ
  have legs : legLetters (labelledLegs bits) = ∑ j, 𝓘.boundary (j, x j) := portLetters_prod ..
  let table := Function.Embedding.subtype (𝒬.IsPatchTable g)
  have shown (F : Table) : 𝓘.letters (table F) = ports F := Multiset.filter_eq_self.2 fun _ _ => F.2
  have passes (F) (site : 𝓘.IsSite F) : 𝒬.IsPatchTable g F :=
    by_contra fun fails => by simp [𝓘, patchModel, OrderedVertexModel.degree, fails] at site
  have same (L) : 𝓘.IsPaired x (L.map table).1 ↔ L ∈ paired := by
    rw [OrderedVertexModel.IsPaired, map_val, Multiset.bind_map, ← legs, funext shown]
    rfl
  have tables : Set.BijOn (map table) paired {M | 𝓘.IsConfiguration x M} := by
    refine ⟨fun L hL => ?_, (map_injective _).injOn, fun M hM => ?_⟩
    ·
      have pos (F) : F ∈ L → 0 < (ports F).card := parts.card_pos F surface.formsMaps hL
      exact
        { chain := isChain_of_trichotomous (r := (codeOrder _).lt) _
          valid := forall_mem_map.2 (by simpa only [← shown] using pos)
          paired := (same L).2 hL }
    ·
      obtain ⟨L, rfl⟩ : ∃ L, map table L = M :=
        ⟨_, subtype_map_of_mem fun F hF => passes F (hM.valid F hF)⟩
      exact ⟨L, (same L).1 hM.paired, rfl⟩
  refine ⟨_ ∘ patches, tables.comp divides, fun K hK => ⟨?sums, fun counts => ?ports⟩⟩
  case sums =>
    calc _ = ∑ F ∈ patches K, ∑ u ∈ part F, τ u.site := by
          simp [patchModel, table, entries, -Multiset.map_coe]
          rfl
      _ = ∑ s ∈ K, τ s := (few K hK).1
  have bound : 2 ^ g * ∑ F ∈ patches K, (ports F).card ≤ 2 ^ g * (2 ^ k * a) := by
    grw [(few K hK).2, surface.capped K counts, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    linear_combination 2 ^ k * room
  calc ∑ F ∈ (patches K).map table, (𝓘.letters F).card
    _ = ∑ F ∈ patches K, (ports F).card := by
        simp only [sum_map, shown]
        rfl
    _ ≤ 2 ^ k * a := le_of_mul_le_mul_left bound g.two_pow_pos

end PeriodicVertexModel

section
variable {γ N : Type} [HasCode γ] [HasCode N] {t : ℕ}

@[fun_prop] theorem hasCircuitOfLevel_obeysClusterRules [LinearOrder N] {G s : ℕ}
    {Λ : γ → Multiset (ClusterLabel N s)} {Q} (hΛ : IsListed ℓ σ t (σ t) Λ)
    (hQ : IsListed ℓ σ t (σ t) Q) (less : HasCircuitOfLevel ℓ σ t fun z : N × N => z.1 < z.2)
    (hN : size N ≤ σ t) (hs : s ≤ σ t) (hG : G ≤ σ t) :
    HasCircuitOfLevel ℓ σ (t + 300) fun x => ObeysClusterRules G (Λ x) (Q x) := by
  obtain ⟨_, _, _, _, vertices, rfl⟩ := hΛ
  obtain ⟨_, _, _, _, darts, rfl⟩ := hQ
  have far (Λ Q) (s : Fin s) (x m : N) (join : MayJoin G Λ Q s x m) :
      ∃ q ∈ Q, q.2 s.castSucc = m :=
    join.1.imp fun _ hq => ⟨Multiset.mem_of_mem_filter hq.1, hq.2⟩
  have next (Λ Q) (s : Fin s) (x n : N) : IsNextName s (MayJoin G Λ Q s x) x n ↔
      (n = x ∨ MayJoin G Λ Q s x n) ∧ ¬Precedes s n x ∧
        ∀ q ∈ Q, MayJoin G Λ Q s x (q.2 s.castSucc) → ¬Precedes s n (q.2 s.castSucc) := by
    grind [isNextName_iff]
  simp only [obeysClusterRules_iff, next, MayJoin, Precedes, ← Multiset.card_nsmul,
    ← Multiset.card_add, ← not_le (α := ℕ)]
  first_order [vertices, darts, less]

theorem apply_eq_ite {X : Type} (c : Bool → X) (b) : c b = if b then c true else c false := by
  cases b <;> rfl

end

theorem two_pow_le_massBound (g : ℕ) : 2 ^ g ≤ massBound g :=
  le_mul_of_le_of_one_le (by omega) (by bound)

private theorem PeriodicVertexModel.hasCircuitOfLevel_isPatchTable [HasCode (Fin (σ 40))]
    (𝒬 : PeriodicVertexModel k (σ 40) n c)
    (rows : HasCircuitOfLevel n σ 20 (𝒬 ·))
    (hk : k ≤ σ 0) (hn : n ≤ σ 0)
    (leg : size (Fin (σ 40)) ≤ σ 0) (lines : massBound g ≤ σ 52)
    (stages : 192 * g ≤ σ 20)
    (name : size (Node k × Node n) ≤ σ 26)
    (site : size (CodedSite k (σ 40) n g) ≤ σ 36) :
    HasCircuitOfLevel n σ 550 fun F => 𝒬.IsPatchTable g F := by
  have gain : 2 ^ g ≤ σ 52 := (two_pow_le_massBound g).trans lines
  have vertex : HasCircuitOfLevel n σ 100 (CodedSite.vertex : CodedSite k (σ 40) n g → _) := by
    unfold CodedSite.vertex
    first_order
  have coded : HasCircuitOfLevel n σ 400 (· ∈ Set.range (𝒬.encode g)) := by
    simp only [𝒬.mem_range_encode (g := g), TileRow.lettersAt]
    first_order [rows]
  have nodup_iff {L : Type} (m : Multiset L) : m.Nodup ↔ ∀ e ∈ m, m.count e ≤ 1 := by
    grind [Multiset.nodup_iff_count_le_one, Multiset.count_eq_zero]
  simp only [isPatchTable_iff, ShortList.pairwise_iff, ← Multiset.mem_coe, isPatch_iff, nodup_iff,
    ← Nat.not_le, lettersOf, LabelledVertex.dartLabels, ← Sum.isSome_getRight?_iff_isRight,
    apply_eq_ite _ (Prod.snd _)]
  first_order [coded, vertex, HasCircuitOfLevel.codeOrder_lt (ℓ := n) name,
    HasCircuitOfLevel.codeOrder_lt (ℓ := n) site]

theorem PeriodicVertexModel.isEasy_patchModel [HasCode (Fin (σ 40))] [HasCode α]
    (𝒬 : PeriodicVertexModel k (σ 40) n c)
    (sizes : HasEvaluatorSizes k n (σ 52) σ cap) (mass_le : massBound g * 4 ≤ σ 52) :
    (𝒬.patchModel α g).IsEasy (σ 52) n σ := by
  obtain ⟨⟨hk : k ≤ σ 0, hn : n ≤ σ 0, hc : c ≤ σ 0⟩,
    leg : size (Fin (σ 40)) ≤ σ 0, -, -,
    nodes : σ 70 ≤ 2 ^ k⟩ := sizes
  have rows : HasCircuitOfLevel n σ 20 (𝒬 ·) := .table _ (by simp)
  have lines : massBound g ≤ σ 52 := by omega
  have gain : 2 ^ g ≤ σ 52 := (two_pow_le_massBound g).trans lines
  have g_le : g ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ g ≤ σ 52 := gain
      _ ≤ σ 70 := by level
      _ ≤ 2 ^ k := nodes
  have stages : 192 * g ≤ σ 20 :=
    calc 192 * g ≤ 12 * 16 * k := by omega
      _ ≤ σ 20 := by level
  have name : size (Node k × Node n) ≤ σ 26 := by level
  have site : size (CodedSite k (σ 40) n g) ≤ σ 36 := by level
  have table : size (PatchTable k (σ 40) n g) ≤ σ 52 * σ 39 := by
    rw [size_shortList]
    exact Nat.mul_le_mul lines (by level)
  have test := 𝒬.hasCircuitOfLevel_isPatchTable rows hk hn leg lines stages name site
  unfold patchModel portsOf lettersOf portLetters
  exact
    { precedes := .mono (.codeOrder_lt (s := 53) (table.trans (by level))) (by omega)
      letters := by first_order [test]
      boundary := by first_order
      exponent := by first_order [rows]
      size_letter_le := by level
      size_site_le := table }

theorem exists_massBound_le : ∃ g : ℕ, σ 47 < 2 ^ g ∧ massBound g * 4 ≤ σ 52 := by
  obtain ⟨g, lt_gain, gain_le : 2 ^ g ≤ σ 48⟩ := σ.exists_lt_two_pow_le 47
  have growth : 49 ^ (192 * g) ≤ σ 49 :=
    calc _ ≤ (2 ^ 6) ^ (192 * g) := by gcongr; omega
      _ = (2 ^ g) ^ 1152 := by rw [← pow_mul, ← pow_mul, show 6 * (192 * g) = g * 1152 by omega]
      _ ≤ _ := σ.pow_le_size_succ_of_le_dim gain_le
        (GrowthScale.le_dim_of_le_two_pow (k := 11) (by omega) (by omega))
  refine ⟨g, lt_gain, ?_⟩
  unfold massBound
  level

theorem PeriodicVertexModel.isLocalValue [HasCode (Fin (σ 40))] [HasCode α]
    (sizes : HasEvaluatorSizes k n (σ 52) σ cap) (v_le : v ≤ σ 52 * σ 45)
    {𝒬 : PeriodicVertexModel k (σ 40) n c} (surface : 𝒬.IsSurface cap v) :
    IsLocalValue n σ (σ 52 * σ 40) fun x : Node k → α => 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  obtain ⟨g, gain, mass_le⟩ : ∃ g : ℕ, σ 47 < 2 ^ g ∧ massBound g * 4 ≤ σ 52 := exists_massBound_le
  have easy := 𝒬.isEasy_patchModel (α := α) sizes mass_le
  obtain ⟨Φ, isLocal, value⟩ := easy.exists_isLocalValue sizes
  have room :=
    calc 8 * v + 2 ^ g * σ 40 + σ 40 * massBound g
      _ ≤ (8 * σ 45 + 2 * σ 40) * σ 52 := by
          grw [v_le, two_pow_le_massBound g, show massBound g ≤ σ 52 by omega]
          exact le_of_eq (by ring)
      _ ≤ 2 ^ g * σ 52 := Nat.mul_le_mul_right _ (gain.le.trans' (by level))
  convert isLocal with x
  exact (value 𝒬 x (𝒬.patchModel_imitates g surface room x)).symm

end PlaneNet
