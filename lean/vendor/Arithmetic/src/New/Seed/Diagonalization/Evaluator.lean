module

public import New.Seed.Diagonalization.Listing

@[expose] public section

open Finset Function Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {k ρ c a v ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ}

variable (k ρ c) in

abbrev TileRecord := Node k × TileRow k ρ k c

theorem HasEvaluatorSizes.size_tileRecord_le [HasCode (Fin (σ 40))]
    (sizes : HasEvaluatorSizes k k a σ cap) : size (TileRecord k (σ 40) c) ≤ σ 19 := by
  obtain ⟨⟨hk, -, hc⟩, leg, -⟩ := sizes
  level

abbrev recordLetter (r : TileRecord k ρ c) :
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := ((.inr r, false), fun _ => false)

abbrev tileLetter : PeriodicLetter k ρ k →
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := .map (.map .inl id) id

theorem isChain_lex_iff {N R I : Type} [LinearOrder N] {_ : LinearOrder I}
    {M : Set ((N × R) × I)} : IsChain (Prod.Lex ((· < ·) on Prod.fst) (· < ·)) M ↔
      ∀ u ∈ M, ∀ v ∈ M, u.1.1 = v.1.1 → u.1 = v.1 := by
  simp only [IsChain, Set.Pairwise, Prod.lex_def]
  grind

variable [HasCode (Fin ρ)]

noncomputable def universal : OrderedVertexModel k c (TileRow k ρ k c)
    (TileRecord k ρ c × Option (Node k)) (PeriodicEdge k ρ ⊕ TileRecord k ρ c) (Bits (k + 1)) where
  Precedes := Prod.Lex ((· < ·) on Prod.fst) (codeOrder _).lt
  isStrictOrder := {}
  letters := fun ((τ, row), place) =>
    place.elim {recordLetter (τ, row)} fun j => .map tileLetter (row.lettersAt j).val
  boundary := fun (τ, row) =>
    (portLetters (fun i => (.inl (τ, i), false)) fun i _ => paddedCode ρ (τ, row) i).map tileLetter
      + {recordLetter (τ, row)}
  exponent := fun ((_, _, entry), place) => place.elim 0 fun _ => entry

theorem isEasy_universal [HasCode (Fin (σ 40))] (sizes : HasEvaluatorSizes k k a σ cap) :
    (universal (k := k) (ρ := σ 40) (c := c)).IsEasy a ℓ σ := by
  have record_le : size (TileRecord k (σ 40) c) ≤ σ 19 := sizes.size_tileRecord_le
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  have leg_le : size (Fin (σ 40)) ≤ σ 0 := sizes.leg
  have lt_a : σ 40 < a := sizes.items.1
  have room : 5 ≤ a := lt_a.le.trans' (by level)
  have index : size (Option (Node k)) ≤ σ 1 := by level
  unfold universal TileRow.lettersAt portLetters
  exact
    { precedes := by
        simp only [Prod.lex_def, onFun]
        first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) index]
      letters := by first_order
      boundary := by first_order
      exponent := by first_order
      size_letter_le := by level
      size_site_le := le_mul_of_one_le_of_le (by omega) (by level) }

variable {α : PeriodicVertexModel k ρ k c}

theorem head_mem {m} (paired : universal.IsPaired α m) (τ) : ((τ, α τ), none) ∈ m := by
  let given := ∑ j, universal.boundary (j, α j)
  have present : recordLetter (τ, α τ) ∈ given := by simp [given, universal, Multiset.mem_sum]
  have absent : flipLetter (recordLetter (τ, α τ)) ∉ given := by
    simp [given, universal, Dart.flip, Multiset.mem_sum]
  have shown : recordLetter (τ, α τ) ∈ m.bind universal.letters :=
    (mem_or_mem_of_excess_eq flipLetter_flipLetter paired.symm present).resolve_left absent
  simpa [universal, Option.exists] using shown

variable (α) in

@[simps] def universalSite : Node k ⊕ α.Site ↪ TileRecord k ρ c × Option (Node k) where
  toFun := Sum.elim (fun τ => ((τ, α τ), none)) fun ⟨j, τ⟩ => ((τ, α τ), j)
  inj' := by rintro (_ | _) (_ | _) <;> simp +contextual [Subtype.ext_iff, Sigma.ext_iff]

def universalSites (K : Finset α.Site) := (univ.disjSum K).map (universalSite α)

theorem isPaired_universalSites_iff {K} :
    universal.IsPaired α (universalSites K).1 ↔ α.IsConfiguration α K := by
  let records := ∑ j, ({recordLetter (j, α j)} : Multiset _)
  let own : Multiset (PeriodicLetter k ρ k) := α.vertexModel.lettersOf K.1
  let legs : Multiset (PeriodicLetter k ρ k) := legLetters (constantString ∘ inputBits α)
  have inner : (universalSites K).1.bind universal.letters = records + own.map tileLetter := by
    rw [Multiset.map_bind]
    exact (sum_map ..).trans (sum_disjSum ..)
  have boundary : ∑ j, universal.boundary (j, α j) = legs.map tileLetter + records := by
    rw [show legs = _ from portLetters_prod .., Multiset.map_finsetSum]
    exact sum_add_distrib
  have injective : (tileLetter (k := k) (ρ := ρ) (c := c)).Injective :=
    (Sum.inl_injective.prodMap Function.injective_id).prodMap Function.injective_id
  rw [OrderedVertexModel.IsPaired, PairsUp, inner, boundary, add_comm records, map_add, map_add,
    add_left_inj]
  exact excess_map_eq_iff (m := own) (o := legs) (fun _ => rfl) injective

theorem bijOn_universalSites :
    Set.BijOn (universalSites (α := α)) {K | α.IsConfiguration α K}
      {M | universal.IsConfiguration α M} := by
  let e := universalSite α
  have chain : IsChain universal.Precedes (.range e) :=
    isChain_lex_iff.2 (by simp +contextual [e, Set.forall_mem_range, -Set.mem_range])
  have placed {r : TileRecord k ρ c} {j} : universal.IsSite (r, some j) ↔ r.2.1.val ≠ [] := by
    simp [universal, OrderedVertexModel.degree, ShortList.map, List.length_pos_iff]
  have valid : ∀ t, universal.IsSite (e t) := Sum.rec (fun _ => one_pos) fun s => placed.2 s.2.2
  refine ⟨fun K hK => ?maps, fun K _ K' _ eq => (disjSum_inj.1 (map_injective e eq)).2,
    fun M hM => ?onto⟩
  case maps =>
    exact
      { chain := chain.mono (coe_map_subset_range ..)
        valid := forall_mem_map.2 fun t _ => valid t
        paired := isPaired_universalSites_iff.2 hK }
  have inside : M ⊆ univ.map e := by
    rintro ⟨⟨τ, row⟩, i⟩ mem
    obtain ⟨⟩ : (τ, α τ) = (τ, row) :=
      isChain_lex_iff.1 hM.chain _ (head_mem hM.paired τ) _ mem rfl
    obtain _ | j := i
    · exact mem_map_of_mem e (mem_univ (.inl τ))
    · exact mem_map_of_mem e (mem_univ (.inr ⟨j, τ, placed.1 (hM.valid _ mem)⟩))
  obtain ⟨L, -, rfl⟩ := subset_map_iff.1 inside
  have heads : L.toLeft = univ := eq_univ_of_forall fun τ =>
    mem_toLeft.2 ((mem_map' e).1 (head_mem hM.paired τ))
  rw [← L.toLeft_disjSum_toRight, heads] at hM ⊢
  exact ⟨_, isPaired_universalSites_iff.1 hM.paired, rfl⟩

theorem universal_imitates (surface : α.IsSurface cap v) (fits : v * 4 < a) :
    universal.Imitates a cap α α := by
  refine ⟨_, bijOn_universalSites, fun K _ => ⟨?exponents, fun counts => ?few⟩⟩
  case exponents => simp [universalSites, universal]
  calc ∑ u ∈ universalSites K, universal.degree u
    _ = 2 ^ k + ∑ s ∈ K, (α s.2).1.val.length := by
        simp [universalSites, universal, OrderedVertexModel.degree, ShortList.map]
    _ ≤ 2 ^ k + #K * 4 := by gcongr; exact sum_le_card_nsmul K _ 4 fun _ _ => ShortList.length_le _
    _ ≤ 2 ^ k * a := by grw [surface.capped K counts, ← Nat.add_one_le_of_lt fits]; lia

theorem exists_isLocalValue_add_quarter [HasCode (Fin (σ 40))]
    (sizes : HasEvaluatorSizes k k a σ cap) (fits : v * 4 < a) :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ α : PeriodicVertexModel k (σ 40) k c, α.IsSurface cap v →
      Φ α = α.valueModOne cap α + (1 / 4 : ℝ) := by
  obtain ⟨Φ, isLocal, value⟩ := (isEasy_universal (ℓ := ℓ) sizes).exists_isLocalValue sizes
  exact ⟨Φ, isLocal, fun α surface => value α α (universal_imitates surface fits)⟩

end PlaneNet
