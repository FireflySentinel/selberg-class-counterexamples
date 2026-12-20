module

public import New.Seed.Diagonalization.Defs
public import New.Seed.VertexModels.Gluing
public import New.Seed.VertexReduction.PatchReplacement
public import New.Seed.Uncrossing.Grid

@[expose] public section

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

open Weight

variable {k ρ e w : ℕ} {A : Type} [HasCode A]

theorem succ_eq_of_equiv_nodeBit (ε : Fin (e + 1) ≃ NodeBit ρ w) : e + 1 = ρ + ρ * w * 2 := by
  simpa using Fintype.card_congr ε

theorem exists_ribbons (hρ : 0 < ρ) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ w) (legs : List _), (ε 0).isLeft ∧
      ∀ (δ : _ → Node k) (wire : _ → Node k),
        GenusLE (univ.1.map fun j => .ofFn (nodeDart δ wire j ∘ ε)) (legs.map (.inl ·, false))
          (2 ^ k * ρ) := by
  obtain ⟨ρ, rfl⟩ := Nat.exists_eq_add_one.2 hρ
  let bits : List (Fin (ρ + 1)) := 0 :: .ofFn .succ
  let word : _ × Bool → List (NodeBit (ρ + 1) w) := fun (c, s) =>
    (if s then (List.finRange w).reverse else .finRange w).map fun l => .inr ((c, l), s)
  let order := bits.map .inl ++ univ.toList.flatMap word
  have length_eq : card (Fin order.length) = card (NodeBit (ρ + 1) w) := by
    simp [order, word, bits, apply_ite List.length]
    ring
  have mem_order (a) : a ∈ order := by
    rcases a with ⟨_ | _, _⟩ | ⟨_, _ | _⟩ <;> simp [order, word, bits, Prod.ext_iff]
  have enumerates : order.get.Bijective := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun a => List.get_of_mem (mem_order a), length_eq⟩
  refine ⟨_, .ofBijective _ enumerates, univ.toList.flatMap fun j => bits.map (j, ·), rfl,
    fun δ wire G _ f odd => ?_⟩
  let g (j) := ((List.ofFn (nodeDart δ wire j ∘ order.get)).map f).prod
  let own (j) := ((bits.map .inl).map (f ∘ nodeDart δ wire j)).prod
  let h (j p) := ((word p).map (f ∘ nodeDart δ wire j)).prod
  have g_eq (j) : g j = own j * (univ.toList.map (h j)).prod := by
    simp only [g, ← List.map_ofFn (g := nodeDart δ wire j), List.ofFn_get]
    simp [order, own, h, List.flatMap_def, List.prod_flatten, Function.comp_def]
  have at_node (j) : conjClass (own j) ≤ conjClass (g j) * ∏ p, conjClass (h j p)⁻¹ := by
    grw [eq_mul_inv_of_mul_eq (g_eq j).symm, conjClass_mul_le, List.prod_inv_reverse,
      conjClass_prod_le (.reverse _)]
    simp
  have inverse (j c) : (h j (c, true))⁻¹ = h (j + δ c) (c, false) := by
    simp [h, word, nodeDart, Function.comp_def, List.prod_reverse_noncomm, ← odd.eq, Dart.flip]
  have received (c) : ∏ j, conjClass (h j (c, true))⁻¹ = ∏ j, conjClass (h j (c, false)) :=
    Fintype.prod_equiv (.addRight (δ c)) _ _ fun j => congrArg _ (inverse j c)
  rw [Multiset.map_map]
  calc _ = conjClass (univ.toList.map own).prod := by
        simp [own, nodeDart, List.flatMap_def, List.prod_flatten, Function.comp_def]
    _ ≤ ∏ j, conjClass (own j) := by simpa using conjClass_prod_le (univ.toList.map own)
    _ ≤ (∏ j, conjClass (g j)) *
          ∏ c, ∏ j, conjClass (h j (c, false)) * conjClass (h j (c, false))⁻¹ := by
        grw [at_node, prod_mul_distrib, prod_comm]
        simp only [Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, received, le_rfl]
    _ ≤ (∏ j, conjClass (g j)) * commutators G ^ (2 ^ k * (ρ + 1)) := by
        grw [conjClass_mul_conjClass_inv_le]
        simp [pow_mul]

theorem exists_periodicVertexModel {n c : ℕ} {T : Type} [Fintype T] (few : card T ≤ 2 ^ n)
    (row : T → TileRow k ρ n c) (ne : ∀ u, (row u).1.val ≠ []) :
    ∃ (𝒬 : PeriodicVertexModel k ρ n c) (tile : 𝒬.Tile ≃ T), ∀ τ : 𝒬.Tile, 𝒬 τ = row (tile τ) := by
  obtain ⟨key⟩ : Nonempty (T ↪ Node n) := Function.Embedding.nonempty_of_card_le (by simpa)
  let 𝒬 : PeriodicVertexModel k ρ n c := Function.extend key row fun _ => (⟨[], by simp⟩, 0)
  have written (u) : 𝒬 (key u) = row u := key.injective.extend_apply ..
  have numbered (τ) : (𝒬 τ).1.val ≠ [] ↔ τ ∈ Set.range key := by
    refine ⟨fun used => by_contra fun absent => ?_, fun ⟨u, eq⟩ => by simp [← eq, written, ne]⟩
    simp [𝒬, Function.extend_apply' _ _ _ absent] at used
  exact ⟨𝒬, (Equiv.subtypeEquivRight numbered).trans (Equiv.ofInjective _ key.injective).symm,
    by simp [← written, Equiv.apply_ofInjective_symm]⟩

open Classical VertexModel DiscModel in

theorem exists_isSurface_of_discModel {t c v : ℕ} (hρ : 0 < ρ) (cap : Fin c → ℕ) (pos : 0 < t)
    (ht : t ^ 4 ≤ k) :
    ∃ (e : ℕ) (ε : Fin (e + 1) ≃ NodeBit ρ w), ∀ δ (𝒟 : DiscModel e t c),
      ∃ 𝒬 : PeriodicVertexModel k ρ (t ^ 4) (c + 1), 𝒬.IsSurface (caps t (2 ^ k * v) cap) v ∧
        ∀ x : Node k → A, 𝒬.valueModOne (caps t (2 ^ k * v) cap) x =
          ∑ u with AgreesOnWires δ (inputBits x) u, 𝒟.valueModOne cap (2 ^ k * v) (u · ∘ ε) := by
  obtain ⟨e, ε, _, input, genus⟩ := exists_ribbons (k := k) (w := w) hρ
  refine ⟨e, ε, fun δ 𝒟 => ?_⟩
  have short : t ≤ k := (Nat.le_self_pow four_ne_zero t).trans ht
  have few : ρ * w + card 𝒟.Name ≤ 2 ^ k := by
    grw [← short, ← 𝒟.card_edge, succ_eq_of_equiv_nodeBit ε]
    omega
  obtain ⟨number⟩ : Nonempty (Fin ρ × Fin w ⊕ 𝒟.Name ↪ Node k) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  have moved (j d) :
      (glue δ ε number 0 d).map (PeriodicEdge.translate j) id = glue δ ε number j d := by
    obtain ⟨i | a, b⟩ := d
    · cases input : ε i <;> simp [glue, graft, nodeDart, input, add_comm]
    · simp [glue, graft]
  let row (u : {s : 𝒟.vertexModel.Site // HasLegDataIn constantString s}) :
      TileRow k ρ (t ^ 4) (c + 1) :=
    (⟨(glued δ ε number 𝒟.vertexModel).lettersAt ⟨0, u.1⟩, by simp [𝒟.length_le]⟩,
      (𝒟.exponent u).code k)
  obtain ⟨𝒬, tile, tile_eq : ∀ τ : 𝒬.Tile, 𝒬 τ = row (tile τ)⟩ := exists_periodicVertexModel
    (by grw [Fintype.card_subtype_le, 𝒟.card_site, Nat.div_le_self]) row
    fun u => by simpa [row, darts] using 𝒟.formsDiscs.ne_nil u
  let 𝒯 : VertexModel _ _ := { Site := 𝒬.Tile, lettersAt τ := 𝒟.vertexModel.lettersAt (tile τ) }
  have discs : FormsDiscs 𝒯.darts := 𝒟.formsDiscs.comp (tile ·) fun _ => rfl
  let entry (τ) := 𝒟.table (tile τ)
  have kept (u) : 𝒯.partitionFunction entry (constantString ∘ u) = 𝒟.value u := by
    have maps : 𝒟.vertexModel.FormsMaps 0 := 𝒟.formsDiscs.formsMaps
    refine maps.partitionFunction_eq_of_injective (tile ·) (f := id) Function.injective_id
      (fun _ => rfl) (fun _ => rfl) (by simp [𝒯]) (Subtype.val_injective.comp tile.injective)
      (fun _ => rfl) fun K hK s hs _ => ?_
    have bits : HasLegDataIn constantString s :=
      fun i a mem => ⟨u i, (maps.eq_of_mem_lettersAt_leg hK hs mem).symm⟩
    exact ⟨tile.symm ⟨s, bits⟩, by simp⟩
  have model_eq : 𝒬.vertexModel = glued δ ε number 𝒯 := by
    refine congrArg (VertexModel.mk _) (funext fun s => ?_)
    simp [tile_eq, row, 𝒯, moved, ShortList.map]
  have read_eq (cap K) : 𝒬.weight cap K = read cap (∏ s ∈ K, entry s.2) := by
    have card_le : #K ≤ 2 ^ (2 * k) := by
      grw [card_le_univ, Fintype.card_sigma, Fintype.card_subtype_le, Fintype.card_fin, ht]
      simp [two_mul, pow_add]
    simp only [PeriodicVertexModel.weight, tile_eq]
    exact (read_prod_eq card_le fun s i => by grw [𝒟.abs_le, short]).symm
  set κ := caps t (2 ^ k * v) cap
  have surface : 𝒬.IsSurface κ v :=
    { formsMaps := model_eq ▸ formsMaps_glued input discs (genus ..)
      capped K counts := by
        rw [read_eq, prod_term, read_dyadic] at counts
        exact 𝒟.card_le_of_le_caps pos (ite_ne_right_iff.1 counts).1 }
  refine ⟨𝒬, surface, fun x => ?_⟩
  let Z := 𝒬.vertexModel.partitionFunction (entry ·.2) (constantString ∘ inputBits x)
  have independent : Z = ∑ u with AgreesOnWires δ (inputBits x) u,
      ∏ j, 𝒯.partitionFunction entry (constantString ∘ u j ∘ ε) := by
    convert! partitionFunction_glued (number := number) input discs (tile · |>.prop) entry
  calc 𝒬.valueModOne κ x
    _ = read κ Z := by
        unfold Z
        rw [partitionFunction, map_sum]
        exact sum_congr rfl fun K _ => read_eq κ K
    _ = read κ (∑ u with AgreesOnWires δ (inputBits x) u, ∏ j, 𝒟.value (u j ∘ ε)) := by
        simp only [independent, kept]
    _ = ∑ u with AgreesOnWires δ (inputBits x) u, read κ (∏ j, 𝒟.value (u j ∘ ε)) := map_sum ..

open Classical in

theorem exists_discModel_eq_sum {T : Type} [HasCode T] {n s t : ℕ} {σ : GrowthScale}
    {shown : T → Bits (e + 1)} {p : T → Prop} {a : T → Fin (2 ^ n)}
    (shows : ∀ i, HasCircuitOfLevel (t ^ 4) σ s (shown · i))
    (finds : HasCircuitOfLevel (t ^ 4) σ s fun r => (p r, a r))
    (legs : e + 1 ≤ σ s) (short : size T ≤ σ s) (small : 2 ^ n ≤ σ s)
    (m_le : σ (s + 40) ≤ 2 ^ t) :
    ∃ 𝒟 : DiscModel e (16 * t) 0, ∀ {I V : ℕ}, I ≤ V → ∀ u : Fin I → _,
      𝒟.valueModOne ![] (σ (s + 40) * V) u = (∑ r : Fin I → T with
        ∀ j, shown (r j) = u j ∧ p (r j), ∏ j, ((-2) ^ (a (r j)).1)⁻¹ : ℝ) := by
  have ht : 8 ≤ t := (Nat.pow_le_pow_iff_right one_lt_two).1 (m_le.trans' (by level))
  have digits : n ≤ σ s := n.lt_two_pow_self.le.trans small
  have tests (i) : HasCircuitOfLevel (t ^ 4) σ (s + 30) fun r => (shown r, p r ∧ a r = i) := by
    first_order [HasCircuitOfLevel.pi shows (by simpa), finds.fst, finds.snd]
  let m := σ (s + 39)
  let G (i) (x : Fin (e + 1) → Bits (t ^ 4 + 8)) : ℤ :=
    #{r | constantString ∘ shown r = x ∧ p r ∧ a r = i}
  have fills (i) : IsPlanarCount m (e + 1) (G i) := by
    convert! (isPlanarCount_of_hasCircuitOfLevel e.succ_pos (tests i)).mono (k := m)
      (by grw [sq]; level)
  let χ := (16 * t) ^ 4 * σ (s + 40)
  let τ (i : Fin (2 ^ n)) : Exponent 2 := ![i, χ]
  let F (x) := ∑ i, G i x • term (τ i)
  have paid : 2 * (16 * t) ^ 4 * m ≤ χ := by
    grw [mul_comm 2, mul_assoc, show 2 * m ≤ σ (s + 40) by level]
  have larger (i : Fin (2 ^ n)) : i ≤ χ :=
    i.2.le.trans (le_mul_of_one_le_of_le (by bound) (by level))
  let Y := 2 ^ (15 * t)
  have χ_le : χ ≤ Y := by log_bound
  have bounded (i : Fin (2 ^ n)) : ∀ j, |τ i j| ≤ Y := by
    simp [τ, (larger i).trans χ_le, χ_le]
  have wide : t ≤ t ^ 4 := Nat.le_self_pow four_ne_zero t
  have data : card (Bits (t ^ 4 + 8)) ≤ 2 ^ (3 * t ^ 4) := by
    rw [Fintype.card_pi_const, Fintype.card_bool]
    log_bound
  have vertices : m ≤ 2 ^ t := m_le.trans' (by level)
  have edges : e + 1 ≤ 2 ^ t := m_le.trans' (by level)
  have terms : card (Fin (2 ^ n)) ≤ 2 ^ (120 * t ^ 4) := by
    grw [Fintype.card_fin, show 2 ^ n ≤ σ (s + 40) by level]
    log_bound
  have draws {ℓ} (degree : e + 1 = ℓ) :
      IsSumOfPlanarTerms (2 * (16 * t) ^ 4) (120 * t ^ 4) (2 ^ t) Y (F <| · ∘ .cast degree) := by
    subst degree
    refine ⟨Fin (2 ^ n), inferInstance, G, τ, terms, fun i => ?_, fun _ => rfl⟩
    exact ⟨m, vertices, fills i, Int.ofNat_le.2 (le_add_left paid), bounded i⟩
  obtain ⟨𝒟, value_eq⟩ := formsDiscs_legDarts.exists_discModel ht data (F := (F <| ·.2 ∘ _))
    (fun _ => draws List.length_ofFn.symm) Nat.one_le_two_pow edges constantString
  have total (u) : 𝒟.value u = ∑ r with shown r = u ∧ p r, term (τ (a r)) :=
    calc 𝒟.value u = F (constantString ∘ u) := (value_eq _).trans (partitionFunction_legDarts ..)
      _ = ∑ i, ∑ r ∈ {r | shown r = u ∧ p r} with a r = i, term (τ i) := by
          simp [F, G, constantString.injective.comp_left.eq_iff, filter_filter, and_assoc]
      _ = ∑ r with shown r = u ∧ p r, term (τ (a r)) := sum_fiberwise' ..
  refine ⟨𝒟, fun {I V} few u => ?_⟩
  have within : I * χ ≤ (16 * t) ^ 4 * (σ (s + 40) * V) := by grw [few, mul_comm, mul_assoc]
  simp only [DiscModel.valueModOne, total, prod_univ_sum, map_sum, QuotientAddGroup.mk_sum]
  exact sum_congr (by ext; simp) fun r _ => read_prod_term (fun j => larger (a (r j))) within

open Classical in

theorem exists_eq_sum_valueModOne {t₀ V : ℕ} {σ : GrowthScale} {Φ : (Node k → A) → UnitAddCircle}
    (hΦ : IsLocalValue (t₀ ^ 4) σ w Φ) (hw : w ≤ σ 70) (top : σ 1100 ≤ 2 ^ t₀)
    (hV : 2 ^ k ≤ V) (short : size (Node k × A) ≤ σ 40) (ε : Fin (e + 1) ≃ NodeBit (σ 40) w) :
    ∃ (δ : _) (𝒟 : DiscModel e (16 * t₀) 0), ∀ α, Φ α =
      ∑ u with AgreesOnWires δ (inputBits α) u, 𝒟.valueModOne ![] (σ 1100 * V) (u · ∘ ε) := by
  obtain ⟨Ω, _, n, _, _, coded, small, decided, Φ_eq⟩ := hΦ
  obtain ⟨C⟩ := decided.exists_channels
  have ⟨hk, hA⟩ : k ≤ σ 40 ∧ size A ≤ σ 40 := by grind [size_prod, size_fin_two_pow (n := k)]
  let shown (t : C.State) : NodeBit (σ 40) w → Bool
    | .inl i => paddedCode _ ((C.own t).map id Prod.fst) i
    | .inr ((c, l), b) => C.word c b t l
  have legs : e + 1 ≤ σ 1060 := (succ_eq_of_equiv_nodeBit ε).trans_le (by level)
  have bit : ∀ b, HasCircuitOfLevel (t₀ ^ 4) σ 1060 (shown · b)
    | .inl i => by first_order [C.owns]
    | .inr ((c, l), b) => by first_order [C.words c b]
  obtain ⟨𝒟, value_eq⟩ := exists_discModel_eq_sum (shown := (shown · ∘ ε)) (bit <| ε ·)
    (C.outs.mono (by omega)) legs (C.size_le.trans (by level)) (by level) top
  refine ⟨C.δ, 𝒟, fun α => ?_⟩
  let state (ω : Node k → Ω) := C.run (Function.prod α ω)
  have solves (ω) := (C.unique _ (state ω)).2 rfl
  have agrees (ω) : AgreesOnWires C.δ (inputBits α) fun j => shown (state ω j) := by
    constructor <;> simp [shown, inputBits, solves]
  let guess (t : Node k → C.State) (j) := (C.own (t j)).2.2
  have guess_state (ω) : guess (state ω) = ω := by simp [guess, solves]
  have state_guess (t) (agrees : AgreesOnWires C.δ (inputBits α) fun j => shown (t j)) :
      state (guess t) = t := by
    have input (j) : (C.own (t j)).map id Prod.fst = (j, α j) :=
      paddedCode_injective short (funext (agrees.own j))
    have received (j c) : C.word c true (t j) = C.word c false (t (j + C.δ c)) :=
      funext fun l => agrees.received j (c, l)
    exact .symm ((C.unique ..).1 ⟨by simpa [Prod.ext_iff, guess] using input, received⟩)
  let weight (t : Node k → C.State) : UnitAddCircle :=
    if ∀ j, (C.out (t j)).1 then (∏ j, ((-2) ^ (C.out (t j)).2.1)⁻¹ : ℝ) else 0
  calc Φ α
    _ = ∑ ω, weight (state ω) := by simp [Φ_eq, weight, state, C.out_run, ← sum_filter]
    _ = ∑ t with AgreesOnWires C.δ (inputBits α) fun j => shown (t j), weight t :=
        sum_nbij' state guess (by simp [agrees]) (by simp) (fun ω _ => guess_state ω)
          (by simpa using state_guess) fun _ _ => rfl
    _ = ∑ u with AgreesOnWires C.δ (inputBits α) u,
          ∑ t with (fun j => shown (t j)) = u, weight t := by
        simp [sum_fiberwise_eq_sum_filter]
    _ = _ := by
        simp [value_eq hV, weight, ← sum_filter, filter_filter, forall_and,
          ε.surjective.right_cancellable, funext_iff (α := Node k)]

theorem exists_isSurface_of_isLocalValue {t₀ t b : ℕ} {σ : GrowthScale}
    (shrinks : ReducesVertices (σ 1100) (16 * t₀) t) (top : σ 1100 ≤ 2 ^ t₀)
    (k_mem : k ∈ Set.Icc (t ^ 4) (σ 0)) (b_mem : b ∈ Set.Ioc (σ 40) (σ 60)) :
    ∃ c ≤ t, ∃ cap : Fin (c + 1) → ℕ, cap 0 ≤ 2 ^ k * σ 70 ∧
      ∀ {A : Type} [HasCode A] {Φ : (Node k → A) → UnitAddCircle},
        size (Node k × A) ≤ σ 40 → IsLocalValue (t₀ ^ 4) σ (b * σ 40) Φ →
        ∃ 𝒬 : PeriodicVertexModel k (σ 40) (t ^ 4) c,
          𝒬.IsSurface cap (b * σ 43) ∧
          ∀ α, ‖𝒬.valueModOne cap α - Φ α‖ ≤ 1 / 8 := by
  classical
  obtain ⟨lt_b, b_le⟩ := b_mem
  let V := 2 ^ k * (b * σ 43)
  obtain ⟨c, hc, cap, discs⟩ := shrinks V
  have halves : t ^ 4 * V ≤ 2 ^ k * σ 70 := by
    grw [mul_left_comm, k_mem.1.trans k_mem.2]
    exact Nat.mul_le_mul_left _ (by level)
  refine ⟨c + 1, hc, DiscModel.caps t V cap, halves, fun {A _ Φ} fits hΦ => ?_⟩
  obtain ⟨e, ε, glues⟩ :=
    exists_isSurface_of_discModel (w := b * σ 40) (A := A) (σ.one_le 40) cap hc.pos k_mem.1
  have legs : 4 * (e + 1) < b * σ 43 :=
    calc _ < b * (8 * σ 40 * σ 40 + 4) := by rw [succ_eq_of_equiv_nodeBit ε]; lia
      _ ≤ _ := Nat.mul_le_mul_left _ (by level)
  let E := 2 ^ k * (e + 1)
  have many : 4 * E < V := by simpa [E, V, mul_left_comm 4]
  have nodes : 2 ^ k ≤ E := Nat.le_mul_of_pos_right _ e.succ_pos
  obtain ⟨δ, 𝒟₀, Φ_eq⟩ := exists_eq_sum_valueModOne (V := V) hΦ (by level) top (by omega) fits ε
  obtain ⟨𝒟, near⟩ : ∃ 𝒟 : DiscModel e t c, ∀ x : Node k → Bits (e + 1),
      ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (σ 1100 * V) x‖ ≤ (2 ^ V)⁻¹ :=
    discs (2 ^ k) 𝒟₀ many
  obtain ⟨𝒬, surface, value_eq⟩ := glues δ 𝒟
  refine ⟨𝒬, surface, fun α => ?_⟩
  have room : E + 3 ≤ V := by grind [k.two_pow_pos]
  rw [value_eq, Φ_eq, ← sum_sub_distrib]
  calc _ ≤ 2 ^ E * (2 ^ V : ℝ)⁻¹ := by
        grw [norm_sum_le_of_le _ fun u _ => near _, sum_const, card_le_univ]
        simp [E, ← Fintype.card_congr ε, pow_mul']
    _ ≤ 2 ^ E * (2 ^ (E + 3))⁻¹ := by gcongr; exact one_le_two
    _ = 1 / 8 := by field

end PlaneNet
