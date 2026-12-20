module

public import New.Seed.VertexReduction.Defs
public import Lib.Circuit.Arithmetic
public import Lib.Circuit.Cost
public import Lib.Circuit.Local

@[expose] public section

open Finset Circuit

namespace PlaneNet

open scoped Fin.CommRing Fin.IntCast

variable {k ρ n c : ℕ} {cap : Fin (c + 1) → ℕ}

abbrev Residue (k : ℕ) := Fin (2 ^ (4 * k + 2))

abbrev TermCode (k c : ℕ) := Fin (c + 1) → Residue k

variable (k) in

def Exponent.code (τ : Exponent (c + 1)) : TermCode k c := fun v => τ v

variable (cap) in

noncomputable def TermCode.read (m : TermCode k c) : UnitAddCircle :=
  Weight.read cap (term fun v => (BitVec.ofFin (m v)).toInt)

theorem read_prod_eq {I : Type} {K : Finset I} (few : #K ≤ 2 ^ (2 * k)) {u : I → Exponent (c + 1)}
    (bounded : ∀ i v, |u i v| ≤ (2 ^ k : ℕ)) :
    Weight.read cap (∏ i ∈ K, term (u i)) = TermCode.read cap (∑ i ∈ K, (u i).code k) := by
  set T := ∑ i ∈ K, u i with hT
  have small (v) : |T v| ≤ (2 ^ (4 * k) : ℕ) := by
    grw [hT, Finset.sum_apply, abs_sum_le_sum_abs, bounded, sum_const, nsmul_eq_mul]
    norm_cast
    log_bound
  have cast (v) : (∑ i ∈ K, (u i).code k) v = T v := by simp [Exponent.code, hT]
  rw [prod_term, ← hT, TermCode.read]
  congr 2 with v
  rw [cast, BitVec.ofFin_intCast]
  exact .symm (BitVec.toInt_ofInt_eq_self (by omega) (by grind [small v]) (by grind [small v]))

abbrev PeriodicEdge (k ρ : ℕ) := Node k × Fin ρ ⊕ Node k × Node k

abbrev PeriodicLetter (k ρ n : ℕ) := Dart (PeriodicEdge k ρ) × Bits (n + 1)

abbrev PeriodicEdge.translate {k ρ : ℕ} (j : Node k) : PeriodicEdge k ρ → PeriodicEdge k ρ :=
  Sum.map (Prod.map (· + j) id) (Prod.map (· + j) id)

abbrev TileRow (k ρ n c : ℕ) := ShortList (PeriodicLetter k ρ n) × TermCode k c

abbrev PeriodicVertexModel (k ρ n c : ℕ) := Node n → TileRow k ρ n c

variable {α : Type} [HasCode α]

noncomputable def inputBits (x : Node k → α) (leg : Node k × Fin ρ) : Bool :=
  paddedCode ρ (leg.1, x leg.1) leg.2

abbrev TileRow.lettersAt (r : TileRow k ρ n c) (j : Node k) : ShortList (PeriodicLetter k ρ n) :=
  r.1.map (.map (.map (PeriodicEdge.translate j) id) id)

namespace PeriodicVertexModel
variable (𝒬 : PeriodicVertexModel k ρ n c)

abbrev Tile := {τ : Node n // (𝒬 τ).1.val ≠ []}

abbrev Site := Σ _ : Node k, 𝒬.Tile

noncomputable abbrev vertexModel : VertexModel (PeriodicEdge k ρ) (Bits (n + 1)) where
  Site := 𝒬.Site
  lettersAt s := (𝒬 s.2).lettersAt s.1

abbrev IsConfiguration (x : Node k → α) (K : Finset 𝒬.Site) : Prop :=
  𝒬.vertexModel.IsConfiguration (constantString ∘ inputBits x) K.1

variable (cap)

noncomputable abbrev weight (K : Finset 𝒬.Site) : UnitAddCircle :=
  TermCode.read cap (∑ s ∈ K, (𝒬 s.2).2)

open Classical in

noncomputable def valueModOne (x : Node k → α) : UnitAddCircle :=
  ∑ K with 𝒬.IsConfiguration x K, 𝒬.weight cap K

structure IsSurface (v : ℕ) : Prop where
  formsMaps : 𝒬.vertexModel.FormsMaps (2 ^ k * ρ)
  capped (K) : 𝒬.weight cap K ≠ 0 → #K ≤ 2 ^ k * v

end PeriodicVertexModel

open Classical in

def IsLocalValue (ℓ : ℕ) (σ : GrowthScale) (w : ℕ) (Φ : (Node k → α) → UnitAddCircle) : Prop :=
  ∃ (Ω : Type) (_ : HasCode Ω) (n : ℕ) (Accepts : (Node k → α × Ω) → Node k → Prop)
    (a : (Node k → α × Ω) → Node k → Fin (2 ^ n)),
    size Ω ≤ σ 900 ∧ 2 ^ n ≤ σ 71 ∧
    IsLocal ℓ σ 1000 w (σ 40) (fun z j => (Accepts z j, a z j)) ∧
    ∀ x, Φ x = (∑ ω with ∀ j, Accepts (Function.prod x ω) j,
      ∏ j, ((-2) ^ (a (Function.prod x ω) j : ℕ))⁻¹ : ℝ)

variable {ℓ w : ℕ} {σ : GrowthScale} {Ω : Type} [HasCode Ω] (hk : k ≤ σ 0)
include hk

theorem exists_sum_share_eq (nodes : σ 70 ≤ 2 ^ k) {q : Ω → Residue k}
    (easy : HasCircuitOfLevel ℓ σ 900 q) (bounded : ∀ ω, (q ω).1 ≤ 2 ^ k * σ 70) :
    ∃ (n : ℕ) (share : Node k × Ω → Fin (2 ^ n)),
      2 ^ n ≤ σ 71 ∧ HasCircuitOfLevel ℓ σ 950 share ∧ ∀ ω, ∑ j, (share (j, ω)).1 = q ω := by
  let number : Node k → Residue k := .castLE (by log_bound)
  have copies : HasCircuitOfLevel ℓ σ 900 number :=
    .of_testBit (fun i _ => .testBit .id i) (by level)
  let total := fun ((j, ω) : Node k × Ω) => q ω + number j
  have adds : HasCircuitOfLevel ℓ σ 949 total := by
    clear_value number
    first_order [easy, copies]
  have total_eq (j ω) : (total (j, ω)).1 = q ω + j := Fin.val_add_eq_of_add_lt <| by
    grw [bounded, Fin.val_castLE, j.2]
    log_bound
  obtain ⟨n, lt, le⟩ := σ.exists_lt_two_pow_le 70
  have digits : n ≤ σ 71 := n.lt_two_pow_self.le.trans le
  have room (j ω) : (total (j, ω)).1 / 2 ^ k < 2 ^ n :=
    Nat.div_lt_of_lt_mul (by grw [total_eq, bounded, j.2, ← mul_add_one, Nat.add_one_le_of_lt lt])
  refine ⟨n, fun (j, ω) => ⟨_, room j ω⟩, le, .of_testBit (fun i _ => ?_) (by level), fun ω => ?_⟩
  · simpa only [Nat.testBit_div_two_pow] using adds.testBit (i + k)
  zify [total_eq]
  simpa [sum_range] using Int.sum_range_add_ediv (q ω) k.two_pow_pos

open Classical in

theorem TermCode.exists_read_eq (hc : c ≤ σ 0) (cap : Fin (c + 1) → ℕ) :
    ∃ q : TermCode k c → Residue k, HasCircuitOfLevel ℓ σ 800 q ∧
      ∀ m, (q m).1 ≤ cap 0 ∧ m.read cap = (((-2) ^ (q m).1)⁻¹ : ℝ) := by
  let half : Residue k := ⟨2 ^ (4 * k + 1), by grind⟩
  let top (v) : Residue k := ⟨min (cap v) half, by grind⟩
  let Within (m : TermCode k c) := ∀ v, m v < half → ¬top v < m v
  refine ⟨fun m => if Within m ∧ m 0 < half then m 0 else 0, by first_order,
    fun m => ⟨by grind, ?_⟩⟩
  let τ (v) := (BitVec.ofFin (m v)).toInt
  have sign (v) : if m v < half then τ v = (m v).1 else τ v < 0 := by
    grind [BitVec.toInt_eq_toNat_cond]
  have caps : (∀ v, τ v ≤ cap v) ↔ Within m := forall_congr' fun v => by grind [sign v]
  change Weight.read cap (term τ) = _
  by_cases first : m 0 < half
  ·
    have same : τ 0 = (m 0).1 := by grind
    by_cases within : Within m <;> simp [first, same, caps, within, AddCircle.coe_period]
  ·
    have negative : 0 ≤ -τ 0 := by grind
    simp [first, Weight.coe_neg_two_zpow_eq_zero negative, AddCircle.coe_period, -zpow_neg]

open Classical in

theorem isLocalValue_read_add_quarter (short : size Ω ≤ σ 900) {T : (Node k → α × Ω) → _ → Prop}
    {t : Ω → TermCode k c} {P} (test : IsLocal ℓ σ 1000 w P fun z j => (T z j, t (z j).2))
    (words : P + 2 * k + 1 ≤ σ 40) (fits : size (Prop × TermCode k c) ≤ w)
    {ω₀} (zero : t ω₀ = 0) (hc : c ≤ σ 0)
    (halves : cap 0 ≤ 2 ^ k * σ 70) (nodes : σ 70 ≤ 2 ^ k) :
    IsLocalValue ℓ σ w fun x => ∑ ω with ∀ j, T (Function.prod x ω) j,
      TermCode.read cap (∑ j, t (ω j)) + (1 / 4 : ℝ) := by
  have null : TermCode.read cap (0 : TermCode k c) = 0 := by
    simp [TermCode.read, AddCircle.coe_period]
  obtain ⟨power, finds, reads⟩ := TermCode.exists_read_eq (ℓ := ℓ) hk hc cap
  let q (m : TermCode k c) : Residue k :=
    if m = 0 then ⟨2, by grind [Nat.one_le_two_pow]⟩ else power m
  have easy : HasCircuitOfLevel ℓ σ 900 q := by first_order [finds]
  have bounded (m) : (q m).1 ≤ 2 ^ k * σ 70 := by
    grind [le_mul_of_one_le_of_le k.two_pow_pos (σ.two_le 70)]
  obtain ⟨n, share, small, takes, shares : ∀ m, ∑ j, (share (j, m)).1 = q m⟩ :=
    exists_sum_share_eq hk nodes easy bounded
  let W := Prop × TermCode k c
  have total : IsLocal ℓ σ 1000 w (P + 2 * k) fun z j => (T z j, ∑ i, t (z i).2) :=
    test.sum fits (by first_order)
  let step := fun (((j, _, ω), y) : (Node k × α × Ω) × (Fin 1 → W)) =>
    (if (y 0).2 = 0 then ω = ω₀ else (y 0).1, share (j, (y 0).2))
  have decides : HasCircuitOfLevel ℓ σ 1000 step := by first_order [takes]
  refine ⟨Ω, _, n, _, _, short, small, (total.round fits 0 decides).mono words, fun x => ?_⟩
  let m (ω : Node k → Ω) := ∑ j, t (ω j)
  let Accepted (ω) := ∀ j, if m ω = 0 then ω j = ω₀ else T (Function.prod x ω) j
  let weight (ω) : UnitAddCircle := (((-2) ^ (q (m ω)).1)⁻¹ : ℝ)
  have weight_eq (ω) : (if Accepted ω then weight ω else 0) =
      (if ∀ j, T (Function.prod x ω) j then (m ω).read cap else 0) +
        if ω = fun _ => ω₀ then ↑(1 / 4 : ℝ) else 0 := by
    by_cases vanishes : m ω = 0
    · norm_num [Accepted, weight, q, vanishes, null, funext_iff]
    · have other : ω ≠ fun _ => ω₀ := fun eq => vanishes (by simp [m, eq, zero])
      simp [Accepted, weight, q, vanishes, reads, other]
  calc _ = ∑ ω with Accepted ω, weight ω := by
        simp only [sum_filter, weight_eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, m]
    _ = (∑ ω with Accepted ω, ∏ j, ((-2) ^ (share (j, m ω)).1)⁻¹ : ℝ) := by
        simp only [weight, QuotientAddGroup.mk_sum, prod_inv_distrib, prod_pow_eq_pow_sum, shares]
    _ = _ := by simp [Accepted, m]

end PlaneNet
