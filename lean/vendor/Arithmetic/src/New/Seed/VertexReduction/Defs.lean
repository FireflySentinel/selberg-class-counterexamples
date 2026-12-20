module

public import New.Seed.VertexModels.Defs
public import New.Seed.VertexReduction.Weight
public import Lib.Circuit.Code

@[expose] public section

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

def constantString {n : ℕ} : Bool ↪ Bits (n + 1) := ⟨fun b _ => b, fun _ _ eq => congrFun eq 0⟩

structure DiscModel (e t c : ℕ) where
  Name : Type
  [fintypeName : Fintype Name]
  vertexModel : VertexModel (Fin (e + 1) ⊕ Name) (Bits (t ^ 4 + 1))
  exponent : vertexModel.Site → Exponent (c + 2)
  abs_le (s i) : |exponent s i| ≤ (2 ^ t : ℕ)
  cost_le (s) : 2 * t ^ 4 ≤ exponent s 0 + exponent s 1
  formsDiscs : FormsDiscs vertexModel.darts
  length_le (s) : (vertexModel.lettersAt s).length ≤ 4
  card_edge : e + 1 + card Name ≤ 2 ^ t
  card_site : card vertexModel.Site ≤ 2 ^ (t ^ 4 / 4)

attribute [instance] DiscModel.fintypeName

namespace DiscModel

variable {c e t : ℕ} (𝒟 : DiscModel e t c)

noncomputable abbrev table (s : 𝒟.vertexModel.Site) : Weight (c + 2) := term (𝒟.exponent s)

open Classical in

noncomputable abbrev configurations (x : Bits (e + 1)) : Finset (Finset 𝒟.vertexModel.Site) :=
  {K | 𝒟.vertexModel.IsConfiguration (constantString ∘ x) K.1}

noncomputable abbrev value (x : Bits (e + 1)) :=
  𝒟.vertexModel.partitionFunction 𝒟.table (constantString ∘ x)

theorem mul_card_le_sum_exponent {J : Type} (K : Finset J) (site : J → 𝒟.vertexModel.Site) :
    2 * t ^ 4 * #K ≤ (∑ j ∈ K, 𝒟.exponent (site j)) 0 + (∑ j ∈ K, 𝒟.exponent (site j)) 1 := by
  grw [Finset.sum_apply, Finset.sum_apply, ← sum_add_distrib, ← 𝒟.cost_le]
  simp [mul_comm]

open Classical in

theorem prod_value {I : ℕ} (x : Fin I → Bits (e + 1)) :
    ∏ i, 𝒟.value (x i) = ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
      term (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
  simp only [VertexModel.partitionFunction, prod_univ_sum, prod_term, sum_sigma]

variable (t) in

abbrev caps (V : ℕ) (cap : Fin c → ℕ) : Fin (c + 2) → ℕ :=
  vecCons (t ^ 4 * V) (vecCons (t ^ 4 * V) cap)

theorem card_le_of_le_caps {J : Type} {K : Finset J} {site : J → 𝒟.vertexModel.Site} {V cap}
    (ht : 0 < t) (within : ∀ i, (∑ j ∈ K, 𝒟.exponent (site j)) i ≤ caps t V cap i) :
    #K ≤ V := by
  have costs : (2 * t ^ 4 * #K : ℤ) ≤ 2 * t ^ 4 * V := by
    grw [𝒟.mul_card_le_sum_exponent K site, within 0, within 1]
    simp [two_mul, add_mul]
  exact Int.ofNat_le.1 (le_of_mul_le_mul_left costs (by positivity))

noncomputable def valueModOne (cap : Fin c → ℕ) (V : ℕ) {I : ℕ} (x : Fin I → Bits (e + 1)) :
    UnitAddCircle :=
  Weight.read (caps t V cap) (∏ i, 𝒟.value (x i))

end DiscModel

def ReducesVertices (g t₀ t : ℕ) : Prop :=
  ∀ V : ℕ, ∃ c < t, ∃ cap : Fin c → ℕ,
    ∀ (I : ℕ) {e : ℕ} (𝒟₀ : DiscModel e t₀ 0), 4 * (I * (e + 1)) < V →
      ∃ 𝒟 : DiscModel e t c, ∀ x : Fin I → Bits (e + 1),
        ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (g * V) x‖ ≤ (2 ^ V)⁻¹

end PlaneNet
