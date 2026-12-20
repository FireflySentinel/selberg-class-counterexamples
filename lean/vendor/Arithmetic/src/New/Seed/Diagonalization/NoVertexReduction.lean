module

public import Lib.Growth.Exponential
public import New.Seed.Diagonalization.NodeSurface
public import New.Seed.Diagonalization.Evaluator
public import New.Seed.Diagonalization.PatchEvaluation

@[expose] public section

open Circuit

namespace PlaneNet

theorem not_near_add_quarter {x y : UnitAddCircle} (near : ‖y - (x + (1 / 4 : ℝ))‖ ≤ 1 / 8) :
    ¬‖x - (y + (1 / 4 : ℝ))‖ ≤ 1 / 8 := by
  intro near'
  have sum : y - (x + (1 / 4 : ℝ)) + (x - (y + (1 / 4 : ℝ))) = -(1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, AddCircle.coe_add]
    abel
  have half := norm_add_le_of_le near near'
  rw [sum, norm_neg, AddCircle.norm_half_period_eq] at half
  norm_num at half

theorem not_reducesVertices_twice {σ : GrowthScale} {t₀ t₁ t₂ : ℕ} (le_t₁ : t₀ ≤ t₁)
    (le_t₂ : t₁ ≤ t₂) (bottom : t₂ ^ 4 ≤ σ 0) (top : σ 1100 ≤ 2 ^ t₀) (power : ∃ r, σ 40 = 2 ^ r)
    (reduces₁ : ReducesVertices (σ 1100) (16 * t₀) t₁) :
    ¬ReducesVertices (σ 1100) (16 * t₁) t₂ := by
  intro reduces₂
  set k := t₂ ^ 4
  have ⟨le_k, narrow⟩ : t₂ ≤ k ∧ t₁ ^ 4 ≤ k :=
    ⟨Nat.le_self_pow four_ne_zero _, Nat.pow_le_pow_left le_t₂ 4⟩
  have small {t : ℕ} (ht : t₀ ≤ t) : σ 1100 ≤ 2 ^ t := by grw [top, ht]
  have room : σ 70 ≤ 2 ^ k := (σ.mono (by omega)).trans (small (by omega))
  obtain ⟨_, leg⟩ : ∃ _ : HasCode (Fin (σ 40)), size (Fin (σ 40)) ≤ σ 0 := by
    obtain ⟨r, legs⟩ := power
    have r_le : r ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 (legs ▸ room.trans' (by level))
    rw [legs]
    exact ⟨inferInstance, by grw [size_fin_two_pow, r_le, bottom]⟩
  let short := σ 52
  let long := σ 52 * σ 44
  have short_mem : short ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨show σ 40 + 1 ≤ σ 52 by level, σ.mono (by omega)⟩
  have long_mem : long ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨short_mem.1.trans_le (Nat.le_mul_of_pos_right _ (σ.one_le _)), by level⟩
  have short_fits : short * σ 43 * 4 < long :=
    calc _ < short * (σ 43 * 5) := by grind [Nat.mul_pos (σ.one_le 52) (σ.one_le 43)]
      _ ≤ long := Nat.mul_le_mul_left _ (by level)
  have long_fits : long * σ 43 ≤ short * σ 45 :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (by level))
  obtain ⟨c₁, few₁ : c₁ ≤ t₁, cap₁, halves₁, shrink₁⟩ :=
    exists_isSurface_of_isLocalValue reduces₁ top ⟨narrow, bottom⟩ long_mem
  obtain ⟨c₂, few₂ : c₂ ≤ t₂, cap₂, halves₂, shrink₂⟩ :=
    exists_isSurface_of_isLocalValue (k := k) reduces₂ (small le_t₁) ⟨le_rfl, bottom⟩ short_mem
  have sizes₁ : HasEvaluatorSizes k (t₁ ^ 4) short σ cap₁ :=
    ⟨by omega, leg, short_mem, halves₁, room⟩
  have sizes₂ : HasEvaluatorSizes k k long σ cap₂ :=
    ⟨by omega, leg, long_mem, halves₂, room⟩
  have record_fits : size (TileRecord k (σ 40) c₂) ≤ σ 40 :=
    sizes₂.size_tileRecord_le.trans (σ.mono (by omega))
  obtain ⟨Φ, evaluator : IsLocalValue _ σ (long * σ 40) Φ, universal⟩ :=
    exists_isLocalValue_add_quarter sizes₂ short_fits
  obtain ⟨𝒬₁, surface₁ : 𝒬₁.IsSurface cap₁ (long * σ 43), near₁⟩ := shrink₁ record_fits evaluator
  have evaluated : IsLocalValue _ σ (short * σ 40)
      fun α : PeriodicVertexModel k (σ 40) k c₂ => 𝒬₁.valueModOne cap₁ α + (1 / 4 : ℝ) :=
    𝒬₁.isLocalValue sizes₁ long_fits surface₁
  obtain ⟨𝒬₂, surface₂ : 𝒬₂.IsSurface cap₂ (short * σ 43), near₂⟩ := shrink₂ record_fits evaluated
  let x₁ := 𝒬₁.valueModOne cap₁ 𝒬₂
  let x₂ := 𝒬₂.valueModOne cap₂ 𝒬₂
  have first : ‖x₁ - (x₂ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := universal 𝒬₂ surface₂ ▸ near₁ 𝒬₂
  have second : ‖x₂ - (x₁ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := near₂ 𝒬₂
  exact not_near_add_quarter second first

open Filter in

theorem exists_not_reducesVertices :
    ∃ g ≥ 2, ¬∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  obtain ⟨τ⟩ : Nonempty GrowthScale := ⟨.slowest⟩
  let b := 96 * τ 1100
  have pos : 1 ≤ b := by grind [τ.one_le 1100]
  refine ⟨2 ^ b, Nat.one_lt_two_pow (by omega), fun shrinks => ?_⟩
  obtain ⟨T, shrinks⟩ := eventually_atTop.1 shrinks
  let l := b + T + 16
  let z := 16 ^ l
  have large : l < z := Nat.lt_pow_self (by omega)
  obtain ⟨X, base⟩ : ∃ X, z ^ 24 = X + 2 :=
    Nat.exists_eq_add_of_le' (Nat.one_lt_pow (by omega) (by omega))
  let σ := τ.exp (X + 2)
  have binary (s) : σ s = 2 ^ (96 * τ s * l) := by
    change (X + 2) ^ τ s = _
    rw [← base, show 96 * τ s * l = 4 * l * 24 * τ s by ring, pow_mul, pow_mul, pow_mul]
    rfl
  have grows (t) : t ≤ z * (16 * t) := le_mul_of_one_le_of_le (by omega) (by omega)
  have reduces {t} (ht : b * l ≤ t) : ReducesVertices (σ 1100) (16 * t) (z * (16 * t)) := by
    rw [binary, pow_mul]
    exact shrinks _ (by grw [← ht, ← pos]; omega) l
  refine not_reducesVertices_twice (grows _) (grows _) ?_ (binary 1100).le ⟨_, binary 40⟩
    (reduces le_rfl) (reduces (grows _))
  calc _ = (16 * 16 * b * l * z * z) ^ 4 := by ring
    _ ≤ (z * z * z * z * z * z) ^ 4 := by gcongr <;> omega
    _ = z ^ 24 := by ring
    _ ≤ σ 0 := base.trans_le (τ.add_two_le_pow 0 X)

end PlaneNet
