module

public import Lib.Analysis.SumBounds

@[expose] public section

open Finset Real Function
open Fintype (equivFin)
open scoped Matrix

noncomputable section

namespace Fermion

section Modes

variable {I : Type} [Fintype I] [DecidableEq I] {h : I → Bool} {μ ν : I} {b : Bool}
  {R : Type*} [CommRing R]

def sign (h : I → Bool) (μ : I) : ℤ := ∏ ν with equivFin I ν < equivFin I μ, if h ν then -1 else 1

variable (R) in

def ladderOperator (μ : I) (b : Bool) : Matrix (I → Bool) (I → Bool) R :=
  .of fun g h => if h μ ≠ b ∧ g = update h μ b then sign h μ else 0

theorem sign_update (ne : h ν ≠ b) (μ : I) :
    sign (update h ν b) μ = (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ := by
  have factor (i) : (if update h ν b i then -1 else 1 : ℤ) =
      (if i = ν then -1 else 1) * if h i then -1 else 1 := by grind
  simp only [sign, factor, prod_mul_distrib, prod_ite_eq', mem_filter_univ]

theorem ladderOperator_mul_apply (μ ν : I) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator R μ b * ladderOperator R ν b') g h =
      if h ν ≠ b' ∧ update h ν b' μ ≠ b ∧ g = update (update h ν b') μ b then
        (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ * sign h ν else 0 := by
  by_cases state : h ν = b' <;>
    simp [Matrix.mul_apply, ladderOperator, ite_and, sign_update, state]

theorem ladderOperator_anticomm (μ ν : I) (b b' : Bool) :
    ladderOperator R μ b * ladderOperator R ν b' + ladderOperator R ν b' * ladderOperator R μ b =
      if μ = ν ∧ b ≠ b' then 1 else 0 := by
  ext g h
  rw [Matrix.add_apply]
  obtain rfl | ne := eq_or_ne μ ν
  · rw [ladderOperator_mul_apply, ladderOperator_mul_apply]
    obtain rfl | differ := eq_or_ne b b'
    ·
      simp
    have square : sign h μ * sign h μ = 1 := prod_mul_distrib.symm.trans (prod_eq_one (by grind))
    have state : h μ = b ∨ h μ = b' := by grind [cases Bool]
    obtain rfl | rfl := state <;> simp [differ, differ.symm, square, Matrix.one_apply]
  ·
    have cancel : (ladderOperator R μ b * ladderOperator R ν b') g h =
        -(ladderOperator R ν b' * ladderOperator R μ b) g h := by
      simp only [ladderOperator_mul_apply, update_of_ne ne, update_of_ne ne.symm, update_comm ne]
      obtain lt | lt := ((equivFin I).injective.ne ne).lt_or_gt <;>
        simp [lt, lt.not_gt, neg_ite, and_left_comm, mul_comm]
    simp [cancel, ne]

end Modes

variable {M N : ℕ}

abbrev State (M : ℕ) : Type := Fin (2 * M + 1) × Fin 2 → Bool

def energy (h : State M) : ℕ :=
  ∑ μ with h μ ≠ decide (μ.1 < M), (μ.1 - M : ℤ).natAbs

variable (M) in

def annihilateLetter (x : Fin 2) : Matrix (State M) (State M) ℤ :=
  ∑ k, ladderOperator ℤ (k, x) false

def createDifference (j : Fin (2 * M)) (y : Fin 2) : Matrix (State M) (State M) ℤ :=
  ladderOperator ℤ (j.succ, y) true - ladderOperator ℤ (j.castSucc, y) true

theorem annihilateLetter_mul_ladderOperator (x y : Fin 2) (k : Fin (2 * M + 1)) :
    annihilateLetter M x * ladderOperator ℤ (k, y) true =
      (if x = y then 1 else 0) - ladderOperator ℤ (k, y) true * annihilateLetter M x := by
  simp [annihilateLetter, eq_sub_iff_add_eq, sum_mul, mul_sum, ← sum_add_distrib,
    ladderOperator_anticomm, ite_and]

theorem annihilateLetter_mul_createDifference (x y : Fin 2) (j : Fin (2 * M)) :
    annihilateLetter M x * createDifference j y = createDifference j y * -annihilateLetter M x := by
  simp only [createDifference, mul_sub, annihilateLetter_mul_ladderOperator]
  noncomm_ring

theorem energy_add_eq_of_ladderOperator_ne_zero {μ} {g h : State M}
    (ne : ladderOperator ℤ μ true g h ≠ 0) : energy g + M = energy h + μ.1 := by
  obtain ⟨was_empty, rfl⟩ : h μ = false ∧ g = update h μ true := by
    simpa using (ite_ne_right_iff.1 ne).1
  simp only [energy, sum_filter, ← add_sum_erase _ _ (mem_univ μ)]
  rw [sum_congr rfl fun ν hν => by rw [update_of_ne (ne_of_mem_erase hν)]]
  grind

theorem sum_annihilateLetter_mul_createDifference {g h : State M}
    (hg : energy g < M) (hh : energy h < M) (x y : Fin 2) :
    ∑ j : Fin (2 * M), (annihilateLetter M x * createDifference j y) g h =
      if h = g ∧ x = y then 1 else 0 := by
  let create (k : Fin (2 * M + 1)) := ladderOperator ℤ (k, y) true
  have telescope : ∑ j, createDifference j y = create (.last _) - create 0 := by
    simp only [createDifference, sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    rw [add_comm, ← Fin.sum_univ_succ create, Fin.sum_univ_castSucc, add_comm]
  have highest (k) : create (.last _) g k = 0 := of_not_not fun ne => by
    have : energy g + M = energy k + 2 * M := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  have lowest (k) : create 0 k h = 0 := of_not_not fun ne => by
    have : energy k + M = energy h := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  calc _ = ((if x = y then 1 else 0) - create (.last _) * annihilateLetter M x -
          annihilateLetter M x * create 0) g h := by
        rw [← Matrix.sum_apply, ← mul_sum, telescope, mul_sub, annihilateLetter_mul_ladderOperator]
    _ = (if x = y then 1 else 0 : Matrix _ _ ℤ) g h := by simp [Matrix.mul_apply, highest, lowest]
    _ = _ := by by_cases same : x = y <;> simp [same, Matrix.one_apply, eq_comm]

theorem energy_mem_Icc_of_createDifference_ne_zero {j : Fin (2 * M)} {y : Fin 2} {g h : State M}
    (ne : createDifference j y g h ≠ 0) :
    energy g + M ∈ Set.Icc (energy h + j) (energy h + j + 1) := by
  obtain upper | lower : ladderOperator ℤ (j.succ, y) true g h ≠ 0 ∨
      ladderOperator ℤ (j.castSucc, y) true g h ≠ 0 :=
    not_and_or.1 fun zero => ne (by simp [createDifference, zero])
  · simp [energy_add_eq_of_ladderOperator_ne_zero upper, add_assoc]
  · simp [energy_add_eq_of_ladderOperator_ne_zero lower]

variable {β : ℝ}

variable (M N) in

abbrev lowEnergyStates (m : ℕ) : Finset (Fin N → State M) := {h | ∑ i, energy (h i) ≤ m}

theorem lowEnergyStates_nonempty (m : ℕ) : (lowEnergyStates M N m).Nonempty :=
  ⟨fun _ μ => μ.1 < M, by simp [energy]⟩

theorem log_card_lowEnergyStates_le (hβ : 0 < β) (m : ℕ) :
    log #(lowEnergyStates M N m) ≤ β * m + N * (2 * (1 + 2 / β)) := by
  let x := exp (-β)
  have level (c : Bool) (d : ℕ) : ∑ b, x ^ (if b ≠ c then d else 0) ≤ exp (x ^ d) := by
    cases c <;> simp [add_comm (1 : ℝ), add_one_le_exp]
  have weights : ∑ k : Fin (2 * M + 1), x ^ (k - M : ℤ).natAbs ≤ 1 + 2 / β := by
    grw [← sum_exp_neg_pow_natAbs_le hβ (univ.image fun k : Fin (2 * M + 1) => k - M),
      sum_image (by grind [Set.InjOn])]
  rw [log_le_iff_le_exp (mod_cast (lowEnergyStates_nonempty m).card_pos), exp_add,
    ← inv_mul_le_iff₀ (exp_pos _)]
  calc _ = #(lowEnergyStates M N m) • x ^ m := by simp [x, ← exp_nat_mul, exp_neg, mul_comm]
    _ ≤ ∑ h : Fin N → State M, x ^ ∑ i, energy (h i) :=
        (card_nsmul_le_sum _ _ _ fun h hh =>
          pow_le_pow_of_le_one (exp_nonneg _) (by simpa [x] using hβ.le) (mem_filter.1 hh).2).trans
          (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    _ = (∏ μ : Fin (2 * M + 1) × Fin 2,
          ∑ b, x ^ if b ≠ decide (μ.1 < M) then (μ.1 - M : ℤ).natAbs else 0) ^ N := by
        simp only [energy, sum_filter, ← prod_pow_eq_pow_sum, Fintype.prod_sum, Fintype.sum_pow]
    _ ≤ exp (N * (2 * (1 + 2 / β))) := by
        grw [level, ← exp_sum, ← exp_nat_mul, Fintype.sum_prod_type_right, weights, sum_const]
        simp [mul_add]

variable (M N) in

theorem exists_log_card_lowEnergyStates_le (hβ : β ∈ Set.Ioc 0 1) (D : ℕ) : ∃ m : ℕ,
    log #(lowEnergyStates M N m) ∈ Set.Icc (β * m) (N * (24 / β)) ∧
      ∀ k ≤ D, log #(lowEnergyStates M N k) - β * k ≤ log #(lowEnergyStates M N m) - β * m := by
  let e (m : ℕ) := log #(lowEnergyStates M N m) - β * m
  obtain ⟨m, -, largest⟩ := Set.exists_max_image _ e (Set.finite_Iic D) Set.nonempty_Iic
  have nonneg : 0 ≤ e m := .trans (by simpa [e] using log_natCast_nonneg _) (largest 0 D.zero_le)
  have chernoff := calc log #(lowEnergyStates M N m)
    _ ≤ β / 2 * m + N * (2 * (2 / β + 2 / (β / 2))) := by
        grw [log_card_lowEnergyStates_le (half_pos hβ.1),
          ← (one_le_div hβ.1).2 (hβ.2.trans one_le_two)]
    _ = β / 2 * m + 12 * N / β := by field
  exact ⟨m, ⟨sub_nonneg.1 nonneg, by linear_combination 2 * chernoff + nonneg⟩, largest⟩

end Fermion
