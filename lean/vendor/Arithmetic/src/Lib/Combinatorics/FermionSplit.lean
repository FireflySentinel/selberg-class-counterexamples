module

public import Lib.Combinatorics.Fermion
public import Lib.Growth.Logarithm
public import Lib.LinearAlgebra.BlockMatrix.TensorPower

@[expose] public section

open Finset Real
open Fintype (card)

namespace Matrix

variable {α R : Type*}

def partialTranspose {β : Type*} (T : Matrix (α × β) (α × β) R) : Matrix (α × β) (α × β) R :=
  of fun (a, b) (a', b') => T (a', b) (a, b')

end Matrix

open Matrix (piKronecker piKronecker_mul)
open scoped Matrix

namespace Fermion

variable {M N m : ℕ}

noncomputable def createWord (K : ℕ) (y : Fin N → Fin 2) :
    Matrix (Fin N → State M) (Fin N → State M) ℤ :=
  ∑ j : Fin N → Fin (2 * M) with ∑ i, (j i : ℕ) = K,
    piKronecker fun i => createDifference (j i) (y i)

theorem energy_mem_Icc_of_createWord_ne_zero {K y} {g h : Fin N → State M}
    (ne : createWord K y g h ≠ 0) :
    ∑ i, energy (g i) + N * M ∈ Set.Icc (∑ i, energy (h i) + K) (∑ i, energy (h i) + K + N) := by
  rw [createWord, Matrix.sum_apply] at ne
  obtain ⟨j, level, entry⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain rfl : ∑ i, (j i : ℕ) = K := (mem_filter.1 level).2
  have step (i) : energy (g i) + M ∈ Set.Icc (energy (h i) + j i) (energy (h i) + j i + 1) :=
    energy_mem_Icc_of_createDifference_ne_zero (y := y i) fun zero =>
      entry (prod_eq_zero (mem_univ i) zero)
  constructor
  · simpa [sum_add_distrib] using sum_le_sum fun i (_ : i ∈ univ) => (step i).1
  · simpa [sum_add_distrib] using sum_le_sum fun i (_ : i ∈ univ) => (step i).2

variable (M N m) in

noncomputable def levelTerm (K : ℕ) :
    Matrix (lowEnergyStates M N m × (Fin N → Fin 2)) (lowEnergyStates M N m × (Fin N → Fin 2)) ℤ :=
  .of fun (g, x) (h, y) =>
    (piKronecker (fun i => annihilateLetter M (x i)) * createWord (M := M) K y) g h

theorem levelTerm_eq_createWord_mul (K : ℕ) (g x h y) : levelTerm M N m K (g, x) (h, y) =
    (createWord (M := M) K y * piKronecker fun i => -annihilateLetter M (x i)) g h := by
  simp only [levelTerm, Matrix.of_apply, createWord, mul_sum, sum_mul, ← piKronecker_mul,
    annihilateLetter_mul_createDifference]

theorem sum_levelTerm (low : m < M) {D : ℕ} (hD : N * (2 * M) < D) :
    ∑ K ∈ range D, levelTerm M N m K = 1 := by
  have cheap (h : lowEnergyStates M N m) (i) : energy (h.1 i) < M :=
    calc _ ≤ ∑ i, energy (h.1 i) :=
          single_le_sum_of_canonicallyOrdered (f := fun i => energy (h.1 i)) (mem_univ i)
      _ < M := (mem_filter.1 h.2).2.trans_lt low
  have level_lt (j : Fin N → Fin (2 * M)) : ∑ i, (j i : ℕ) ∈ range D := by
    grw [mem_range, Fin.is_le']
    simpa
  ext ⟨g, x⟩ ⟨h, y⟩
  calc (∑ K ∈ range D, levelTerm M N m K) (g, x) (h, y)
      = ∏ i, ∑ j : Fin (2 * M),
          (annihilateLetter M (x i) * createDifference j (y i)) (g.1 i) (h.1 i) := by
        simp only [levelTerm, createWord, mul_sum, ← piKronecker_mul, Matrix.sum_apply,
          Matrix.of_apply, Fintype.prod_sum]
        exact sum_fiberwise_of_maps_to (fun j _ => level_lt j) _
    _ = ∏ i, if h.1 i = g.1 i ∧ x i = y i then 1 else 0 :=
        prod_congr rfl fun i _ =>
          sum_annihilateLetter_mul_createDifference (cheap g i) (cheap h i) (x i) (y i)
    _ = _ := by
        simp only [Fintype.prod_boole, forall_and, ← funext_iff, Matrix.one_apply, Prod.ext_iff,
          Subtype.ext_iff, eq_comm]

theorem exists_rank_le_card_lowEnergyStates {W : Type} [Fintype W] {a c : ℕ}
    {T : Matrix (lowEnergyStates M N m × W) (lowEnergyStates M N m × W) ℤ} (ne : T ≠ 0)
    {P Q : W → Matrix (Fin N → State M) (Fin N → State M) ℤ}
    (eq : ∀ g x h y, T (g, x) (h, y) = (P x * Q y) g h)
    (shift : ∀ y b h, Q y b h ≠ 0 → ∑ i, energy (b i) + a ≤ ∑ i, energy (h i) + c) :
    ∃ e, e + a = m + c ∧ T.rank ≤ #(lowEnergyStates M N e) := by
  let V : Matrix _ (lowEnergyStates M N m × W) ℤ := .of fun b (h, y) => Q y b h
  obtain rfl : T = Matrix.of (fun r => P r.2 r.1) * V := Matrix.ext fun _ _ => eq ..
  have support : ∀ b s, V b s ≠ 0 → ∑ i, energy (b i) + a ≤ m + c := fun b (h, y) ne => by
    grw [shift y b h ne, (mem_filter.1 h.2).2]
  obtain ⟨b, s, entry⟩ : ∃ b s, V b s ≠ 0 := by
    contrapose! ne
    rw [show V = 0 from Matrix.ext ne, Matrix.mul_zero]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right (support b s entry))
  refine ⟨e, he.symm, (Matrix.rank_mul_le_right _ V).trans
    (V.rank_le_card_of_support_subset _ fun b ne => ?_)⟩
  obtain ⟨s, ne⟩ := Function.ne_iff.1 ne
  simpa [he] using support b s ne

theorem exists_rank_levelTerm_le (K : ℕ) : ∃ e e', e + e' = 2 * m + N ∧
    (levelTerm M N m K).rank ≤ #(lowEnergyStates M N e) ∧
    (levelTerm M N m K).partialTranspose.rank ≤ #(lowEnergyStates M N e') := by
  obtain zero | ne := eq_or_ne (levelTerm M N m K) 0
  · rw [zero]
    exact ⟨_, 0, rfl, by simp, Matrix.rank_zero.trans_le (Nat.zero_le _)⟩
  obtain ⟨e, first : e + N * M = m + (K + N), rank_le⟩ :=
    exists_rank_le_card_lowEnergyStates ne (fun _ _ _ _ => rfl)
      fun y b h (ne : createWord K y b h ≠ 0) =>
        (energy_mem_Icc_of_createWord_ne_zero ne).2.trans_eq (add_assoc ..)
  have backwards (h x g y) : (levelTerm M N m K).partialTranspose (h, x) (g, y) =
      ((piKronecker fun i => -annihilateLetter M (x i))ᵀ * (createWord (M := M) K y)ᵀ) h g := by
    rw [← Matrix.transpose_mul]
    exact levelTerm_eq_createWord_mul K g x h y
  have ne' : (levelTerm M N m K).partialTranspose ≠ 0 :=
    fun zero => ne (congrArg Matrix.partialTranspose zero)
  obtain ⟨e', last : e' + K = m + N * M, rank_le'⟩ :=
    exists_rank_le_card_lowEnergyStates ne' backwards
      fun y b g (ne : createWord K y g b ≠ 0) => (energy_mem_Icc_of_createWord_ne_zero ne).1
  exact ⟨e, e', by lia, rank_le, rank_le'⟩

theorem eventually_exists_crossingDecomposition {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    ∀ᶠ n in .atTop, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (T : Fin ((n + 1) ^ 4) → Matrix (A × (Fin n → Fin 2)) (A × (Fin n → Fin 2)) ℤ),
      log (card A) ≤ n * (24 / β) ∧ ∑ i, T i = 1 ∧
      ∀ i, log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * log (card A) + β * n := by
  filter_upwards [(Filter.eventually_gt_atTop (24 / β / β)).natCast_atTop] with N long
  let M := N * N
  obtain ⟨m, ⟨lower, upper⟩, largest⟩ :=
    exists_log_card_lowEnergyStates_le M N hβ (2 * M + N)
  have low : (m : ℝ) < N * N :=
    calc (m : ℝ) ≤ 24 / β / β * N := by
          grw [(le_div_iff₀' hβ.1).2 (lower.trans upper)]
          exact le_of_eq (by ring)
      _ < N * N := mul_lt_mul_of_pos_right long (long.trans_le' (by positivity [hβ.1]))
  norm_cast at low
  refine ⟨lowEnergyStates M N m, inferInstance, inferInstance,
    (lowEnergyStates_nonempty m).to_subtype, fun K => levelTerm M N m K,
    ?alphabet, ?total, fun K => ?ranks⟩
  case alphabet => simpa only [Fintype.card_coe] using upper
  case total =>
    exact (sum_range _).symm.trans (sum_levelTerm low
      (show N * (2 * (N * N)) < (N + 1) ^ 4 by nlinarith [Nat.zero_le N, Nat.zero_le (N * N)]))
  obtain ⟨e, e', energies, rank_le, rank_le'⟩ :=
    exists_rank_levelTerm_le (M := M) (N := N) (m := m) K
  rw [Fintype.card_coe]
  linear_combination log_natCast_le_log_natCast rank_le + log_natCast_le_log_natCast rank_le' +
    largest e (by lia) + largest e' (by lia) + β * (mod_cast energies : (e + e' : ℝ) = 2 * m + N)

end Fermion
