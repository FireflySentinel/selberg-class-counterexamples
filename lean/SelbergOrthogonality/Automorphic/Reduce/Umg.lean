module

public import SelbergOrthogonality.Automorphic.Reduce.Rep
public import SelbergOrthogonality.Automorphic.Cusp.Intertwine

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

theorem umg_family {ι : Type*} [Fintype ι] (U : ι → Fn n) (hUs : ∀ i, RealSmooth (U i))
    (M : ι → ι → ℂ) (hlap : ∀ i, lapl (U i) = ∑ j, M i j • U j) (h : GL (Fin n) FiniteAdeles)
    (hmod : ∀ i, ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ, ‖U i (g, h)‖ ≤ C * realHeight g ^ N) :
    ∃ N : ℕ, ∀ (b : List (Idx n)) (i : ι), ∃ C : ℝ, ∀ g : GL (Fin n) ℝ,
      ‖bword b (U i) (g, h)‖ ≤ C * realHeight g ^ N := by
  classical
  choose C₀ N₀ hCN using hmod
  set N := ∑ i, N₀ i
  obtain ⟨R₀, hR₀, hR, hB⟩ := bern_global M
  obtain ⟨Hm, hHm⟩ := exists_height_bound hR
  have hc1 : toPi ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ := by
    have : toPi ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = c1 n := rfl
    rw [this]
    exact Metric.mem_closedBall_self hR₀.le
  have hHm1 : 1 ≤ Hm := (one_le_realHeight 1).trans (hHm 1 hc1)
  set A := ∑ i, |C₀ i| ^ 2 * Hm ^ (2 * N)
  have hA0 : 0 ≤ A := by positivity
  have hbound0 : ∀ i (g : GL (Fin n) ℝ), ‖U i (g, h)‖ ≤ |C₀ i| * realHeight g ^ N := by
    intro i g
    refine (hCN i g).trans ?_
    have hH := one_le_realHeight g
    exact mul_le_mul (le_abs_self _)
      (pow_le_pow_right₀ hH (single_le_sum (fun j _ => Nat.zero_le (N₀ j)) (mem_univ i)))
      (by positivity) (abs_nonneg _)
  have hS : ∀ (g y : GL (Fin n) ℝ), toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
      Tg 0 U (g * y, h) ≤ A * realHeight g ^ (2 * N) := by
    intro g y hy
    have hT : Tg 0 U (g * y, h) = ∑ i, ‖U i (g * y, h)‖ ^ 2 := by
      simp [Tg, Tv, wl, bword]
    rw [hT, Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h1 := hbound0 i (g * y)
    have hg1 := one_le_realHeight g
    have h2 : realHeight (g * y) ≤ realHeight g * Hm :=
      (realHeight_mul_le g y).trans (mul_le_mul_of_nonneg_left (hHm y hy) (by linarith))
    have h3 : realHeight (g * y) ^ N ≤ (realHeight g * Hm) ^ N :=
      pow_le_pow_left₀ (by linarith [one_le_realHeight (g * y)]) h2 N
    calc ‖U i (g * y, h)‖ ^ 2 ≤ (|C₀ i| * (realHeight g * Hm) ^ N) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      _ = |C₀ i| ^ 2 * Hm ^ (2 * N) * realHeight g ^ (2 * N) := by ring
  refine ⟨2 * N, fun b i => ?_⟩
  obtain ⟨Cm, hCm0, hCm⟩ := hB b.length
  refine ⟨1 + Cm * A, fun g => ?_⟩
  have h1 := hCm U hUs hlap g h _ (hS g)
  have h2 : ‖bword b (U i) (g, h)‖ ^ 2 ≤ Tg b.length U (g, h) :=
    sq_le_Tv (fun b i => bword b (U i) (g, h)) rfl i
  have hH : 1 ≤ realHeight g ^ (2 * N) := one_le_pow₀ (one_le_realHeight g)
  have hx : ‖bword b (U i) (g, h)‖ ≤ 1 + ‖bword b (U i) (g, h)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖bword b (U i) (g, h)‖ - 1)]
  nlinarith [mul_nonneg hCm0 hA0]

theorem umg {V : Submodule ℂ (Fn n)} (hn : 2 ≤ n) (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hK : ∀ φ ∈ V, ∀ k : GL (Fin n) ℝ, IsOrthogonal k → rightReal k φ ∈ V)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V)
    (h : GL (Fin n) FiniteAdeles) : ∃ N : ℕ, ∀ b : List (Idx n), ∃ C : ℝ, ∀ g : GL (Fin n) ℝ,
      ‖bword b φ (g, h)‖ ≤ C * realHeight g ^ N := by
  classical
  have hFV := fspan_le hK hL hφ
  have := fspan_fd hn hA hL hφ
  let B := Module.finBasis ℂ (fspan φ)
  let U : Fin (Module.finrank ℂ (fspan φ)) → Fn n := fun i => (B i : Fn n)
  have hUs : ∀ i, RealSmooth (U i) := fun i => (hA _ (hFV (B i).2)).realSmooth
  have hlapF : ∀ i, lapl (U i) ∈ fspan φ := fun i => lapl_fspan hn hA hK hL hφ (B i).2
  let M : Fin (Module.finrank ℂ (fspan φ)) → Fin (Module.finrank ℂ (fspan φ)) → ℂ :=
    fun i j => B.repr ⟨lapl (U i), hlapF i⟩ j
  have hrepr : ∀ x : fspan φ, (x : Fn n) = ∑ j, B.repr x j • U j := by
    intro x
    have := congrArg Subtype.val (B.sum_repr x)
    rw [Submodule.coe_sum] at this
    simpa using this.symm
  have hlap : ∀ i, lapl (U i) = ∑ j, M i j • U j := fun i => hrepr ⟨lapl (U i), hlapF i⟩
  obtain ⟨N, hN⟩ := umg_family U hUs M hlap h fun i => (hA _ (hFV (B i).2)).moderate h
  refine ⟨N, fun b => ?_⟩
  choose Cb hCb using hN b
  set c := B.repr ⟨φ, mem_fspan⟩
  refine ⟨∑ j, ‖c j‖ * Cb j, fun g => ?_⟩
  have hφe : φ = ∑ j, c j • U j := hrepr ⟨φ, mem_fspan⟩
  have hbw : bword b φ = ∑ j, c j • bword b (U j) := by
    refine (congrArg (bword b) hφe).trans ?_
    rw [bword_sum b _ fun j _ => (hUs j).smul (c j)]
    simp only [bword_smul]
  rw [hbw, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCb j g) (norm_nonneg _)

theorem cusp_rapid_decay {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) (hn : 2 ≤ n)
    {φ : Fn n} (hφ : φ ∈ V) (hc : IsCuspForm φ) (h : GL (Fin n) FiniteAdeles) :
    ∃ N : ℕ, ∀ (a : ℕ) (ha : 0 < a) (han : a < n) (m : ℕ), ∃ C : ℝ, ∀ y ∈ siegel n,
      ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
        (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) ^ m := by
  obtain ⟨hA, ⟨_, hK, hL⟩, _⟩ := hVW
  obtain ⟨N, hN⟩ := umg hn hA hK hL hφ h
  exact ⟨N, fun a ha han m =>
    cusp_decay (hA φ hφ).realSmooth ha han ((hA φ hφ).per a) (hc a ha han) h hN m⟩

end Selberg.Automorphic.Reduce
