module

public import New.Model.Geodesic.Basic

@[expose] public section

open Filter Topology Finset Function Real

namespace Tensor.Functional

open RandomPoint
open Fintype (card)

variable {O : Type} [ValuedSeminormedRing O] {ν : Seminorm ℝ Plane} {c d e x ε : ℝ} {v : Plane}
  {U : Set (TensorClass O Plane × ℝ)}

variable (U) in

def translatesObey : Set (Functional O Plane) := {f | ∀ a, U ⊆ (f.comap (· + a)).logBounds}

theorem isClosed_translatesObey : IsClosed (translatesObey U) := by
  simp only [translatesObey, Set.subset_def, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (Functional.continuous_apply _) continuous_const

variable (O x v) in

noncomputable abbrev lengthBound : TensorClass O Plane × ℝ := (.wire O 0 v, x * log 2)

theorem lengthBound_mem_logBounds {f : Functional O Plane} {p} :
    lengthBound O x v ∈ (f.comap (· + p)).logBounds ↔ f.dist p (p + v) ≤ x := by
  simp [add_comm v, log_pos]

variable (ν U) in

def IsLong (c : ℝ) : Prop := ∀ (B : Type) [Fintype B] (p v : B → Plane),
  ∃ f ∈ translatesObey U, ∑ b, (ν (v b) - c) ≤ ∑ b, f.dist (p b) (p b + v b)

theorem IsLong.of_pos (h : IsLong ν U c) (hε : 0 < ε) : IsLong ν U ε := by
  intro B _ p v
  classical
  obtain ⟨N, large⟩ := exists_lt_nsmul hε |c|
  have : NeZero N := ⟨by rintro rfl; simpa using large.not_ge⟩
  let a (k : B → Fin N) := ∑ b, (k b).val • v b
  let Line (b : B) := {b' // b' ≠ b} → Fin N
  let start (b) (r : Line b) := p b + ∑ b', (r b').val • v b'.1
  have lines (b) (g : Plane → ℝ) :
      ∑ k, g (p b + a k) = ∑ r, ∑ j ∈ range N, g (start b r + j • v b) := by
    rw [sum_comm, sum_range, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (.funSplitAt b _) _ _ fun k => ?_
    simp [a, start, Fintype.sum_eq_add_sum_subtype_ne _ b, add_comm, add_left_comm]
  obtain ⟨f, hf, long⟩ := h (Σ b, Line b) (Sigma.uncurry start) (N • v ·.1)
  have chain (x w n) :
      f.dist x (x + n • w) ≤ ∑ j ∈ range n, f.dist (x + j • w) (x + j • w + w) := by
    induction n with
    | zero => simp
    | succ n ih => grw [sum_range_succ, ← ih, ← f.dist_triangle, succ_nsmul, add_assoc]
  let slack (b x) := f.dist x (x + v b) - (ν (v b) - ε)
  have mean := calc ∑ _k : B → Fin N, 0
    _ ≤ ∑ b, ∑ r, (f.dist (start b r) (start b r + N • v b) - N * (ν (v b) - ε)) := by
        grw [le_abs_self c, large.le] at long
        simpa [Fintype.sum_sigma, ← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, ← mul_sub]
          using! long
    _ ≤ ∑ b, ∑ r, ∑ j ∈ range N, slack b (start b r + j • v b) := by
        grw [chain]
        simp [slack, mul_sub]
    _ = ∑ k, ∑ b, slack b (p b + a k) := by simp only [← lines, sum_comm (γ := B)]
  obtain ⟨k, -, le⟩ := exists_le_of_sum_le univ_nonempty mean
  exact ⟨f.comap (· + a k), fun a' => by simpa [comp_def, add_assoc] using hf (a' + a k),
    by simpa [slack, add_right_comm] using le⟩

theorem IsLong.insert_half (h : IsLong ν (insert (lengthBound O (2 * x) (v + v)) U) c)
    (near : lengthBound O d v ∈ U) : IsLong ν (insert (lengthBound O x v) U) (c + d) := by
  intro B _ p w
  obtain ⟨f, hf, long⟩ := h B p w
  obtain ⟨E, hE⟩ := f.exists_isMeanExtension
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let m (p : Plane) := along p (p + v) (1 / 2)
  have middle (p) : E.IsBetween (1 / 2) (of p) (m p) (of (p + v)) := hE.isBetween_along half ..
  refine ⟨E.comap m, fun a => Set.insert_subset ?new fun y hy => ?old, ?long⟩
  case new =>
    have backwards : E.IsBetween (1 / 2) (of (a + v)) (m a) (of a) := by
      constructor <;> rw [E.dist_comm, E.dist_comm (of (a + v))] <;>
        linarith [(middle a).left, (middle a).right]
    have halved : (E.comap m).dist a (a + v) ≤ x := by
      grw [dist_comap, E.dist_le_of_isBetween half backwards (middle _), dist_self, hE.dist_of,
        add_assoc, lengthBound_mem_logBounds.1 (hf a (.inl rfl))]
      linarith
    exact lengthBound_mem_logBounds.2 halved
  case old =>
    simpa [m, comp_def, add_assoc, ← add_mul] using
      hE.comap_along_le half (hf a (.inr hy)) (hf (a + v) (.inr hy))
  case long =>
    have moved (p) : E.dist (of p) (m p) ≤ 1 / 2 * d := by
      grw [(middle p).left, hE.dist_of, lengthBound_mem_logBounds.1 (hf p (.inr near))]
    have shorter (p q) : f.dist p q ≤ E.dist (m p) (m q) + d := by
      grw [← hE.dist_of, E.dist_triangle _ (m q), E.dist_triangle _ (m p), moved,
        E.dist_comm _ (of q), moved]
      linarith
    grw [shorter] at long
    simpa [sum_add_distrib, mul_add, ← sub_sub] using long

variable (long : IsLong ν U c) (short : ∀ v, lengthBound O (ν v + e) v ∈ U)
include long short

theorem IsLong.insert_div_pow (pos : 0 < c) (n : ℕ) (v) :
    IsLong ν (insert (lengthBound O (ν v + e / 2 ^ n) v) U) c := by
  induction n generalizing v with
  | zero => simpa [short]
  | succ n ih =>
    have double : ν (v + v) + e / 2 ^ n = 2 * (ν v + e / 2 ^ (n + 1)) := by
      simp [← two_smul ℝ v, map_smul_eq_mul, pow_succ, field]
    exact (insert_half (double ▸ ih (v + v)) (short v)).of_pos pos

theorem IsLong.exists_forall_abs_sub_le (hε : 0 < ε) {B : Type} [Fintype B] (p v : B → Plane) :
    ∃ f ∈ translatesObey U, ∀ b, |f.dist (p b) (p b + v b) - ν (v b)| ≤ ε := by
  classical
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * card B + 1)
  obtain ⟨n, excess⟩ : ∃ n : ℕ, e / 2 ^ n ≤ δ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop e).eventually_le_const hδ
      |>.exists
  let bound (b) := lengthBound O (ν (v b) + e / 2 ^ n) (v b)
  have sharp (J : Finset B) : IsLong ν (bound '' J ∪ U) δ := by
    induction J using Finset.induction_on with
    | empty => simpa using long.of_pos hδ
    | insert b J _ ih =>
      simpa [Set.image_insert_eq, Set.insert_union] using
        ih.insert_div_pow (.inr <| short ·) hδ n (v b)
  obtain ⟨f, hf, total⟩ := sharp univ B p v
  let slack (b) := ν (v b) + δ - f.dist (p b) (p b + v b)
  have nonneg (b) : 0 ≤ slack b := by
    grw [sub_nonneg, ← excess]
    exact lengthBound_mem_logBounds.1 (hf (p b) (.inl ⟨b, by simp, rfl⟩))
  have sum_le : ∑ b, slack b ≤ 2 * card B * δ := by
    simp [slack, sum_add_distrib] at total ⊢
    linarith
  refine ⟨f, fun a => Set.subset_union_right.trans (hf a), fun b => ?_⟩
  have le : slack b ≤ ∑ b, slack b := single_le_sum (fun b _ => nonneg b) (mem_univ b)
  exact abs_le.2 ⟨by linarith, by linarith [nonneg b]⟩

theorem IsLong.exists_dist_eq :
    ∃ H : Functional O Plane, U ⊆ H.logBounds ∧ ∀ p q, H.dist p q = ν (q - p) := by
  have compact : IsCompact (translatesObey U) :=
    isCompact_of_dist_le isClosed_translatesObey 0 fun p =>
      ⟨_, fun f hf => by simpa using lengthBound_mem_logBounds.1 (hf 0 (short p))⟩
  let error (f : Functional O Plane) (s : Plane × Plane) := f.dist s.1 (s.1 + s.2) - ν s.2
  have limit : 0 ∈ closure (error '' translatesObey U) := by
    have basis := (Metric.nhds_basis_closedBall (x := (0 : ℝ))).pi_self (ι := Plane × Plane)
    rw [← nhds_pi] at basis
    refine (mem_closure_iff_nhds_basis basis).2 fun (J, ε) ⟨finite, hε⟩ => ?_
    have := finite.fintype
    obtain ⟨f, hf, close⟩ := long.exists_forall_abs_sub_le short hε (B := J) (·.1.1) (·.1.2)
    exact ⟨_, ⟨f, hf, rfl⟩, fun t ht => mem_closedBall_zero_iff.2 (close ⟨t, ht⟩)⟩
  obtain ⟨H, hH, zero⟩ := (compact.image (by fun_prop)).isClosed.closure_subset limit
  refine ⟨H, by simpa using hH 0, fun p q => ?_⟩
  simpa [error, sub_eq_zero] using congrFun zero (p, q - p)

end Tensor.Functional
