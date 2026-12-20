module

public import New.Model.Gaussian.Profile.Frame
public import New.Model.Gaussian.LogVolume.Basic

@[expose] public section

open Matrix Filter Discrete Discrete.PartitionProfile Real
open scoped NNReal

noncomputable section

namespace Gaussian

@[ext] structure GaussianRank (O : Type) [CommRing O] extends SylvesterRank O Label where
  convexOn_prod : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : κ → LocalPerm) (g' : ι → LocalPerm) m,
    ConvexOn ℝ .univ fun z : _ × _ => rank (frames g z.1) (frames g' z.2) m
  rank_frame_one : ∀ g b a, rank (fun _ : Unit => frame g b) (fun _ : Unit => frame g a) 1 =
    laplace (a.1 - b.1, a.2 + b.2)
  rank_localPerm_smul : ∀ {κ ι} [Fintype κ] [Fintype ι] (g : LocalPerm) (b : κ → Label)
    (a : ι → Label) m, rank (g • b) (g • a) m = rank b a m

namespace GaussianRank

open Symmetry (rotation)

variable {O : Type} [CommRing O] (N : GaussianRank O)

def rotate (c : UnitPair) : GaussianRank O where
  rank b a := N.rank (rotation c • b) (rotation c • a)
  rank_mul_mul_le m _ _ hp hq := N.rank_mul_mul_le m
    (hp · · · |>.imp_left (congrArg (rotation c • ·)))
    (hq · · · |>.imp_left (congrArg (rotation c • ·)))
  rank_sum_le _ _ := N.rank_sum_le _ _
  sum_le_rank _ _ := N.sum_le_rank _ _
  convexOn_prod g g' m := by
    choose k hk using exists_map_rotate_frame
    let T := (rotateCoeffs c).prodMap (.id (M := ℝ))
    simpa only [Pi.smul_def, frames, hk] using!
      (N.convexOn_prod (k ∘ g) (k ∘ g') m).comp_linearMap (.prodMap (T.compLeft _) (T.compLeft _))
  rank_frame_one g b a := by
    obtain ⟨k, hk⟩ := exists_map_rotate_frame g
    simp [Pi.smul_def, hk, N.rank_frame_one, laplace, ← map_sub, siteVariance_rotateCoeffs]
  rank_localPerm_smul g b a m := by
    obtain ⟨k, hk⟩ := exists_smul_rotate g
    have moved (p : Label) : k • rotation c • p = rotation c • g • p := Prod.ext (hk ..) rfl
    simpa only [Pi.smul_def, moved] using
      N.rank_localPerm_smul k (rotation c • b) (rotation c • a) m

theorem rotate_comm (c d) : (N.rotate c).rotate d = (N.rotate d).rotate c := by
  ext _ _ _ _ b a m
  obtain ⟨k, exchanged⟩ := exists_smul_rotate_rotate d c (Sum.elim b a · |>.1)
  have rows : k • rotation d • rotation c • b = rotation c • rotation d • b :=
    funext fun j => Prod.ext (exchanged (.inl j)) rfl
  have columns : k • rotation d • rotation c • a = rotation c • rotation d • a :=
    funext fun i => Prod.ext (exchanged (.inr i)) rfl
  simp only [rotate]
  rw [← rows, ← columns, N.rank_localPerm_smul]

variable {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']

def dilationSlope (t : ℝ≥0) : ValuedModule.LogVolume O Label where
  vol ρ _ _ _ v p := (N.rank 0 (t • p) v - Fintype.card ρ) / t
  mul_mul_le l v θ p p' le card _ _ := by
    have rank_le : N.rank 0 (t • p') (l * v * θ) ≤ N.rank 0 (t • p) v :=
      N.rank_mul_mul_le v .const fun k k' ne =>
        (le k k' ne).imp (congrArg (_ • ·)) (mul_le_mul_of_nonneg_left · t.2)
    exact div_le_div_of_nonneg_right (by grw [rank_le, card]) t.2
  add_le {_ _ _ _ _ _ _ _ v} u v' p p' _ _ := by
    have le_rank : N.rank 0 (t • p) v + N.rank 0 (t • p') v' ≤
        N.rank 0 (t • Sum.elim p p') (fromBlocks v u 0 v') := by
      convert N.le_rank_triangular (u := u) .. <;> simp [funext_iff]
    simp only [← add_div, ← add_sub_add_comm]
    exact div_le_div_of_nonneg_right (by grw [le_rank, Fintype.card_sum, Nat.cast_add]) t.2
  fromBlocks_eq p p' := by
    simp only [← add_div, ← add_sub_add_comm, ← N.rank_fromBlocks_zero_zero]
    congr! <;> simp [funext_iff]

theorem convexOn (b : κ → Label) (g : ι → LocalPerm) (m : Matrix κ ι O) :
    ConvexOn ℝ .univ fun a => N.rank b (frames g a) m := by
  obtain ⟨g', b, rfl⟩ := exists_frames b
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hsum
  have h := (N.convexOn_prod g' g m).2 (x := (b, x)) (y := (b, y))
    (Set.mem_univ _) (Set.mem_univ _) ha hc hsum
  change N.rank (frames g' (a • b + c • b)) (frames g (a • x + c • y)) m ≤
    a • N.rank (frames g' b) (frames g x) m + c • N.rank (frames g' b) (frames g y) m at h
  have hb : a • b + c • b = b := by
    calc a • b + c • b = (a + c) • b := (add_smul a c b).symm
      _ = b := by rw [hsum, one_smul]
  rwa [hb] at h

theorem rank_smul_le {θ : ℝ≥0} (le_one : θ ≤ 1) (b : κ → Label) (a : ι → Label)
    (a' : ι' → Label) (m) : N.rank b (Sum.elim a (θ • a')) m ≤
      (1 - θ) * N.rank b (Sum.elim a 0) m + θ * N.rank b (Sum.elim a a') m := by
  obtain ⟨g, z, rfl⟩ := exists_frames a
  obtain ⟨g', z', rfl⟩ := exists_frames a'
  have labels (w) : Sum.elim (frames g z) (frames g' w) = frames (Sum.elim g g') (Sum.elim z w) :=
    by simp [funext_iff]
  have mean : Sum.elim z (θ • z') = (1 - θ : ℝ) • Sum.elim z 0 + (θ : ℝ) • Sum.elim z z' := by
    funext i
    cases i with
    | inl i =>
      change z i = (1 - (θ : ℝ)) • z i + (θ : ℝ) • z i
      calc z i = (1 : ℝ) • z i := (one_smul ℝ (z i)).symm
        _ = ((1 - (θ : ℝ)) + (θ : ℝ)) • z i := by rw [sub_add_cancel]
        _ = _ := add_smul (1 - (θ : ℝ)) (θ : ℝ) (z i)
    | inr i =>
      change θ • z' i = (1 - (θ : ℝ)) • (0 : (Site →₀ ℝ) × ℝ) + (θ : ℝ) • z' i
      simp [NNReal.smul_def]
  have origin : 0 = frames g' 0 := by simp
  rw [← frames_smul, origin, labels, labels, labels, mean]
  exact (N.convexOn b _ m).2 trivial trivial (sub_nonneg.2 le_one) θ.2 (sub_add_cancel ..)

theorem rank_one [DecidableEq ι] (g : ι → LocalPerm) (β α) :
    N.rank (frames g β) (frames g α) (1 : Matrix ι ι O) =
      ∑ i, laplace ((α i).1 - (β i).1, (α i).2 + (β i).2) :=
  (N.toSylvesterRank.rank_one ..).trans (Finset.sum_congr rfl fun _ _ => N.rank_frame_one ..)

theorem rank_const_le (g b q) (m : Matrix κ ι O) : N.rank (frame g ∘ b) (fun _ => frame g q) m ≤
    ∑ k, laplace (q.1 - (b k).1, q.2 + (b k).2) := by
  classical
  simpa [← N.rank_one (fun _ => g) b fun _ => q] using!
    N.rank_mul_right_le (frame g ∘ b) (fun _ => frame g q) _ 1 m .const

end GaussianRank

end Gaussian
