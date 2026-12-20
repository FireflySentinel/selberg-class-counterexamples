module

public import New.Model.Gaussian.Rank.Defs

@[expose] public section

open Matrix Filter Topology Discrete PartitionProfile ValuedModule
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]

namespace GaussianRank

section Rate

variable (N : GaussianRank O) (t : ℝ≥0) (v : Matrix ρ κ O) (p : κ → Label)
  (g : κ → LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ)

theorem rank_zero_one [DecidableEq κ] :
    N.rank 0 (frames g a) (1 : Matrix κ κ O) = ∑ i, laplace (a i) := by
  simpa using N.rank_one g 0 a

theorem rank_zero_le : N.rank 0 (frames g a) v ≤ ∑ i, laplace (a i) := by
  classical
  simpa [← N.rank_zero_one g] using!
    N.rank_mul_mul_le (b := 0) 1 (p := v) .const (.one (a := frames g a))

theorem dilationSlope_rotate (a) :
    (N.rotate a).dilationSlope t v p = N.dilationSlope t v (Symmetry.rotation a • p) := by
  simp [dilationSlope, rotate, Pi.smul_def, Pi.zero_def, Prod.zero_eq_mk, smul_comm _ t]

theorem dilationSlope_localPerm_smul (g : LocalPerm) :
    N.dilationSlope t v (g • p) = N.dilationSlope t v p := by
  let φ := Symmetry.ofLocalPerm g
  have moved : N.rank (φ • 0) (φ • t • p) v = N.rank 0 (t • p) v := N.rank_localPerm_smul ..
  simpa [Pi.smul_def, Pi.zero_def, Prod.zero_eq_mk, smul_comm φ] using!
    congr(($moved - Fintype.card ρ) / t)

theorem convexOn_dilationSlope :
    ConvexOn ℝ .univ (N.dilationSlope t v <| frames g ·) := by
  have rank : ConvexOn ℝ .univ fun a => N.rank 0 (t • frames g a) v := by
    simpa [← frames_smul] using!
      (N.convexOn 0 g v).comp_linearMap ((t : ℝ) • .id)
  simpa [dilationSlope, div_eq_inv_mul] using!
    (rank.add_const (-Fintype.card ρ : ℝ)).smul (inv_nonneg.2 t.2)

theorem convexOn_rank_smul : ConvexOn ℝ .univ fun s : ℝ => N.rank 0 (frames g (s • a)) v :=
  (N.convexOn 0 g v).comp_linearMap (.toSpanSingleton ℝ _ a)

theorem tendsto_rank_smul_add (b) (e : κ → ℝ) :
    Tendsto (fun t : ℝ≥0 => N.rank b (e +ᵥ t • p) v) (𝓝 0)
      (𝓝 (N.rank b (0, e ·) v)) := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (t : ℝ) := N.rank b (frames g (t • a + (0, e ·))) v
  have convex : ConvexOn ℝ .univ f :=
    ((N.convexOn b g v).translate_left _).comp_linearMap (.toSpanSingleton ℝ _ a)
  have scaled (t : ℝ≥0) : N.rank b (e +ᵥ t • frames g a) v = f t := by
    rw [← frames_smul]
    simp [f, Pi.vadd_def', Label.vadd_def, frames.eq_unfold, frame, NNReal.smul_def]
  have origin : N.rank b (0, e ·) v = f 0 := by simp [f, frames.eq_unfold]
  simp only [scaled, origin]
  exact (convex.locallyLipschitz.continuous.comp NNReal.continuous_coe).tendsto 0

variable {t v}

theorem rank_zero_zero (hv : v.mulVec.Surjective) : N.rank 0 0 v = Fintype.card ρ := by
  classical
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have identity : N.rank 0 0 (1 : Matrix ρ ρ O) = Fintype.card ρ := by
    simpa using N.rank_one (ι := ρ) 1 0 0
  rw [← identity]
  apply le_antisymm
  · exact v.one_mul ▸ N.rank_mul_right_le 0 0 0 1 v .const
  · exact hw ▸ N.rank_mul_right_le 0 0 0 v w .const

theorem dilationSlope_eq_slope (hv : v.mulVec.Surjective) : N.dilationSlope t v (frames g a) =
    slope (fun s : ℝ => N.rank 0 (frames g (s • a)) v) 0 t := by
  simp [dilationSlope, slope_def_field, ← frames_smul, NNReal.smul_def, N.rank_zero_zero hv]

theorem dilationSlope_mem_Icc (hv : v.mulVec.Surjective) (ht : t ∈ Set.Ioc 0 1) :
    N.dilationSlope t v (frames g a) ∈
      Set.Icc (Fintype.card ρ - ∑ i, laplace (-a i)) (∑ i, laplace (a i) - Fintype.card ρ) := by
  obtain ⟨pos, le_one⟩ := ht
  let f (s : ℝ) := N.rank 0 (frames g (s • a)) v
  have zero := N.rank_zero_zero hv
  have mono := (N.convexOn_rank_smul v g a).slope_mono (Set.mem_univ 0)
  rw [N.dilationSlope_eq_slope g a hv]
  constructor
  · calc _ ≤ Fintype.card ρ - f (-1) := by
          gcongr
          change N.rank 0 (frames g ((-1 : ℝ) • a)) v ≤ _
          rw [show (-1 : ℝ) • a = -a from neg_one_smul ℝ a]
          exact N.rank_zero_le v g (-a)
      _ = slope f 0 (-1) := by simp [slope_def_field, f, zero, div_neg]
      _ ≤ slope f 0 t := mono (by simp) (by simpa using pos.ne') (by linarith [t.coe_nonneg])
  · calc slope f 0 t ≤ slope f 0 1 := mono (by simpa using pos.ne') (by simp) le_one
      _ ≤ _ := by simpa [slope_def_field, f, zero] using N.rank_zero_le v g a

theorem tendsto_dilationSlope_smul_sub (hv : v.mulVec.Surjective) {c : ℝ≥0} (pos : 0 < c) :
    Tendsto (fun t => N.dilationSlope t v (c • p) - c * N.dilationSlope t v p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨y, limit⟩ : ∃ y, Tendsto (N.dilationSlope · v p) (𝓝[>] 0) (𝓝 y) := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    have deriv := (N.convexOn_rank_smul v g a).hasDerivWithinAt_rightDeriv_of_mem_interior
      (x := 0) (by simp)
    exact ⟨_, by simpa only [N.dilationSlope_eq_slope g a hv] using!
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 deriv).comp (NNReal.map_coe_nhdsGT 0).le⟩
  have small : Tendsto (· * c) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using TendstoNhdsWithinIoi.mul_const (c := 0) pos tendsto_id
  have scaled (t) : N.dilationSlope t v (c • p) = c * N.dilationSlope (t * c) v p := by
    simp only [dilationSlope, mul_smul, NNReal.coe_mul]
    field
  simpa [scaled, mul_sub] using ((limit.comp small).sub limit).const_mul (c : ℝ)

end Rate

end GaussianRank

end Gaussian
