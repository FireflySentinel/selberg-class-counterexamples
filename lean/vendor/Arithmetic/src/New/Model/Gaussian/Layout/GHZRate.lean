module

public import Lib.Topology.MinkowskiSum
public import New.Model.Geodesic.Basic

@[expose] public section

open Real TopologicalSpace NonemptyCompacts Metric

namespace Tensor.GeodesicFunctional

variable {K : Type} [ValuedSeminormedRing K] {ι : Type} [Fintype ι] [Nonempty ι]
  (F : GeodesicFunctional K) {S T : NonemptyCompacts Plane} {y : ι → Plane}

theorem convexOn_ghzRate : ConvexOn ℝ Set.univ fun y : ι → Plane => F.ghzRate y := by
  refine ⟨convex_univ, fun y _ y' _ s r hs hr sum => ?_⟩
  obtain rfl : s = 1 - r := eq_sub_of_add_eq sum
  have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hs⟩
  exact F.ghzRate_le_of_isBetween mem fun v => F.isBetween _ _ r mem

theorem exists_ghzRate_le {C : Set Plane} (h : ∀ v, y v ∈ convexHull ℝ C) :
    ∃ z : ι → Plane, (∀ v, z v ∈ C) ∧ F.ghzRate y ≤ F.ghzRate z := by
  simpa using F.convexOn_ghzRate.exists_ge_of_mem_convexHull (t := Set.univ.pi fun _ => C) (by simp)
    (by simpa [convexHull_pi] using h)

noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ :=
  ⨆ y : Σ n, Fin (n + 1) → S, F.ghzRate fun i => (y.2 i : Plane)

@[bound] theorem ghzRateOn_nonneg (S) : 0 ≤ F.ghzRateOn S :=
  Real.iSup_nonneg fun _ => F.ghzRate_nonneg _

theorem ghzRate_le_ghzRateOn (h : ∀ v, y v ∈ S) : F.ghzRate y ≤ F.ghzRateOn S := by
  obtain ⟨C, around, -⟩ := (convex_convexHull ℝ _)
    |>.exists_subset_interior_convexHull_finset_of_isCompact S.isCompact.convexHull Filter.univ_mem
  have polygon : ↑S ⊆ convexHull ℝ (C : Set Plane) :=
    (subset_convexHull ..).trans (around.trans interior_subset)
  have bound (z : Σ n, Fin (n + 1) → S) :
      F.ghzRate (z.2 · : _ → Plane) ≤ F.ghzRate fun c : C => c :=
    have ⟨_, corners, le⟩ := F.exists_ghzRate_le fun i => polygon (z.2 i).2
    le.trans (F.ghzRate_mono (by simpa [Set.range_subset_iff] using corners))
  let e := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := ι))).symm
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 bound⟩ ⟨_, fun i => ⟨_, h (e.symm i)⟩⟩ ?_
  exact F.ghzRate_mono (e.symm.surjective.range_comp y).ge

theorem ghzRateOn_le_of_subset_convexHull (h : ↑S ⊆ convexHull ℝ (T : Set Plane)) :
    F.ghzRateOn S ≤ F.ghzRateOn T :=
  ciSup_le fun z =>
    have ⟨_, mem, le⟩ := F.exists_ghzRate_le fun i => h (z.2 i).2
    le.trans (F.ghzRate_le_ghzRateOn mem)

@[gcongr] theorem ghzRateOn_mono (h : S ≤ T) : F.ghzRateOn S ≤ F.ghzRateOn T :=
  F.ghzRateOn_le_of_subset_convexHull (.trans h (subset_convexHull ..))

theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.dist p q := by
  refine le_antisymm (ciSup_le fun z => F.ghzRate_mono ?_) (F.ghzRate_le_ghzRateOn (by simp))
  rw [Matrix.range_cons_cons_empty]
  exact Set.range_subset_iff.2 fun i => (z.2 i).2

@[simp] theorem ghzRateOn_singleton (p : Plane) : F.ghzRateOn {p} = 0 := by
  simpa [insert] using F.ghzRateOn_pair p p

@[simp] theorem ghzRateOn_zero : F.ghzRateOn 0 = 0 := F.ghzRateOn_singleton 0

theorem exists_forall_diam_le (l : ℝ) :
    ∃ d, ∀ S, F.ghzRateOn S ≤ l → diam (S : Set Plane) ≤ d := by
  obtain ⟨c, pos, normed⟩ := F.exists_mul_norm_le
  refine ⟨l / c, fun S rate =>
    diam_le_of_forall_dist_le_of_nonempty S.nonempty fun p hp q hq => (le_div_iff₀' pos).2 ?_⟩
  calc c * dist p q ≤ F.ghzRateOn {p, q} := by
        grw [dist_eq_norm', normed, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn S := F.ghzRateOn_mono (Set.pair_subset hp hq)
    _ ≤ l := rate

theorem convexOn_ghzRateOn : ConvexOn ℝ .univ F.ghzRateOn := by
  refine ⟨convex_univ, fun S _ T _ a b ha hb sum => ciSup_le fun x => ?_⟩
  choose y hy z hz eq using fun i => mem_smul_add_smul.1 (x.2 i).2
  grw [← funext eq, ← F.ghzRate_le_ghzRateOn hy, ← F.ghzRate_le_ghzRateOn hz]
  exact F.convexOn_ghzRate.2 trivial trivial ha hb sum

@[fun_prop] theorem continuous_ghzRateOn : Continuous F.ghzRateOn :=
  continuous_of_convexOn F.ghzRateOn_nonneg (fun _ _ => F.ghzRateOn_mono) F.convexOn_ghzRateOn

variable [F.IsHomogeneous] (S T)

theorem ghzRate_smul (y : ι → Plane) {t : ℝ} (ht : 0 < t) :
    F.ghzRate (t • y) = t * F.ghzRate y := by
  rw [Functional.ghzRate, IsHomogeneous.comap_smul y _ ht,
    logb_rpow_eq_mul_logb_of_pos (by simp [F.comap_ghz, exp_pos])]
  rfl

theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S := by
  have ge (S) {t : ℝ} (pos : 0 < t) : t * F.ghzRateOn S ≤ F.ghzRateOn (t • S) := by
    rw [ghzRateOn, mul_iSup_of_nonneg pos.le]
    exact ciSup_le fun y => (F.ghzRate_smul _ pos).ge.trans <|
      F.ghzRate_le_ghzRateOn fun i => Set.smul_mem_smul_set (y.2 i).2
  obtain rfl | pos := ht.eq_or_lt
  · simp
  refine le_antisymm ?_ (ge S pos)
  simpa [pos.ne', inv_mul_le_iff₀ pos] using ge (t • S) (inv_pos.2 pos)

theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T := by
  have mean : F.ghzRateOn ((2⁻¹ : ℝ) • (2 : ℝ) • S + (2⁻¹ : ℝ) • (2 : ℝ) • T) ≤ _ :=
    F.convexOn_ghzRateOn.2 trivial trivial (by simp) (by simp) (by norm_num)
  simpa [F.ghzRateOn_smul, smul_smul] using mean

@[simp] theorem ghzRateOn_singleton_add (c : Plane) : F.ghzRateOn ({c} + S) = F.ghzRateOn S := by
  have le (S c) : F.ghzRateOn ({c} + S) ≤ F.ghzRateOn S := by simpa using F.ghzRateOn_add_le {c} S
  have back : S ≤ {-c} + ({c} + S) := fun p hp => by simpa
  exact (le S c).antisymm ((F.ghzRateOn_mono back).trans (le ..))

end Tensor.GeodesicFunctional
