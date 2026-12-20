module

public import Lib.Convex.Bounded
public import Lib.LinearAlgebra.Denominator.FractionField
public import New.Foundations.RankModule.LogVolume
public import New.Model.Gaussian.Profile.Frame

@[expose] public section

open Matrix Finset ValuedModule Discrete
open scoped NNReal

noncomputable section

namespace Gaussian

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]

instance : Preorder PartitionProfile where
  le := Eq
  le_refl := .refl
  le_trans _ _ _ := .trans

abbrev _root_.Matrix.bordered [DecidableEq ρ] (v : Matrix ρ κ O) : Matrix ρ (κ ⊕ ρ) O :=
  v.fromCols 1

theorem _root_.Matrix.bordered_mulVec_surjective [DecidableEq ρ] (v : Matrix ρ κ O) :
    v.bordered.mulVec.Surjective :=
  fun y => ⟨Sum.elim 0 y, by simp⟩

variable (f : LogVolume O Label)

def _root_.ValuedModule.LogVolume.pairLogVolume (p : Label) (r : ℝ) : ℝ :=
  f (1 : Matrix Unit Unit O).bordered (Sum.elim (fun _ => p) fun _ => (0, r))

def _root_.ValuedModule.LogVolume.HasOrderGE (a : O) (e : ℝ) : Prop :=
  f (a • 1 : Matrix Unit Unit O).bordered (Sum.elim 0 fun _ => (0, -e)) =
    f (1 : Matrix Unit Unit O) fun _ => (0, -e)

variable (O) in

structure ConvexLogVolume extends LogVolume O Label where
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Label),
    vol (1 : Matrix ι ι O) p = ∑ i, (p i).2
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O}, v.mulVec.Surjective → ∀ p, vol v (g • p) = vol v p
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (vol v <| frames g ·)

theorem ConvexLogVolume.raise (J : ConvexLogVolume O) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p) (c : ℝ) : J.vol v (c +ᵥ p) = J.vol v p + Fintype.card ρ * c := by
  classical
  obtain ⟨g, a, rfl⟩ := exists_frames p
  let f (a) := J.vol v (frames g a)
  let e : κ → (Site →₀ ℝ) × ℝ := fun _ => (0, c)
  have line (t : ℝ) := calc f (t • e)
    _ = J.vol v fun _ => (0, t * c) := by simp [f, e, frames.eq_unfold]
    _ ≤ J.vol (1 : Matrix ρ ρ O) fun _ => (0, t * c) :=
        J.vol_le_of_ker_mul_le_ker v .const (by simpa) hv (by simp) rfl
    _ = t * (Fintype.card ρ * c) := by simp [J.one, mul_left_comm]
  have parallel : f (a + e) = f a + Fintype.card ρ * c :=
    (J.convexOn hv g).apply_add_eq_of_le_on_line line a
  simpa [f, e, frames.eq_unfold, frame] using! parallel

variable (O) in

structure GaussianLogVolume extends ConvexLogVolume O where
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ O}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, vol v (c • p) = c * vol v p
  pairLogVolume_zero_le : ∀ g a, toLogVolume.pairLogVolume (frame g a) 0 ≤ laplace a
  le_pairLogVolume_sub : ∀ g ξ, siteVariance ξ = 12 →
    letI M := toLogVolume.pairLogVolume (frame g (ξ, 1))
    Real.exp (-5) ≤ M 0 - M (-5)

end Gaussian
