module

public import New.Model.Gaussian.Profile.Copies

@[expose] public section

open Discrete Discrete.PartitionProfile
open scoped NNReal

noncomputable section

namespace Gaussian

abbrev Label : Type := PartitionProfile × ℝ

instance : MulAction Symmetry Label where
  smul φ p := (φ • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul φ φ' p := Prod.ext (mul_smul φ φ' p.1) rfl

@[simp] theorem Label.smul_mk (φ : Symmetry) (x : PartitionProfile) (β : ℝ) :
    φ • (x, β) = (φ • x, β) := rfl

instance : SMulCommClass Symmetry ℝ≥0 Label where
  smul_comm φ t p := Prod.ext (smul_comm φ t p.1) rfl

instance : AddAction ℝ Label where
  vadd c p := (p.1, p.2 + c)
  zero_vadd p := Prod.ext rfl (add_zero _)
  add_vadd c c' p := Prod.ext rfl (show p.2 + (c + c') = p.2 + c' + c by ring)

theorem Label.vadd_def (c : ℝ) (p : Label) : c +ᵥ p = (p.1, p.2 + c) := rfl

def frame (g : LocalPerm) (a : (Site →₀ ℝ) × ℝ) : Label := (g • ofCoeffs a.1, a.2)

theorem exists_frame (p : Label) : ∃ g a, frame g a = p :=
  p.1.exists_eq.imp fun _ ⟨ξ, eq⟩ => ⟨(ξ, p.2), Prod.ext eq rfl⟩

@[simp] def frames {ι : Type} (g : ι → LocalPerm) (a : ι → (Site →₀ ℝ) × ℝ) (i : ι) : Label :=
  frame (g i) (a i)

theorem exists_frames {ι : Type} (p : ι → Label) : ∃ g a, frames g a = p := by
  simpa only [funext_iff, Classical.skolem] using! (exists_frame <| p ·)

theorem frame_smul (g) (c : ℝ≥0) (a) : frame g (c • a) = c • frame g a := by
  simp [frame, nnreal_smul_smul_ofCoeffs]

theorem frames_smul {ι : Type} (g) (c : ℝ≥0) (a : ι → _) : frames g (c • a) = c • frames g a :=
  funext fun _ => frame_smul ..

@[simp] theorem frame_zero (g) (β : ℝ) : frame g (0, β) = (0, β) := by
  simp [frame, ofCoeffs_zero, PartitionProfile.smul_zero]

@[simp] theorem frame_origin (g) : frame g 0 = 0 := frame_zero g 0

@[simp] theorem frames_zero {ι : Type} (g : ι → _) : frames g 0 = 0 :=
  funext fun _ => frame_origin _

theorem exists_map_rotate_frame (g) : ∃ k, ∀ c a,
    Symmetry.rotation c • frame g a = frame k ((rotateCoeffs c).prodMap .id a) :=
  (exists_smul_rotate g).imp fun _ hk _ _ =>
    Prod.ext ((hk ..).symm.trans (congrArg _ (rotate_ofCoeffs ..))) rfl

def laplace (a : (Site →₀ ℝ) × ℝ) : ℝ := Real.exp (a.2 + siteVariance a.1 / 2)

@[simp] theorem laplace_zero (β : ℝ) : laplace (0, β) = Real.exp β := by
    simp [laplace, siteVariance]

open Filter Topology in

theorem tendsto_slope_sum_laplace {ι : Type} [Fintype ι] (a : ι → (Site →₀ ℝ) × ℝ) :
    Tendsto (fun t : ℝ => (∑ j, laplace (t • a j) - Fintype.card ι) / t) (𝓝[>] 0)
      (𝓝 (∑ j, (a j).2)) := by
  have deriv (j) : HasDerivAt (fun t : ℝ => laplace (t • a j)) (a j).2 0 := by
    simpa [laplace, mul_div_assoc] using ((hasDerivAt_mul_const (a j).2).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (siteVariance (a j).1 / 2))).exp
  simpa [inv_mul_eq_div, Prod.zero_eq_mk] using
    (HasDerivAt.fun_sum (u := .univ) fun j _ => deriv j).tendsto_slope_zero_right

end Gaussian
