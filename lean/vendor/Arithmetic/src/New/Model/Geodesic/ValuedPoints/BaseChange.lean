module

public import New.Model.Geodesic.Compactness
public import Lib.AsymptoticSpectrum.Tensor.RealPowers

@[expose] public section

open Finset Filter Real

namespace Tensor

open TensorClass

variable {O O' V W A : Type} [CommRing O] [CommRing O'] [Algebra O O'] {v : ValuedPoint O'}
  [Fintype A] {g : V → W} {τ : Partitions W A}

namespace ValuedPoint

variable (v) in

noncomputable abbrev boundBaseChange : TensorClass O V × ℝ →+ TensorClass v.Ω V × ℝ :=
  (TensorClass.map (algebraMap O v.Ω)).prodMap (.id ℝ)

variable {p : TensorClass O V × ℝ} {B : Set (TensorClass O V × ℝ)}

variable (v B) in

def localLogBounds : Set (TensorClass O V × ℝ) := {p | v.boundBaseChange p ≼ v.boundBaseChange '' B}

theorem subset_localLogBounds : B ⊆ v.localLogBounds B :=
  fun _ h => isAsympRestriction_of_mem ⟨_, h, rfl⟩

theorem mem_localLogBounds_of_le {a b x} (hb : (b, x) ∈ v.localLogBounds B) (le : a ≤ b) :
    (a, x) ∈ v.localLogBounds B :=
  isAsympRestriction_mono hb (map_mono le) le_rfl

open scoped Pointwise in

theorem add_mem_localLogBounds {q B' C} (hp : p ∈ v.localLogBounds B) (hq : q ∈ v.localLogBounds B')
    (subset : B + B' ⊆ C) : p + q ∈ v.localLogBounds C := by
  have product := IsAsympRestriction.add hp hq
  rw [← map_add, ← Set.image_add] at product
  exact product.mono (Set.image_mono subset)

theorem exists_images_val_le {δ e : ℝ} {S : A → O}
    (hull : ImagesInHull δ e (v.boundBaseChange p) (v.boundBaseChange '' B))
    (hS : S ∈ (push g p.1).images τ) :
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass O V × ℝ) (R : J → A → O),
      Fintype.card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (push g (q j).1).images τ) ∧
      ∀ (φ : A → O) (t : ℝ), (∀ j, (q j).2 ≤ t → φ ⬝ᵥ R j = 0) →
        v.val (algebraMap O O' (φ ⬝ᵥ S)) ≤ exp (p.2 + e - t) := by
  let f := algebraMap O v.Ω
  obtain ⟨J, _, _, D, few, mem, image, bound⟩ :=
    hull g τ (f ∘ S) ((images_push_map g).ge ⟨S, hS, rfl⟩)
  choose q mem extension using mem
  obtain rfl := funext extension
  choose R image D_eq using fun j => (images_push_map g).le (image j)
  refine ⟨J, _, q, R, few, mem, image, fun φ t vanishes => ?_⟩
  have form : mass (f ∘ φ) ≤ exp (0 : NNReal) := by simp [mass, v.norm_eq_zero]
  have term (j) : abv v.Ω (f ∘ φ ⬝ᵥ D j) < exp ((q j).2 - t) := by
    rw [← D_eq, ← RingHom.map_dotProduct, abv_algebraMap]
    obtain le | lt := le_or_gt (q j).2 t
    · simp [vanishes j le, exp_pos]
    · grw [v.le_one]
      simpa
  simpa [← RingHom.map_dotProduct, f] using! (bound _ 0 form (-t) term).le

end ValuedPoint

end Tensor
