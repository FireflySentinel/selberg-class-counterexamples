module

public import Lib.Analysis.Fourier.GaussianSum
public import Lib.Analysis.Fourier.Torus

@[expose] public section

open Matrix MeasureTheory TorusFourier
open scoped FourierTransform

namespace Real

variable {ι : Type*} [Fintype ι]

theorem poisson_summation {f : (ι → ℝ) → ℂ} (hf : Continuous f) (integrable : Integrable f)
    (uniform : SummableLocallyUniformly fun (n : ι → ℤ) (x : ι → ℝ) ↦ f fun i ↦ x i + n i)
    {g : (ι → ℤ) → ℂ}
    (transform : ∀ m : ι → ℤ, ∫ x : ι → ℝ, 𝐞 (-∑ i, m i * x i) * f x = g m)
    (summable : Summable g) (a : ι → ℝ) :
    HasSum (fun m ↦ g m * 𝐞 (∑ i, m i * a i)) (∑' n : ι → ℤ, f fun i ↦ a i + n i) := by
  let F (x : ι → ℝ) := ∑' n : ι → ℤ, f fun i ↦ x i + n i
  have periodic : IsPeriodic F := fun m x ↦ by
    simpa [F, add_assoc] using (Equiv.addLeft m).tsum_eq fun n ↦ f fun i ↦ x i + n i
  have continuous : Continuous F :=
    uniform.hasSumLocallyUniformly.continuous (.of_forall fun _ ↦ by fun_prop)
  obtain rfl : coeff F = g := funext fun m ↦ by
    have character (x : ι → ℝ) (n : ι → ℤ) :
        (𝐞 (-∑ i, m i * (x i + n i)) : ℂ) = 𝐞 (-∑ i, m i * x i) := isPeriodic_fourierChar m n x
    have twisted : Integrable fun x : ι → ℝ ↦ 𝐞 (-∑ i, m i * x i) * f x :=
      integrable.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1) (by simp)
    rw [← transform, ← integral_cube_tsum_translate twisted]
    simp only [F, coeff, character, tsum_mul_left]
  exact periodic.hasSum_coeff continuous summable a

end Real

namespace Matrix.PosDef

open Real

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
include hQ

theorem summableLocallyUniformly_gaussian : SummableLocallyUniformly
    fun (n : ι → ℤ) (x : ι → ℝ) ↦ (Q.gaussian fun i ↦ x i + n i : ℂ) := by
  obtain ⟨s, pos, long⟩ := hQ.exists_pos_mul_dotProduct_self_le
  refine summableLocallyUniformly_iff_hasSumLocallyUniformly.2
    (hasSumLocallyUniformly_of_forall_compact fun K hK ↦ ?_)
  obtain ⟨R, bounded⟩ := hK.isBounded.exists_norm_le
  obtain ⟨b, hb, -, le⟩ := exists_summable_gaussian_translate_le (ι := ι) pos 0 R
  refine .of_norm_le_summable hb fun n x hx ↦ ?_
  simpa [gaussian, Complex.norm_exp] using le long n x (bounded x hx)

theorem exists_hasSum_gaussian [DecidableEq ι] (a : ι → ℝ) :
    ∃ S R : ℝ, HasSum (fun n : ι → ℤ ↦ Q.gaussian fun i ↦ a i + n i) S ∧
      HasSum (fun n : ι → ℤ ↦ Q⁻¹.gaussian fun i ↦ n i) R ∧
      |S - (√Q.det)⁻¹| ≤ (√Q.det)⁻¹ * (R - 1) := by
  have uniform := hQ.summableLocallyUniformly_gaussian
  obtain ⟨S, hS⟩ : Summable fun n : ι → ℤ ↦ Q.gaussian fun i ↦ a i + n i :=
    mod_cast uniform.summable
  obtain ⟨R, hR⟩ : Summable fun n : ι → ℤ ↦ Q⁻¹.gaussian fun i ↦ n i := by
    simpa using hQ.inv.summableLocallyUniformly_gaussian.summable (x := 0)
  have poisson := poisson_summation (by fun_prop [gaussian]) hQ.integrable_gaussian.ofReal uniform
    (fun _ ↦ hQ.integral_fourierChar_mul_gaussian _) (.mul_left _ (mod_cast hR.summable)) a
  let t (m : ι → ℤ) : ℂ := (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian (fun i ↦ m i) * 𝐞 (∑ i, m i * a i)
  have series : HasSum t S := by simpa [t, ← Complex.ofReal_tsum, hS.tsum_eq] using poisson
  have norms : HasSum (‖t ·‖) ((√Q.det)⁻¹ * R) := by
    simpa [t, gaussian, Complex.norm_exp, abs_of_nonneg] using hR.mul_left _
  have rest : ‖S - t 0‖ ≤ (√Q.det)⁻¹ * R - ‖t 0‖ :=
    (hasSum_ite_sub_hasSum series 0).norm_le_of_bounded (hasSum_ite_sub_hasSum norms 0)
      fun m ↦ by split_ifs <;> simp
  have origin : t 0 = ((√Q.det)⁻¹ : ℝ) := by simp [t, gaussian, ← Pi.zero_def]
  rw [origin, Complex.norm_of_nonneg (by positivity), ← mul_sub_one] at rest
  exact ⟨S, R, hS, hR, mod_cast rest⟩

end Matrix.PosDef
