module

public import SelbergDefinitions.Induction.Averages
public import SelbergOrthogonality.Induction.Exhaust

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]

section

variable [MeasurableSpace H] [BorelSpace H]

instance probHaar : IsHaarMeasure (prob H) := isHaarMeasure_haarMeasure _

instance probOne : IsProbabilityMeasure (prob H) := ⟨haarMeasure_self (K₀ := ⊤)⟩

instance probRight : IsMulRightInvariant (prob H) := by
  refine ⟨fun k => ?_⟩
  have h := map_right_mul_eq_modularCharacterFun_smul (prob H) k
  have h1 : modularCharacterFun k = 1 := by
    have hu := congrArg (fun μ : Measure H => μ Set.univ) h
    simp only [Measure.smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] at hu
    exact_mod_cast hu.symm
  rw [h,h1,one_smul]

end

theorem avg_const (c : ℂ) : avg (fun _ : H => c) = c := by
  borelize H
  simp [avg]

theorem avg_mul (c : ℂ) (F : H → ℂ) :
    avg (fun k => c * F k) = c * avg F := by
  borelize H
  exact integral_const_mul _ _

theorem avg_left (h : H) (F : H → ℂ) : avg (fun k => F (h*k)) = avg F := by
  borelize H
  exact integral_mul_left_eq_self F h

theorem avg_right (h : H) (F : H → ℂ) : avg (fun k => F (k*h)) = avg F := by
  borelize H
  exact integral_mul_right_eq_self F h

theorem avg_sum {ι : Type*} (s : Finset ι) (F : ι → H → ℂ) (hc : ∀ i, Continuous (F i)) :
    avg (fun k => ∑ i ∈ s, F i k) = ∑ i ∈ s, avg (F i) := by
  borelize H
  exact integral_finsetSum s (fun i _ => (hc i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem avg_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (F : X → J → ℂ) (hc : Continuous (Function.uncurry F)) : Continuous fun x => avg (F x) := by
  borelize J
  simpa [avg, setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := prob J) hc isCompact_univ

theorem avg_swap [SecondCountableTopology H] [SecondCountableTopology J]
    (F : H → J → ℂ) (hc : Continuous (Function.uncurry F)) :
    avg (fun x => avg (F x)) = avg (fun y => avg (fun x => F x y)) := by
  borelize H J
  exact integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

def Tiles {ι : Type*} (r : ι → H) (j : J →* H) : Prop :=
  ∀ k : H, ∃! i, ∃ v, k = r i * j v

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
theorem tile_const {ι : Type*} [Fintype ι] {r : ι → H} {j : J →* H}
    (ht : Tiles r j) (F : H → ℂ) (k : H) :
    (∑ i, avg fun v => F (k*(r i * j v))) = ∑ i, avg fun v => F (r i * j v) := by
  classical
  choose s hs using fun i => (ht (k * r i)).exists
  choose b hb using hs
  have hsi : Function.Injective s := by
    intro a c he
    apply (ht (r a)).unique
    · exact ⟨1,by simp⟩
    refine ⟨(b c)⁻¹ * b a,?_⟩
    apply mul_left_cancel (a := k)
    rw [← mul_assoc,hb,hb,he,map_mul,map_inv]
    group
  let e := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsi)
  rw [← Equiv.sum_comp e (fun i => avg fun v => F (r i * j v))]
  apply sum_congr rfl
  intro i _
  rw [← avg_left (b i) (fun v => F (r (e i) * j v))]
  simp only [← mul_assoc, hb, map_mul]
  rfl

theorem tile_avg [SecondCountableTopology H] [LocallyCompactSpace H] [SecondCountableTopology J]
    {ι : Type*} [Fintype ι] {r : ι → H} {j : J →* H}
    (ht : Tiles r j) (hj : Continuous j) (F : H → ℂ) (hc : Continuous F) :
    (Fintype.card ι : ℂ) * avg F = ∑ i, avg fun v => F (r i * j v) := by
  let U : ι → H → J → ℂ := fun i k v => F (k*(r i * j v))
  have h (i : ι) : Continuous (Function.uncurry (U i)) := by
    unfold U Function.uncurry
    fun_prop
  calc
    (Fintype.card ι : ℂ) * avg F = ∑ _i : ι, avg (fun _ : J => avg F) := by
      simp_rw [avg_const, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ i, avg (fun v => avg (fun k => U i k v)) := by
      simp only [U, avg_right]
    _ = avg (fun k => ∑ i, avg (U i k)) := by
      rw [avg_sum univ (fun i k => avg (U i k)) (fun i => avg_cont _ (h i))]
      simp_rw [fun i => avg_swap _ (h i)]
    _ = ∑ i, avg fun v => F (r i * j v) := by
      have hc0 : (fun k : H => ∑ i, avg (U i k)) = fun _ => ∑ i, avg fun v => F (r i * j v) := by
        funext k
        exact tile_const ht F k
      rw [hc0, avg_const]

end Selberg.Induction.PadicModel
