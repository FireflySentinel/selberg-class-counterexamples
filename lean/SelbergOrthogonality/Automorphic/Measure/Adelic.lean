module

public import SelbergOrthogonality.Automorphic.Measure.GLReal
public import SelbergOrthogonality.Automorphic.Reduce.Siegel
public import SelbergOrthogonality.Automorphic.Cusp.Central
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology ENNReal Matrix Set IsDedekindDomain

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

instance measurableSpace_GLf : MeasurableSpace (GL (Fin n) FiniteAdeles) := borel _

instance borelSpace_GLf : BorelSpace (GL (Fin n) FiniteAdeles) := ⟨rfl⟩

instance countable_matrix_rat : Countable (Matrix (Fin n) (Fin n) ℚ) :=
  inferInstanceAs (Countable (Fin n → Fin n → ℚ))

instance countable_GL_rat : Countable (GL (Fin n) ℚ) := Units.val_injective.countable

instance countable_matrix_int : Countable (Matrix (Fin n) (Fin n) ℤ) :=
  inferInstanceAs (Countable (Fin n → Fin n → ℤ))

instance countable_GL_int : Countable (GL (Fin n) ℤ) := Units.val_injective.countable

theorem isCompact_Kf : IsCompact (Kf n : Set (GL (Fin n) FiniteAdeles)) := Cusp.isCompact_Kf

instance sigmaCompactSpace_GLf : SigmaCompactSpace (GL (Fin n) FiniteAdeles) := by
  refine SigmaCompactSpace.of_countable
    (range fun γ : GL (Fin n) ℚ => (fun k => ratGL n γ * k) '' (Kf n : Set (GL (Fin n) FiniteAdeles)))
    (countable_range _) ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    exact isCompact_Kf.image (continuous_const.mul continuous_id)
  · refine eq_univ_of_forall fun g => ?_
    obtain ⟨γ, k, hk, rfl⟩ := strong_approximation g
    exact mem_sUnion.mpr ⟨_, ⟨γ, rfl⟩, k, hk, rfl⟩

def KfCompacts (n : ℕ) : TopologicalSpace.PositiveCompacts (GL (Fin n) FiniteAdeles) where
  carrier := Kf n
  isCompact' := isCompact_Kf
  interior_nonempty' := ⟨1, isOpen_Kf.interior_eq.symm ▸ (Kf n).one_mem⟩

def haarF (n : ℕ) : Measure (GL (Fin n) FiniteAdeles) := haarMeasure (KfCompacts n)

instance isHaarMeasure_haarF : IsHaarMeasure (haarF n) := isHaarMeasure_haarMeasure _

theorem haarF_Kf : haarF n (Kf n) = 1 :=
  haarMeasure_self (K₀ := KfCompacts n)

def haarA (n : ℕ) : Measure (AdelicGL n) := (haarR n).prod (haarF n)

instance isHaarMeasure_haarA : IsHaarMeasure (haarA n) := by
  unfold haarA; infer_instance

def rationalHom (n : ℕ) : GL (Fin n) ℚ →* AdelicGL n :=
  MonoidHom.prod (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) (ratGL n)

theorem rationalHom_apply (γ : GL (Fin n) ℚ) : rationalHom n γ = rationalPoint γ := rfl

instance mulAction_rat : MulAction (GL (Fin n) ℚ) (AdelicGL n) := MulAction.compHom _ (rationalHom n)

theorem smul_def (γ : GL (Fin n) ℚ) (x : AdelicGL n) : γ • x = rationalPoint γ * x := rfl

instance measurableConstSMul_rat : MeasurableConstSMul (GL (Fin n) ℚ) (AdelicGL n) :=
  ⟨fun γ => measurable_const_mul (rationalPoint γ)⟩

instance sMulInvariantMeasure_rat (μ : Measure (AdelicGL n)) [IsMulLeftInvariant μ] :
    SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ :=
  ⟨fun γ s _ => measure_preimage_mul μ (rationalPoint γ) s⟩

theorem rat_isInt_of_mem {q : ℚ} (h : algebraMap ℚ FiniteAdeles q ∈ intAdeles) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hv : ∀ v : HeightOneSpectrum ℤ, v.valuation ℚ q ≤ 1 := by
    intro v
    rw [← valued_algebraMap, ← finiteAdeles_algebraMap_apply]
    exact (mem_intAdeles.mp h) v
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ q hv
  exact ⟨z, by simpa using hz⟩

theorem ratGL_apply (γ : GL (Fin n) ℚ) (i j : Fin n) :
    ((ratGL n γ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j =
      algebraMap ℚ FiniteAdeles ((γ : Matrix (Fin n) (Fin n) ℚ) i j) := rfl

theorem exists_intGL_of_mem_Kf {δ : GL (Fin n) ℚ} (h : ratGL n δ ∈ Kf n) :
    ∃ ε : GL (Fin n) ℤ, intGL n ε = δ := by
  rw [mem_Kf_iff] at h
  have h1 : ∀ i j, ∃ z : ℤ, (z : ℚ) = (δ : Matrix (Fin n) (Fin n) ℚ) i j := by
    intro i j
    refine rat_isInt_of_mem ?_
    rw [← ratGL_apply]
    exact (h i j).1
  have h2 : ∀ i j, ∃ z : ℤ, (z : ℚ) = ((δ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) i j := by
    intro i j
    refine rat_isInt_of_mem ?_
    rw [← ratGL_apply, map_inv]
    exact (h i j).2
  choose Z hZ using h1
  choose W hW using h2
  set f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hinj : Function.Injective f := fun M N hMN => by
    ext i j
    have := congrFun (congrFun hMN i) j
    simpa [f] using this
  have hZm : f (Matrix.of Z) = (δ : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    exact hZ i j
  have hWm : f (Matrix.of W) = ((δ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    exact hW i j
  have e1 : Matrix.of Z * Matrix.of W = 1 := hinj (by
    rw [map_mul, map_one, hZm, hWm, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  have e2 : Matrix.of W * Matrix.of Z = 1 := hinj (by
    rw [map_mul, map_one, hZm, hWm, ← Units.val_mul, inv_mul_cancel, Units.val_one])
  refine ⟨⟨Matrix.of Z, Matrix.of W, e1, e2⟩, Units.ext ?_⟩
  ext i j
  exact hZ i j

end Selberg.Automorphic.Measure
