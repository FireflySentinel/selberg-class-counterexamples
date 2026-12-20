module

public import Mathlib

@[expose] public section

open Matrix

noncomputable section

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}

abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)

variable [Fintype ι] [Fintype κ]

theorem Matrix.exists_mapAlgebraMap_eq_smul [IsFractionRing O K] (A : Matrix κ ι K) :
    ∃ (c : K) (t : Matrix κ ι O), IsUnit c ∧ t.mapAlgebraMap K = c • A := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun x : κ × ι => A x.1 x.2
  choose t ht using hc
  exact ⟨algebraMap O K c, of fun k i => t (k, i), IsLocalization.map_units K c,
    Matrix.ext fun k i => (ht (k, i)).trans (Algebra.smul_def _ _)⟩
