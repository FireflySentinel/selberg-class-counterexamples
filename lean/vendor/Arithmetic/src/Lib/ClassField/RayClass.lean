module

public import Lib.Growth.Scale
public import Lib.Compat
public import Lib.Field.Automorphism.Complex
public import Lib.Valuation.AbsoluteValue.Basic
public import Lib.GeometryOfNumbers.Transference
public import Lib.Growth.Logarithm
public import Lib.NumberField.Place.Average
public import Lib.Polynomial.Homogeneous.Direction
public import Lib.Analysis.Fourier.Torus
public import Mathlib
public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.Rank.Basic
public import Lib.Polynomial.Homogeneous.Basic
public import Lib.Polynomial.Multivariate.TotalDegree
public import Lib.Valuation.Gauss.Norm
public import Lib.Valuation.Basic
public import Lib.NumberField.House.Bounds
public import Lib.Polynomial.Divisibility.FractionField
public import Lib.NumberField.Order
public import Lib.Valuation.Extension.Basic
public import Lib.Valuation.Extension.Finite
public import Lib.NumberField.Place.ValuationRing
public import Lib.NumberField.Ideal.Count
public import Lib.Valuation.Congruence

@[expose] public section

open IsDedekindDomain Ideal Module
open scoped nonZeroDivisors

namespace NumberField

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev Divisor := HeightOneSpectrum (𝓞 K) →₀ ℤ

namespace Divisor

noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun _ => Valuation.ord_one _
  map_add' x y := Finsupp.ext fun _ => Valuation.ord_mul _ x.toMul.ne_zero y.toMul.ne_zero

variable {K}

@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl

section OfIdeal

open FractionalIdeal

variable {𝔞 𝔟 : FractionalIdeal (𝓞 K)⁰ K} {a : Divisor K}

noncomputable def ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) : Divisor K :=
  .ofSupportFinite (𝔟.count K ·) 𝔟.finite_factors

theorem ofIdeal_apply (v : HeightOneSpectrum (𝓞 K)) : ofIdeal 𝔟 v = 𝔟.count K v := rfl

theorem ofIdeal_mul (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal (𝔞 * 𝔟) = ofIdeal 𝔞 + ofIdeal 𝔟 :=
  Finsupp.ext fun v => count_mul K v h𝔞 h𝔟

theorem ofIdeal_inv : ofIdeal 𝔟⁻¹ = -ofIdeal 𝔟 := Finsupp.ext fun v => count_inv K v 𝔟

@[simp] theorem ofIdeal_one : ofIdeal (1 : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
  Finsupp.ext (count_one K)

@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal (K := K) v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, count_maximal, Finsupp.single_apply]

theorem principal_eq_ofIdeal (x : Kˣ) :
    principal K (.ofMul x) = ofIdeal (spanSingleton _ (x : K)) :=
  Finsupp.ext fun v => v.ord_eq_count _

theorem ofIdeal_le_ofIdeal (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 ≤ ofIdeal 𝔟 ↔ 𝔟 ≤ 𝔞 :=
  (le_iff_forall_count_le h𝔟 h𝔞).symm

theorem ofIdeal_inj (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 = ofIdeal 𝔟 ↔ 𝔞 = 𝔟 := by
  rw [le_antisymm_iff, ofIdeal_le_ofIdeal h𝔞 h𝔟, ofIdeal_le_ofIdeal h𝔟 h𝔞, ge_antisymm_iff]

noncomputable def sections (a : Divisor K) : FractionalIdeal (𝓞 K)⁰ K := (-a).prod (·.asIdeal ^ ·)

@[simp] theorem sections_ne_zero : sections a ≠ 0 := by
  simp [sections, zpow_ne_zero, HeightOneSpectrum.ne_bot]

@[simp] theorem zero_mem_sections : 0 ∈ sections a := zero_mem _

@[simp] theorem ofIdeal_sections : ofIdeal (sections a) = -a :=
  Finsupp.ext fun v => count_finsuppProd K v _

theorem mem_sections {x : K} :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) := by
  simp [mem_iff_forall_valuation_le, ← ofIdeal_apply]

theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    rw [v.valuation_eq_exp_neg_ord x.toMul.ne_zero, WithZero.exp_le_exp]
    exact neg_le_iff_add_nonneg'

theorem bijOn_ofIdeal : Set.BijOn (fun I : Ideal (𝓞 K) => ofIdeal (K := K) I) {⊥}ᶜ (.Ici 0) := by
  refine ⟨fun I _ v => count_coeIdeal_nonneg K v I, fun I hI J hJ eq => ?_, fun a effective => ?_⟩
  · exact coeIdeal_injective ((ofIdeal_inj (coeIdeal_ne_zero.2 hI) (coeIdeal_ne_zero.2 hJ)).1 eq)
  ·
    have integral : sections (-a) ≤ 1 := by simpa [← ofIdeal_le_ofIdeal]
    obtain ⟨I, eq⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, by simp [← coeIdeal_ne_zero (K := K), eq], by simp [eq]⟩

end OfIdeal

instance : Countable (HeightOneSpectrum (𝓞 K)) :=
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).countable
  HeightOneSpectrum.asIdeal_injective.countable

noncomputable def degree : Divisor K →+ ℝ := Finsupp.weight fun v => v.logNorm

theorem degree_ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) :
    degree (ofIdeal 𝔟) = Real.log 𝔟.absNorm := by
  rw [← finsum_count_mul_logNorm, finsum_eq_sum_of_support_subset (s := (ofIdeal 𝔟).support)]
  · simp [degree, Finsupp.weight_apply, Finsupp.sum, ofIdeal_apply]
  · exact Function.support_subset_iff'.2 (by simp +contextual [ofIdeal_apply])

theorem degree_principal (x : Additive Kˣ) :
    degree (principal K x) = Real.log (|Algebra.norm ℚ (x.toMul : K)| : ℚ) := by
  simpa [degree_ofIdeal] using congr(degree $(principal_eq_ofIdeal x.toMul))

variable {S : Set (HeightOneSpectrum (𝓞 K))} {c m : ℕ}

theorem exists_principal_add_nonneg (a : Divisor K) : ∃ x, 0 ≤ principal K x + a ∧
    ∀ v, (principal K x + a) v ≤ v.ord ((discr K).natAbs.factorial : K) := by
  obtain ⟨m, ⟨pos, le⟩, x, ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  refine ⟨.ofMul (.mk0 x ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  grw [← v.ord_natCast_le_of_dvd (by positivity) (Nat.dvd_factorial pos le)]
  simpa using (order v).2

end Divisor

open Divisor AddSubgroup

variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))

end NumberField
