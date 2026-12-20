module

public import Lib.LFunction.Artin.Frobenius
public import New.Lift.FiltrationCone.LocalPairing
public import New.Lift.DigitPoint.Periods
public import New.Lift.DigitPoint.Basic

@[expose] public section

open NumberField Function Discrete CatZeroCone ModP Filter Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

namespace SplittingHoms

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] (Φ : SplittingHoms F R κ)
  (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

structure IsFrobenius (φ : Equiv.Perm κ) : Prop where
  exists_injOn : ∀ k₀, ∃ r, Set.InjOn 𝔭.toResidue (Set.range (Φ r)) ∧
    ∀ k, Φ r k = Φ r k₀ → k = k₀
  toResidue_hom : ∀ s x, 𝔭.toResidue (Φ x (φ s)) = 𝔭.toResidue (Φ x s) ^ 𝔭.p

variable {Φ 𝔭} in

theorem IsFrobenius.toResidue_hom_pow {φ} (h : Φ.IsFrobenius 𝔭 φ) (k : ℕ) (s : κ) (v : R) :
    𝔭.toResidue (Φ v ((φ ^ k) s)) = 𝔭.toResidue (Φ v s) ^ 𝔭.p ^ k := by
  have step : Semiconj (𝔭.toResidue <| Φ v ·) φ (· ^ 𝔭.p) := (h.toResidue_hom · v)
  simpa using! step.iterate_right k s

end SplittingHoms

variable {F κ : Type} [Field F] [NumberField F]

theorem isFrobenius_intCoordinates [Finite κ] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (SplittingHoms.intCoordinates F κ).IsFrobenius v 1 where
  exists_injOn k₀ := by
    classical
    have value (k) : SplittingHoms.intCoordinates F κ (Pi.single k₀ 1) k =
        if k = k₀ then 1 else 0 := by simp [SplittingHoms.intCoordinates, Pi.single_apply]
    refine ⟨Pi.single k₀ 1, ?_, by simp [value]⟩
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
    by_cases k = k₀ <;> by_cases k' = k₀ <;> simp [*]
  toResidue_hom k x := by simp [SplittingHoms.intCoordinates, ← frobenius_def]

open IsDedekindDomain.HeightOneSpectrum in

theorem eventually_isFrobenius (ω : Basis Gal(F/ℚ) ℤ (𝓞 F)) :
    ∀ᶠ v in cofinite, ∀ (κ : Type) [Fintype κ] {c}, ActsAsPow c v.p v →
      (SplittingHoms.conjugates ω κ).IsFrobenius v (.prodCongr (.refl κ) (.mulLeft c)) := by
  classical
  obtain ⟨u, alone⟩ := SplittingHoms.exists_forall_smul_single_eq F
  let S := insert 0 (Set.range fun τ : Gal(F/ℚ) => τ • u)
  have finite : S.Finite := (Set.finite_range _).insert 0
  have apart : ∀ᶠ v in cofinite, S.InjOn (toResidue v) := by
    simp only [Set.InjOn, finite.eventually_all, eventually_eq_of_toResidue_eq, implies_true]
  filter_upwards [apart] with v apart κ _ c hc
  refine { exists_injOn := fun k₀ => ?_, toResidue_hom := ?_ }
  ·
    let r : κ → 𝓞 F := Pi.single k₀.1 u
    have values (k : κ × Gal(F/ℚ)) : k.2 • r k.1 ∈ S := by
      by_cases eq : k.1 = k₀.1 <;> simp [S, r, eq]
    exact ⟨r, apart.mono (Set.range_subset_iff.2 values), alone k₀⟩
  ·
    rintro ⟨i, τ⟩ x
    show v.toResidue ((c * τ) • x i) = v.toResidue (τ • x i) ^ v.p
    rw [← map_pow, ← RingHom.sub_mem_ker_iff, v.ker_toResidue, mul_smul]
    exact hc (τ • x i)

end FiltrationCone
