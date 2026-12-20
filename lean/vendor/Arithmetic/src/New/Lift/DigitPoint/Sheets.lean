module

public import New.Lift.DigitPoint.Basic

@[expose] public section

open Function NumberField

noncomputable section

namespace FiltrationCone

variable {κ : Type} (L : Type) [Field L] [NumberField L]

structure SplittingHoms (R κ : Type) [CommRing R] where
  hom : R →+* κ → 𝓞 L
  distinct : Injective fun k x => hom x k
  basis : Module.Basis κ ℤ R

variable {L}

namespace SplittingHoms

instance {R : Type} [CommRing R] : CoeFun (SplittingHoms L R κ) fun _ => R → κ → 𝓞 L :=
  ⟨fun C => C.hom⟩

variable (L) in

def intCoordinates (ι : Type) [Finite ι] : SplittingHoms L (ι → ℤ) ι where
  hom := (Int.castRingHom _).compLeft ι
  distinct i j eq := by
    classical
    simpa [Pi.single_apply, eq_comm] using congrFun eq (Pi.single i 1)
  basis := Pi.basisFun ℤ ι

variable (L) in

theorem exists_forall_smul_single_eq :
    ∃ u : 𝓞 L, ∀ {ι : Type} [DecidableEq ι] (k₀ k : ι × Gal(L/ℚ)),
      letI r : ι → 𝓞 L := Pi.single k₀.1 u
      k.2 • r k.1 = k₀.2 • r k₀.1 → k = k₀ := by
  obtain ⟨u, free, ne⟩ := exists_injective_smul (Set.finite_singleton (0 : L))
  refine ⟨u, fun (i, σ) (j, τ) same => ?_⟩
  obtain rfl : j = i := by_contra fun other =>
    ne (by simpa [other, smul_eq_zero_iff_eq] using same.symm)
  rw [free (by simpa using same : τ • u = σ • u)]

def conjugates (ω : Module.Basis Gal(L/ℚ) ℤ (𝓞 L)) (ι : Type) [Fintype ι] :
    SplittingHoms L (ι → 𝓞 L) (ι × Gal(L/ℚ)) where
  hom := .pi fun k => (MulSemiringAction.toRingHom _ _ k.2).comp (Pi.evalRingHom _ k.1)
  distinct k k₀ eq := by
    classical
    obtain ⟨u, alone⟩ := exists_forall_smul_single_eq L
    exact alone k₀ k (congrFun eq (Pi.single k₀.1 u))
  basis := (Pi.basis fun _ => ω).reindex (.sigmaEquivProd ..)

def prod {R : Type} [CommRing R] (S : SplittingHoms L R κ) : SplittingHoms L (R × R) (κ ⊕ κ) where
  hom := (RingEquiv.sumArrowEquivProdArrow ..).symm.toRingHom.comp (S.hom.prodMap S.hom)
  distinct := by
    rintro (k | k) (k' | k') eq
    · exact congrArg _ (S.distinct (funext fun x => congrFun eq (x, 0)))
    · simpa using congrFun eq (1, 0)
    · simpa using congrFun eq (1, 0)
    · exact congrArg _ (S.distinct (funext fun x => congrFun eq (0, x)))
  basis := S.basis.prod S.basis

variable {Λ : Type} [CommRing Λ] (C : SplittingHoms L Λ κ)

@[simp] theorem prod_apply (x : Λ × Λ) : C.prod x = Sum.elim (C x.1) (C x.2) := rfl

omit [NumberField L] in

theorem det_ne_zero [Fintype κ] [DecidableEq κ] :
    (Matrix.of fun k j => C (C.basis j) k).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  rintro ⟨c, ne, rows⟩
  let χ (k) : Λ →+* 𝓞 L := (Pi.evalRingHom _ k).comp C.hom
  have relation : ∑ k, c k • (χ k).toIntAlgHom.toLinearMap = 0 :=
    C.basis.ext fun j => by simpa using! congrFun rows j
  have free : LinearIndependent (𝓞 L) fun k => (χ k).toIntAlgHom.toLinearMap :=
    (linearIndependent_algHom_toLinearMap ℤ Λ (𝓞 L)).comp _ fun _ _ eq => C.distinct congr(⇑$eq)
  exact ne (funext (Fintype.linearIndependent_iff.1 free c relation))

end SplittingHoms

end FiltrationCone
