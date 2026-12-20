module

public import New.Foundations.RankModule.Products
public import Lib.LinearAlgebra.Denominator.FractionField

@[expose] public section

namespace ValuedModule

variable {R : Type} [CommRing R] {M N : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J] {O S : Type} [CommRing O] [CommRing S] [Algebra O R]

section Lax

variable {N : ValuedModule S} (σ : O →+* S) (f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι)

structure IsLax : Prop where
  mem_hom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι O) {A : M.Sub ι} {B : M.Sub κ},
    t.mapAlgebraMap R ∈ A.hom B → t.map σ ∈ (f A).hom (f B)

variable {σ f}

theorem IsLax.of_le_infComap
    (le : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B)) : IsLax σ f where
  mem_hom t A B maps := by
    rw [← Sub.infComap_eq_left maps]
    exact (Sub.le_infComap_iff.1 (le A t B)).2

variable (h : IsLax σ f)
include h

open Matrix

theorem IsLax.monotone : Monotone (f (ι := ι)) := fun A B => by
  classical
  simpa [Sub.one_mem_hom_iff_le] using h.mem_hom (1 : Matrix ι ι O) (A := A) (B := B)

theorem IsLax.mapSup_le (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    (f A).mapSup (t.map σ) (f B) ≤ f (A.mapSup (t.mapAlgebraMap R) B) :=
  Sub.mapSup_le_iff.2 ⟨h.mem_hom t (Sub.mem_hom_mapSup _ _ _), h.monotone (Sub.right_le_mapSup ..)⟩

theorem IsLax.le_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B) :=
  Sub.le_infComap_iff.2 ⟨h.monotone (Sub.infComap_le_left ..),
    h.mem_hom t (Sub.mem_hom_infComap _ _ _)⟩

theorem IsLax.map_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, M.Sub (μ j)) :
    f (Sub.pi e A) = Sub.pi e fun j => f (A j) := by
  classical
  refine Sub.eq_pi_iff.2 fun j => ?_
  obtain ⟨into, onto⟩ := (Sub.eq_pi_iff (P := Sub.pi e A)).1 rfl j
  constructor
  ·
    simpa [← submatrix_map] using h.mem_hom ((1 : Matrix ι ι O).submatrix id (e ∘ .mk j))
      (by simpa [← submatrix_map] using into)
  ·
    simpa [selectionMatrix_map] using h.mem_hom (selectionMatrix O (e ∘ .mk j))
      (by simpa [selectionMatrix_map] using onto)

theorem IsLax.map_directSum (A : M.Sub ι) (B : M.Sub κ) :
    f (A.directSum B) = (f A).directSum (f B) :=
  (h.map_pi ..).trans (congrArg _ (funext (Bool.rec rfl rfl)))

theorem IsLax.map_box (U : ι → M.Sub Unit) : f (Sub.box U) = Sub.box fun i => f (U i) :=
  h.map_pi _ U

end Lax

open MetricLattice

variable (M) in

structure Reduction (σ : O →+* S) (N : ValuedModule S) where
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  isLax : IsLax σ app
  val_sub : ∀ {ι} [Fintype ι] (A B : M.Sub ι), val (app A) - val (app B) = val A - val B

namespace Reduction

variable {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)

theorem dist_app_le (A B : M.Sub ι) : dist (r.app A) (r.app B) ≤ dist A B :=
  dist_apply_le_of_val_sub_le r.isLax.monotone (r.val_sub ..).le

@[fun_prop] theorem continuous_app : Continuous (r.app (ι := ι)) :=
  (LipschitzWith.mk_one r.dist_app_le).continuous

theorem dist_app_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    dist (r.app (A.infComap (t.mapAlgebraMap R) B)) ((r.app A).infComap (t.map σ) (r.app B)) =
      dist (r.app (A.mapSup (t.mapAlgebraMap R) B)) ((r.app A).mapSup (t.map σ) (r.app B)) := by
  have before := val_mapSup_add_val_infComap A (t.mapAlgebraMap R) B
  have after := val_mapSup_add_val_infComap (r.app A) (t.map σ) (r.app B)
  rw [dist_of_le (r.isLax.le_infComap A t B), dist_comm, dist_of_le (r.isLax.mapSup_le A t B)]
  linarith [r.val_sub A (A.infComap (t.mapAlgebraMap R) B),
    r.val_sub (A.mapSup (t.mapAlgebraMap R) B) B]

theorem app_pow (U : M.Sub Unit) : r.app (U.pow ι) = (r.app U).pow ι := r.isLax.map_box _

end Reduction

variable (M N) in

structure Hom extends M.Reduction (.id R) N where
  app_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι R) B,
    app (A.infComap t B) = (app A).infComap t (app B)
  isLax := .of_le_infComap fun A t B => (app_infComap A t B).le

namespace Hom

@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] (A : M.Sub ι), φ.app A = ψ.app A) :
    φ = ψ := by
  obtain ⟨⟨⟩⟩ := φ
  obtain ⟨⟨⟩⟩ := ψ
  congr
  exact funext₃ h

instance : Monoid (M.Hom M) where
  one :=
    { app A := A
      app_infComap _ _ _ := rfl
      val_sub _ _ := rfl }
  mul φ ψ :=
    { app A := φ.app (ψ.app A)
      app_infComap A t B := by rw [ψ.app_infComap, φ.app_infComap]
      val_sub A B := by rw [φ.val_sub, ψ.val_sub] }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_app (A : M.Sub ι) : (1 : M.Hom M).app A = A := rfl

@[simp] theorem mul_app (φ ψ : M.Hom M) (A : M.Sub ι) : (φ * ψ).app A = φ.app (ψ.app A) := rfl

variable (φ : Hom M N)

theorem app_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B) :
    φ.app (A.mapSup t B) = (φ.app A).mapSup t (φ.app B) :=
  dist_eq_zero.1 <| (φ.dist_app_infComap A t B).symm.trans (dist_eq_zero.2 (φ.app_infComap A t B))

theorem app_inf (A B : M.Sub ι) : φ.app (A ⊓ B) = φ.app A ⊓ φ.app B := φ.app_infComap ..

theorem app_sup (A B : M.Sub ι) : φ.app (A ⊔ B) = φ.app A ⊔ φ.app B := φ.app_mapSup ..

end Hom

def Reduction.IsEquivariant {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)
    (φ : M.Hom M) (ψ : N.Hom N) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), r.app (φ.app A) = ψ.app (r.app A)

end ValuedModule
