module

public import SelbergDefinitions.Induction.TensorRep
public import SelbergOrthogonality.Induction.SmoothDual
public import SelbergOrthogonality.Induction.PadicGlobal
public import SelbergOrthogonality.Induction.CentralFinite
public import SelbergOrthogonality.Automorphic.Arch.CasK
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

open Finset Matrix Filter Topology
open scoped TensorProduct ContDiff
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
  Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Automorphic.RS
  Selberg.Automorphic.Local

namespace Selberg.Induction

variable {n : ℕ}

section PureTensorAndEquiv

def finRight (h : GL (Fin n) FiniteAdeles) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    GL (Fin n) FiniteAdeles → ℂ :=
  fun x => φ (x * h)

theorem finRight_add (h : GL (Fin n) FiniteAdeles) (φ ψ : GL (Fin n) FiniteAdeles → ℂ) :
    finRight h (φ + ψ) = finRight h φ + finRight h ψ := rfl

theorem finRight_smul (h : GL (Fin n) FiniteAdeles) (c : ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    finRight h (c • φ) = c • finRight h φ := rfl

def pureTensorFn (f : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    AdelicGL n → ℂ :=
  fun g => f g.1 * φ g.2

theorem pureTensorFn_zero_left (φ : GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn (0 : GL (Fin n) ℝ → ℂ) φ = 0 := by
  funext g
  simp [pureTensorFn]

theorem pureTensorFn_zero_right (f : GL (Fin n) ℝ → ℂ) :
    pureTensorFn f (0 : GL (Fin n) FiniteAdeles → ℂ) = 0 := by
  funext g
  simp [pureTensorFn]

theorem pureTensorFn_add_left (f₁ f₂ : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn (f₁ + f₂) φ = pureTensorFn f₁ φ + pureTensorFn f₂ φ := by
  funext g
  simp [pureTensorFn, add_mul]

theorem pureTensorFn_add_right (f : GL (Fin n) ℝ → ℂ) (φ₁ φ₂ : GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn f (φ₁ + φ₂) = pureTensorFn f φ₁ + pureTensorFn f φ₂ := by
  funext g
  simp [pureTensorFn, mul_add]

theorem pureTensorFn_smul_left (c : ℂ) (f : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn (c • f) φ = c • pureTensorFn f φ := by
  funext g
  simp [pureTensorFn, mul_assoc]

theorem pureTensorFn_smul_right (c : ℂ) (f : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn f (c • φ) = c • pureTensorFn f φ := by
  funext g
  simp [pureTensorFn]
  ring

theorem pureTensorFn_sum_left {ι : Type*} (s : Finset ι) (f : ι → GL (Fin n) ℝ → ℂ)
    (φ : GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn (∑ i ∈ s, f i) φ = ∑ i ∈ s, pureTensorFn (f i) φ := by
  funext g
  simp [pureTensorFn, Finset.sum_apply, Finset.sum_mul]

theorem pureTensorFn_sum_right {ι : Type*} (s : Finset ι) (f : GL (Fin n) ℝ → ℂ)
    (φ : ι → GL (Fin n) FiniteAdeles → ℂ) :
    pureTensorFn f (∑ i ∈ s, φ i) = ∑ i ∈ s, pureTensorFn f (φ i) := by
  funext g
  simp [pureTensorFn, Finset.sum_apply, Finset.mul_sum]

theorem pureTensorFn_ne_zero {f : GL (Fin n) ℝ → ℂ} {φ : GL (Fin n) FiniteAdeles → ℂ}
    (hf : f ≠ 0) (hφ : φ ≠ 0) : pureTensorFn f φ ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hf
  obtain ⟨h, hh⟩ := Function.ne_iff.mp hφ
  intro h0
  have := congrFun h0 (g, h)
  exact mul_ne_zero hg hh this

theorem rightFinite_pureTensorFn (h : GL (Fin n) FiniteAdeles)
    (f : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    rightFinite h (pureTensorFn f φ) = pureTensorFn f (finRight h φ) := rfl

theorem rightReal_pureTensorFn (k : GL (Fin n) ℝ)
    (f : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    rightReal k (pureTensorFn f φ) = pureTensorFn (rTr k f) φ := rfl

theorem lieDeriv_pureTensorFn (X : Matrix (Fin n) (Fin n) ℝ)
    (f : GL (Fin n) ℝ → ℂ) (φ : GL (Fin n) FiniteAdeles → ℂ) :
    lieDeriv X (pureTensorFn f φ) = pureTensorFn (Arch.R X f) φ := by
  funext ⟨g, h⟩
  simp only [lieDeriv, pureTensorFn, Arch.R]
  have heq : (fun t : ℝ => f (g * expGL (t • X)) * φ h) =
      fun t : ℝ => φ h * f (g * expGL (t • X)) := by
    funext t
    ring
  rw [heq, deriv_const_mul_field', mul_comm]

theorem pureTensorFn_mem {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    {f : GL (Fin n) ℝ → ℂ} {φ : GL (Fin n) FiniteAdeles → ℂ}
    (hf : f ∈ M₀) (hφ : φ ∈ Pf) : pureTensorFn f φ ∈ tensorSubmodule M₀ Pf :=
  Submodule.subset_span ⟨f, hf, φ, hφ, rfl⟩

theorem tensorSubmodule_bot_lt {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hM : M₀ ≠ ⊥) (hP : Pf ≠ ⊥) : ⊥ < tensorSubmodule M₀ Pf := by
  obtain ⟨f, hfM, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  obtain ⟨φ, hφP, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  refine bot_lt_iff_ne_bot.mpr ?_
  intro hbot
  have hmem : pureTensorFn f φ ∈ tensorSubmodule M₀ Pf := pureTensorFn_mem hfM hφP
  rw [hbot, Submodule.mem_bot] at hmem
  exact pureTensorFn_ne_zero hf0 hφ0 hmem

theorem linearIndependent_mul_prod {X Y ι κ : Type*}
    {f : ι → X → ℂ} {g : κ → Y → ℂ}
    (hf : LinearIndependent ℂ f) (hg : LinearIndependent ℂ g) :
    LinearIndependent ℂ (fun p : ι × κ => fun xy : X × Y => f p.1 xy.1 * g p.2 xy.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p hp
  let s₁ : Finset ι := s.image Prod.fst
  let s₂ : Finset κ := s.image Prod.snd
  let c' : ι × κ → ℂ := fun q => if q ∈ s then c q else 0
  have hsum : ∀ x y, ∑ i ∈ s₁, (∑ j ∈ s₂, c' (i, j) * g j y) * f i x = 0 := by
    intro x y
    have h0 := congrFun hc (x, y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have h1 : ∑ i ∈ s₁, (∑ j ∈ s₂, c' (i, j) * g j y) * f i x =
        ∑ q ∈ s₁ ×ˢ s₂, c' q * (f q.1 x * g q.2 y) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hsub : s ⊆ s₁ ×ˢ s₂ := fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    rw [← Finset.sum_subset hsub]
    · convert h0 using 2 with q hq
      simp [c', hq]
    · intro q _ hq
      simp [c', hq]
  have hinner : ∀ y, ∀ i ∈ s₁, ∑ j ∈ s₂, c' (i, j) * g j y = 0 := by
    intro y
    refine linearIndependent_iff'.mp hf s₁ (fun i => ∑ j ∈ s₂, c' (i, j) * g j y) ?_
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hsum x y
  have hcoeff : ∀ i ∈ s₁, ∀ j ∈ s₂, c' (i, j) = 0 := by
    intro i hi
    refine linearIndependent_iff'.mp hg s₂ (fun j => c' (i, j)) ?_
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hinner y i hi
  have h0 := hcoeff p.1 (Finset.mem_image_of_mem _ hp) p.2 (Finset.mem_image_of_mem _ hp)
  simpa [c', hp] using h0

def pureTensorBilin (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) :
    M₀ →ₗ[ℂ] Pf →ₗ[ℂ] (AdelicGL n → ℂ) where
  toFun f :=
    { toFun := fun φ => pureTensorFn f.1 φ.1
      map_add' := fun φ₁ φ₂ => pureTensorFn_add_right f.1 φ₁.1 φ₂.1
      map_smul' := fun c φ => pureTensorFn_smul_right c f.1 φ.1 }
  map_add' f₁ f₂ := by
    ext φ g
    exact congrFun (pureTensorFn_add_left f₁.1 f₂.1 φ.1) g
  map_smul' c f := by
    ext φ g
    exact congrFun (pureTensorFn_smul_left c f.1 φ.1) g

def tensorToFun (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) :
    TensorProduct ℂ M₀ Pf →ₗ[ℂ] (AdelicGL n → ℂ) :=
  TensorProduct.lift (pureTensorBilin M₀ Pf)

theorem tensorToFun_tmul (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) (f : M₀) (φ : Pf) :
    tensorToFun M₀ Pf (f ⊗ₜ[ℂ] φ) = pureTensorFn f.1 φ.1 :=
  TensorProduct.lift.tmul f φ

theorem tensorToFun_injective (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) :
    Function.Injective (tensorToFun M₀ Pf) := by
  let bM := Module.Basis.ofVectorSpace ℂ M₀
  let bF := Module.Basis.ofVectorSpace ℂ Pf
  let B := bM.tensorProduct bF
  have hliM : LinearIndependent ℂ (fun i => (bM i).1) :=
    bM.linearIndependent.map' M₀.subtype (Submodule.ker_subtype _)
  have hliF : LinearIndependent ℂ (fun j => (bF j).1) :=
    bF.linearIndependent.map' Pf.subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent ℂ (fun p => tensorToFun M₀ Pf (B p)) := by
    convert linearIndependent_mul_prod hliM hliF using 1
    funext p g
    rw [Module.Basis.tensorProduct_apply, tensorToFun_tmul]
    rfl
  intro t₁ t₂ h
  rw [← sub_eq_zero]
  have ht : tensorToFun M₀ Pf (t₁ - t₂) = 0 := by rw [map_sub, h, sub_self]
  rw [← B.linearCombination_repr (t₁ - t₂), Finsupp.linearCombination_apply, Finsupp.sum] at ht ⊢
  rw [_root_.map_sum] at ht
  simp_rw [map_smul] at ht
  have h0 : ∀ p ∈ (B.repr (t₁ - t₂)).support, B.repr (t₁ - t₂) p = 0 :=
    linearIndependent_iff'.mp hli (B.repr (t₁ - t₂)).support (B.repr (t₁ - t₂)) ht
  exact Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_smul]

theorem range_tensorToFun (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) :
    LinearMap.range (tensorToFun M₀ Pf) = tensorSubmodule M₀ Pf := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul f φ =>
      rw [tensorToFun_tmul]
      exact pureTensorFn_mem f.2 φ.2
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · rw [tensorSubmodule, Submodule.span_le]
    rintro _ ⟨f, hf, φ, hφ, rfl⟩
    exact ⟨⟨f, hf⟩ ⊗ₜ[ℂ] ⟨φ, hφ⟩, tensorToFun_tmul M₀ Pf ⟨f, hf⟩ ⟨φ, hφ⟩⟩

def tensorEquiv (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) :
    TensorProduct ℂ M₀ Pf ≃ₗ[ℂ] tensorSubmodule M₀ Pf :=
  (LinearEquiv.ofInjective (tensorToFun M₀ Pf) (tensorToFun_injective M₀ Pf)).trans
    (LinearEquiv.ofEq _ _ (range_tensorToFun M₀ Pf))

theorem tensorEquiv_tmul (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) (f : M₀) (φ : Pf) :
    (tensorEquiv M₀ Pf (f ⊗ₜ[ℂ] φ)).1 = pureTensorFn f.1 φ.1 :=
  tensorToFun_tmul M₀ Pf f φ

theorem tensorEquiv_symm_pureTensorFn (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) (f : M₀) (φ : Pf) :
    (tensorEquiv M₀ Pf).symm ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ = f ⊗ₜ[ℂ] φ := by
  apply (tensorEquiv M₀ Pf).injective
  apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, tensorEquiv_tmul]

theorem tensorSubmodule_finiteDimensional (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ))
    [FiniteDimensional ℂ M₀] [FiniteDimensional ℂ Pf] :
    FiniteDimensional ℂ (tensorSubmodule M₀ Pf) :=
  Module.Finite.equiv (tensorEquiv M₀ Pf)

theorem exists_dual_point_eval {X : Type*} {r : ℕ} {c : Fin r → X → ℂ}
    (hc : LinearIndependent ℂ c) (j : Fin r) :
    ∃ (t : Finset X) (a : X → ℂ),
      ∀ j' : Fin r, ∑ x ∈ t, a x * c j' x = if j' = j then 1 else 0 := by
  classical
  let S : Submodule ℂ (X → ℂ) := Submodule.span ℂ (Set.range c)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  let ev : X → Module.Dual ℂ S := fun x =>
    { toFun := fun v => v.1 x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : Submodule ℂ (Module.Dual ℂ S) := Submodule.span ℂ (Set.range ev)
  have hL : L = ⊤ := by
    by_contra hne
    have hqnt : Nontrivial (Module.Dual ℂ S ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hne
    have hqpos : 0 < Module.finrank ℂ (Module.Dual ℂ S ⧸ L) :=
      (Module.finrank_pos_iff (R := ℂ)).mpr hqnt
    let bQ := Module.finBasis ℂ (Module.Dual ℂ S ⧸ L)
    let i₀ : Fin (Module.finrank ℂ (Module.Dual ℂ S ⧸ L)) := ⟨0, hqpos⟩
    let β : Module.Dual ℂ (Module.Dual ℂ S) := (bQ.coord i₀).comp L.mkQ
    have hβL : ∀ α ∈ L, β α = 0 := fun α hα => by
      change bQ.coord i₀ (Submodule.Quotient.mk α) = 0
      rw [(Submodule.Quotient.mk_eq_zero L).mpr hα, map_zero]
    obtain ⟨α₀, hα₀⟩ := Submodule.Quotient.mk_surjective L (bQ i₀)
    have hβα₀ : β α₀ = 1 := by
      change bQ.coord i₀ (Submodule.Quotient.mk α₀) = 1
      rw [hα₀, Module.Basis.coord_apply, bQ.repr_self, Finsupp.single_eq_same]
    obtain ⟨v, hv⟩ := (Module.evalEquiv ℂ S).surjective β
    have hv0 : v = 0 := by
      apply Subtype.ext
      funext x
      have hx := hβL (ev x) (Submodule.subset_span ⟨x, rfl⟩)
      rw [← hv] at hx
      exact hx
    subst hv0
    have h0 : β α₀ = 0 := by
      rw [← hv, map_zero, LinearMap.zero_apply]
    exact one_ne_zero (hβα₀.symm.trans h0)
  let bS : Module.Basis (Fin r) ℂ S :=
    Module.Basis.span hc
  have hcoord : bS.coord j ∈ L := hL ▸ Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hcoord
  obtain ⟨a, ha⟩ := hcoord
  refine ⟨a.support, fun x => a x, fun j' => ?_⟩
  have hev := LinearMap.congr_fun ha (bS j')
  rw [Finsupp.sum, LinearMap.sum_apply] at hev
  simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, bS.repr_self,
    Finsupp.single_apply] at hev
  have hbS : (bS j').1 = c j' := congrArg Subtype.val (Module.Basis.span_apply hc j')
  have hval : ∀ x ∈ a.support, a x * ev x (bS j') = a x * c j' x := fun x _ => by
    change a x * (bS j').1 x = a x * c j' x
    rw [hbS]
  rw [Finset.sum_congr rfl hval] at hev
  exact hev

theorem tensorSubmodule_decomp_left {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    {Φ : AdelicGL n → ℂ} (hΦ : Φ ∈ tensorSubmodule M₀ Pf) :
    ∃ (r : ℕ) (f : Fin r → M₀) (φ : Fin r → Pf),
      LinearIndependent ℂ (fun i => (f i).1) ∧
      Φ = ∑ i : Fin r, pureTensorFn (f i).1 (φ i).1 := by
  classical
  let bM := Module.Basis.ofVectorSpace ℂ M₀
  let bF := Module.Basis.ofVectorSpace ℂ Pf
  let B := bM.tensorProduct bF
  let t : TensorProduct ℂ M₀ Pf := (tensorEquiv M₀ Pf).symm ⟨Φ, hΦ⟩
  let s := (B.repr t).support
  let s₁ : Finset (Module.Basis.ofVectorSpaceIndex ℂ M₀) := s.image Prod.fst
  let s₂ : Finset (Module.Basis.ofVectorSpaceIndex ℂ Pf) := s.image Prod.snd
  let e : Fin s₁.card ≃ s₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe s₁)).symm
  let f : Fin s₁.card → M₀ := fun k => bM (e k).1
  let φ : Fin s₁.card → Pf := fun k =>
    ∑ j ∈ s₂, B.repr t ((e k).1, j) • bF j
  have hli : LinearIndependent ℂ (fun k => (f k).1) := by
    have h1 : LinearIndependent ℂ (fun i => (bM i).1) :=
      bM.linearIndependent.map' M₀.subtype (Submodule.ker_subtype _)
    exact h1.comp (fun k : Fin s₁.card => (e k).1)
      (Subtype.val_injective.comp e.injective)
  refine ⟨s₁.card, f, φ, hli, ?_⟩
  have hΦeq : Φ = tensorToFun M₀ Pf t := by
    have := congrArg Subtype.val ((tensorEquiv M₀ Pf).apply_symm_apply ⟨Φ, hΦ⟩)
    exact this.symm
  rw [hΦeq]
  conv_lhs => rw [← B.linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, _root_.map_sum]
  have hterm : ∀ p ∈ s, tensorToFun M₀ Pf (B.repr t p • B p) =
      B.repr t p • pureTensorFn (bM p.1).1 (bF p.2).1 := fun p _ => by
    rw [map_smul, show B p = bM p.1 ⊗ₜ[ℂ] bF p.2 from Module.Basis.tensorProduct_apply bM bF p.1 p.2,
      tensorToFun_tmul]
  rw [Finset.sum_congr rfl hterm]
  have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_product, ← Finset.sum_coe_sort s₁, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [φ, Submodule.coe_sum, Submodule.coe_smul_of_tower, pureTensorFn_sum_right,
      pureTensorFn_smul_right, f]
  · intro p _ hp
    have h0 : B.repr t p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [h0, zero_smul]

theorem tensorSubmodule_decomp_right {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    {Φ : AdelicGL n → ℂ} (hΦ : Φ ∈ tensorSubmodule M₀ Pf) :
    ∃ (r : ℕ) (f : Fin r → M₀) (φ : Fin r → Pf),
      LinearIndependent ℂ (fun i => (φ i).1) ∧
      Φ = ∑ i : Fin r, pureTensorFn (f i).1 (φ i).1 := by
  classical
  let bM := Module.Basis.ofVectorSpace ℂ M₀
  let bF := Module.Basis.ofVectorSpace ℂ Pf
  let B := bM.tensorProduct bF
  let t : TensorProduct ℂ M₀ Pf := (tensorEquiv M₀ Pf).symm ⟨Φ, hΦ⟩
  let s := (B.repr t).support
  let s₁ : Finset (Module.Basis.ofVectorSpaceIndex ℂ M₀) := s.image Prod.fst
  let s₂ : Finset (Module.Basis.ofVectorSpaceIndex ℂ Pf) := s.image Prod.snd
  let e : Fin s₂.card ≃ s₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe s₂)).symm
  let φ : Fin s₂.card → Pf := fun k => bF (e k).1
  let f : Fin s₂.card → M₀ := fun k =>
    ∑ i ∈ s₁, B.repr t (i, (e k).1) • bM i
  have hli : LinearIndependent ℂ (fun k => (φ k).1) := by
    have h1 : LinearIndependent ℂ (fun j => (bF j).1) :=
      bF.linearIndependent.map' Pf.subtype (Submodule.ker_subtype _)
    exact h1.comp (fun k : Fin s₂.card => (e k).1)
      (Subtype.val_injective.comp e.injective)
  refine ⟨s₂.card, f, φ, hli, ?_⟩
  have hΦeq : Φ = tensorToFun M₀ Pf t := by
    have := congrArg Subtype.val ((tensorEquiv M₀ Pf).apply_symm_apply ⟨Φ, hΦ⟩)
    exact this.symm
  rw [hΦeq]
  conv_lhs => rw [← B.linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, _root_.map_sum]
  have hterm : ∀ p ∈ s, tensorToFun M₀ Pf (B.repr t p • B p) =
      B.repr t p • pureTensorFn (bM p.1).1 (bF p.2).1 := fun p _ => by
    rw [map_smul, show B p = bM p.1 ⊗ₜ[ℂ] bF p.2 from Module.Basis.tensorProduct_apply bM bF p.1 p.2,
      tensorToFun_tmul]
  rw [Finset.sum_congr rfl hterm]
  have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_product_right, ← Finset.sum_coe_sort s₂, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, Submodule.coe_sum, Submodule.coe_smul_of_tower, pureTensorFn_sum_left,
      pureTensorFn_smul_left, φ]
  · intro p _ hp
    have h0 : B.repr t p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [h0, zero_smul]

theorem sum_pureTensorFn_eq_zero_right {r : ℕ} {f : Fin r → GL (Fin n) ℝ → ℂ}
    {φ : Fin r → GL (Fin n) FiniteAdeles → ℂ}
    (hf : LinearIndependent ℂ f)
    (h0 : ∑ i : Fin r, pureTensorFn (f i) (φ i) = 0) :
    ∀ i : Fin r, φ i = 0 := by
  intro i
  funext h
  have hlin : ∑ j : Fin r, φ j h • f j = 0 := by
    funext g
    have hg := congrFun h0 (g, h)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pureTensorFn] at hg ⊢
    convert hg using 2 with j _
    ring
  exact linearIndependent_iff'.mp hf Finset.univ (fun j => φ j h) hlin i (Finset.mem_univ i)

theorem tensorSubmodule_finFixed_coeff {r : ℕ} {f : Fin r → GL (Fin n) ℝ → ℂ}
    {φ : Fin r → GL (Fin n) FiniteAdeles → ℂ}
    (hf : LinearIndependent ℂ f) (u : GL (Fin n) FiniteAdeles)
    (hfix : rightFinite u (∑ i : Fin r, pureTensorFn (f i) (φ i)) =
      ∑ i : Fin r, pureTensorFn (f i) (φ i)) :
    ∀ i : Fin r, finRight u (φ i) = φ i := by
  have h0 : ∑ i : Fin r, pureTensorFn (f i) (finRight u (φ i) - φ i) = 0 := by
    have h1 : rightFinite u (∑ i : Fin r, pureTensorFn (f i) (φ i)) -
        ∑ i : Fin r, pureTensorFn (f i) (φ i) = 0 := sub_eq_zero.mpr hfix
    rw [rightFinite_sum, ← Finset.sum_sub_distrib] at h1
    convert h1 using 2 with i _
    funext g
    simp [pureTensorFn, rightFinite, finRight, mul_sub]
  intro i
  exact sub_eq_zero.mp (sum_pureTensorFn_eq_zero_right hf h0 i)

end PureTensorAndEquiv

section StabilitySmoothAdmissible

def ArchKspan (f : GL (Fin n) ℝ → ℂ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) :=
  Submodule.span ℂ {g | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ g = rTr k f}

def ArchKFinite (f : GL (Fin n) ℝ → ℂ) : Prop :=
  FiniteDimensional ℂ (ArchKspan f)

def archIsoSub (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (E : Submodule ℂ (OrthogonalElement n → ℂ)) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := {f ∈ M₀ | ∀ g : GL (Fin n) ℝ, (fun k : OrthogonalElement n => rTr k.val f g) ∈ E}
  zero_mem' := ⟨M₀.zero_mem, fun _ => E.zero_mem⟩
  add_mem' h₁ h₂ := ⟨M₀.add_mem h₁.1 h₂.1, fun g => E.add_mem (h₁.2 g) (h₂.2 g)⟩
  smul_mem' c _ hf := ⟨M₀.smul_mem c hf.1, fun g => E.smul_mem c (hf.2 g)⟩

def ArchAdmissible (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)) : Prop :=
  ∀ E : Submodule ℂ (OrthogonalElement n → ℂ), FiniteDimensional ℂ E →
    FiniteDimensional ℂ (archIsoSub M₀ E)

def FinSmooth (φ : GL (Fin n) FiniteAdeles → ℂ) : Prop :=
  ∃ U : Subgroup (GL (Fin n) FiniteAdeles),
    IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧ ∀ u ∈ U, finRight u φ = φ

def FinModStable (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) : Prop :=
  ∀ φ ∈ Pf, ∀ h : GL (Fin n) FiniteAdeles, finRight h φ ∈ Pf

def FinIrred (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) : Prop :=
  Pf ≠ ⊥ ∧ ∀ U : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ),
    FinModStable U → U ≤ Pf → U = ⊥ ∨ U = Pf

def finFixedSub (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ))
    (U : Subgroup (GL (Fin n) FiniteAdeles)) : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ) where
  carrier := {φ ∈ Pf | ∀ u ∈ U, finRight u φ = φ}
  zero_mem' := ⟨Pf.zero_mem, fun _ _ => rfl⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := ⟨Pf.add_mem h₁.1 h₂.1, fun u hu => by
    rw [finRight_add, h₁.2 u hu, h₂.2 u hu]⟩
  smul_mem' c φ hφ := ⟨Pf.smul_mem c hφ.1, fun u hu => by
    rw [finRight_smul, hφ.2 u hu]⟩

def FinAdmissible (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) : Prop :=
  ∀ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) →
    FiniteDimensional ℂ (finFixedSub Pf U)

def FinSchur (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)) (hF : FinModStable Pf) : Prop :=
  ∀ T : Pf →ₗ[ℂ] Pf,
    (∀ (h : GL (Fin n) FiniteAdeles) (φ : Pf),
      T ⟨finRight h φ.1, hF φ.1 φ.2 h⟩ = ⟨finRight h (T φ).1, hF (T φ).1 (T φ).2 h⟩) →
    ∃ c : ℂ, T = c • LinearMap.id

theorem pureTensorFn_realSmooth {f : GL (Fin n) ℝ → ℂ} (hf : Arch.Smooth f)
    (φ : GL (Fin n) FiniteAdeles → ℂ) : RealSmooth (pureTensorFn f φ) := by
  classical
  intro h
  have heq : (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then pureTensorFn f φ (hM.unit, h) else 0) =
      fun M => Arch.ext f M * φ h := by
    funext M
    by_cases hM : IsUnit (Matrix.of M) <;> simp only [Arch.ext, pureTensorFn, hM, ↓reduceDIte, zero_mul]
  change ContDiffOn ℝ ∞ (fun M : Fin n → Fin n → ℝ =>
      if hM : IsUnit (Matrix.of M) then pureTensorFn f φ (hM.unit, h) else 0) (Arch.unitSet n)
  rw [heq]
  exact hf.mul contDiffOn_const

theorem tensorSubmodule_realSmooth {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) {Φ : AdelicGL n → ℂ}
    (hΦ : Φ ∈ tensorSubmodule M₀ Pf) : RealSmooth Φ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨f, hf, φ, _, rfl⟩
    exact pureTensorFn_realSmooth (hMsmooth f hf) φ
  · exact realSmooth_zero
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro c x _ hx
    exact hx.smul c

theorem tensorSubmodule_isStable {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f)
    (hM : ArchModStable M₀) (hF : FinModStable Pf) :
    IsStable (tensorSubmodule M₀ Pf) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Φ hΦ h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
    · rintro _ ⟨f, hf, φ, hφ, rfl⟩
      exact pureTensorFn_mem hf (hF φ hφ h)
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      exact Submodule.smul_mem _ c hx
  · intro Φ hΦ k hk
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
    · rintro _ ⟨f, hf, φ, hφ, rfl⟩
      exact pureTensorFn_mem (hM.1 f hf k hk) hφ
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      exact Submodule.smul_mem _ c hx
  · intro Φ hΦ X
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
    · rintro _ ⟨f, hf, φ, hφ, rfl⟩
      rw [show (fun g : AdelicGL n => f g.1 * φ g.2) = pureTensorFn f φ from rfl,
        lieDeriv_pureTensorFn]
      exact pureTensorFn_mem (hM.2 f hf X) hφ
    · rw [lieDeriv_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy ihx ihy
      rw [lieDeriv_add (tensorSubmodule_realSmooth hMsmooth hx).lieSmooth
        (tensorSubmodule_realSmooth hMsmooth hy).lieSmooth]
      exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx
      rw [lieDeriv_smul]
      exact Submodule.smul_mem _ c ihx

theorem pureTensorFn_smoothFinite {f : GL (Fin n) ℝ → ℂ} {φ : GL (Fin n) FiniteAdeles → ℂ}
    (hf : Arch.Smooth f) (hk : ArchKFinite f) (hφ : FinSmooth φ) :
    SmoothFinite (pureTensorFn f φ) := by
  rw [smooth_iff]
  obtain ⟨U, hUo, hUfix⟩ := hφ
  refine ⟨pureTensorFn_realSmooth hf φ, ⟨U, hUo, fun u hu => ?_⟩, ?_⟩
  · rw [rightFinite_pureTensorFn, hUfix u hu]
  · let T : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] (AdelicGL n → ℂ) :=
      { toFun := fun g => pureTensorFn g φ
        map_add' := fun g₁ g₂ => pureTensorFn_add_left g₁ g₂ φ
        map_smul' := fun c g => pureTensorFn_smul_left c g φ }
    have : FiniteDimensional ℂ (ArchKspan f) := hk
    refine Submodule.finiteDimensional_of_le (S₂ := (ArchKspan f).map T) ?_
    rw [kspan, Submodule.span_le]
    rintro _ ⟨k, hko, rfl⟩
    exact ⟨rTr k f, Submodule.subset_span ⟨k, hko, rfl⟩, rfl⟩

theorem tensorSubmodule_smoothFinite {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f)
    (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hFsmooth : ∀ φ ∈ Pf, FinSmooth φ) :
    ∀ Φ ∈ tensorSubmodule M₀ Pf, SmoothFinite Φ := by
  intro Φ hΦ
  have hle : tensorSubmodule M₀ Pf ≤ finiteSpace n := by
    rw [tensorSubmodule, Submodule.span_le]
    rintro _ ⟨f, hf, φ, hφ, rfl⟩
    exact pureTensorFn_smoothFinite (hMsmooth f hf) (hMkfin f hf) (hFsmooth φ hφ)
  exact hle hΦ

theorem tensorSubmodule_mem_archIso_finFixed {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (U : Subgroup (GL (Fin n) FiniteAdeles))
    (E : Submodule ℂ (OrthogonalElement n → ℂ))
    {Φ : AdelicGL n → ℂ} (hΦ : Φ ∈ tensorSubmodule M₀ Pf)
    (hfix : ∀ u ∈ U, rightFinite u Φ = Φ)
    (hE : ∀ g : AdelicGL n, (fun k : OrthogonalElement n => rightReal k.val Φ g) ∈ E) :
    Φ ∈ tensorSubmodule (archIsoSub M₀ E) (finFixedSub Pf U) := by
  obtain ⟨r₁, f₁, φ₁, hli₁, hΦ₁⟩ := tensorSubmodule_decomp_left hΦ
  have hΦC : Φ ∈ tensorSubmodule M₀ (finFixedSub Pf U) := by
    rw [hΦ₁]
    refine Submodule.sum_mem _ fun i _ => pureTensorFn_mem (f₁ i).2 ⟨(φ₁ i).2, fun u hu => ?_⟩
    exact tensorSubmodule_finFixed_coeff hli₁ u (hΦ₁ ▸ hfix u hu) i
  obtain ⟨r₂, f₂, φ₂, hli₂, hΦ₂⟩ := tensorSubmodule_decomp_right hΦC
  rw [hΦ₂]
  refine Submodule.sum_mem _ fun j _ => pureTensorFn_mem ⟨(f₂ j).2, fun g => ?_⟩ (φ₂ j).2
  obtain ⟨t, a, ha⟩ := exists_dual_point_eval hli₂ j
  have heq : (fun k : OrthogonalElement n => rTr k.val (f₂ j).1 g) =
      ∑ x ∈ t, a x • fun k : OrthogonalElement n => rightReal k.val Φ (g, x) := by
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, rightReal, hΦ₂, Finset.sum_apply, pureTensorFn, rTr]
    rw [Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · have h1 := ha j
      simp only [↓reduceIte] at h1
      calc (f₂ j).1 (g * k.val)
          = (∑ x ∈ t, a x * (φ₂ j).1 x) * (f₂ j).1 (g * k.val) := by rw [h1, one_mul]
        _ = ∑ x ∈ t, a x * ((f₂ j).1 (g * k.val) * (φ₂ j).1 x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
    · intro j' _ hne
      have h0 := ha j'
      simp only [hne, ↓reduceIte] at h0
      calc ∑ x ∈ t, a x * ((f₂ j').1 (g * k.val) * (φ₂ j').1 x)
          = (∑ x ∈ t, a x * (φ₂ j').1 x) * (f₂ j').1 (g * k.val) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [h0, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [heq]
  exact E.sum_mem fun x _ => E.smul_mem (a x) (hE (g, x))

theorem tensorSubmodule_finiteMultiplicity {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMadm : ArchAdmissible M₀) (hFadm : FinAdmissible Pf) :
    FiniteMultiplicity (tensorSubmodule M₀ Pf) := by
  intro U hUo E hE
  have : FiniteDimensional ℂ (archIsoSub M₀ E) := hMadm E hE
  have : FiniteDimensional ℂ (finFixedSub Pf U) := hFadm U hUo
  exact ⟨tensorSubmodule (archIsoSub M₀ E) (finFixedSub Pf U),
    tensorSubmodule_finiteDimensional _ _,
    fun Φ hΦ hfix hΦE => tensorSubmodule_mem_archIso_finFixed U E hΦ hfix hΦE⟩

end StabilitySmoothAdmissible

section IrreducibilityAndConstruction

theorem finSchur_of_admissible {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hFsmooth : ∀ φ ∈ Pf, FinSmooth φ) (hFadm : FinAdmissible Pf)
    (hFstab : FinModStable Pf) (hFirr : FinIrred Pf) :
    FinSchur Pf hFstab := by
  intro T hT
  obtain ⟨φ₀, hφ₀P, hφ₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFirr.1
  obtain ⟨U, hUo, hUfix⟩ := hFsmooth φ₀ hφ₀P
  have : FiniteDimensional ℂ (finFixedSub Pf U) := hFadm U hUo
  let F : Submodule ℂ Pf := (finFixedSub Pf U).comap Pf.subtype
  have hFfin : FiniteDimensional ℂ F := by
    let e : F ≃ₗ[ℂ] finFixedSub Pf U :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.symm.finiteDimensional
  have : FiniteDimensional ℂ F := hFfin
  have hFnt : Nontrivial F := by
    refine ⟨⟨⟨φ₀, hφ₀P⟩, ⟨hφ₀P, hUfix⟩⟩, 0, ?_⟩
    intro h0
    exact hφ₀ne (congrArg (fun x : F => x.1.1) h0)
  have hTF : ∀ x ∈ F, T x ∈ F := by
    intro x hx
    refine ⟨(T x).2, fun u hu => ?_⟩
    have h1 := hT u x
    have h2 : (⟨finRight u x.1, hFstab x.1 x.2 u⟩ : Pf) = x := Subtype.ext (hx.2 u hu)
    rw [h2] at h1
    exact (congrArg Subtype.val h1).symm
  let TF : F →ₗ[ℂ] F := T.restrict hTF
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (K := ℂ) (V := F) TF
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let K : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ) :=
    (LinearMap.ker (T - c • LinearMap.id)).map Pf.subtype
  have hKle : K ≤ Pf := Submodule.map_subtype_le _ _
  have hKstab : FinModStable K := by
    rintro _ ⟨x, hx, rfl⟩ h
    refine ⟨⟨finRight h x.1, hFstab x.1 x.2 h⟩, ?_, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hx ⊢
    rw [hT h x]
    apply Subtype.ext
    change finRight h (T x).1 = c • finRight h x.1
    rw [hx]
    rfl
  have hKne : K ≠ ⊥ := by
    intro hbot
    have hvmem : v.1.1 ∈ K := by
      refine ⟨v.1, ?_, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero]
      exact congrArg Subtype.val hv.apply_eq_smul
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv.2 (Subtype.ext (Subtype.ext hvmem))
  rcases hFirr.2 K hKstab hKle with hbot | htop
  · exact absurd hbot hKne
  · refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro x
    have hxK : x.1 ∈ (LinearMap.ker (T - c • LinearMap.id)).map Pf.subtype := by
      change x.1 ∈ K
      rw [htop]
      exact x.2
    rw [Submodule.mem_map] at hxK
    obtain ⟨y, hy, hyx⟩ := hxK
    have hyeq : y = x := Subtype.ext hyx
    rw [← hyeq]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hy
    exact hy

theorem tensorSubmodule_eq_of_pure_mem {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMirr : ArchIrred M₀) (hFirr : FinIrred Pf)
    {U : Submodule ℂ (AdelicGL n → ℂ)} (hU : IsStable U) (hUV : U ≤ tensorSubmodule M₀ Pf)
    {f₀ : GL (Fin n) ℝ → ℂ} {φ₀ : GL (Fin n) FiniteAdeles → ℂ}
    (hf₀M : f₀ ∈ M₀) (hf₀ne : f₀ ≠ 0) (hφ₀P : φ₀ ∈ Pf) (hφ₀ne : φ₀ ≠ 0)
    (hmem : pureTensorFn f₀ φ₀ ∈ U) :
    U = tensorSubmodule M₀ Pf := by
  let Sarch : Submodule ℂ (GL (Fin n) ℝ → ℂ) :=
    { carrier := {f ∈ M₀ | pureTensorFn f φ₀ ∈ U}
      zero_mem' := ⟨M₀.zero_mem, by rw [pureTensorFn_zero_left]; exact U.zero_mem⟩
      add_mem' := fun {f₁ f₂} h₁ h₂ =>
        ⟨M₀.add_mem h₁.1 h₂.1, by rw [pureTensorFn_add_left]; exact U.add_mem h₁.2 h₂.2⟩
      smul_mem' := fun c f hf =>
        ⟨M₀.smul_mem c hf.1, by rw [pureTensorFn_smul_left]; exact U.smul_mem c hf.2⟩ }
  have hSarch_le : Sarch ≤ M₀ := fun _ hf => hf.1
  have hSarch_stab : ArchModStable Sarch := by
    refine ⟨fun f hf k hk => ?_, fun f hf X => ?_⟩
    · refine ⟨?_, ?_⟩
      · have h1 : rightReal k (pureTensorFn f φ₀) ∈ tensorSubmodule M₀ Pf :=
          hUV (hU.2.1 _ hf.2 k hk)
        obtain ⟨r, g, ψ, hli, heq⟩ := tensorSubmodule_decomp_left h1
        have h2 : ∑ i : Fin r, pureTensorFn (g i).1 (ψ i).1 = pureTensorFn (rTr k f) φ₀ := heq.symm
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hφ₀ne
        have heval : rTr k f = ∑ i : Fin r, ((φ₀ x)⁻¹ * (ψ i).1 x) • (g i).1 := by
          funext a
          have ha := congrFun h2 (a, x)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pureTensorFn] at ha ⊢
          have : ∑ i : Fin r, (ψ i).1 x * (g i).1 a = rTr k f a * φ₀ x := by
            convert ha using 2 with i _
            ring
          calc rTr k f a = (φ₀ x)⁻¹ * (rTr k f a * φ₀ x) := by
                rw [mul_comm (rTr k f a), ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
            _ = (φ₀ x)⁻¹ * ∑ i : Fin r, (ψ i).1 x * (g i).1 a := by rw [← this]
            _ = ∑ i : Fin r, (φ₀ x)⁻¹ * (ψ i).1 x * (g i).1 a := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        rw [heval]
        exact M₀.sum_mem fun i _ => M₀.smul_mem _ (g i).2
      · rw [← rightReal_pureTensorFn]
        exact hU.2.1 _ hf.2 k hk
    · refine ⟨?_, ?_⟩
      · have h1 : lieDeriv X (pureTensorFn f φ₀) ∈ tensorSubmodule M₀ Pf :=
          hUV (hU.2.2 _ hf.2 X)
        rw [lieDeriv_pureTensorFn] at h1
        obtain ⟨r, g, ψ, _, heq⟩ := tensorSubmodule_decomp_left h1
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hφ₀ne
        have heval : Arch.R X f = ∑ i : Fin r, ((φ₀ x)⁻¹ * (ψ i).1 x) • (g i).1 := by
          funext a
          have ha := congrFun heq.symm (a, x)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pureTensorFn] at ha ⊢
          have : ∑ i : Fin r, (ψ i).1 x * (g i).1 a = Arch.R X f a * φ₀ x := by
            convert ha using 2 with i _
            ring
          calc Arch.R X f a = (φ₀ x)⁻¹ * (Arch.R X f a * φ₀ x) := by
                rw [mul_comm (Arch.R X f a), ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
            _ = (φ₀ x)⁻¹ * ∑ i : Fin r, (ψ i).1 x * (g i).1 a := by rw [← this]
            _ = ∑ i : Fin r, (φ₀ x)⁻¹ * (ψ i).1 x * (g i).1 a := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        rw [heval]
        exact M₀.sum_mem fun i _ => M₀.smul_mem _ (g i).2
      · rw [← lieDeriv_pureTensorFn]
        exact hU.2.2 _ hf.2 X
  have hSarch_eq : Sarch = M₀ := by
    rcases hMirr.2 Sarch hSarch_stab hSarch_le with hbot | htop
    · exfalso
      have h0 : f₀ ∈ Sarch := ⟨hf₀M, hmem⟩
      rw [hbot, Submodule.mem_bot] at h0
      exact hf₀ne h0
    · exact htop
  refine le_antisymm hUV ?_
  rw [tensorSubmodule, Submodule.span_le]
  rintro _ ⟨f, hfM, φ, hφP, rfl⟩
  by_cases hf0 : f = 0
  · subst hf0
    rw [show (fun g : AdelicGL n => (0 : GL (Fin n) ℝ → ℂ) g.1 * φ g.2) = 0 by funext g; simp]
    exact U.zero_mem
  · let Sfin : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ) :=
      { carrier := {ψ ∈ Pf | pureTensorFn f ψ ∈ U}
        zero_mem' := ⟨Pf.zero_mem, by rw [pureTensorFn_zero_right]; exact U.zero_mem⟩
        add_mem' := fun {ψ₁ ψ₂} h₁ h₂ =>
          ⟨Pf.add_mem h₁.1 h₂.1, by rw [pureTensorFn_add_right]; exact U.add_mem h₁.2 h₂.2⟩
        smul_mem' := fun c ψ hψ =>
          ⟨Pf.smul_mem c hψ.1, by rw [pureTensorFn_smul_right]; exact U.smul_mem c hψ.2⟩ }
    have hSfin_le : Sfin ≤ Pf := fun _ hψ => hψ.1
    have hSfin_stab : FinModStable Sfin := by
      intro ψ hψ h
      refine ⟨?_, ?_⟩
      · have h1 : rightFinite h (pureTensorFn f ψ) ∈ tensorSubmodule M₀ Pf :=
          hUV (hU.1 _ hψ.2 h)
        rw [rightFinite_pureTensorFn] at h1
        obtain ⟨r, g, χ, _, heq⟩ := tensorSubmodule_decomp_right h1
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hf0
        have heval : finRight h ψ = ∑ i : Fin r, ((f a)⁻¹ * (g i).1 a) • (χ i).1 := by
          funext x
          have hx := congrFun heq.symm (a, x)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pureTensorFn] at hx ⊢
          calc finRight h ψ x = (f a)⁻¹ * (f a * finRight h ψ x) := by
                rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
            _ = (f a)⁻¹ * ∑ i : Fin r, (g i).1 a * (χ i).1 x := by rw [← hx]
            _ = ∑ i : Fin r, (f a)⁻¹ * (g i).1 a * (χ i).1 x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        rw [heval]
        exact Pf.sum_mem fun i _ => Pf.smul_mem _ (χ i).2
      · rw [← rightFinite_pureTensorFn]
        exact hU.1 _ hψ.2 h
    have hfS : f ∈ Sarch := hSarch_eq ▸ hfM
    have hSfin_eq : Sfin = Pf := by
      rcases hFirr.2 Sfin hSfin_stab hSfin_le with hbot | htop
      · exfalso
        have h0 : φ₀ ∈ Sfin := ⟨hφ₀P, hfS.2⟩
        rw [hbot, Submodule.mem_bot] at h0
        exact hφ₀ne h0
      · exact htop
    have hφS : φ ∈ Sfin := hSfin_eq ▸ hφP
    exact hφS.2

theorem tensorSubmodule_exists_pure_mem {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hFstab : FinModStable Pf) (hFirr : FinIrred Pf) (hSchur : FinSchur Pf hFstab)
    {U : Submodule ℂ (AdelicGL n → ℂ)} (hU : IsStable U) (hUV : U ≤ tensorSubmodule M₀ Pf)
    (hUne : U ≠ ⊥) :
    ∃ f₀ ∈ M₀, f₀ ≠ 0 ∧ ∃ φ₀ ∈ Pf, φ₀ ≠ 0 ∧ pureTensorFn f₀ φ₀ ∈ U := by
  classical
  let HasLen : ℕ → Prop := fun r =>
    ∃ (f : Fin r → M₀) (φ : Fin r → Pf),
      (∑ i : Fin r, pureTensorFn (f i).1 (φ i).1) ∈ U ∧
      (∑ i : Fin r, pureTensorFn (f i).1 (φ i).1) ≠ 0
  have hex : ∃ r, HasLen r := by
    obtain ⟨Φ, hΦU, hΦne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    obtain ⟨r, f, φ, _, hΦeq⟩ := tensorSubmodule_decomp_left (hUV hΦU)
    exact ⟨r, f, φ, hΦeq ▸ hΦU, hΦeq ▸ hΦne⟩
  let r := Nat.find hex
  obtain ⟨f, φ, huU, hune⟩ := Nat.find_spec hex
  have hrmin : ∀ m < r, ¬ HasLen m := fun m hm => Nat.find_min hex hm
  have hrpos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hsum0 : ∑ i : Fin r, pureTensorFn (f i).1 (φ i).1 = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    exact hune hsum0
  by_cases hr1 : r = 1
  · let i₀ : Fin r := ⟨0, by omega⟩
    have heq : ∑ i : Fin r, pureTensorFn (f i).1 (φ i).1 = pureTensorFn (f i₀).1 (φ i₀).1 := by
      rw [Finset.sum_eq_single i₀]
      · intro j _ hne
        exfalso
        apply hne
        exact Fin.ext (by omega)
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    rw [heq] at huU hune
    refine ⟨(f i₀).1, (f i₀).2, ?_, (φ i₀).1, (φ i₀).2, ?_, huU⟩
    · intro h0
      rw [h0, pureTensorFn_zero_left] at hune
      exact hune rfl
    · intro h0
      rw [h0, pureTensorFn_zero_right] at hune
      exact hune rfl
  · obtain ⟨m, hrm⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hm1 : 1 ≤ m := by omega
    have hliF : LinearIndependent ℂ (fun i : Fin r => (f i).1) := by
      by_contra hdep
      rw [linearIndependent_iff'] at hdep
      push Not at hdep
      obtain ⟨s, c, hsum, k, hk, hck⟩ := hdep
      let c' : Fin r → ℂ := fun i => if i ∈ s then c i else 0
      have hsum' : ∑ i : Fin r, c' i • (f i).1 = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · convert hsum using 2 with i hi
          simp [c', hi]
        · intro i _ hi
          simp [c', hi]
      have hck' : c' k ≠ 0 := by simpa [c', hk] using hck
      let ek : Fin r ≃ Fin (m + 1) := finCongr hrm
      let k' : Fin (m + 1) := ek k
      have hsum2 : ∑ i : Fin (m + 1), c' (ek.symm i) • (f (ek.symm i)).1 = 0 :=
        (Equiv.sum_comp ek.symm (fun i => c' i • (f i).1)).trans hsum'
      rw [Fin.sum_univ_succAbove _ k'] at hsum2
      have hfk : (f (ek.symm k')).1 =
          ∑ j : Fin m, (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) •
            (f (ek.symm (k'.succAbove j))).1 := by
        have hck2 : c' (ek.symm k') ≠ 0 := by simpa [k'] using hck'
        have h1 : c' (ek.symm k') • (f (ek.symm k')).1 =
            -(∑ j : Fin m, c' (ek.symm (k'.succAbove j)) • (f (ek.symm (k'.succAbove j))).1) :=
          eq_neg_of_add_eq_zero_left hsum2
        calc (f (ek.symm k')).1
            = (c' (ek.symm k'))⁻¹ • (c' (ek.symm k') • (f (ek.symm k')).1) := by
                rw [inv_smul_smul₀ hck2]
          _ = (c' (ek.symm k'))⁻¹ •
                -(∑ j : Fin m, c' (ek.symm (k'.succAbove j)) • (f (ek.symm (k'.succAbove j))).1) := by
                rw [h1]
          _ = ∑ j : Fin m, (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) •
                (f (ek.symm (k'.succAbove j))).1 := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_smul, ← neg_smul]
                congr 1
                ring
      have hrew : ∑ i : Fin r, pureTensorFn (f i).1 (φ i).1 =
          ∑ j : Fin m, pureTensorFn (f (ek.symm (k'.succAbove j))).1
            ((φ (ek.symm (k'.succAbove j))) +
              (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) • (φ (ek.symm k'))).1 := by
        rw [← Equiv.sum_comp ek.symm, Fin.sum_univ_succAbove _ k', hfk,
          pureTensorFn_sum_left, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_add, Submodule.coe_smul_of_tower, pureTensorFn_add_right,
          pureTensorFn_smul_right, pureTensorFn_smul_left, add_comm]
      apply hrmin m (by omega)
      refine ⟨fun j => f (ek.symm (k'.succAbove j)),
        fun j => φ (ek.symm (k'.succAbove j)) +
          (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) • φ (ek.symm k'),
        hrew ▸ huU, hrew ▸ hune⟩
    have hliΦ : LinearIndependent ℂ (fun i : Fin r => (φ i).1) := by
      by_contra hdep
      rw [linearIndependent_iff'] at hdep
      push Not at hdep
      obtain ⟨s, c, hsum, k, hk, hck⟩ := hdep
      let c' : Fin r → ℂ := fun i => if i ∈ s then c i else 0
      have hsum' : ∑ i : Fin r, c' i • (φ i).1 = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · convert hsum using 2 with i hi
          simp [c', hi]
        · intro i _ hi
          simp [c', hi]
      have hck' : c' k ≠ 0 := by simpa [c', hk] using hck
      let ek : Fin r ≃ Fin (m + 1) := finCongr hrm
      let k' : Fin (m + 1) := ek k
      have hsum2 : ∑ i : Fin (m + 1), c' (ek.symm i) • (φ (ek.symm i)).1 = 0 :=
        (Equiv.sum_comp ek.symm (fun i => c' i • (φ i).1)).trans hsum'
      rw [Fin.sum_univ_succAbove _ k'] at hsum2
      have hφk : (φ (ek.symm k')).1 =
          ∑ j : Fin m, (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) •
            (φ (ek.symm (k'.succAbove j))).1 := by
        have hck2 : c' (ek.symm k') ≠ 0 := by simpa [k'] using hck'
        have h1 : c' (ek.symm k') • (φ (ek.symm k')).1 =
            -(∑ j : Fin m, c' (ek.symm (k'.succAbove j)) • (φ (ek.symm (k'.succAbove j))).1) :=
          eq_neg_of_add_eq_zero_left hsum2
        calc (φ (ek.symm k')).1
            = (c' (ek.symm k'))⁻¹ • (c' (ek.symm k') • (φ (ek.symm k')).1) := by
                rw [inv_smul_smul₀ hck2]
          _ = (c' (ek.symm k'))⁻¹ •
                -(∑ j : Fin m, c' (ek.symm (k'.succAbove j)) • (φ (ek.symm (k'.succAbove j))).1) := by
                rw [h1]
          _ = ∑ j : Fin m, (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) •
                (φ (ek.symm (k'.succAbove j))).1 := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_smul, ← neg_smul]
                congr 1
                ring
      have hrew : ∑ i : Fin r, pureTensorFn (f i).1 (φ i).1 =
          ∑ j : Fin m, pureTensorFn
            ((f (ek.symm (k'.succAbove j))) +
              (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) • (f (ek.symm k'))).1
            (φ (ek.symm (k'.succAbove j))).1 := by
        rw [← Equiv.sum_comp ek.symm, Fin.sum_univ_succAbove _ k', hφk,
          pureTensorFn_sum_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_add, Submodule.coe_smul_of_tower, pureTensorFn_add_left,
          pureTensorFn_smul_left, pureTensorFn_smul_right, add_comm]
      apply hrmin m (by omega)
      refine ⟨fun j => f (ek.symm (k'.succAbove j)) +
          (-(c' (ek.symm k'))⁻¹ * c' (ek.symm (k'.succAbove j))) • f (ek.symm k'),
        fun j => φ (ek.symm (k'.succAbove j)),
        hrew ▸ huU, hrew ▸ hune⟩
    let S : Submodule ℂ (Fin r → Pf) :=
      { carrier := {ψ | (∑ i : Fin r, pureTensorFn (f i).1 (ψ i).1) ∈ U}
        zero_mem' := by
          change (∑ i : Fin r, pureTensorFn (f i).1 (0 : GL (Fin n) FiniteAdeles → ℂ)) ∈ U
          have : ∑ i : Fin r, pureTensorFn (f i).1 (0 : GL (Fin n) FiniteAdeles → ℂ) = 0 := by
            simp [pureTensorFn_zero_right]
          rw [this]
          exact U.zero_mem
        add_mem' := fun {ψ₁ ψ₂} h₁ h₂ => by
          change (∑ i : Fin r, pureTensorFn (f i).1 (ψ₁ i + ψ₂ i).1) ∈ U
          have : ∑ i : Fin r, pureTensorFn (f i).1 (ψ₁ i + ψ₂ i).1 =
              (∑ i : Fin r, pureTensorFn (f i).1 (ψ₁ i).1) +
              (∑ i : Fin r, pureTensorFn (f i).1 (ψ₂ i).1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => pureTensorFn_add_right _ _ _
          rw [this]
          exact U.add_mem h₁ h₂
        smul_mem' := fun c ψ hψ => by
          change (∑ i : Fin r, pureTensorFn (f i).1 (c • ψ i).1) ∈ U
          have : ∑ i : Fin r, pureTensorFn (f i).1 (c • ψ i).1 =
              c • ∑ i : Fin r, pureTensorFn (f i).1 (ψ i).1 := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => pureTensorFn_smul_right _ _ _
          rw [this]
          exact U.smul_mem c hψ }
    have hSfin : ∀ (h : GL (Fin n) FiniteAdeles) (ψ : S),
        (fun i : Fin r => (⟨finRight h (ψ.1 i).1, hFstab (ψ.1 i).1 (ψ.1 i).2 h⟩ : Pf)) ∈ S := by
      intro h ψ
      change (∑ i : Fin r, pureTensorFn (f i).1 (finRight h (ψ.1 i).1)) ∈ U
      have : ∑ i : Fin r, pureTensorFn (f i).1 (finRight h (ψ.1 i).1) =
          rightFinite h (∑ i : Fin r, pureTensorFn (f i).1 (ψ.1 i).1) := by
        rw [rightFinite_sum]
        rfl
      rw [this]
      exact hU.1 _ ψ.2 h
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let proj₀ : S →ₗ[ℂ] Pf :=
      { toFun := fun ψ => ψ.1 i₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hproj_inj : Function.Injective proj₀ := by
      intro ψ₁ ψ₂ hpeq
      rw [← sub_eq_zero]
      set ψ : S := ψ₁ - ψ₂
      have hψ0 : ψ.1 i₀ = 0 := sub_eq_zero.mpr hpeq
      let ek : Fin r ≃ Fin (m + 1) := finCongr hrm
      have hek0 : ek i₀ = 0 := Fin.ext rfl
      have hsum_red : ∑ i : Fin r, pureTensorFn (f i).1 (ψ.1 i).1 =
          ∑ j : Fin m, pureTensorFn (f (ek.symm j.succ)).1 (ψ.1 (ek.symm j.succ)).1 := by
        rw [← Equiv.sum_comp ek.symm, Fin.sum_univ_succ]
        have h0 : ek.symm 0 = i₀ := by rw [← hek0, Equiv.symm_apply_apply]
        rw [h0, hψ0, Submodule.coe_zero, pureTensorFn_zero_right, zero_add]
      have hsum0 : ∑ i : Fin r, pureTensorFn (f i).1 (ψ.1 i).1 = 0 := by
        by_contra hne
        exact hrmin m (by omega) ⟨fun j => f (ek.symm j.succ), fun j => ψ.1 (ek.symm j.succ),
          hsum_red ▸ ψ.2, hsum_red ▸ hne⟩
      have hall := sum_pureTensorFn_eq_zero_right hliF hsum0
      exact Subtype.ext (funext fun i => Subtype.ext (hall i))
    have hproj_surj : Function.Surjective proj₀ := by
      let W : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ) :=
        (LinearMap.range proj₀).map Pf.subtype
      have hWle : W ≤ Pf := Submodule.map_subtype_le _ _
      have hWstab : FinModStable W := by
        rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩ h
        refine ⟨proj₀ ⟨fun i => ⟨finRight h (ψ.1 i).1, hFstab (ψ.1 i).1 (ψ.1 i).2 h⟩,
          hSfin h ψ⟩, ⟨_, rfl⟩, rfl⟩
      have hWne : W ≠ ⊥ := by
        intro hbot
        have hmem : (φ i₀).1 ∈ W := ⟨proj₀ ⟨φ, huU⟩, ⟨_, rfl⟩, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hliΦ.ne_zero i₀ hmem
      rcases hFirr.2 W hWstab hWle with hbot | htop
      · exact absurd hbot hWne
      · intro y
        have hyW : y.1 ∈ (LinearMap.range proj₀).map Pf.subtype := by
          change y.1 ∈ W
          rw [htop]
          exact y.2
        rw [Submodule.mem_map] at hyW
        obtain ⟨z, hz, hzy⟩ := hyW
        obtain ⟨ψ, hψ⟩ := hz
        exact ⟨ψ, hψ.trans (Subtype.ext hzy)⟩
    let e₀ : S ≃ₗ[ℂ] Pf := LinearEquiv.ofBijective proj₀ ⟨hproj_inj, hproj_surj⟩
    have he₀_fin : ∀ (h : GL (Fin n) FiniteAdeles) (y : Pf),
        e₀.symm ⟨finRight h y.1, hFstab y.1 y.2 h⟩ =
          ⟨fun i => ⟨finRight h ((e₀.symm y).1 i).1,
            hFstab ((e₀.symm y).1 i).1 ((e₀.symm y).1 i).2 h⟩, hSfin h (e₀.symm y)⟩ := by
      intro h y
      apply e₀.injective
      rw [e₀.apply_symm_apply]
      apply Subtype.ext
      change finRight h y.1 = finRight h ((e₀ (e₀.symm y)).1)
      rw [e₀.apply_symm_apply]
    let T : Pf →ₗ[ℂ] Pf :=
      { toFun := fun y => (e₀.symm y).1 i₁
        map_add' := fun y₁ y₂ => by simp
        map_smul' := fun c y => by simp }
    have hTfin : ∀ (h : GL (Fin n) FiniteAdeles) (y : Pf),
        T ⟨finRight h y.1, hFstab y.1 y.2 h⟩ =
          ⟨finRight h (T y).1, hFstab (T y).1 (T y).2 h⟩ := by
      intro h y
      change (e₀.symm ⟨finRight h y.1, hFstab y.1 y.2 h⟩).1 i₁ = _
      rw [he₀_fin h y]
      rfl
    obtain ⟨c, hc⟩ := hSchur T hTfin
    have hφ1 : (φ i₁).1 = c • (φ i₀).1 := by
      have h1 : e₀.symm (φ i₀) = ⟨φ, huU⟩ := by
        apply e₀.injective
        rw [e₀.apply_symm_apply]
        rfl
      have h2 := LinearMap.congr_fun hc (φ i₀)
      have h3 : T (φ i₀) = φ i₁ := by
        change (e₀.symm (φ i₀)).1 i₁ = φ i₁
        rw [h1]
      rw [h3] at h2
      exact congrArg Subtype.val h2
    exfalso
    let gcoef : Fin r → ℂ := fun i => if i = i₁ then 1 else if i = i₀ then -c else 0
    have hlin : ∑ i : Fin r, gcoef i • (φ i).1 = 0 := by
      have hi10 : i₁ ≠ i₀ := by
        intro heq
        have := congrArg Fin.val heq
        simp [i₀, i₁] at this
      have hsub : ({i₁, i₀} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hi10]
        simp [gcoef, hi10.symm, hφ1]
      · intro i _ hi
        have h1 : i ≠ i₁ := fun h => hi (by simp [h])
        have h2 : i ≠ i₀ := fun h => hi (by simp [h])
        simp [gcoef, h1, h2]
    have h0 := linearIndependent_iff'.mp hliΦ Finset.univ gcoef hlin i₁ (Finset.mem_univ i₁)
    simp [gcoef] at h0

theorem tensorSubmodule_irreducible_of_schur {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hFstab : FinModStable Pf) (hMirr : ArchIrred M₀) (hFirr : FinIrred Pf)
    (hSchur : FinSchur Pf hFstab)
    (U : Submodule ℂ (AdelicGL n → ℂ)) (hU : IsStable U) (hUV : U ≤ tensorSubmodule M₀ Pf) :
    U = ⊥ ∨ U = tensorSubmodule M₀ Pf := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨f₀, hf₀M, hf₀ne, φ₀, hφ₀P, hφ₀ne, hmem⟩ :=
      tensorSubmodule_exists_pure_mem hFstab hFirr hSchur hU hUV hbot
    exact tensorSubmodule_eq_of_pure_mem hMirr hFirr hU hUV hf₀M hf₀ne hφ₀P hφ₀ne hmem

theorem tensorSubmodule_irreducible {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hFsmooth : ∀ φ ∈ Pf, FinSmooth φ) (hFadm : FinAdmissible Pf)
    (hFstab : FinModStable Pf) (hMirr : ArchIrred M₀) (hFirr : FinIrred Pf)
    (U : Submodule ℂ (AdelicGL n → ℂ)) (hU : IsStable U) (hUV : U ≤ tensorSubmodule M₀ Pf) :
    U = ⊥ ∨ U = tensorSubmodule M₀ Pf :=
  tensorSubmodule_irreducible_of_schur hFstab hMirr hFirr
    (finSchur_of_admissible hFsmooth hFadm hFstab hFirr) U hU hUV

def mkAdmissibleRep
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f)
    (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀)
    (hMstab : ArchModStable M₀)
    (hMirr : ArchIrred M₀)
    (hFsmooth : ∀ φ ∈ Pf, FinSmooth φ)
    (hFadm : FinAdmissible Pf)
    (hFstab : FinModStable Pf)
    (hFirr : FinIrred Pf) : AdmissibleRepresentation n where
  V := tensorSubmodule M₀ Pf
  W := ⊥
  smooth := tensorSubmodule_smoothFinite hMsmooth hMkfin hFsmooth
  admissible := tensorSubmodule_finiteMultiplicity hMadm hFadm
  stableV := tensorSubmodule_isStable hMsmooth hMstab hFstab
  stableW := stable_bot
  proper := tensorSubmodule_bot_lt hMirr.1 hFirr.1
  irreducible := fun U hU _ hUV =>
    tensorSubmodule_irreducible hFsmooth hFadm hFstab hMirr hFirr U hU hUV

end IrreducibilityAndConstruction

section HermitianProduct

structure PosHermitian (M : Type*) [AddCommGroup M] [Module ℂ M] where
  toFun : M → M → ℂ
  add_left : ∀ x y z, toFun (x + y) z = toFun x z + toFun y z
  smul_left : ∀ (c : ℂ) x y, toFun (c • x) y = c * toFun x y
  conj_symm : ∀ x y, toFun y x = starRingEnd ℂ (toFun x y)
  self_im : ∀ x, (toFun x x).im = 0
  self_re_nonneg : ∀ x, 0 ≤ (toFun x x).re
  self_pos : ∀ x, x ≠ 0 → 0 < (toFun x x).re

namespace PosHermitian

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem add_right (H : PosHermitian M) (x y z : M) :
    H.toFun x (y + z) = H.toFun x y + H.toFun x z := by
  rw [H.conj_symm (y + z) x, H.add_left y z x, map_add,
    ← H.conj_symm y x, ← H.conj_symm z x]

theorem smul_right (H : PosHermitian M) (c : ℂ) (x y : M) :
    H.toFun x (c • y) = starRingEnd ℂ c * H.toFun x y := by
  rw [H.conj_symm (c • y) x, H.smul_left c y x, map_mul, ← H.conj_symm y x]

theorem self_eq_ofReal (H : PosHermitian M) (x : M) :
    H.toFun x x = ((H.toFun x x).re : ℂ) :=
  Complex.ext rfl (H.self_im x)

theorem exists_orthonormal_basis_finrank (H : PosHermitian M) :
    ∀ (d : ℕ) (S : Submodule ℂ M) [FiniteDimensional ℂ S],
      Module.finrank ℂ S = d →
      ∃ e : Fin d → S,
        (∀ i j, H.toFun (e i).1 (e j).1 = if i = j then 1 else 0) ∧
        Submodule.span ℂ (Set.range e) = ⊤
  | 0, S, _, hd => by
    have hsub : Subsingleton S := by
      have hbot : (⊤ : Submodule ℂ S) = ⊥ := by
        have h1 : Module.finrank ℂ (⊤ : Submodule ℂ S) = 0 := by
          rw [finrank_top, hd]
        exact Submodule.finrank_eq_zero.mp h1
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := by
        have : x ∈ (⊥ : Submodule ℂ S) := hbot ▸ Submodule.mem_top
        exact (Submodule.mem_bot ℂ).mp this
      have hy : y = 0 := by
        have : y ∈ (⊥ : Submodule ℂ S) := hbot ▸ Submodule.mem_top
        exact (Submodule.mem_bot ℂ).mp this
      rw [hx, hy]
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact Submodule.zero_mem _
  | d + 1, S, _, hd => by
    have hnt : Nontrivial S := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : S)
    have hv1 : v.1 ≠ 0 := fun h0 => hv (Subtype.ext h0)
    have hpos : 0 < (H.toFun v.1 v.1).re := H.self_pos v.1 hv1
    let r : ℝ := Real.sqrt (H.toFun v.1 v.1).re
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    let u : S := ((r : ℂ)⁻¹) • v
    have huu : H.toFun u.1 u.1 = 1 := by
      change H.toFun (((r : ℂ)⁻¹) • v.1) (((r : ℂ)⁻¹) • v.1) = 1
      rw [H.smul_left, H.smul_right, map_inv₀, Complex.conj_ofReal, H.self_eq_ofReal v.1]
      have hsq : ((H.toFun v.1 v.1).re : ℂ) = (r : ℂ) * (r : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      rw [hsq]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      field_simp [hrc]
    let L : S →ₗ[ℂ] ℂ :=
      { toFun := fun w => H.toFun w.1 u.1
        map_add' := fun w₁ w₂ => H.add_left w₁.1 w₂.1 u.1
        map_smul' := fun c w => by simp [H.smul_left] }
    have hLu : L u = 1 := huu
    have hLsurj : LinearMap.range L = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨c • u, ?_⟩
      rw [map_smul, hLu, smul_eq_mul, mul_one]
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hLsurj, finrank_top, Module.finrank_self, hd] at hrk
    have hker_rk : Module.finrank ℂ (LinearMap.ker L) = d := by omega
    let T : Submodule ℂ M := (LinearMap.ker L).map S.subtype
    have hTS : T ≤ S := Submodule.map_subtype_le _ _
    let eKT : LinearMap.ker L ≃ₗ[ℂ] T :=
      LinearEquiv.ofInjective (S.subtype.comp (LinearMap.ker L).subtype)
        (Subtype.val_injective.comp Subtype.val_injective) |>.trans
        (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))
    have : FiniteDimensional ℂ T := eKT.finiteDimensional
    have hTrk : Module.finrank ℂ T = d := by rw [← eKT.finrank_eq, hker_rk]
    obtain ⟨e', he'orth, he'span⟩ := exists_orthonormal_basis_finrank H d T hTrk
    let e : Fin (d + 1) → S := Fin.cons u (fun i => ⟨(e' i).1, hTS (e' i).2⟩)
    refine ⟨e, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [e, huu]
        · have hj' : (e' j').1 ∈ T := (e' j').2
          obtain ⟨w, hw, hwe⟩ := hj'
          have h0 : H.toFun (e' j').1 u.1 = 0 := by
            rw [← hwe]
            exact hw
          simp only [e, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          rw [H.conj_symm, h0, map_zero]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · have hi' : (e' i').1 ∈ T := (e' i').2
          obtain ⟨w, hw, hwe⟩ := hi'
          have h0 : H.toFun (e' i').1 u.1 = 0 := by
            rw [← hwe]
            exact hw
          simp only [e, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          exact h0
        · simp only [e, Fin.cons_succ, Fin.succ_inj]
          exact he'orth i' j'
    · rw [eq_top_iff]
      intro w _
      let w₀ : S := w - L w • u
      have hw₀ : w₀ ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hLu, smul_eq_mul, mul_one, sub_self]
      have hw₀T : w₀.1 ∈ T := ⟨w₀, hw₀, rfl⟩
      have hmemT : (⟨w₀.1, hw₀T⟩ : T) ∈ Submodule.span ℂ (Set.range e') :=
        he'span ▸ Submodule.mem_top
      have hw₀_span : w₀ ∈ Submodule.span ℂ (Set.range e) := by
        let inc : T →ₗ[ℂ] S :=
          { toFun := fun x => ⟨x.1, hTS x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hmap : (Submodule.span ℂ (Set.range e')).map inc ≤ Submodule.span ℂ (Set.range e) := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Submodule.subset_span ⟨i.succ, rfl⟩
        exact hmap ⟨⟨w₀.1, hw₀T⟩, hmemT, Subtype.ext rfl⟩
      have hu_span : u ∈ Submodule.span ℂ (Set.range e) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hw_eq : w = w₀ + L w • u := by simp [w₀]
      rw [hw_eq]
      exact Submodule.add_mem _ hw₀_span (Submodule.smul_mem _ _ hu_span)

theorem exists_orthonormal_span (H : PosHermitian M) {m : ℕ} (φ : Fin m → M) :
    ∃ (k : ℕ) (e : Fin k → M) (c : Fin m → Fin k → ℂ),
      (∀ a b, H.toFun (e a) (e b) = if a = b then 1 else 0) ∧
      ∀ i : Fin m, φ i = ∑ a : Fin k, c i a • e a := by
  let S : Submodule ℂ M := Submodule.span ℂ (Set.range φ)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
  obtain ⟨e, horth, hspan⟩ := H.exists_orthonormal_basis_finrank (Module.finrank ℂ S) S rfl
  have hex : ∀ i : Fin m, ∃ c : Fin (Module.finrank ℂ S) → ℂ,
      φ i = ∑ a : Fin (Module.finrank ℂ S), c a • (e a).1 := by
    intro i
    have hmem : (⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) ∈ Submodule.span ℂ (Set.range e) :=
      hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this.symm
  choose c hc using hex
  exact ⟨Module.finrank ℂ S, fun a => (e a).1, c, horth, hc⟩

end PosHermitian

section TensorProductHermitian

variable {M₀ Pf : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup Pf] [Module ℂ Pf]

def hermLeftMap (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (f₂ : M₀) (φ₂ : Pf) : TensorProduct ℂ M₀ Pf →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun f₁ =>
        { toFun := fun φ₁ => Hinf.toFun f₁ f₂ * Hfin.toFun φ₁ φ₂
          map_add' := fun φ₁ φ₁' => by rw [Hfin.add_left, mul_add]
          map_smul' := fun c φ₁ => by simp [Hfin.smul_left]; ring }
      map_add' := fun f₁ f₁' => by
        ext φ₁
        simp [Hinf.add_left, add_mul]
      map_smul' := fun c f₁ => by
        ext φ₁
        simp [Hinf.smul_left, mul_assoc] }

theorem hermLeftMap_tmul (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (f₁ f₂ : M₀) (φ₁ φ₂ : Pf) :
    hermLeftMap Hinf Hfin f₂ φ₂ (f₁ ⊗ₜ[ℂ] φ₁) = Hinf.toFun f₁ f₂ * Hfin.toFun φ₁ φ₂ :=
  TensorProduct.lift.tmul f₁ φ₁

theorem hermLeftMap_add_right_fst (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (f₂ f₂' : M₀) (φ₂ : Pf) (t : TensorProduct ℂ M₀ Pf) :
    hermLeftMap Hinf Hfin (f₂ + f₂') φ₂ t =
      hermLeftMap Hinf Hfin f₂ φ₂ t + hermLeftMap Hinf Hfin f₂' φ₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul f₁ φ₁ => simp only [hermLeftMap_tmul, Hinf.add_right, add_mul]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem hermLeftMap_smul_right_fst (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (c : ℂ) (f₂ : M₀) (φ₂ : Pf) (t : TensorProduct ℂ M₀ Pf) :
    hermLeftMap Hinf Hfin (c • f₂) φ₂ t =
      starRingEnd ℂ c * hermLeftMap Hinf Hfin f₂ φ₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul f₁ φ₁ => simp only [hermLeftMap_tmul, Hinf.smul_right]; ring
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

theorem hermLeftMap_add_right_snd (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (f₂ : M₀) (φ₂ φ₂' : Pf) (t : TensorProduct ℂ M₀ Pf) :
    hermLeftMap Hinf Hfin f₂ (φ₂ + φ₂') t =
      hermLeftMap Hinf Hfin f₂ φ₂ t + hermLeftMap Hinf Hfin f₂ φ₂' t := by
  induction t using TensorProduct.inductionOn with
  | tmul f₁ φ₁ => simp only [hermLeftMap_tmul, Hfin.add_right, mul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem hermLeftMap_smul_right_snd (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (c : ℂ) (f₂ : M₀) (φ₂ : Pf) (t : TensorProduct ℂ M₀ Pf) :
    hermLeftMap Hinf Hfin f₂ (c • φ₂) t =
      starRingEnd ℂ c * hermLeftMap Hinf Hfin f₂ φ₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul f₁ φ₁ => simp only [hermLeftMap_tmul, Hfin.smul_right]; ring
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

def hermRightConjMap (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (t₁ : TensorProduct ℂ M₀ Pf) : TensorProduct ℂ M₀ Pf →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun f₂ =>
        { toFun := fun φ₂ => starRingEnd ℂ (hermLeftMap Hinf Hfin f₂ φ₂ t₁)
          map_add' := fun φ₂ φ₂' => by rw [hermLeftMap_add_right_snd, map_add]
          map_smul' := fun c φ₂ => by
            simp [hermLeftMap_smul_right_snd, map_mul] }
      map_add' := fun f₂ f₂' => by
        ext φ₂
        simp [hermLeftMap_add_right_fst, map_add]
      map_smul' := fun c f₂ => by
        ext φ₂
        simp [hermLeftMap_smul_right_fst, map_mul] }

def tensorProdHermFun (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (t₁ t₂ : TensorProduct ℂ M₀ Pf) : ℂ :=
  starRingEnd ℂ (hermRightConjMap Hinf Hfin t₁ t₂)

theorem tensorProdHermFun_tmul (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (f₁ f₂ : M₀) (φ₁ φ₂ : Pf) :
    tensorProdHermFun Hinf Hfin (f₁ ⊗ₜ[ℂ] φ₁) (f₂ ⊗ₜ[ℂ] φ₂) =
      Hinf.toFun f₁ f₂ * Hfin.toFun φ₁ φ₂ := by
  unfold tensorProdHermFun hermRightConjMap
  rw [TensorProduct.lift.tmul]
  simp [hermLeftMap_tmul]

theorem tensorProdHermFun_add_left (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (t₁ t₁' t₂ : TensorProduct ℂ M₀ Pf) :
    tensorProdHermFun Hinf Hfin (t₁ + t₁') t₂ =
      tensorProdHermFun Hinf Hfin t₁ t₂ + tensorProdHermFun Hinf Hfin t₁' t₂ := by
  unfold tensorProdHermFun
  rw [← map_add]
  congr 1
  induction t₂ using TensorProduct.inductionOn with
  | tmul f₂ φ₂ =>
    simp only [hermRightConjMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      map_add]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ring

theorem tensorProdHermFun_smul_left (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (c : ℂ) (t₁ t₂ : TensorProduct ℂ M₀ Pf) :
    tensorProdHermFun Hinf Hfin (c • t₁) t₂ = c * tensorProdHermFun Hinf Hfin t₁ t₂ := by
  unfold tensorProdHermFun
  have h1 : hermRightConjMap Hinf Hfin (c • t₁) t₂ =
      starRingEnd ℂ c * hermRightConjMap Hinf Hfin t₁ t₂ := by
    induction t₂ using TensorProduct.inductionOn with
    | tmul f₂ φ₂ =>
      simp only [hermRightConjMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        map_smul, smul_eq_mul, map_mul]
    | add x y hx hy =>
      simp only [map_add, hx, hy, mul_add]
  rw [h1, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

theorem tensorProdHermFun_conj_symm (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (t₁ t₂ : TensorProduct ℂ M₀ Pf) :
    tensorProdHermFun Hinf Hfin t₂ t₁ = starRingEnd ℂ (tensorProdHermFun Hinf Hfin t₁ t₂) := by
  induction t₁ using TensorProduct.inductionOn with
  | tmul f₁ φ₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul f₂ φ₂ =>
      rw [tensorProdHermFun_tmul, tensorProdHermFun_tmul, map_mul,
        Hinf.conj_symm, Hfin.conj_symm]
    | add x y hx hy =>
      rw [tensorProdHermFun_add_left, hx, hy, ← map_add]
      congr 1
      simp only [tensorProdHermFun, map_add]
  | add x y hx hy =>
    rw [tensorProdHermFun_add_left, map_add, ← hx, ← hy]
    simp only [tensorProdHermFun, map_add]

theorem tensorProdHermFun_add_right (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (t₁ t₂ t₂' : TensorProduct ℂ M₀ Pf) :
    tensorProdHermFun Hinf Hfin t₁ (t₂ + t₂') =
      tensorProdHermFun Hinf Hfin t₁ t₂ + tensorProdHermFun Hinf Hfin t₁ t₂' := by
  simp only [tensorProdHermFun, map_add]

theorem tensorProdHermFun_sum_left (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    {ι : Type*} (s : Finset ι) (g : ι → TensorProduct ℂ M₀ Pf) (t : TensorProduct ℂ M₀ Pf) :
    tensorProdHermFun Hinf Hfin (∑ i ∈ s, g i) t =
      ∑ i ∈ s, tensorProdHermFun Hinf Hfin (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := tensorProdHermFun_smul_left Hinf Hfin 0 0 t
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorProdHermFun_add_left, ih]

theorem tensorProdHermFun_sum_right (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    {ι : Type*} (s : Finset ι) (t : TensorProduct ℂ M₀ Pf) (g : ι → TensorProduct ℂ M₀ Pf) :
    tensorProdHermFun Hinf Hfin t (∑ i ∈ s, g i) =
      ∑ i ∈ s, tensorProdHermFun Hinf Hfin t (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorProdHermFun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorProdHermFun_add_right, ih]

theorem exists_tmul_sum (t : TensorProduct ℂ M₀ Pf) :
    ∃ (m : ℕ) (f : Fin m → M₀) (φ : Fin m → Pf), t = ∑ i : Fin m, f i ⊗ₜ[ℂ] φ i := by
  induction t using TensorProduct.inductionOn with
  | tmul f φ => exact ⟨1, fun _ => f, fun _ => φ, by simp⟩
  | add x y hx hy =>
    obtain ⟨m₁, f₁, φ₁, rfl⟩ := hx
    obtain ⟨m₂, f₂, φ₂, rfl⟩ := hy
    refine ⟨m₁ + m₂, Fin.append f₁ f₂, Fin.append φ₁ φ₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]

theorem tensorProdHermFun_diag_decomp (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (t : TensorProduct ℂ M₀ Pf) :
    ∃ (k : ℕ) (g : Fin k → M₀) (e : Fin k → Pf),
      t = ∑ a : Fin k, g a ⊗ₜ[ℂ] e a ∧
      tensorProdHermFun Hinf Hfin t t = ∑ a : Fin k, Hinf.toFun (g a) (g a) := by
  obtain ⟨m, f, φ, rfl⟩ := exists_tmul_sum t
  obtain ⟨k, e, c, horth, hc⟩ := Hfin.exists_orthonormal_span φ
  let g : Fin k → M₀ := fun a => ∑ i : Fin m, c i a • f i
  have ht : ∑ i : Fin m, f i ⊗ₜ[ℂ] φ i = ∑ a : Fin k, g a ⊗ₜ[ℂ] e a := by
    calc ∑ i : Fin m, f i ⊗ₜ[ℂ] φ i
        = ∑ i : Fin m, ∑ a : Fin k, (c i a • f i) ⊗ₜ[ℂ] e a := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hc i, TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ a : Fin k, ∑ i : Fin m, (c i a • f i) ⊗ₜ[ℂ] e a := Finset.sum_comm
      _ = ∑ a : Fin k, g a ⊗ₜ[ℂ] e a := by
            refine Finset.sum_congr rfl fun a _ => by rw [TensorProduct.sum_tmul]
  refine ⟨k, g, e, ht, ?_⟩
  rw [ht, tensorProdHermFun_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorProdHermFun_sum_right, Finset.sum_eq_single a]
  · rw [tensorProdHermFun_tmul, horth a a, ite_eq_left rfl, mul_one]
  · intro b _ hba
    rw [tensorProdHermFun_tmul, horth a b, ite_eq_right hba.symm, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

def tensorProductHermitian (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf) :
    PosHermitian (TensorProduct ℂ M₀ Pf) where
  toFun := tensorProdHermFun Hinf Hfin
  add_left := tensorProdHermFun_add_left Hinf Hfin
  smul_left := tensorProdHermFun_smul_left Hinf Hfin
  conj_symm := tensorProdHermFun_conj_symm Hinf Hfin
  self_im t := by
    obtain ⟨k, g, _, _, hdiag⟩ := tensorProdHermFun_diag_decomp Hinf Hfin t
    rw [hdiag, Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ => Hinf.self_im (g a)
  self_re_nonneg t := by
    obtain ⟨k, g, _, _, hdiag⟩ := tensorProdHermFun_diag_decomp Hinf Hfin t
    rw [hdiag, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => Hinf.self_re_nonneg (g a)
  self_pos t ht := by
    obtain ⟨k, g, e, hteq, hdiag⟩ := tensorProdHermFun_diag_decomp Hinf Hfin t
    have hex : ∃ a : Fin k, g a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply ht
      rw [hteq]
      exact Finset.sum_eq_zero fun a _ => by rw [hall a, TensorProduct.zero_tmul]
    obtain ⟨a₀, ha₀⟩ := hex
    rw [hdiag, Complex.re_sum]
    calc (0 : ℝ) < (Hinf.toFun (g a₀) (g a₀)).re := Hinf.self_pos (g a₀) ha₀
      _ ≤ ∑ a : Fin k, (Hinf.toFun (g a) (g a)).re :=
          Finset.single_le_sum (fun a _ => Hinf.self_re_nonneg (g a)) (Finset.mem_univ a₀)

theorem tensorProductHermitian_tmul (Hinf : PosHermitian M₀) (Hfin : PosHermitian Pf)
    (f₁ f₂ : M₀) (φ₁ φ₂ : Pf) :
    (tensorProductHermitian Hinf Hfin).toFun (f₁ ⊗ₜ[ℂ] φ₁) (f₂ ⊗ₜ[ℂ] φ₂) =
      Hinf.toFun f₁ f₂ * Hfin.toFun φ₁ φ₂ :=
  tensorProdHermFun_tmul Hinf Hfin f₁ f₂ φ₁ φ₂

end TensorProductHermitian

end HermitianProduct

section BilinearPairingAndSelfDual

section TensorProductBilinear

variable {M₀ Pf : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup Pf] [Module ℂ Pf]

def bilinLeftMap (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (f₁ : M₀) (φ₁ : Pf) : TensorProduct ℂ M₀ Pf →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun f₂ =>
        { toFun := fun φ₂ => Binf f₁ f₂ * Bfin φ₁ φ₂
          map_add' := fun φ₂ φ₂' => by rw [map_add, mul_add]
          map_smul' := fun c φ₂ => by simp [map_smul]; ring }
      map_add' := fun f₂ f₂' => by
        ext φ₂
        simp [map_add, add_mul]
      map_smul' := fun c f₂ => by
        ext φ₂
        simp [map_smul, mul_assoc] }

def tensorProductBilinear (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ) :
    TensorProduct ℂ M₀ Pf →ₗ[ℂ] TensorProduct ℂ M₀ Pf →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun f₁ =>
        { toFun := fun φ₁ => bilinLeftMap Binf Bfin f₁ φ₁
          map_add' := fun φ₁ φ₁' => by
            apply TensorProduct.ext'
            intro f₂ φ₂
            simp [bilinLeftMap, TensorProduct.lift.tmul, mul_add]
          map_smul' := fun c φ₁ => by
            apply TensorProduct.ext'
            intro f₂ φ₂
            simp [bilinLeftMap, TensorProduct.lift.tmul]
            ring }
      map_add' := fun f₁ f₁' => by
        ext φ₁ f₂ φ₂
        simp [bilinLeftMap, TensorProduct.lift.tmul, add_mul]
      map_smul' := fun c f₁ => by
        ext φ₁ f₂ φ₂
        simp [bilinLeftMap, TensorProduct.lift.tmul, mul_assoc] }

theorem tensorProductBilinear_tmul (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (f₁ f₂ : M₀) (φ₁ φ₂ : Pf) :
    tensorProductBilinear Binf Bfin (f₁ ⊗ₜ[ℂ] φ₁) (f₂ ⊗ₜ[ℂ] φ₂) = Binf f₁ f₂ * Bfin φ₁ φ₂ := by
  unfold tensorProductBilinear
  rw [TensorProduct.lift.tmul]
  exact TensorProduct.lift.tmul f₂ φ₂

theorem tensorProductBilinear_nondeg_left (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (hinf : ∀ f : M₀, f ≠ 0 → ∃ f' : M₀, Binf f f' ≠ 0)
    (hf : ∀ φ : Pf, φ ≠ 0 → ∃ φ' : Pf, Bfin φ φ' ≠ 0) :
    ∀ t : TensorProduct ℂ M₀ Pf, t ≠ 0 → ∃ t' : TensorProduct ℂ M₀ Pf,
      tensorProductBilinear Binf Bfin t t' ≠ 0 := by
  classical
  intro t ht
  let bM := Module.Basis.ofVectorSpace ℂ M₀
  let bF := Module.Basis.ofVectorSpace ℂ Pf
  let B := bM.tensorProduct bF
  let s := (B.repr t).support
  let s₁ := s.image Prod.fst
  let s₂ := s.image Prod.snd
  let φ : Module.Basis.ofVectorSpaceIndex ℂ M₀ → Pf := fun i =>
    ∑ j ∈ s₂, B.repr t (i, j) • bF j
  have ht_eq : t = ∑ i ∈ s₁, bM i ⊗ₜ[ℂ] φ i := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [B, φ, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        Module.Basis.tensorProduct_apply]
    · intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, zero_smul]
  have hex : ∃ i ∈ s₁, φ i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht
    rw [ht_eq]
    exact Finset.sum_eq_zero fun i hi => by rw [hall i hi, TensorProduct.tmul_zero]
  obtain ⟨i₀, hi₀, hφ₀⟩ := hex
  obtain ⟨φ', hφ'⟩ := hf (φ i₀) hφ₀
  let g : M₀ := ∑ i ∈ s₁, Bfin (φ i) φ' • bM i
  have hgne : g ≠ 0 := by
    intro hg0
    exact hφ' (linearIndependent_iff'.mp bM.linearIndependent s₁ (fun i => Bfin (φ i) φ') hg0 i₀ hi₀)
  obtain ⟨f', hf'⟩ := hinf g hgne
  refine ⟨f' ⊗ₜ[ℂ] φ', ?_⟩
  rw [ht_eq, map_sum, LinearMap.sum_apply]
  have heq : (∑ i ∈ s₁, tensorProductBilinear Binf Bfin (bM i ⊗ₜ[ℂ] φ i) (f' ⊗ₜ[ℂ] φ')) = Binf g f' := by
    simp only [tensorProductBilinear_tmul, g, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [heq]
  exact hf'

end TensorProductBilinear

def tensorBilinear {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ) :
    tensorSubmodule M₀ Pf →ₗ[ℂ] tensorSubmodule M₀ Pf →ₗ[ℂ] ℂ where
  toFun x :=
    (tensorProductBilinear Binf Bfin ((tensorEquiv M₀ Pf).symm x)).comp
      (tensorEquiv M₀ Pf).symm.toLinearMap
  map_add' x y := by
    ext z
    simp
  map_smul' c x := by
    ext z
    simp

theorem tensorBilinear_pure {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (f₁ f₂ : M₀) (φ₁ φ₂ : Pf) :
    tensorBilinear Binf Bfin
      ⟨pureTensorFn f₁.1 φ₁.1, pureTensorFn_mem f₁.2 φ₁.2⟩
      ⟨pureTensorFn f₂.1 φ₂.1, pureTensorFn_mem f₂.2 φ₂.2⟩ =
      Binf f₁ f₂ * Bfin φ₁ φ₂ := by
  simp only [tensorBilinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, tensorEquiv_symm_pureTensorFn, tensorProductBilinear_tmul]

theorem tensorBilinear_nondeg_left {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (hinf : ∀ f : M₀, f ≠ 0 → ∃ f' : M₀, Binf f f' ≠ 0)
    (hf : ∀ φ : Pf, φ ≠ 0 → ∃ φ' : Pf, Bfin φ φ' ≠ 0) :
    ∀ x : tensorSubmodule M₀ Pf, x ≠ 0 → ∃ y : tensorSubmodule M₀ Pf,
      tensorBilinear Binf Bfin x y ≠ 0 := by
  intro x hx
  have htx : (tensorEquiv M₀ Pf).symm x ≠ 0 := fun h0 =>
    hx ((tensorEquiv M₀ Pf).symm.injective (h0.trans (map_zero _).symm))
  obtain ⟨t', ht'⟩ := tensorProductBilinear_nondeg_left Binf Bfin hinf hf _ htx
  refine ⟨tensorEquiv M₀ Pf t', ?_⟩
  simpa [tensorBilinear] using ht'

theorem tensorBilinear_rightFinite {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hM : ArchModStable M₀) (hF : FinModStable Pf)
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (hB_fin : ∀ (h : GL (Fin n) FiniteAdeles) (φ₁ φ₂ : Pf),
      Bfin ⟨finRight h φ₁.1, hF φ₁.1 φ₁.2 h⟩ ⟨finRight h φ₂.1, hF φ₂.1 φ₂.2 h⟩ =
        Bfin φ₁ φ₂)
    (h : GL (Fin n) FiniteAdeles) (x y : tensorSubmodule M₀ Pf) :
    tensorBilinear Binf Bfin
      ⟨rightFinite h x.1, (tensorSubmodule_isStable hMsmooth hM hF).1 x.1 x.2 h⟩
      ⟨rightFinite h y.1, (tensorSubmodule_isStable hMsmooth hM hF).1 y.1 y.2 h⟩ =
      tensorBilinear Binf Bfin x y := by
  let Rh : tensorSubmodule M₀ Pf →ₗ[ℂ] tensorSubmodule M₀ Pf :=
    { toFun := fun z => ⟨rightFinite h z.1, (tensorSubmodule_isStable hMsmooth hM hF).1 z.1 z.2 h⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  suffices htp : ∀ t₁ t₂ : TensorProduct ℂ M₀ Pf,
      tensorBilinear Binf Bfin (Rh (tensorEquiv M₀ Pf t₁)) (Rh (tensorEquiv M₀ Pf t₂)) =
        tensorBilinear Binf Bfin (tensorEquiv M₀ Pf t₁) (tensorEquiv M₀ Pf t₂) by
    have hxy := htp ((tensorEquiv M₀ Pf).symm x) ((tensorEquiv M₀ Pf).symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hxy
    exact hxy
  intro t₁ t₂
  induction t₁ using TensorProduct.inductionOn with
  | tmul f₁ φ₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul f₂ φ₂ =>
      have h1 : tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁) =
          ⟨pureTensorFn f₁.1 φ₁.1, pureTensorFn_mem f₁.2 φ₁.2⟩ :=
        Subtype.ext (tensorEquiv_tmul M₀ Pf f₁ φ₁)
      have h2 : tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂) =
          ⟨pureTensorFn f₂.1 φ₂.1, pureTensorFn_mem f₂.2 φ₂.2⟩ :=
        Subtype.ext (tensorEquiv_tmul M₀ Pf f₂ φ₂)
      have hr1 : Rh (tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁)) =
          ⟨pureTensorFn f₁.1 (finRight h φ₁.1), pureTensorFn_mem f₁.2 (hF φ₁.1 φ₁.2 h)⟩ := by
        apply Subtype.ext
        change rightFinite h (tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁)).1 = _
        rw [tensorEquiv_tmul, rightFinite_pureTensorFn]
      have hr2 : Rh (tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂)) =
          ⟨pureTensorFn f₂.1 (finRight h φ₂.1), pureTensorFn_mem f₂.2 (hF φ₂.1 φ₂.2 h)⟩ := by
        apply Subtype.ext
        change rightFinite h (tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂)).1 = _
        rw [tensorEquiv_tmul, rightFinite_pureTensorFn]
      rw [hr1, hr2, h1, h2,
        tensorBilinear_pure Binf Bfin f₁ f₂
          ⟨finRight h φ₁.1, hF φ₁.1 φ₁.2 h⟩ ⟨finRight h φ₂.1, hF φ₂.1 φ₂.2 h⟩,
        tensorBilinear_pure Binf Bfin f₁ f₂ φ₁ φ₂, hB_fin h φ₁ φ₂]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

theorem tensorBilinear_rightReal {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hM : ArchModStable M₀) (hF : FinModStable Pf)
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (hB_real : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f₁ f₂ : M₀),
      Binf ⟨rTr k f₁.1, hM.1 f₁.1 f₁.2 k hk⟩ ⟨rTr k f₂.1, hM.1 f₂.1 f₂.2 k hk⟩ =
        Binf f₁ f₂)
    (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (x y : tensorSubmodule M₀ Pf) :
    tensorBilinear Binf Bfin
      ⟨rightReal k x.1, (tensorSubmodule_isStable hMsmooth hM hF).2.1 x.1 x.2 k hk⟩
      ⟨rightReal k y.1, (tensorSubmodule_isStable hMsmooth hM hF).2.1 y.1 y.2 k hk⟩ =
      tensorBilinear Binf Bfin x y := by
  let Rk : tensorSubmodule M₀ Pf →ₗ[ℂ] tensorSubmodule M₀ Pf :=
    { toFun := fun z => ⟨rightReal k z.1, (tensorSubmodule_isStable hMsmooth hM hF).2.1 z.1 z.2 k hk⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  suffices htp : ∀ t₁ t₂ : TensorProduct ℂ M₀ Pf,
      tensorBilinear Binf Bfin (Rk (tensorEquiv M₀ Pf t₁)) (Rk (tensorEquiv M₀ Pf t₂)) =
        tensorBilinear Binf Bfin (tensorEquiv M₀ Pf t₁) (tensorEquiv M₀ Pf t₂) by
    have hxy := htp ((tensorEquiv M₀ Pf).symm x) ((tensorEquiv M₀ Pf).symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hxy
    exact hxy
  intro t₁ t₂
  induction t₁ using TensorProduct.inductionOn with
  | tmul f₁ φ₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul f₂ φ₂ =>
      have h1 : tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁) =
          ⟨pureTensorFn f₁.1 φ₁.1, pureTensorFn_mem f₁.2 φ₁.2⟩ :=
        Subtype.ext (tensorEquiv_tmul M₀ Pf f₁ φ₁)
      have h2 : tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂) =
          ⟨pureTensorFn f₂.1 φ₂.1, pureTensorFn_mem f₂.2 φ₂.2⟩ :=
        Subtype.ext (tensorEquiv_tmul M₀ Pf f₂ φ₂)
      have hr1 : Rk (tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁)) =
          ⟨pureTensorFn (rTr k f₁.1) φ₁.1, pureTensorFn_mem (hM.1 f₁.1 f₁.2 k hk) φ₁.2⟩ := by
        apply Subtype.ext
        change rightReal k (tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁)).1 = _
        rw [tensorEquiv_tmul, rightReal_pureTensorFn]
      have hr2 : Rk (tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂)) =
          ⟨pureTensorFn (rTr k f₂.1) φ₂.1, pureTensorFn_mem (hM.1 f₂.1 f₂.2 k hk) φ₂.2⟩ := by
        apply Subtype.ext
        change rightReal k (tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂)).1 = _
        rw [tensorEquiv_tmul, rightReal_pureTensorFn]
      rw [hr1, hr2, h1, h2,
        tensorBilinear_pure Binf Bfin
          ⟨rTr k f₁.1, hM.1 f₁.1 f₁.2 k hk⟩ ⟨rTr k f₂.1, hM.1 f₂.1 f₂.2 k hk⟩ φ₁ φ₂,
        tensorBilinear_pure Binf Bfin f₁ f₂ φ₁ φ₂, hB_real k hk f₁ f₂]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]

theorem tensorBilinear_lieDeriv {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hM : ArchModStable M₀) (hF : FinModStable Pf)
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (hB_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f₁ f₂ : M₀),
      Binf ⟨Arch.R X f₁.1, hM.2 f₁.1 f₁.2 X⟩ f₂ +
        Binf f₁ ⟨Arch.R X f₂.1, hM.2 f₂.1 f₂.2 X⟩ = 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (x y : tensorSubmodule M₀ Pf) :
    tensorBilinear Binf Bfin
      ⟨lieDeriv X x.1, (tensorSubmodule_isStable hMsmooth hM hF).2.2 x.1 x.2 X⟩ y +
    tensorBilinear Binf Bfin x
      ⟨lieDeriv X y.1, (tensorSubmodule_isStable hMsmooth hM hF).2.2 y.1 y.2 X⟩ = 0 := by
  let DX : tensorSubmodule M₀ Pf →ₗ[ℂ] tensorSubmodule M₀ Pf :=
    { toFun := fun z => ⟨lieDeriv X z.1, (tensorSubmodule_isStable hMsmooth hM hF).2.2 z.1 z.2 X⟩
      map_add' := fun z₁ z₂ => Subtype.ext (lieDeriv_add
        (tensorSubmodule_realSmooth hMsmooth z₁.2).lieSmooth
        (tensorSubmodule_realSmooth hMsmooth z₂.2).lieSmooth)
      map_smul' := fun c z => Subtype.ext (lieDeriv_smul X c z.1) }
  suffices htp : ∀ t₁ t₂ : TensorProduct ℂ M₀ Pf,
      tensorBilinear Binf Bfin (DX (tensorEquiv M₀ Pf t₁)) (tensorEquiv M₀ Pf t₂) +
      tensorBilinear Binf Bfin (tensorEquiv M₀ Pf t₁) (DX (tensorEquiv M₀ Pf t₂)) = 0 by
    have hxy := htp ((tensorEquiv M₀ Pf).symm x) ((tensorEquiv M₀ Pf).symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hxy
    exact hxy
  intro t₁ t₂
  induction t₁ using TensorProduct.inductionOn with
  | tmul f₁ φ₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul f₂ φ₂ =>
      have h1 : tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁) =
          ⟨pureTensorFn f₁.1 φ₁.1, pureTensorFn_mem f₁.2 φ₁.2⟩ :=
        Subtype.ext (tensorEquiv_tmul M₀ Pf f₁ φ₁)
      have h2 : tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂) =
          ⟨pureTensorFn f₂.1 φ₂.1, pureTensorFn_mem f₂.2 φ₂.2⟩ :=
        Subtype.ext (tensorEquiv_tmul M₀ Pf f₂ φ₂)
      have hd1 : DX (tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁)) =
          ⟨pureTensorFn (Arch.R X f₁.1) φ₁.1, pureTensorFn_mem (hM.2 f₁.1 f₁.2 X) φ₁.2⟩ := by
        apply Subtype.ext
        change lieDeriv X (tensorEquiv M₀ Pf (f₁ ⊗ₜ[ℂ] φ₁)).1 = _
        rw [tensorEquiv_tmul, lieDeriv_pureTensorFn]
      have hd2 : DX (tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂)) =
          ⟨pureTensorFn (Arch.R X f₂.1) φ₂.1, pureTensorFn_mem (hM.2 f₂.1 f₂.2 X) φ₂.2⟩ := by
        apply Subtype.ext
        change lieDeriv X (tensorEquiv M₀ Pf (f₂ ⊗ₜ[ℂ] φ₂)).1 = _
        rw [tensorEquiv_tmul, lieDeriv_pureTensorFn]
      rw [hd1, hd2, h1, h2,
        tensorBilinear_pure Binf Bfin ⟨Arch.R X f₁.1, hM.2 f₁.1 f₁.2 X⟩ f₂ φ₁ φ₂,
        tensorBilinear_pure Binf Bfin f₁ ⟨Arch.R X f₂.1, hM.2 f₂.1 f₂.2 X⟩ φ₁ φ₂,
        ← add_mul, hB_lie X f₁ f₂, zero_mul]
    | add a b ha hb =>
      simp only [map_add]
      linear_combination ha + hb
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply]
    linear_combination ha + hb

theorem mkAdmissibleRep_genuineSelfDual
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    (hFsmooth : ∀ φ ∈ Pf, FinSmooth φ) (hFadm : FinAdmissible Pf)
    (hFstab : FinModStable Pf) (hFirr : FinIrred Pf)
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ) (Bfin : Pf →ₗ[ℂ] Pf →ₗ[ℂ] ℂ)
    (hBinf_nd : ∀ f : M₀, f ≠ 0 → ∃ f' : M₀, Binf f f' ≠ 0)
    (hBfin_nd : ∀ φ : Pf, φ ≠ 0 → ∃ φ' : Pf, Bfin φ φ' ≠ 0)
    (hBfin_fin : ∀ (h : GL (Fin n) FiniteAdeles) (φ₁ φ₂ : Pf),
      Bfin ⟨finRight h φ₁.1, hFstab φ₁.1 φ₁.2 h⟩ ⟨finRight h φ₂.1, hFstab φ₂.1 φ₂.2 h⟩ =
        Bfin φ₁ φ₂)
    (hBinf_real : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f₁ f₂ : M₀),
      Binf ⟨rTr k f₁.1, hMstab.1 f₁.1 f₁.2 k hk⟩ ⟨rTr k f₂.1, hMstab.1 f₂.1 f₂.2 k hk⟩ =
        Binf f₁ f₂)
    (hBinf_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f₁ f₂ : M₀),
      Binf ⟨Arch.R X f₁.1, hMstab.2 f₁.1 f₁.2 X⟩ f₂ +
        Binf f₁ ⟨Arch.R X f₂.1, hMstab.2 f₂.1 f₂.2 X⟩ = 0) :
    GenuineSelfDual (mkAdmissibleRep M₀ Pf hMsmooth hMkfin hMadm hMstab hMirr
      hFsmooth hFadm hFstab hFirr) := by
  refine genuineSelfDual_of_pairing
    (mkAdmissibleRep M₀ Pf hMsmooth hMkfin hMadm hMstab hMirr hFsmooth hFadm hFstab hFirr)
    (tensorBilinear Binf Bfin)
    (fun φ ψ hφ => by
      have h0 : (⟨φ.1, φ.2⟩ : tensorSubmodule M₀ Pf) = 0 :=
        Subtype.ext ((Submodule.mem_bot ℂ).mp hφ)
      change tensorBilinear Binf Bfin ⟨φ.1, φ.2⟩ ⟨ψ.1, ψ.2⟩ = 0
      rw [h0, map_zero, LinearMap.zero_apply])
    (fun φ ψ hψ => by
      have h0 : (⟨ψ.1, ψ.2⟩ : tensorSubmodule M₀ Pf) = 0 :=
        Subtype.ext ((Submodule.mem_bot ℂ).mp hψ)
      change tensorBilinear Binf Bfin ⟨φ.1, φ.2⟩ ⟨ψ.1, ψ.2⟩ = 0
      rw [h0, map_zero])
    (fun φ hφ => tensorBilinear_nondeg_left Binf Bfin hBinf_nd hBfin_nd φ
      (fun h0 => hφ (by rw [h0]; exact Submodule.zero_mem _)))
    (fun h φ ψ => tensorBilinear_rightFinite hMsmooth hMstab hFstab Binf Bfin hBfin_fin h φ ψ)
    (fun k hk φ ψ => tensorBilinear_rightReal hMsmooth hMstab hFstab Binf Bfin hBinf_real k hk φ ψ)
    (fun X φ ψ => tensorBilinear_lieDeriv hMsmooth hMstab hFstab Binf Bfin hBinf_lie X φ ψ)

end BilinearPairingAndSelfDual

section LiftInvariants

theorem foldr_lieDeriv_pureTensorFn :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (f : GL (Fin n) ℝ → ℂ)
      (φ : GL (Fin n) FiniteAdeles → ℂ),
      (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id (pureTensorFn f φ) =
        pureTensorFn (Arch.Rw w f) φ
  | [], _, _ => rfl
  | X :: w, f, φ => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply, Arch.Rw_cons]
    rw [foldr_lieDeriv_pureTensorFn w f φ, lieDeriv_pureTensorFn]

theorem casimir_pureTensorFn (k : ℕ) (f : GL (Fin n) ℝ → ℂ)
    (φ : GL (Fin n) FiniteAdeles → ℂ) :
    casimir k (pureTensorFn f φ) = pureTensorFn (Arch.casR k f) φ := by
  unfold casimir Arch.casR
  rw [pureTensorFn_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (List.ofFn fun r : Fin k => lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (Arch.casWord k i).map lieDeriv := by
    rw [Arch.casWord, List.map_ofFn]
    rfl
  rw [h1]
  exact foldr_lieDeriv_pureTensorFn (Arch.casWord k i) f φ

theorem foldr_lieDeriv_realSmooth :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) {Φ : AdelicGL n → ℂ},
      RealSmooth Φ → RealSmooth ((w.map lieDeriv).foldr (fun D acc => D ∘ acc) id Φ)
  | [], _, hΦ => hΦ
  | X :: w, _, hΦ => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    exact (foldr_lieDeriv_realSmooth w hΦ).lieDerivSmooth X

theorem foldr_lieDeriv_zero :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)),
      (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id (0 : AdelicGL n → ℂ) = 0
  | [] => rfl
  | X :: w => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply,
      foldr_lieDeriv_zero w, lieDeriv_zero]

theorem foldr_lieDeriv_add :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) {Φ Ψ : AdelicGL n → ℂ},
      RealSmooth Φ → RealSmooth Ψ →
      (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id (Φ + Ψ) =
        (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id Φ +
        (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id Ψ
  | [], _, _, _, _ => rfl
  | X :: w, Φ, Ψ, hΦ, hΨ => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    rw [foldr_lieDeriv_add w hΦ hΨ,
      lieDeriv_add (foldr_lieDeriv_realSmooth w hΦ).lieSmooth
        (foldr_lieDeriv_realSmooth w hΨ).lieSmooth]

theorem foldr_lieDeriv_smul :
    ∀ (w : List (Matrix (Fin n) (Fin n) ℝ)) (c : ℂ) (Φ : AdelicGL n → ℂ),
      (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id (c • Φ) =
        c • (w.map lieDeriv).foldr (fun D acc => D ∘ acc) id Φ
  | [], _, _ => rfl
  | X :: w, c, Φ => by
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    rw [foldr_lieDeriv_smul w c Φ, lieDeriv_smul]

theorem casimir_zero (k : ℕ) : casimir k (0 : AdelicGL n → ℂ) = 0 := by
  unfold casimir
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (List.ofFn fun r : Fin k => lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (Arch.casWord k i).map lieDeriv := by
    rw [Arch.casWord, List.map_ofFn]
    rfl
  rw [h1]
  exact foldr_lieDeriv_zero (Arch.casWord k i)

theorem casimir_add_of_realSmooth (k : ℕ) {Φ Ψ : AdelicGL n → ℂ}
    (hΦ : RealSmooth Φ) (hΨ : RealSmooth Ψ) :
    casimir k (Φ + Ψ) = casimir k Φ + casimir k Ψ := by
  unfold casimir
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (List.ofFn fun r : Fin k => lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (Arch.casWord k i).map lieDeriv := by
    rw [Arch.casWord, List.map_ofFn]
    rfl
  rw [h1]
  exact foldr_lieDeriv_add (Arch.casWord k i) hΦ hΨ

theorem casimir_smul (k : ℕ) (c : ℂ) (Φ : AdelicGL n → ℂ) :
    casimir k (c • Φ) = c • casimir k Φ := by
  unfold casimir
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (List.ofFn fun r : Fin k => lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))) =
      (Arch.casWord k i).map lieDeriv := by
    rw [Arch.casWord, List.map_ofFn]
    rfl
  rw [h1]
  exact foldr_lieDeriv_smul (Arch.casWord k i) c Φ

theorem tensorSubmodule_casimir_eigen {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (k : ℕ) (c : ℂ)
    (heig : ∀ f ∈ M₀, Arch.casR k f = c • f) :
    ∀ Φ ∈ tensorSubmodule M₀ Pf, casimir k Φ = c • Φ := by
  intro Φ hΦ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨f, hf, φ, _, rfl⟩
    rw [show (fun g : AdelicGL n => f g.1 * φ g.2) = pureTensorFn f φ from rfl,
      casimir_pureTensorFn, heig f hf, pureTensorFn_smul_left]
  · rw [casimir_zero, smul_zero]
  · intro x y hx hy ihx ihy
    rw [casimir_add_of_realSmooth k (tensorSubmodule_realSmooth hMsmooth hx)
      (tensorSubmodule_realSmooth hMsmooth hy), ihx, ihy, smul_add]
  · intro a x _ ihx
    rw [casimir_smul, ihx, smul_comm]

theorem tensorSubmodule_centralCharacter {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (ωinf : ℝˣ → ℂ) (ωfin : FiniteAdelesˣ → ℂ)
    (hM_cent : ∀ (z : ℝˣ) (x : GL (Fin n) ℝ),
      (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ) →
      ∀ f ∈ M₀, rTr x f = ωinf z • f)
    (hF_cent : ∀ (w : FiniteAdelesˣ) (y : GL (Fin n) FiniteAdeles),
      (y : Matrix (Fin n) (Fin n) FiniteAdeles) = Matrix.scalar _ (w : FiniteAdeles) →
      ∀ φ ∈ Pf, finRight y φ = ωfin w • φ)
    (z : ℝˣ) (w : FiniteAdelesˣ) (x : GL (Fin n) ℝ) (y : GL (Fin n) FiniteAdeles)
    (hx : (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ))
    (hy : (y : Matrix (Fin n) (Fin n) FiniteAdeles) = Matrix.scalar _ (w : FiniteAdeles)) :
    ∀ Φ ∈ tensorSubmodule M₀ Pf,
      (fun g : AdelicGL n => Φ (g.1 * x, g.2 * y)) = (ωinf z * ωfin w) • Φ := by
  intro Φ hΦ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨f, hf, φ, hφ, rfl⟩
    funext g
    have h1 := congrFun (hM_cent z x hx f hf) g.1
    have h2 := congrFun (hF_cent w y hy φ hφ) g.2
    simp only [rTr, finRight, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · funext g
    simp
  · intro a b _ _ iha ihb
    funext g
    have ha := congrFun iha g
    have hb := congrFun ihb g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb, mul_add]
  · intro c a _ iha
    funext g
    have ha := congrFun iha g
    simp only [Pi.smul_apply, smul_eq_mul] at ha ⊢
    rw [ha]
    ring

theorem mkAdmissibleRep_trivialCentralCharacter
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    (hFsmooth : ∀ φ ∈ Pf, FinSmooth φ) (hFadm : FinAdmissible Pf)
    (hFstab : FinModStable Pf) (hFirr : FinIrred Pf)
    (hM_cent : ∀ (z : ℝˣ) (x : GL (Fin n) ℝ),
      (x : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar _ (z : ℝ) →
      ∀ f ∈ M₀, rTr x f = f)
    (hF_cent : ∀ (w : FiniteAdelesˣ) (y : GL (Fin n) FiniteAdeles),
      (y : Matrix (Fin n) (Fin n) FiniteAdeles) = Matrix.scalar _ (w : FiniteAdeles) →
      ∀ φ ∈ Pf, finRight y φ = φ) :
    (mkAdmissibleRep M₀ Pf hMsmooth hMkfin hMadm hMstab hMirr
      hFsmooth hFadm hFstab hFirr).TrivialCentralCharacter := by
  intro z w x y hx hy Φ hΦ
  have h1 := tensorSubmodule_centralCharacter (fun _ => 1) (fun _ => 1)
    (fun z' x' hx' f hf => by simpa using hM_cent z' x' hx' f hf)
    (fun w' y' hy' φ hφ => by simpa using hF_cent w' y' hy' φ hφ)
    z w x y hx hy Φ hΦ
  simp only [mul_one, one_smul] at h1
  rw [h1, sub_self]
  exact Submodule.zero_mem _

def tensorFunctional {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (Λinf : M₀ →ₗ[ℂ] ℂ) (Λfin : Pf →ₗ[ℂ] ℂ) :
    tensorSubmodule M₀ Pf →ₗ[ℂ] ℂ :=
  (TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun φ => Λinf f * Λfin φ
          map_add' := fun φ₁ φ₂ => by rw [map_add, mul_add]
          map_smul' := fun c φ => by simp [map_smul]; ring }
      map_add' := fun f₁ f₂ => by
        ext φ
        simp [map_add, add_mul]
      map_smul' := fun c f => by
        ext φ
        simp [map_smul, mul_assoc] }).comp (tensorEquiv M₀ Pf).symm.toLinearMap

theorem tensorFunctional_pure {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (Λinf : M₀ →ₗ[ℂ] ℂ) (Λfin : Pf →ₗ[ℂ] ℂ) (f : M₀) (φ : Pf) :
    tensorFunctional Λinf Λfin ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ =
      Λinf f * Λfin φ := by
  unfold tensorFunctional
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorEquiv_symm_pureTensorFn]
  exact TensorProduct.lift.tmul f φ

theorem tensorFunctional_ne_zero {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    {Λinf : M₀ →ₗ[ℂ] ℂ} {Λfin : Pf →ₗ[ℂ] ℂ}
    (hinf : Λinf ≠ 0) (hf : Λfin ≠ 0) :
    tensorFunctional Λinf Λfin ≠ 0 := by
  have hexinf : ∃ f : M₀, Λinf f ≠ 0 := by
    by_contra h
    push Not at h
    exact hinf (LinearMap.ext h)
  have hexf : ∃ φ : Pf, Λfin φ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  obtain ⟨f, hfn⟩ := hexinf
  obtain ⟨φ, hφn⟩ := hexf
  intro h0
  have := LinearMap.congr_fun h0 ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩
  rw [tensorFunctional_pure, LinearMap.zero_apply] at this
  exact mul_ne_zero hfn hφn this

theorem exists_ne_zero_functional {X : Type*} {S : Submodule ℂ (X → ℂ)} (hS : S ≠ ⊥) :
    ∃ Λ : S →ₗ[ℂ] ℂ, Λ ≠ 0 := by
  obtain ⟨f, hfS, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hfne
  refine ⟨{ toFun := fun g => g.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
  intro h0
  exact hx (LinearMap.congr_fun h0 ⟨f, hfS⟩)

theorem tensorFunctional_fin_equiv {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hM : ArchModStable M₀) (hF : FinModStable Pf)
    (Λinf : M₀ →ₗ[ℂ] ℂ) (Λfin : Pf →ₗ[ℂ] ℂ)
    (u : GL (Fin n) FiniteAdeles) (c : ℂ)
    (hΛ : ∀ φ : Pf, Λfin ⟨finRight u φ.1, hF φ.1 φ.2 u⟩ = c * Λfin φ)
    (Φ : tensorSubmodule M₀ Pf) :
    tensorFunctional Λinf Λfin
      ⟨rightFinite u Φ.1, (tensorSubmodule_isStable hMsmooth hM hF).1 Φ.1 Φ.2 u⟩ =
      c * tensorFunctional Λinf Λfin Φ := by
  let Ru : tensorSubmodule M₀ Pf →ₗ[ℂ] tensorSubmodule M₀ Pf :=
    { toFun := fun z => ⟨rightFinite u z.1, (tensorSubmodule_isStable hMsmooth hM hF).1 z.1 z.2 u⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  suffices htp : ∀ t : TensorProduct ℂ M₀ Pf,
      tensorFunctional Λinf Λfin (Ru (tensorEquiv M₀ Pf t)) =
        c * tensorFunctional Λinf Λfin (tensorEquiv M₀ Pf t) by
    have hΦ := htp ((tensorEquiv M₀ Pf).symm Φ)
    rw [LinearEquiv.apply_symm_apply] at hΦ
    exact hΦ
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul f φ =>
    have h1 : tensorEquiv M₀ Pf (f ⊗ₜ[ℂ] φ) =
        ⟨pureTensorFn f.1 φ.1, pureTensorFn_mem f.2 φ.2⟩ :=
      Subtype.ext (tensorEquiv_tmul M₀ Pf f φ)
    have hr1 : Ru (tensorEquiv M₀ Pf (f ⊗ₜ[ℂ] φ)) =
        ⟨pureTensorFn f.1 (finRight u φ.1), pureTensorFn_mem f.2 (hF φ.1 φ.2 u)⟩ := by
      apply Subtype.ext
      change rightFinite u (tensorEquiv M₀ Pf (f ⊗ₜ[ℂ] φ)).1 = _
      rw [tensorEquiv_tmul, rightFinite_pureTensorFn]
    rw [hr1, h1, tensorFunctional_pure Λinf Λfin f ⟨finRight u φ.1, hF φ.1 φ.2 u⟩,
      tensorFunctional_pure Λinf Λfin f φ, hΛ φ]
    ring
  | add a b ha hb =>
    simp only [map_add, ha, hb, mul_add]

theorem lift_fin_whittaker_place {M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ)}
    {Pf : Submodule ℂ (GL (Fin n) FiniteAdeles → ℂ)}
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hM : ArchModStable M₀) (hF : FinModStable Pf)
    (hMne : M₀ ≠ ⊥) (v : Place)
    {W_v : Pf →ₗ[ℂ] ℂ} (hWne : W_v ≠ 0)
    (hW : ∀ u : GL (Fin n) ℚ_[pr v], u ∈ JPSS.unipSub ℚ_[pr v] n →
      ∀ φ : Pf, W_v ⟨finRight (iota v u) φ.1, hF φ.1 φ.2 (iota v u)⟩ =
        Local.stdChar (pr v) (Local.superSum u.val) * W_v φ) :
    ∃ W : tensorSubmodule M₀ Pf →ₗ[ℂ] ℂ,
      W ≠ 0 ∧ ∀ u : GL (Fin n) ℚ_[pr v], u ∈ JPSS.unipSub ℚ_[pr v] n →
        ∀ Φ : tensorSubmodule M₀ Pf,
          W ⟨rightFinite (iota v u) Φ.1,
            (tensorSubmodule_isStable hMsmooth hM hF).1 Φ.1 Φ.2 (iota v u)⟩ =
            Local.stdChar (pr v) (Local.superSum u.val) * W Φ := by
  obtain ⟨μ, hμ⟩ := exists_ne_zero_functional hMne
  exact ⟨tensorFunctional μ W_v, tensorFunctional_ne_zero hμ hWne,
    fun u hu Φ => tensorFunctional_fin_equiv hMsmooth hM hF μ W_v (iota v u) _ (hW u hu) Φ⟩

end LiftInvariants

section PiFinBridge

theorem PiFin_finModStable (α : ℕ → Fin n → ℂ) : FinModStable (PadicModel.PiFin α) :=
  fun _ hφ h => PadicModel.PiFin_Rf α h hφ

theorem PiFin_ne_bot {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    PadicModel.PiFin α ≠ ⊥ := by
  intro hbot
  have hmem : spherical α ∈ PadicModel.PiFin α := PadicModel.mem_PiFin_spherical α
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem 1
  rw [spherical_one hα.unitsAt] at h1
  exact one_ne_zero h1

theorem PiFin_finIrred {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    FinIrred (PadicModel.PiFin α) :=
  ⟨PiFin_ne_bot hα, fun _ hU hUle => PadicModel.PiFin_irreducible hα hUle (fun h _ hφ => hU _ hφ h)⟩

theorem PiFin_finSmooth {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    ∀ φ ∈ PadicModel.PiFin α, FinSmooth φ := by
  intro φ hφ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨h, rfl⟩
    refine ⟨(Kf n).comap (MulAut.conj h⁻¹).toMonoidHom,
      isOpen_Kf.preimage (show Continuous (fun x : FinG n => h⁻¹ * x * (h⁻¹)⁻¹) by fun_prop),
      fun u hu => ?_⟩
    change h⁻¹ * u * (h⁻¹)⁻¹ ∈ Kf n at hu
    rw [inv_inv] at hu
    funext g
    simp only [finRight]
    have hmul : g * u * h = g * h * (h⁻¹ * u * h) := by group
    rw [hmul, spherical_right hα.unitsAt _ hu]
  · exact ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
  · rintro x y _ _ ⟨U₁, hU₁, hx⟩ ⟨U₂, hU₂, hy⟩
    exact ⟨U₁ ⊓ U₂, hU₁.inter hU₂, fun u hu => by rw [finRight_add, hx u hu.1, hy u hu.2]⟩
  · rintro c x _ ⟨U, hU, hx⟩
    exact ⟨U, hU, fun u hu => by rw [finRight_smul, hx u hu]⟩

theorem PiFin_finAdmissible {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    FinAdmissible (PadicModel.PiFin α) := by
  intro U hUo
  obtain ⟨T, -, hT⟩ := Kf_classes hUo
  let ev : finFixedSub (PadicModel.PiFin α) U →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun φ t => φ.1 t.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    apply Subtype.ext
    funext g
    obtain ⟨b, hb, k, hk, rfl⟩ := finite_iw g
    obtain ⟨t, htT, htk⟩ := hT k hk
    have h1 := PadicModel.PiFin_left_upper hα φ.2.1 hb k
    have h2 : φ.1 k = φ.1 t := by
      have hfix := congrFun (φ.2.2 (t⁻¹ * k) htk) t
      simpa [finRight, mul_assoc] using hfix
    have h3 : φ.1 t = 0 := congrFun hφ ⟨t, htT⟩
    rw [h1, h2, h3, mul_zero]
    rfl
  exact Module.Finite.of_injective ev hinj

def PiFin_posHermitian {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    PosHermitian (PadicModel.PiFin α) where
  toFun := PadicModel.innerF hα
  add_left := PadicModel.innerF_add_left hα
  smul_left := PadicModel.innerF_smul_left hα
  conj_symm := PadicModel.innerF_conj_symm hα
  self_im := PadicModel.innerF_self_im hα
  self_re_nonneg := PadicModel.innerF_self_re_nonneg hα
  self_pos _ hφ := PadicModel.innerF_self_pos hα hφ

theorem PiFin_posHermitian_rightFinite {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (h : GL (Fin n) FiniteAdeles) (φ₁ φ₂ : PadicModel.PiFin α) :
    (PiFin_posHermitian hα).toFun
      ⟨finRight h φ₁.1, PiFin_finModStable α φ₁.1 φ₁.2 h⟩
      ⟨finRight h φ₂.1, PiFin_finModStable α φ₂.1 φ₂.2 h⟩ =
      (PiFin_posHermitian hα).toFun φ₁ φ₂ :=
  PadicModel.innerF_Rf hα h φ₁ φ₂

theorem PiFin_trivialCentralCharacter {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α)
    (hdet : ∀ p : ℕ, p.Prime → ∏ i : Fin n, α p i = 1)
    (w : FiniteAdelesˣ) (y : GL (Fin n) FiniteAdeles)
    (hy : (y : Matrix (Fin n) (Fin n) FiniteAdeles) = Matrix.scalar _ (w : FiniteAdeles)) :
    ∀ φ ∈ PadicModel.PiFin α, finRight y φ = φ := by
  intro φ hφ
  have ey : y = scGL w := Units.ext hy
  subst ey
  funext g
  simp only [finRight]
  rw [← scGL_comm, PadicModel.PiFin_left_upper hα hφ (sc_upper w) g,
    finite_scalar hdet w, one_mul]

def mkAdmissibleRepPiFin
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) :
    AdmissibleRepresentation n :=
  mkAdmissibleRep M₀ (PadicModel.PiFin α) hMsmooth hMkfin hMadm hMstab hMirr
    (PiFin_finSmooth hα) (PiFin_finAdmissible hα) (PiFin_finModStable α) (PiFin_finIrred hα)

theorem mkAdmissibleRepPiFin_satakeAt
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) (p : ℕ) :
    SatakeAt (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).V
      (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα).W p (α p) := by
  let π := mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα
  have hP : IrredPair π.V π.W :=
    ⟨π.stableV, π.stableW, π.proper, π.irreducible, fun _ hφ => repLieSmooth π hφ⟩
  obtain ⟨f₀, hf₀M, hf₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMirr.1
  have hv : sectionFn f₀ α ∈ π.V :=
    pureTensorFn_mem hf₀M (PadicModel.mem_PiFin_spherical α)
  have hw : sectionFn f₀ α ∉ π.W := by
    rw [show π.W = ⊥ from rfl, Submodule.mem_bot]
    exact pureTensorFn_ne_zero hf₀ne (by
      intro h0
      have h1 := congrFun h0 1
      rw [spherical_one hα.unitsAt] at h1
      exact one_ne_zero h1)
  exact satake_section hP hα.unitsAt hv hw p

theorem mkAdmissibleRepPiFin_genuineSelfDual
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMkfin : ∀ f ∈ M₀, ArchKFinite f)
    (hMadm : ArchAdmissible M₀) (hMstab : ArchModStable M₀) (hMirr : ArchIrred M₀)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalPaired α)
    (Binf : M₀ →ₗ[ℂ] M₀ →ₗ[ℂ] ℂ)
    (hBinf_nd : ∀ f : M₀, f ≠ 0 → ∃ f' : M₀, Binf f f' ≠ 0)
    (hBinf_real : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f₁ f₂ : M₀),
      Binf ⟨rTr k f₁.1, hMstab.1 f₁.1 f₁.2 k hk⟩ ⟨rTr k f₂.1, hMstab.1 f₂.1 f₂.2 k hk⟩ =
        Binf f₁ f₂)
    (hBinf_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (f₁ f₂ : M₀),
      Binf ⟨Arch.R X f₁.1, hMstab.2 f₁.1 f₁.2 X⟩ f₂ +
        Binf f₁ ⟨Arch.R X f₂.1, hMstab.2 f₂.1 f₂.2 X⟩ = 0) :
    GenuineSelfDual (mkAdmissibleRepPiFin M₀ hMsmooth hMkfin hMadm hMstab hMirr hα.unit) :=
  mkAdmissibleRep_genuineSelfDual M₀ (PadicModel.PiFin α) hMsmooth hMkfin hMadm hMstab hMirr
    (PiFin_finSmooth hα.unit) (PiFin_finAdmissible hα.unit) (PiFin_finModStable α)
    (PiFin_finIrred hα.unit) Binf (PadicModel.bilinearF hα)
    hBinf_nd
    (fun φ hφ => by
      by_contra hall
      push Not at hall
      exact hφ (PadicModel.bilinearF_nondeg_left hα hall))
    (fun h φ₁ φ₂ => PadicModel.bilinearF_Rf hα h φ₁ φ₂)
    hBinf_real hBinf_lie

theorem mkAdmissibleRepPiFin_exists_upper_whittaker_place
    (M₀ : Submodule ℂ (GL (Fin n) ℝ → ℂ))
    (hMsmooth : ∀ f ∈ M₀, Arch.Smooth f) (hMstab : ArchModStable M₀) (hMne : M₀ ≠ ⊥)
    {α : ℕ → Fin n → ℂ} (hα : PadicModel.GlobalUnit α) (v : Place) :
    ∃ W : tensorSubmodule M₀ (PadicModel.PiFin α) →ₗ[ℂ] ℂ,
      W ≠ 0 ∧ ∀ u : GL (Fin n) ℚ_[pr v], u ∈ JPSS.unipSub ℚ_[pr v] n →
        ∀ Φ : tensorSubmodule M₀ (PadicModel.PiFin α),
          W ⟨rightFinite (iota v u) Φ.1,
            (tensorSubmodule_isStable hMsmooth hMstab (PiFin_finModStable α)).1
              Φ.1 Φ.2 (iota v u)⟩ =
            Local.stdChar (pr v) (Local.superSum u.val) * W Φ := by
  obtain ⟨W_v, hWne, hW⟩ := PadicModel.exists_global_upper_whittaker_place hα v
  exact lift_fin_whittaker_place hMsmooth hMstab (PiFin_finModStable α) hMne v hWne hW

end PiFinBridge

end Selberg.Induction
