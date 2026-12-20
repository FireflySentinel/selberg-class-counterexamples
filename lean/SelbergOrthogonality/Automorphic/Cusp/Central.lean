module

public import SelbergOrthogonality.Automorphic.Cusp.Reduction
public import SelbergOrthogonality.Automorphic.Reduce.Strong
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

open Filter Topology

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem LieSmooth.smul {φ : Fn n} (hφ : LieSmooth φ) (c : ℂ) : LieSmooth (c • φ) :=
  fun X g => (hφ X g).const_mul c

theorem rightReal_sub_smul (k : GL (Fin n) ℝ) (φ ψ : Fn n) (c : ℂ) :
    rightReal k φ - c • rightReal k ψ = rightReal k (φ - c • ψ) := by
  funext g; rfl

theorem IrredPair.scalar_of_eigen {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    {T : Fn n →ₗ[ℂ] Fn n} (hT : Intertwines T Z) (hTZ : ∀ φ ∈ Z, T φ ∈ Z)
    (hTY : ∀ φ ∈ Y, T φ ∈ Y) {ψ : Fn n} {μ : ℂ} (hψZ : ψ ∈ Z) (hψY : ψ ∉ Y)
    (hψ : T ψ - μ • ψ ∈ Y) : ∀ φ ∈ Z, T φ - μ • φ ∈ Y := by
  have hYZ := hP.lt.le
  let U : Submodule ℂ (Fn n) := Z ⊓ Y.comap (T - μ • LinearMap.id)
  have hmem : ∀ φ, φ ∈ U ↔ φ ∈ Z ∧ T φ - μ • φ ∈ Y := fun φ => Iff.rfl
  have hYU : Y ≤ U := fun y hy =>
    (hmem y).mpr ⟨hYZ hy, Y.sub_mem (hTY y hy) (Y.smul_mem μ hy)⟩
  have hU : IsStable U := by
    refine ⟨fun φ hφ h => ?_, fun φ hφ k hk => ?_, fun φ hφ X => ?_⟩
    · rw [hmem] at hφ ⊢
      refine ⟨hP.stableZ.1 φ hφ.1 h, ?_⟩
      rw [hT.fin φ hφ.1 h, ← rightFinite_smul, ← rightFinite_sub]
      exact hP.stableY.1 _ hφ.2 h
    · rw [hmem] at hφ ⊢
      refine ⟨hP.stableZ.2.1 φ hφ.1 k hk, ?_⟩
      rw [hT.real φ hφ.1 k hk, rightReal_sub_smul]
      exact hP.stableY.2.1 _ hφ.2 k hk
    · rw [hmem] at hφ ⊢
      refine ⟨hP.stableZ.2.2 φ hφ.1 X, ?_⟩
      rw [hT.lie φ hφ.1 X, ← lieDeriv_smul,
        ← lieDeriv_sub (hP.smooth _ (hTZ φ hφ.1)) ((hP.smooth φ hφ.1).smul μ)]
      exact hP.stableY.2.2 _ hφ.2 X
  rcases hP.irred U hU hYU inf_le_left with h | h
  · exact absurd (h ▸ (hmem ψ).mpr ⟨hψZ, hψ⟩) hψY
  · intro φ hφ
    exact ((hmem φ).mp (h ▸ hφ)).2

theorem exists_eigen_mod {F Y : Submodule ℂ (Fn n)} [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] F)
    (hTY : ∀ x : F, (x : Fn n) ∈ Y → (T x : Fn n) ∈ Y) (hFY : ¬ F ≤ Y) :
    ∃ ψ : F, (ψ : Fn n) ∉ Y ∧ ∃ μ : ℂ, (T ψ : Fn n) - μ • (ψ : Fn n) ∈ Y := by
  let G : Submodule ℂ F := Y.comap F.subtype
  have hG : G ≠ ⊤ := by
    intro h
    apply hFY
    intro x hx
    have : (⟨x, hx⟩ : F) ∈ G := h ▸ Submodule.mem_top
    exact this
  have : Nontrivial (F ⧸ G) := (Submodule.Quotient.nontrivial_iff).mpr hG
  let T' : Module.End ℂ (F ⧸ G) := G.mapQ G T (fun x hx => hTY x hx)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T'
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective G v
  refine ⟨ψ, fun h => hv.2 ((Submodule.Quotient.mk_eq_zero G).mpr h), μ, ?_⟩
  have e : (Submodule.Quotient.mk (T ψ) : F ⧸ G) = μ • Submodule.Quotient.mk ψ := hv.apply_eq_smul
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at e
  exact e

theorem isCompact_Kf : IsCompact (Reduce.Kf n : Set (GL (Fin n) FiniteAdeles)) := by
  let S : Set (Matrix (Fin n) (Fin n) FiniteAdeles) := {A | ∀ i j, A i j ∈ Reduce.intAdeles}
  have hS : IsCompact S := by
    have : S = Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => (Reduce.intAdeles : Set FiniteAdeles) := by
      ext A
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => Reduce.isCompact_intAdeles
  let C : Set (Matrix (Fin n) (Fin n) FiniteAdeles × (Matrix (Fin n) (Fin n) FiniteAdeles)ᵐᵒᵖ) :=
    (S ×ˢ (MulOpposite.op '' S)) ∩ {p | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1}
  have hC : IsCompact C := by
    refine (hS.prod (hS.image MulOpposite.continuous_op)).inter_right ?_
    refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · exact continuous_fst.matrix_mul (MulOpposite.continuous_unop.comp continuous_snd)
    · exact (MulOpposite.continuous_unop.comp continuous_snd).matrix_mul continuous_fst
  rw [Units.isInducing_embedProduct.isCompact_iff]
  convert hC using 1
  ext ⟨A, B⟩
  constructor
  · rintro ⟨g, hg, hgAB⟩
    simp only [Units.embedProduct_apply, Prod.mk.injEq] at hgAB
    obtain ⟨rfl, rfl⟩ := hgAB
    have hg' := Reduce.mem_Kf_iff.mp hg
    refine ⟨⟨fun i j => (hg' i j).1, ⟨((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles),
      fun i j => (hg' i j).2, rfl⟩⟩, ?_, ?_⟩
    · exact g.val_inv
    · exact g.inv_val
  · rintro ⟨⟨hA, ⟨B', hB', hBB'⟩⟩, h1, h2⟩
    refine ⟨⟨A, B.unop, h1, h2⟩, ?_, rfl⟩
    show _ ∈ Reduce.Kf n
    rw [Reduce.mem_Kf_iff]
    intro i j
    refine ⟨hA i j, ?_⟩
    show B.unop i j ∈ Reduce.intAdeles
    have e : B.unop = B' := by rw [← MulOpposite.unop_op B']; exact congrArg MulOpposite.unop hBB'.symm
    rw [e]
    exact hB' i j

theorem exists_pow_mem {z : GL (Fin n) FiniteAdeles} (hz : z ∈ Reduce.Kf n)
    {U : Subgroup (GL (Fin n) FiniteAdeles)} (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) :
    ∃ N : ℕ, 0 < N ∧ z ^ N ∈ U := by
  have : CompactSpace (Reduce.Kf n) := isCompact_iff_compactSpace.mp isCompact_Kf
  let x : Reduce.Kf n := ⟨z, hz⟩
  have hU' : (Subtype.val ⁻¹' (U : Set (GL (Fin n) FiniteAdeles)) : Set (Reduce.Kf n)) ∈
      𝓝 (1 : Reduce.Kf n) :=
    (hU.preimage continuous_subtype_val).mem_nhds U.one_mem
  have hfreq := (mapClusterPt_one_atTop_pow x).frequently hU'
  obtain ⟨N, hN, hN1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  exact ⟨N, hN1, by simpa [x] using hN⟩

end Selberg.Automorphic.Cusp
