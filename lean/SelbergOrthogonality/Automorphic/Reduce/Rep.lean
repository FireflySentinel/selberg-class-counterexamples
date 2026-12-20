module

public import SelbergOrthogonality.Automorphic.Reduce.Kfin

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

theorem lieDeriv_subX {φ : Fn n} (hφ : RealSmooth φ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    lieDeriv (X - Y) φ = lieDeriv X φ - lieDeriv Y φ := by
  rw [sub_eq_add_neg, hφ.lieDeriv_addX, show -Y = (-1 : ℝ) • Y by simp, lieDeriv_smulX hφ]
  simp [sub_eq_add_neg]

def skw (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := single a b (1 : ℝ) - single b a 1

theorem skw_transpose (a b : Fin n) : (skw a b)ᵀ = -skw a b := by
  simp [skw, Matrix.transpose_sub, Matrix.transpose_single]

theorem lapl_eq_sq (f : Fn n) : lapl f = ∑ a : Fin n, ∑ b : Fin n,
    lieDeriv (single a b (1 : ℝ)) (lieDeriv (single a b (1 : ℝ)) f) := by
  unfold lapl
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_skw_sq {f : Fn n} (hf : RealSmooth f) :
    ∑ a : Fin n, ∑ b : Fin n, lieDeriv (skw a b) (lieDeriv (skw a b) f) =
      (2 : ℂ) • lapl f - (2 : ℂ) • casimir 2 f := by
  have e1 : ∀ a b : Fin n, lieDeriv (skw a b) (lieDeriv (skw a b) f) =
      lieDeriv (single a b (1 : ℝ)) (lieDeriv (single a b (1 : ℝ)) f) -
        lieDeriv (single a b (1 : ℝ)) (lieDeriv (single b a (1 : ℝ)) f) -
        lieDeriv (single b a (1 : ℝ)) (lieDeriv (single a b (1 : ℝ)) f) +
        lieDeriv (single b a (1 : ℝ)) (lieDeriv (single b a (1 : ℝ)) f) := by
    intro a b
    have h1 := hf.lieDerivSmooth (single a b (1 : ℝ))
    have h2 := hf.lieDerivSmooth (single b a (1 : ℝ))
    rw [skw, lieDeriv_subX hf, lieDeriv_sub h1.lieSmooth h2.lieSmooth, lieDeriv_subX h1,
      lieDeriv_subX h2]
    abel
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [lapl_eq_sq, casimir_two, two_smul, two_smul]
  have s1 : ∑ a : Fin n, ∑ b : Fin n,
      lieDeriv (single b a (1 : ℝ)) (lieDeriv (single b a (1 : ℝ)) f) =
        ∑ a : Fin n, ∑ b : Fin n, lieDeriv (single a b (1 : ℝ)) (lieDeriv (single a b (1 : ℝ)) f) :=
    Finset.sum_comm
  have s2 : ∑ a : Fin n, ∑ b : Fin n,
      lieDeriv (single b a (1 : ℝ)) (lieDeriv (single a b (1 : ℝ)) f) =
        ∑ a : Fin n, ∑ b : Fin n, lieDeriv (single a b (1 : ℝ)) (lieDeriv (single b a (1 : ℝ)) f) :=
    Finset.sum_comm
  rw [s1, s2]
  abel

theorem lapl_eq_casimir {f : Fn n} (hf : RealSmooth f) :
    lapl f = casimir 2 f + (1 / 2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
      lieDeriv (skw a b) (lieDeriv (skw a b) f) := by
  rw [sum_skw_sq hf, smul_sub, smul_smul, smul_smul]
  norm_num

theorem casimir_add {f g : Fn n} (hf : RealSmooth f) (hg : RealSmooth g) :
    casimir 2 (f + g) = casimir 2 f + casimir 2 g := by
  rw [casimir_two, casimir_two, casimir_two, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [lieDeriv_add hf.lieSmooth hg.lieSmooth,
    lieDeriv_add (hf.lieDerivSmooth _).lieSmooth (hg.lieDerivSmooth _).lieSmooth]

theorem casimir_smul (c : ℂ) (f : Fn n) : casimir 2 (c • f) = c • casimir 2 f := by
  rw [casimir_two, casimir_two, Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [lieDeriv_smul, lieDeriv_smul]

theorem casimir_mem {V : Submodule ℂ (Fn n)}
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V) :
    casimir 2 φ ∈ V := by
  rw [casimir_two]
  exact V.sum_mem fun a _ => V.sum_mem fun b _ => hL _ (hL _ hφ _) _

def zspan (φ : Fn n) : Submodule ℂ (Fn n) :=
  Submodule.span ℂ {ψ | ∃ j : ℕ, ψ = (casimir 2)^[j] φ}

def fspan (φ : Fn n) : Submodule ℂ (Fn n) :=
  Submodule.span ℂ {ψ | ∃ k : GL (Fin n) ℝ, IsOrthogonal k ∧ ∃ z ∈ zspan φ, ψ = rightReal k z}

section Rep

variable {V : Submodule ℂ (Fn n)}

theorem iter_mem (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n}
    (hφ : φ ∈ V) : ∀ j : ℕ, (casimir 2)^[j] φ ∈ V
  | 0 => hφ
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact casimir_mem hL (iter_mem hL hφ j)

theorem zspan_le (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n}
    (hφ : φ ∈ V) : zspan φ ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro ψ ⟨j, rfl⟩
  exact iter_mem hL hφ j

theorem zspan_fd (hn : 2 ≤ n) {φ : Fn n} (hφ : IsAutomorphicForm φ) :
    FiniteDimensional ℂ (zspan φ) := by
  obtain ⟨Wz, hWfd, hφW, hWs⟩ := hφ.zFinite
  have hit : ∀ j : ℕ, (casimir 2)^[j] φ ∈ Wz := by
    intro j
    induction j with
    | zero => exact hφW
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hWs 2 (by norm_num) hn _ ih
  have hle : zspan φ ≤ Wz := by
    refine Submodule.span_le.mpr ?_
    rintro ψ ⟨j, rfl⟩
    exact hit j
  exact Submodule.finiteDimensional_of_le hle

theorem casimir_zspan (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V)
    {ψ : Fn n} (hψ : ψ ∈ zspan φ) : casimir 2 ψ ∈ zspan φ := by
  have hZV := zspan_le hL hφ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [← Function.iterate_succ_apply' (casimir 2)]
    exact Submodule.subset_span ⟨j + 1, rfl⟩
  | zero =>
    have := casimir_smul (n := n) 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]
    exact (zspan φ).zero_mem
  | add x y hx' hy' hx hy =>
    rw [casimir_add (hA _ (hZV hx')).realSmooth (hA _ (hZV hy')).realSmooth]
    exact (zspan φ).add_mem hx hy
  | smul c x _ hx =>
    rw [casimir_smul]
    exact (zspan φ).smul_mem c hx

theorem fspan_le (hK : ∀ φ ∈ V, ∀ k : GL (Fin n) ℝ, IsOrthogonal k → rightReal k φ ∈ V)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V) :
    fspan φ ≤ V := by
  refine Submodule.span_le.mpr ?_
  rintro ψ ⟨k, hk, z, hz, rfl⟩
  exact hK _ (zspan_le hL hφ hz) k hk

theorem rightReal_smul (k : GL (Fin n) ℝ) (c : ℂ) (f : Fn n) :
    rightReal k (c • f) = c • rightReal k f := rfl

theorem fspan_fd (hn : 2 ≤ n) (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V) :
    FiniteDimensional ℂ (fspan φ) := by
  have hZV := zspan_le hL hφ
  have := zspan_fd hn (hA φ hφ)
  let bZ := Module.finBasis ℂ (zspan φ)
  have : ∀ i, FiniteDimensional ℂ (kspan (bZ i : Fn n)) := fun i => (hA _ (hZV (bZ i).2)).kFinite
  have hle : fspan φ ≤ ⨆ i, kspan (bZ i : Fn n) := by
    refine Submodule.span_le.mpr ?_
    rintro ψ ⟨k, hk, z, hz, rfl⟩
    have hz' : z = ∑ i, bZ.repr ⟨z, hz⟩ i • (bZ i : Fn n) := by
      have := congrArg Subtype.val (bZ.sum_repr ⟨z, hz⟩)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    rw [hz', rightReal_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [rightReal_smul]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨k, hk, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

theorem rightReal_fspan {φ : Fn n} {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) {ψ : Fn n}
    (hψ : ψ ∈ fspan φ) : rightReal k ψ ∈ fspan φ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k₀, hk₀, z, hz, rfl⟩ := hx
    rw [rightReal_rightReal]
    exact Submodule.subset_span ⟨k * k₀, isOrthogonal_mul hk₀ hk, z, hz, rfl⟩
  | zero => exact (fspan φ).zero_mem
  | add x y _ _ hx hy => exact (fspan φ).add_mem hx hy
  | smul a x _ hx => exact (fspan φ).smul_mem a hx

theorem casimir_fspan (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hK : ∀ φ ∈ V, ∀ k : GL (Fin n) ℝ, IsOrthogonal k → rightReal k φ ∈ V)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V)
    {ψ : Fn n} (hψ : ψ ∈ fspan φ) : casimir 2 ψ ∈ fspan φ := by
  have hFV := fspan_le hK hL hφ
  have hZV := zspan_le hL hφ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, z, hz, rfl⟩ := hx
    rw [← rightReal_casimir_two (hA _ (hZV hz)).realSmooth]
    exact Submodule.subset_span ⟨k, hk, _, casimir_zspan hA hL hφ hz, rfl⟩
  | zero =>
    have := casimir_smul (n := n) 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]
    exact (fspan φ).zero_mem
  | add x y hx' hy' hx hy =>
    rw [casimir_add (hA _ (hFV hx')).realSmooth (hA _ (hFV hy')).realSmooth]
    exact (fspan φ).add_mem hx hy
  | smul c x _ hx =>
    rw [casimir_smul]
    exact (fspan φ).smul_mem c hx

theorem lapl_fspan (hn : 2 ≤ n) (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hK : ∀ φ ∈ V, ∀ k : GL (Fin n) ℝ, IsOrthogonal k → rightReal k φ ∈ V)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {φ : Fn n} (hφ : φ ∈ V)
    {ψ : Fn n} (hψ : ψ ∈ fspan φ) : lapl ψ ∈ fspan φ := by
  have hFV := fspan_le hK hL hφ
  have := fspan_fd hn hA hL hφ
  have hsm : ∀ χ ∈ fspan φ, RealSmooth χ := fun χ hχ => (hA _ (hFV hχ)).realSmooth
  have hskw : ∀ a b : Fin n, ∀ χ ∈ fspan φ, lieDeriv (skw a b) χ ∈ fspan φ := by
    intro a b χ hχ
    exact lieDeriv_mem_of_fd (fun ψ' hψ' t => rightReal_fspan (isOrthogonal_expGL (skw_transpose a b) t) hψ')
      hχ (hsm χ hχ).lieSmooth
  rw [lapl_eq_casimir (hsm ψ hψ)]
  refine (fspan φ).add_mem (casimir_fspan hA hK hL hφ hψ) ((fspan φ).smul_mem _ ?_)
  exact (fspan φ).sum_mem fun a _ => (fspan φ).sum_mem fun b _ => hskw a b _ (hskw a b _ hψ)

theorem mem_fspan {φ : Fn n} : φ ∈ fspan φ :=
  Submodule.subset_span ⟨1, by simp [IsOrthogonal], φ, Submodule.subset_span ⟨0, rfl⟩, by
    funext g
    simp [rightReal]⟩

end Rep

end Selberg.Automorphic.Reduce
