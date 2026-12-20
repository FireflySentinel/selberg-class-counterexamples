module

public import SelbergOrthogonality.Automorphic.HC.Real

@[expose] public section

noncomputable section

open Finset Filter
open scoped ContDiff Topology

namespace Selberg.Automorphic.HC

open Selberg Selberg.Automorphic.Cusp

variable {n : ℕ}

def BlkM (a : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, ((i : ℕ) < a ↔ ¬ (j : ℕ) < a) → M i j = 0

def BlkDiag (a : ℕ) (g : GL (Fin n) ℝ) : Prop := BlkM a (g : Matrix (Fin n) (Fin n) ℝ)

def Pm (n a : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => if (i : ℕ) < a then 1 else 0

theorem blkM_iff {a : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} : BlkM a M ↔ M * Pm n a = Pm n a * M := by
  constructor
  · intro h
    ext i j
    simp only [Pm, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : (i : ℕ) < a <;> by_cases hj : (j : ℕ) < a
    · simp [hi, hj]
    · simp [hi, hj, h i j (by simp [hi, hj])]
    · simp [hi, hj, h i j (by simp [hi, hj])]
    · simp [hi, hj]
  · intro h i j hij
    have := congrFun (congrFun h i) j
    simp only [Pm, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    by_cases hi : (i : ℕ) < a <;> by_cases hj : (j : ℕ) < a <;> simp_all

theorem BlkM.mul {a : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : BlkM a A) (hB : BlkM a B) :
    BlkM a (A * B) := by
  rw [blkM_iff] at *
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

theorem blkDiag_inv {a : ℕ} {g : GL (Fin n) ℝ} (h : BlkDiag a g) : BlkDiag a g⁻¹ := by
  unfold BlkDiag at *
  rw [blkM_iff] at *
  have e1 : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * g = 1 := Units.inv_mul g
  have e2 : (g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Units.mul_inv g
  calc ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Pm n a
      = ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Pm n a *
        ((g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [e2, Matrix.mul_one]
    _ = ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (Pm n a * g) *
        ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by simp only [Matrix.mul_assoc]
    _ = ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * g * Pm n a *
        ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = Pm n a * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by rw [e1, Matrix.one_mul]

theorem blkM_single {a : ℕ} {i j : Fin n} (h : (i : ℕ) < a ↔ (j : ℕ) < a) :
    BlkM a (Matrix.single i j (1 : ℝ)) := by
  intro k l hkl
  simp only [Matrix.single, Matrix.of_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'
    tauto
  · rfl

def Jvec (a : ℕ) : Submodule ℂ (SS n a) where
  carrier := {ψ | ∀ g : AdelicGL n, BlkDiag a g.1 → (ψ : Fn n) g = 0}
  add_mem' {ψ χ} hψ hχ g hg := by
    simp only [Submodule.coe_add, Pi.add_apply, hψ g hg, hχ g hg, add_zero]
  zero_mem' g _ := rfl
  smul_mem' c ψ hψ g hg := by
    simp only [Submodule.coe_smul, Pi.smul_apply, hψ g hg, smul_zero]

def JP (a : ℕ) : Submodule ℚ (Module.End ℂ (SS n a)) where
  carrier := {T | ∀ ψ, T ψ ∈ Jvec a}
  add_mem' {_ _} hS hT ψ := (Jvec a).add_mem (hS ψ) (hT ψ)
  zero_mem' _ := (Jvec a).zero_mem
  smul_mem' c _ hT ψ := (Jvec a).smul_of_tower_mem c (hT ψ)

def JPg (a : ℕ) : AddSubgroup (Module.End ℂ (SS n a)) where
  carrier := {T | ∀ ψ, T ψ ∈ Jvec a}
  add_mem' {_ _} hS hT ψ := (Jvec a).add_mem (hS ψ) (hT ψ)
  zero_mem' _ := (Jvec a).zero_mem
  neg_mem' {_} hT ψ := (Jvec a).neg_mem (hT ψ)

theorem mem_JPg {a : ℕ} {T : Module.End ℂ (SS n a)} : T ∈ JPg a ↔ T ∈ JP a := Iff.rfl

theorem fderiv_line_zero {F : Mat n → ℂ} {p v : Mat n} (hF : DifferentiableAt ℝ F p)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), F (p + s • v) = F p) : fderiv ℝ F p v = 0 := by
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF' : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  have h1 := hF'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun s : ℝ => F (p + s • v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (F p)).congr_of_eventuallyEq h
  exact h1.unique h2

theorem diff_realFun {φ : Fn n} (hφ : RealSmooth φ) (g : AdelicGL n) :
    DifferentiableAt ℝ (realFun φ g.2) (toPi (g.1 : Matrix (Fin n) (Fin n) ℝ)) :=
  ((realSmooth_iff.mp hφ g.2).differentiableOn (by simp)).differentiableAt
    (isOpen_unitSet.mem_nhds (toPi_mem g.1))

theorem lieDeriv_n_zero {a : ℕ} {ψ : Fn n} (hψ : ψ ∈ SS n a) {i j : Fin n} (hi : (i : ℕ) < a)
    (hj : ¬ (j : ℕ) < a) {g : AdelicGL n} (hg : BlkDiag a g.1) :
    lieDeriv (Matrix.single i j (1 : ℝ)) ψ g = 0 := by
  rw [hψ.1.lieDeriv_eq]
  set G : Matrix (Fin n) (Fin n) ℝ := (g.1 : Matrix (Fin n) (Fin n) ℝ) with hG
  set Gi : Matrix (Fin n) (Fin n) ℝ := ((g.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) with hGi
  set E : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j (1 : ℝ) with hE
  set N : Matrix (Fin n) (Fin n) ℝ := G * E * Gi with hN
  have hGiB : BlkM a Gi := blkDiag_inv hg
  have hGE : ∀ k m, (G * E) k m = if m = j then G k i else 0 := by
    intro k m
    by_cases h : m = j
    · subst h; rw [hE, Matrix.mul_single_apply_same]; simp
    · rw [hE]; simp [h]
  have hNkl : ∀ k l, N k l = G k i * Gi j l := by
    intro k l
    rw [hN, Matrix.mul_apply]
    simp [hGE]
  have hNz : ∀ k l, ¬ InBlk a k l → N k l = 0 := by
    intro k l hkl
    rw [hNkl]
    unfold InBlk at hkl
    by_cases hk : (k : ℕ) < a
    · have hl : (l : ℕ) < a := by omega
      rw [hGiB j l (by simp [hj, hl]), mul_zero]
    · rw [show G k i = 0 from hg k i (by simp [hk, hi]), zero_mul]
  set y0 : Idx n → ℝ := fun kl => N kl.1 kl.2
  refine fderiv_line_zero (diff_realFun hψ.1 g) (Eventually.of_forall fun s => ?_)
  have hnil : nilp a (s • y0) = s • N := by
    ext k l
    simp only [nilp, Pi.smul_apply, Matrix.smul_apply]
    split_ifs with h
    · rfl
    · rw [hNz k l h, smul_zero]
  have hNG : N * G = G * E := by
    rw [hN, Matrix.mul_assoc, hGi, hG, Units.inv_mul, Matrix.mul_one]
  have hm : toPi G + s • toPi (G * E) =
      toPi ((unip a (s • y0) * g.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Units.val_mul, unip_coe, unipMat, hnil, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hNG]
    ext k l
    simp [toPi, hG]
  rw [hm, realFun_toPi, hψ.2, ← realFun_toPi ψ g.2 g.1]

theorem lieDeriv_m_zero {a : ℕ} {ψ : SS n a} (hψ : ψ ∈ Jvec a) {i j : Fin n}
    (hij : (i : ℕ) < a ↔ (j : ℕ) < a) {g : AdelicGL n} (hg : BlkDiag a g.1) :
    lieDeriv (Matrix.single i j (1 : ℝ)) ψ g = 0 := by
  rw [ψ.2.1.lieDeriv_eq]
  set G : Matrix (Fin n) (Fin n) ℝ := (g.1 : Matrix (Fin n) (Fin n) ℝ) with hG
  set E : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j (1 : ℝ) with hE
  have hp : toPi G ∈ unitSet n := toPi_mem g.1
  have hc : ContinuousAt (fun s : ℝ => toPi G + s • toPi (G * E)) 0 := by fun_prop
  have hev := hc.eventually_mem (by simpa using isOpen_unitSet.mem_nhds hp)
  have h0 : realFun (ψ : Fn n) g.2 (toPi G) = 0 := by
    rw [hG, realFun_toPi]
    exact hψ g hg
  refine fderiv_line_zero (diff_realFun ψ.2.1 g) (hev.mono fun s hs => ?_)
  rw [h0]
  have hs' : IsUnit (Matrix.of (toPi G + s • toPi (G * E))) := hs
  unfold realFun
  rw [dite_eq_left hs']
  apply hψ (hs'.unit, g.2)
  show BlkM a ((hs'.unit : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  rw [IsUnit.unit_spec]
  intro k l hkl
  have h1 : G k l = 0 := hg k l hkl
  have h2 : (G * E) k l = 0 := BlkM.mul hg (blkM_single hij) k l hkl
  simp [toPi, h1, h2]

def Lblk (n a : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < a

theorem mem_Lblk {a : ℕ} {i : Fin n} : i ∈ Lblk n a ↔ (i : ℕ) < a := by simp [Lblk]

theorem parJ_Dop (a : ℕ) : ParJ (Dop (n := n) a) (Lblk n a) (JPg a) where
  n_left i hi j hj x ψ g hg := by
    rw [mem_Lblk] at hi hj
    exact lieDeriv_n_zero (x ψ).2 hi hj hg
  right x hx y ψ := hx (y ψ)
  m_left i j hij x hx ψ g hg := by
    rw [mem_Lblk, mem_Lblk] at hij
    exact lieDeriv_m_zero (hx ψ) hij hg

end Selberg.Automorphic.HC
