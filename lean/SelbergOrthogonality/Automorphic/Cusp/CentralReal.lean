module

public import SelbergOrthogonality.Automorphic.Cusp.Central
public import SelbergOrthogonality.Automorphic.Cusp.ODE

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem RealSmooth.lieDeriv_addX {φ : Fn n} (hφ : RealSmooth φ) (X X' : Matrix (Fin n) (Fin n) ℝ) :
    Selberg.lieDeriv (X + X') φ = Selberg.lieDeriv X φ + Selberg.lieDeriv X' φ := by
  funext g
  rw [Pi.add_apply, hφ.lieDeriv_eq, hφ.lieDeriv_eq, hφ.lieDeriv_eq, ← map_add]
  congr 1
  funext i j
  simp [toPi, Matrix.mul_add]

theorem lieDeriv_zeroX (φ : Fn n) : Selberg.lieDeriv 0 φ = 0 := by
  funext g
  simp [Selberg.lieDeriv, expGL_zero]

theorem RealSmooth.lieDeriv_sumX {φ : Fn n} (hφ : RealSmooth φ) {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin n) (Fin n) ℝ) :
    Selberg.lieDeriv (∑ i ∈ s, X i) φ = ∑ i ∈ s, Selberg.lieDeriv (X i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lieDeriv_zeroX]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hφ.lieDeriv_addX, ih]

theorem sum_single_diag : ∑ j : Fin n, Matrix.single j j (1 : ℝ) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.single_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

theorem RealSmooth.casimir_one {φ : Fn n} (hφ : RealSmooth φ) :
    casimir 1 φ = Selberg.lieDeriv 1 φ := by
  unfold casimir
  have e : ∀ i : Fin 1 → Fin n,
      (List.ofFn fun r : Fin 1 => Selberg.lieDeriv (Matrix.single (i r) (i (finRotate 1 r)) (1 : ℝ))).foldr
        (fun D acc => D ∘ acc) id φ = Selberg.lieDeriv (Matrix.single (i 0) (i 0) (1 : ℝ)) φ := by
    intro i
    simp [List.ofFn_succ, finRotate_one]
  simp_rw [e]
  rw [← sum_single_diag, hφ.lieDeriv_sumX]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun i => rfl

theorem IrredPair.exists_real_eigen {Z Y : Submodule ℂ (Fn n)} (hP : IrredPair Z Y)
    (hZ : ∀ φ ∈ Z, IsAutomorphicForm φ) (hn : 1 ≤ n) :
    ∃ μ : ℂ, ∃ ψ ∈ Z, ψ ∉ Y ∧ ∀ t : ℝ,
      rightReal (expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ))) ψ - Complex.exp (μ * t) • ψ ∈ Y := by
  classical
  obtain ⟨φ₀, hφ₀Z, hφ₀Y⟩ := IsConcreteLE.exists_of_lt hP.lt
  obtain ⟨W₀, hW₀fin, hφ₀W, hW₀⟩ := (hZ φ₀ hφ₀Z).zFinite
  let F : Submodule ℂ (Fn n) := W₀ ⊓ Z
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_inf_left W₀ Z
  have hFD : ∀ ψ ∈ F, Selberg.lieDeriv 1 ψ ∈ F := fun ψ hψ =>
    ⟨by rw [← (hZ ψ hψ.2).realSmooth.casimir_one]; exact hW₀ 1 le_rfl hn ψ hψ.1,
      hP.stableZ.2.2 ψ hψ.2 1⟩
  let D : Module.End ℂ F :=
    { toFun := fun ψ => ⟨Selberg.lieDeriv 1 ψ, hFD ψ ψ.2⟩
      map_add' := fun a b => Subtype.ext (lieDeriv_add (hP.smooth _ a.2.2) (hP.smooth _ b.2.2))
      map_smul' := fun c a => Subtype.ext (lieDeriv_smul 1 c (a : Fn n)) }
  have hDv : ∀ v : F, (D v : Fn n) = Selberg.lieDeriv 1 (v : Fn n) := fun v => rfl
  have hFY : ¬ F ≤ Y := fun h => hφ₀Y (h ⟨hφ₀W, hφ₀Z⟩)
  have hμ : ∃ μ : ℂ, ∃ x ∈ D.maxGenEigenspace μ, (x : Fn n) ∉ Y := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hle : (⨆ μ, D.maxGenEigenspace μ) ≤ Y.comap F.subtype :=
      iSup_le fun μ x hx => hcon μ x hx
    rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
    exact hFY fun x hx => hle (Submodule.mem_top (x := (⟨x, hx⟩ : F)))
  obtain ⟨μ, ψ₁, hψ₁, hψ₁Y⟩ := hμ
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace D μ ψ₁).mp hψ₁
  set N : Module.End ℂ F := D - μ • 1 with hN
  have hNv : ∀ v : F, (N v : Fn n) = Selberg.lieDeriv 1 (v : Fn n) - μ • (v : Fn n) := fun v => rfl
  have hex : ∃ i, ((N ^ i) ψ₁ : Fn n) ∈ Y := ⟨k, by rw [hk]; exact Y.zero_mem⟩
  have hi₀ : 0 < Nat.find hex := by
    refine Nat.pos_of_ne_zero fun h => hψ₁Y ?_
    have := Nat.find_spec hex
    rw [h, pow_zero] at this
    exact this
  set ψ : F := (N ^ (Nat.find hex - 1)) ψ₁ with hψdef
  have hψY : (ψ : Fn n) ∉ Y := Nat.find_min hex (Nat.sub_lt hi₀ one_pos)
  have hNψ : ((N ^ 1) ψ : Fn n) ∈ Y := by
    have h1 : (N ^ 1) ψ = (N ^ Nat.find hex) ψ₁ := by
      rw [hψdef, ← Module.End.mul_apply, ← pow_add]
      congr 2
      omega
    rw [h1]
    exact Nat.find_spec hex
  have hNk : (N ^ k) ψ = 0 := by
    rw [hψdef, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hk,
      map_zero]
  have hNY : ∀ x : F, (x : Fn n) ∈ Y → (N x : Fn n) ∈ Y := fun x hx => by
    rw [hNv]; exact Y.sub_mem (hP.stableY.2.2 _ hx 1) (Y.smul_mem μ hx)
  have hNiY : ∀ i, ((N ^ (i + 1)) ψ : Fn n) ∈ Y := by
    intro i
    induction i with
    | zero => exact hNψ
    | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact hNY _ ih
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k'
    · exfalso
      rw [pow_zero, Module.End.one_apply] at hNk
      exact hψY (by rw [hNk]; exact Y.zero_mem)
    · exact ⟨k', rfl⟩
  refine ⟨μ, ψ, ψ.2.2, hψY, fun t => ?_⟩
  have key : ∀ g : AdelicGL n, rightReal (expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ))) (ψ : Fn n) g =
      Complex.exp (μ * t) * polyExp (fun i => ((N ^ i) ψ : Fn n) g) (k' + 1) t := by
    intro g
    let u : ℕ → ℝ → ℂ := fun i s => ((N ^ i) ψ : Fn n) (g.1 * expGL (s • (1 : Matrix (Fin n) (Fin n) ℝ)), g.2)
    have hu : ∀ i s, HasDerivAt (u i) (μ * u i s + u (i + 1) s) s := by
      intro i s
      have h := (hZ _ ((N ^ i) ψ).2.2).realSmooth.hasDerivAt_lie 1 g.1 g.2 s
      convert h using 1
      have e : Selberg.lieDeriv 1 (((N ^ i) ψ : F) : Fn n) =
          ((N ^ (i + 1)) ψ : Fn n) + μ • (((N ^ i) ψ : F) : Fn n) := by
        rw [pow_succ', Module.End.mul_apply, hNv]; abel
      rw [e]
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hK : ∀ s, u (k' + 1) s = 0 := fun s => by simp [u, hNk]
    have h := ode_chain u μ (k' + 1) hu hK (k' + 1) 0 (by simp) t
    have e0 : ∀ i, u (0 + i) 0 = ((N ^ i) ψ : Fn n) g := fun i => by
      simp [u, expGL_zero]
    simp only [e0] at h
    show (ψ : Fn n) (g.1 * expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ)), g.2) = _
    simpa [u] using h
  have hmem : rightReal (expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ))) (ψ : Fn n) -
      Complex.exp (μ * t) • (ψ : Fn n) = Complex.exp (μ * t) •
        ∑ i ∈ range k', (((t : ℂ) ^ (i + 1) / ((i + 1).factorial : ℂ))) • ((N ^ (i + 1)) ψ : Fn n) := by
    funext g
    rw [Pi.sub_apply, key g, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, polyExp,
      sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Module.End.one_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmem]
  exact Y.smul_mem _ (Y.sum_mem fun i _ => Y.smul_mem _ (hNiY i))

end Selberg.Automorphic.Cusp
