module

public import SelbergOrthogonality.Automorphic.Cusp.Unip
public import SelbergOrthogonality.Automorphic.Cusp.TorusCalc
public import SelbergOrthogonality.Automorphic.Cusp.Dichotomy

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

theorem expGL_val (X : Matrix (Fin n) (Fin n) ℝ) :
    (expGL X : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp X := rfl

theorem expGL_zero : expGL (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  rw [expGL_val, NormedSpace.exp_zero]
  rfl

theorem expGL_inv_val (X : Matrix (Fin n) (Fin n) ℝ) :
    (((expGL X)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (-X) := by
  rw [Matrix.coe_units_inv, expGL_val, Matrix.exp_neg]

theorem continuous_exp_smul (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t : ℝ => NormedSpace.exp (t • X) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_iff_continuousAt.mpr fun t => (differentiableAt_exp_entry X t i j).continuousAt

theorem continuous_expGL (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t : ℝ => expGL (t • X) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_exp_smul X, ?_⟩
  have e : (fun t : ℝ => (((expGL (t • X))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
      fun t => NormedSpace.exp ((-t) • X) := by
    funext t
    rw [expGL_inv_val, neg_smul]
  rw [e]
  exact (continuous_exp_smul X).comp continuous_neg

def lat (L : ℕ) (k : Idx n → ℤ) : Idx n → ℝ := fun e => ((L * k e : ℤ) : ℝ)

def scl (L : ℕ) (x : Idx n → ℝ) : Idx n → ℝ := fun e => (L : ℝ) * x e

def Per (a : ℕ) (φ : Fn n) (h : GL (Fin n) FiniteAdeles) (L : ℕ) : Prop :=
  ∀ (k : Idx n → ℤ) (y : GL (Fin n) ℝ), φ (unip a (lat L k) * y, h) = φ (y, h)

def fiber (a : ℕ) (φ : Fn n) (L : ℕ) (g : AdelicGL n) (x : Idx n → ℝ) : ℂ :=
  φ (unip a (scl L x) * g.1, g.2)

theorem Per.mul {a : ℕ} {φ : Fn n} {h : GL (Fin n) FiniteAdeles} {L : ℕ} (hP : Per a φ h L)
    (m : ℕ) : Per a φ h (L * m) := by
  intro k y
  have e : lat (L * m) k = lat L (fun e => (m : ℤ) * k e) := by
    funext e
    simp only [lat]
    push_cast
    ring
  rw [e]
  exact hP _ y

theorem continuous_scl (L : ℕ) : Continuous (scl (n := n) L) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

theorem fiber_periodic {a : ℕ} {φ : Fn n} {L : ℕ} {g : AdelicGL n} (hP : Per a φ g.2 L) :
    ZPeriodic (fiber a φ L g) := by
  intro k x
  have e : scl L (x + fun i => (k i : ℝ)) = lat L k + scl L x := by
    funext e
    simp only [scl, lat, Pi.add_apply]
    push_cast
    ring
  simp only [fiber]
  rw [e, ← unip_mul, mul_assoc]
  exact hP k _

theorem fiber_mul (a : ℕ) (φ : Fn n) (L m : ℕ) (g : AdelicGL n) :
    fiber a φ (L * m) g = fun x => fiber a φ L g ((m : ℝ) • x) := by
  funext x
  have e : scl (L * m) x = scl L ((m : ℝ) • x) := by
    funext e
    simp only [scl, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  simp only [fiber, e]

theorem continuous_fiber {a : ℕ} {φ : Fn n} (L : ℕ) {g : AdelicGL n}
    (hc : Continuous fun y : GL (Fin n) ℝ => φ (y, g.2)) : Continuous (fiber a φ L g) :=
  hc.comp (((continuous_unip_real a).comp (continuous_scl L)).mul continuous_const)

def ctAux (a : ℕ) (φ : Fn n) (L : ℕ) (g : AdelicGL n) : ℂ := torusAvg (fiber a φ L g)

theorem ctAux_indep {a : ℕ} {φ : Fn n} {g : AdelicGL n} {L₁ L₂ : ℕ}
    (hc : Continuous fun y : GL (Fin n) ℝ => φ (y, g.2)) (h₁ : Per a φ g.2 L₁) (h₂ : Per a φ g.2 L₂)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) : ctAux a φ L₁ g = ctAux a φ L₂ g := by
  have e₁ : ctAux a φ (L₁ * L₂) g = ctAux a φ L₁ g := by
    unfold ctAux
    rw [fiber_mul]
    exact (fiber_periodic h₁).torusAvg_smul (continuous_fiber L₁ hc).measurable L₂ hL₂
  have e₂ : ctAux a φ (L₂ * L₁) g = ctAux a φ L₂ g := by
    unfold ctAux
    rw [fiber_mul]
    exact (fiber_periodic h₂).torusAvg_smul (continuous_fiber L₂ hc).measurable L₁ hL₁
  rw [← e₁, ← e₂, mul_comm]

open Classical in
def ct (a : ℕ) (φ : Fn n) (g : AdelicGL n) : ℂ :=
  if h : ∃ L, 0 < L ∧ Per a φ g.2 L then ctAux a φ (Classical.choose h) g else 0

theorem ct_eq {a : ℕ} {φ : Fn n} {g : AdelicGL n} {L : ℕ}
    (hc : Continuous fun y : GL (Fin n) ℝ => φ (y, g.2)) (hL : 0 < L) (hP : Per a φ g.2 L) :
    ct a φ g = ctAux a φ L g := by
  have h : ∃ L, 0 < L ∧ Per a φ g.2 L := ⟨L, hL, hP⟩
  rw [ct, dite_eq_left h]
  exact ctAux_indep hc (Classical.choose_spec h).2 hP (Classical.choose_spec h).1 hL

structure Nice (a : ℕ) (φ : Fn n) : Prop where
  cont : ∀ h, Continuous fun y : GL (Fin n) ℝ => φ (y, h)
  per : ∀ h, ∃ L, 0 < L ∧ Per a φ h L

theorem Nice.add {a : ℕ} {φ ψ : Fn n} (hφ : Nice a φ) (hψ : Nice a ψ) : Nice a (φ + ψ) where
  cont h := (hφ.cont h).add (hψ.cont h)
  per h := by
    obtain ⟨L₁, hL₁, h₁⟩ := hφ.per h
    obtain ⟨L₂, hL₂, h₂⟩ := hψ.per h
    refine ⟨L₁ * L₂, Nat.mul_pos hL₁ hL₂, fun k y => ?_⟩
    have e₁ := h₁.mul L₂ k y
    have e₂ := (mul_comm L₁ L₂ ▸ h₂.mul L₁) k y
    simp only [Pi.add_apply, e₁, e₂]

theorem Nice.smul {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (c : ℂ) : Nice a (c • φ) where
  cont h := continuous_const.mul (hφ.cont h)
  per h := by
    obtain ⟨L, hL, hP⟩ := hφ.per h
    exact ⟨L, hL, fun k y => by simp only [Pi.smul_apply, hP k y]⟩

theorem nice_zero (a : ℕ) : Nice a (0 : Fn n) where
  cont _ := continuous_const
  per _ := ⟨1, one_pos, fun _ _ => rfl⟩

def niceSub (n a : ℕ) : Submodule ℂ (Fn n) where
  carrier := {φ | Nice a φ}
  add_mem' := Nice.add
  zero_mem' := nice_zero a
  smul_mem' c _ hφ := Nice.smul hφ c

theorem ct_add {a : ℕ} {φ ψ : Fn n} (hφ : Nice a φ) (hψ : Nice a ψ) :
    ct a (φ + ψ) = ct a φ + ct a ψ := by
  funext g
  obtain ⟨L₁, hL₁, h₁⟩ := hφ.per g.2
  obtain ⟨L₂, hL₂, h₂⟩ := hψ.per g.2
  have hL := Nat.mul_pos hL₁ hL₂
  have p₁ := h₁.mul L₂
  have p₂ : Per a ψ g.2 (L₁ * L₂) := mul_comm L₁ L₂ ▸ h₂.mul L₁
  have pS : Per a (φ + ψ) g.2 (L₁ * L₂) := fun k y => by
    simp only [Pi.add_apply, p₁ k y, p₂ k y]
  rw [Pi.add_apply, ct_eq ((hφ.add hψ).cont g.2) hL pS, ct_eq (hφ.cont g.2) hL p₁,
    ct_eq (hψ.cont g.2) hL p₂]
  exact torusAvg_add_fun (continuous_fiber _ (hφ.cont g.2)) (continuous_fiber _ (hψ.cont g.2))

theorem ct_smul {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (c : ℂ) : ct a (c • φ) = c • ct a φ := by
  funext g
  obtain ⟨L, hL, hP⟩ := hφ.per g.2
  have pS : Per a (c • φ) g.2 L := fun k y => by simp only [Pi.smul_apply, hP k y]
  rw [Pi.smul_apply, ct_eq ((hφ.smul c).cont g.2) hL pS, ct_eq (hφ.cont g.2) hL hP]
  exact torusAvg_smul_fun c _

def ct₀ (n a : ℕ) : niceSub n a →ₗ[ℂ] Fn n where
  toFun φ := ct a φ
  map_add' φ ψ := ct_add φ.2 ψ.2
  map_smul' c φ := ct_smul φ.2 c

def ctL (n a : ℕ) : Fn n →ₗ[ℂ] Fn n := Classical.choose (LinearMap.exists_extend (ct₀ n a))

theorem ctL_apply {a : ℕ} {φ : Fn n} (hφ : Nice a φ) : ctL n a φ = ct a φ :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (ct₀ n a))) ⟨φ, hφ⟩

theorem Nice.rightFinite {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (k : GL (Fin n) FiniteAdeles) :
    Nice a (rightFinite k φ) where
  cont h := hφ.cont (h * k)
  per h := hφ.per (h * k)

theorem Nice.rightReal {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (r : GL (Fin n) ℝ) :
    Nice a (rightReal r φ) where
  cont h := (hφ.cont h).comp (continuous_id.mul continuous_const)
  per h := by
    obtain ⟨L, hL, hP⟩ := hφ.per h
    exact ⟨L, hL, fun k y => by simp only [Selberg.rightReal, mul_assoc, hP k (y * r)]⟩

theorem ct_rightFinite {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (k : GL (Fin n) FiniteAdeles) :
    ct a (rightFinite k φ) = rightFinite k (ct a φ) := by
  funext g
  obtain ⟨L, hL, hP⟩ := hφ.per (g.2 * k)
  rw [ct_eq ((hφ.rightFinite k).cont g.2) hL hP]
  exact (ct_eq (g := (g.1, g.2 * k)) (hφ.cont _) hL hP).symm

theorem ct_rightReal {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (r : GL (Fin n) ℝ) :
    ct a (rightReal r φ) = rightReal r (ct a φ) := by
  funext g
  obtain ⟨L, hL, hP⟩ := hφ.per g.2
  have hP' : Per a (Selberg.rightReal r φ) g.2 L := fun k y => by
    simp only [Selberg.rightReal, mul_assoc, hP k (y * r)]
  rw [ct_eq ((hφ.rightReal r).cont g.2) hL hP']
  show _ = ct a φ (g.1 * r, g.2)
  rw [ct_eq (g := (g.1 * r, g.2)) (hφ.cont _) hL hP]
  unfold ctAux fiber
  simp only [Selberg.rightReal, mul_assoc]

theorem Per.lieDeriv {a : ℕ} {φ : Fn n} {h : GL (Fin n) FiniteAdeles} {L : ℕ} (hP : Per a φ h L)
    (X : Matrix (Fin n) (Fin n) ℝ) : Per a (Selberg.lieDeriv X φ) h L := by
  intro k y
  simp only [Selberg.lieDeriv, mul_assoc, hP k]

theorem RealSmooth.nice {a : ℕ} {φ : Fn n} (hφ : RealSmooth φ)
    (hper : ∀ h, ∃ L, 0 < L ∧ Per a φ h L) : Nice a φ where
  cont := hφ.continuous
  per := hper

theorem hasDerivAt_ct {a : ℕ} {φ : Fn n} (hφ : RealSmooth φ) {h : GL (Fin n) FiniteAdeles} {L : ℕ}
    (hL : 0 < L) (hP : Per a φ h L) (X : Matrix (Fin n) (Fin n) ℝ) (y : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => ct a φ (y * expGL (t • X), h))
      (ct a (Selberg.lieDeriv X φ) (y, h)) 0 := by
  have hD := hφ.lieDerivSmooth X
  have e₁ : (fun t : ℝ => ct a φ (y * expGL (t • X), h)) =
      fun t => torusAvg (fun x => φ (unip a (scl L x) * (y * expGL (t • X)), h)) := by
    funext t
    exact ct_eq (hφ.continuous h) hL hP
  rw [e₁, ct_eq (hD.continuous h) hL (hP.lieDeriv X)]
  have e₂ : fiber a (Selberg.lieDeriv X φ) L (y, h) =
      fun x => Selberg.lieDeriv X φ (unip a (scl L x) * (y * expGL ((0 : ℝ) • X)), h) := by
    funext x
    simp only [fiber, zero_smul, expGL_zero, mul_one]
  rw [ctAux, e₂]
  refine hasDerivAt_torusAvg
    (F' := fun t x => Selberg.lieDeriv X φ (unip a (scl L x) * (y * expGL (t • X)), h))
    (fun t => (hφ.continuous h).comp
      (((continuous_unip_real a).comp (continuous_scl L)).mul continuous_const))
    ((hD.continuous h).comp
      (((continuous_unip_real a).comp ((continuous_scl L).comp continuous_snd)).mul
        (continuous_const.mul ((continuous_expGL X).comp continuous_fst))))
    (fun t x => ?_) 0
  have := hφ.hasDerivAt_lie X (unip a (scl L x) * y) h t
  simp only [mul_assoc] at this
  exact this

theorem ct_lieDeriv {a : ℕ} {φ : Fn n} (hφ : RealSmooth φ) (hper : ∀ h, ∃ L, 0 < L ∧ Per a φ h L)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ct a (Selberg.lieDeriv X φ) = Selberg.lieDeriv X (ct a φ) := by
  funext g
  obtain ⟨L, hL, hP⟩ := hper g.2
  exact ((hasDerivAt_ct hφ hL hP X g.1).deriv).symm

theorem ct_lieSmooth {a : ℕ} {φ : Fn n} (hφ : RealSmooth φ) (hper : ∀ h, ∃ L, 0 < L ∧ Per a φ h L) :
    LieSmooth (ct a φ) := by
  intro X g
  obtain ⟨L, hL, hP⟩ := hper g.2
  exact (hasDerivAt_ct hφ hL hP X g.1).differentiableAt

end Selberg.Automorphic.Cusp
