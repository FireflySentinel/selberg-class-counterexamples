module

public import SelbergOrthogonality.Automorphic.Cusp.LeviData
public import SelbergOrthogonality.Automorphic.Cusp.CtComm
public import SelbergOrthogonality.Automorphic.Cusp.ExactPoly
public import SelbergOrthogonality.Automorphic.Reduce.HCFinOne
public import SelbergOrthogonality.Automorphic.Arch.WhitU

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Reduce Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

open Selberg

variable {n : ℕ}

def rho (x : AdelicGL n) (φ : Fn n) : Fn n := fun g => φ (g * x)

def rhoL (x : AdelicGL n) : Fn n →ₗ[ℂ] Fn n where
  toFun := rho x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rho_rho (x y : AdelicGL n) (φ : Fn n) : rho x (rho y φ) = rho (x * y) φ := by
  funext g
  simp only [rho, mul_assoc]

theorem rho_eq (x : AdelicGL n) (φ : Fn n) : rho x φ = rightFinite x.2 (rightReal x.1 φ) := rfl

theorem rightReal_eq_rho (k : GL (Fin n) ℝ) (φ : Fn n) : rightReal k φ = rho (k, 1) φ := by
  funext g
  show φ (g.1 * k, g.2) = φ (g.1 * k, g.2 * 1)
  rw [mul_one]

theorem xi_mul {P : ℕ} {x y : AdelicGL n} (hx : x ∈ XiSet n P) (hy : y ∈ XiSet n P) :
    x * y ∈ XiSet n P :=
  ⟨isOrthogonal_mul hy.1 hx.1, mul_mem hx.2.1 hy.2.1, fun v hv => by
    rw [show (x * y).2 = x.2 * y.2 from rfl, Cusp.localComponent_mul, hx.2.2 v hv, hy.2.2 v hv,
      mul_one]⟩

theorem localComponent_one' (v : Place) : localComponent v (1 : GL (Fin n) FiniteAdeles) = 1 := by
  rw [Reduce.localComponent_eq_loc, Units.val_one, Reduce.loc_one]

theorem xi_real {P : ℕ} {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) :
    ((k, 1) : AdelicGL n) ∈ XiSet n P :=
  ⟨hk, one_mem _, fun v _ => localComponent_one' v⟩

def Espan (P : ℕ) (ψ0 : Fn n) : Submodule ℂ (Fn n) :=
  Submodule.span ℂ ((fun x => rho x ψ0) '' XiSet n P)

variable {P : ℕ} {ψ0 : Fn n}

theorem rho_mem_Espan {x : AdelicGL n} (hx : x ∈ XiSet n P) {e : Fn n} (he : e ∈ Espan P ψ0) :
    rho x e ∈ Espan P ψ0 := by
  have h : (Espan P ψ0).map (rhoL x) ≤ Espan P ψ0 := by
    rw [Espan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨x * y, xi_mul hx hy, (rho_rho x y ψ0).symm⟩
  exact h ⟨e, he, rfl⟩

theorem Espan_le {Z : Submodule ℂ (Fn n)} (hZ : IsStable Z) (h0 : ψ0 ∈ Z) : Espan P ψ0 ≤ Z := by
  rw [Espan, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hZ.1 _ (hZ.2.1 ψ0 h0 x.1 hx.1) x.2

theorem Espan_fd [FiniteDimensional ℂ (kspan ψ0)] {U0 : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU0 : IsOpen (U0 : Set (GL (Fin n) FiniteAdeles))) (hinv : ∀ u ∈ U0, rightFinite u ψ0 = ψ0) :
    FiniteDimensional ℂ (Espan P ψ0) := by
  obtain ⟨T, hT⟩ := exists_finite_cover U0 hU0
  have hle : Espan P ψ0 ≤ ⨆ c : T, (kspan ψ0).map (rightFiniteL (c : GL (Fin n) FiniteAdeles)) := by
    rw [Espan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hcu⟩ := hT x.2 hx.2.1
    have e : rho x ψ0 = rightFiniteL c (rightReal x.1 ψ0) := by
      funext g
      have h1 := congrFun (hinv _ hcu) (g.1 * x.1, g.2 * c)
      show ψ0 (g.1 * x.1, g.2 * x.2) = ψ0 (g.1 * x.1, g.2 * c)
      rw [← h1]
      show ψ0 (g.1 * x.1, g.2 * x.2) = ψ0 (g.1 * x.1, g.2 * c * (c⁻¹ * x.2))
      rw [mul_assoc, mul_inv_cancel_left]
    show rho x ψ0 ∈ _
    rw [e]
    exact Submodule.mem_iSup_of_mem (⟨c, hc⟩ : T)
      ⟨_, Submodule.subset_span ⟨x.1, hx.1, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

theorem Espan_inv {U0 U' : Subgroup (GL (Fin n) FiniteAdeles)}
    (hinv : ∀ u ∈ U0, rightFinite u ψ0 = ψ0) (hU' : ∀ k ∈ Kf n, ∀ u ∈ U', k⁻¹ * u * k ∈ U0) :
    Espan P ψ0 ≤ invSub U' := by
  rw [Espan, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩ u hu
  funext g
  have h1 := congrFun (hinv _ (hU' x.2 hx.2.1 u hu)) (g.1 * x.1, g.2 * x.2)
  show ψ0 (g.1 * x.1, g.2 * u * x.2) = ψ0 (g.1 * x.1, g.2 * x.2)
  rw [← h1]
  show ψ0 (g.1 * x.1, g.2 * u * x.2) = ψ0 (g.1 * x.1, g.2 * x.2 * (x.2⁻¹ * u * x.2))
  congr 2
  group

theorem lieDeriv_skw_mem [FiniteDimensional ℂ (Espan P ψ0)] (hs : ∀ e ∈ Espan P ψ0, RealSmooth e)
    (a b : Fin n) {e : Fn n} (he : e ∈ Espan P ψ0) : lieDeriv (skw a b) e ∈ Espan P ψ0 :=
  lieDeriv_mem_of_fd (fun ψ hψ t => by
    rw [rightReal_eq_rho]
    exact rho_mem_Espan (xi_real (isOrthogonal_expGL (skw_transpose a b) t)) hψ) he (hs e he).lieSmooth

theorem iter_comm {m : ℕ} {T : Fn n → Fn n} {T' : Fn m → Fn m} (S : Fn n → Fn m) (R : Fn n → Prop)
    (hR : ∀ ψ, R ψ → R (T ψ)) (hS : ∀ ψ, R ψ → T' (S ψ) = S (T ψ)) :
    ∀ (i : ℕ) (φ : Fn n), R φ → T'^[i] (S φ) = S (T^[i] φ)
  | 0, _, _ => rfl
  | i + 1, φ, hφ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hS φ hφ]
    exact iter_comm S R hR hS i (T φ) (hR φ hφ)

theorem polyAct_comm {m : ℕ} {T : Fn n → Fn n} {T' : Fn m → Fn m} (S : Fn n →ₗ[ℂ] Fn m)
    (Q : Polynomial ℂ) {φ : Fn n} (h : ∀ i, T'^[i] (S φ) = S (T^[i] φ)) :
    polyAct Q T' (S φ) = S (polyAct Q T φ) := by
  simp only [polyAct, Polynomial.sum, map_sum, map_smul, h]

theorem casimir_rho {φ : Fn n} (hφ : RealSmooth φ) (x : AdelicGL n) (k : ℕ) :
    casimir k (rho x φ) = rho x (casimir k φ) := by
  rw [rho_eq, rho_eq, finComm_casimir, Arch.casimir_rightReal hφ]

theorem exists_cas_poly {Z : Submodule ℂ (Fn n)} (hZ : IsStable Z) (h0 : ψ0 ∈ Z)
    (hs : ∀ φ ∈ Z, RealSmooth φ) {W : Submodule ℂ (Fn n)} [FiniteDimensional ℂ W] (hW0 : ψ0 ∈ W)
    {k : ℕ} (hW : ∀ ψ ∈ W, casimir k ψ ∈ W) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ e ∈ Espan P ψ0, polyAct Q (casimir k) e = 0 := by
  obtain ⟨Q, hQ, hQ0⟩ := exists_poly_of_orbit W (iterate_mem hW hW0)
  have hV : ∀ φ ∈ smoothSubC n, LieSmooth φ := fun φ hφ => RealSmooth.lieSmooth hφ
  have hL : ∀ φ ∈ smoothSubC n, ∀ X, lieDeriv X φ ∈ smoothSubC n :=
    fun φ hφ X => RealSmooth.lieDerivSmooth hφ X
  have L := (vLin_casimir hV hL k).polyAct Q
  refine ⟨Q, hQ, fun e he => ?_⟩
  have hle : Espan P ψ0 ≤ kerSub (smoothSubC n) L := by
    rw [Espan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hs0 : RealSmooth ψ0 := hs ψ0 h0
    refine ⟨hs _ (Espan_le hZ h0 (Submodule.subset_span ⟨x, hx, rfl⟩)), ?_⟩
    show polyAct Q (casimir k) (rhoL x ψ0) = 0
    rw [polyAct_comm (rhoL x) Q (iter_comm (T := casimir k) (rho x) RealSmooth
      (fun ψ hψ => (casimir_lin k).1 ψ hψ) (fun ψ hψ => casimir_rho hψ x k) · ψ0 hs0)]
    show rho x (polyAct Q (casimir k) ψ0) = 0
    rw [hQ0]
    rfl
  exact (hle he).2

def DJ (J : Finset (Fin n)) (φ : Fn n) : Fn n :=
  ∑ a ∈ J, ∑ b ∈ J, lieDeriv (skw a b) (lieDeriv (skw a b) φ)

theorem exists_poly_uniform {E : Submodule ℂ (Fn n)} [FiniteDimensional ℂ E] {T : Fn n → Fn n}
    (hT : VLin E T) : ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ e ∈ E, polyAct Q T e = 0 := by
  let TE : Module.End ℂ E :=
    { toFun := fun e => ⟨T e, hT.mem e e.2⟩
      map_add' := fun e f => Subtype.ext (hT.add e e.2 f f.2)
      map_smul' := fun c e => Subtype.ext (hT.smul c e e.2) }
  have hit : ∀ (i : ℕ) (f : E), (((TE ^ i) f : E) : Fn n) = T^[i] f := by
    intro i
    induction i with
    | zero => intro f; rfl
    | succ i ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, ih, Function.iterate_succ_apply]
      rfl
  refine ⟨LinearMap.charpoly TE, (LinearMap.charpoly_monic TE).ne_zero, fun e he => ?_⟩
  have key : polyAct (LinearMap.charpoly TE) T e =
      ((Polynomial.aeval TE (LinearMap.charpoly TE) ⟨e, he⟩ : E) : Fn n) := by
    rw [polyAct, Polynomial.sum_over_range (f := fun i c => c • T^[i] e) _ (fun i => zero_smul ℂ _),
      Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul, hit]
  rw [key, LinearMap.aeval_self_charpoly]
  rfl

theorem vLin_DJ [FiniteDimensional ℂ (Espan P ψ0)] (hs : ∀ e ∈ Espan P ψ0, RealSmooth e)
    (J : Finset (Fin n)) : VLin (Espan P ψ0) (DJ J) := by
  have hl : ∀ a b : Fin n, VLin (Espan P ψ0) (lieDeriv (skw a b)) := fun a b =>
    ⟨fun φ hφ => lieDeriv_skw_mem hs a b hφ,
      fun φ hφ ψ hψ => lieDeriv_add (hs φ hφ).lieSmooth (hs ψ hψ).lieSmooth,
      fun c φ _ => lieDeriv_smul _ c φ⟩
  exact vLin_sum _ fun a _ => vLin_sum _ fun b _ => (hl a b).comp (hl a b)

theorem exists_DJ_poly [FiniteDimensional ℂ (Espan P ψ0)] (hs : ∀ e ∈ Espan P ψ0, RealSmooth e) :
    ∃ Q : Finset (Fin n) → Polynomial ℂ, (∀ J, Q J ≠ 0) ∧
      ∀ J, ∀ e ∈ Espan P ψ0, polyAct (Q J) (DJ J) e = 0 := by
  have h : ∀ J : Finset (Fin n), ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ e ∈ Espan P ψ0,
      polyAct Q (DJ J) e = 0 := fun J => exists_poly_uniform (vLin_DJ hs J)
  choose Q hQ hQe using h
  exact ⟨Q, hQ, hQe⟩

end Selberg.Automorphic.Cusp
