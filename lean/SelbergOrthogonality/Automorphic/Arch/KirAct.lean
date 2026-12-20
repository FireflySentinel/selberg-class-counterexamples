module

public import SelbergOrthogonality.Automorphic.Arch.KirLie
public import SelbergOrthogonality.Automorphic.Reduce.HCAlg
public import Mathlib.Tactic.Module
public import SelbergOrthogonality.Automorphic.Cusp.SliceGen
public import SelbergOrthogonality.Automorphic.Cusp.Central
public import SelbergOrthogonality.Automorphic.Cusp.JointEigen

@[expose] public section

noncomputable section

open Matrix Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Selberg.Automorphic.Arch.KirLie

open Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp Selberg

variable {r : ℕ}

def reM {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℝ := X.map Complex.re

def imM {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℝ := X.map Complex.im

theorem reM_add {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : reM (X + Y) = reM X + reM Y := by
  ext i j
  simp [reM]

theorem imM_add {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : imM (X + Y) = imM X + imM Y := by
  ext i j
  simp [imM]

theorem reM_sub {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : reM (X - Y) = reM X - reM Y := by
  ext i j
  simp [reM]

theorem imM_sub {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : imM (X - Y) = imM X - imM Y := by
  ext i j
  simp [imM]

theorem reM_mul {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : reM (X * Y) = reM X * reM Y - imM X * imM Y := by
  ext i j
  simp [reM, imM, Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]

theorem imM_mul {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) : imM (X * Y) = reM X * imM Y + imM X * reM Y := by
  ext i j
  simp [reM, imM, Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]

theorem reM_smul {m : ℕ} (t : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) : reM (t • X) = t.re • reM X - t.im • imM X := by
  ext i j
  simp [reM, imM]

theorem imM_smul {m : ℕ} (t : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) : imM (t • X) = t.re • imM X + t.im • reM X := by
  ext i j
  simp [reM, imM]

theorem dL_add (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : dL (X + Y) = dL X + dL Y :=
  LinearMap.ext fun f => Subtype.ext (f.2.lieDeriv_addX X Y)

theorem dL_rsmul (c : ℝ) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    dL (c • X) = (c : ℂ) • dL X :=
  LinearMap.ext fun f => Subtype.ext (lieDeriv_smulX f.2 c X)

theorem dL_comm (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    dL X * dL Y - dL Y * dL X = dL (X * Y - Y * X) :=
  dL_bracket Y X

def dLc (X : Lg r) : Module.End ℂ (smoothSub (r + 1)) := dL (reM X) + Complex.I • dL (imM X)

theorem I_smul_I_smul (Z : Module.End ℂ (smoothSub (r + 1))) :
    (Complex.I • (Complex.I • Z) : Module.End ℂ (smoothSub (r + 1))) = -Z := by
  ext f
  simp only [LinearMap.smul_apply, LinearMap.neg_apply, Submodule.coe_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul]

theorem dLc_add (X Y : Lg r) : dLc (X + Y) = dLc X + dLc Y := by
  simp only [dLc, reM_add, imM_add, dL_add, smul_add]
  abel

theorem dLc_smul (t : ℂ) (X : Lg r) : dLc (t • X) = t • dLc X := by
  simp only [dLc, reM_smul, imM_smul, sub_eq_add_neg, dL_add, ← neg_smul, dL_rsmul, smul_add]
  have ht : t = (t.re : ℂ) + t.im * Complex.I := (Complex.re_add_im t).symm
  conv_rhs => rw [ht]
  simp only [add_smul, mul_smul, I_smul_I_smul]
  push_cast
  match_scalars <;> ring_nf

theorem dLc_lie (X Y : Lg r) : dLc X * dLc Y - dLc Y * dLc X = dLc (X * Y - Y * X) := by
  have hXY : reM (X * Y - Y * X) = (reM X * reM Y - reM Y * reM X) -
      (imM X * imM Y - imM Y * imM X) := by
    rw [reM_sub, reM_mul, reM_mul]
    abel
  have hXY' : imM (X * Y - Y * X) = (reM X * imM Y - imM Y * reM X) +
      (imM X * reM Y - reM Y * imM X) := by
    rw [imM_sub, imM_mul, imM_mul]
    abel
  rw [dLc, dLc, dLc, hXY, hXY', dL_sub, dL_add, ← dL_comm (reM X) (reM Y),
    ← dL_comm (imM X) (imM Y), ← dL_comm (reM X) (imM Y), ← dL_comm (imM X) (reM Y)]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

theorem dLc_single (a b : Fin (r + 1)) : dLc (single a b (1 : ℂ)) = dL (E a b) := by
  have h1 : reM (single a b (1 : ℂ)) = E a b := by
    ext i j
    simp [reM, E, single_apply]
    split_ifs <;> simp
  have h2 : imM (single a b (1 : ℂ)) = 0 := by
    ext i j
    simp [imM, single_apply]
    split_ifs <;> simp
  rw [dLc, h1, h2, dL_zero, smul_zero, add_zero]

theorem dLc_real (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    dLc (X.map (fun x : ℝ => (x : ℂ))) = dL X := by
  have h1 : reM (X.map (fun x : ℝ => (x : ℂ))) = X := by
    ext i j
    simp [reM]
  have h2 : imM (X.map (fun x : ℝ => (x : ℂ))) = 0 := by
    ext i j
    simp [imM]
  rw [dLc, h1, h2, dL_zero, smul_zero, add_zero]

instance instLieRingModuleSmooth : LieRingModule (Lg r) (smoothSub (r + 1)) where
  bracket X f := dLc X f
  add_lie X Y f := by
    change dLc (X + Y) f = dLc X f + dLc Y f
    rw [dLc_add, LinearMap.add_apply]
  lie_add X f g := map_add (dLc X) f g
  leibniz_lie X Y f := by
    change dLc X (dLc Y f) = dLc (X * Y - Y * X) f + dLc Y (dLc X f)
    rw [← dLc_lie, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    abel

instance instLieModuleSmooth : LieModule ℂ (Lg r) (smoothSub (r + 1)) where
  smul_lie t X f := by
    change dLc (t • X) f = t • dLc X f
    rw [dLc_smul, LinearMap.smul_apply]
  lie_smul t X f := map_smul (dLc X) t f

theorem kirAct_ι (X : Lg r) (f : smoothSub (r + 1)) :
    kirAct r (smoothSub (r + 1)) (UniversalEnvelopingAlgebra.ι ℂ X) f = dLc X f := by
  simp [kirAct]
  rfl

theorem kirAct_ι_real (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (f : smoothSub (r + 1)) :
    kirAct r (smoothSub (r + 1)) (UniversalEnvelopingAlgebra.ι ℂ (X.map (fun x : ℝ => (x : ℂ)))) f =
      dL X f := by
  rw [kirAct_ι, dLc_real]

theorem kirAct_word (L : List (Fin (r + 1) × Fin (r + 1))) (f : smoothSub (r + 1)) :
    ((kirAct r (smoothSub (r + 1))
        ((L.map fun p => UniversalEnvelopingAlgebra.ι ℂ (single p.1 p.2 (1 : ℂ))).prod) f :
          smoothSub (r + 1)) : Fn (r + 1)) =
      (L.map fun p => lieDeriv (single p.1 p.2 (1 : ℝ))).foldr (fun D acc => D ∘ acc) id
        (f : Fn (r + 1)) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, kirAct_ι, dLc_single,
      dL_apply, ih]
    rfl

theorem kirAct_gel (k : ℕ) (f : smoothSub (r + 1)) :
    ((kirAct r (smoothSub (r + 1)) (gel r k) f : smoothSub (r + 1)) : Fn (r + 1)) =
      casimir k (f : Fn (r + 1)) := by
  unfold gel casimir
  rw [map_sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (List.ofFn fun ρ : Fin k =>
      UniversalEnvelopingAlgebra.ι ℂ (single (i ρ) (i (finRotate k ρ)) (1 : ℂ))) =
      (List.ofFn fun ρ : Fin k => (i ρ, i (finRotate k ρ))).map
        fun p => UniversalEnvelopingAlgebra.ι ℂ (single p.1 p.2 (1 : ℂ)) := by
    rw [List.map_ofFn]
    rfl
  have h2 : (List.ofFn fun ρ : Fin k => lieDeriv (single (i ρ) (i (finRotate k ρ)) (1 : ℝ))) =
      (List.ofFn fun ρ : Fin k => (i ρ, i (finRotate k ρ))).map
        fun p => lieDeriv (single p.1 p.2 (1 : ℝ)) := by
    rw [List.map_ofFn]
    rfl
  rw [h1, h2, kirAct_word]

theorem casimir_lieDeriv {ψ : Fn (r + 1)} (hψ : RealSmooth ψ)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (k : ℕ) :
    casimir k (lieDeriv X ψ) = lieDeriv X (casimir k ψ) := by
  set f : smoothSub (r + 1) := ⟨ψ, hψ⟩
  set Xc : Lg r := X.map (fun x : ℝ => (x : ℂ))
  have hc : gel r k * UniversalEnvelopingAlgebra.ι ℂ Xc =
      UniversalEnvelopingAlgebra.ι ℂ Xc * gel r k :=
    (Subalgebra.mem_center_iff.mp (gel_mem k) (UniversalEnvelopingAlgebra.ι ℂ Xc)).symm
  calc casimir k (lieDeriv X ψ)
      = ((kirAct r (smoothSub (r + 1)) (gel r k) (dL X f) : smoothSub (r + 1)) : Fn (r + 1)) :=
        (kirAct_gel k (dL X f)).symm
    _ = ((kirAct r (smoothSub (r + 1)) (gel r k * UniversalEnvelopingAlgebra.ι ℂ Xc) f :
          smoothSub (r + 1)) : Fn (r + 1)) := by
        rw [map_mul, Module.End.mul_apply, kirAct_ι_real]
    _ = ((kirAct r (smoothSub (r + 1)) (UniversalEnvelopingAlgebra.ι ℂ Xc * gel r k) f :
          smoothSub (r + 1)) : Fn (r + 1)) := by rw [hc]
    _ = lieDeriv X (casimir k ψ) := by
        rw [map_mul, Module.End.mul_apply, kirAct_ι_real, dL_apply, kirAct_gel]

theorem casimir_comm_r {ψ : Fn (r + 1)} (hψ : RealSmooth ψ) (j k : ℕ) :
    casimir j (casimir k ψ) = casimir k (casimir j ψ) := by
  set f : smoothSub (r + 1) := ⟨ψ, hψ⟩
  have hc : gel r j * gel r k = gel r k * gel r j :=
    (Subalgebra.mem_center_iff.mp (gel_mem k) (gel r j))
  have e1 : casimir k ψ = ((kirAct r (smoothSub (r + 1)) (gel r k) f : smoothSub (r + 1)) :
      Fn (r + 1)) := (kirAct_gel k f).symm
  have e2 : casimir j ψ = ((kirAct r (smoothSub (r + 1)) (gel r j) f : smoothSub (r + 1)) :
      Fn (r + 1)) := (kirAct_gel j f).symm
  rw [e1, e2, ← kirAct_gel, ← kirAct_gel, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ← map_mul, ← map_mul, hc]

section ZEig

variable {n : ℕ}

theorem vLin_smooth (k : ℕ) : VLin (smoothSub n) (casimir (n := n) k) :=
  vLin_casimir (fun _ hφ => RealSmooth.lieSmooth hφ) (fun _ hφ X => RealSmooth.lieDerivSmooth hφ X) k

def zEig (V : Submodule ℂ (Fn n)) (c : ℕ → ℂ) : Submodule ℂ (Fn n) where
  carrier := {ψ | ψ ∈ V ∧ RealSmooth ψ ∧ ∀ k, 1 ≤ k → k ≤ n → casimir k ψ = c k • ψ}
  add_mem' {ψ χ} hψ hχ := ⟨V.add_mem hψ.1 hχ.1, hψ.2.1.add hχ.2.1, fun k hk1 hkn => by
    rw [(vLin_smooth k).add ψ hψ.2.1 χ hχ.2.1, hψ.2.2 k hk1 hkn, hχ.2.2 k hk1 hkn, smul_add]⟩
  zero_mem' := ⟨V.zero_mem, realSmooth_zero, fun k _ _ => by
    rw [(vLin_smooth k).zero, smul_zero]⟩
  smul_mem' a ψ hψ := ⟨V.smul_mem a hψ.1, hψ.2.1.smul a, fun k hk1 hkn => by
    rw [(vLin_smooth k).smul a ψ hψ.2.1, hψ.2.2 k hk1 hkn, smul_comm]⟩

theorem casimir_lieDeriv' (hn : 1 ≤ n) {ψ : Fn n} (hψ : RealSmooth ψ)
    (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    casimir k (lieDeriv X ψ) = lieDeriv X (casimir k ψ) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact casimir_lieDeriv hψ X k

theorem casimir_rightReal {ψ : Fn n} (hψ : RealSmooth ψ) (K : GL (Fin n) ℝ) {k : ℕ}
    (hk : 1 ≤ k) : casimir k (rightReal K ψ) = rightReal K (casimir k ψ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (rightReal_casimir_succ hψ K m).symm

theorem zEig_stable (hn : 1 ≤ n) {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W)
    (c : ℕ → ℂ) : IsStable (zEig V c) := by
  have hV := hVW.2.1
  refine ⟨fun ψ hψ h => ⟨hV.1 ψ hψ.1 h, hψ.2.1.rightFinite h, fun k hk1 hkn => ?_⟩,
    fun ψ hψ K hK => ⟨hV.2.1 ψ hψ.1 K hK, realSmooth_rightReal hψ.2.1 K, fun k hk1 hkn => ?_⟩,
    fun ψ hψ X => ⟨hV.2.2 ψ hψ.1 X, hψ.2.1.lieDerivSmooth X, fun k hk1 hkn => ?_⟩⟩
  · rw [finComm_casimir h k ψ, hψ.2.2 k hk1 hkn, rightFinite_smul]
  · rw [casimir_rightReal hψ.2.1 K hk1, hψ.2.2 k hk1 hkn, rightReal_smul]
  · rw [casimir_lieDeriv' hn hψ.2.1 X k, hψ.2.2 k hk1 hkn, lieDeriv_smul]

theorem casimir_comm (hn : 1 ≤ n) {ψ : Fn n} (hψ : RealSmooth ψ) (j k : ℕ) :
    casimir j (casimir k ψ) = casimir k (casimir j ψ) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact casimir_comm_r hψ j k

theorem zEig_rightReal {V : Submodule ℂ (Fn n)} {c : ℕ → ℂ} {ψ : Fn n} (hψ : ψ ∈ zEig V c)
    (g : GL (Fin n) ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    casimir k (rightReal g ψ) = c k • rightReal g ψ := by
  rw [casimir_rightReal hψ.2.1 g hk1, hψ.2.2 k hk1 hkn, rightReal_smul]

def casSpan (φ : Fn n) : Submodule ℂ (Fn n) :=
  sInf {U | φ ∈ U ∧ ∀ ψ ∈ U, ∀ k, 1 ≤ k → k ≤ n → casimir k ψ ∈ U}

theorem casSpan_le {φ : Fn n} {U : Submodule ℂ (Fn n)} (hφ : φ ∈ U)
    (hU : ∀ ψ ∈ U, ∀ k, 1 ≤ k → k ≤ n → casimir k ψ ∈ U) : casSpan φ ≤ U :=
  sInf_le ⟨hφ, hU⟩

theorem mem_casSpan_self (φ : Fn n) : φ ∈ casSpan φ :=
  Submodule.mem_sInf.mpr fun _ hU => hU.1

theorem casimir_mem_casSpan {φ ψ : Fn n} (hψ : ψ ∈ casSpan φ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) : casimir k ψ ∈ casSpan φ :=
  Submodule.mem_sInf.mpr fun U hU => hU.2 ψ (Submodule.mem_sInf.mp hψ U hU) k hk1 hkn

theorem exists_zEig_of (hn : 1 ≤ n) {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W)
    {φ : Fn n} (hφ : φ ∈ V) (hφ0 : φ ≠ 0) :
    ∃ c : ℕ → ℂ, ∃ φ' ∈ zEig V c, φ' ≠ 0 ∧ φ' ∈ casSpan φ := by
  have hsV : ∀ ψ ∈ V, RealSmooth ψ := fun ψ hψ => (hVW.1 ψ hψ).realSmooth
  have hlinV : ∀ k, VLin V (casimir (n := n) k) := fun k =>
    vLin_casimir (fun ψ hψ => (hsV ψ hψ).lieSmooth) hVW.2.1.2.2 k
  obtain ⟨Z, hZfd, hφZ, hZ⟩ := (hVW.1 φ hφ).zFinite
  have hle : casSpan φ ≤ Z ⊓ V :=
    casSpan_le ⟨hφZ, hφ⟩ fun ψ hψ k hk1 hkn => ⟨hZ k hk1 hkn ψ hψ.1, (hlinV k).mem ψ hψ.2⟩
  have hfd : FiniteDimensional ℂ (casSpan φ) :=
    Submodule.finiteDimensional_of_le (hle.trans inf_le_left)
  have hsS : ∀ ψ ∈ casSpan φ, RealSmooth ψ := fun ψ hψ => hsV ψ (hle hψ).2
  let b : Fin n → Module.End ℂ (casSpan φ) := fun i =>
    { toFun := fun x => ⟨casimir (i + 1) x, casimir_mem_casSpan x.2 (by omega) (by omega)⟩
      map_add' := fun x y => Subtype.ext ((hlinV (i + 1)).add x (hle x.2).2 y (hle y.2).2)
      map_smul' := fun a x => Subtype.ext ((hlinV (i + 1)).smul a x (hle x.2).2) }
  have hb : ∀ i j, Commute (b i) (b j) := fun i j => by
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact casimir_comm hn (hsS x x.2) (i + 1) (j + 1)
  have htop : (⊤ : Submodule ℂ (casSpan φ)) ≠ ⊥ := by
    rw [ne_eq, Submodule.eq_bot_iff]
    intro h
    exact hφ0 (congrArg Subtype.val (h ⟨φ, mem_casSpan_self φ⟩ Submodule.mem_top))
  obtain ⟨t, -, ht0, hteig⟩ := exists_common_eigenvector b hb (Module.finrank ℂ (casSpan φ)) ⊤
    (by rw [finrank_top]) htop (fun _ _ _ => Submodule.mem_top)
  choose μ hμ using hteig
  refine ⟨fun k => if h : 1 ≤ k ∧ k ≤ n then μ ⟨k - 1, by omega⟩ else 0, t, ⟨(hle t.2).2,
    hsS t t.2, fun k hk1 hkn => ?_⟩, fun h => ht0 (Subtype.ext h), t.2⟩
  show casimir k (t : Fn n) = (if h : 1 ≤ k ∧ k ≤ n then μ ⟨k - 1, by omega⟩ else 0) • (t : Fn n)
  rw [dite_eq_left ⟨hk1, hkn⟩]
  have h := congrArg Subtype.val (hμ ⟨k - 1, by omega⟩)
  change casimir (k - 1 + 1) (t : Fn n) = μ ⟨k - 1, _⟩ • (t : Fn n) at h
  rwa [Nat.sub_add_cancel hk1] at h

end ZEig

end Selberg.Automorphic.Arch.KirLie
