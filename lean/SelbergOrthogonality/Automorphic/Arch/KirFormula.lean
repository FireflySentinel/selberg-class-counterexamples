module

public import SelbergOrthogonality.Automorphic.Arch.KirAct
public import SelbergOrthogonality.Automorphic.Arch.WhitU
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.Arch.Radial
public import SelbergOrthogonality.Automorphic.RS.ConvClass

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Selberg.Automorphic.Arch.KirLie

open Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp Selberg

variable {r : ℕ}

theorem whitOK_lieDeriv {n : ℕ} {φ : Fn n} (hφ : RealSmooth φ) (hW : RS.WhitOK φ)
    (X : Matrix (Fin n) (Fin n) ℝ) : RS.WhitOK (lieDeriv X φ) where
  rat γ g := by
    unfold lieDeriv
    congr 1
    funext t
    have := hW.rat γ (g.1 * expGL (t • X), g.2)
    rw [← this]
    congr 1
    simp only [Prod.fst_mul, Prod.snd_mul, mul_assoc]
    rfl
  loc := by
    obtain ⟨U, hU, hinv⟩ := hW.loc
    exact ⟨U, hU, fun h hh => by rw [← lieDeriv_rightFinite, hinv h hh]⟩
  cont h := (hφ.lieDerivSmooth X).continuous h

variable (r) in
def whitSub : LieSubmodule ℂ (Lg r) (smoothSub (r + 1)) where
  carrier := {f | RS.WhitOK (f : Fn (r + 1))}
  add_mem' {f g} hf hg := RS.WhitOK.add hf hg
  zero_mem' := RS.WhitOK.zero
  smul_mem' c f hf := RS.WhitOK.smul hf c
  lie_mem {X f} hf := by
    change RS.WhitOK ((dLc X f : smoothSub (r + 1)) : Fn (r + 1))
    have e : ((dLc X f : smoothSub (r + 1)) : Fn (r + 1)) =
        lieDeriv (reM X) (f : Fn (r + 1)) + Complex.I • lieDeriv (imM X) (f : Fn (r + 1)) := rfl
    rw [e]
    exact RS.WhitOK.add (whitOK_lieDeriv f.2 hf _) (RS.WhitOK.smul (whitOK_lieDeriv f.2 hf _) _)

theorem kirAct_whitSub (x : Ug r) (m : whitSub r) :
    ((kirAct r (whitSub r) x m : whitSub r) : smoothSub (r + 1)) =
      kirAct r (smoothSub (r + 1)) x m := by
  induction x using uea_ind generalizing m with
  | halg a => simp [AlgHom.commutes, Module.algebraMap_end_apply]
  | hι X => simp [kirAct]
  | hmul a b ha hb => rw [act_mul, act_mul, ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      LieSubmodule.coe_add, ha, hb]

variable (r) in
def lamW : whitSub r →ₗ[ℂ] ℂ where
  toFun m := RS.whit (((m : smoothSub (r + 1)) : Fn (r + 1))) (1, 1)
  map_add' f g := RS.whit_add f.2 g.2 _
  map_smul' c f := RS.whit_smul f.2 c _

theorem exp_sq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (h : A * A = 0) :
    NormedSpace.exp A = 1 + A := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hpow : ∀ k : ℕ, A ^ (k + 2) = 0 := fun k => by
    rw [pow_add, sq, h, mul_zero]
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by simp at hk; omega⟩
    rw [hpow, smul_zero]]
  simp [Finset.sum_range_succ]

theorem expGL_single {m : ℕ} {i j : Fin m} (hij : (i : ℕ) < j) (t : ℝ) :
    expGL (t • single i j (1 : ℝ)) = RS.colGL j (Pi.single i t) := by
  have hji : j ≠ i := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  apply Units.ext
  rw [expGL_val, exp_sq_zero (by rw [smul_mul_smul_comm]; simp [hji]), RS.coe_colGL, RS.colM]
  congr 1
  ext a b
  simp only [RS.colN, Matrix.of_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb
  · simp [hij]
  · have hb' : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
    simp [hb', Ne.symm hb]
  · simp [ha, Ne.symm ha]
  · simp [ha, Ne.symm ha, Ne.symm hb]

theorem lin_single {m : ℕ} (i : Fin m) (j : ℕ) (t : ℝ) :
    RS.lin j (Pi.single i t : Fin m → ℝ) = if (i : ℕ) + 1 = j ∧ j < m then t else 0 := by
  unfold RS.lin
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem hasDerivAt_chi (L ε : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (ε * (t : ℂ)) * L) (ε * L) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ε * (t : ℂ)) ε 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul ε
  have h2 := (h1.cexp).mul_const L
  simpa using h2

theorem lamW_lie (m : whitSub r) (i j : Fin (r + 1)) (hij : (i : ℕ) < j) :
    lamW r ⁅single i j (1 : ℂ), m⁆ =
      (if (i : ℕ) + 1 = j then -(2 * Real.pi * Complex.I) else 0) * lamW r m := by
  have hψ := (m : smoothSub (r + 1)).2
  have hW : RS.WhitOK (((m : smoothSub (r + 1)) : Fn (r + 1))) := m.2
  have e1 : lamW r ⁅single i j (1 : ℂ), m⁆ =
      RS.whit (lieDeriv (E i j) (((m : smoothSub (r + 1)) : Fn (r + 1)))) (1, 1) := by
    change RS.whit (((dLc (single i j (1 : ℂ)) m : smoothSub (r + 1)) : Fn (r + 1))) (1, 1) = _
    rw [dLc_single, dL_apply]
  rw [e1]
  have e2 := congrFun (whit_lieDeriv hψ hW 1 (E i j)) 1
  rw [e2]
  unfold R
  have e3 : (fun t : ℝ => RS.whit (((m : smoothSub (r + 1)) : Fn (r + 1)))
      (1 * expGL (t • E i j), 1)) = fun t : ℝ =>
        Complex.exp ((if (i : ℕ) + 1 = j then -(2 * Real.pi * Complex.I) else 0) * (t : ℂ)) *
          lamW r m := by
    funext t
    have hw := RS.whit_real hW (j : ℕ) (Pi.single i t)
      ((1 : GL (Fin (r + 1)) ℝ), (1 : GL (Fin (r + 1)) FiniteAdeles))
    simp only [mul_one] at hw
    rw [one_mul, expGL_single hij, hw, RS.chi, ← Pi.single_neg, lin_single]
    simp only [show (j : ℕ) < r + 1 from j.isLt, and_true]
    split_ifs
    · congr 1
      push_cast
      ring_nf
    · simp [lamW]
  rw [e3, (hasDerivAt_chi (lamW r m) _).deriv]

def Eig (c : ℕ → ℂ) (m : whitSub r) : Prop :=
  ∀ k, 1 ≤ k → k ≤ r + 1 → casimir k (((m : smoothSub (r + 1)) : Fn (r + 1))) =
    c k • ((m : smoothSub (r + 1)) : Fn (r + 1))

theorem adjoin_scalar (c : ℕ → ℂ) {z : Ug r}
    (hz : z ∈ Algebra.adjoin ℂ (gel r '' Set.Icc 1 (r + 1))) :
    ∃ μ : ℂ, ∀ m : whitSub r, Eig c m → kirAct r (whitSub r) z m = μ • m := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hx
    refine ⟨c k, fun m hm => ?_⟩
    apply Subtype.ext
    rw [kirAct_whitSub]
    apply Subtype.ext
    rw [kirAct_gel, hm k hk1 hk2]
    rfl
  | algebraMap a =>
    exact ⟨a, fun m _ => by simp [AlgHom.commutes, Module.algebraMap_end_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨μ1, h1⟩ := hx
    obtain ⟨μ2, h2⟩ := hy
    exact ⟨μ1 + μ2, fun m hm => by rw [map_add, LinearMap.add_apply, h1 m hm, h2 m hm, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨μ1, h1⟩ := hx
    obtain ⟨μ2, h2⟩ := hy
    exact ⟨μ1 * μ2, fun m hm => by rw [act_mul, h2 m hm, map_smul, h1 m hm, smul_smul, mul_comm]⟩

theorem adjoin_le_center :
    Algebra.adjoin ℂ (gel r '' Set.Icc 1 (r + 1)) ≤ Subalgebra.center ℂ (Ug r) :=
  Algebra.adjoin_le fun _ ⟨k, _, hk⟩ => hk ▸ gel_mem k

theorem lamW_h0 : ∀ i j : Fin (r + 1), (i : ℕ) + 1 < j → ∀ m : whitSub r,
    lamW r ⁅Matrix.single i j (1 : ℂ), m⁆ = 0 := by
  intro i j hij m
  rw [lamW_lie m i j (by omega), ite_eq_right (by omega), zero_mul]

theorem lamW_h1 : ∀ i : Fin r, ∀ m : whitSub r,
    lamW r ⁅Matrix.single i.castSucc i.succ (1 : ℂ), m⁆ =
      (fun _ : Fin r => -(2 * Real.pi * Complex.I)) i * lamW r m := by
  intro i m
  rw [lamW_lie m i.castSucc i.succ (by simp), ite_eq_left (by simp)]

theorem exists_D_basis (c : ℕ → ℂ) (p : Ix r) :
    ∃ d : UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ), ∀ m : whitSub r, Eig c m →
      lamW r (kirAct r (whitSub r) (e p) m) = lamW r (kirAct r (whitSub r) (blkU r d) m) := by
  have hK := kirLieDual (lamW r) (fun _ => -(2 * Real.pi * Complex.I))
    (fun _ => by simp [Real.pi_ne_zero, Complex.I_ne_zero]) lamW_h0 lamW_h1 (e p)
  obtain ⟨N, f, g, hsum⟩ := Submodule.mem_span_set'.mp hK
  choose y hy z hz hg using fun i => (g i).2
  have hy0 : ∀ i, ∃ y0, blkU r y0 = y i := fun i => by
    obtain ⟨y0, h⟩ := hy i
    exact ⟨y0, h⟩
  choose y' hy' using hy0
  choose μ hμ using fun i => adjoin_scalar c (hz i)
  refine ⟨∑ i, (f i * μ i) • y' i, fun m hm => ?_⟩
  have h1 : lamW r (kirAct r (whitSub r) (e p) m) = ∑ i, f i * (g i : whitSub r →ₗ[ℂ] ℂ) m := by
    rw [← LinearMap.comp_apply (lamW r) (kirAct r (whitSub r) (e p)), ← hsum]
    simp
  rw [h1, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg i, LinearMap.comp_apply, map_smul, map_smul, LinearMap.smul_apply, map_smul, hy' i,
    ← (Subalgebra.mem_center_iff.mp (adjoin_le_center (hz i)) (y i)), act_mul, hμ i m hm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem kirForm_one_whit (c : ℕ → ℂ) :
    ∃ D : Lg r →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ),
      ∀ m : whitSub r, Eig c m → ∀ X : Lg r,
        lamW r (kirAct r (whitSub r) (UniversalEnvelopingAlgebra.ι ℂ X) m) =
          lamW r (kirAct r (whitSub r) (blkU r (D X)) m) := by
  choose D0 hD0 using exists_D_basis (r := r) c
  let D : Lg r →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
    { toFun := fun X => ∑ a, ∑ b, X a b • D0 (a, b)
      map_add' := fun X Y => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t X => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨D, fun m hm X => ?_⟩
  rw [ι_eq_sum]
  change lamW r (kirAct r (whitSub r) (∑ a, ∑ b, X a b • e (a, b)) m) =
    lamW r (kirAct r (whitSub r) (blkU r (∑ a, ∑ b, X a b • D0 (a, b))) m)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hD0 (a, b) m hm]

theorem kirForm_one (c : ℕ → ℂ) :
    ∃ D : Lg r →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ),
      ∀ ψ : smoothSub (r + 1), RS.WhitOK (ψ : Fn (r + 1)) →
        (∀ k, 1 ≤ k → k ≤ r + 1 → casimir k (ψ : Fn (r + 1)) = c k • (ψ : Fn (r + 1))) →
        ∀ X : Lg r,
          RS.whit ((kirAct r (smoothSub (r + 1)) (UniversalEnvelopingAlgebra.ι ℂ X) ψ :
            smoothSub (r + 1)) : Fn (r + 1)) (1, 1) =
          RS.whit ((kirAct r (smoothSub (r + 1)) (blkU r (D X)) ψ : smoothSub (r + 1)) :
            Fn (r + 1)) (1, 1) := by
  obtain ⟨D, hD⟩ := kirForm_one_whit (r := r) c
  refine ⟨D, fun ψ hW hψ X => ?_⟩
  have h := hD ⟨ψ, hW⟩ hψ X
  simp only [lamW, LinearMap.coe_mk, AddHom.coe_mk, kirAct_whitSub] at h
  exact h

section RD

variable {m : ℕ}

variable (m) in
def smFun : Submodule ℂ (GL (Fin m) ℝ → ℂ) where
  carrier := {F | Smooth F}
  add_mem' ha hb := smooth_add ha hb
  zero_mem' := smooth_zero
  smul_mem' c _ ha := smooth_smul c ha

def dR (X : Matrix (Fin m) (Fin m) ℝ) : Module.End ℂ (smFun m) where
  toFun F := ⟨R X F, smooth_R F.2 X⟩
  map_add' F G := Subtype.ext (R_add_fun F.2 G.2 X)
  map_smul' c F := Subtype.ext (R_smul_fun c F X)

theorem dR_apply (X : Matrix (Fin m) (Fin m) ℝ) (F : smFun m) :
    ((dR X F : smFun m) : GL (Fin m) ℝ → ℂ) = R X F := rfl

theorem dR_add (X Y : Matrix (Fin m) (Fin m) ℝ) : dR (X + Y) = dR X + dR Y :=
  LinearMap.ext fun F => Subtype.ext (R_add F.2 X Y)

theorem dR_rsmul (c : ℝ) (X : Matrix (Fin m) (Fin m) ℝ) : dR (c • X) = (c : ℂ) • dR X :=
  LinearMap.ext fun F => Subtype.ext (by
    change R (c • X) (F : GL (Fin m) ℝ → ℂ) = (c : ℂ) • R X (F : GL (Fin m) ℝ → ℂ)
    rw [R_smul F.2 c X]
    funext g
    simp [Complex.real_smul])

theorem dR_zero : dR (0 : Matrix (Fin m) (Fin m) ℝ) = 0 :=
  LinearMap.ext fun F => Subtype.ext (by
    change R 0 (F : GL (Fin m) ℝ → ℂ) = 0
    have := R_smul F.2 (0 : ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)
    rwa [smul_zero, zero_smul] at this)

theorem dR_sub (X Y : Matrix (Fin m) (Fin m) ℝ) : dR (X - Y) = dR X - dR Y :=
  LinearMap.ext fun F => Subtype.ext (by
    change R (X - Y) (F : GL (Fin m) ℝ → ℂ) = R X F - R Y F
    have := R_add F.2 (X - Y) Y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right])

theorem dR_comm (X Y : Matrix (Fin m) (Fin m) ℝ) :
    dR X * dR Y - dR Y * dR X = dR (X * Y - Y * X) :=
  LinearMap.ext fun F => Subtype.ext (funext fun g => R_comm F.2 X Y g)

def dRc (Y : Matrix (Fin m) (Fin m) ℂ) : Module.End ℂ (smFun m) :=
  dR (reM Y) + Complex.I • dR (imM Y)

theorem I_smul_I_smul_R (Z : Module.End ℂ (smFun m)) :
    (Complex.I • (Complex.I • Z) : Module.End ℂ (smFun m)) = -Z := by
  ext F
  simp only [LinearMap.smul_apply, LinearMap.neg_apply, Submodule.coe_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul]

theorem dRc_add (X Y : Matrix (Fin m) (Fin m) ℂ) : dRc (X + Y) = dRc X + dRc Y := by
  simp only [dRc, reM_add, imM_add, dR_add, smul_add]
  abel

theorem dRc_smul (t : ℂ) (X : Matrix (Fin m) (Fin m) ℂ) : dRc (t • X) = t • dRc X := by
  simp only [dRc, reM_smul, imM_smul, sub_eq_add_neg, dR_add, ← neg_smul, dR_rsmul, smul_add]
  have ht : t = (t.re : ℂ) + t.im * Complex.I := (Complex.re_add_im t).symm
  conv_rhs => rw [ht]
  simp only [add_smul, mul_smul, I_smul_I_smul_R]
  push_cast
  match_scalars <;> ring_nf

theorem dRc_lie (X Y : Matrix (Fin m) (Fin m) ℂ) :
    dRc X * dRc Y - dRc Y * dRc X = dRc (X * Y - Y * X) := by
  have hXY : reM (X * Y - Y * X) = (reM X * reM Y - reM Y * reM X) -
      (imM X * imM Y - imM Y * imM X) := by
    rw [reM_sub, reM_mul, reM_mul]
    abel
  have hXY' : imM (X * Y - Y * X) = (reM X * imM Y - imM Y * reM X) +
      (imM X * reM Y - reM Y * imM X) := by
    rw [imM_sub, imM_mul, imM_mul]
    abel
  rw [dRc, dRc, dRc, hXY, hXY', dR_sub, dR_add, ← dR_comm (reM X) (reM Y),
    ← dR_comm (imM X) (imM Y), ← dR_comm (reM X) (imM Y), ← dR_comm (imM X) (reM Y)]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

instance instLieRingModuleSmFun : LieRingModule (Matrix (Fin m) (Fin m) ℂ) (smFun m) where
  bracket X F := dRc X F
  add_lie X Y F := by
    change dRc (X + Y) F = dRc X F + dRc Y F
    rw [dRc_add, LinearMap.add_apply]
  lie_add X F G := map_add (dRc X) F G
  leibniz_lie X Y F := by
    change dRc X (dRc Y F) = dRc (X * Y - Y * X) F + dRc Y (dRc X F)
    rw [← dRc_lie, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    abel

instance instLieModuleSmFun : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) (smFun m) where
  smul_lie t X F := by
    change dRc (t • X) F = t • dRc X F
    rw [dRc_smul, LinearMap.smul_apply]
  lie_smul t X F := map_smul (dRc X) t F

variable (m) in
def rD : UniversalEnvelopingAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ) →ₐ[ℂ] Module.End ℂ (smFun m) :=
  UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ (Matrix (Fin m) (Fin m) ℂ) (smFun m))

theorem rD_ι (Y : Matrix (Fin m) (Fin m) ℂ) (F : smFun m) :
    rD m (UniversalEnvelopingAlgebra.ι ℂ Y) F = dRc Y F := by
  simp [rD]
  rfl

end RD

theorem uea_ind_gen {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {P : UniversalEnvelopingAlgebra ℂ L → Prop}
    (halg : ∀ a : ℂ, P (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) a))
    (hι : ∀ x : L, P (UniversalEnvelopingAlgebra.ι ℂ x))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hadd : ∀ a b, P a → P b → P (a + b))
    (g : UniversalEnvelopingAlgebra ℂ L) : P g := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ L) g
  induction t using TensorAlgebra.induction with
  | algebraMap a => exact halg a
  | ι x => exact hι x
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

theorem smooth_comp_blkGL {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) :
    Smooth fun g : GL (Fin r) ℝ => V (blkGL r 1 g) := by
  let L : Mat r → Mat (r + 1) := fun M => toMat (blkHom r 1 (Matrix.of M))
  have hL : ContDiff ℝ ∞ L := by
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [L, toMat, blkHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    generalize finSumFinEquiv.symm i = x
    generalize finSumFinEquiv.symm j = y
    rcases x with a | a <;> rcases y with b | b
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      exact contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) a b
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact contDiff_const
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact contDiff_const
    · simp only [Matrix.fromBlocks_apply₂₂]
      exact contDiff_const
  have hmaps : Set.MapsTo L (unitSet r) (unitSet (r + 1)) := fun M hM => by
    show IsUnit (Matrix.of (toMat (blkHom r 1 (Matrix.of M))))
    exact hM.map (blkHom r 1)
  refine (hV.comp hL.contDiffOn hmaps).congr fun M hM => ?_
  show ext (fun g => V (blkGL r 1 g)) M = ext V (L M)
  unfold ext
  have hM' : IsUnit (Matrix.of M) := hM
  have hLM : IsUnit (Matrix.of (L M)) := hmaps hM
  rw [dite_eq_left hM', dite_eq_left hLM]
  show V (blkGL r 1 hM'.unit) = V hLM.unit
  congr 1
  apply Units.ext
  rfl

theorem reM_blkLie (Y : Matrix (Fin r) (Fin r) ℂ) :
    reM (blkLie r Y) = Selberg.Automorphic.Cusp.blkM (reM Y) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [reM, blkLie, KirLie.blkM]

theorem imM_blkLie (Y : Matrix (Fin r) (Fin r) ℂ) :
    imM (blkLie r Y) = Selberg.Automorphic.Cusp.blkM (imM Y) (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [imM, blkLie, KirLie.blkM]

theorem expGL_blk (X : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    expGL (t • Selberg.Automorphic.Cusp.blkM X (0 : Matrix (Fin 1) (Fin 1) ℝ)) =
      blkGL r 1 (expGL (t • X)) := by
  rw [← Selberg.Automorphic.Cusp.blkM_smul_left, ← blkG_expGL_left]
  exact Units.ext rfl

theorem R_blk (X : Matrix (Fin r) (Fin r) ℝ) (W : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin r) ℝ) :
    R (Selberg.Automorphic.Cusp.blkM X (0 : Matrix (Fin 1) (Fin 1) ℝ)) W (blkGL r 1 g) =
      R X (fun h => W (blkGL r 1 h)) g := by
  unfold R
  congr 1
  funext t
  rw [expGL_blk, ← map_mul]

def Fres (φ : Fn (r + 1)) : GL (Fin r) ℝ → ℂ := fun g => RS.whit φ (blkGL r 1 g, 1)

theorem smooth_Fres (m : whitSub r) : Smooth (Fres ((m : smoothSub (r + 1)) : Fn (r + 1))) :=
  smooth_comp_blkGL (smooth_whit (m : smoothSub (r + 1)).2 m.2 1)

def FresW (m : whitSub r) : smFun r := ⟨Fres ((m : smoothSub (r + 1)) : Fn (r + 1)), smooth_Fres m⟩

theorem kirAct_ι_whit (Z : Lg r) (m : whitSub r) :
    ((kirAct r (whitSub r) (UniversalEnvelopingAlgebra.ι ℂ Z) m : whitSub r) :
      smoothSub (r + 1)) = dLc Z m := by
  rw [kirAct_whitSub, kirAct_ι]

theorem FresW_kirAct (y : UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)) :
    ∀ m : whitSub r, FresW (kirAct r (whitSub r) (blkU r y) m) = rD r y (FresW m) := by
  induction y using uea_ind_gen with
  | halg a =>
    intro m
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    apply Subtype.ext
    funext g
    exact RS.whit_smul m.2 a _
  | hι Y =>
    intro m
    have hψ := (m : smoothSub (r + 1)).2
    have hW : RS.WhitOK (((m : smoothSub (r + 1)) : Fn (r + 1))) := m.2
    rw [blkU, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_comp, Function.comp_apply, rD_ι]
    apply Subtype.ext
    funext g
    show Fres (((kirAct r (whitSub r) (UniversalEnvelopingAlgebra.ι ℂ (blkLie r Y)) m :
        whitSub r) : smoothSub (r + 1)) : Fn (r + 1)) g =
      R (reM Y) (Fres ((m : smoothSub (r + 1)) : Fn (r + 1))) g +
        Complex.I • R (imM Y) (Fres ((m : smoothSub (r + 1)) : Fn (r + 1))) g
    rw [kirAct_ι_whit]
    unfold Fres
    have e : ((dLc (blkLie r Y) (m : smoothSub (r + 1)) : smoothSub (r + 1)) : Fn (r + 1)) =
        lieDeriv (reM (blkLie r Y)) ((m : smoothSub (r + 1)) : Fn (r + 1)) +
          Complex.I • lieDeriv (imM (blkLie r Y)) ((m : smoothSub (r + 1)) : Fn (r + 1)) := rfl
    rw [e, RS.whit_add (whitOK_lieDeriv hψ hW _)
      (RS.WhitOK.smul (whitOK_lieDeriv hψ hW _) _), RS.whit_smul (whitOK_lieDeriv hψ hW _),
      congrFun (whit_lieDeriv hψ hW 1 _) (blkGL r 1 g),
      congrFun (whit_lieDeriv hψ hW 1 _) (blkGL r 1 g), reM_blkLie, imM_blkLie, R_blk, R_blk,
      smul_eq_mul]
  | hmul a b ha hb =>
    intro m
    simp only [map_mul, Module.End.mul_apply]
    rw [ha, hb]
  | hadd a b ha hb =>
    intro m
    simp only [map_add, LinearMap.add_apply]
    rw [← ha, ← hb]
    apply Subtype.ext
    funext g
    exact RS.whit_add (kirAct r (whitSub r) (blkU r a) m).2
      (kirAct r (whitSub r) (blkU r b) m).2 _

def Dc (c : ℕ → ℂ) : Lg r →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
  Classical.choose (kirForm_one (r := r) c)

theorem Dc_spec (c : ℕ → ℂ) (ψ : smoothSub (r + 1)) (hW : RS.WhitOK (ψ : Fn (r + 1)))
    (hψ : ∀ k, 1 ≤ k → k ≤ r + 1 → casimir k (ψ : Fn (r + 1)) = c k • (ψ : Fn (r + 1)))
    (X : Lg r) :
    RS.whit ((kirAct r (smoothSub (r + 1)) (UniversalEnvelopingAlgebra.ι ℂ X) ψ :
      smoothSub (r + 1)) : Fn (r + 1)) (1, 1) =
    RS.whit ((kirAct r (smoothSub (r + 1)) (blkU r (Dc c X)) ψ : smoothSub (r + 1)) :
      Fn (r + 1)) (1, 1) :=
  Classical.choose_spec (kirForm_one (r := r) c) ψ hW hψ X

def adC (p : GL (Fin (r + 1)) ℝ) (X : Lg r) : Lg r :=
  (p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).map (fun x : ℝ => (x : ℂ)) * X *
    ((p⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).map (fun x : ℝ => (x : ℂ))

theorem reM_adC (p : GL (Fin (r + 1)) ℝ) (X : Lg r) :
    reM (adC p X) = (p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * reM X *
      ((p⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
  ext i j
  simp [reM, adC, Matrix.mul_apply, Complex.re_sum, Finset.sum_mul]

theorem imM_adC (p : GL (Fin (r + 1)) ℝ) (X : Lg r) :
    imM (adC p X) = (p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * imM X *
      ((p⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
  ext i j
  simp [imM, adC, Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

def rrS (p : GL (Fin (r + 1)) ℝ) (ψ : smoothSub (r + 1)) : smoothSub (r + 1) :=
  ⟨rightReal p (ψ : Fn (r + 1)), realSmooth_rightReal ψ.2 p⟩

theorem dLc_rightReal (p : GL (Fin (r + 1)) ℝ) (X : Lg r) (ψ : smoothSub (r + 1)) :
    ((dLc (adC p X) (rrS p ψ) : smoothSub (r + 1)) : Fn (r + 1)) =
      rightReal p ((dLc X ψ : smoothSub (r + 1)) : Fn (r + 1)) := by
  change lieDeriv (reM (adC p X)) (rightReal p (ψ : Fn (r + 1))) +
      Complex.I • lieDeriv (imM (adC p X)) (rightReal p (ψ : Fn (r + 1))) =
    rightReal p (lieDeriv (reM X) (ψ : Fn (r + 1)) +
      Complex.I • lieDeriv (imM X) (ψ : Fn (r + 1)))
  rw [reM_adC, imM_adC, ← rightReal_lieDeriv, ← rightReal_lieDeriv]
  rfl

theorem whit_at (φ : Fn (r + 1)) (hW : RS.WhitOK φ) (p : GL (Fin (r + 1)) ℝ) :
    RS.whit φ (p, 1) = RS.whit (rightReal p φ) (1, 1) := by
  have h := congrFun (whit_rightReal hW p 1) 1
  rw [h]
  simp [rTr]

def rrW (h : GL (Fin r) ℝ) (ψ : smoothSub (r + 1)) (hW : RS.WhitOK (ψ : Fn (r + 1))) :
    whitSub r :=
  ⟨rrS (blkGL r 1 h) ψ, RS.WhitOK.rightReal hW _⟩

theorem FresW_rrW (h : GL (Fin r) ℝ) (ψ : smoothSub (r + 1)) (hW : RS.WhitOK (ψ : Fn (r + 1))) :
    ((FresW (rrW h ψ hW) : smFun r) : GL (Fin r) ℝ → ℂ) =
      fun g => Fres (ψ : Fn (r + 1)) (g * h) := by
  funext g
  show RS.whit (rightReal (blkGL r 1 h) (ψ : Fn (r + 1))) (blkGL r 1 g, 1) =
    RS.whit (ψ : Fn (r + 1)) (blkGL r 1 (g * h), 1)
  have e := congrFun (whit_rightReal hW (blkGL r 1 h) 1) (blkGL r 1 g)
  rw [e, map_mul]
  rfl

theorem kirForm_two (c : ℕ → ℂ) (ψ : smoothSub (r + 1)) (hW : RS.WhitOK (ψ : Fn (r + 1)))
    (hψ : ∀ k, 1 ≤ k → k ≤ r + 1 → casimir k (ψ : Fn (r + 1)) = c k • (ψ : Fn (r + 1)))
    (X : Lg r) (h : GL (Fin r) ℝ) :
    RS.whit ((dLc X ψ : smoothSub (r + 1)) : Fn (r + 1)) (blkGL r 1 h, 1) =
      ((rD r (Dc c (adC (blkGL r 1 h) X)) (FresW (rrW h ψ hW)) : smFun r) :
        GL (Fin r) ℝ → ℂ) 1 := by
  set p := blkGL r 1 h with hpd
  have hWd : RS.WhitOK ((dLc X ψ : smoothSub (r + 1)) : Fn (r + 1)) :=
    RS.WhitOK.add (whitOK_lieDeriv ψ.2 hW _) (RS.WhitOK.smul (whitOK_lieDeriv ψ.2 hW _) _)
  have hW' : RS.WhitOK ((rrS p ψ : smoothSub (r + 1)) : Fn (r + 1)) := RS.WhitOK.rightReal hW p
  have hψ' : ∀ k, 1 ≤ k → k ≤ r + 1 → casimir k ((rrS p ψ : smoothSub (r + 1)) : Fn (r + 1)) =
      c k • ((rrS p ψ : smoothSub (r + 1)) : Fn (r + 1)) := by
    intro k hk1 hkn
    change casimir k (rightReal p (ψ : Fn (r + 1))) = c k • rightReal p (ψ : Fn (r + 1))
    rw [casimir_rightReal ψ.2 p hk1, hψ k hk1 hkn, rightReal_smul]
  rw [whit_at _ hWd p, ← dLc_rightReal, ← kirAct_ι, Dc_spec c (rrS p ψ) hW' hψ',
    ← FresW_kirAct]
  show RS.whit _ (1, 1) = RS.whit _ (blkGL r 1 1, 1)
  rw [map_one, kirAct_whitSub]
  rfl

section AdU

def adL (h : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℂ →ₗ⁅ℂ⁆ Matrix (Fin r) (Fin r) ℂ where
  toFun Y := ((h⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).map (fun x : ℝ => (x : ℂ)) * Y *
    (h : Matrix (Fin r) (Fin r) ℝ).map (fun x : ℝ => (x : ℂ))
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  map_lie' := by
    intro X Y
    set H := (h : Matrix (Fin r) (Fin r) ℝ).map (fun x : ℝ => (x : ℂ))
    set Hi := ((h⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).map (fun x : ℝ => (x : ℂ))
    have hHH : H * Hi = 1 := by
      have e := (Complex.ofRealHom.mapMatrix : Matrix (Fin r) (Fin r) ℝ →+* _).map_mul
        (h : Matrix (Fin r) (Fin r) ℝ) ((h⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at e
      exact e.symm
    have hc : ∀ Z : Matrix (Fin r) (Fin r) ℂ, H * (Hi * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, hHH, Matrix.one_mul]
    simp only [Ring.lie_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc]

def adU (h : GL (Fin r) ℝ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (adL h))

theorem adU_ι (h : GL (Fin r) ℝ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    adU h (UniversalEnvelopingAlgebra.ι ℂ Y) = UniversalEnvelopingAlgebra.ι ℂ (adL h Y) := by
  rw [adU, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem reM_adL (h : GL (Fin r) ℝ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    reM (adL h Y) = Ad h (reM Y) := by
  ext i j
  simp [reM, adL, Ad, Matrix.mul_apply, Complex.re_sum, Finset.sum_mul]

theorem imM_adL (h : GL (Fin r) ℝ) (Y : Matrix (Fin r) (Fin r) ℂ) :
    imM (adL h Y) = Ad h (imM Y) := by
  ext i j
  simp [imM, adL, Ad, Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

def rTrS (h : GL (Fin r) ℝ) : smFun r →ₗ[ℂ] smFun r where
  toFun F := ⟨rTr h F, smooth_rTr F.2 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rD_rTrS (h : GL (Fin r) ℝ) (y : UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)) :
    ∀ F : smFun r, rD r y (rTrS h F) = rTrS h (rD r (adU h y) F) := by
  induction y using uea_ind_gen with
  | halg a =>
    intro F
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | hι Y =>
    intro F
    rw [adU_ι, rD_ι, rD_ι]
    apply Subtype.ext
    change R (reM Y) (rTr h (F : GL (Fin r) ℝ → ℂ)) +
        Complex.I • R (imM Y) (rTr h (F : GL (Fin r) ℝ → ℂ)) =
      rTr h (R (reM (adL h Y)) F + Complex.I • R (imM (adL h Y)) F)
    rw [R_rTr, R_rTr, reM_adL, imM_adL]
    rfl
  | hmul a b ha hb =>
    intro F
    simp only [map_mul, Module.End.mul_apply]
    rw [hb, ha]
  | hadd a b ha hb =>
    intro F
    simp only [map_add, LinearMap.add_apply]
    rw [ha, hb]

theorem rD_rTr (h : GL (Fin r) ℝ) (y : UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ))
    (F : smFun r) :
    ((rD r y (rTrS h F) : smFun r) : GL (Fin r) ℝ → ℂ) 1 =
      ((rD r (adU h y) F : smFun r) : GL (Fin r) ℝ → ℂ) h := by
  rw [rD_rTrS]
  show ((rD r (adU h y) F : smFun r) : GL (Fin r) ℝ → ℂ) (1 * h) = _
  rw [one_mul]

end AdU

def kirOp (c : ℕ → ℂ) (X : Lg r) (F : smFun r) (h : GL (Fin r) ℝ) : ℂ :=
  ((rD r (adU h (Dc c (adC (blkGL r 1 h) X))) F : smFun r) : GL (Fin r) ℝ → ℂ) h

theorem kirForm_at (c : ℕ → ℂ) (ψ : smoothSub (r + 1)) (hW : RS.WhitOK (ψ : Fn (r + 1)))
    (hψ : ∀ k, 1 ≤ k → k ≤ r + 1 → casimir k (ψ : Fn (r + 1)) = c k • (ψ : Fn (r + 1)))
    (X : Lg r) (h : GL (Fin r) ℝ) :
    RS.whit ((dLc X ψ : smoothSub (r + 1)) : Fn (r + 1)) (blkGL r 1 h, 1) =
      kirOp c X (FresW ⟨ψ, hW⟩) h := by
  rw [kirForm_two c ψ hW hψ X h]
  have e : FresW (rrW h ψ hW) = rTrS h (FresW ⟨ψ, hW⟩) := by
    apply Subtype.ext
    rw [FresW_rrW]
    rfl
  rw [e, rD_rTr]
  rfl

section Coef

variable {n : ℕ}

theorem smooth_of_eq {V : GL (Fin n) ℝ → ℂ} {f : Mat n → ℂ} (hf : ContDiffOn ℝ ∞ f (unitSet n))
    (h : ∀ g : GL (Fin n) ℝ, V g = f (toMat (g : Matrix (Fin n) (Fin n) ℝ))) : Smooth V := by
  refine hf.congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  simp only [ext, hM', ↓reduceDIte]
  exact h _

theorem smooth_mulF {a b : GL (Fin n) ℝ → ℂ} (ha : Smooth a) (hb : Smooth b) :
    Smooth fun g => a g * b g :=
  smooth_of_eq (ha.mul hb) fun g => by
    show _ = ext a _ * ext b _
    rw [ext_toMat, ext_toMat]

theorem smooth_constF (z : ℂ) : Smooth fun _ : GL (Fin n) ℝ => z :=
  smooth_of_eq contDiffOn_const fun _ => rfl

theorem smooth_sumF {κ : Type*} (s : Finset κ) {V : κ → GL (Fin n) ℝ → ℂ}
    (hV : ∀ i, Smooth (V i)) : Smooth fun g => ∑ i ∈ s, V i g := by
  have h := smooth_sum s hV
  rwa [show (∑ i ∈ s, V i) = fun g => ∑ i ∈ s, V i g from
    funext fun g => Finset.sum_apply g s V] at h

theorem smooth_entry (a b : Fin n) :
    Smooth fun g : GL (Fin n) ℝ => (((g : Matrix (Fin n) (Fin n) ℝ) a b : ℝ) : ℂ) :=
  smooth_of_eq (f := fun M => ((M a b : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) a b)).contDiffOn
    fun _ => rfl

theorem contDiff_det {E : Mat n → Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ i j, ContDiff ℝ ∞ fun M => E M i j) : ContDiff ℝ ∞ fun M => (E M).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hE _ _)

theorem contDiffOn_invEntry (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun M : Mat n => (((Matrix.of M)⁻¹ a b : ℝ) : ℂ)) (unitSet n) := by
  have hd : ContDiff ℝ ∞ fun M : Mat n => (Matrix.of M).det :=
    contDiff_det fun i j => contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j
  have ha : ContDiff ℝ ∞ fun M : Mat n => (Matrix.of M).adjugate a b := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_det fun i j => ?_
    simp only [Matrix.updateRow_apply]
    by_cases hib : i = b
    · simp only [hib, ↓reduceIte]
      exact contDiff_const
    · simp only [hib, ↓reduceIte]
      exact contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j
  have e : (fun M : Mat n => (((Matrix.of M)⁻¹ a b : ℝ) : ℂ)) =
      fun M => ((((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate a b : ℝ) : ℂ) := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [e]
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((hd.contDiffOn.inv fun M hM =>
    ((Matrix.isUnit_iff_isUnit_det _).1 hM).ne_zero).mul ha.contDiffOn)

theorem smooth_invEntry (a b : Fin n) :
    Smooth fun g : GL (Fin n) ℝ =>
      ((((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b : ℝ) : ℂ) :=
  smooth_of_eq (contDiffOn_invEntry a b) fun g => by
    rw [Matrix.coe_units_inv]
    rfl

end Coef

section KirSum

def wU (w : List (Matrix (Fin r) (Fin r) ℝ)) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
  (w.map fun Y => UniversalEnvelopingAlgebra.ι ℂ (Y.map fun x : ℝ => (x : ℂ))).prod

theorem wU_append (w w' : List (Matrix (Fin r) (Fin r) ℝ)) : wU (w ++ w') = wU w * wU w' := by
  simp [wU, List.map_append, List.prod_append]

theorem wU_single (a b : Fin r) :
    wU [Matrix.single a b (1 : ℝ)] = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) := by
  simp only [wU, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem dRc_real (Y : Matrix (Fin r) (Fin r) ℝ) : dRc (Y.map fun x : ℝ => (x : ℂ)) = dR Y := by
  have h1 : reM (Y.map fun x : ℝ => (x : ℂ)) = Y := by
    ext i j
    simp [reM]
  have h2 : imM (Y.map fun x : ℝ => (x : ℂ)) = 0 := by
    ext i j
    simp [imM]
  rw [dRc, h1, h2, dR_zero, smul_zero, add_zero]

theorem rD_wU (w : List (Matrix (Fin r) (Fin r) ℝ)) (F : smFun r) :
    ((rD r (wU w) F : smFun r) : GL (Fin r) ℝ → ℂ) = Rw w F := by
  induction w with
  | nil =>
    show ((rD r 1 F : smFun r) : GL (Fin r) ℝ → ℂ) = F
    rw [map_one]
    rfl
  | cons Y w ih =>
    have e : wU (Y :: w) =
        UniversalEnvelopingAlgebra.ι ℂ (Y.map fun x : ℝ => (x : ℂ)) * wU w := rfl
    rw [e, map_mul, Module.End.mul_apply, rD_ι, dRc_real, dR_apply, ih]
    rfl

def PolyExp (A : GL (Fin r) ℝ → UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)) :
    Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (w : κ → List (Matrix (Fin r) (Fin r) ℝ))
    (m : κ → GL (Fin r) ℝ → ℂ), (∀ j, ∀ Y ∈ w j, ∃ a b, Y = Matrix.single a b 1) ∧
    (∀ j, Smooth (m j)) ∧ ∀ h, A h = ∑ j, m j h • wU (w j)

theorem PolyExp.congr {A B : GL (Fin r) ℝ → UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}
    (e : ∀ h, A h = B h) (hA : PolyExp A) : PolyExp B := by
  obtain ⟨κ, i, w, m, hw, hm, hA⟩ := hA
  exact ⟨κ, i, w, m, hw, hm, fun h => by rw [← e h]; exact hA h⟩

theorem polyExp_zero : PolyExp (r := r) fun _ => 0 :=
  ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, fun j => j.elim, fun j => j.elim,
    fun _ => by simp⟩

theorem polyExp_alg (a : ℂ) :
    PolyExp (r := r) fun _ => algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)) a :=
  ⟨Unit, inferInstance, fun _ => [], fun _ _ => a, fun _ _ h => (List.not_mem_nil h).elim,
    fun _ => smooth_constF a, fun _ => by simp [wU, Algebra.algebraMap_eq_smul_one]⟩

theorem PolyExp.add {A B : GL (Fin r) ℝ → UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}
    (hA : PolyExp A) (hB : PolyExp B) : PolyExp fun h => A h + B h := by
  obtain ⟨κ, _, w, m, hw, hm, hA⟩ := hA
  obtain ⟨κ', _, w', m', hw', hm', hB⟩ := hB
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim w w', Sum.elim m m', ?_, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [hw j, hw' j]
  · rintro (j | j)
    exacts [hm j, hm' j]
  · beta_reduce
    rw [Fintype.sum_sum_type, hA, hB]
    rfl

theorem PolyExp.smulF {A : GL (Fin r) ℝ → UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}
    {f : GL (Fin r) ℝ → ℂ} (hf : Smooth f) (hA : PolyExp A) : PolyExp fun h => f h • A h := by
  obtain ⟨κ, _, w, m, hw, hm, hA⟩ := hA
  refine ⟨κ, inferInstance, w, fun j h => f h * m j h, hw, fun j => smooth_mulF hf (hm j),
    fun h => ?_⟩
  beta_reduce
  rw [hA, Finset.smul_sum]
  simp only [smul_smul]

theorem PolyExp.mul {A B : GL (Fin r) ℝ → UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}
    (hA : PolyExp A) (hB : PolyExp B) : PolyExp fun h => A h * B h := by
  obtain ⟨κ, _, w, m, hw, hm, hA⟩ := hA
  obtain ⟨κ', _, w', m', hw', hm', hB⟩ := hB
  refine ⟨κ × κ', inferInstance, fun j => w j.1 ++ w' j.2, fun j h => m j.1 h * m' j.2 h,
    ?_, ?_, fun h => ?_⟩
  · rintro ⟨j, j'⟩ Y hY
    rcases List.mem_append.1 hY with hY | hY
    exacts [hw j Y hY, hw' j' Y hY]
  · rintro ⟨j, j'⟩
    exact smooth_mulF (hm j) (hm' j')
  · beta_reduce
    rw [hA, hB, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [wU_append, smul_mul_smul_comm]

theorem PolyExp.sum {α : Type*} (s : Finset α)
    {A : α → GL (Fin r) ℝ → UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)}
    (hA : ∀ a ∈ s, PolyExp (A a)) : PolyExp fun h => ∑ a ∈ s, A a h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact PolyExp.congr (fun _ => Finset.sum_empty.symm) polyExp_zero
  | insert a s ha ih =>
    refine PolyExp.congr (fun h => (Finset.sum_insert ha).symm)
      (PolyExp.add (hA a (Finset.mem_insert_self a s)) (ih fun b hb => hA b ?_))
    exact Finset.mem_insert_of_mem hb

theorem polyExp_ι {M : GL (Fin r) ℝ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, Smooth fun h => M h a b) :
    PolyExp fun h => UniversalEnvelopingAlgebra.ι ℂ (M h) := by
  refine ⟨Fin r × Fin r, inferInstance, fun j => [Matrix.single j.1 j.2 1],
    fun j h => M h j.1 j.2, fun j Y hY => ⟨j.1, j.2, List.mem_singleton.1 hY⟩,
    fun j => hM j.1 j.2, fun h => ?_⟩
  beta_reduce
  conv_lhs => rw [Matrix.matrix_eq_sum_single (M h)]
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wU_single, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem smooth_adL (Y : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
    Smooth fun h : GL (Fin r) ℝ => adL h Y a b := by
  change Smooth fun h : GL (Fin r) ℝ =>
    (((h⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).map (fun x : ℝ => (x : ℂ)) * Y *
      (h : Matrix (Fin r) (Fin r) ℝ).map (fun x : ℝ => (x : ℂ))) a b
  simp only [Matrix.mul_apply, Matrix.map_apply]
  exact smooth_sumF _ fun j => smooth_mulF (smooth_sumF _ fun i =>
    smooth_mulF (smooth_invEntry a i) (smooth_constF _)) (smooth_entry j b)

theorem smooth_adC (X : Lg r) (a b : Fin (r + 1)) :
    Smooth fun h : GL (Fin r) ℝ => adC (blkGL r 1 h) X a b := by
  simp only [adC, Matrix.mul_apply, Matrix.map_apply]
  exact smooth_sumF _ fun j => smooth_mulF (smooth_sumF _ fun i =>
    smooth_mulF (smooth_comp_blkGL (smooth_entry a i)) (smooth_constF _))
    (smooth_comp_blkGL (smooth_invEntry j b))

theorem polyExp_adU (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ)) :
    PolyExp fun h => adU h u := by
  induction u using uea_ind_gen with
  | halg a => exact PolyExp.congr (fun h => ((adU h).commutes a).symm) (polyExp_alg a)
  | hι Y => exact PolyExp.congr (fun h => (adU_ι h Y).symm) (polyExp_ι fun a b => smooth_adL Y a b)
  | hmul a b ha hb => exact PolyExp.congr (fun h => (map_mul (adU h) a b).symm) (ha.mul hb)
  | hadd a b ha hb => exact PolyExp.congr (fun h => (map_add (adU h) a b).symm) (ha.add hb)

theorem kirOp_sum (c : ℕ → ℂ) (X : Lg r) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → List (Matrix (Fin r) (Fin r) ℝ))
      (m : κ → GL (Fin r) ℝ → ℂ), (∀ j, ∀ Y ∈ w j, ∃ a b, Y = Matrix.single a b 1) ∧
      (∀ j, Smooth (m j)) ∧
      ∀ F : smFun r, ∀ h : GL (Fin r) ℝ, kirOp c X F h = ∑ j, m j h * Rw (w j) F h := by
  have e : ∀ h : GL (Fin r) ℝ, ∑ a, ∑ b, adC (blkGL r 1 h) X a b •
      adU h (Dc c (Matrix.single a b 1)) = adU h (Dc c (adC (blkGL r 1 h) X)) := by
    intro h
    conv_rhs => rw [Matrix.matrix_eq_sum_single (adC (blkGL r 1 h) X)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← map_smul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  obtain ⟨κ, _, w, m, hw, hm, hA⟩ := PolyExp.congr e (PolyExp.sum _ fun a _ =>
    PolyExp.sum _ fun b _ => PolyExp.smulF (smooth_adC X a b) (polyExp_adU _))
  beta_reduce at hA
  refine ⟨κ, inferInstance, w, m, hw, hm, fun F h => ?_⟩
  unfold kirOp
  rw [hA h, map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, rD_wU, smul_eq_mul]

end KirSum

end Selberg.Automorphic.Arch.KirLie
