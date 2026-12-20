module

public import SelbergOrthogonality.Automorphic.Arch.CasK
public import SelbergOrthogonality.Automorphic.Arch.RSArchTate
public import SelbergOrthogonality.Automorphic.Arch.RSKFin
public import SelbergOrthogonality.Automorphic.Arch.BFunWhit
public import SelbergOrthogonality.Automorphic.Arch.KirFormula
public import SelbergOrthogonality.Automorphic.Arch.MellinA

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix
open scoped ENNReal ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

abbrev Wl (r : ℕ) := List (Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)

def muR (r : ℕ) : Measure ((Fin r → ℝ) × Ksub r) :=
  (iwMeas r).withDensity fun p => ENNReal.ofReal (Real.exp (-rhoB p.1))

def kirN (F : GL (Fin (r + 1)) ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun p : (Fin r → ℝ) × Ksub r => F (blkGL r 1 (iwPt p))) 2
    ((iwMeas r).withDensity fun p => ENNReal.ofReal (Real.exp (-rhoB p.1)))

def ZEig (c : ℕ → ℂ) (F : GL (Fin (r + 1)) ℝ → ℂ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ r + 1 → casR k F = c k • F

structure KClass (ε : ℂ) (c : ℕ → ℂ) (F : GL (Fin (r + 1)) ℝ → ℂ) : Prop where
  smooth : Smooth F
  whit : Whit ε F
  zeig : ZEig c F
  fin : ∀ w : Wl r, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g, kirN (rTr g (Rw w F)) ≤ B

def eWord {L : ℕ} (π : Fin L → Fin (r + 1) × Fin (r + 1)) : Wl r :=
  List.ofFn fun q => Matrix.single (π q).1 (π q).2 (1 : ℝ)

open scoped Classical in
def eW (r L : ℕ) : Finset (Wl r) :=
  (Finset.range (L + 1)).biUnion fun n => Finset.univ.image (eWord (r := r) (L := n))

section Alg

variable {n : ℕ}

theorem Rw_app (v w : List (Matrix (Fin n) (Fin n) ℝ)) (V : GL (Fin n) ℝ → ℂ) :
    Rw (v ++ w) V = Rw v (Rw w V) := by
  simp only [Rw, List.foldr_append]

theorem Rw_smul (c : ℂ) (V : GL (Fin n) ℝ → ℂ) (w : List (Matrix (Fin n) (Fin n) ℝ)) :
    Rw w (c • V) = c • Rw w V := by
  induction w with
  | nil => rfl
  | cons X w ih => rw [Rw_cons, Rw_cons, ih, R_smul_fun]

theorem Rw_sub {V V' : GL (Fin n) ℝ → ℂ} (hV : Smooth V) (hV' : Smooth V')
    (w : List (Matrix (Fin n) (Fin n) ℝ)) : Rw w (V - V') = Rw w V - Rw w V' := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    rw [Rw_cons, Rw_cons, Rw_cons, ih, sub_eq_add_neg, sub_eq_add_neg,
      R_add_fun (smooth_Rw hV w) (by simpa using smooth_smul (-1) (smooth_Rw hV' w)),
      show -Rw w V' = (-1 : ℂ) • Rw w V' by simp, R_smul_fun]
    simp

theorem rTr_one (V : GL (Fin n) ℝ → ℂ) : rTr 1 V = V := by
  funext g
  simp [rTr]

theorem rTr_smul (c : ℂ) (h : GL (Fin n) ℝ) (V : GL (Fin n) ℝ → ℂ) :
    rTr h (c • V) = c • rTr h V := rfl

theorem rTr_sub (h : GL (Fin n) ℝ) (V V' : GL (Fin n) ℝ → ℂ) :
    rTr h (V - V') = rTr h V - rTr h V' := rfl

theorem casR_eq_rD {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (k : ℕ) :
    casR k V = ((KirLie.rD (r + 1) (KirLie.gel r k) ⟨V, hV⟩ : KirLie.smFun (r + 1)) :
      GL (Fin (r + 1)) ℝ → ℂ) := by
  have e : KirLie.gel r k = ∑ i : Fin k → Fin (r + 1), KirLie.wU (casWord k i) := by
    unfold KirLie.gel
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [KirLie.wU, casWord, List.map_ofFn]
    congr 1
    congr 1
    funext q
    simp only [Function.comp_apply]
    congr 1
    ext a b
    simp only [Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [e, map_sum, LinearMap.sum_apply, Submodule.coe_sum, casR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [KirLie.rD_wU]

theorem casR_R {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (k : ℕ)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : casR k (R X V) = R X (casR k V) := by
  have hRV := smooth_R hV X
  have e1 : (⟨R X V, hRV⟩ : KirLie.smFun (r + 1)) = KirLie.rD (r + 1) (KirLie.wU [X]) ⟨V, hV⟩ :=
    Subtype.ext (by rw [KirLie.rD_wU]; rfl)
  have hc : KirLie.gel r k * KirLie.wU [X] = KirLie.wU [X] * KirLie.gel r k :=
    ((Subalgebra.mem_center_iff.mp (KirLie.gel_mem (n := r) k)) (KirLie.wU [X])).symm
  rw [casR_eq_rD hRV, e1, ← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply,
    KirLie.rD_wU, casR_eq_rD hV]
  rfl

theorem casR_Rw {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (k : ℕ) (w : Wl r) :
    casR k (Rw w V) = Rw w (casR k V) := by
  induction w with
  | nil => rfl
  | cons X w ih => rw [Rw_cons, Rw_cons, casR_R (smooth_Rw hV w), ih]

theorem zeig_Rw {c : ℕ → ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (h : ZEig c V)
    (w : Wl r) : ZEig c (Rw w V) := fun k h1 h2 => by
  rw [casR_Rw hV, h k h1 h2, Rw_smul]

theorem zeig_rTr {c : ℕ → ℂ} {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (h : ZEig c V)
    (g : GL (Fin (r + 1)) ℝ) : ZEig c (rTr g V) := fun k h1 h2 => by
  rw [casR_rTr hV, h k h1 h2, rTr_smul]

end Alg

section Rk

def rk (u : Wl r) (F : GL (Fin (r + 1)) ℝ → ℂ) (p : (Fin r → ℝ) × Ksub r) : ℂ :=
  Rw u (rTr (blkGL r 1 (p.2 : GL (Fin r) ℝ)) F) (diagGL (Fin.snoc (α := fun _ => ℝ) p.1 0))

def cf (u : Wl r) (h : GL (Fin (r + 1)) ℝ) (π : Fin u.length → Fin (r + 1) × Fin (r + 1)) : ℝ :=
  ∏ q, Ad h (u.get q) (π q).1 (π q).2

theorem blk_iwPt (p : (Fin r → ℝ) × Ksub r) :
    blkGL r 1 (iwPt p) =
      diagGL (Fin.snoc (α := fun _ => ℝ) p.1 0) * blkGL r 1 (p.2 : GL (Fin r) ℝ) := by
  rw [iwPt, map_mul, blkGL_expDiag]

theorem rk_nil (F : GL (Fin (r + 1)) ℝ → ℂ) (p : (Fin r → ℝ) × Ksub r) :
    rk [] F p = F (blkGL r 1 (iwPt p)) := by
  rw [blk_iwPt]
  rfl

theorem rk_expand {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (u : Wl r)
    (p : (Fin r → ℝ) × Ksub r) :
    rk u F p = ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1),
      (cf u (blkGL r 1 (p.2 : GL (Fin r) ℝ)) π : ℂ) * Rw (eWord π) F (blkGL r 1 (iwPt p)) := by
  have hm : u.map (Ad (blkGL r 1 (p.2 : GL (Fin r) ℝ))) =
      List.ofFn fun q => Ad (blkGL r 1 (p.2 : GL (Fin r) ℝ)) (u.get q) := by
    conv_lhs => rw [← List.ofFn_get u]
    rw [List.map_ofFn]
    rfl
  rw [rk, Rw_rTr, rTr, ← blk_iwPt, hm, Rw_expand hF, Finset.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, cf, eWord]

theorem continuous_Ad_entry (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (c d : Fin (r + 1)) :
    Continuous fun h : GL (Fin (r + 1)) ℝ => Ad h X c d := by
  have h1 : Continuous fun h : GL (Fin (r + 1)) ℝ => ((h⁻¹ : GL (Fin (r + 1)) ℝ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := Units.continuous_coe_inv
  have h2 : Continuous fun h : GL (Fin (r + 1)) ℝ => (h : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
    Units.continuous_val
  exact (((h1.matrix_mul continuous_const).matrix_mul h2)).matrix_elem c d

theorem continuous_rk {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (u : Wl r) :
    Continuous (rk u F) := by
  rw [show rk u F = fun p => _ from funext (rk_expand hF u)]
  refine continuous_finsetSum _ fun π _ => Continuous.mul ?_ ?_
  · refine Complex.continuous_ofReal.comp (continuous_finsetProd _ fun q _ => ?_)
    exact (continuous_Ad_entry _ _ _).comp
      ((continuous_blkGL r 1).comp (continuous_subtype_val.comp continuous_snd))
  · exact (smooth_Rw hF _).continuous.comp ((continuous_blkGL r 1).comp (continuous_iwPt r))

theorem rk_sub {F F' : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (hF' : Smooth F') (u : Wl r)
    (p : (Fin r → ℝ) × Ksub r) : rk u (F - F') p = rk u F p - rk u F' p := by
  rw [rk, rk, rk, rTr_sub, Rw_sub (smooth_rTr hF _) (smooth_rTr hF' _)]
  rfl

end Rk

section Bound

variable {n : ℕ}

theorem abs_ent_le_one {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) (a b : Fin n) :
    |(k : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
  have h1 := congrFun (congrFun (show (k : Matrix (Fin n) (Fin n) ℝ)ᵀ * k = 1 from hk) b) b
  simp only [mul_apply, transpose_apply, one_apply_eq] at h1
  rw [← sq_le_one_iff_abs_le_one, ← h1, sq]
  exact single_le_sum (f := fun c => (k : Matrix (Fin n) (Fin n) ℝ) c b *
    (k : Matrix (Fin n) (Fin n) ℝ) c b) (fun c _ => mul_self_nonneg _) (mem_univ a)

theorem abs_ent_inv_le_one {k : GL (Fin n) ℝ} (hk : k ∈ Ksub n) (a b : Fin n) :
    |((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
  rw [Matrix.coe_units_inv,
    Matrix.inv_eq_left_inv (show (k : Matrix (Fin n) (Fin n) ℝ)ᵀ * k = 1 from hk), transpose_apply]
  exact abs_ent_le_one hk b a

def nrm1 (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ a, ∑ b, |X a b|

theorem nrm1_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ nrm1 X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem abs_Ad_le {h : GL (Fin n) ℝ} (hh : h ∈ Ksub n) (X : Matrix (Fin n) (Fin n) ℝ)
    (c d : Fin n) : |Ad h X c d| ≤ nrm1 X := by
  have e : Ad h X c d = ∑ a, ∑ b, ((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) c a * X a b *
      (h : Matrix (Fin n) (Fin n) ℝ) b d := by
    simp only [Ad, mul_apply, sum_mul]
    rw [Finset.sum_comm]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := abs_ent_inv_le_one hh c a
  have h2 := abs_ent_le_one hh b d
  calc |((h⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) c a| * |X a b| *
        |(h : Matrix (Fin n) (Fin n) ℝ) b d| ≤ 1 * |X a b| * 1 := by gcongr
    _ = |X a b| := by ring

def Mw (u : List (Matrix (Fin n) (Fin n) ℝ)) : ℝ := (u.map nrm1).prod

theorem Mw_nonneg (u : List (Matrix (Fin n) (Fin n) ℝ)) : 0 ≤ Mw u :=
  List.prod_nonneg fun x hx => by
    obtain ⟨X, -, rfl⟩ := List.mem_map.mp hx
    exact nrm1_nonneg X

theorem blk_mem_Ksub' {k : GL (Fin r) ℝ} (hk : k ∈ Ksub r) : blkGL r 1 k ∈ Ksub (r + 1) := by
  have ht : (blkHom r 1 (k : Matrix (Fin r) (Fin r) ℝ))ᵀ =
      blkHom r 1 ((k : Matrix (Fin r) (Fin r) ℝ)ᵀ) := by
    simp [blkHom, Matrix.fromBlocks_transpose]
  have hk' : (k : Matrix (Fin r) (Fin r) ℝ)ᵀ * (k : Matrix (Fin r) (Fin r) ℝ) = 1 := hk
  show (blkHom r 1 (k : Matrix (Fin r) (Fin r) ℝ))ᵀ * blkHom r 1 (k : Matrix (Fin r) (Fin r) ℝ) = 1
  rw [ht, ← map_mul, hk', map_one]

theorem abs_cf_le (u : Wl r) {h : GL (Fin (r + 1)) ℝ} (hh : h ∈ Ksub (r + 1))
    (π : Fin u.length → Fin (r + 1) × Fin (r + 1)) : |cf u h π| ≤ Mw u := by
  have e : Mw u = ∏ q : Fin u.length, nrm1 (u.get q) := by
    rw [Mw]
    conv_lhs => rw [← List.ofFn_get u]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [cf, Finset.abs_prod, e]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun q _ => abs_Ad_le hh _ _ _

theorem norm_rk_le {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (u : Wl r)
    (p : (Fin r → ℝ) × Ksub r) :
    ‖rk u F p‖ ≤ Mw u * ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1),
      ‖Rw (eWord π) F (blkGL r 1 (iwPt p))‖ := by
  rw [rk_expand hF, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun π _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_cf_le u (blk_mem_Ksub' p.2.2) π) (norm_nonneg _)

end Bound

section L2

theorem eWord_inj {L : ℕ} : Function.Injective (eWord (r := r) (L := L)) := by
  intro π π' h
  have h2 := List.ofFn_injective h
  funext q
  have e := congrFun (congrFun (congrFun h2 q) (π q).1) (π q).2
  simp only [Matrix.single_apply, and_self, ↓reduceIte] at e
  by_contra hne
  have : ¬ ((π' q).1 = (π q).1 ∧ (π' q).2 = (π q).2) := fun ⟨h1, h3⟩ => hne (Prod.ext h1.symm h3.symm)
  rw [ite_eq_right this] at e
  exact one_ne_zero e

theorem sum_eWord_le (f : Wl r → ℝ≥0∞) {n L : ℕ} (hn : n ≤ L) :
    ∑ π : Fin n → Fin (r + 1) × Fin (r + 1), f (eWord π) ≤ ∑ e ∈ eW r L, f e := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := eWord) (fun π _ π' _ h => eWord_inj h)]
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp he
  simp only [eW, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨n, Nat.lt_succ_of_le hn, π, Finset.mem_univ _, rfl⟩

theorem aesm_blk {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (μ : Measure ((Fin r → ℝ) × Ksub r)) :
    AEStronglyMeasurable (fun p : (Fin r → ℝ) × Ksub r => F (blkGL r 1 (iwPt p))) μ :=
  (hF.continuous.comp ((continuous_blkGL r 1).comp (continuous_iwPt r))).aestronglyMeasurable

theorem eLpNorm_rk_le {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (u : Wl r) :
    eLpNorm (rk u F) 2 (muR r) ≤ ENNReal.ofReal (Mw u) *
      ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1), kirN (Rw (eWord π) F) := by
  set G : (Fin r → ℝ) × Ksub r → ℝ :=
    fun p => Mw u * ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1),
      ‖Rw (eWord π) F (blkGL r 1 (iwPt p))‖ with hGdef
  have h1 : eLpNorm (rk u F) 2 (muR r) ≤ eLpNorm G 2 (muR r) := by
    refine eLpNorm_mono (continuous_rk hF u).aestronglyMeasurable fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Mw_nonneg u)
      (sum_nonneg fun _ _ => norm_nonneg _))]
    exact norm_rk_le hF u p
  refine h1.trans ?_
  have hG : G = (Mw u) • ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1),
      fun p : (Fin r → ℝ) × Ksub r => ‖Rw (eWord π) F (blkGL r 1 (iwPt p))‖ := by
    funext p
    simp [hGdef, Finset.sum_apply]
  rw [hG, eLpNorm_const_smul, Real.enorm_eq_ofReal (Mw_nonneg u)]
  refine mul_le_mul_right ((eLpNorm_sum_le (by norm_num)).trans (sum_le_sum fun π _ => ?_)) _
  rw [eLpNorm_norm _ (aesm_blk (smooth_Rw hF _) _)]
  rfl

theorem eLpNorm_rk_le_eW {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (u : Wl r) {L : ℕ}
    (hL : u.length ≤ L) :
    eLpNorm (rk u F) 2 (muR r) ≤ ENNReal.ofReal (Mw u) * ∑ e ∈ eW r L, kirN (Rw e F) :=
  (eLpNorm_rk_le hF u).trans (mul_le_mul_right (sum_eWord_le (fun e => kirN (Rw e F)) hL) _)

theorem sum_kirN_ne_top {F : GL (Fin (r + 1)) ℝ → ℂ} (hfin : ∀ w : Wl r, kirN (Rw w F) ≠ ⊤)
    (L : ℕ) : ∑ e ∈ eW r L, kirN (Rw e F) ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun e _ => hfin e

end L2

section Absorb

def Eu (l : Fin r) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.single l.castSucc l.succ 1

def αy (y : Fin r → ℝ) : Fin r → ℝ := (SmatEquiv r).symm y

theorem Smat_αy (y : Fin r → ℝ) : (Smat r).mulVec (αy y) = y := by
  rw [αy, ← SmatEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem snoc_eq_rootPt (y : Fin r → ℝ) : Fin.snoc (α := fun _ => ℝ) y 0 = rootPt 0 (αy y) := by
  simp only [rootPt, zero_add, Smat_αy]

theorem snoc_sub (y : Fin r → ℝ) (l : Fin r) :
    Fin.snoc (α := fun _ => ℝ) y 0 l.castSucc - Fin.snoc (α := fun _ => ℝ) y 0 l.succ = αy y l := by
  rw [snoc_eq_rootPt, rootPt_sub]

theorem sum_eq_nl (y : Fin r → ℝ) : ∑ i, y i = ∑ l, nl l * αy y l := by
  conv_lhs => rw [← Smat_αy y]
  simp only [Matrix.mulVec, dotProduct, Smat, Matrix.of_apply, nl, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem continuous_αy : Continuous (αy (r := r)) := (SmatEquiv r).symm.continuous

theorem strictUpper_Eu (l : Fin r) : StrictUpper (Eu l) := fun a b hab => by
  simp only [Eu, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact absurd hab (not_le.mpr Fin.castSucc_lt_succ)
  · rfl

theorem rk_Eu {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (hW : Whit ε F) (l : Fin r)
    (u : Wl r) (p : (Fin r → ℝ) × Ksub r) :
    rk (Eu l :: u) F p = ε * Real.exp (αy p.1 l) * rk u F p := by
  have hV := smooth_Rw (smooth_rTr hF (blkGL r 1 (p.2 : GL (Fin r) ℝ))) u
  have hWV := whit_Rw (whit_rTr hW (blkGL r 1 (p.2 : GL (Fin r) ℝ))) u
  have hz := snoc_sub p.1 l
  rw [rk, Rw_cons, R_upper hV hWV (strictUpper_Eu l)]
  congr 2
  rw [Finset.sum_eq_single l]
  · simp only [Eu, Matrix.single_apply, and_self, ↓reduceIte, mul_one, hz]
  · intro l' _ hl'
    have hl'' : l ≠ l' := Ne.symm hl'
    simp [Eu, hl'']
  · simp

theorem rk_rep {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (hW : Whit ε F) (l : Fin r)
    (N : ℕ) (u : Wl r) (p : (Fin r → ℝ) × Ksub r) :
    rk (List.replicate N (Eu l) ++ u) F p = (ε * Real.exp (αy p.1 l)) ^ N * rk u F p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.cons_append, rk_Eu hF hW, ih, pow_succ]
    ring

def wAb (N : ℕ) (ls : List (Fin r)) : Wl r := ls.flatMap fun l => List.replicate N (Eu l)

theorem rk_wA {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) (hW : Whit ε F) (N : ℕ)
    (ls : List (Fin r)) (u : Wl r) (p : (Fin r → ℝ) × Ksub r) :
    rk (wAb N ls ++ u) F p = (ls.map fun l => (ε * Real.exp (αy p.1 l)) ^ N).prod * rk u F p := by
  induction ls with
  | nil => simp [wAb]
  | cons l ls ih =>
    rw [wAb, List.flatMap_cons, List.append_assoc, rk_rep hF hW, ← wAb, ih, List.map_cons,
      List.prod_cons]
    ring

theorem length_wA (N : ℕ) (T : Finset (Fin r)) : (wAb N T.toList).length ≤ N * r := by
  rw [wAb, List.length_flatMap]
  simp only [List.length_replicate, List.map_const', List.sum_replicate, Finset.length_toList,
    smul_eq_mul]
  calc T.card * N ≤ r * N := Nat.mul_le_mul_right _ (by simpa using T.card_le_univ)
    _ = N * r := Nat.mul_comm _ _

theorem norm_rk_wA {ε : ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hε0 : ε ≠ 0) (hF : Smooth F)
    (hW : Whit ε F) (N : ℕ) (T : Finset (Fin r)) (u : Wl r) (p : (Fin r → ℝ) × Ksub r) :
    ‖rk u F p‖ * ∏ l ∈ T, Real.exp (N * αy p.1 l) =
      ((‖ε‖ ^ N)⁻¹) ^ T.card * ‖rk (wAb N T.toList ++ u) F p‖ := by
  rw [rk_wA hF hW, Finset.prod_map_toList, norm_mul, norm_prod]
  have hε : 0 < ‖ε‖ := norm_pos_iff.mpr hε0
  have e : ∀ l ∈ T, ‖(ε * (Real.exp (αy p.1 l) : ℂ)) ^ N‖ = ‖ε‖ ^ N * Real.exp (N * αy p.1 l) := by
    intro l _
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_pow, one_mul]
  ring

end Absorb

section Est

theorem exp_le_sum_powerset (α b : Fin r → ℝ) {N : ℕ} (hb0 : ∀ l, 0 ≤ b l) (hbN : ∀ l, b l ≤ N) :
    Real.exp (∑ l, b l * α l) ≤
      ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ∏ l ∈ T, Real.exp (N * α l) := by
  rw [← Finset.prod_one_add, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun l _ => ?_
  rcases le_total (α l) 0 with h | h
  · have : Real.exp (b l * α l) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hb0 l) h)
    linarith [Real.exp_pos (N * α l)]
  · have : Real.exp (b l * α l) ≤ Real.exp (N * α l) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hbN l) h)
    linarith

theorem lint_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := 2) (q := 2) (r := 1) (μ := μ)
    hf.enorm.aestronglyMeasurable hg.enorm.aestronglyMeasurable
  have e1 : eLpNorm ((fun x => ‖f x‖ₑ) * fun x => ‖g x‖ₑ) 1 μ = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hf.enorm.mul hg.enorm).aestronglyMeasurable]
    rfl
  rw [e1, eLpNorm_enorm _ hf, eLpNorm_enorm _ hg] at h
  exact h

def cT (ε : ℂ) (N : ℕ) (a a' : Wl r) (T : Finset (Fin r)) : ℝ≥0∞ :=
  ENNReal.ofReal (((‖ε‖ ^ N)⁻¹) ^ T.card) * ENNReal.ofReal (Mw (wAb N T.toList ++ a)) *
    ENNReal.ofReal (Mw a')

def Cst (ε : ℂ) (N : ℕ) (a a' : Wl r) : ℝ≥0∞ :=
  ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, cT ε N a a' T

theorem Cst_ne_top (ε : ℂ) (N : ℕ) (a a' : Wl r) : Cst ε N a a' ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => by simp [cT, ENNReal.mul_ne_top]

theorem est {ε : ℂ} (hε0 : ε ≠ 0) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hWw : Whit ε W) (hW' : Smooth W') (a a' : Wl r) (N : ℕ) (b : Fin r → ℝ)
    (hb0 : ∀ l, 0 ≤ b l) (hbN : ∀ l, b l ≤ N) {L : ℕ} (hL : a.length + N * r ≤ L)
    (hL' : a'.length ≤ L) :
    ∫⁻ p, ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ * ENNReal.ofReal (Real.exp (∑ l, b l * αy p.1 l)) ∂muR r ≤
      Cst ε N a a' * (∑ e ∈ eW r L, kirN (Rw e W)) * (∑ e ∈ eW r L, kirN (Rw e W')) := by
  have hc := continuous_rk hW a
  have hc' := continuous_rk hW' a'
  calc ∫⁻ p, ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ * ENNReal.ofReal (Real.exp (∑ l, b l * αy p.1 l)) ∂muR r
      ≤ ∫⁻ p, ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
          ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ *
            ENNReal.ofReal (∏ l ∈ T, Real.exp (N * αy p.1 l)) ∂muR r := by
        refine lintegral_mono fun p => ?_
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
          (fun T _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_sum_powerset _ b hb0 hbN)) _
    _ = ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ∫⁻ p, ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ *
            ENNReal.ofReal (∏ l ∈ T, Real.exp (N * αy p.1 l)) ∂muR r := by
        refine lintegral_finsetSum' _ fun T _ => ?_
        refine (((hc.measurable.enorm.mul hc'.measurable.enorm).mul ?_)).aemeasurable
        exact (ENNReal.continuous_ofReal.comp (continuous_finsetProd _ fun l _ =>
          Real.continuous_exp.comp (continuous_const.mul
            ((continuous_apply l).comp (continuous_αy.comp continuous_fst))))).measurable
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ENNReal.ofReal (((‖ε‖ ^ N)⁻¹) ^ T.card) *
          (eLpNorm (rk (wAb N T.toList ++ a) W) 2 (muR r) * eLpNorm (rk a' W') 2 (muR r)) := by
        refine sum_le_sum fun T _ => ?_
        have e : ∀ p, ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ *
            ENNReal.ofReal (∏ l ∈ T, Real.exp (N * αy p.1 l)) =
            ENNReal.ofReal (((‖ε‖ ^ N)⁻¹) ^ T.card) *
              (‖rk (wAb N T.toList ++ a) W p‖ₑ * ‖rk a' W' p‖ₑ) := by
          intro p
          have h1 := norm_rk_wA hε0 hW hWw N T a p
          have hc0 : 0 ≤ ((‖ε‖ ^ N)⁻¹) ^ T.card := by positivity
          simp only [← ofReal_norm]
          rw [mul_right_comm, ← ENNReal.ofReal_mul (norm_nonneg _), h1, ENNReal.ofReal_mul hc0,
            mul_assoc]
        rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lint_mul_le (continuous_rk hW _).aestronglyMeasurable
          hc'.aestronglyMeasurable) _
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, cT ε N a a' T *
          (∑ e ∈ eW r L, kirN (Rw e W)) * (∑ e ∈ eW r L, kirN (Rw e W')) := by
        refine sum_le_sum fun T _ => ?_
        have h1 := eLpNorm_rk_le_eW hW (wAb N T.toList ++ a) (L := L)
          (by rw [List.length_append]; have := length_wA N T; omega)
        have h2 := eLpNorm_rk_le_eW hW' a' hL'
        calc ENNReal.ofReal (((‖ε‖ ^ N)⁻¹) ^ T.card) *
              (eLpNorm (rk (wAb N T.toList ++ a) W) 2 (muR r) * eLpNorm (rk a' W') 2 (muR r))
            ≤ ENNReal.ofReal (((‖ε‖ ^ N)⁻¹) ^ T.card) *
              ((ENNReal.ofReal (Mw (wAb N T.toList ++ a)) * ∑ e ∈ eW r L, kirN (Rw e W)) *
                (ENNReal.ofReal (Mw a') * ∑ e ∈ eW r L, kirN (Rw e W'))) := by gcongr
          _ = _ := by rw [cT]; ring
    _ = _ := by rw [Cst, Finset.sum_mul, Finset.sum_mul]

end Est

section Int

def Ew (s : ℂ) (m : Fin r → ℕ) (y : Fin r → ℝ) : ℂ :=
  Complex.exp (∑ i, wS s i * (y i : ℂ)) * tmono m (Fin.snoc (α := fun _ => ℝ) y 0)

def bW (σ : ℝ) (m : Fin r → ℕ) (l : Fin r) : ℝ := (σ - 1) * nl l + m l

theorem rootForm_snoc (m : Fin r → ℕ) (y : Fin r → ℝ) :
    rootForm m (Fin.snoc (α := fun _ => ℝ) y 0) = ∑ l, (m l : ℝ) * αy y l := by
  simp only [rootForm, snoc_sub]

theorem continuous_Ew (s : ℂ) (m : Fin r → ℕ) : Continuous (Ew (r := r) s m) := by
  have e : Ew (r := r) s m = fun y => Complex.exp (∑ i, wS s i * (y i : ℂ)) *
      Complex.exp ((∑ l, (m l : ℝ) * αy y l : ℝ) : ℂ) := by
    funext y
    rw [Ew, tmono, rootForm_snoc]
  rw [e]
  refine (Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun l _ => continuous_const.mul
        ((continuous_apply l).comp continuous_αy))))

theorem norm_Ew (s : ℂ) (m : Fin r → ℕ) (y : Fin r → ℝ) :
    ‖Ew s m y‖ = Real.exp (-rhoB y) * Real.exp (∑ l, bW s.re m l * αy y l) := by
  rw [Ew, norm_mul, Complex.norm_exp, tmono, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add,
    Complex.ofReal_re, rootForm_snoc]
  congr 1
  have e1 : (∑ i, wS s i * (y i : ℂ)).re = ∑ i, (s.re + w0 i) * y i := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [wS]
  have e2 : ∑ i, (s.re + w0 i) * y i = (s.re - 1) * ∑ i, y i - rhoB y := by
    rw [rhoB_lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w0]
    ring
  rw [e1, e2, sum_eq_nl y]
  simp only [bW, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem measurable_dens :
    Measurable fun p : (Fin r → ℝ) × Ksub r => ENNReal.ofReal (Real.exp (-rhoB p.1)) :=
  (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_rhoB r).comp continuous_fst).neg)).measurable

theorem lint_eq (a a' : Wl r) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W) (hW' : Smooth W')
    (s : ℂ) (m : Fin r → ℕ) :
    ∫⁻ p, ‖rk a W p * starRingEnd ℂ (rk a' W' p) * Ew s m p.1‖ₑ ∂iwMeas r =
      ∫⁻ p, ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ *
        ENNReal.ofReal (Real.exp (∑ l, bW s.re m l * αy p.1 l)) ∂muR r := by
  have hmeas : Measurable fun p : (Fin r → ℝ) × Ksub r => ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ *
      ENNReal.ofReal (Real.exp (∑ l, bW s.re m l * αy p.1 l)) :=
    (((continuous_rk hW a).measurable.enorm).mul (continuous_rk hW' a').measurable.enorm).mul
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_finsetSum _
        fun l _ => continuous_const.mul ((continuous_apply l).comp
          (continuous_αy.comp continuous_fst))))).measurable
  rw [muR, lintegral_withDensity_eq_lintegral_mul _ measurable_dens hmeas]
  refine lintegral_congr fun p => ?_
  simp only [Pi.mul_apply, ← ofReal_norm, norm_mul, RCLike.norm_conj, norm_Ew]
  rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

theorem lint_lt_top {ε : ℂ} (hε0 : ε ≠ 0) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hWw : Whit ε W) (hW' : Smooth W') (hf : ∀ w : Wl r, kirN (Rw w W) ≠ ⊤)
    (hf' : ∀ w : Wl r, kirN (Rw w W') ≠ ⊤) (a a' : Wl r) (b : Fin r → ℝ) (hb : ∀ l, 0 ≤ b l) :
    ∫⁻ p, ‖rk a W p‖ₑ * ‖rk a' W' p‖ₑ * ENNReal.ofReal (Real.exp (∑ l, b l * αy p.1 l)) ∂muR r
      < ⊤ := by
  set N := ⌈∑ l, b l⌉₊
  have hbN : ∀ l, b l ≤ N := fun l =>
    (Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ l)).trans (Nat.le_ceil _)
  refine lt_of_le_of_lt (est hε0 hW hWw hW' a a' N b hb hbN
    (L := a.length + N * r + a'.length) (by omega) (by omega)) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (Cst_ne_top ε N a a').lt_top
    (sum_kirN_ne_top hf _).lt_top) (sum_kirN_ne_top hf' _).lt_top

theorem integrable_rk {ε : ℂ} (hε0 : ε ≠ 0) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hWw : Whit ε W) (hW' : Smooth W') (hf : ∀ w : Wl r, kirN (Rw w W) ≠ ⊤)
    (hf' : ∀ w : Wl r, kirN (Rw w W') ≠ ⊤) (a a' : Wl r) (s : ℂ) (m : Fin r → ℕ)
    (hb : ∀ l, 0 ≤ bW s.re m l) :
    Integrable (fun p => rk a W p * starRingEnd ℂ (rk a' W' p) * Ew s m p.1) (iwMeas r) := by
  refine ⟨(((continuous_rk hW a).mul (Complex.continuous_conj.comp (continuous_rk hW' a'))).mul
    ((continuous_Ew s m).comp continuous_fst)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lint_eq a a' hW hW' s m]
  exact lint_lt_top hε0 hW hWw hW' hf hf' a a' _ hb

end Int

section IBP

theorem mp_shift (c : Fin r → ℝ) :
    MeasurePreserving (fun p : (Fin r → ℝ) × Ksub r => (p.1 + c, p.2)) (iwMeas r) (iwMeas r) :=
  (measurePreserving_add_right volume c).prod (MeasurePreserving.id (haarK r))

def shE (c : Fin r → ℝ) : ((Fin r → ℝ) × Ksub r) ≃ᵐ ((Fin r → ℝ) × Ksub r) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.addRight c) (MeasurableEquiv.refl _)

theorem integral_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : Fin r → ℝ)
    (G : (Fin r → ℝ) × Ksub r → F) :
    ∫ p, G (p.1 + c, p.2) ∂iwMeas r = ∫ p, G p ∂iwMeas r :=
  (mp_shift c).integral_comp (shE c).measurableEmbedding G

theorem integrable_shift (c : Fin r → ℝ) {G : (Fin r → ℝ) × Ksub r → ℂ}
    (hG : Integrable G (iwMeas r)) : Integrable (fun p => G (p.1 + c, p.2)) (iwMeas r) :=
  ((mp_shift c).integrable_comp_emb (shE c).measurableEmbedding).mpr hG

theorem ibp {U U' : (Fin r → ℝ) × Ksub r → ℂ} {E : (Fin r → ℝ) → ℂ} (v : Fin r → ℝ) (a : ℂ)
    (hU : ∀ p, HasDerivAt (fun t : ℝ => U (p.1 + t • v, p.2)) (U' p) 0)
    (hU'c : Continuous U') (hEc : Continuous E)
    (hE : ∀ y (t : ℝ), E (y + t • v) = Complex.exp (t * a) * E y)
    (hi : Integrable (fun p => U p * E p.1) (iwMeas r))
    (hi' : Integrable (fun p => U' p * E p.1) (iwMeas r)) :
    ∫ p, U' p * E p.1 ∂iwMeas r = -a * ∫ p, U p * E p.1 ∂iwMeas r := by
  set I := ∫ p, U p * E p.1 ∂iwMeas r with hI
  set J := ∫ p, U' p * E p.1 ∂iwMeas r with hJ
  have hpt : ∀ (G : (Fin r → ℝ) × Ksub r → ℂ) (t : ℝ) (p : (Fin r → ℝ) × Ksub r),
      G (p.1 + t • v, p.2) * E p.1 =
        Complex.exp (-(t * a)) * (G (p.1 + t • v, p.2) * E (p.1 + t • v)) := by
    intro G t p
    rw [hE, mul_left_comm (G _), ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  have hsh : ∀ (G : (Fin r → ℝ) × Ksub r → ℂ) (t : ℝ),
      ∫ p, G (p.1 + t • v, p.2) * E p.1 ∂iwMeas r =
        Complex.exp (-(t * a)) * ∫ p, G p * E p.1 ∂iwMeas r := by
    intro G t
    rw [integral_congr_ae (Filter.Eventually.of_forall (hpt G t)), integral_const_mul,
      integral_shift (t • v) (fun q => G q * E q.1)]
  have hish : ∀ (G : (Fin r → ℝ) × Ksub r → ℂ) (t : ℝ),
      Integrable (fun p => G p * E p.1) (iwMeas r) →
      Integrable (fun p => G (p.1 + t • v, p.2) * E p.1) (iwMeas r) := by
    intro G t hG
    have h1 := (integrable_shift (t • v) hG).const_mul (Complex.exp (-(t * a)))
    exact h1.congr (Filter.Eventually.of_forall fun p => (hpt G t p).symm)
  have hline : ∀ p : (Fin r → ℝ) × Ksub r, Continuous fun τ : ℝ => U' (p.1 + τ • v, p.2) :=
    fun p => hU'c.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
      continuous_const)
  have hftc : ∀ (h : ℝ) (p : (Fin r → ℝ) × Ksub r),
      ∫ τ in (0 : ℝ)..h, U' (p.1 + τ • v, p.2) = U (p.1 + h • v, p.2) - U p := by
    intro h p
    have hd : ∀ τ : ℝ, HasDerivAt (fun t : ℝ => U (p.1 + t • v, p.2)) (U' (p.1 + τ • v, p.2)) τ := by
      intro τ
      have h0 := hU (p.1 + τ • v, p.2)
      rw [← sub_self τ] at h0
      have h2 := HasDerivAt.comp_sub_const τ τ h0
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp only
      congr 2
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      ((hline p).intervalIntegrable _ _)]
    simp
  have hcont : Continuous fun τ : ℝ => Complex.exp (-(τ * a)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
  have hfub : ∀ h : ℝ, ∫ p, (U (p.1 + h • v, p.2) - U p) * E p.1 ∂iwMeas r =
      J * ∫ τ in (0 : ℝ)..h, Complex.exp (-(τ * a)) := by
    intro h
    have hint : Integrable (Function.uncurry fun (τ : ℝ) (p : (Fin r → ℝ) × Ksub r) =>
        U' (p.1 + τ • v, p.2) * E p.1) ((volume.restrict (Set.uIoc 0 h)).prod (iwMeas r)) := by
      have hc2 : Continuous (Function.uncurry fun (τ : ℝ) (p : (Fin r → ℝ) × Ksub r) =>
          U' (p.1 + τ • v, p.2) * E p.1) :=
        (hU'c.comp (((continuous_fst.comp continuous_snd).add
          (continuous_fst.smul continuous_const)).prodMk (continuous_snd.comp continuous_snd))).mul
          (hEc.comp (continuous_fst.comp continuous_snd))
      refine (integrable_prod_iff hc2.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall
        fun τ => hish U' τ hi', ?_⟩
      have e : (fun τ : ℝ => ∫ p, ‖Function.uncurry (fun (τ : ℝ) (p : (Fin r → ℝ) × Ksub r) =>
          U' (p.1 + τ • v, p.2) * E p.1) (τ, p)‖ ∂iwMeas r) =
          fun τ : ℝ => ‖Complex.exp (-((τ : ℂ) * a))‖ * ∫ p, ‖U' p * E p.1‖ ∂iwMeas r := by
        funext τ
        simp only [Function.uncurry_apply_pair]
        rw [integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg norm (hpt U' τ p))]
        simp only [norm_mul]
        rw [integral_const_mul, integral_shift (τ • v) (fun q => ‖U' q‖ * ‖E q.1‖)]
      rw [e]
      exact ((hcont.norm.mul continuous_const).integrableOn_uIcc).mono_set Set.uIoc_subset_uIcc
    have e1 : ∀ p : (Fin r → ℝ) × Ksub r, (U (p.1 + h • v, p.2) - U p) * E p.1 =
        ∫ τ in (0 : ℝ)..h, U' (p.1 + τ • v, p.2) * E p.1 := by
      intro p
      rw [← hftc h p, intervalIntegral.integral_mul_const]
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), ← intervalIntegral_integral_swap hint]
    simp_rw [hsh U']
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hmain : ∀ h : ℝ, Complex.exp (-(h * a)) * I - I =
      J * ∫ τ in (0 : ℝ)..h, Complex.exp (-(τ * a)) := by
    intro h
    rw [← hfub h, ← hsh U h]
    simp only [sub_mul]
    rw [integral_sub (hish U h hi) hi]
  have hL : HasDerivAt (fun h : ℝ => Complex.exp (-(h * a)) * I - I) (-a * I) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => -((h : ℂ) * a)) (-(1 * a)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const a).neg
    have h2 := (h1.cexp.mul_const I).sub_const I
    simpa using h2
  have hR : HasDerivAt (fun h : ℝ => J * ∫ τ in (0 : ℝ)..h, Complex.exp (-(τ * a))) J 0 := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    simpa using h1.const_mul J
  have heq : (fun h : ℝ => Complex.exp (-(h * a)) * I - I) =
      fun h : ℝ => J * ∫ τ in (0 : ℝ)..h, Complex.exp (-(τ * a)) := funext hmain
  rw [← heq] at hR
  exact hR.unique hL

end IBP

section Iter

structure KC (ε : ℂ) (c : ℕ → ℂ) (F : GL (Fin (r + 1)) ℝ → ℂ) : Prop where
  smooth : Smooth F
  whit : Whit ε F
  zeig : ZEig c F
  fin : ∀ w : Wl r, kirN (Rw w F) ≠ ⊤

theorem KClass.kc {ε : ℂ} {c : ℕ → ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (h : KClass ε c F) :
    KC ε c F where
  smooth := h.smooth
  whit := h.whit
  zeig := h.zeig
  fin w := by
    obtain ⟨B, hB, hle⟩ := h.fin w
    have h1 := hle 1
    rw [rTr_one] at h1
    exact ne_top_of_le_ne_top hB h1

def Jint (W W' : GL (Fin (r + 1)) ℝ → ℂ) (s : ℂ) (m : Fin r → ℕ) (a a' : Wl r) : ℂ :=
  ∫ p, rk a W p * starRingEnd ℂ (rk a' W' p) * Ew s m p.1 ∂iwMeas r

def IStep (ε : ℂ) (c c' : ℕ → ℂ) (i : Fin r) (B : Polynomial ℂ) : Prop :=
  ∃ (n : ℕ) (l : Fin n → ℂ) (v v' : Fin n → Wl r), ∀ W W' : GL (Fin (r + 1)) ℝ → ℂ,
    KC ε c W → KC ε c' W' → ∀ s : ℂ, 1 < s.re → ∀ (m : Fin r → ℕ) (a a' : Wl r),
      B.eval (-(cw (wS s) i + m i)) * Jint W W' s m a a' =
        ∑ q, l q * Jint W W' s (m + Pi.single i 1) (v q ++ a) (v' q ++ a')

def Comb (ε : ℂ) (c c' : ℕ → ℂ) (f : ℂ → ℂ) (m : Fin r → ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℂ) (a a' : ι → Wl r), ∀ W W' : GL (Fin (r + 1)) ℝ → ℂ,
    KC ε c W → KC ε c' W' → ∀ s : ℂ, 1 < s.re →
      f s * rsF s W W' 1 = ∑ q, κ q * Jint W W' s m (a q) (a' q)

theorem comb_step {ε : ℂ} {c c' : ℕ → ℂ} {i : Fin r} {B : Polynomial ℂ} (hS : IStep ε c c' i B)
    {f : ℂ → ℂ} {m : Fin r → ℕ} (hC : Comb ε c c' f m) :
    Comb ε c c' (fun s => B.eval (-(cw (wS s) i + m i)) * f s) (m + Pi.single i 1) := by
  obtain ⟨p, l, v, v', hS⟩ := hS
  obtain ⟨ι, _, κ, a, a', hC⟩ := hC
  refine ⟨ι × Fin p, inferInstance, fun x => κ x.1 * l x.2, fun x => v x.2 ++ a x.1,
    fun x => v' x.2 ++ a' x.1, fun W W' hW hW' s hs => ?_⟩
  rw [Fintype.sum_prod_type, mul_assoc, hC W W' hW hW' s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_left_comm, hS W W' hW hW' s hs m (a q) (a' q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  ring

def mend : (Fin r → ℕ) → List (Fin r) → (Fin r → ℕ)
  | m, [] => m
  | m, i :: ls => mend (m + Pi.single i 1) ls

def fac (B : Fin r → Polynomial ℂ) : (Fin r → ℕ) → List (Fin r) → ℂ → ℂ
  | _, [], _ => 1
  | m, i :: ls, s => (B i).eval (-(cw (wS s) i + m i)) * fac B (m + Pi.single i 1) ls s

theorem comb_list {ε : ℂ} {c c' : ℕ → ℂ} {B : Fin r → Polynomial ℂ}
    (hS : ∀ i, IStep ε c c' i (B i)) (ls : List (Fin r)) :
    ∀ (f : ℂ → ℂ) (m : Fin r → ℕ), Comb ε c c' f m →
      Comb ε c c' (fun s => fac B m ls s * f s) (mend m ls) := by
  induction ls with
  | nil =>
    intro f m h
    simpa [fac, mend] using h
  | cons i ls ih =>
    intro f m h
    have h2 := ih _ _ (comb_step (hS i) h)
    have e : (fun s => fac B m (i :: ls) s * f s) =
        fun s => fac B (m + Pi.single i 1) ls s * ((B i).eval (-(cw (wS s) i + m i)) * f s) := by
      funext s
      rw [fac]
      ring
    rw [e]
    exact h2

theorem fac_append (B : Fin r → Polynomial ℂ) (l1 l2 : List (Fin r)) :
    ∀ (m : Fin r → ℕ) (s : ℂ), fac B m (l1 ++ l2) s = fac B m l1 s * fac B (mend m l1) l2 s := by
  induction l1 with
  | nil => intro m s; simp [fac, mend]
  | cons i l1 ih => intro m s; rw [List.cons_append, fac, fac, ih, mend]; ring

theorem mend_append (l1 l2 : List (Fin r)) :
    ∀ m : Fin r → ℕ, mend m (l1 ++ l2) = mend (mend m l1) l2 := by
  induction l1 with
  | nil => intro m; rfl
  | cons i l1 ih => intro m; rw [List.cons_append, mend, ih, mend]

theorem fac_nodup (B : Fin r → Polynomial ℂ) :
    ∀ ls : List (Fin r), ls.Nodup → ∀ (m : Fin r → ℕ) (s : ℂ),
      fac B m ls s = (ls.map fun i => (B i).eval (-(cw (wS s) i + m i))).prod
  | [], _, m, s => rfl
  | i :: ls, h, m, s => by
    rw [List.nodup_cons] at h
    rw [fac, fac_nodup B ls h.2, List.map_cons, List.prod_cons]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have hji : j ≠ i := fun hji => h.1 (hji ▸ hj)
    simp [hji]

theorem mend_nodup :
    ∀ ls : List (Fin r), ls.Nodup → ∀ m : Fin r → ℕ,
      mend m ls = m + fun i => if i ∈ ls then 1 else 0
  | [], _, m => by funext i; simp [mend]
  | i :: ls, h, m => by
    rw [List.nodup_cons] at h
    rw [mend, mend_nodup ls h.2]
    funext j
    by_cases hj : j = i
    · subst hj
      simp [h.1]
    · simp [hj]

def rounds (r : ℕ) : ℕ → List (Fin r)
  | 0 => []
  | K + 1 => rounds r K ++ List.finRange r

theorem mend_rounds (K : ℕ) : mend 0 (rounds r K) = fun _ => K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [rounds, mend_append, ih, mend_nodup _ (List.nodup_finRange r)]
    funext i
    simp

theorem fac_rounds (B : Fin r → Polynomial ℂ) (K : ℕ) (s : ℂ) :
    fac B 0 (rounds r K) s = (bPoly B K).eval s := by
  rw [eval_bPoly]
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [rounds, fac_append, ih, mend_rounds, fac_nodup _ _ (List.nodup_finRange r), bProd, bProd,
      Finset.prod_range_succ, ← Fin.prod_univ_def]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [cK]

theorem Jint_base (W W' : GL (Fin (r + 1)) ℝ → ℂ) (s : ℂ) :
    Jint W W' s 0 [] [] = rsF s W W' 1 := by
  rw [Jint, rsF, iwInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [rk_nil, mul_one, Ew]
  have e : ∑ i, wS s i * (p.1 i : ℂ) = (s - 1) * ((∑ i, p.1 i : ℝ) : ℂ) - ((rhoB p.1 : ℝ) : ℂ) := by
    rw [rhoB_lin]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wS, w0]
    push_cast
    ring
  have ht : tmono (0 : Fin r → ℕ) (Fin.snoc (α := fun _ => ℝ) p.1 0) = 1 := by
    simp [tmono, rootForm]
  rw [e, ht, mul_one]

theorem comb_rounds {ε : ℂ} {c c' : ℕ → ℂ} {B : Fin r → Polynomial ℂ}
    (hS : ∀ i, IStep ε c c' i (B i)) (K : ℕ) :
    Comb ε c c' (fun s => (bPoly B K).eval s) (fun _ : Fin r => K) := by
  have h0 : Comb ε c c' (fun _ => 1) (0 : Fin r → ℕ) :=
    ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => [], fun W W' _ _ s _ => by
      simp [Jint_base]⟩
  have h := comb_list hS (rounds r K) _ _ h0
  rw [mend_rounds] at h
  simpa [fac_rounds] using h

end Iter

section Theta

def dv (i : Fin r) : Fin (r + 1) → ℝ := fun j => if j ≤ i.castSucc then 1 else 0

def vv (i : Fin r) : Fin r → ℝ := fun l => if l ≤ i then 1 else 0

theorem last_not_le (i : Fin r) : ¬ (Fin.last r ≤ i.castSucc) := by
  rw [Fin.le_def]
  simp

theorem snoc_vv (i : Fin r) (y : Fin r → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ => ℝ) (y + t • vv i) 0 = Fin.snoc (α := fun _ => ℝ) y 0 + t • dv i := by
  funext j
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp [dv]
  · simp [vv, dv]

theorem fderiv_dv (u : (Fin (r + 1) → ℝ) → ℂ) (i : Fin r) (y : Fin (r + 1) → ℝ) :
    fderiv ℝ u y (dv i) = Theta i u y := by
  rw [fderiv_eq_sum_pd, Theta, Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [dv, last_not_le, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero]
  rw [← Finset.univ_inter (Finset.Iic i), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l ≤ i <;> simp [h, Finset.mem_Iic]

theorem hasDerivAt_dv {f : (Fin (r + 1) → ℝ) → ℂ} (hf : Differentiable ℝ f) (i : Fin r)
    (y : Fin r → ℝ) :
    HasDerivAt (fun t : ℝ => f (Fin.snoc (α := fun _ => ℝ) (y + t • vv i) 0))
      (Theta i f (Fin.snoc (α := fun _ => ℝ) y 0)) 0 := by
  have e : (fun t : ℝ => f (Fin.snoc (α := fun _ => ℝ) (y + t • vv i) 0)) =
      f ∘ fun t : ℝ => Fin.snoc (α := fun _ => ℝ) y 0 + t • dv i := by
    funext t
    simp only [Function.comp, snoc_vv]
  rw [e, ← fderiv_dv]
  have hg : HasDerivAt (fun t : ℝ => Fin.snoc (α := fun _ => ℝ) y 0 + t • dv i) (dv i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dv i)).const_add
      (Fin.snoc (α := fun _ => ℝ) y 0)
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hf _).hasFDerivAt) hg
  simp only [zero_smul, add_zero] at h
  exact h

theorem rootForm_add_smul (m : Fin r → ℕ) (z d : Fin (r + 1) → ℝ) (t : ℝ) :
    rootForm m (z + t • d) = rootForm m z + t * rootForm m d := by
  simp only [rootForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem rootForm_dv (m : Fin r → ℕ) (i : Fin r) : rootForm m (dv i) = m i := by
  have h : ∀ l : Fin r, dv i l.castSucc - dv i l.succ = if l = i then 1 else 0 := by
    intro l
    simp only [dv, Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
    rcases lt_trichotomy l i with h | h | h
    · simp [h.le, h, h.ne]
    · simp [h]
    · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']
  simp only [rootForm, h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem Ew_shift (s : ℂ) (m : Fin r → ℕ) (i : Fin r) (y : Fin r → ℝ) (t : ℝ) :
    Ew s m (y + t • vv i) = Complex.exp (t * (cw (wS s) i + m i)) * Ew s m y := by
  have hc : ∑ j, wS s j * ((vv i j : ℝ) : ℂ) = cw (wS s) i := by
    simp only [cw, vv]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have e : ∑ j, wS s j * (((y + t • vv i) j : ℝ) : ℂ) =
      ∑ j, wS s j * (y j : ℂ) + t * cw (wS s) i := by
    rw [← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  simp only [Ew]
  rw [e, snoc_vv, tmono, tmono, rootForm_add_smul, rootForm_dv]
  push_cast
  simp only [← Complex.exp_add]
  congr 1
  ring

theorem iter_res {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (i : Fin r) (j : ℕ) :
    (Theta i)^[j] (res V) = res (Rw (List.replicate j (Hd i)) V) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ, Rw_cons,
      res_R_Hd (smooth_Rw hV _)]

def Xk (k : ℕ) : MvPolynomial (Fin 2) ℂ := (MvPolynomial.X 0 + MvPolynomial.X 1) ^ k

theorem iter_prod {V V' : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (hV' : Smooth V') (i : Fin r)
    (k : ℕ) :
    (Theta i)^[k] (res V * cj (res V')) = ∑ s ∈ (Xk k).support, (Xk k).coeff s •
      (res (Rw (List.replicate (s 0) (Hd i)) V) *
        cj (res (Rw (List.replicate (s 1) (Hd i)) V'))) := by
  have hp := contDiff_res hV
  have hq := contDiff_cj (contDiff_res hV')
  have h1 : res V * cj (res V') = lmu i (res V) (cj (res V')) 1 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', lmu_monomial, one_smul, gMu]
    rfl
  rw [h1, iter_lmu hp hq, mul_one, lmu]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [gMu, iter_res hV, iter_cj (contDiff_res hV'), iter_res hV']
  rfl

def uP (a a' : Wl r) (W W' : GL (Fin (r + 1)) ℝ → ℂ) (k : Ksub r) :
    (Fin (r + 1) → ℝ) → ℂ :=
  res (Rw a (rTr (blkGL r 1 (k : GL (Fin r) ℝ)) W)) *
    cj (res (Rw a' (rTr (blkGL r 1 (k : GL (Fin r) ℝ)) W')))

def Uk (i : Fin r) (a a' : Wl r) (W W' : GL (Fin (r + 1)) ℝ → ℂ) (k : ℕ)
    (p : (Fin r → ℝ) × Ksub r) : ℂ :=
  (Theta i)^[k] (uP a a' W W' p.2) (Fin.snoc (α := fun _ => ℝ) p.1 0)

theorem res_rk (b a : Wl r) (F : GL (Fin (r + 1)) ℝ → ℂ) (p : (Fin r → ℝ) × Ksub r) :
    res (Rw b (Rw a (rTr (blkGL r 1 (p.2 : GL (Fin r) ℝ)) F))) (Fin.snoc (α := fun _ => ℝ) p.1 0) =
      rk (b ++ a) F p := by
  rw [rk, Rw_app]
  rfl

theorem Uk_eq {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W) (hW' : Smooth W') (i : Fin r)
    (a a' : Wl r) (k : ℕ) (p : (Fin r → ℝ) × Ksub r) :
    Uk i a a' W W' k p = ∑ s ∈ (Xk k).support, (Xk k).coeff s *
      (rk (List.replicate (s 0) (Hd i) ++ a) W p *
        starRingEnd ℂ (rk (List.replicate (s 1) (Hd i) ++ a') W' p)) := by
  rw [Uk, uP, iter_prod (smooth_Rw (smooth_rTr hW _) a) (smooth_Rw (smooth_rTr hW' _) a'),
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, cj]
  rw [res_rk, res_rk]

theorem Uk_zero (i : Fin r) (a a' : Wl r) (W W' : GL (Fin (r + 1)) ℝ → ℂ)
    (p : (Fin r → ℝ) × Ksub r) :
    Uk i a a' W W' 0 p = rk a W p * starRingEnd ℂ (rk a' W' p) := by
  rw [Uk, Function.iterate_zero, id, uP, Pi.mul_apply, cj, ← List.nil_append a,
    ← List.nil_append a', ← res_rk, ← res_rk]
  rfl

theorem continuous_Uk {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W) (hW' : Smooth W')
    (i : Fin r) (a a' : Wl r) (k : ℕ) : Continuous (Uk i a a' W W' k) := by
  rw [show Uk i a a' W W' k = fun p => _ from funext (Uk_eq hW hW' i a a' k)]
  exact continuous_finsetSum _ fun s _ => continuous_const.mul ((continuous_rk hW _).mul
    (Complex.continuous_conj.comp (continuous_rk hW' _)))

theorem integrable_Uk {ε : ℂ} (hε0 : ε ≠ 0) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hWw : Whit ε W) (hW' : Smooth W') (hf : ∀ w : Wl r, kirN (Rw w W) ≠ ⊤)
    (hf' : ∀ w : Wl r, kirN (Rw w W') ≠ ⊤) (i : Fin r) (a a' : Wl r) (k : ℕ) (s : ℂ)
    (m : Fin r → ℕ) (hb : ∀ l, 0 ≤ bW s.re m l) :
    Integrable (fun p => Uk i a a' W W' k p * Ew s m p.1) (iwMeas r) := by
  have h := integrable_finsetSum (Xk k).support fun q _ =>
    (integrable_rk hε0 hW hWw hW' hf hf' (List.replicate (q 0) (Hd i) ++ a)
      (List.replicate (q 1) (Hd i) ++ a') s m hb).const_mul ((Xk k).coeff q)
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [Uk_eq hW hW', Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem ibp_Uk {ε : ℂ} (hε0 : ε ≠ 0) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hWw : Whit ε W) (hW' : Smooth W') (hf : ∀ w : Wl r, kirN (Rw w W) ≠ ⊤)
    (hf' : ∀ w : Wl r, kirN (Rw w W') ≠ ⊤) (i : Fin r) (a a' : Wl r) (s : ℂ)
    (m : Fin r → ℕ) (hb : ∀ l, 0 ≤ bW s.re m l) (k : ℕ) :
    ∫ p, Uk i a a' W W' k p * Ew s m p.1 ∂iwMeas r =
      (-(cw (wS s) i + m i)) ^ k * Jint W W' s m a a' := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, Jint]
    simp only [Uk_zero]
  | succ k ih =>
    have hd : ∀ p : (Fin r → ℝ) × Ksub r, HasDerivAt
        (fun t : ℝ => Uk i a a' W W' k (p.1 + t • vv i, p.2)) (Uk i a a' W W' (k + 1) p) 0 := by
      intro p
      have hc : ContDiff ℝ ∞ ((Theta i)^[k] (uP a a' W W' p.2)) :=
        contDiff_iter ((contDiff_res (smooth_Rw (smooth_rTr hW _) a)).mul
          (contDiff_cj (contDiff_res (smooth_Rw (smooth_rTr hW' _) a')))) i k
      have h := hasDerivAt_dv (hc.differentiable (by simp)) i p.1
      rw [← Function.iterate_succ_apply' (Theta i)] at h
      exact h
    rw [ibp (vv i) (cw (wS s) i + m i) hd (continuous_Uk hW hW' i a a' (k + 1))
      (continuous_Ew s m) (Ew_shift s m i)
      (integrable_Uk hε0 hW hWw hW' hf hf' i a a' k s m hb)
      (integrable_Uk hε0 hW hWw hW' hf hf' i a a' (k + 1) s m hb), ih, pow_succ]
    ring

def PStep (ε : ℂ) (c c' : ℕ → ℂ) (i : Fin r) (B : Polynomial ℂ) : Prop :=
  ∃ (n : ℕ) (l : Fin n → ℂ) (v v' : Fin n → Wl r), ∀ V V' : GL (Fin (r + 1)) ℝ → ℂ,
    Smooth V → Smooth V' → Whit ε V → Whit ε V' → ZEig c V → ZEig c' V' →
      polyOp B (Theta i) (res V * cj (res V')) =
        tmono (Pi.single i 1) * ∑ q, l q • (res (Rw (v q) V) * cj (res (Rw (v' q) V')))

theorem bW_one_lt {σ : ℝ} (hσ : 1 < σ) (m : Fin r → ℕ) (l : Fin r) : 0 ≤ bW σ m l := by
  have := one_le_nl l
  simp only [bW]
  have : (0 : ℝ) ≤ m l := Nat.cast_nonneg _
  nlinarith

theorem istep_of {ε : ℂ} (hε0 : ε ≠ 0) {c c' : ℕ → ℂ} {i : Fin r} {B : Polynomial ℂ}
    (h : PStep ε c c' i B) : IStep ε c c' i B := by
  obtain ⟨n, l, v, v', h⟩ := h
  refine ⟨n, l, v, v', fun W W' hW hW' s hs m a a' => ?_⟩
  have hb := bW_one_lt hs m
  have hb' := bW_one_lt hs (m + Pi.single i 1)
  have hpt : ∀ p : (Fin r → ℝ) × Ksub r,
      polyOp B (Theta i) (uP a a' W W' p.2) (Fin.snoc (α := fun _ => ℝ) p.1 0) * Ew s m p.1 =
        ∑ q, l q * (rk (v q ++ a) W p * starRingEnd ℂ (rk (v' q ++ a') W' p) *
          Ew s (m + Pi.single i 1) p.1) := by
    intro p
    have hV := smooth_Rw (smooth_rTr hW.smooth (blkGL r 1 (p.2 : GL (Fin r) ℝ))) a
    have hV' := smooth_Rw (smooth_rTr hW'.smooth (blkGL r 1 (p.2 : GL (Fin r) ℝ))) a'
    rw [uP, h _ _ hV hV' (whit_Rw (whit_rTr hW.whit _) a) (whit_Rw (whit_rTr hW'.whit _) a')
      (zeig_Rw (smooth_rTr hW.smooth _) (zeig_rTr hW.smooth hW.zeig _) a)
      (zeig_Rw (smooth_rTr hW'.smooth _) (zeig_rTr hW'.smooth hW'.zeig _) a')]
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cj,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [res_rk, res_rk]
    have ht : tmono (Pi.single i 1) (Fin.snoc (α := fun _ => ℝ) p.1 0) * Ew s m p.1 =
        Ew s (m + Pi.single i 1) p.1 := by
      simp only [Ew]
      rw [← congrFun (tmono_mul m (Pi.single i 1)) (Fin.snoc (α := fun _ => ℝ) p.1 0),
        Pi.mul_apply]
      ring
    rw [← ht]
    ring
  have hpoly : ∀ p : (Fin r → ℝ) × Ksub r,
      polyOp B (Theta i) (uP a a' W W' p.2) (Fin.snoc (α := fun _ => ℝ) p.1 0) * Ew s m p.1 =
        ∑ k ∈ Finset.range (B.natDegree + 1), B.coeff k * (Uk i a a' W W' k p * Ew s m p.1) := by
    intro p
    simp only [polyOp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Uk]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : ∫ p, polyOp B (Theta i) (uP a a' W W' p.2) (Fin.snoc (α := fun _ => ℝ) p.1 0) *
      Ew s m p.1 ∂iwMeas r = B.eval (-(cw (wS s) i + m i)) * Jint W W' s m a a' := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoly), integral_finsetSum _ fun k _ =>
      (integrable_Uk hε0 hW.smooth hW.whit hW'.smooth hW.fin hW'.fin i a a' k s m hb).const_mul _,
      Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ibp_Uk hε0 hW.smooth hW.whit hW'.smooth hW.fin hW'.fin i a a' s m hb k]
    ring
  have e2 : ∫ p, polyOp B (Theta i) (uP a a' W W' p.2) (Fin.snoc (α := fun _ => ℝ) p.1 0) *
      Ew s m p.1 ∂iwMeas r =
        ∑ q, l q * Jint W W' s (m + Pi.single i 1) (v q ++ a) (v' q ++ a') := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum _ fun q _ =>
      (integrable_rk hε0 hW.smooth hW.whit hW'.smooth hW.fin hW'.fin (v q ++ a) (v' q ++ a') s
        (m + Pi.single i 1) hb').const_mul _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, Jint]
  rw [← e1, e2]

theorem pstep (c c' : ℕ → ℂ) (i : Fin r) :
    ∃ B : Polynomial ℂ, B.Monic ∧ ∀ ε : ℂ, PStep ε c c' i B := by
  obtain ⟨b, hb, hw⟩ := exists_bfun_whit c i
  obtain ⟨b', hb', hw'⟩ := exists_bfun_whit c' i
  refine ⟨sumPoly b (b'.map (starRingEnd ℂ)), monic_sumPoly _ _, fun ε => ?_⟩
  obtain ⟨m, κ, w, hW⟩ := hw ε
  obtain ⟨m', κ', w', hW'⟩ := hw' ε
  obtain ⟨p, l, v, v', h⟩ := polyOp_sumPoly i hb hb' κ w κ' w'
  exact ⟨p, l, v, v', fun V V' hV hV' hVw hVw' hc hc' =>
    h V V' hV hV' (hW V hV hVw hc) (hW' V' hV' hVw' hc')⟩

end Theta

section Assemble

theorem Ew_split (s : ℂ) (m : Fin r → ℕ) (y : Fin r → ℝ) :
    Ew s m y = (Complex.exp (∑ i, (w0 i : ℂ) * (y i : ℂ)) * tmono m (Fin.snoc (α := fun _ => ℝ) y 0)) *
      Complex.exp (s * ((∑ i, y i : ℝ) : ℂ)) := by
  rw [Ew, mul_comm _ (Complex.exp (s * _)), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wS]
  ring

theorem hasDerivAt_Jint {ε : ℂ} (hε0 : ε ≠ 0) {W W' : GL (Fin (r + 1)) ℝ → ℂ} (hW : Smooth W)
    (hWw : Whit ε W) (hW' : Smooth W') (hf : ∀ w : Wl r, kirN (Rw w W) ≠ ⊤)
    (hf' : ∀ w : Wl r, kirN (Rw w W') ≠ ⊤) (a a' : Wl r) (m : Fin r → ℕ) {A : ℝ}
    (hb : ∀ σ : ℝ, A < σ → ∀ l, 0 ≤ bW σ m l) {s₀ : ℂ} (hs₀ : A < s₀.re) :
    DifferentiableAt ℂ (fun s => Jint W W' s m a a') s₀ := by
  set F : (Fin r → ℝ) × Ksub r → ℂ := fun p => rk a W p * starRingEnd ℂ (rk a' W' p) *
    (Complex.exp (∑ i, (w0 i : ℂ) * (p.1 i : ℂ)) * tmono m (Fin.snoc (α := fun _ => ℝ) p.1 0))
    with hFdef
  set h : (Fin r → ℝ) × Ksub r → ℝ := fun p => ∑ i, p.1 i with hhdef
  have e : (fun s => Jint W W' s m a a') = fun s => ∫ p, F p * Complex.exp (s * h p) ∂iwMeas r := by
    funext s
    rw [Jint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [hFdef, hhdef, Ew_split]
    ring
  have hFc : Continuous F := by
    have e2 : F = fun p => rk a W p * starRingEnd ℂ (rk a' W' p) * Ew 0 m p.1 := by
      funext p
      simp only [hFdef, Ew_split, zero_mul, Complex.exp_zero, mul_one]
    rw [e2]
    exact ((continuous_rk hW a).mul (Complex.continuous_conj.comp (continuous_rk hW' a'))).mul
      ((continuous_Ew 0 m).comp continuous_fst)
  have hhm : Measurable h :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst).measurable
  have hint : ∀ σ : ℝ, A < σ → σ < s₀.re + 1 →
      Integrable (fun p => ‖F p‖ * Real.exp (σ * h p)) (iwMeas r) := by
    intro σ hσ _
    have hi := integrable_rk hε0 hW hWw hW' hf hf' a a' (σ : ℂ) m (by simpa using hb σ hσ)
    refine hi.norm.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only
    rw [Ew_split, ← mul_assoc, norm_mul, Complex.norm_exp]
    simp only [hFdef, hhdef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  rw [e]
  exact (hasDerivAt_laplace hFc.aestronglyMeasurable hhm hint hs₀ (by linarith)).differentiableAt

theorem Jint_sub_right {ε : ℂ} (hε0 : ε ≠ 0) {c c' : ℕ → ℂ} {W W₁ W₂ : GL (Fin (r + 1)) ℝ → ℂ}
    (hW : KC ε c W) (h1 : KC ε c' W₁) (h2 : KC ε c' W₂) (s : ℂ) (m : Fin r → ℕ) (a a' : Wl r)
    (hb : ∀ l, 0 ≤ bW s.re m l) :
    Jint W (W₁ - W₂) s m a a' = Jint W W₁ s m a a' - Jint W W₂ s m a a' := by
  rw [Jint, Jint, Jint, ← integral_sub
    (integrable_rk hε0 hW.smooth hW.whit h1.smooth hW.fin h1.fin a a' s m hb)
    (integrable_rk hε0 hW.smooth hW.whit h2.smooth hW.fin h2.fin a a' s m hb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [rk_sub h1.smooth h2.smooth, map_sub]
  ring

theorem Jint_sub_left {ε : ℂ} (hε0 : ε ≠ 0) {c c' : ℕ → ℂ} {W₁ W₂ W' : GL (Fin (r + 1)) ℝ → ℂ}
    (h1 : KC ε c W₁) (h2 : KC ε c W₂) (hW' : KC ε c' W') (s : ℂ) (m : Fin r → ℕ) (a a' : Wl r)
    (hb : ∀ l, 0 ≤ bW s.re m l) :
    Jint (W₁ - W₂) W' s m a a' = Jint W₁ W' s m a a' - Jint W₂ W' s m a a' := by
  rw [Jint, Jint, Jint, ← integral_sub
    (integrable_rk hε0 h1.smooth h1.whit hW'.smooth h1.fin hW'.fin a a' s m hb)
    (integrable_rk hε0 h2.smooth h2.whit hW'.smooth h2.fin hW'.fin a a' s m hb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [rk_sub h1.smooth h2.smooth]
  ring

theorem bW_nonneg {A : ℝ} (hA : A ≤ 1) {K : ℕ} (hK : (1 - A) * r ≤ K) {σ : ℝ} (hσ : A < σ)
    (l : Fin r) : 0 ≤ bW σ (fun _ => K) l := by
  have h1 := nl_le l
  have h2 := one_le_nl l
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp only [bW]
  rcases le_total 1 σ with h | h
  · nlinarith
  · nlinarith

theorem bW_le {K : ℕ} {R σ : ℝ} (hσ : σ ≤ R) (l : Fin r) :
    bW σ (fun _ => K) l ≤ (⌈|R - 1| * r⌉₊ + K : ℕ) := by
  have h1 := nl_le l
  have h2 := one_le_nl l
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h3 := Nat.le_ceil (|R - 1| * r)
  have h4 := le_abs_self (R - 1)
  simp only [bW]
  push_cast
  rcases le_total 1 σ with h | h
  · nlinarith [abs_nonneg (R - 1)]
  · nlinarith [abs_nonneg (R - 1)]

theorem rsF_cont_unif_of {ε : ℂ} (hε0 : ε ≠ 0) {c c' : ℕ → ℂ} (A : ℝ)
    (hB : ∃ B : Fin r → Polynomial ℂ, (∀ i, (B i).Monic) ∧ ∀ i, IStep ε c c' i (B i)) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧
      ∃ H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ,
        (∀ W W', KClass ε c W → KClass ε c' W' →
          DifferentiableOn ℂ (fun s => H s W W') {s | A < s.re} ∧
          ∀ s, 1 < s.re → H s W W' = P.eval s * rsF s W W' 1) ∧
        (∀ s W W₁ W₂, KClass ε c W → KClass ε c' W₁ → KClass ε c' W₂ →
          H s W (W₁ - W₂) = H s W W₁ - H s W W₂) ∧
        (∀ s W₁ W₂ W', KClass ε c W₁ → KClass ε c W₂ → KClass ε c' W' →
          H s (W₁ - W₂) W' = H s W₁ W' - H s W₂ W') ∧
        ∀ Cs : Set ℂ, IsCompact Cs → Cs ⊆ {s | A < s.re} → ∃ L : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          ∀ W W', KClass ε c W → KClass ε c' W' → ∀ s ∈ Cs,
            ‖H s W W'‖ₑ ≤ C * (∑ w ∈ eW r L, kirN (Rw w W)) * (∑ w ∈ eW r L, kirN (Rw w W')) := by
  obtain ⟨B, hBm, hS⟩ := hB
  set A' := min A 1 with hA'
  have hA'1 : A' ≤ 1 := min_le_right _ _
  have hA'A : A' ≤ A := min_le_left _ _
  set K : ℕ := ⌈(1 - A') * r⌉₊ with hKdef
  have hK : (1 - A') * r ≤ K := Nat.le_ceil _
  obtain ⟨ι, _, κ, a, a', hC⟩ := comb_rounds hS K
  have hb : ∀ σ : ℝ, A' < σ → ∀ l, 0 ≤ bW σ (fun _ : Fin r => K) l :=
    fun σ hσ l => bW_nonneg hA'1 hK hσ l
  set G : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ :=
    fun s W W' => ∑ q, κ q * Jint W W' s (fun _ => K) (a q) (a' q) with hGdef
  refine ⟨bPoly B K, bPoly_ne_zero hBm K, fun s W W' => if A' < s.re then G s W W' else 0,
    ?_, ?_, ?_, ?_⟩
  · intro W W' hW hW'
    have hk := hW.kc
    have hk' := hW'.kc
    refine ⟨fun s₀ hs₀ => ?_, fun s hs => ?_⟩
    · have hs₀' : A' < s₀.re := lt_of_le_of_lt hA'A hs₀
      have hd : DifferentiableAt ℂ (fun s => G s W W') s₀ := by
        simp only [hGdef]
        refine DifferentiableAt.fun_sum fun q _ => DifferentiableAt.const_mul ?_ _
        exact hasDerivAt_Jint hε0 hk.smooth hk.whit hk'.smooth hk.fin hk'.fin (a q) (a' q) _ hb
          hs₀'
      have hev : (fun s => if A' < s.re then G s W W' else 0) =ᶠ[nhds s₀] fun s => G s W W' := by
        have ho : IsOpen {s : ℂ | A' < s.re} := isOpen_lt continuous_const Complex.continuous_re
        filter_upwards [ho.mem_nhds hs₀'] with s hs
        simp only [hs, ↓reduceIte]
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hs' : A' < s.re := lt_of_le_of_lt hA'1 hs
      simp only [hs', ↓reduceIte, hGdef]
      rw [← hC W W' hk hk' s hs]
  · intro s W W₁ W₂ hW h1 h2
    by_cases hs : A' < s.re
    · simp only [hs, ↓reduceIte, hGdef, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Jint_sub_right hε0 hW.kc h1.kc h2.kc s _ (a q) (a' q) (hb s.re hs)]
    · simp only [hs, ↓reduceIte, sub_zero]
  · intro s W₁ W₂ W' h1 h2 hW'
    by_cases hs : A' < s.re
    · simp only [hs, ↓reduceIte, hGdef, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Jint_sub_left hε0 h1.kc h2.kc hW'.kc s _ (a q) (a' q) (hb s.re hs)]
    · simp only [hs, ↓reduceIte, sub_zero]
  · intro Cs hCs hsub
    obtain ⟨R, hR⟩ := (hCs.image Complex.continuous_re).bddAbove
    have hRs : ∀ s ∈ Cs, s.re ≤ R := fun s hs => hR ⟨s, hs, rfl⟩
    set N : ℕ := ⌈|R - 1| * r⌉₊ + K with hNdef
    set L : ℕ := (∑ q, ((a q).length + (a' q).length)) + N * r with hLdef
    refine ⟨L, ∑ q, ‖κ q‖ₑ * Cst ε N (a q) (a' q),
      ENNReal.sum_ne_top.mpr fun q _ => ENNReal.mul_ne_top enorm_ne_top (Cst_ne_top _ _ _ _),
      fun W W' hW hW' s hs => ?_⟩
    have hk := hW.kc
    have hk' := hW'.kc
    have hs' : A' < s.re := lt_of_le_of_lt hA'A (hsub hs)
    simp only [hs', ↓reduceIte, hGdef]
    refine (enorm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq : (a q).length + (a' q).length ≤ ∑ q, ((a q).length + (a' q).length) :=
      Finset.single_le_sum (f := fun q => (a q).length + (a' q).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    rw [enorm_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_right ?_ _
    calc ‖Jint W W' s (fun _ => K) (a q) (a' q)‖ₑ
        ≤ ∫⁻ p, ‖rk (a q) W p * starRingEnd ℂ (rk (a' q) W' p) * Ew s (fun _ => K) p.1‖ₑ
            ∂iwMeas r := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ p, ‖rk (a q) W p‖ₑ * ‖rk (a' q) W' p‖ₑ *
            ENNReal.ofReal (Real.exp (∑ l, bW s.re (fun _ => K) l * αy p.1 l)) ∂muR r :=
          lint_eq (a q) (a' q) hk.smooth hk'.smooth s _
      _ ≤ Cst ε N (a q) (a' q) * (∑ e ∈ eW r L, kirN (Rw e W)) *
            (∑ e ∈ eW r L, kirN (Rw e W')) :=
          est hε0 hk.smooth hk.whit hk'.smooth (a q) (a' q) N _ (hb s.re hs')
            (fun l => bW_le (hRs s hs) l) (by omega) (by omega)
      _ = _ := mul_assoc _ _ _

theorem rsF_cont_unif {ε : ℂ} (hε0 : ε ≠ 0) (c c' : ℕ → ℂ) (A : ℝ) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧
      ∃ H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ,
        (∀ W W', KClass ε c W → KClass ε c' W' →
          DifferentiableOn ℂ (fun s => H s W W') {s | A < s.re} ∧
          ∀ s, 1 < s.re → H s W W' = P.eval s * rsF s W W' 1) ∧
        (∀ s W W₁ W₂, KClass ε c W → KClass ε c' W₁ → KClass ε c' W₂ →
          H s W (W₁ - W₂) = H s W W₁ - H s W W₂) ∧
        (∀ s W₁ W₂ W', KClass ε c W₁ → KClass ε c W₂ → KClass ε c' W' →
          H s (W₁ - W₂) W' = H s W₁ W' - H s W₂ W') ∧
        ∀ Cs : Set ℂ, IsCompact Cs → Cs ⊆ {s | A < s.re} → ∃ L : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          ∀ W W', KClass ε c W → KClass ε c' W' → ∀ s ∈ Cs,
            ‖H s W W'‖ₑ ≤ C * (∑ w ∈ eW r L, kirN (Rw w W)) * (∑ w ∈ eW r L, kirN (Rw w W')) := by
  choose B hBm hP using pstep (r := r) c c'
  exact rsF_cont_unif_of hε0 A ⟨B, hBm, fun i => istep_of hε0 (hP i ε)⟩

end Assemble

end Selberg.Automorphic.Arch
