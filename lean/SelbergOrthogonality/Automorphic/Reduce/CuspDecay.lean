module

public import SelbergOrthogonality.Automorphic.Reduce.Decay
public import SelbergOrthogonality.Automorphic.Reduce.SiegelBound
public import SelbergOrthogonality.Automorphic.Cusp.ConstantTerm
public import Mathlib.Data.Set.Finite.List

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

def Ee (a : ℕ) (e : Idx n) : Matrix (Fin n) (Fin n) ℝ := nilp a (Pi.single e (1 : ℝ))

theorem nilp_smul (a : ℕ) (c : ℝ) (x : Idx n → ℝ) : nilp a (c • x) = c • nilp a x := by
  ext i j
  simp only [nilp, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  split_ifs <;> simp

theorem scl_add (L : ℕ) (x y : Idx n → ℝ) : scl L (x + y) = scl L x + scl L y := by
  funext e; simp only [scl, Pi.add_apply]; ring

theorem scl_smul (L : ℕ) (c : ℝ) (x : Idx n → ℝ) : scl L (c • x) = c • scl L x := by
  funext e; simp only [scl, Pi.smul_apply, smul_eq_mul]; ring

theorem scl_single (L : ℕ) (e : Idx n) : scl L (Pi.single e (1 : ℝ)) = (L : ℝ) • Pi.single e 1 := by
  funext e'
  simp only [scl, Pi.smul_apply, smul_eq_mul]

def lineMap (a L : ℕ) (y : Matrix (Fin n) (Fin n) ℝ) : (Idx n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun v := toPi (nilp a (scl L v) * y)
  map_add' v w := by
    rw [scl_add, nilp_add, Matrix.add_mul]
    rfl
  map_smul' c v := by
    rw [scl_smul, nilp_smul, Matrix.smul_mul]
    rfl

theorem toPi_unip_mul (a L : ℕ) (y : GL (Fin n) ℝ) (x : Idx n → ℝ) :
    toPi ((unip a (scl L x) * y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      toPi (y : Matrix (Fin n) (Fin n) ℝ) + lineMap a L y x := by
  rw [Units.val_mul, unip_coe, unipMat, Matrix.add_mul, Matrix.one_mul]
  rfl

theorem hasDerivAt_fiber_line {ψ : Fn n} (hψ : RealSmooth ψ) (a L : ℕ) (y : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) (e : Idx n) (w : Idx n → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ψ (unip a (scl L (w + t • Pi.single e 1)) * y, h))
      ((L : ℝ) • lieDeriv ((((y⁻¹ : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * Ee a e *
        (y : Matrix (Fin n) (Fin n) ℝ)) ψ (unip a (scl L (w + t • Pi.single e 1)) * y, h)) t := by
  set ℓ := (lineMap a L (y : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap
  set Φ : (Idx n → ℝ) → (Fin n → Fin n → ℝ) := fun x => toPi (y : Matrix (Fin n) (Fin n) ℝ) + ℓ x
  have hΦ : ∀ x, HasFDerivAt Φ ℓ x := fun x => ℓ.hasFDerivAt.const_add _
  have hG : ∀ x, ψ (unip a (scl L x) * y, h) = realFun ψ h (Φ x) := by
    intro x
    rw [← realFun_toPi ψ h (unip a (scl L x) * y), toPi_unip_mul]
    rfl
  set z := w + t • (Pi.single e 1 : Idx n → ℝ)
  have hmem : Φ z ∈ unitSet n := by
    rw [show Φ z = toPi ((unip a (scl L z) * y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) from
      (toPi_unip_mul a L y z).symm]
    exact toPi_mem _
  have hF : HasFDerivAt (realFun ψ h) (fderiv ℝ (realFun ψ h) (Φ z)) (Φ z) :=
    ((((realSmooth_iff.mp hψ) h).differentiableOn (by simp)).differentiableAt
      (isOpen_unitSet.mem_nhds hmem)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => w + t • (Pi.single e 1 : Idx n → ℝ))
      (Pi.single e 1 : Idx n → ℝ) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single e 1 : Idx n → ℝ)).const_add w
  have hcomp := (hF.comp z (hΦ z)).comp_hasDerivAt t hline
  have e1 : (fun t : ℝ => ψ (unip a (scl L (w + t • Pi.single e 1)) * y, h)) =
      (realFun ψ h ∘ Φ) ∘ fun t : ℝ => w + t • (Pi.single e 1 : Idx n → ℝ) := by
    funext t
    simp only [Function.comp, hG]
  rw [e1]
  convert hcomp using 1
  rw [hψ.lieDeriv_eq]
  simp only [ContinuousLinearMap.comp_apply]
  have e2 : ℓ (Pi.single e 1) = (L : ℝ) • toPi (Ee a e * (y : Matrix (Fin n) (Fin n) ℝ)) := by
    show toPi (nilp a (scl L (Pi.single e 1)) * (y : Matrix (Fin n) (Fin n) ℝ)) = _
    rw [scl_single, nilp_smul, Matrix.smul_mul]
    rfl
  have e3 : ((unip a (scl L z) * y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      ((((y⁻¹ : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * Ee a e *
        (y : Matrix (Fin n) (Fin n) ℝ)) = Ee a e * (y : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Units.val_mul, unip_coe, unipMat]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (y : Matrix (Fin n) (Fin n) ℝ), ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Ee,
      nilp_mul, add_zero]
  rw [e2, e3, map_smul]
  rw [show Φ z = toPi ((unip a (scl L z) * y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) from
    (toPi_unip_mul a L y z).symm]

theorem lieDeriv_expand {ψ : Fn n} (hψ : RealSmooth ψ) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : AdelicGL n) :
    lieDeriv X ψ g = ∑ rs : Idx n, X rs.1 rs.2 • lieDeriv (single rs.1 rs.2 (1 : ℝ)) ψ g := by
  simp only [hψ.lieDeriv_eq]
  have e : ((g.1 : Matrix (Fin n) (Fin n) ℝ) * X) =
      ∑ rs : Idx n, X rs.1 rs.2 • ((g.1 : Matrix (Fin n) (Fin n) ℝ) * single rs.1 rs.2 (1 : ℝ)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have e' : toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * X) =
      ∑ rs : Idx n, X rs.1 rs.2 • toPi ((g.1 : Matrix (Fin n) (Fin n) ℝ) * single rs.1 rs.2 (1 : ℝ)) := by
    rw [e]
    funext i j
    simp [toPi, Finset.sum_apply, Matrix.sum_apply]
  rw [e', map_sum]
  simp only [map_smul]

theorem norm_lieDeriv_le {ψ : Fn n} (hψ : RealSmooth ψ) (X : Matrix (Fin n) (Fin n) ℝ)
    (g : AdelicGL n) {ε : ℝ} (hε : ∀ r s, |X r s| ≤ ε) :
    ‖lieDeriv X ψ g‖ ≤ ε * ∑ rs : Idx n, ‖lieDeriv (single rs.1 rs.2 (1 : ℝ)) ψ g‖ := by
  rw [lieDeriv_expand hψ, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun rs _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hε _ _) (norm_nonneg _)

theorem step_bound {ψ : Fn n} (hψ : RealSmooth ψ) {a L : ℕ} (hL : 0 < L)
    {h : GL (Fin n) FiniteAdeles} (hP : Per a ψ h L) (y : GL (Fin n) ℝ) (hct : ct a ψ (y, h) = 0)
    {ε : ℝ} (hε : ∀ e r s, |((((y⁻¹ : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * Ee a e *
      (y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r s| ≤ ε)
    (B : Idx n → ℝ)
    (hB : ∀ (rs : Idx n) (x : Idx n → ℝ),
      ‖lieDeriv (single rs.1 rs.2 (1 : ℝ)) ψ (unip a (scl L x) * y, h)‖ ≤ B rs)
    (x : Idx n → ℝ) :
    ‖ψ (unip a (scl L x) * y, h)‖ ≤ ∑ _e : Idx n, (L : ℝ) * (ε * ∑ rs, B rs) := by
  have hG := fiber_periodic (g := (y, h)) hP
  have hc := continuous_fiber (a := a) L (g := (y, h)) (hψ.continuous h)
  have h0 : torusAvg (fiber a ψ L (y, h)) = 0 := by
    rw [← hct, ct_eq (hψ.continuous h) hL hP]
    rfl
  refine norm_le_of_torusAvg_eq_zero hG hc (fun _ => (L : ℝ) * (ε * ∑ rs, B rs))
    (D := fun e w => (L : ℝ) • lieDeriv ((((y⁻¹ : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) *
      Ee a e * (y : Matrix (Fin n) (Fin n) ℝ)) ψ (unip a (scl L w) * y, h))
    (fun e w t => hasDerivAt_fiber_line hψ a L y h e w t) (fun e w => ?_) h0 x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg L)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
  refine (norm_lieDeriv_le hψ _ _ (hε e)).trans ?_
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε e e.1 e.2)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun rs _ => hB rs w) hε0

def bword (b : List (Idx n)) (ψ : Fn n) : Fn n :=
  b.foldr (fun rs χ => lieDeriv (single rs.1 rs.2 (1 : ℝ)) χ) ψ

theorem bword_cons (rs : Idx n) (b : List (Idx n)) (ψ : Fn n) :
    bword (rs :: b) ψ = lieDeriv (single rs.1 rs.2 (1 : ℝ)) (bword b ψ) := rfl

theorem realSmooth_bword {ψ : Fn n} (hψ : RealSmooth ψ) : ∀ b : List (Idx n), RealSmooth (bword b ψ)
  | [] => hψ
  | rs :: b => by rw [bword_cons]; exact (realSmooth_bword hψ b).lieDerivSmooth _

theorem per_bword {a L : ℕ} {ψ : Fn n} {h : GL (Fin n) FiniteAdeles} (hP : Per a ψ h L) :
    ∀ b : List (Idx n), Per a (bword b ψ) h L
  | [] => hP
  | rs :: b => by rw [bword_cons]; exact (per_bword hP b).lieDeriv _

theorem ct_bword {a : ℕ} {ψ : Fn n} (hψ : RealSmooth ψ) (hper : ∀ h, ∃ L, 0 < L ∧ Per a ψ h L)
    (hc : ct a ψ = 0) : ∀ b : List (Idx n), ct a (bword b ψ) = 0
  | [] => hc
  | rs :: b => by
    rw [bword_cons, ct_lieDeriv (realSmooth_bword hψ b) (fun h => by
      obtain ⟨L, hL, hP⟩ := hper h
      exact ⟨L, hL, per_bword hP b⟩), ct_bword hψ hper hc b, lieDeriv_zero]

theorem iterate_bound {φ : Fn n} (hφ : RealSmooth φ) {a L : ℕ} (hL : 0 < L)
    (hper : ∀ h, ∃ L', 0 < L' ∧ Per a φ h L') (hcusp : ct a φ = 0)
    {h : GL (Fin n) FiniteAdeles} (hP : Per a φ h L) (y : GL (Fin n) ℝ) {ε : ℝ}
    (hε : ∀ e r s, |((((y⁻¹ : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * Ee a e *
      (y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r s| ≤ ε)
    (m₀ : ℕ) (K : ℝ)
    (hK : ∀ b : List (Idx n), b.length ≤ m₀ → ∀ x, ‖bword b φ (unip a (scl L x) * y, h)‖ ≤ K) :
    ∀ j : ℕ, ∀ b : List (Idx n), b.length + j ≤ m₀ → ∀ x,
      ‖bword b φ (unip a (scl L x) * y, h)‖ ≤
        ((Fintype.card (Idx n) : ℝ) ^ 2 * L * ε) ^ j * K
  | 0, b, hb, x => by simpa using hK b (by omega) x
  | j + 1, b, hb, x => by
    have ih := iterate_bound hφ hL hper hcusp hP y hε m₀ K hK j
    have hstep := step_bound (realSmooth_bword hφ b) hL (per_bword hP b) y
      (by rw [ct_bword hφ hper hcusp b]; rfl) hε
      (fun _ => ((Fintype.card (Idx n) : ℝ) ^ 2 * L * ε) ^ j * K)
      (fun rs x' => by
        rw [← bword_cons]
        exact ih (rs :: b) (by simp; omega) x') x
    refine hstep.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

theorem Ee_of_inBlk {a : ℕ} {e : Idx n} (hb : InBlk a e.1 e.2) : Ee a e = single e.1 e.2 (1 : ℝ) := by
  ext i j
  simp only [Ee, nilp, single_apply]
  by_cases hij : InBlk a i j
  · rw [ite_eq_left hij]
    by_cases he : (i, j) = e
    · subst he; simp
    · rw [Pi.single_eq_of_ne he]
      have : ¬(e.1 = i ∧ e.2 = j) := fun h => he (Prod.ext h.1.symm h.2.symm)
      rw [ite_eq_right this]
  · rw [ite_eq_right hij]
    have : ¬(e.1 = i ∧ e.2 = j) := fun h => hij (by rw [← h.1, ← h.2]; exact hb)
    rw [ite_eq_right this]

theorem Ee_of_not_inBlk {a : ℕ} {e : Idx n} (hb : ¬InBlk a e.1 e.2) : Ee a e = 0 := by
  ext i j
  simp only [Ee, nilp, Matrix.zero_apply]
  split_ifs with hij
  · have : (i, j) ≠ e := fun h => hb (by rw [← h]; exact hij)
    exact Pi.single_eq_of_ne this _
  · rfl

def cnst (n : ℕ) : ℝ := (n * (n + 1 : ℝ) ^ n * 2 ^ n) * (n * 2 ^ n) * 4 ^ n

theorem cnst_nonneg (n : ℕ) : 0 ≤ cnst n := by unfold cnst; positivity

theorem abs_conj_Ee_le {y : GL (Fin n) ℝ} {U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hI : IwData (y : Matrix (Fin n) (Fin n) ℝ) U d k) {a : ℕ} (ha : 0 < a) (han : a < n)
    (e : Idx n) (r s : Fin n) :
    |((((y⁻¹ : GL (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) * Ee a e *
      (y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r s| ≤
      cnst n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩)) := by
  have hc0 : 0 ≤ cnst n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩)) :=
    mul_nonneg (cnst_nonneg n) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  by_cases hb : InBlk a e.1 e.2
  · rw [Ee_of_inBlk hb, Matrix.coe_units_inv]
    refine (hI.abs_conj_le e.1 e.2 r s).trans ?_
    have hb' := hb
    unfold InBlk at hb'
    set p := e.1
    set q := e.2
    have hp := Real.sqrt_pos.mpr (hI.pos p)
    have ha1 := Real.sqrt_pos.mpr (hI.pos ⟨a - 1, by omega⟩)
    have h1 : √(d q) ≤ 2 ^ n * √(d ⟨a, han⟩) := hI.sqrt_d_le (by show a ≤ (q : ℕ); omega)
    have h2 : √(d ⟨a - 1, by omega⟩) ≤ 2 ^ n * √(d p) :=
      hI.sqrt_d_le (by show (p : ℕ) ≤ a - 1; omega)
    have h3 : √(d q) / √(d p) ≤ 4 ^ n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩)) := by
      rw [div_le_iff₀ hp]
      have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      calc √(d q) ≤ 2 ^ n * √(d ⟨a, han⟩) := h1
        _ = 4 ^ n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩)) * (√(d ⟨a - 1, by omega⟩) / 2 ^ n) := by
            rw [e4]; field_simp
        _ ≤ 4 ^ n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩)) * √(d p) := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            linarith
    calc (n * (n + 1 : ℝ) ^ n * 2 ^ n) * (n * 2 ^ n) * (√(d q) / √(d p))
        ≤ (n * (n + 1 : ℝ) ^ n * 2 ^ n) * (n * 2 ^ n) *
            (4 ^ n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩))) := by gcongr
      _ = cnst n * (√(d ⟨a, han⟩) / √(d ⟨a - 1, by omega⟩)) := by unfold cnst; ring
  · rw [Ee_of_not_inBlk hb]
    simpa using hc0

def absSum (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem absSum_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ absSum M := by
  unfold absSum; positivity

theorem absSum_mul_le (M N : Matrix (Fin n) (Fin n) ℝ) : absSum (M * N) ≤ absSum M * absSum N := by
  unfold absSum
  calc ∑ i, ∑ j, |(M * N) i j| ≤ ∑ i, ∑ j, ∑ k, |M i k| * |N k j| := by
        gcongr with i _ j _
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ = ∑ i, ∑ k, |M i k| * ∑ j, |N k j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, |M i k| * ∑ k', ∑ j, |N k' j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k' => ∑ j, |N k' j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)) (abs_nonneg _)
    _ = (∑ i, ∑ j, |M i j|) * ∑ i, ∑ j, |N i j| := by
        simp [Finset.sum_mul]

theorem realHeight_eq (g : GL (Fin n) ℝ) :
    realHeight g = 1 + absSum (g : Matrix (Fin n) (Fin n) ℝ) +
      absSum ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [realHeight, absSum, Finset.sum_add_distrib]
  ring

theorem one_le_realHeight (g : GL (Fin n) ℝ) : 1 ≤ realHeight g := by
  rw [realHeight_eq]
  linarith [absSum_nonneg (g : Matrix (Fin n) (Fin n) ℝ),
    absSum_nonneg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)]

theorem realHeight_mul_le (g g' : GL (Fin n) ℝ) : realHeight (g * g') ≤ realHeight g * realHeight g' := by
  rw [realHeight_eq, realHeight_eq, realHeight_eq, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  have h1 := absSum_mul_le (g : Matrix (Fin n) (Fin n) ℝ) (g' : Matrix (Fin n) (Fin n) ℝ)
  have h2 := absSum_mul_le ((g'⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have a1 := absSum_nonneg (g : Matrix (Fin n) (Fin n) ℝ)
  have a2 := absSum_nonneg (g' : Matrix (Fin n) (Fin n) ℝ)
  have a3 := absSum_nonneg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have a4 := absSum_nonneg ((g'⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  nlinarith [mul_nonneg a1 a4, mul_nonneg a3 a2, mul_nonneg a1 a2, mul_nonneg a3 a4]

theorem continuous_realHeight : Continuous (realHeight (n := n)) := by
  unfold realHeight
  refine continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  refine Continuous.add ?_ ?_
  · exact (((Units.continuous_val (M := Matrix (Fin n) (Fin n) ℝ)).matrix_elem i j)).abs
  · exact (((Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) ℝ)).matrix_elem i j)).abs

theorem fiber_box {ψ : Fn n} {a L : ℕ} {h : GL (Fin n) FiniteAdeles} (hP : Per a ψ h L)
    (y : GL (Fin n) ℝ) (x : Idx n → ℝ) : ∃ x' ∈ box (Idx n),
      ψ (unip a (scl L x) * y, h) = ψ (unip a (scl L x') * y, h) := by
  refine ⟨fun i => x i - ⌊x i⌋, fun i _ => ⟨sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one (x i)]⟩, ?_⟩
  have := fiber_periodic (g := (y, h)) hP (fun i => ⌊x i⌋) (fun i => x i - ⌊x i⌋)
  simp only [fiber] at this
  rw [← this]
  congr
  funext i
  simp

theorem cusp_decay {φ : Fn n} (hφ : RealSmooth φ) {a : ℕ} (ha : 0 < a) (han : a < n)
    (hper : ∀ h, ∃ L, 0 < L ∧ Per a φ h L) (hcusp : ct a φ = 0) {N : ℕ}
    (h : GL (Fin n) FiniteAdeles)
    (hU : ∀ b : List (Idx n), ∃ C : ℝ, ∀ g : GL (Fin n) ℝ, ‖bword b φ (g, h)‖ ≤ C * realHeight g ^ N)
    (m : ℕ) :
    ∃ C : ℝ, ∀ y ∈ siegel n, ‖φ (y, h)‖ ≤
      C * realHeight y ^ N * (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) ^ m := by
  classical
  obtain ⟨L, hL, hP⟩ := hper h
  choose Cb hCb using hU
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ b ∈ {b : List (Idx n) | b.length ≤ m}, Cb b ≤ C₁ := by
    obtain ⟨C₁, hC₁⟩ := ((List.finite_length_le (Idx n) m).image Cb).bddAbove
    exact ⟨C₁, fun b hb => hC₁ ⟨b, hb, rfl⟩⟩
  have hCb0 : ∀ b, 0 ≤ Cb b := by
    intro b
    have h1 := hCb b 1
    have h2 : 0 < realHeight (1 : GL (Fin n) ℝ) ^ N := pow_pos (by linarith [one_le_realHeight (1 : GL (Fin n) ℝ)]) N
    by_contra hc
    push Not at hc
    have : Cb b * realHeight (1 : GL (Fin n) ℝ) ^ N < 0 := mul_neg_of_neg_of_pos hc h2
    linarith [norm_nonneg (bword b φ (1, h))]
  obtain ⟨Cu, hCu⟩ : ∃ Cu, ∀ x ∈ box (Idx n), realHeight (unip a (scl L x)) ≤ Cu := by
    obtain ⟨Cu, hCu⟩ := (isCompact_box.image (continuous_realHeight.comp
      ((continuous_unip_real a).comp (continuous_scl L)))).bddAbove
    exact ⟨Cu, fun x hx => hCu ⟨x, hx, rfl⟩⟩
  have hCu1 : 1 ≤ Cu := (one_le_realHeight _).trans (hCu 0 (fun i _ => by simp))
  set c := (Fintype.card (Idx n) : ℝ) ^ 2 * L * cnst n
  refine ⟨c ^ m * max C₁ 0 * Cu ^ N, fun y hy => ?_⟩
  obtain ⟨U, k, hI⟩ := siegel_iwasawa hy
  set ε := cnst n * (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩))
  have hε := abs_conj_Ee_le hI ha han
  set K := max C₁ 0 * (Cu * realHeight y) ^ N
  have hK : ∀ b : List (Idx n), b.length ≤ m → ∀ x,
      ‖bword b φ (unip a (scl L x) * y, h)‖ ≤ K := by
    intro b hb x
    obtain ⟨x', hx', hxx⟩ := fiber_box (per_bword hP b) y x
    rw [hxx]
    refine (hCb b _).trans ?_
    have hH : realHeight (unip a (scl L x') * y) ≤ Cu * realHeight y :=
      (realHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hCu x' hx')
        (by linarith [one_le_realHeight y]))
    exact mul_le_mul (le_max_of_le_left (hC₁ b hb))
      (pow_le_pow_left₀ (by linarith [one_le_realHeight (unip a (scl L x') * y)]) hH N)
      (pow_nonneg (by linarith [one_le_realHeight (unip a (scl L x') * y)]) N) (le_max_right _ _)
  have hz : unip a (scl L (0 : Idx n → ℝ)) * y = y := by
    have h0 : scl L (0 : Idx n → ℝ) = 0 := by
      funext i
      simp [scl]
    rw [h0, unip_zero, one_mul]
  have hfin := iterate_bound hφ hL hper hcusp hP y hε m K hK m [] (by simp) 0
  rw [hz] at hfin
  refine hfin.trans (le_of_eq ?_)
  simp only [K, c]
  rw [mul_pow, mul_pow]
  ring

end Selberg.Automorphic.Reduce
