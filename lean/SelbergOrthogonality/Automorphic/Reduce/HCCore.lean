module

public import SelbergOrthogonality.Automorphic.Reduce.DetDecay
public import SelbergOrthogonality.Automorphic.Reduce.HCFin
public import SelbergOrthogonality.Automorphic.Measure.One
public import SelbergOrthogonality.Automorphic.Cusp.Scalar
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology InnerProductSpace

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg Selberg.Automorphic.Measure

variable {n : ℕ}

def cen (t : ℝ) : GL (Fin n) ℝ := expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem cen_val (t : ℝ) : ((cen t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
    Matrix.scalar (Fin n) (Real.exp t) := expGL_smul_one t

theorem cen_zero : (cen 0 : GL (Fin n) ℝ) = 1 := by
  rw [cen, zero_smul, expGL_zero]

theorem cen_add (s t : ℝ) : (cen s : GL (Fin n) ℝ) * cen t = cen (s + t) := by
  apply Units.ext
  rw [Units.val_mul, cen_val, cen_val, cen_val, Real.exp_add]
  simp [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]

theorem det_cen (t : ℝ) : ((cen t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = Real.exp (n * t) := by
  rw [cen_val, Matrix.scalar_apply, det_diagonal, prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul]

theorem adNorm_cen (x : AdelicGL n) (t : ℝ) :
    adNorm ((x.1 * cen t, x.2) : AdelicGL n) = adNorm x * Real.exp (n * t) := by
  have e : ((x.1 * cen t, x.2) : AdelicGL n) = x * ((cen t, 1) : AdelicGL n) := by
    rw [Prod.mk_mul_mk, mul_one]
  rw [e, adNorm_mul]
  congr 1
  rw [adNorm, det_cen, abs_of_pos (Real.exp_pos _)]
  have : finNorm ((1 : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles).det = 1 := by
    rw [Units.val_one, det_one]
    exact finNorm_of_isIntUnit isUnit_one isIntUnit_one
  rw [this, mul_one]

def T0 {ι : Type*} [Fintype ι] (F : ι → Fn n) (x : AdelicGL n) : ℝ := ∑ i, ‖F i x‖ ^ 2

theorem Tg_zero_eq {ι : Type*} [Fintype ι] (F : ι → Fn n) (x : AdelicGL n) : Tg 0 F x = T0 F x := by
  simp [Tg, Tv, T0, wl, bword]

theorem abs_inner_sum_le {ι : Type*} [Fintype ι] (A : ι → ι → ℂ) (u : ι → ℂ) :
    |∑ i, 2 * ⟪u i, ∑ j, A i j * u j⟫_ℝ| ≤ (2 * ∑ i, ∑ j, ‖A i j‖) * ∑ i, ‖u i‖ ^ 2 := by
  have hG := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg ‖u i‖
  have hsq : ∀ i, ‖u i‖ ^ 2 ≤ ∑ k, ‖u k‖ ^ 2 := fun i =>
    single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  calc |∑ i, 2 * ⟪u i, ∑ j, A i j * u j⟫_ℝ| ≤ ∑ i, |2 * ⟪u i, ∑ j, A i j * u j⟫_ℝ| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * (2 * (‖u i‖ * ‖u j‖)) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_two]
        refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two).trans ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
          (norm_nonneg _)) zero_le_two).trans (le_of_eq ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [norm_mul]
        ring
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * (2 * ∑ k, ‖u k‖ ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [hsq i, hsq j, sq_nonneg (‖u i‖ - ‖u j‖)]
    _ = (2 * ∑ i, ∑ j, ‖A i j‖) * ∑ i, ‖u i‖ ^ 2 := by
        simp only [← Finset.sum_mul]
        ring

theorem exp_growth {G G' : ℝ → ℝ} {c : ℝ} (hd : ∀ t, HasDerivAt G (G' t) t)
    (hb : ∀ t, |G' t| ≤ c * G t) (t : ℝ) : G t ≤ Real.exp (c * |t|) * G 0 := by
  rcases le_total 0 t with ht | ht
  · have hH : ∀ s, HasDerivAt (fun s => Real.exp (-c * s) * G s)
        (Real.exp (-c * s) * (-c) * G s + Real.exp (-c * s) * G' s) s := by
      intro s
      have h1 : HasDerivAt (fun s => Real.exp (-c * s)) (Real.exp (-c * s) * (-c)) s := by
        have := ((hasDerivAt_id s).const_mul (-c)).exp
        simpa using this
      exact h1.mul (hd s)
    have hanti : Antitone fun s => Real.exp (-c * s) * G s := by
      refine antitone_of_deriv_nonpos (fun s => (hH s).differentiableAt) fun s => ?_
      rw [(hH s).deriv]
      have := hb s
      have he := Real.exp_pos (-c * s)
      nlinarith [neg_abs_le (G' s), le_abs_self (G' s)]
    have := hanti ht
    simp only [mul_zero, Real.exp_zero, one_mul] at this
    rw [abs_of_nonneg ht]
    have he := Real.exp_pos (c * t)
    have e : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc G t = Real.exp (c * t) * (Real.exp (-c * t) * G t) := by rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp (c * t) * G 0 := mul_le_mul_of_nonneg_left this he.le
  · have hK : ∀ s, HasDerivAt (fun s => Real.exp (c * s) * G s)
        (Real.exp (c * s) * c * G s + Real.exp (c * s) * G' s) s := by
      intro s
      have h1 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
        have := ((hasDerivAt_id s).const_mul c).exp
        simpa using this
      exact h1.mul (hd s)
    have hmono : Monotone fun s => Real.exp (c * s) * G s := by
      refine monotone_of_deriv_nonneg (fun s => (hK s).differentiableAt) fun s => ?_
      rw [(hK s).deriv]
      have := hb s
      have he := Real.exp_pos (c * s)
      nlinarith [neg_abs_le (G' s), le_abs_self (G' s)]
    have := hmono ht
    simp only [mul_zero, Real.exp_zero, one_mul] at this
    rw [abs_of_nonpos ht]
    have he := Real.exp_pos (c * -t)
    have e : Real.exp (c * -t) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc G t = Real.exp (c * -t) * (Real.exp (c * t) * G t) := by rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp (c * -t) * G 0 := mul_le_mul_of_nonneg_left this he.le

theorem T0_cen_le {ι : Type*} [Fintype ι] {F : ι → Fn n} (hF : ∀ i, RealSmooth (F i))
    {A : ι → ι → ℂ} (hA : ∀ i, lieDeriv 1 (F i) = ∑ j, A i j • F j)
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (t : ℝ) :
    T0 F (y * cen t, h) ≤ Real.exp ((2 * ∑ i, ∑ j, ‖A i j‖) * |t|) * T0 F (y, h) := by
  set G : ℝ → ℝ := fun u => T0 F (y * cen u, h)
  have hd : ∀ u, HasDerivAt G (∑ i, 2 * ⟪F i (y * cen u, h), lieDeriv 1 (F i) (y * cen u, h)⟫_ℝ) u := by
    intro u
    exact HasDerivAt.fun_sum fun i _ => ((hF i).hasDerivAt_lie 1 y h u).norm_sq
  have hb : ∀ u, |∑ i, 2 * ⟪F i (y * cen u, h), lieDeriv 1 (F i) (y * cen u, h)⟫_ℝ| ≤
      (2 * ∑ i, ∑ j, ‖A i j‖) * G u := by
    intro u
    have e : ∀ i, lieDeriv 1 (F i) (y * cen u, h) = ∑ j, A i j * F j (y * cen u, h) := by
      intro i
      rw [hA i, Finset.sum_apply]
      rfl
    simp only [e]
    exact abs_inner_sum_le A fun i => F i (y * cen u, h)
  have := exp_growth hd hb t
  simpa [G, cen_zero] using this

theorem abs_entry_le_height (y : GL (Fin n) ℝ) (i j : Fin n) :
    |(y : Matrix (Fin n) (Fin n) ℝ) i j| ≤ realHeight y := by
  rw [realHeight_eq]
  have h1 : |(y : Matrix (Fin n) (Fin n) ℝ) i j| ≤ absSum (y : Matrix (Fin n) (Fin n) ℝ) :=
    (single_le_sum (f := fun j => |(y : Matrix (Fin n) (Fin n) ℝ) i j|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans (single_le_sum (f := fun i => ∑ j, |(y : Matrix (Fin n) (Fin n) ℝ) i j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  linarith [absSum_nonneg ((y⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)]

theorem realHeight_inv (y : GL (Fin n) ℝ) : realHeight y⁻¹ = realHeight y := by
  rw [realHeight_eq, realHeight_eq, inv_inv]
  ring

theorem abs_det_le_height (y : GL (Fin n) ℝ) :
    |(y : Matrix (Fin n) (Fin n) ℝ).det| ≤ n.factorial * realHeight y ^ n := by
  have := Matrix.det_le (A := (y : Matrix (Fin n) (Fin n) ℝ)) (abv := AbsoluteValue.abs)
    (x := realHeight y) fun i j => abs_entry_le_height y i j
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

theorem inv_abs_det_le_height (y : GL (Fin n) ℝ) :
    |(y : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ ≤ n.factorial * realHeight y ^ n := by
  have h1 := abs_det_le_height y⁻¹
  rw [realHeight_inv] at h1
  have h2 : ((y⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det *
      (y : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have h3 : |((y⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| =
      |(y : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ := by
    rw [← abs_inv]
    congr 1
    exact eq_inv_of_mul_eq_one_left h2
  rwa [h3] at h1

structure IsFam (V : Submodule ℂ (Fn n)) (U : Subgroup (GL (Fin n) FiniteAdeles)) {ι : Type*}
    [Fintype ι] (M A : ι → ι → ℂ) (F : ι → Fn n) : Prop where
  mem : ∀ i, F i ∈ V
  level : ∀ i, ∀ u ∈ U, rightFinite u (F i) = F i
  lap : ∀ i, lapl (F i) = ∑ j, M i j • F j
  cen : ∀ i, lieDeriv 1 (F i) = ∑ j, A i j • F j

theorem slice_reduce (x : AdelicGL n) : ∃ γ : GL (Fin n) ℚ, ∃ s ∈ siegel n, ∃ k ∈ Kf n,
    x = rationalPoint γ * (s, k) ∧ adNorm x = |(s : Matrix (Fin n) (Fin n) ℝ).det| := by
  obtain ⟨γ, s, hs, k, hk, rfl⟩ := adelic_reduction x
  refine ⟨γ, s, hs, k, hk, rfl, ?_⟩
  rw [adNorm_mul, adNorm_rationalPoint, one_mul, adNorm_of_mem_Kf hk]

theorem Kf_classes {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) :
    ∃ t : Finset (GL (Fin n) FiniteAdeles), (∀ j ∈ t, j ∈ Kf n) ∧
      ∀ k ∈ Kf n, ∃ j ∈ t, j⁻¹ * k ∈ U := by
  classical
  obtain ⟨t, ht⟩ := Cusp.isCompact_Kf.elim_finite_subcover
    (fun i : Kf n => (fun g => (i : GL (Fin n) FiniteAdeles)⁻¹ * g) ⁻¹'
      (U : Set (GL (Fin n) FiniteAdeles)))
    (fun i => hU.preimage (by fun_prop))
    (fun k hk => Set.mem_iUnion.mpr ⟨⟨k, hk⟩, by
      show k⁻¹ * k ∈ U
      rw [inv_mul_cancel]
      exact U.one_mem⟩)
  refine ⟨t.image Subtype.val, fun j hj => ?_, fun k hk => ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact i.2
  · obtain ⟨i, hi, hki⟩ := Set.mem_iUnion₂.mp (ht hk)
    exact ⟨i, Finset.mem_image_of_mem _ hi, hki⟩

theorem level_eq {U : Subgroup (GL (Fin n) FiniteAdeles)} {φ : Fn n}
    (hφ : ∀ u ∈ U, rightFinite u φ = φ) {j k : GL (Fin n) FiniteAdeles} (hjk : j⁻¹ * k ∈ U)
    (g : GL (Fin n) ℝ) : φ (g, k) = φ (g, j) := by
  have := congrFun (hφ _ hjk) (g, j)
  simp only [rightFinite, mul_inv_cancel_left] at this
  exact this

theorem decay_member {φ : Fn n} (hA : IsAutomorphicForm φ) (hc : IsCuspForm φ)
    {ι : Type*} [Fintype ι] {F : ι → Fn n} (hFs : ∀ i, RealSmooth (F i)) {M : ι → ι → ℂ}
    (hlap : ∀ i, lapl (F i) = ∑ j, M i j • F j)
    (hmod : ∀ h i, ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ, ‖F i (g, h)‖ ≤ C * realHeight g ^ N)
    {i₀ : ι} (hi₀ : F i₀ = φ) (h : GL (Fin n) FiniteAdeles) :
    ∃ N : ℕ, ∀ (a : ℕ) (ha : 0 < a) (han : a < n) (m : ℕ), ∃ C : ℝ, ∀ y ∈ siegel n,
      ‖φ (y, h)‖ ≤ C * realHeight y ^ N *
        (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) ^ m := by
  obtain ⟨N, hN⟩ := umg_family F hFs M hlap h (hmod h)
  refine ⟨N, fun a ha han m => ?_⟩
  have hb : ∀ b : List (Idx n), ∃ C : ℝ, ∀ g : GL (Fin n) ℝ,
      ‖bword b φ (g, h)‖ ≤ C * realHeight g ^ N := fun b => hi₀ ▸ hN b i₀
  exact cusp_decay hA.realSmooth ha han (hA.per a) (hc a ha han) h hb m

theorem bdd_slice (hn : 2 ≤ n) {V : Submodule ℂ (Fn n)} (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hc : ∀ φ ∈ V, IsCuspForm φ) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) {ι : Type*} [Fintype ι] {M A : ι → ι → ℂ}
    {F : ι → Fn n} (hF : IsFam V U M A F) :
    ∃ B : ℝ, ∀ x : AdelicGL n, adNorm x = 1 → T0 F x ≤ B := by
  classical
  have hFs : ∀ i, RealSmooth (F i) := fun i => (hA _ (hF.mem i)).realSmooth
  have hmod : ∀ h i, ∃ (C : ℝ) (N : ℕ), ∀ g : GL (Fin n) ℝ, ‖F i (g, h)‖ ≤ C * realHeight g ^ N :=
    fun h i => (hA _ (hF.mem i)).moderate h
  obtain ⟨t, htK, ht⟩ := Kf_classes (n := n) hU
  have hC : ∀ i (j : GL (Fin n) FiniteAdeles), ∃ C : ℝ, ∀ y ∈ siegel n,
      1 / (1 : ℝ) ≤ |(y : Matrix (Fin n) (Fin n) ℝ).det| →
        |(y : Matrix (Fin n) (Fin n) ℝ).det| ≤ 1 → ‖F i (y, j)‖ * realHeight y ^ 0 ≤ C :=
    fun i j => decay_det_of hn (decay_member (hA _ (hF.mem i)) (hc _ (hF.mem i)) hFs hF.lap
      hmod rfl j) one_pos 0
  choose C hC using hC
  refine ⟨∑ i, ∑ j ∈ t, C i j ^ 2, fun x hx => ?_⟩
  obtain ⟨γ, s, hs, k, hk, rfl, hdet⟩ := slice_reduce x
  obtain ⟨j, hj, hjk⟩ := ht k hk
  rw [hx] at hdet
  refine sum_le_sum fun i _ => ?_
  have e : F i (rationalPoint γ * (s, k)) = F i (s, j) := by
    rw [(hA _ (hF.mem i)).rational γ, level_eq (hF.level i) hjk]
  rw [e]
  have h1 := hC i j s hs (by rw [← hdet]; norm_num) hdet.symm.le
  rw [pow_zero, mul_one] at h1
  calc ‖F i (s, j)‖ ^ 2 ≤ C i j ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ ∑ j ∈ t, C i j ^ 2 := single_le_sum (f := fun j => C i j ^ 2) (fun _ _ => sq_nonneg _) hj

theorem per_of_level {φ : Fn n} (hφ : IsAutomorphicForm φ) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hinv : ∀ u ∈ U, rightFinite u φ = φ) {a L : ℕ} {h : GL (Fin n) FiniteAdeles}
    (hLU : ∀ k : Idx n → ℤ, h⁻¹ * unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)) * h ∈ U) :
    Per a φ h L := by
  intro k y
  have h1 := hφ.rational (unip a (fun e => ((L * k e : ℤ) : ℚ)))⁻¹ (unip a (lat L k) * y, h)
  rw [← h1, rationalPoint_inv, rationalPoint_unip]
  have e : ((unip a (lat L k), unip a (fun e => ((L * k e : ℤ) : FiniteAdeles))) :
      AdelicGL n)⁻¹ * (unip a (lat L k) * y, h) =
      (y, h * (h⁻¹ * unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) * h)) := by
    refine Prod.ext ?_ ?_
    · show (unip a (lat L k))⁻¹ * (unip a (lat L k) * y) = y
      group
    · show (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ * h = _
      have e2 : unip a (fun e => ((L * (-k) e : ℤ) : FiniteAdeles)) =
          (unip a (fun e => ((L * k e : ℤ) : FiniteAdeles)))⁻¹ := by
        rw [← unip_neg]
        congr 1
        funext e
        simp
      rw [e2]
      group
  rw [e]
  exact congrFun (hinv _ (hLU (-k))) (y, h)

theorem det_unip (a : ℕ) (x : Idx n → ℝ) :
    ((unip a x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [unip_coe, unipMat]
  refine (Matrix.det_of_isUpperTriangular ?_).trans ?_
  · intro i j hij
    have hne : i ≠ j := (ne_of_lt hij).symm
    have hij' : (j : ℕ) < i := hij
    simp only [Matrix.add_apply, Matrix.one_apply_ne hne, nilp, InBlk, zero_add]
    split_ifs with hb
    · omega
    · rfl
  · refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.add_apply, Matrix.one_apply_eq, nilp, InBlk]
    split_ifs with hb
    · omega
    · exact add_zero 1

theorem adNorm_real (g : GL (Fin n) ℝ) :
    adNorm ((g, 1) : AdelicGL n) = |(g : Matrix (Fin n) (Fin n) ℝ).det| := by
  rw [adNorm]
  have : finNorm ((1 : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles).det = 1 := by
    rw [Units.val_one, det_one]
    exact finNorm_of_isIntUnit isUnit_one isIntUnit_one
  rw [this, mul_one]

theorem adNorm_mul_real (g z : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    adNorm ((g * z, h) : AdelicGL n) = adNorm ((g, h) : AdelicGL n) *
      |(z : Matrix (Fin n) (Fin n) ℝ).det| := by
  have e : ((g * z, h) : AdelicGL n) = ((g, h) : AdelicGL n) * ((z, 1) : AdelicGL n) := by
    rw [Prod.mk_mul_mk, mul_one]
  rw [e, adNorm_mul, adNorm_real]

theorem adNorm_unip_mul (a : ℕ) (x : Idx n → ℝ) (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) :
    adNorm ((unip a x * y, h) : AdelicGL n) = adNorm ((y, h) : AdelicGL n) := by
  have e : ((unip a x * y, h) : AdelicGL n) = ((unip a x, 1) : AdelicGL n) * ((y, h) : AdelicGL n) := by
    rw [Prod.mk_mul_mk, one_mul]
  rw [e, adNorm_mul, adNorm_real, det_unip, abs_one, one_mul]

theorem T0_band {ι : Type*} [Fintype ι] {F : ι → Fn n} (hF : ∀ i, RealSmooth (F i))
    {A : ι → ι → ℂ} (hA : ∀ i, lieDeriv 1 (F i) = ∑ j, A i j • F j) (hn : n ≠ 0) {B : ℝ}
    (hB : ∀ x, adNorm x = 1 → T0 F x ≤ B) (x : AdelicGL n) :
    T0 F x ≤ Real.exp ((2 * ∑ i, ∑ j, ‖A i j‖) * (|Real.log (adNorm x)| / n)) * B := by
  set t := Real.log (adNorm x) / n
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hy : adNorm ((x.1 * cen (-t), x.2) : AdelicGL n) = 1 := by
    rw [adNorm_cen]
    have : (n : ℝ) * -t = -Real.log (adNorm x) := by
      simp only [t]
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (adNorm_pos x), mul_inv_cancel₀ (adNorm_pos x).ne']
  have hx : x = ((x.1 * cen (-t)) * cen t, x.2) := by
    rw [mul_assoc, cen_add, neg_add_cancel, cen_zero, mul_one]
  have := T0_cen_le hF hA (x.1 * cen (-t)) x.2 t
  rw [← hx] at this
  refine this.trans ?_
  have habs : |t| = |Real.log (adNorm x)| / n := by
    simp only [t]
    rw [abs_div, Nat.abs_cast]
  rw [habs]
  exact mul_le_mul_of_nonneg_left (hB _ hy) (Real.exp_pos _).le

theorem log_det_ball {R₀ : ℝ} (hR : Metric.closedBall (c1 n) R₀ ⊆ unitSet n) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ z : GL (Fin n) ℝ, toPi (z : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
      |Real.log (|(z : Matrix (Fin n) (Fin n) ℝ).det|)| ≤ l := by
  obtain ⟨Hm, hHm⟩ := exists_height_bound hR
  refine ⟨|Real.log (n.factorial * Hm ^ n)|, abs_nonneg _, fun z hz => ?_⟩
  have hd := abs_pos.mpr (isUnit_det_GL z).ne_zero
  have hH := hHm z hz
  have hH1 : 1 ≤ realHeight z := one_le_realHeight z
  have h1 : |(z : Matrix (Fin n) (Fin n) ℝ).det| ≤ n.factorial * Hm ^ n :=
    (abs_det_le_height z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hH n) (by positivity))
  have h2 : |(z : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ ≤ n.factorial * Hm ^ n :=
    (inv_abs_det_le_height z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hH n) (by positivity))
  rw [abs_le]
  constructor
  · have := Real.log_le_log (inv_pos.mpr hd) h2
    rw [Real.log_inv] at this
    linarith [le_abs_self (Real.log (n.factorial * Hm ^ n))]
  · have := Real.log_le_log hd h1
    linarith [le_abs_self (Real.log (n.factorial * Hm ^ n))]

theorem word_bound {ι : Type*} [Fintype ι] (hn : n ≠ 0) (M A : ι → ι → ℂ) (m : ℕ) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ι → Fn n, (∀ i, RealSmooth (F i)) →
      (∀ i, lapl (F i) = ∑ j, M i j • F j) → (∀ i, lieDeriv 1 (F i) = ∑ j, A i j • F j) →
      ∀ B : ℝ, 0 ≤ B → (∀ x, adNorm x = 1 → T0 F x ≤ B) →
      ∀ x, |Real.log (adNorm x)| ≤ lam → Tg m F x ≤ C * B := by
  obtain ⟨R₀, -, hR, hBern⟩ := bern_global (n := n) M
  obtain ⟨l, hl0, hl⟩ := log_det_ball hR
  obtain ⟨Cm, hCm0, hCm⟩ := hBern m
  set c := 2 * ∑ i, ∑ j, ‖A i j‖
  have hc : 0 ≤ c := by positivity
  refine ⟨Cm * Real.exp (c * ((lam + l) / n)), by positivity, fun F hFs hlap hcen B hB0 hB x hx => ?_⟩
  have h1 := hCm F hFs hlap x.1 x.2 (Real.exp (c * ((lam + l) / n)) * B) fun z hz => by
    rw [Tg_zero_eq]
    refine (T0_band hFs hcen hn hB _).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hB0
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have e : adNorm ((x.1 * z, x.2) : AdelicGL n) = adNorm x * |(z : Matrix (Fin n) (Fin n) ℝ).det| :=
      adNorm_mul_real x.1 z x.2
    rw [e, Real.log_mul (adNorm_pos x).ne' (abs_pos.mpr (isUnit_det_GL z).ne_zero).ne']
    exact (abs_add_le _ _).trans (add_le_add hx (hl z hz))
  have e : ((x.1, x.2) : AdelicGL n) = x := rfl
  rw [e] at h1
  calc Tg m F x ≤ Cm * (Real.exp (c * ((lam + l) / n)) * B) := h1
    _ = Cm * Real.exp (c * ((lam + l) / n)) * B := by ring

theorem decay_one {φ : Fn n} (hφ : IsAutomorphicForm φ) (hc : IsCuspForm φ) {a L : ℕ}
    (ha : 0 < a) (han : a < n) (hL : 0 < L) {h : GL (Fin n) FiniteAdeles} (hP : Per a φ h L)
    {y : GL (Fin n) ℝ} (hy : y ∈ siegel n) {K : ℝ}
    (hK : ∀ b : List (Idx n), b.length ≤ 1 → ∀ x, ‖bword b φ (unip a (scl L x) * y, h)‖ ≤ K) :
    ‖φ (y, h)‖ ≤ (Fintype.card (Idx n) : ℝ) ^ 2 * L * cnst n *
      (√(sdiag y ⟨a, han⟩) / √(sdiag y ⟨a - 1, by omega⟩)) * K := by
  obtain ⟨U, k, hI⟩ := siegel_iwasawa hy
  have hε := abs_conj_Ee_le hI ha han
  have hz : unip a (scl L (0 : Idx n → ℝ)) * y = y := by
    have h0 : scl L (0 : Idx n → ℝ) = 0 := by
      funext i
      simp [scl]
    rw [h0, unip_zero, one_mul]
  have hfin := iterate_bound hφ.realSmooth hL (hφ.per a) (hc a ha han) hP y hε 1 K hK 1 []
    (by simp) 0
  rw [hz] at hfin
  refine hfin.trans (le_of_eq ?_)
  simp only [pow_one]
  ring

theorem height_of_ratio (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℝ, ∀ y ∈ siegel n,
    |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
    (∀ a : Fin (n - 1), δ ≤ √(sdiag y ⟨a.1 + 1, by omega⟩) / √(sdiag y ⟨a.1, by omega⟩)) →
    realHeight y ≤ R := by
  have hn0 : 0 < n := by omega
  set B := max 1 (2 ^ (n * n) * (1 : ℝ))
  set K := 1 + n ^ 3 * 4 ^ n * B + n ^ 3 * (n + 1 : ℝ) ^ n * 4 ^ n * B
  set P := max 1 (1 / δ)
  have hP1 : 1 ≤ P := le_max_left _ _
  have hP0 : 0 < P := by linarith
  refine ⟨K * P ^ (n - 1), fun y hy hdet hrat => ?_⟩
  obtain ⟨U, k, hI⟩ := siegel_iwasawa hy
  have hPd : 1 / P ≤ δ := by
    rw [div_le_iff₀ hP0]
    have : 1 / δ ≤ P := le_max_right _ _
    rw [div_le_iff₀ hδ] at this
    linarith
  have hq : ∀ j : ℕ, (hj : j + 1 < n) →
      √(sdiag y ⟨j, by omega⟩) ≤ P * √(sdiag y ⟨j + 1, hj⟩) := by
    intro j hj
    have h1 := hrat ⟨j, by omega⟩
    have hsj := Real.sqrt_pos.mpr (hI.pos ⟨j, by omega⟩)
    have h2 : 1 / P ≤ √(sdiag y ⟨j + 1, hj⟩) / √(sdiag y ⟨j, by omega⟩) := hPd.trans h1
    rw [div_le_div_iff₀ hP0 hsj] at h2
    linarith
  have ht := hI.tele hP0 hq (n - 1) (by omega)
  exact hI.height_le hn0 hP1 (hI.sqrt_last_le hn0 hdet.le)
    (hI.inv_sqrt_first_le hn0 one_pos (by rw [hdet]; norm_num)) ht

theorem lip_ball {φ : Fn n} (hφ : RealSmooth φ) {R₀ Hm W : ℝ}
    (hR : Metric.closedBall (c1 n) R₀ ⊆ unitSet n)
    (hHm : ∀ z : GL (Fin n) ℝ, toPi (z : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
      realHeight z ≤ Hm)
    (g : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (hW0 : 0 ≤ W)
    (hW : ∀ z : GL (Fin n) ℝ, toPi (z : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀ →
      ∀ rs : Idx n, ‖lieDeriv (single rs.1 rs.2 (1 : ℝ)) φ (g * z, h)‖ ≤ W)
    (z : GL (Fin n) ℝ) (hz : toPi (z : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₀) :
    ‖φ (g * z, h) - φ (g, h)‖ ≤
      Hm * (Fintype.card (Idx n) * W) * ‖toPi (z : Matrix (Fin n) (Fin n) ℝ) - c1 n‖ := by
  classical
  set f := realFun (ltr g φ) h
  have hs := realSmooth_ltr hφ g
  have hdiff : ∀ M ∈ Metric.closedBall (c1 n) R₀, DifferentiableAt ℝ f M := fun M hM =>
    ((realSmooth_iff.mp hs h).differentiableOn (by simp)).differentiableAt
      (isOpen_unitSet.mem_nhds (hR hM))
  have hbound : ∀ M ∈ Metric.closedBall (c1 n) R₀,
      ‖fderiv ℝ f M‖ ≤ Hm * (Fintype.card (Idx n) * W) := by
    intro M hM
    have hMU : IsUnit (Matrix.of M) := hR hM
    set u := hMU.unit
    have hu : (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.of M := hMU.unit_spec
    have huM : toPi (u : Matrix (Fin n) (Fin n) ℝ) = M := by rw [hu]; rfl
    have hHu : realHeight u ≤ Hm := hHm u (by rw [huM]; exact hM)
    have hH0 : 0 ≤ Hm := le_trans (by linarith [one_le_realHeight u]) hHu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
    set X : Matrix (Fin n) (Fin n) ℝ :=
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of V
    have hV : rmulL X M = V := by
      rw [rmulL_apply, ← hu]
      simp only [X, Units.mul_inv_cancel_left]
      rfl
    have e := realFun_lieDeriv_eq hs X h (M := M) (hR hM)
    rw [hV] at e
    rw [← e, realFun_eq_of_mem h hMU, lieDeriv_ltr]
    show ‖lieDeriv X φ (g * u, h)‖ ≤ _
    have hX : ∀ r s, |X r s| ≤ Hm * ‖V‖ := by
      intro r s
      have hVe : ∀ q, |V q s| ≤ ‖V‖ := fun q => by
        have := (norm_le_pi_norm (V q) s).trans (norm_le_pi_norm V q)
        rwa [Real.norm_eq_abs] at this
      calc |X r s| = |∑ q, ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r q * V q s| := by
            simp only [X, Matrix.mul_apply, Matrix.of_apply]
        _ ≤ ∑ q, |((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r q| * ‖V‖ := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hVe q) (abs_nonneg _)
        _ ≤ realHeight u * ‖V‖ := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [realHeight_eq]
            have h1 := single_le_sum (f := fun r => ∑ q, |((u⁻¹ : GL (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ) r q|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
              (mem_univ r)
            have h2 := absSum_nonneg (u : Matrix (Fin n) (Fin n) ℝ)
            simp only [absSum] at h2 ⊢
            linarith
        _ ≤ Hm * ‖V‖ := mul_le_mul_of_nonneg_right hHu (norm_nonneg _)
    refine (norm_lieDeriv_le hφ X (g * u, h) hX).trans ?_
    have hs' : ∑ rs : Idx n, ‖lieDeriv (single rs.1 rs.2 (1 : ℝ)) φ (g * u, h)‖ ≤
        Fintype.card (Idx n) * W := by
      have := sum_le_sum fun (rs : Idx n) (_ : rs ∈ univ) => hW u (by rw [huM]; exact hM) rs
      simpa using this
    calc Hm * ‖V‖ * ∑ rs : Idx n, ‖lieDeriv (single rs.1 rs.2 (1 : ℝ)) φ (g * u, h)‖ ≤
          Hm * ‖V‖ * (Fintype.card (Idx n) * W) :=
          mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = Hm * (Fintype.card (Idx n) * W) * ‖V‖ := by ring
  have hc1 : c1 n ∈ Metric.closedBall (c1 n) R₀ :=
    Metric.mem_closedBall_self (le_trans dist_nonneg hz)
  have key := (convex_closedBall (c1 n) R₀).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hc1 hz
  have e1 : f (toPi (z : Matrix (Fin n) (Fin n) ℝ)) = φ (g * z, h) := realFun_toPi _ h z
  have e2 : f (c1 n) = φ (g, h) := by
    have := realFun_toPi (ltr g φ) h 1
    simp only [ltr, mul_one] at this
    exact this
  rwa [e1, e2] at key

theorem exists_net (R ρ : ℝ) (hρ : 0 < ρ) : ∃ T : Finset (GL (Fin n) ℝ),
    (∀ y ∈ T, |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1) ∧
    ∀ y : GL (Fin n) ℝ, realHeight y ≤ R → |(y : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
      ∃ y' ∈ T, toPi ((y'⁻¹ * y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
        Metric.ball (c1 n) ρ := by
  classical
  have hdetc : Continuous fun N : Fin n → Fin n → ℝ => |(Matrix.of N).det| := by
    have : Continuous fun N : Fin n → Fin n → ℝ => (Matrix.of N).det := by
      simp only [Matrix.det_apply, Matrix.of_apply]
      fun_prop
    exact this.abs
  set Kset : Set (Fin n → Fin n → ℝ) :=
    Metric.closedBall 0 R ∩ {N | |(Matrix.of N).det| = 1}
  have hK : IsCompact Kset :=
    (isCompact_closedBall 0 R).inter_right (isClosed_eq hdetc continuous_const)
  set O : {y' : GL (Fin n) ℝ // |(y' : Matrix (Fin n) (Fin n) ℝ).det| = 1} →
      Set (Fin n → Fin n → ℝ) := fun y' =>
    (fun N => toPi (((y'.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of N)) ⁻¹'
      Metric.ball (c1 n) ρ
  have hO : ∀ y', IsOpen (O y') := by
    intro y'
    refine Metric.isOpen_ball.preimage ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [toPi, Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  have hcov : Kset ⊆ ⋃ y', O y' := by
    intro N hN
    have hdet : |(Matrix.of N).det| = 1 := hN.2
    have hu : IsUnit (Matrix.of N) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, abs_zero] at hdet; exact zero_ne_one hdet)
    refine Set.mem_iUnion.mpr ⟨⟨hu.unit, by rw [hu.unit_spec]; exact hdet⟩, ?_⟩
    show toPi (((hu.unit⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of N) ∈
      Metric.ball (c1 n) ρ
    have e : ((hu.unit⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of N = 1 := by
      conv_lhs => rhs; rw [← hu.unit_spec]
      exact Units.inv_mul _
    rw [e]
    exact Metric.mem_ball_self hρ
  obtain ⟨T', hT'⟩ := hK.elim_finite_subcover O hO hcov
  refine ⟨T'.image Subtype.val, fun y hy => ?_, fun y hyR hyd => ?_⟩
  · obtain ⟨y', _, rfl⟩ := mem_image.mp hy
    exact y'.2
  · have hyK : toPi (y : Matrix (Fin n) (Fin n) ℝ) ∈ Kset := by
      refine ⟨?_, hyd⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hR0 : 0 ≤ R := le_trans (by linarith [one_le_realHeight y]) hyR
      refine (pi_norm_le_iff_of_nonneg hR0).mpr fun i => (pi_norm_le_iff_of_nonneg hR0).mpr fun j => ?_
      rw [Real.norm_eq_abs]
      exact (abs_entry_le_height y i j).trans hyR
    obtain ⟨y', hy'T, hy'⟩ := Set.mem_iUnion₂.mp (hT' hyK)
    refine ⟨y'.1, mem_image_of_mem _ hy'T, ?_⟩
    rw [Units.val_mul]
    exact hy'

theorem norm_le_sqrt_of {v : ℂ} {y : ℝ} (h : ‖v‖ ^ 2 ≤ y) : ‖v‖ ≤ √y := by
  simpa using Real.abs_le_sqrt h

theorem small_sq {K x : ℝ} (hK : 0 ≤ K) (hx0 : 0 ≤ x) (hx : x ≤ 1 / (2 * (1 + K))) :
    K * x ^ 2 ≤ 1 / 4 := by
  have h1 : 0 < 1 + K := by linarith
  have h2 : x * (2 * (1 + K)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  nlinarith [mul_nonneg hK hx0, sq_nonneg x, mul_nonneg hK (sq_nonneg x)]

theorem hc_core (hn : 2 ≤ n) {V : Submodule ℂ (Fn n)} (hA : ∀ φ ∈ V, IsAutomorphicForm φ)
    (hc : ∀ φ ∈ V, IsCuspForm φ) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) {ι : Type*} [Fintype ι] (M A : ι → ι → ℂ) :
    ∃ pts : Finset (AdelicGL n), ∀ F : ι → Fn n, IsFam V U M A F →
      (∀ x ∈ pts, ∀ i, F i x = 0) → ∀ i, F i = 0 := by
  classical
  have hn0 : n ≠ 0 := by omega
  obtain ⟨t, htK, ht⟩ := Kf_classes (n := n) hU
  choose L hL hLU using fun (a : ℕ) (h : GL (Fin n) FiniteAdeles) => exists_period (n := n) a U hU h
  choose Cw hCw0 hCw using fun m : ℕ => word_bound (ι := ι) hn0 M A m 0
  obtain ⟨R₁, hR₁, hR1, -⟩ := bern_global (ι := ι) (n := n) M
  obtain ⟨Hm, hHm⟩ := exists_height_bound hR1
  obtain ⟨l, -, hl⟩ := log_det_ball hR1
  obtain ⟨CW, hCW0, hCW⟩ := word_bound (ι := ι) hn0 M A 1 l
  have hHm0 : 0 ≤ Hm := (zero_le_one.trans (one_le_realHeight (1 : GL (Fin n) ℝ))).trans
    (hHm 1 (Metric.mem_closedBall_self hR₁.le))
  set cI : ℝ := (Fintype.card (Idx n) : ℝ)
  set cdec : ℝ := ∑ j ∈ t, ∑ a ∈ range n, cI ^ 2 * L a j * cnst n
  have hcdec : ∀ a ∈ range n, ∀ j ∈ t, cI ^ 2 * L a j * cnst n ≤ cdec := by
    intro a ha j hj
    have h0 : ∀ a j, 0 ≤ cI ^ 2 * L a j * cnst n := fun a j => by
      have := cnst_nonneg n
      positivity
    exact (single_le_sum (f := fun a => cI ^ 2 * L a j * cnst n) (fun a _ => h0 a j) ha).trans
      (single_le_sum (f := fun j => ∑ a ∈ range n, cI ^ 2 * L a j * cnst n)
        (fun j _ => sum_nonneg fun a _ => h0 a j) hj)
  have hcdec0 : 0 ≤ cdec := sum_nonneg fun j _ => sum_nonneg fun a _ => by
    have := cnst_nonneg n
    positivity
  set K₁ : ℝ := Fintype.card ι * cdec ^ 2 * (Cw 0 + Cw 1)
  have hK₁ : 0 ≤ K₁ := by have := hCw0 0; have := hCw0 1; positivity
  set δ : ℝ := 1 / (2 * (1 + K₁))
  have hδ : 0 < δ := by positivity
  set K₂ : ℝ := Fintype.card ι * (Hm * cI) ^ 2 * CW
  have hK₂ : 0 ≤ K₂ := by positivity
  set ρ : ℝ := min R₁ (1 / (2 * (1 + K₂)))
  have hρ : 0 < ρ := lt_min hR₁ (by positivity)
  obtain ⟨R, hR⟩ := height_of_ratio hn hδ
  obtain ⟨T, hTdet, hT⟩ := exists_net (n := n) R ρ hρ
  refine ⟨(T ×ˢ t).image fun p => ((p.1, p.2) : AdelicGL n), fun F hF hz => ?_⟩
  have hFs : ∀ i, RealSmooth (F i) := fun i => (hA _ (hF.mem i)).realSmooth
  have hstep : ∀ B : ℝ, 0 ≤ B → (∀ x, adNorm x = 1 → T0 F x ≤ B) →
      ∀ x, adNorm x = 1 → T0 F x ≤ B / 2 := by
    intro B hB0 hB x hx
    obtain ⟨γ, s, hs, k, hk, rfl, hdet⟩ := slice_reduce x
    obtain ⟨j, hj, hjk⟩ := ht k hk
    rw [hx] at hdet
    have hT0 : T0 F (rationalPoint γ * (s, k)) = T0 F (s, j) := by
      unfold T0
      refine sum_congr rfl fun i _ => ?_
      rw [(hA _ (hF.mem i)).rational γ, level_eq (hF.level i) hjk]
    rw [hT0]
    have hsj : adNorm ((s, j) : AdelicGL n) = 1 := by
      rw [adNorm_of_mem_Kf (htK j hj)]
      exact hdet.symm
    by_cases hcase : ∃ a : Fin (n - 1),
        √(sdiag s ⟨a.1 + 1, by omega⟩) / √(sdiag s ⟨a.1, by omega⟩) < δ
    · obtain ⟨a, ha⟩ := hcase
      have hi : ∀ i, ‖F i (s, j)‖ ^ 2 ≤ cdec ^ 2 * δ ^ 2 * (Cw 0 + Cw 1) * B := by
        intro i
        have hP := per_of_level (hA _ (hF.mem i)) (hF.level i) (hLU (a.1 + 1) j)
        have hK : ∀ b : List (Idx n), b.length ≤ 1 → ∀ x,
            ‖bword b (F i) (unip (a.1 + 1) (scl (L (a.1 + 1) j) x) * s, j)‖ ≤
              √((Cw 0 + Cw 1) * B) := by
          intro b hb x
          apply norm_le_sqrt_of
          have h1 := sq_le_Tv (fun b i => bword b (F i) (unip (a.1 + 1) (scl (L (a.1 + 1) j) x) * s, j))
            (b := b) rfl i
          have h2 := hCw b.length F hFs hF.lap hF.cen B hB0 hB
            (unip (a.1 + 1) (scl (L (a.1 + 1) j) x) * s, j)
            (by rw [adNorm_unip_mul, hsj, Real.log_one, abs_zero])
          have hCb : Cw b.length ≤ Cw 0 + Cw 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> rw [h] <;>
              linarith [hCw0 0, hCw0 1]
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hCb hB0))
        have hd := decay_one (hA _ (hF.mem i)) (hc _ (hF.mem i)) (Nat.succ_pos a.1)
          (by omega) (hL _ _) hP hs hK
        have hfin : (⟨a.1 + 1 - 1, by omega⟩ : Fin n) = ⟨a.1, by omega⟩ := Fin.ext (by simp)
        rw [hfin] at hd
        have hr0 : 0 ≤ √(sdiag s ⟨a.1 + 1, by omega⟩) / √(sdiag s ⟨a.1, by omega⟩) := by positivity
        have hc1 := hcdec (a.1 + 1) (mem_range.mpr (by omega)) j hj
        have hsq0 : 0 ≤ √((Cw 0 + Cw 1) * B) := Real.sqrt_nonneg _
        have hle : ‖F i (s, j)‖ ≤ cdec * δ * √((Cw 0 + Cw 1) * B) := by
          refine hd.trans ?_
          have h0 : 0 ≤ cI ^ 2 * L (a.1 + 1) j * cnst n := by
            have := cnst_nonneg n
            positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 ha.le hr0 hcdec0) hsq0
        calc ‖F i (s, j)‖ ^ 2 ≤ (cdec * δ * √((Cw 0 + Cw 1) * B)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = cdec ^ 2 * δ ^ 2 * (Cw 0 + Cw 1) * B := by
              rw [mul_pow, Real.sq_sqrt (by have := hCw0 0; have := hCw0 1; positivity)]
              ring
      have hsum : T0 F (s, j) ≤ K₁ * δ ^ 2 * B := by
        unfold T0
        refine (sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      have hsmall := small_sq hK₁ hδ.le le_rfl
      nlinarith
    · push Not at hcase
      have hH := hR s hs hdet.symm hcase
      obtain ⟨y', hy'T, hball⟩ := hT s hH hdet.symm
      set z := y'⁻¹ * s
      have hsz : y' * z = s := by simp [z]
      have hzB : toPi (z : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₁ :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hball)
      have hy'j : adNorm ((y', j) : AdelicGL n) = 1 := by
        rw [adNorm_of_mem_Kf (htK j hj), hTdet y' hy'T]
      have hW : ∀ w : GL (Fin n) ℝ, toPi (w : Matrix (Fin n) (Fin n) ℝ) ∈ Metric.closedBall (c1 n) R₁ →
          ∀ i (rs : Idx n), ‖lieDeriv (single rs.1 rs.2 (1 : ℝ)) (F i) (y' * w, j)‖ ≤ √(CW * B) := by
        intro w hw i rs
        apply norm_le_sqrt_of
        have h1 := sq_le_Tv (fun b i => bword b (F i) (y' * w, j)) (b := [rs]) rfl i
        have h2 := hCW F hFs hF.lap hF.cen B hB0 hB (y' * w, j)
          (by rw [adNorm_mul_real, hy'j, one_mul]; exact hl w hw)
        exact h1.trans h2
      have hi : ∀ i, ‖F i (s, j)‖ ^ 2 ≤ K₂ / Fintype.card ι * ρ ^ 2 * B := by
        intro i
        have hlip := lip_ball (hFs i) hR1 hHm y' j (Real.sqrt_nonneg _) (fun w hw rs => hW w hw i rs)
          z hzB
        have h0 : F i (y', j) = 0 :=
          hz _ (mem_image.mpr ⟨(y', j), mem_product.mpr ⟨hy'T, hj⟩, rfl⟩) i
        rw [h0, sub_zero, hsz] at hlip
        have hd : ‖toPi (z : Matrix (Fin n) (Fin n) ℝ) - c1 n‖ ≤ ρ := (mem_ball_iff_norm.mp hball).le
        have hle : ‖F i (s, j)‖ ≤ Hm * (cI * √(CW * B)) * ρ :=
          hlip.trans (mul_le_mul_of_nonneg_left hd (by positivity))
        have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
        calc ‖F i (s, j)‖ ^ 2 ≤ (Hm * (cI * √(CW * B)) * ρ) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = K₂ / Fintype.card ι * ρ ^ 2 * B := by
              simp only [K₂]
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              field_simp
      have hsum : T0 F (s, j) ≤ K₂ * ρ ^ 2 * B := by
        unfold T0
        refine (sum_le_sum fun i _ => hi i).trans ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_mul]
          positivity
        · have : (Fintype.card ι : ℝ) * (K₂ / Fintype.card ι * ρ ^ 2 * B) = K₂ * ρ ^ 2 * B := by
            field_simp
          rw [this]
      have hsmall := small_sq hK₂ hρ.le (min_le_right _ _)
      nlinarith
  obtain ⟨B₀, hB₀⟩ := bdd_slice hn hA hc hU hF
  set B₁ := max B₀ 0
  have hiter : ∀ k : ℕ, ∀ x, adNorm x = 1 → T0 F x ≤ B₁ / 2 ^ k := by
    intro k
    induction k with
    | zero =>
        intro x hx
        rw [pow_zero, div_one]
        exact (hB₀ x hx).trans (le_max_left _ _)
    | succ k ih =>
        intro x hx
        have := hstep (B₁ / 2 ^ k) (by positivity) ih x hx
        rwa [pow_succ, ← div_div]
  have hslice : ∀ x, adNorm x = 1 → T0 F x ≤ 0 := by
    intro x hx
    have hlim : Tendsto (fun k : ℕ => B₁ / 2 ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact ge_of_tendsto' hlim fun k => hiter k x hx
  intro i
  funext x
  have hall := (T0_band hFs hF.cen hn0 hslice x).trans (le_of_eq (mul_zero _))
  have h1 : ‖F i x‖ ^ 2 ≤ T0 F x :=
    single_le_sum (f := fun i => ‖F i x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 : ‖F i x‖ ^ 2 = 0 := le_antisymm (h1.trans hall) (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h2
  exact h2

end Selberg.Automorphic.Reduce
