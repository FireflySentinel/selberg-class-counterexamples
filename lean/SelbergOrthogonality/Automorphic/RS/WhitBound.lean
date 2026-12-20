module

public import SelbergOrthogonality.Automorphic.RS.Conv
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.Reduce.Umg
public import SelbergOrthogonality.Automorphic.Reduce.HCCore
public import SelbergOrthogonality.Automorphic.Measure.IwasawaNA

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Reduce (one_le_realHeight realHeight_mul_le continuous_realHeight bword
  bword_cons wl sum_wl_succ lieDeriv_expand' lieDeriv_sum realSmooth_bword umg Kf Kf_classes
  realHeight_eq absSum)
open Selberg.Automorphic.Measure (aGL aGL_val Ksub)

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem chi_norm (j : ℕ) (a : Fin n → ℝ) : ‖chi j a‖ = 1 := by
  rw [chi, show (2 * Real.pi * Complex.I * (lin j a : ℂ)) = ((2 * Real.pi * lin j a : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem stage_rmul (M : ℕ) (F : GL (Fin n) ℝ → ℂ) (r : GL (Fin n) ℝ) :
    ∀ d y, stage M (fun z => F (z * r)) d y = stage M F d (y * r)
  | 0, _ => rfl
  | d + 1, y => by
    change colAvg M (n - 1 - d) (stage M (fun z => F (z * r)) d) y =
      colAvg M (n - 1 - d) (stage M F d) (y * r)
    simp only [colAvg, stage_rmul M F r d, mul_assoc]

def vT (n : ℕ) : ℝ := (volume : Measure (UnitAddTorus (Fin n))).real Set.univ

def Ecol (n M : ℕ) : ℝ := 1 + 2 * (n : ℝ) ^ 2 * (1 + n * M)

theorem Ecol_nonneg (n M : ℕ) : 0 ≤ Ecol n M := by
  unfold Ecol
  positivity

theorem colGL_inv_eq (j : ℕ) (z : Fin n → ℝ) : (colGL j z)⁻¹ = colGL j (-z) :=
  inv_eq_of_mul_eq_one_right (by rw [colGL_mul, add_neg_cancel, colGL_zero])

theorem absSum_colM_le (j : ℕ) (z : Fin n → ℝ) :
    absSum (colM j z) ≤ (n : ℝ) ^ 2 * (1 + ∑ s, |z s|) := by
  have hz : 0 ≤ ∑ s, |z s| := sum_nonneg fun _ _ => abs_nonneg _
  have he : ∀ r c, |colM j z r c| ≤ 1 + ∑ s, |z s| := by
    intro r c
    simp only [colM, colN, Matrix.add_apply, of_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [one_apply]
      split_ifs <;> simp
    · split_ifs
      · exact single_le_sum (f := fun s => |z s|) (fun _ _ => abs_nonneg _) (mem_univ r)
      · simpa using hz
  calc absSum (colM j z) ≤ ∑ _r : Fin n, ∑ _c : Fin n, (1 + ∑ s, |z s|) :=
        sum_le_sum fun r _ => sum_le_sum fun c _ => he r c
    _ = (n : ℝ) ^ 2 * (1 + ∑ s, |z s|) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem realHeight_colGL_le (j : ℕ) (z : Fin n → ℝ) :
    realHeight (colGL j z) ≤ 1 + 2 * (n : ℝ) ^ 2 * (1 + ∑ s, |z s|) := by
  rw [realHeight_eq, colGL_inv_eq, coe_colGL, coe_colGL]
  have h1 := absSum_colM_le j z
  have h2 := absSum_colM_le j (-z)
  simp only [Pi.neg_apply, abs_neg] at h2
  linarith

theorem realHeight_colGL_smul_le (M j : ℕ) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) : realHeight (colGL j ((M : ℝ) • x)) ≤ Ecol n M := by
  refine (realHeight_colGL_le j _).trans ?_
  have hs : ∑ s, |((M : ℝ) • x) s| ≤ n * M := by
    calc ∑ s, |((M : ℝ) • x) s| ≤ ∑ _s : Fin n, (M : ℝ) := sum_le_sum fun s _ => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hx.1 s)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg M) (hx.2 s)
      _ = n * M := by simp
  unfold Ecol
  have := sq_nonneg (n : ℝ)
  nlinarith

theorem stage_bound (M N : ℕ) (F : GL (Fin n) ℝ → ℂ) (C : ℝ)
    (hF : ∀ y, ‖F y‖ ≤ C * realHeight y ^ N) :
    ∀ d y, ‖stage M F d y‖ ≤ (vT n * Ecol n M ^ N) ^ d * C * realHeight y ^ N := by
  have hv : 0 ≤ vT n := measureReal_nonneg
  have hC : 0 ≤ C := by
    nlinarith [pow_pos (realHeight_pos (1 : GL (Fin n) ℝ)) N, norm_nonneg (F 1), hF 1]
  intro d
  induction d with
  | zero =>
    intro y
    change ‖F y‖ ≤ (vT n * Ecol n M ^ N) ^ 0 * C * realHeight y ^ N
    rw [pow_zero, one_mul]
    exact hF y
  | succ d ih =>
    intro y
    change ‖colAvg M (n - 1 - d) (stage M F d) y‖ ≤ _
    rw [colAvg_eq]
    have hKC : 0 ≤ (vT n * Ecol n M ^ N) ^ d * C :=
      mul_nonneg (pow_nonneg (mul_nonneg hv (pow_nonneg (Ecol_nonneg n M) N)) d) hC
    have hy : 0 ≤ realHeight y ^ N := pow_nonneg (realHeight_pos y).le N
    refine (torusAvg_norm_le (B := (vT n * Ecol n M ^ N) ^ d * C *
      (Ecol n M ^ N * realHeight y ^ N)) fun x hx => ?_).trans (le_of_eq ?_)
    · rw [norm_mul, chi_norm, mul_one]
      refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ hKC)
      calc realHeight (colGL (n - 1 - d) ((M : ℝ) • x) * y) ^ N
          ≤ (realHeight (colGL (n - 1 - d) ((M : ℝ) • x)) * realHeight y) ^ N :=
            pow_le_pow_left₀ (realHeight_pos _).le (realHeight_mul_le _ _) N
        _ = realHeight (colGL (n - 1 - d) ((M : ℝ) • x)) ^ N * realHeight y ^ N := mul_pow _ _ _
        _ ≤ Ecol n M ^ N * realHeight y ^ N := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (realHeight_pos _).le (realHeight_colGL_smul_le M _ hx) N) hy
    · unfold vT
      ring

theorem lin_single {i j : Fin n} (hij : (j : ℕ) = i + 1) (x : ℝ) :
    lin (j : ℕ) (Pi.single i x) = x := by
  unfold lin
  rw [Finset.sum_eq_single i]
  · simp [hij.symm, j.isLt]
  · intro r _ hr
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext (by omega)) hr
  · simp

theorem chi_half {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    chi (j : ℕ) (-(Pi.single i (1 / 2 : ℝ))) = -1 := by
  rw [chi, lin_neg, lin_single hij]
  have e : (2 * Real.pi * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) = -(Real.pi * Complex.I) := by
    push_cast
    ring
  rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

def Yc (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * colN j (Pi.single i (1 : ℝ)) *
    (k : Matrix (Fin n) (Fin n) ℝ)

def uc (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n) (t : ℝ) : GL (Fin n) ℝ :=
  k⁻¹ * colGL j (Pi.single i t) * k

theorem continuous_uc (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n) : Continuous (uc k j i) :=
  (continuous_const.mul ((continuous_colGL j).comp (continuous_single i))).mul continuous_const

theorem uc_zero (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n) : uc k j i 0 = 1 := by
  simp [uc, colGL_zero]

theorem hasDerivAt_line {ψ : Fn n} (hψ : RealSmooth ψ) {c : ℝ → GL (Fin n) ℝ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ t, (c t : Matrix (Fin n) (Fin n) ℝ) = A + t • B)
    (h : GL (Fin n) FiniteAdeles) (t : ℝ) :
    HasDerivAt (fun t => ψ (c t, h))
      (fderiv ℝ (realFun ψ h) (toPi (c t : Matrix (Fin n) (Fin n) ℝ)) (toPi B)) t := by
  have e2 : toPi A + t • toPi B = toPi (c t : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hc t]
    rfl
  have e : (fun t => ψ (c t, h)) = realFun ψ h ∘ fun t : ℝ => toPi A + t • toPi B := by
    funext s
    simp only [Function.comp]
    rw [← realFun_toPi ψ h (c s), hc s]
    rfl
  have hmem : toPi A + t • toPi B ∈ unitSet n := by
    rw [e2]
    exact toPi_mem _
  have hF : HasFDerivAt (realFun ψ h) (fderiv ℝ (realFun ψ h) (toPi A + t • toPi B))
      (toPi A + t • toPi B) :=
    ((((realSmooth_iff.mp hψ) h).differentiableOn (by simp)).differentiableAt
      (isOpen_unitSet.mem_nhds hmem)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => toPi A + t • toPi B) (toPi B) t := by
    simpa using ((hasDerivAt_id t).smul_const (toPi B)).const_add (toPi A)
  rw [e, ← e2]
  exact hF.comp_hasDerivAt t hline

theorem colN_single (j : ℕ) (i : Fin n) (t : ℝ) :
    colN j (Pi.single i t) = t • colN j (Pi.single i (1 : ℝ)) := by
  rw [← colN_smul]
  congr 1
  funext r
  by_cases hr : r = i
  · subst hr
    simp
  · simp [hr]

theorem Yc_mul_Yc (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n) : Yc k j i * Yc k j i = 0 := by
  simp only [Yc, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (k : Matrix (Fin n) (Fin n) ℝ), Units.mul_inv, Matrix.one_mul,
    ← Matrix.mul_assoc (colN j _), colN_mul_colN, Matrix.zero_mul, Matrix.mul_zero]

theorem hasDerivAt_conj {ψ : Fn n} (hψ : RealSmooth ψ) (z k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n)
    (h : GL (Fin n) FiniteAdeles) (t : ℝ) :
    HasDerivAt (fun t => ψ (z * uc k j i t, h)) (lieDeriv (Yc k j i) ψ (z * uc k j i t, h)) t := by
  have hc : ∀ t, ((z * uc k j i t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (z : Matrix (Fin n) (Fin n) ℝ) + t • ((z : Matrix (Fin n) (Fin n) ℝ) * Yc k j i) := by
    intro t
    simp only [uc, Yc, Units.val_mul, coe_colGL, colM, colN_single j i t, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [Units.inv_mul, Matrix.mul_one]
  have hd := hasDerivAt_line hψ hc h t
  have hY : ((z * uc k j i t : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Yc k j i =
      (z : Matrix (Fin n) (Fin n) ℝ) * Yc k j i := by
    rw [hc t, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Yc_mul_Yc, Matrix.mul_zero,
      smul_zero, add_zero]
  rw [hψ.lieDeriv_eq]
  simp only
  rw [hY]
  exact hd

theorem perR_lieDeriv {ψ : Fn n} {M : ℕ} {h : GL (Fin n) FiniteAdeles}
    (hP : PerR M fun y => ψ (y, h)) (X : Matrix (Fin n) (Fin n) ℝ) :
    PerR M fun y => lieDeriv X ψ (y, h) := by
  intro j k y
  have hP' : ∀ z, ψ (colGL j ((M : ℝ) • intV k) * z, h) = ψ (z, h) := fun z => hP j k z
  simp only [lieDeriv, mul_assoc, hP']

theorem sub_eq_convK {ψ : Fn n} (hψ : RealSmooth ψ) (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n)
    (h : GL (Fin n) FiniteAdeles) {s : ℝ} (hs : 0 ≤ s) (z : GL (Fin n) ℝ) :
    ψ (z, h) - ψ (z * uc k j i s, h) = convK (volume.restrict (Set.Ioc 0 s)) (fun _ => -1)
      (uc k j i) (fun y => lieDeriv (Yc k j i) ψ (y, h)) z := by
  have hcont : Continuous fun t => lieDeriv (Yc k j i) ψ (z * uc k j i t, h) :=
    ((hψ.lieDerivSmooth _).continuous h).comp (continuous_const.mul (continuous_uc k j i))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_conj hψ z k j i h t) (hcont.intervalIntegrable 0 s)
  simp only [convK]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hs, hint, uc_zero, mul_one]
  ring

theorem kernel_uc (k : GL (Fin n) ℝ) (j : ℕ) (i : Fin n) (s : ℝ) :
    Kernel (volume.restrict (Set.Ioc 0 s)) (fun _ => (-1 : ℂ)) (uc k j i) where
  meas := aestronglyMeasurable_const
  mu := (continuous_uc k j i).measurable
  int N := (Continuous.integrableOn_Icc (continuous_const.mul
    ((continuous_realHeight.comp (continuous_uc k j i)).pow N))).mono_set Set.Ioc_subset_Icc_self

theorem aGL_conj {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (k : GL (Fin n) ℝ) {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (t : ℝ) :
    aGL a * k * uc k j i t = colGL (j : ℕ) (Pi.single i (a i / a j * t)) * (aGL a * k) := by
  have hj : a j ≠ 0 := (ha j).ne'
  have hd : diagonal a * colM (j : ℕ) (Pi.single i t) =
      colM (j : ℕ) (Pi.single i (a i / a j * t)) * diagonal a := by
    ext r c
    rw [diagonal_mul, mul_diagonal]
    simp only [colM, colN, Matrix.add_apply, of_apply, one_apply, Pi.single_apply]
    by_cases h2 : (c : ℕ) = j ∧ (r : ℕ) < j
    · have hc : c = j := Fin.ext h2.1
      have hrc : r ≠ c := fun e => by rw [e] at h2; omega
      subst hc
      by_cases hri : r = i
      · subst hri
        simp only [hrc, h2, and_self, ite_true, ite_false]
        field_simp
        ring
      · simp only [hrc, h2, hri, and_self, ite_true, ite_false]
        ring
    · by_cases hrc : r = c
      · subst hrc
        simp only [h2, ite_true, ite_false]
        ring
      · simp only [hrc, h2, ite_false]
        ring
  refine Units.ext ?_
  simp only [uc, Units.val_mul, coe_colGL, aGL_val fun i => (ha i).ne']
  calc diagonal a * (k : Matrix (Fin n) (Fin n) ℝ) *
        (((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * colM (j : ℕ) (Pi.single i t) *
          (k : Matrix (Fin n) (Fin n) ℝ))
      = diagonal a * ((k : Matrix (Fin n) (Fin n) ℝ) *
          ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * colM (j : ℕ) (Pi.single i t) *
          (k : Matrix (Fin n) (Fin n) ℝ) := by simp only [Matrix.mul_assoc]
    _ = colM (j : ℕ) (Pi.single i (a i / a j * t)) * (diagonal a * (k : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [Units.mul_inv, Matrix.mul_one, hd, Matrix.mul_assoc]

theorem whitR_step {ψ : Fn n} (hψ : RealSmooth ψ) {M : ℕ} (hM : 0 < M)
    {h : GL (Fin n) FiniteAdeles} (hP : PerR M fun y => ψ (y, h)) (k : GL (Fin n) ℝ)
    {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (hmod : ModGrowth fun y => lieDeriv (Yc k j i) ψ (y, h)) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    4 * (a i / a j) * ‖whitR M (fun y => ψ (y, h)) (aGL a * k)‖ ≤
      ‖whitR M (fun y => lieDeriv (Yc k j i) ψ (y, h)) (aGL a * k)‖ := by
  set f : GL (Fin n) ℝ → ℂ := fun y => ψ (y, h) with hf
  set F : GL (Fin n) ℝ → ℂ := fun y => lieDeriv (Yc k j i) ψ (y, h) with hF
  have hfc : Continuous f := hψ.continuous h
  have hFc : Continuous F := (hψ.lieDerivSmooth _).continuous h
  have hPF : PerR M F := perR_lieDeriv hP _
  set c := a i / a j with hc
  have hc0 : 0 < c := div_pos (ha i) (ha j)
  set s := 1 / (2 * c) with hs
  have hs0 : 0 < s := by positivity
  have hcs : c * s = 1 / 2 := by
    rw [hs]
    field_simp
  set y := aGL a * k with hy
  set u := uc k (j : ℕ) i with hu
  have hyu : ∀ t, y * u t = colGL (j : ℕ) (Pi.single i (c * t)) * y := fun t => aGL_conj ha k hij t
  have hWf : whitR M f (y * u s) = -whitR M f y := by
    rw [hyu, whitR_eqv hM hP hfc, hcs, chi_half hij]
    ring
  have hWF : ∀ t, ‖whitR M F (y * u t)‖ = ‖whitR M F y‖ := by
    intro t
    rw [hyu, whitR_eqv hM hPF hFc, norm_mul, chi_norm, one_mul]
  have hg : PerR M fun z => (-1 : ℂ) * f (z * u s) := fun j' k' z => by
    show (-1 : ℂ) * f (colGL j' ((M : ℝ) • intV k') * z * u s) = (-1 : ℂ) * f (z * u s)
    rw [mul_assoc]
    exact congrArg (fun w => (-1 : ℂ) * w) (hP j' k' _)
  have hgc : Continuous fun z => (-1 : ℂ) * f (z * u s) :=
    continuous_const.mul (hfc.comp (continuous_id.mul continuous_const))
  have hlin : whitR M (fun z => f z - f (z * u s)) y = whitR M f y - whitR M f (y * u s) := by
    have e1 : (fun z => f z - f (z * u s)) = fun z => f z + (-1 : ℂ) * f (z * u s) :=
      funext fun z => by ring
    have a1 := congrFun (stage_add hM hP hfc hg hgc n le_rfl) y
    have a2 := congrFun (stage_smul M (-1) (fun z => f (z * u s)) n) y
    have a3 := stage_rmul M f (u s) n y
    rw [e1]
    change stage M (fun z => f z + (-1 : ℂ) * f (z * u s)) n y = stage M f n y - stage M f n (y * u s)
    rw [a1, a2, a3]
    ring
  have hconv : (fun z => f z - f (z * u s)) =
      convK (volume.restrict (Set.Ioc 0 s)) (fun _ => -1) u F :=
    funext fun z => sub_eq_convK hψ k j i h hs0.le z
  have e := congrFun (stage_convK (kernel_uc k (j : ℕ) i s) hFc hmod M n) y
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) s)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hvol : (volume.restrict (Set.Ioc (0 : ℝ) s)).real Set.univ = s := by
    simp [Measure.real, hs0.le]
  have hbound : ‖convK (volume.restrict (Set.Ioc 0 s)) (fun _ => (-1 : ℂ)) u (whitR M F) y‖ ≤
      ‖whitR M F y‖ * s := by
    simp only [convK]
    refine (norm_integral_le_of_norm_le_const (C := ‖whitR M F y‖)
      (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · rw [norm_mul, norm_neg, norm_one, one_mul, hWF]
    · rw [hvol]
  have h2 : (2 : ℂ) * whitR M f y = convK (volume.restrict (Set.Ioc 0 s)) (fun _ => -1) u
      (whitR M F) y := by
    calc (2 : ℂ) * whitR M f y = whitR M f y - whitR M f (y * u s) := by rw [hWf]; ring
      _ = whitR M (fun z => f z - f (z * u s)) y := hlin.symm
      _ = whitR M (convK (volume.restrict (Set.Ioc 0 s)) (fun _ => -1) u F) y := by rw [hconv]
      _ = _ := e
  have h3 : 2 * ‖whitR M f y‖ ≤ ‖whitR M F y‖ * s := by
    have := congrArg norm h2
    rw [norm_mul, Complex.norm_ofNat] at this
    rw [this]
    exact hbound
  calc 4 * c * ‖whitR M f y‖ = 2 * c * (2 * ‖whitR M f y‖) := by ring
    _ ≤ 2 * c * (‖whitR M F y‖ * s) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ‖whitR M F y‖ := by
      rw [hs]
      field_simp

def lieW (k : GL (Fin n) ℝ) (L : List (Fin n × Fin n)) (ψ : Fn n) : Fn n :=
  L.foldr (fun p χ => lieDeriv (Yc k (p.2 : ℕ) p.1) χ) ψ

def coefD (k : GL (Fin n) ℝ) : List (Fin n × Fin n) → List (Cusp.Idx n) → ℝ
  | p :: L, e :: b => Yc k (p.2 : ℕ) p.1 e.1 e.2 * coefD k L b
  | _, _ => 1

theorem realSmooth_lieW {ψ : Fn n} (hψ : RealSmooth ψ) (k : GL (Fin n) ℝ) :
    ∀ L : List (Fin n × Fin n), RealSmooth (lieW k L ψ)
  | [] => hψ
  | _ :: L => (realSmooth_lieW hψ k L).lieDerivSmooth _

theorem perR_lieW {ψ : Fn n} {M : ℕ} {h : GL (Fin n) FiniteAdeles} (hP : PerR M fun y => ψ (y, h))
    (k : GL (Fin n) ℝ) : ∀ L : List (Fin n × Fin n), PerR M fun y => lieW k L ψ (y, h)
  | [] => hP
  | _ :: L => perR_lieDeriv (perR_lieW hP k L) _

theorem lieW_eq {ψ : Fn n} (hψ : RealSmooth ψ) (k : GL (Fin n) ℝ) :
    ∀ L : List (Fin n × Fin n),
      lieW k L ψ = ∑ b ∈ wl L.length, ((coefD k L b : ℝ) : ℂ) • bword b ψ
  | [] => by simp [lieW, wl, coefD, bword]
  | p :: L => by
    have hexp : ∀ (b : List (Cusp.Idx n)) (X : Matrix (Fin n) (Fin n) ℝ), lieDeriv X (bword b ψ) =
        ∑ e : Cusp.Idx n, ((X e.1 e.2 : ℝ) : ℂ) • bword [e] (bword b ψ) :=
      fun b X => lieDeriv_expand' (realSmooth_bword hψ b) X
    rw [show lieW k (p :: L) ψ = lieDeriv (Yc k (p.2 : ℕ) p.1) (lieW k L ψ) from rfl, lieW_eq hψ k L,
      List.length_cons, sum_wl_succ,
      lieDeriv_sum _ _ fun b _ => (realSmooth_bword hψ b).smul _]
    simp only [lieDeriv_smul, hexp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [coefD]
    congr 1
    push_cast
    ring

theorem abs_le_one_of_orth {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) (a b : Fin n) :
    |(k : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
  have h1 := congrFun (congrFun hk b) b
  simp only [mul_apply, transpose_apply, one_apply_eq] at h1
  rw [← sq_le_one_iff_abs_le_one, ← h1, sq]
  exact single_le_sum (f := fun c => (k : Matrix (Fin n) (Fin n) ℝ) c b *
    (k : Matrix (Fin n) (Fin n) ℝ) c b) (fun c _ => mul_self_nonneg _) (mem_univ a)

theorem abs_inv_le_one_of_orth {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) (a b : Fin n) :
    |((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
  rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv hk, transpose_apply]
  exact abs_le_one_of_orth hk b a

theorem abs_Yc_le {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) (j : ℕ) (i r s : Fin n) :
    |Yc k j i r s| ≤ (n : ℝ) ^ 2 + 1 := by
  have hN : ∀ p q : Fin n, |colN j (Pi.single i (1 : ℝ)) p q| ≤ 1 := by
    intro p q
    simp only [colN, of_apply, Pi.single_apply]
    split_ifs <;> simp
  have h1 : ∀ q, |(((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      colN j (Pi.single i (1 : ℝ))) r q| ≤ n := by
    intro q
    rw [mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p, |((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) r p *
          colN j (Pi.single i (1 : ℝ)) p q| ≤ ∑ _p : Fin n, (1 : ℝ) := sum_le_sum fun p _ => by
          rw [abs_mul]
          simpa using mul_le_mul (abs_inv_le_one_of_orth hk r p) (hN p q) (abs_nonneg _)
            zero_le_one
      _ = n := by simp
  rw [Yc, mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ q, |(((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        colN j (Pi.single i (1 : ℝ))) r q * (k : Matrix (Fin n) (Fin n) ℝ) q s|
        ≤ ∑ _q : Fin n, (n : ℝ) := sum_le_sum fun q _ => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_of_orth hk q s)).trans (h1 q)
    _ = (n : ℝ) ^ 2 := by simp [sq]
    _ ≤ (n : ℝ) ^ 2 + 1 := by linarith

theorem abs_coefD_le {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) :
    ∀ (L : List (Fin n × Fin n)) (b : List (Cusp.Idx n)),
      |coefD k L b| ≤ ((n : ℝ) ^ 2 + 1) ^ L.length
  | [], b => by cases b <;> simp [coefD]
  | p :: L, [] => by
    show |(1 : ℝ)| ≤ _
    rw [abs_one]
    exact one_le_pow₀ (by nlinarith [sq_nonneg (n : ℝ)])
  | p :: L, e :: b => by
    rw [coefD, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (abs_Yc_le hk _ _ _ _) (abs_coefD_le hk L b) (abs_nonneg _) (by positivity)

theorem norm_lieW_le {ψ : Fn n} (hψ : RealSmooth ψ) {k : GL (Fin n) ℝ} (hk : IsOrthogonal k)
    (L : List (Fin n × Fin n)) (g : AdelicGL n) :
    ‖lieW k L ψ g‖ ≤ ((n : ℝ) ^ 2 + 1) ^ L.length * ∑ b ∈ wl L.length, ‖bword b ψ g‖ := by
  rw [lieW_eq hψ k L, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_coefD_le hk L b) (norm_nonneg _)

theorem whitR_lieW_bound {φ : Fn n} (hφ : RealSmooth φ) (P : ℕ) {h : GL (Fin n) FiniteAdeles}
    {N m : ℕ} {B : List (Cusp.Idx n) → ℝ} {Q : ℝ}
    (hb : ∀ b ∈ wl m, ∀ g, ‖bword b φ (g, h)‖ ≤ B b * Q * realHeight g ^ N) (hQ : 0 ≤ Q)
    {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) {L : List (Fin n × Fin n)} (hL : L.length = m)
    (y : GL (Fin n) ℝ) :
    ‖whitR P (fun y => lieW k L φ (y, h)) y‖ ≤ (vT n * Ecol n P ^ N) ^ n *
      (((n : ℝ) ^ 2 + 1) ^ m * ∑ b ∈ wl m, |B b|) * Q * realHeight y ^ N := by
  have hF : ∀ z, ‖lieW k L φ (z, h)‖ ≤
      (((n : ℝ) ^ 2 + 1) ^ m * ∑ b ∈ wl m, |B b|) * Q * realHeight z ^ N := by
    intro z
    refine (norm_lieW_le hφ hk L (z, h)).trans ?_
    rw [hL]
    calc ((n : ℝ) ^ 2 + 1) ^ m * ∑ b ∈ wl m, ‖bword b φ (z, h)‖
        ≤ ((n : ℝ) ^ 2 + 1) ^ m * ∑ b ∈ wl m, |B b| * Q * realHeight z ^ N :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun b hb' => (hb b hb' z).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hQ)
              (pow_nonneg (realHeight_pos z).le N))) (by positivity)
      _ = _ := by
          rw [← sum_mul, ← sum_mul]
          ring
  exact (stage_bound P N (fun z => lieW k L φ (z, h)) _ hF n y).trans (le_of_eq (by ring))

theorem whitR_iter {φ : Fn n} (hφ : RealSmooth φ) {M : ℕ} (hM : 0 < M)
    {h : GL (Fin n) FiniteAdeles} (hP : PerR M fun y => φ (y, h)) (k : GL (Fin n) ℝ)
    (hmod : ∀ L : List (Fin n × Fin n), ModGrowth fun y => lieW k L φ (y, h))
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    ∀ L : List (Fin n × Fin n), (∀ p ∈ L, (p.2 : ℕ) = p.1 + 1) →
      (L.map fun p => 4 * (a p.1 / a p.2)).prod * ‖whitR M (fun y => φ (y, h)) (aGL a * k)‖ ≤
        ‖whitR M (fun y => lieW k L φ (y, h)) (aGL a * k)‖
  | [], _ => by simp [lieW]
  | p :: L, hL => by
    have ih := whitR_iter hφ hM hP k hmod ha L fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hstep := whitR_step (realSmooth_lieW hφ k L) hM (perR_lieW hP k L) k
      (hL p (by simp)) (hmod (p :: L)) ha
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih
      (by have := ha p.1; have := ha p.2; positivity)).trans hstep

theorem prod_flat_list (M : ℕ) (f : Fin n × Fin n → ℝ) : ∀ l : List (Fin n × Fin n),
    ((l.flatMap fun p => List.replicate M p).map f).prod = (l.map fun p => f p ^ M).prod
  | [] => rfl
  | p :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, prod_flat_list M f l, List.map_cons,
      List.prod_cons, List.map_replicate, List.prod_replicate]

theorem prod_flat (S : Finset (Fin n × Fin n)) (M : ℕ) (f : Fin n × Fin n → ℝ) :
    ((S.toList.flatMap fun p => List.replicate M p).map f).prod = ∏ p ∈ S, f p ^ M := by
  rw [prod_flat_list, Finset.prod_map_toList]

theorem length_flat (S : Finset (Fin n × Fin n)) (M : ℕ) :
    (S.toList.flatMap fun p => List.replicate M p).length = M * S.card := by
  simp [List.length_flatMap, mul_comm]

theorem pow_one_add_le {x : ℝ} (hx : 0 ≤ x) (M : ℕ) : (1 + x) ^ M ≤ 2 ^ M * (1 + x ^ M) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ ≤ 2 ^ M * (1 + x ^ M) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx M])
  · calc (1 + x) ^ M ≤ (2 * x) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ = 2 ^ M * x ^ M := mul_pow 2 x M
      _ ≤ 2 ^ M * (1 + x ^ M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem realHeight_orth_le {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) :
    realHeight k ≤ 1 + 2 * (n : ℝ) ^ 2 := by
  have hs : ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ a b, |A a b| ≤ 1) → absSum A ≤ (n : ℝ) ^ 2 := by
    intro A hA
    calc absSum A ≤ ∑ _a : Fin n, ∑ _b : Fin n, (1 : ℝ) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hA a b
      _ = (n : ℝ) ^ 2 := by simp [sq]
  rw [realHeight_eq]
  linarith [hs _ (abs_le_one_of_orth hk), hs _ (abs_inv_le_one_of_orth hk)]

theorem continuous_whit {φ : Fn n} (hφ : WhitOK φ) : Continuous (whit φ) := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, h₀⟩
  obtain ⟨M, hM, hP⟩ := perR_of hφ h₀
  have hopen : IsOpen {h : GL (Fin n) FiniteAdeles | h₀⁻¹ * h ∈ U} :=
    hU.preimage (continuous_const.mul continuous_id)
  have hev : ∀ᶠ g : AdelicGL n in 𝓝 (y₀, h₀), whitR M (fun y => φ (y, h₀)) g.1 = whit φ g := by
    filter_upwards [(isOpen_univ.prod hopen).mem_nhds
      ⟨Set.mem_univ y₀, by simp [U.one_mem]⟩] with g hg
    calc whitR M (fun y => φ (y, h₀)) g.1 = whit φ (g.1, h₀) :=
          (whit_eq (g := (g.1, h₀)) (hφ.cont h₀) hM hP).symm
      _ = whit φ (g.1, h₀ * (h₀⁻¹ * g.2)) := (whit_mem hinv (g.1, h₀) hg.2).symm
      _ = whit φ g := by simp
  exact (((continuous_whitR hM hP (hφ.cont h₀)).comp continuous_fst).continuousAt).congr hev

theorem measurable_whit {φ : Fn n} (hφ : WhitOK φ) : Measurable (whit φ) :=
  (continuous_whit hφ).measurable

def Pset (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => (p.2 : ℕ) = p.1 + 1

def wB (n M : ℕ) (B : List (Cusp.Idx n) → ℝ) (S : Finset (Fin n × Fin n)) : ℝ :=
  ((n : ℝ) ^ 2 + 1) ^ (M * S.card) * ∑ b ∈ wl (M * S.card), |B b|

def Ccore (n M : ℕ) (B : List (Cusp.Idx n) → ℝ) : ℝ :=
  2 ^ (M * (Pset n).card) * ∑ S ∈ (Pset n).powerset, wB n M B S

theorem Ccore_nonneg (n M : ℕ) (B : List (Cusp.Idx n) → ℝ) : 0 ≤ Ccore n M B := by
  unfold Ccore wB
  positivity

theorem prod_Pset (a : Fin n → ℝ) (M : ℕ) :
    (∏ i : Fin n, ∏ j : Fin n, (if (j : ℕ) = i + 1 then (1 + a i / a j) ^ M else 1)) =
      ∏ p ∈ Pset n, (1 + a p.1 / a p.2) ^ M := by
  rw [Pset, prod_filter, Fintype.prod_prod_type]

theorem whit_core {φ : Fn n} (hφ : RealSmooth φ) {h : GL (Fin n) FiniteAdeles} {P : ℕ}
    (hP0 : 0 < P) (hP : PerR P fun y => φ (y, h))
    (hmod : ∀ (k : GL (Fin n) ℝ) (L : List (Fin n × Fin n)), ModGrowth fun y => lieW k L φ (y, h))
    {M N : ℕ} {B : List (Cusp.Idx n) → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hb : ∀ S ∈ (Pset n).powerset, ∀ b ∈ wl (M * S.card), ∀ g,
      ‖bword b φ (g, h)‖ ≤ B b * Q * realHeight g ^ N)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) :
    ‖whitR P (fun y => φ (y, h)) (aGL a * k)‖ * ∏ p ∈ Pset n, (1 + a p.1 / a p.2) ^ M ≤
      Ccore n M B * (vT n * Ecol n P ^ N) ^ n * Q * realHeight (aGL a * k) ^ N := by
  have hx : ∀ p : Fin n × Fin n, 0 < a p.1 / a p.2 := fun p => div_pos (ha _) (ha _)
  set X := (vT n * Ecol n P ^ N) ^ n with hX
  have hX0 : 0 ≤ X :=
    pow_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg (Ecol_nonneg n P) N)) n
  set w := ‖whitR P (fun z => φ (z, h)) (aGL a * k)‖ with hw
  have hSb : ∀ S ∈ (Pset n).powerset, (∏ p ∈ S, (a p.1 / a p.2) ^ M) * w ≤
      X * wB n M B S * Q * realHeight (aGL a * k) ^ N := by
    intro S hS
    have hLS : ∀ p ∈ S.toList.flatMap (fun p => List.replicate M p), (p.2 : ℕ) = p.1 + 1 := by
      intro p hp
      simp only [List.mem_flatMap, List.mem_replicate, Finset.mem_toList] at hp
      obtain ⟨q, hq, -, rfl⟩ := hp
      exact (mem_filter.mp (mem_powerset.mp hS hq)).2
    have hit := whitR_iter hφ hP0 hP k (hmod k) ha _ hLS
    rw [prod_flat] at hit
    calc (∏ p ∈ S, (a p.1 / a p.2) ^ M) * w
        ≤ (∏ p ∈ S, (4 * (a p.1 / a p.2)) ^ M) * w :=
          mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun p _ => pow_nonneg (hx p).le M)
            fun p _ => pow_le_pow_left₀ (hx p).le (by linarith [hx p]) M) (norm_nonneg _)
      _ ≤ _ := hit
      _ ≤ _ := whitR_lieW_bound hφ P (hb S hS) hQ hk (length_flat S M) _
  calc w * ∏ p ∈ Pset n, (1 + a p.1 / a p.2) ^ M
      ≤ w * ∏ p ∈ Pset n, (2 ^ M * (1 + (a p.1 / a p.2) ^ M)) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => pow_nonneg (by linarith [hx p]) M)
          fun p _ => pow_one_add_le (hx p).le M) (norm_nonneg _)
    _ = 2 ^ (M * (Pset n).card) * ∑ S ∈ (Pset n).powerset, (∏ p ∈ S, (a p.1 / a p.2) ^ M) * w := by
        rw [prod_mul_distrib, prod_const, prod_one_add, ← pow_mul, ← Finset.sum_mul]
        ring
    _ ≤ 2 ^ (M * (Pset n).card) * ∑ S ∈ (Pset n).powerset,
          X * wB n M B S * Q * realHeight (aGL a * k) ^ N :=
        mul_le_mul_of_nonneg_left (sum_le_sum hSb) (by positivity)
    _ = Ccore n M B * X * Q * realHeight (aGL a * k) ^ N := by
        rw [Ccore, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine sum_congr rfl fun S _ => ?_
        ring

theorem bword_mem {V : Submodule ℂ (Fn n)} (hL : ∀ φ ∈ V, ∀ X, lieDeriv X φ ∈ V) {φ : Fn n}
    (hφ : φ ∈ V) : ∀ b : List (Cusp.Idx n), bword b φ ∈ V
  | [] => hφ
  | _ :: b => hL _ (bword_mem hL hφ b) _

theorem lieW_mem {V : Submodule ℂ (Fn n)} (hL : ∀ φ ∈ V, ∀ X, lieDeriv X φ ∈ V) {φ : Fn n}
    (hφ : φ ∈ V) (k : GL (Fin n) ℝ) : ∀ L : List (Fin n × Fin n), lieW k L φ ∈ V
  | [] => hφ
  | _ :: L => hL _ (lieW_mem hL hφ k L) _

theorem exists_wordBound {V W : Submodule ℂ (Fn n)} (hVW : IsAutomorphicRep V W) {φ : Fn n}
    (hφ : φ ∈ V) (t : Finset (GL (Fin n) FiniteAdeles)) : ∃ N : ℕ, ∀ r ∈ t, ∀ m : ℕ,
      (2 ≤ n ∨ m = 0) → ∀ b ∈ wl m, ∃ C : ℝ, ∀ g, ‖bword b φ (g, r)‖ ≤ C * realHeight g ^ N := by
  obtain ⟨hA, ⟨_, hK, hL⟩, _⟩ := hVW
  by_cases hn : 2 ≤ n
  · choose Nr hNr using fun r => umg hn hA hK hL hφ r
    refine ⟨t.sup Nr, fun r hr m _ b _ => ?_⟩
    obtain ⟨C, hC⟩ := hNr r b
    exact ⟨max C 0, fun g => (hC g).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (one_le_realHeight g) (Finset.le_sup hr))
      (pow_nonneg (realHeight_pos g).le _) (le_max_right _ _))⟩
  · choose Cr Nr hCr using fun r => (hA φ hφ).moderate r
    refine ⟨t.sup Nr, fun r hr m hm b hb => ?_⟩
    obtain rfl : m = 0 := hm.resolve_left hn
    obtain rfl : b = [] := by simpa [wl] using hb
    exact ⟨max (Cr r) 0, fun g => (hCr r g).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (one_le_realHeight g) (Finset.le_sup hr))
      (pow_nonneg (realHeight_pos g).le _) (le_max_right _ _))⟩

theorem cond_Pset (M : ℕ) : ∀ S ∈ (Pset n).powerset, 2 ≤ n ∨ M * S.card = 0 := by
  intro S hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · right
    simp [h0]
  · left
    have h1 := (mem_filter.mp (mem_powerset.mp hS hp)).2
    have h2 := p.2.isLt
    omega

theorem realHeight_aGL_mul_le {a : Fin n → ℝ} {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) (N : ℕ) :
    realHeight (aGL a * k) ^ N ≤ realHeight (aGL a) ^ N * (1 + 2 * (n : ℝ) ^ 2) ^ N := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (realHeight_pos _).le ((realHeight_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (realHeight_orth_le hk) (realHeight_pos _).le)) N

end Selberg.Automorphic.RS
