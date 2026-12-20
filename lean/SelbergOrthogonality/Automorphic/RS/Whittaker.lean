module

public import SelbergOrthogonality.Automorphic.Cusp.Torus

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

variable {n : ℕ}

section alg

variable {R : Type*} [CommRing R]

def colN (j : ℕ) (z : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if (c : ℕ) = j ∧ (r : ℕ) < j then z r else 0

def colM (j : ℕ) (z : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + colN j z

def mask (i : ℕ) (x : Fin n → R) : Fin n → R := fun r => if (r : ℕ) < i then x r else 0

theorem colN_add (j : ℕ) (a b : Fin n → R) : colN j (a + b) = colN j a + colN j b := by
  ext r c
  simp only [colN, of_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem colN_smul (j : ℕ) (t : R) (a : Fin n → R) : colN j (t • a) = t • colN j a := by
  ext r c
  simp only [colN, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem colN_neg (j : ℕ) (a : Fin n → R) : colN j (-a) = -colN j a := by
  ext r c
  simp only [colN, of_apply, Pi.neg_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem colN_zero (j : ℕ) : colN j (0 : Fin n → R) = 0 := by
  ext r c
  simp [colN]

theorem colN_mask (j : ℕ) (z : Fin n → R) : colN j (mask j z) = colN j z := by
  ext r c
  simp only [colN, mask, of_apply]
  split_ifs <;> simp_all

def atI (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

theorem colN_of_le {i : ℕ} (hi : n ≤ i) (x : Fin n → R) : colN i x = 0 := by
  ext r c
  simp only [colN, of_apply, Matrix.zero_apply]
  split_ifs with h
  · omega
  · rfl

theorem colN_mul_apply {i : ℕ} (hi : i < n) (x : Fin n → R) (B : Matrix (Fin n) (Fin n) R)
    (r c : Fin n) : (colN i x * B) r c = (if (r : ℕ) < i then x r else 0) * B ⟨i, hi⟩ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, hi⟩]
  · simp [colN]
  · intro s _ hs
    have : (s : ℕ) ≠ i := fun h => hs (Fin.ext h)
    simp [colN, this]
  · intro h
    exact absurd (mem_univ _) h

theorem colN_mul_colN (j : ℕ) (a b : Fin n → R) : colN j a * colN j b = 0 := by
  by_cases hj : j < n
  · ext r c
    rw [colN_mul_apply hj]
    simp [colN]
  · rw [colN_of_le (not_lt.mp hj), Matrix.zero_mul]

theorem colN_mul_colN_lt {i j : ℕ} (hij : i < j) (x a : Fin n → R) :
    colN i x * colN j a = colN j (atI a i • mask i x) := by
  by_cases hi : i < n
  · ext r c
    rw [colN_mul_apply hi]
    simp only [colN, of_apply, atI, dite_eq_left hi, mask, Pi.smul_apply, smul_eq_mul]
    by_cases hc : (c : ℕ) = j
    · by_cases hr : (r : ℕ) < i
      · simp [hc, hr, hij, show (r : ℕ) < j by omega, mul_comm]
      · simp [hc, hr, hij]
    · simp [hc]
  · rw [colN_of_le (not_lt.mp hi), Matrix.zero_mul]
    have : atI a i = 0 := by simp [atI, hi]
    rw [this, zero_smul, colN_zero]

theorem colN_mul_colN_gt {i j : ℕ} (hij : j < i) (y b : Fin n → R) :
    colN i y * colN j b = 0 := by
  by_cases hi : i < n
  · ext r c
    rw [colN_mul_apply hi]
    simp [colN, show ¬ i < j by omega]
  · rw [colN_of_le (not_lt.mp hi), Matrix.zero_mul]

theorem colM_mul (j : ℕ) (a b : Fin n → R) : colM j a * colM j b = colM j (a + b) := by
  simp only [colM, add_mul, mul_add, one_mul, mul_one, colN_mul_colN, add_zero, colN_add]
  abel

theorem colM_zero (j : ℕ) : colM j (0 : Fin n → R) = 1 := by
  simp [colM, colN_zero]

theorem colM_mask (j : ℕ) (z : Fin n → R) : colM j (mask j z) = colM j z := by
  rw [colM, colN_mask, colM]

theorem colM_comm_lt {i j : ℕ} (hij : i < j) (x a : Fin n → R) :
    colM i x * colM j a = colM j (a + atI a i • mask i x) * colM i x := by
  simp only [colM, add_mul, mul_add, one_mul, mul_one, colN_add, colN_mul_colN_lt hij,
    colN_mul_colN_gt hij, add_zero]
  abel

theorem colM_comm_gt {i j : ℕ} (hij : j < i) (y b : Fin n → R) :
    colM i y * colM j b = colM j b * colM i (y - atI y j • mask j b) := by
  have e : atI (y - atI y j • mask j b) j = atI y j := by
    by_cases hj : j < n
    · simp [atI, hj, mask]
    · simp [atI, hj]
  have h1 : colN j b * colN i (y - atI y j • mask j b) = colN i (atI y j • mask j b) := by
    rw [colN_mul_colN_lt hij, e]
  have L : colM i y * colM j b = 1 + colN i y + colN j b := by
    rw [colM, colM, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, colN_mul_colN_gt hij,
      add_zero]
    abel
  have Rr : colM j b * colM i (y - atI y j • mask j b) = 1 + colN i y + colN j b := by
    rw [colM, colM, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, h1, sub_eq_add_neg,
      colN_add, colN_neg]
    abel
  rw [L, Rr]

def colGL (j : ℕ) (z : Fin n → R) : GL (Fin n) R where
  val := colM j z
  inv := colM j (-z)
  val_inv := by rw [colM_mul, add_neg_cancel, colM_zero]
  inv_val := by rw [colM_mul, neg_add_cancel, colM_zero]

theorem coe_colGL (j : ℕ) (z : Fin n → R) : (colGL j z : Matrix (Fin n) (Fin n) R) = colM j z :=
  rfl

theorem colGL_mul (j : ℕ) (a b : Fin n → R) : colGL j a * colGL j b = colGL j (a + b) :=
  Units.ext (colM_mul j a b)

theorem colGL_zero (j : ℕ) : colGL j (0 : Fin n → R) = 1 := Units.ext (colM_zero j)

theorem colGL_mask (j : ℕ) (z : Fin n → R) : colGL j (mask j z) = colGL j z :=
  Units.ext (colM_mask j z)

theorem colGL_comm_lt {i j : ℕ} (hij : i < j) (x a : Fin n → R) :
    colGL i x * colGL j a = colGL j (a + atI a i • mask i x) * colGL i x :=
  Units.ext (colM_comm_lt hij x a)

theorem colGL_comm_gt {i j : ℕ} (hij : j < i) (y b : Fin n → R) :
    colGL i y * colGL j b = colGL j b * colGL i (y - atI y j • mask j b) :=
  Units.ext (colM_comm_gt hij y b)

theorem colGL_comm_gt' {i j : ℕ} (hij : j < i) (y b : Fin n → R) :
    colGL j b * colGL i y = colGL i (y + atI y j • mask j b) * colGL j b := by
  have e : y + atI y j • mask j b - atI (y + atI y j • mask j b) j • mask j b = y := by
    have : atI (y + atI y j • mask j b) j = atI y j := by
      by_cases hj : j < n
      · simp [atI, hj, mask]
      · simp [atI, hj]
    rw [this, add_sub_cancel_right]
  rw [colGL_comm_gt hij, e]

theorem colGL_of_le {j : ℕ} (hj : n ≤ j) (z : Fin n → R) : colGL j z = 1 := by
  apply Units.ext
  simp [coe_colGL, colM, colN_of_le hj]

theorem colGL_map {S : Type*} [CommRing S] (f : R →+* S) (j : ℕ) (z : Fin n → R) :
    Matrix.GeneralLinearGroup.map f (colGL j z) = colGL j (fun r => f (z r)) := by
  apply Units.ext
  ext r c
  simp only [Matrix.GeneralLinearGroup.map_apply, coe_colGL, colM, colN, Matrix.add_apply,
    of_apply]
  split_ifs <;> simp [Matrix.one_apply]

end alg

def intV (k : Fin n → ℤ) : Fin n → ℝ := fun r => (k r : ℝ)

def lin (j : ℕ) (z : Fin n → ℝ) : ℝ := ∑ r : Fin n, if (r : ℕ) + 1 = j ∧ j < n then z r else 0

def chi (j : ℕ) (z : Fin n → ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (lin j z : ℂ))

theorem lin_add (j : ℕ) (a b : Fin n → ℝ) : lin j (a + b) = lin j a + lin j b := by
  simp only [lin, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem lin_smul (j : ℕ) (t : ℝ) (a : Fin n → ℝ) : lin j (t • a) = t * lin j a := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem lin_neg (j : ℕ) (a : Fin n → ℝ) : lin j (-a) = -lin j a := by
  simp only [lin, Pi.neg_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem lin_mask {i j : ℕ} (hij : i < j) (x : Fin n → ℝ) : lin j (mask i x) = 0 := by
  refine sum_eq_zero fun r _ => ?_
  simp only [mask]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem lin_intV (j : ℕ) (k : Fin n → ℤ) : ∃ m : ℤ, lin j (intV k) = m := by
  refine ⟨∑ r : Fin n, if (r : ℕ) + 1 = j ∧ j < n then k r else 0, ?_⟩
  push_cast [lin, intV]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem chi_add (j : ℕ) (a b : Fin n → ℝ) : chi j (a + b) = chi j a * chi j b := by
  rw [chi, chi, chi, lin_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chi_zero (j : ℕ) : chi j (0 : Fin n → ℝ) = 1 := by
  have : lin j (0 : Fin n → ℝ) = 0 := by simp [lin]
  simp [chi, this]

theorem chi_intV (j : ℕ) (M : ℕ) (k : Fin n → ℤ) :
    chi j ((M : ℝ) • intV k) = 1 := by
  obtain ⟨m, hm⟩ := lin_intV j k
  rw [chi, lin_smul, hm, Complex.exp_eq_one_iff]
  exact ⟨M * m, by push_cast; ring⟩

theorem continuous_lin (j : ℕ) : Continuous (lin (n := n) j) := by
  refine continuous_finsetSum _ fun r _ => ?_
  split_ifs
  · exact continuous_apply r
  · exact continuous_const

theorem continuous_chi (j : ℕ) : Continuous (chi (n := n) j) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_lin j)))

theorem continuous_colM {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (j : ℕ) : Continuous fun z : Fin n → R => colM j z := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [colM, colN, Matrix.add_apply, of_apply]
  split_ifs
  · exact continuous_const.add (continuous_apply r)
  · exact continuous_const.add continuous_const

theorem continuous_colGL {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (j : ℕ) : Continuous fun z : Fin n → R => colGL j z := by
  rw [Units.continuous_iff]
  exact ⟨continuous_colM j, (continuous_colM j).comp continuous_neg⟩

theorem liftT_mem (t : UnitAddTorus (Fin n)) : liftT t ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · exact (AddCircle.equivIco 1 0 (t k)).2.1
  · have := (AddCircle.equivIco 1 0 (t k)).2.2
    simp only [zero_add] at this
    exact this.le

theorem continuous_torusAvg {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {H : (Fin n → ℝ) → Y → ℂ}
    (hH : Continuous (Function.uncurry H)) : Continuous fun y => torusAvg fun x => H x y := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hK : IsCompact (Set.Icc (0 : Fin n → ℝ) 1) := isCompact_Icc
  have hc0 : Continuous fun x => H x y₀ := hH.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc0.continuousOn
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ‖H x y‖ < C + 1 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hct : Continuous fun z : Y × (Fin n → ℝ) => ‖H z.2 z.1‖ :=
      continuous_norm.comp (hH.comp continuous_swap)
    exact hct.continuousAt.eventually_lt continuousAt_const (by
      simpa using lt_of_le_of_lt (hC x hx) (lt_add_one C))
  unfold torusAvg
  refine continuousAt_of_dominated (bound := fun _ => C + 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun y =>
      ((hH.comp (continuous_id.prodMk continuous_const) : Continuous fun x => H x y).measurable.comp
        measurable_liftT).aestronglyMeasurable
  · filter_upwards [hev] with y hy
    exact ae_of_all _ fun t => (hy _ (liftT_mem t)).le
  · exact ae_of_all _ fun t =>
      (hH.comp (continuous_const.prodMk continuous_id)).continuousAt

theorem measurable_coe_circle : Measurable fun x : ℝ => (x : UnitAddCircle) :=
  (AddCircle.continuous_mk' (p := (1 : ℝ))).measurable

theorem torusAvg_shear {G : (Fin n → ℝ) → ℂ} (hG : ZPeriodic G) (hGm : Measurable G) (i : Fin n)
    (c : Fin n → ℝ) (hc : c i = 0) : torusAvg (fun x => G (x + x i • c)) = torusAvg G := by
  unfold torusAvg
  set S : UnitAddTorus (Fin n) → UnitAddTorus (Fin n) :=
    fun t => t + fun k => ((liftC (t i) * c k : ℝ) : UnitAddCircle) with hSdef
  have key : ∀ t, G (liftT t + liftT t i • c) = G (liftT (S t)) := by
    intro t
    refine hG.eq_of_coe fun k => ?_
    simp only [liftT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSdef, coe_liftC,
      AddCircle.coe_add]
  simp_rw [key]
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => UnitAddCircle) (fun k => k = i)
  have he : MeasurePreserving e volume (volume.prod volume) := by
    have h0 := measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun k : Fin n => k = i)
    simp only [volume_pi] at h0 ⊢
    convert h0
  set F : ({k : Fin n // k = i} → UnitAddCircle) → ({k : Fin n // ¬ k = i} → UnitAddCircle) :=
    fun a k => ((liftC (a ⟨i, rfl⟩) * c k : ℝ) : UnitAddCircle) with hFdef
  have hm : Measurable fun a : {k : Fin n // k = i} → UnitAddCircle => a ⟨i, rfl⟩ :=
    measurable_pi_apply _
  have hF : Measurable F := measurable_pi_iff.mpr fun k =>
    measurable_coe_circle.comp ((measurable_liftC.comp hm).mul_const (c k))
  have hT : MeasurePreserving (fun p : ({k : Fin n // k = i} → UnitAddCircle) ×
      ({k : Fin n // ¬ k = i} → UnitAddCircle) => (p.1, p.2 + F p.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun a b => b + F a)
      (measurable_snd.add (hF.comp measurable_fst))
      (ae_of_all _ fun a => map_add_right_eq_self volume (F a))
  have hS : MeasurePreserving S volume volume := by
    have h3 := (he.symm e).comp (hT.comp he)
    convert h3 using 1
    funext t
    funext k
    by_cases hk : k = i
    · subst hk
      simp [hSdef, e, hc, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    · simp [hSdef, e, hk, hFdef, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have h := integral_map (μ := volume) hS.measurable.aemeasurable (f := fun s => G (liftT s)) (by
    rw [hS.map_eq]; exact (hGm.comp measurable_liftT).aestronglyMeasurable)
  rw [hS.map_eq] at h
  exact h.symm

instance : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))

instance : FirstCountableTopology (GL (Fin n) ℝ) :=
  (((Homeomorph.refl (Matrix (Fin n) (Fin n) ℝ)).prodCongr
    (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) ℝ)).symm).isInducing.comp
      Units.isEmbedding_embedProduct.isInducing).firstCountableTopology

def colAvg (M j : ℕ) (F : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) : ℂ :=
  torusAvg fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x)

def stage (M : ℕ) (f : GL (Fin n) ℝ → ℂ) : ℕ → GL (Fin n) ℝ → ℂ
  | 0 => f
  | d + 1 => colAvg M (n - 1 - d) (stage M f d)

def whitR (M : ℕ) (f : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ := stage M f n

def PerR (M : ℕ) (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∀ (j : ℕ) (k : Fin n → ℤ) (y : GL (Fin n) ℝ), f (colGL j ((M : ℝ) • intV k) * y) = f y

structure Inv (M d : ℕ) (F : GL (Fin n) ℝ → ℂ) : Prop where
  per : ∀ j, j < n - d → ∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y) = F y
  eqv : ∀ j, n - d ≤ j → ∀ (a : Fin n → ℝ) y, F (colGL j a * y) = chi j (-a) * F y
  cont : Continuous F

theorem chi_of_le {j : ℕ} (hj : n ≤ j) (a : Fin n → ℝ) : chi j a = 1 := by
  have : lin j a = 0 := by
    refine sum_eq_zero fun r _ => ?_
    rw [ite_eq_right_iff]
    intro h
    omega
  simp [chi, this]

theorem inv_zero {M : ℕ} {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f) (hc : Continuous f) :
    Inv M 0 f where
  per j _ k y := hf j k y
  eqv j hj a y := by
    rw [colGL_of_le (by omega), one_mul, chi_of_le (by omega), one_mul]
  cont := hc

theorem continuous_integrand (M j : ℕ) {F : GL (Fin n) ℝ → ℂ} (hF : Continuous F) :
    Continuous (Function.uncurry fun (x : Fin n → ℝ) (y : GL (Fin n) ℝ) =>
      F (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x)) := by
  have h1 : Continuous fun p : (Fin n → ℝ) × GL (Fin n) ℝ => (M : ℝ) • p.1 :=
    continuous_fst.const_smul (M : ℝ)
  have h2 : Continuous fun p : (Fin n → ℝ) × GL (Fin n) ℝ => colGL j ((M : ℝ) • p.1) * p.2 :=
    ((continuous_colGL j).comp h1).mul continuous_snd
  exact (hF.comp h2).mul ((continuous_chi j).comp h1)

theorem continuous_colAvg (M j : ℕ) {F : GL (Fin n) ℝ → ℂ} (hF : Continuous F) :
    Continuous (colAvg M j F) :=
  continuous_torusAvg (continuous_integrand M j hF)

theorem integrand_periodic {M j : ℕ} {F : GL (Fin n) ℝ → ℂ}
    (hper : ∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y) = F y) (y : GL (Fin n) ℝ) :
    ZPeriodic fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y) * chi j ((M : ℝ) • x) := by
  intro k x
  have e : (M : ℝ) • (x + fun i => (k i : ℝ)) = (M : ℝ) • intV k + (M : ℝ) • x := by
    rw [smul_add, add_comm]
    rfl
  simp only
  rw [e, ← colGL_mul, mul_assoc, hper, chi_add, chi_intV, one_mul]

theorem torusAvg_const_mul (c : ℂ) (G : (Fin n → ℝ) → ℂ) :
    torusAvg (fun x => c * G x) = c * torusAvg G := by
  unfold torusAvg
  exact integral_const_mul c _

theorem inv_succ {M d : ℕ} (hM : 0 < M) (hd : d < n) {F : GL (Fin n) ℝ → ℂ} (h : Inv M d F) :
    Inv M (d + 1) (colAvg M (n - 1 - d) F) where
  per j hj k y := by
    set j₀ := n - 1 - d with hj₀
    have hjj : j < j₀ := by omega
    have hjn : j < n := by omega
    have hper₀ : ∀ (k : Fin n → ℤ) y, F (colGL j₀ ((M : ℝ) • intV k) * y) = F y :=
      h.per j₀ (by omega)
    set G : (Fin n → ℝ) → ℂ := fun x => F (colGL j₀ ((M : ℝ) • x) * y) * chi j₀ ((M : ℝ) • x)
      with hG
    set c : Fin n → ℝ := -mask j ((M : ℝ) • intV k) with hc
    have hci : c ⟨j, hjn⟩ = 0 := by simp [hc, mask]
    have e : ∀ x : Fin n → ℝ, F (colGL j₀ ((M : ℝ) • x) * (colGL j ((M : ℝ) • intV k) * y)) *
        chi j₀ ((M : ℝ) • x) = G (x + x ⟨j, hjn⟩ • c) := by
      intro x
      rw [← mul_assoc, colGL_comm_gt hjj, mul_assoc, h.per j (by omega)]
      have e1 : (M : ℝ) • x - atI ((M : ℝ) • x) j • mask j ((M : ℝ) • intV k) =
          (M : ℝ) • (x + x ⟨j, hjn⟩ • c) := by
        ext r
        simp only [atI, hjn, dite_true, hc, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.neg_apply, smul_eq_mul]
        ring
      have e2 : chi j₀ ((M : ℝ) • (x + x ⟨j, hjn⟩ • c)) = chi j₀ ((M : ℝ) • x) := by
        have h0 : lin j₀ ((M : ℝ) • (x ⟨j, hjn⟩ • c)) = 0 := by
          rw [lin_smul, lin_smul, hc, lin_neg, lin_mask hjj]
          ring
        rw [smul_add, chi_add]
        simp [chi, h0]
      rw [hG]
      simp only
      rw [e1, e2]
    unfold colAvg
    simp_rw [e]
    exact torusAvg_shear (integrand_periodic hper₀ y)
      (continuous_integrand M j₀ h.cont |>.comp (continuous_id.prodMk continuous_const)).measurable
      ⟨j, hjn⟩ c hci
  eqv j hj a y := by
    set j₀ := n - 1 - d with hj₀
    have hper₀ : ∀ (k : Fin n → ℤ) y, F (colGL j₀ ((M : ℝ) • intV k) * y) = F y :=
      h.per j₀ (by omega)
    set G : (Fin n → ℝ) → ℂ := fun x => F (colGL j₀ ((M : ℝ) • x) * y) * chi j₀ ((M : ℝ) • x)
      with hG
    unfold colAvg
    rcases Nat.lt_or_ge j₀ j with hlt | hge
    · have e : ∀ x : Fin n → ℝ, F (colGL j₀ ((M : ℝ) • x) * (colGL j a * y)) *
          chi j₀ ((M : ℝ) • x) = chi j (-a) * G x := by
        intro x
        rw [← mul_assoc, colGL_comm_lt hlt, mul_assoc, h.eqv j (by omega)]
        have e1 : chi j (-(a + atI a j₀ • mask j₀ ((M : ℝ) • x))) = chi j (-a) := by
          rw [neg_add, chi_add]
          have h0 : lin j (-(atI a j₀ • mask j₀ ((M : ℝ) • x))) = 0 := by
            rw [lin_neg, lin_smul, lin_mask hlt]
            ring
          simp [chi, h0]
        rw [e1, hG]
        ring
      simp_rw [e]
      rw [torusAvg_const_mul]
    · have hj' : j = j₀ := by omega
      subst hj'
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have e : ∀ x : Fin n → ℝ, F (colGL j₀ ((M : ℝ) • x) * (colGL j₀ a * y)) *
          chi j₀ ((M : ℝ) • x) = chi j₀ (-a) * G (x + (M : ℝ)⁻¹ • a) := by
        intro x
        have e1 : (M : ℝ) • (x + (M : ℝ)⁻¹ • a) = (M : ℝ) • x + a := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul]
        have e2 : chi j₀ ((M : ℝ) • x) = chi j₀ ((M : ℝ) • x + a) * chi j₀ (-a) := by
          rw [← chi_add, add_neg_cancel_right]
        rw [hG]
        simp only
        rw [e1, ← mul_assoc, colGL_mul, e2]
        ring
      simp_rw [e]
      rw [torusAvg_const_mul, (integrand_periodic hper₀ y).torusAvg_add]
  cont := continuous_colAvg M _ h.cont

theorem inv_stage {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) : ∀ d, d ≤ n → Inv M d (stage M f d)
  | 0, _ => inv_zero hf hc
  | d + 1, hd => inv_succ hM (by omega) (inv_stage hM hf hc d (by omega))

theorem whitR_eqv {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) (j : ℕ) (a : Fin n → ℝ) (y : GL (Fin n) ℝ) :
    whitR M f (colGL j a * y) = chi j (-a) * whitR M f y :=
  (inv_stage hM hf hc n le_rfl).eqv j (by omega) a y

theorem continuous_whitR {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) : Continuous (whitR M f) :=
  (inv_stage hM hf hc n le_rfl).cont

theorem colAvg_mul {M m j : ℕ} (hm : 0 < m) {F : GL (Fin n) ℝ → ℂ}
    (hper : ∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y) = F y) (hF : Continuous F) :
    colAvg (M * m) j F = colAvg M j F := by
  funext y
  unfold colAvg
  have e : ∀ x : Fin n → ℝ, ((M * m : ℕ) : ℝ) • x = (M : ℝ) • ((m : ℝ) • x) := by
    intro x
    rw [smul_smul]
    push_cast
    ring_nf
  simp_rw [e]
  exact (integrand_periodic hper y).torusAvg_smul
    ((continuous_integrand M j hF).comp (continuous_id.prodMk continuous_const)).measurable m hm

theorem stage_mul {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) : ∀ d, d ≤ n → stage (M * m) f d = stage M f d
  | 0, _ => rfl
  | d + 1, hd => by
    have ih := stage_mul hM hm hf hc d (by omega)
    have hI := inv_stage hM hf hc d (by omega)
    change colAvg (M * m) (n - 1 - d) (stage (M * m) f d) = colAvg M (n - 1 - d) (stage M f d)
    rw [ih]
    exact colAvg_mul hm (hI.per _ (by omega)) hI.cont

theorem whitR_mul {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) : whitR (M * m) f = whitR M f :=
  stage_mul hM hm hf hc n le_rfl

theorem PerR.mul {M : ℕ} {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f) (m : ℕ) : PerR (M * m) f := by
  intro j k y
  have e : ((M * m : ℕ) : ℝ) • intV k = (M : ℝ) • intV (fun r => (m : ℤ) * k r) := by
    ext r
    simp only [intV, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [e]
  exact hf j _ y

theorem whitR_indep {M₁ M₂ : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) {f : GL (Fin n) ℝ → ℂ}
    (hf₁ : PerR M₁ f) (hf₂ : PerR M₂ f) (hc : Continuous f) : whitR M₁ f = whitR M₂ f := by
  rw [← whitR_mul h₁ h₂ hf₁ hc, mul_comm, whitR_mul h₂ h₁ hf₂ hc]

theorem colAvg_comm {M d j : ℕ} (hd : d < n) {F : GL (Fin n) ℝ → ℂ} (h : Inv M d F)
    (hM : 0 < M) (a : Fin n → ℝ) :
    colAvg M (n - 1 - d) (fun y => F (colGL j a * y)) =
      fun y => colAvg M (n - 1 - d) F (colGL j a * y) := by
  funext y
  set i := n - 1 - d with hi
  have hper : ∀ (k : Fin n → ℤ) y, F (colGL i ((M : ℝ) • intV k) * y) = F y := h.per i (by omega)
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h2 := (inv_succ hM hd h).eqv j (by omega) a y
    rw [h2]
    unfold colAvg
    have e : ∀ x : Fin n → ℝ, F (colGL j a * (colGL i ((M : ℝ) • x) * y)) * chi i ((M : ℝ) • x) =
        chi j (-a) * (F (colGL i ((M : ℝ) • x) * y) * chi i ((M : ℝ) • x)) := by
      intro x
      rw [h.eqv j (by omega)]
      ring
    simp_rw [e]
    rw [torusAvg_const_mul]
  · subst heq
    unfold colAvg
    congr 1
    funext x
    show F (colGL i a * (colGL i ((M : ℝ) • x) * y)) * chi i ((M : ℝ) • x) =
      F (colGL i ((M : ℝ) • x) * (colGL i a * y)) * chi i ((M : ℝ) • x)
    rw [← mul_assoc, ← mul_assoc, colGL_mul, colGL_mul, add_comm]
  · have hjn : j < n := by omega
    unfold colAvg
    set G : (Fin n → ℝ) → ℂ := fun x => F (colGL i ((M : ℝ) • x) * (colGL j a * y)) *
      chi i ((M : ℝ) • x) with hG
    have e : ∀ x : Fin n → ℝ, F (colGL j a * (colGL i ((M : ℝ) • x) * y)) * chi i ((M : ℝ) • x) =
        G (x + x ⟨j, hjn⟩ • mask j a) := by
      intro x
      rw [← mul_assoc, colGL_comm_gt' hgt, mul_assoc]
      have e1 : (M : ℝ) • x + atI ((M : ℝ) • x) j • mask j a =
          (M : ℝ) • (x + x ⟨j, hjn⟩ • mask j a) := by
        ext r
        simp only [atI, hjn, dite_true, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      have e2 : chi i ((M : ℝ) • (x + x ⟨j, hjn⟩ • mask j a)) = chi i ((M : ℝ) • x) := by
        have h0 : lin i ((M : ℝ) • (x ⟨j, hjn⟩ • mask j a)) = 0 := by
          rw [lin_smul, lin_smul, lin_mask hgt]
          ring
        rw [smul_add, chi_add]
        simp [chi, h0]
      rw [hG]
      simp only
      rw [e1, e2]
    simp_rw [e]
    exact torusAvg_shear (integrand_periodic hper _)
      ((continuous_integrand M i h.cont).comp (continuous_id.prodMk continuous_const)).measurable
      ⟨j, hjn⟩ _ (by simp [mask])

theorem stage_comm {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) (j : ℕ) (a : Fin n → ℝ) : ∀ d, d ≤ n →
    stage M (fun y => f (colGL j a * y)) d = fun y => stage M f d (colGL j a * y)
  | 0, _ => rfl
  | d + 1, hd => by
    have ih := stage_comm hM hf hc j a d (by omega)
    change colAvg M (n - 1 - d) (stage M (fun y => f (colGL j a * y)) d) =
      fun y => colAvg M (n - 1 - d) (stage M f d) (colGL j a * y)
    rw [ih]
    exact colAvg_comm (by omega) (inv_stage hM hf hc d (by omega)) hM a

theorem whitR_comm {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) (j : ℕ) (a : Fin n → ℝ) (y : GL (Fin n) ℝ) :
    whitR M (fun y => f (colGL j a * y)) y = chi j (-a) * whitR M f y := by
  unfold whitR
  rw [stage_comm hM hf hc j a n le_rfl]
  exact whitR_eqv hM hf hc j a y

end Selberg.Automorphic.RS
