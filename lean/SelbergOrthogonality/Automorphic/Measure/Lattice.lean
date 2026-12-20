module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import SelbergOrthogonality.Automorphic.Cusp.Torus

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Function Matrix
open scoped ENNReal

namespace Selberg.Automorphic.Measure

variable {ι : Type*}

def cubeI (ι : Type*) : Set (ι → ℝ) := pi univ fun _ => Ico 0 1

def intVec (k : ι → ℤ) : ι → ℝ := fun i => (k i : ℝ)

theorem intVec_add (a b : ι → ℤ) : intVec (a + b) = intVec a + intVec b := by
  funext i; simp [intVec]

theorem intVec_neg (a : ι → ℤ) : intVec (-a) = -intVec a := by
  funext i; simp [intVec]

variable [Fintype ι]

theorem measurableSet_cubeI : MeasurableSet (cubeI ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cubeI : volume (cubeI ι) = 1 := by
  rw [cubeI, Real.volume_pi_Ico (a := fun _ => 0) (b := fun _ => 1)]
  simp

omit [Fintype ι] in
theorem mem_cubeI_add_iff (x : ι → ℝ) (k : ι → ℤ) :
    x + intVec k ∈ cubeI ι ↔ k = fun i => -⌊x i⌋ := by
  simp only [cubeI, mem_pi, mem_univ, true_implies, mem_Ico, Pi.add_apply, intVec]
  constructor
  · intro h
    funext i
    have h1 : ⌊x i⌋ = -k i := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [(h i).1, (h i).2]
    omega
  · rintro rfl i
    push_cast
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]

omit [Fintype ι] in
theorem tsum_indicator_cubeI (x : ι → ℝ) :
    ∑' k : ι → ℤ, (cubeI ι).indicator (1 : (ι → ℝ) → ℝ≥0∞) (x + intVec k) = 1 := by
  rw [tsum_eq_single (fun i => -⌊x i⌋)]
  · rw [indicator_of_mem ((mem_cubeI_add_iff x _).mpr rfl)]
    rfl
  · intro k hk
    exact indicator_of_notMem (fun h => hk ((mem_cubeI_add_iff x k).mp h)) _

theorem lintegral_eq_cubeI {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hper : ∀ x k, φ (x + intVec k) = φ x) {E : Set (ι → ℝ)} (hE : MeasurableSet E) :
    ∫⁻ u in E, φ u =
      ∫⁻ u in cubeI ι, φ u * ∑' k : ι → ℤ, E.indicator 1 (u + intVec k) := by
  have hm : ∀ k : ι → ℤ, Measurable fun u =>
      E.indicator φ u * (cubeI ι).indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec k) :=
    fun k => (hφ.indicator hE).mul
      ((measurable_one.indicator measurableSet_cubeI).comp (measurable_id.add_const _))
  calc ∫⁻ u in E, φ u
      = ∫⁻ u, ∑' k : ι → ℤ,
          E.indicator φ u * (cubeI ι).indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec k) := by
        rw [← lintegral_indicator hE]
        refine lintegral_congr fun u => ?_
        rw [ENNReal.tsum_mul_left, tsum_indicator_cubeI, mul_one]
    _ = ∑' k : ι → ℤ, ∫⁻ u,
          E.indicator φ u * (cubeI ι).indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec k) :=
        lintegral_tsum fun k => (hm k).aemeasurable
    _ = ∑' k : ι → ℤ, ∫⁻ u,
          (cubeI ι).indicator φ u * E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec (-k)) := by
        refine tsum_congr fun k => ?_
        rw [← lintegral_add_right_eq_self _ (intVec (-k))]
        refine lintegral_congr fun u => ?_
        have e : u + intVec (-k) + intVec k = u := by rw [intVec_neg]; abel
        simp only [indicator, Pi.one_apply]
        rw [e, hper]
        split_ifs <;> simp
    _ = ∫⁻ u, ∑' k : ι → ℤ,
          (cubeI ι).indicator φ u * E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec (-k)) :=
        (lintegral_tsum fun k => ((hφ.indicator measurableSet_cubeI).mul
          ((measurable_one.indicator hE).comp (measurable_id.add_const _))).aemeasurable).symm
    _ = ∫⁻ u in cubeI ι, φ u * ∑' k : ι → ℤ, E.indicator 1 (u + intVec k) := by
        rw [← lintegral_indicator measurableSet_cubeI]
        refine lintegral_congr fun u => ?_
        have h := (Equiv.neg (ι → ℤ)).tsum_eq
          (fun k => E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec k))
        simp only [Equiv.neg_apply] at h
        rw [ENNReal.tsum_mul_left, h]
        by_cases hu : u ∈ cubeI ι
        · rw [indicator_of_mem hu, indicator_of_mem hu]
        · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]

theorem bijective_out_add {A : Type*} [AddGroup A] (S : AddSubgroup A) :
    Bijective fun p : (A ⧸ S) × S => (Quotient.out p.1 : A) + (p.2 : A) := by
  constructor
  · rintro ⟨q, s⟩ ⟨q', s'⟩ e
    simp only at e
    have hq : q = q' := by
      have := congrArg (QuotientAddGroup.mk (s := S)) e
      rwa [QuotientAddGroup.mk_add_of_mem _ s.2, QuotientAddGroup.mk_add_of_mem _ s'.2,
        QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at this
    subst hq
    simp only [Prod.mk.injEq, true_and]
    exact Subtype.ext (add_left_cancel e)
  · intro a
    refine ⟨((a : A ⧸ S), ⟨-(Quotient.out (a : A ⧸ S)) + a, ?_⟩), by simp⟩
    rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq']

def matR (B : Matrix ι ι ℤ) : Matrix ι ι ℝ := B.map (Int.cast : ℤ → ℝ)

theorem intVec_mulVec (B : Matrix ι ι ℤ) (m : ι → ℤ) :
    intVec (B *ᵥ m) = matR B *ᵥ intVec m := by
  funext i
  exact (Int.castRingHom ℝ).map_mulVec B m i

variable [DecidableEq ι]

theorem det_matR (B : Matrix ι ι ℤ) : (matR B).det = (B.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det B).symm

def latSub (B : Matrix ι ι ℤ) : AddSubgroup (ι → ℤ) :=
  (LinearMap.range (Matrix.mulVecLin B)).toAddSubgroup

theorem tsum_indicator_preimage {B : Matrix ι ι ℤ} (hB : B.det ≠ 0) (u : ι → ℝ) :
    ∑' k : ι → ℤ, ((fun x => (matR B)⁻¹ *ᵥ x) ⁻¹' cubeI ι).indicator
        (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec k) =
      ∑' _ : (ι → ℤ) ⧸ latSub B, (1 : ℝ≥0∞) := by
  have hdet : IsUnit (matR B).det := by
    rw [det_matR]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hB)
  have hinj : Injective (B *ᵥ ·) := by
    intro a b e
    have e2 := congrArg intVec e
    rw [intVec_mulVec, intVec_mulVec] at e2
    have e3 := congrArg ((matR B)⁻¹ *ᵥ ·) e2
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at e3
    funext i
    have := congrFun e3 i
    simpa [intVec] using this
  have hmem : ∀ m : ι → ℤ, B *ᵥ m ∈ latSub B := fun m => ⟨m, Matrix.mulVecLin_apply B m⟩
  set eL : (ι → ℤ) ≃ latSub B := Equiv.ofBijective (fun m => ⟨B *ᵥ m, hmem m⟩)
    ⟨fun a b e => hinj (congrArg Subtype.val e), fun ⟨x, m, hm⟩ =>
      ⟨m, Subtype.ext ((Matrix.mulVecLin_apply B m).symm.trans hm)⟩⟩
  rw [← (Equiv.ofBijective _ (bijective_out_add (latSub B))).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun q => ?_
  rw [← eL.tsum_eq]
  have key : ∀ m : ι → ℤ, ((fun x => (matR B)⁻¹ *ᵥ x) ⁻¹' cubeI ι).indicator
      (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec (Quotient.out q + B *ᵥ m)) =
      (cubeI ι).indicator 1 ((matR B)⁻¹ *ᵥ (u + intVec (Quotient.out q)) + intVec m) := by
    intro m
    have e : (matR B)⁻¹ *ᵥ (u + intVec (Quotient.out q + B *ᵥ m)) =
        (matR B)⁻¹ *ᵥ (u + intVec (Quotient.out q)) + intVec m := by
      rw [intVec_add, intVec_mulVec, ← add_assoc, mulVec_add, mulVec_mulVec,
        nonsing_inv_mul _ hdet, one_mulVec]
    by_cases h : (matR B)⁻¹ *ᵥ (u + intVec (Quotient.out q)) + intVec m ∈ cubeI ι
    · rw [indicator_of_mem h, indicator_of_mem (show _ ∈ (fun x => (matR B)⁻¹ *ᵥ x) ⁻¹' cubeI ι
        by rw [mem_preimage, e]; exact h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (by rw [mem_preimage, e] at h'; exact h'))]
  exact (tsum_congr fun m => key m).trans (tsum_indicator_cubeI _)

theorem volume_preimage_matR {B : Matrix ι ι ℤ} (hB : B.det ≠ 0) :
    volume ((fun x => (matR B)⁻¹ *ᵥ x) ⁻¹' cubeI ι) = ENNReal.ofReal |(B.det : ℝ)| := by
  have hdet : (matR B).det ≠ 0 := by rw [det_matR]; exact_mod_cast hB
  have hdi : LinearMap.det (Matrix.toLin' (matR B)⁻¹) ≠ 0 := by
    rw [LinearMap.det_toLin', det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet
  have := addHaar_preimage_linearMap (μ := volume) hdi (cubeI ι)
  rw [LinearMap.det_toLin', det_nonsing_inv, Ring.inverse_eq_inv', inv_inv, det_matR,
    volume_cubeI, mul_one] at this
  exact this

theorem lintegral_cubeI_mulVec {φ : (ι → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hper : ∀ x k, φ (x + intVec k) = φ x) {B : Matrix ι ι ℤ} (hB : B.det ≠ 0) :
    ∫⁻ x in cubeI ι, φ (matR B *ᵥ x) = ∫⁻ x in cubeI ι, φ x := by
  have hdet : (matR B).det ≠ 0 := by rw [det_matR]; exact_mod_cast hB
  have hu : IsUnit (matR B).det := isUnit_iff_ne_zero.mpr hdet
  set E := (fun x => (matR B)⁻¹ *ᵥ x) ⁻¹' cubeI ι
  have hE : MeasurableSet E :=
    measurableSet_cubeI.preimage (Matrix.toLin' (matR B)⁻¹).continuous_of_finiteDimensional.measurable
  set N := ∑' _ : (ι → ℤ) ⧸ latSub B, (1 : ℝ≥0∞)
  have hcount : ∀ u, ∑' k : ι → ℤ, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) (u + intVec k) = N :=
    tsum_indicator_preimage hB
  have hN : N = ENNReal.ofReal |(B.det : ℝ)| := by
    have h1 := lintegral_eq_cubeI (φ := fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ => rfl) hE
    simp only [one_mul, hcount, volume_cubeI, mul_one, lintegral_const,
      Measure.restrict_apply_univ] at h1
    rw [← h1, volume_preimage_matR hB]
  have hpos : 0 < |(B.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hB)
  have hL : Measurable (Matrix.toLin' (matR B)) :=
    (Matrix.toLin' (matR B)).continuous_of_finiteDimensional.measurable
  have hNtop : N ≠ ⊤ := by rw [hN]; exact ENNReal.ofReal_ne_top
  calc ∫⁻ x in cubeI ι, φ (matR B *ᵥ x)
      = ∫⁻ x, E.indicator φ (matR B *ᵥ x) := by
        rw [← lintegral_indicator measurableSet_cubeI]
        refine lintegral_congr fun x => ?_
        have : (matR B)⁻¹ *ᵥ (matR B *ᵥ x) = x := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
        have hiff : matR B *ᵥ x ∈ E ↔ x ∈ cubeI ι := by
          show (matR B)⁻¹ *ᵥ (matR B *ᵥ x) ∈ cubeI ι ↔ _
          rw [this]
        by_cases hx : x ∈ cubeI ι
        · rw [indicator_of_mem hx, indicator_of_mem (hiff.mpr hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hiff.mp h))]
    _ = ∫⁻ u, E.indicator φ u ∂(Measure.map (Matrix.toLin' (matR B)) volume) := by
        rw [lintegral_map (hφ.indicator hE) hL]
        simp only [Matrix.toLin'_apply]
    _ = ENNReal.ofReal |(matR B).det⁻¹| * ∫⁻ u in E, φ u := by
        rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, lintegral_smul_measure,
          lintegral_indicator hE, smul_eq_mul]
    _ = ∫⁻ x in cubeI ι, φ x := by
        rw [lintegral_eq_cubeI hφ hper hE]
        simp only [hcount]
        rw [lintegral_mul_const' _ _ hNtop, hN, det_matR, abs_inv, ENNReal.ofReal_inv_of_pos hpos,
          mul_comm, mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne'
          ENNReal.ofReal_ne_top, mul_one]

theorem lintegral_cubeI_lattice {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g)
    {L : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} {K : ℝ} (hK : K ≠ 0)
    (hLB : L * matR B = K • 1) (hper : ∀ s k, g (s + L *ᵥ intVec k) = g s) :
    ∫⁻ x in cubeI ι, g (L *ᵥ x) = ∫⁻ x in cubeI ι, g (K • x) := by
  have hB : B.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hLB
    rw [det_mul, det_matR, h0, Int.cast_zero, mul_zero, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hK this.symm
  have hφ : Measurable fun x => g (L *ᵥ x) :=
    hg.comp (Matrix.toLin' L).continuous_of_finiteDimensional.measurable
  have e := lintegral_cubeI_mulVec hφ (fun x k => by rw [mulVec_add, hper]) hB
  rw [← e]
  refine setLIntegral_congr_fun measurableSet_cubeI fun x _ => ?_
  rw [mulVec_mulVec, hLB, smul_mulVec, one_mulVec]

theorem lintegral_cubeI_smul_mul {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) {a : ℝ} (ha : a ≠ 0)
    {m : ℕ} (hm : 0 < m) (hper : ∀ s k, g (s + a • intVec k) = g s) :
    ∫⁻ x in cubeI ι, g (a • x) = ∫⁻ x in cubeI ι, g ((a * m) • x) := by
  have hm1 : matR ((m : ℤ) • (1 : Matrix ι ι ℤ)) = (m : ℝ) • 1 := by
    ext p q
    simp only [matR, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have h := lintegral_cubeI_lattice hg (L := a • 1) (B := (m : ℤ) • 1) (K := a * m)
    (mul_ne_zero ha (by exact_mod_cast hm.ne')) (by
      rw [hm1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul])
    (fun s k => by rw [Matrix.smul_mulVec, one_mulVec, hper])
  simpa only [Matrix.smul_mulVec, one_mulVec] using h

theorem lintegral_cubeI_smul_eq {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hpa : ∀ s k, g (s + (a : ℝ) • intVec k) = g s)
    (hpb : ∀ s k, g (s + (b : ℝ) • intVec k) = g s) :
    ∫⁻ x in cubeI ι, g ((a : ℝ) • x) = ∫⁻ x in cubeI ι, g ((b : ℝ) • x) := by
  rw [lintegral_cubeI_smul_mul hg (by exact_mod_cast ha.ne') hb hpa,
    lintegral_cubeI_smul_mul hg (by exact_mod_cast hb.ne') ha hpb, mul_comm]

omit [DecidableEq ι] in
theorem lintegral_torus_eq_cubeI {G : (ι → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hper : ∀ x k, G (x + intVec k) = G x) :
    ∫⁻ t : UnitAddTorus ι, G (Cusp.liftT t) = ∫⁻ x in cubeI ι, G x := by
  have hmp := measurePreserving_pi (fun _ : ι => volume.restrict (Ioc (0 : ℝ) (0 + 1)))
    (fun _ : ι => (volume : Measure UnitAddCircle))
    (f := fun _ => ((↑) : ℝ → UnitAddCircle)) fun _ => UnitAddCircle.measurePreserving_mk 0
  have h1 : ∀ x : ι → ℝ, G (Cusp.liftT fun i => (x i : UnitAddCircle)) = G x := by
    intro x
    choose k hk using fun i => AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq.mp (Cusp.coe_liftC ((x i : UnitAddCircle))).symm)
    have e : Cusp.liftT (fun i => (x i : UnitAddCircle)) = x + intVec k := by
      funext i
      have := hk i
      simp only [zsmul_eq_mul, mul_one] at this
      simp only [Cusp.liftT, Pi.add_apply, intVec]
      linarith
    rw [e, hper]
  have hae : (pi univ fun _ : ι => Ioc (0 : ℝ) (0 + 1)) =ᵐ[volume] cubeI ι := by
    rw [zero_add, cubeI, volume_pi]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ => (0 : ℝ)) (g := fun _ => 1)).trans
      (Measure.univ_pi_Ico_ae_eq_Icc (f := fun _ => (0 : ℝ)) (g := fun _ => 1)).symm
  have hv : (volume : Measure (UnitAddTorus ι)) = Measure.pi fun _ => volume := rfl
  rw [hv]
  refine (hmp.lintegral_comp (f := fun t => G (Cusp.liftT t)) (hG.comp Cusp.measurable_liftT)).symm.trans ?_
  rw [← Measure.restrict_pi_pi, ← volume_pi, setLIntegral_congr hae]
  exact lintegral_congr fun x => h1 x

instance isProbabilityMeasure_Ico : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by simp⟩

omit [DecidableEq ι] in
theorem restrict_cubeI : volume.restrict (cubeI ι) = Measure.pi fun _ => volume.restrict (Ico (0 : ℝ) 1) := by
  rw [cubeI, volume_pi, Measure.restrict_pi_pi]

omit [DecidableEq ι] in
theorem lintegral_cubeI_comp {ι' : Type*} [Fintype ι'] {σ : ι' → ι} (hσ : Injective σ)
    {Ψ : (ι' → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ s in cubeI ι, Ψ (fun i => s (σ i)) = ∫⁻ w in cubeI ι', Ψ w := by
  classical
  set μ : ι → Measure ℝ := fun _ => volume.restrict (Ico (0 : ℝ) 1)
  set p : ι → Prop := fun i => ∃ i', σ i' = i
  set e : ι' ≃ {i // p i} := Equiv.ofInjective σ hσ
  have hmp := measurePreserving_piEquivPiSubtypeProd (α := fun _ => ℝ) μ p
  have hmc := measurePreserving_piCongrLeft (α := fun _ : {i // p i} => ℝ)
    (fun i : {i // p i} => μ i) e
  set g : ({i // p i} → ℝ) → ℝ≥0∞ := fun a => Ψ fun i' => a (e i')
  have hg : Measurable g := hΨ.comp (measurable_pi_iff.mpr fun i' => measurable_pi_apply _)
  rw [restrict_cubeI, restrict_cubeI]
  refine (hmp.lintegral_comp (f := g ∘ Prod.fst) (hg.comp measurable_fst)).trans ?_
  simp only [Function.comp_apply]
  rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  refine (hmc.lintegral_comp hg).symm.trans ?_
  refine lintegral_congr fun w => ?_
  simp only [g]
  congr 1
  funext i'
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e w i'

end Selberg.Automorphic.Measure
