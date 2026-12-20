module

public import SelbergOrthogonality.Automorphic.Measure.Volume
public import SelbergOrthogonality.Automorphic.Reduce.Idele

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology Matrix Set IsDedekindDomain Filter

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

def IsIntUnit (u : FiniteAdeles) : Prop := ∀ v : Place, Valued.v (u v) = 1

theorem IsIntUnit.mul {u u' : FiniteAdeles} (hu : IsIntUnit u) (hu' : IsIntUnit u') :
    IsIntUnit (u * u') := fun v => by
  rw [finiteAdeles_mul_apply, Valuation.map_mul, hu v, hu' v, one_mul]

theorem isIntUnit_one : IsIntUnit (1 : FiniteAdeles) := fun v => by
  rw [show (1 : FiniteAdeles) v = 1 from rfl, Valuation.map_one]

theorem abs_eq_one_of_valuation {r : ℚ} (hr : r ≠ 0) (h : ∀ v : Place, v.valuation ℚ r = 1) :
    |r| = 1 := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ r fun v => (h v).le
  obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ r⁻¹ fun v => by
    rw [map_inv₀, h v, inv_one]
  have hz' : (z : ℚ) = r := by simpa using hz
  have hw' : (w : ℚ) = r⁻¹ := by simpa using hw
  have hzw : z * w = 1 := by
    have : ((z * w : ℤ) : ℚ) = 1 := by rw [Int.cast_mul, hz', hw', mul_inv_cancel₀ hr]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hzw with h1 | h1
  · rw [← hz', h1]; simp
  · rw [← hz', h1]; simp

theorem valued_rat_mul (q : ℚ) {u : FiniteAdeles} (hu : IsIntUnit u) (v : Place) :
    Valued.v ((algebraMap ℚ FiniteAdeles q * u) v) = v.valuation ℚ q := by
  rw [finiteAdeles_mul_apply, Valuation.map_mul, hu v, mul_one, finiteAdeles_algebraMap_apply,
    valued_algebraMap]

theorem abs_eq_of_rat_mul {q q' : ℚ} (hq : q ≠ 0) (hq' : q' ≠ 0) {u u' : FiniteAdeles}
    (hu : IsIntUnit u) (hu' : IsIntUnit u')
    (h : algebraMap ℚ FiniteAdeles q * u = algebraMap ℚ FiniteAdeles q' * u') : |q| = |q'| := by
  have hv : ∀ v : Place, v.valuation ℚ (q / q') = 1 := by
    intro v
    have e := congrArg (fun x : FiniteAdeles => Valued.v (x v)) h
    simp only [valued_rat_mul _ hu, valued_rat_mul _ hu'] at e
    rw [map_div₀, e, div_self]
    exact (Valuation.ne_zero_iff _).mpr hq'
  have := abs_eq_one_of_valuation (div_ne_zero hq hq') hv
  rwa [abs_div, div_eq_one_iff_eq (abs_ne_zero.mpr hq')] at this

open Classical in
def finNorm (d : FiniteAdeles) : ℝ :=
  if hd : IsUnit d then (((|Classical.choose (exists_rat_mul_intUnit hd)|) : ℚ) : ℝ)⁻¹ else 0

theorem finNorm_eq {d : FiniteAdeles} (hd : IsUnit d) {q : ℚ} (hq : q ≠ 0) {u : FiniteAdeles}
    (hu : IsIntUnit u) (hdq : d = algebraMap ℚ FiniteAdeles q * u) :
    finNorm d = (((|q|) : ℚ) : ℝ)⁻¹ := by
  simp only [finNorm, hd, ↓reduceDIte]
  obtain ⟨hq', u', hu', hd'⟩ := Classical.choose_spec (exists_rat_mul_intUnit hd)
  rw [abs_eq_of_rat_mul hq' hq hu' hu (hd'.symm.trans hdq)]

theorem finNorm_mul {d d' : FiniteAdeles} (hd : IsUnit d) (hd' : IsUnit d') :
    finNorm (d * d') = finNorm d * finNorm d' := by
  obtain ⟨q, hq, u, hu, rfl⟩ := exists_rat_mul_intUnit hd
  obtain ⟨q', hq', u', hu', rfl⟩ := exists_rat_mul_intUnit hd'
  rw [finNorm_eq hd hq hu rfl, finNorm_eq hd' hq' hu' rfl,
    finNorm_eq (hd.mul hd') (mul_ne_zero hq hq') (IsIntUnit.mul hu hu') (by rw [map_mul]; ring),
    abs_mul, Rat.cast_mul, mul_inv]

theorem finNorm_algebraMap {q : ℚ} (hq : q ≠ 0) :
    finNorm (algebraMap ℚ FiniteAdeles q) = (((|q|) : ℚ) : ℝ)⁻¹ :=
  finNorm_eq ((IsUnit.mk0 q hq).map _) hq isIntUnit_one (mul_one _).symm

theorem finNorm_of_isIntUnit {u : FiniteAdeles} (hu : IsUnit u) (h : IsIntUnit u) : finNorm u = 1 := by
  rw [finNorm_eq hu one_ne_zero h (by rw [map_one, one_mul])]
  simp

theorem finNorm_pos {d : FiniteAdeles} (hd : IsUnit d) : 0 < finNorm d := by
  obtain ⟨q, hq, u, hu, rfl⟩ := exists_rat_mul_intUnit hd
  rw [finNorm_eq hd hq hu rfl]
  exact inv_pos.mpr (by exact_mod_cast abs_pos.mpr hq)

theorem det_mem_intAdeles {A : Matrix (Fin n) (Fin n) FiniteAdeles} (h : ∀ i j, A i j ∈ intAdeles) :
    A.det ∈ intAdeles := by
  have e : A = intAdeles.subtype.mapMatrix (Matrix.of fun i j => (⟨A i j, h i j⟩ : intAdeles)) := by
    ext i j
    rfl
  rw [e, ← RingHom.map_det]
  exact Subtype.prop _

theorem isUnit_det_GL {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    IsUnit (g : Matrix (Fin n) (Fin n) R).det := Matrix.isUnits_det_units g

theorem isIntUnit_det_Kf {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    IsIntUnit (k : Matrix (Fin n) (Fin n) FiniteAdeles).det := by
  rw [mem_Kf_iff] at hk
  have h1 := mem_intAdeles.mp (det_mem_intAdeles fun i j => (hk i j).1)
  have h2 := mem_intAdeles.mp (det_mem_intAdeles fun i j => (hk i j).2)
  have h3 : (k : Matrix (Fin n) (Fin n) FiniteAdeles).det *
      ((k⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles).det = 1 := by
    rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  intro v
  have e := congrArg (fun x : FiniteAdeles => Valued.v (x v)) h3
  simp only [finiteAdeles_mul_apply, Valuation.map_mul] at e
  rw [show (1 : FiniteAdeles) v = 1 from rfl, Valuation.map_one] at e
  refine le_antisymm (h1 v) ?_
  calc (1 : _) = _ := e.symm
    _ ≤ Valued.v ((k : Matrix (Fin n) (Fin n) FiniteAdeles).det v) := mul_le_of_le_one_right' (h2 v)

def adNorm (x : AdelicGL n) : ℝ :=
  |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| * finNorm (x.2 : Matrix (Fin n) (Fin n) FiniteAdeles).det

theorem adNorm_mul (x y : AdelicGL n) : adNorm (x * y) = adNorm x * adNorm y := by
  unfold adNorm
  rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mul, det_mul, det_mul, abs_mul,
    finNorm_mul (isUnit_det_GL _) (isUnit_det_GL _)]
  ring

theorem adNorm_pos (x : AdelicGL n) : 0 < adNorm x :=
  mul_pos (abs_pos.mpr (isUnit_det_GL x.1).ne_zero) (finNorm_pos (isUnit_det_GL x.2))

theorem adNorm_rationalPoint (γ : GL (Fin n) ℚ) : adNorm (rationalPoint γ) = 1 := by
  unfold adNorm rationalPoint
  have h1 : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det = algebraMap ℚ ℝ (γ : Matrix (Fin n) (Fin n) ℚ).det := by
    rw [RingHom.map_det]; rfl
  have h2 : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeles) γ : GL (Fin n) FiniteAdeles) :
      Matrix (Fin n) (Fin n) FiniteAdeles).det =
        algebraMap ℚ FiniteAdeles (γ : Matrix (Fin n) (Fin n) ℚ).det := by
    rw [RingHom.map_det]; rfl
  have hq := (isUnit_det_GL γ).ne_zero
  rw [h1, h2, finNorm_algebraMap hq, eq_ratCast, ← Rat.cast_abs]
  exact mul_inv_cancel₀ (by exact_mod_cast abs_ne_zero.mpr hq)

theorem adNorm_of_mem_Kf {x : AdelicGL n} (hx : x.2 ∈ Kf n) :
    adNorm x = |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| := by
  rw [adNorm, finNorm_of_isIntUnit (isUnit_det_GL _) (isIntUnit_det_Kf hx), mul_one]

theorem continuous_finNorm_det :
    Continuous fun k : GL (Fin n) FiniteAdeles => finNorm (k : Matrix (Fin n) (Fin n) FiniteAdeles).det := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  have hU : (fun k => h⁻¹ * k) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles)) ∈ 𝓝 h := by
    refine (isOpen_Kf.preimage (continuous_const.mul continuous_id :
      Continuous fun k : GL (Fin n) FiniteAdeles => h⁻¹ * k)).mem_nhds ?_
    show h⁻¹ * h ∈ Kf n
    rw [inv_mul_cancel]
    exact (Kf n).one_mem
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hU] with k hk
  have e : k = h * (h⁻¹ * k) := by group
  rw [e, Units.val_mul, det_mul, finNorm_mul (isUnit_det_GL h) (isUnit_det_GL _),
    finNorm_of_isIntUnit (isUnit_det_GL _) (isIntUnit_det_Kf hk), mul_one]

theorem continuous_adNorm : Continuous (adNorm (n := n)) :=
  ((Units.continuous_val.comp continuous_fst).matrix_det.abs).mul
    (continuous_finNorm_det.comp continuous_snd)

theorem measurable_adNorm : Measurable (adNorm (n := n)) := continuous_adNorm.measurable

def scal (c : ℝ) (g : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  if hc : c = 0 then g else
    ⟨c • (g : Matrix (Fin n) (Fin n) ℝ), c⁻¹ • ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]⟩

theorem val_scal {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) :
    ((scal c g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = c • (g : Matrix (Fin n) (Fin n) ℝ) := by
  simp [scal, hc]

theorem val_inv_scal {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) :
    (((scal c g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      c⁻¹ • ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  simp [scal, hc]

theorem scal_mul_left (c : ℝ) (h g : GL (Fin n) ℝ) : scal c (h * g) = h * scal c g := by
  by_cases hc : c = 0
  · simp [scal, hc]
  · ext1
    rw [val_scal hc, Units.val_mul, Units.val_mul, val_scal hc, Matrix.mul_smul]

theorem det_scal {c : ℝ} (hc : c ≠ 0) (g : GL (Fin n) ℝ) :
    ((scal c g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
      c ^ n * (g : Matrix (Fin n) (Fin n) ℝ).det := by
  rw [val_scal hc, det_smul, Fintype.card_fin]

theorem measurable_scal : Measurable fun p : ℝ × GL (Fin n) ℝ => scal p.1 p.2 := by
  rw [← measurableEmbedding_ev.measurable_comp_iff]
  have e : (ev ∘ fun p : ℝ × GL (Fin n) ℝ => scal p.1 p.2) =
      fun p => if p.1 = 0 then ev p.2 else p.1 • ev p.2 := by
    funext p
    by_cases hc : p.1 = 0
    · simp [Function.comp, hc, scal]
    · simp only [Function.comp, hc, ↓reduceIte]
      exact val_scal hc p.2
  rw [e]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (measurableEmbedding_ev.measurable.comp measurable_snd)
    (measurable_fst.smul (measurableEmbedding_ev.measurable.comp measurable_snd))

theorem absSum_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : absSum (c • M) = |c| * absSum M := by
  simp only [absSum, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem realHeight_scal_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (g : GL (Fin n) ℝ) :
    c * realHeight g ≤ realHeight (scal c g) := by
  rw [realHeight_eq, realHeight_eq, val_scal hc0.ne', val_inv_scal hc0.ne', absSum_smul, absSum_smul,
    abs_of_pos hc0, abs_of_pos (inv_pos.mpr hc0)]
  have h1 := absSum_nonneg (g : Matrix (Fin n) (Fin n) ℝ)
  have h2 := absSum_nonneg ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have h3 : c ≤ c⁻¹ := hc1.trans (one_le_inv₀ hc0 |>.mpr hc1)
  nlinarith [mul_le_mul_of_nonneg_right h3 h2]

theorem schur_smul {t : ℝ} (ht : t ≠ 0) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    schur (t • S) = t • schur S := by
  ext i j
  simp only [schur, Matrix.smul_apply, smul_eq_mul]
  rw [show t * S i.castSucc (Fin.last n) * (t * S (Fin.last n) j.castSucc) =
    t * (t * (S i.castSucc (Fin.last n) * S (Fin.last n) j.castSucc)) by ring,
    mul_div_mul_left _ _ ht]
  ring

theorem isReduced_smul : ∀ (n : ℕ) {t : ℝ} (_ : 0 < t) (S : Matrix (Fin n) (Fin n) ℝ),
    Reduce.IsReduced n (t • S) ↔ Reduce.IsReduced n S
  | 0, _, _, _ => Iff.rfl
  | n + 1, t, ht, S => by
    simp only [Reduce.IsReduced, schur_smul ht.ne', isReduced_smul n ht, Matrix.smul_apply,
      smul_eq_mul, mul_div_mul_left _ _ ht.ne']
    refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    refine forall_congr' fun i => imp_congr Iff.rfl ?_
    rw [show 3 / 4 * (t * S (Fin.last n) (Fin.last n)) = t * (3 / 4 * S (Fin.last n) (Fin.last n)) by
      ring]
    exact mul_le_mul_iff_of_pos_left ht

theorem scal_mem_siegel_iff {c : ℝ} (hc : 0 < c) (g : GL (Fin n) ℝ) :
    scal c g ∈ siegel n ↔ g ∈ siegel n := by
  show Reduce.IsReduced n _ ↔ Reduce.IsReduced n _
  rw [val_scal hc.ne', transpose_smul, smul_mul_smul_comm]
  exact isReduced_smul n (mul_pos hc hc) _

theorem key_scal_le_iff {c : ℝ} (hc : 0 < c) (a b : GL (Fin n) ℝ) :
    key (scal c a) ≤ key (scal c b) ↔ key a ≤ key b := by
  have hent : ∀ (g : GL (Fin n) ℝ) (p : LexIdx n), ent (scal c g) p = c * ent g p := by
    intro g p
    simp [ent, val_scal hc.ne']
  have habs : ∀ g : GL (Fin n) ℝ, absSum ((scal c g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      c * absSum (g : Matrix (Fin n) (Fin n) ℝ) := by
    intro g
    rw [val_scal hc.ne', absSum_smul, abs_of_pos hc]
  simp only [key_le_iff, lexKey_lt_iff, lexKey_eq_iff, hent, habs, mul_lt_mul_iff_of_pos_left hc,
    mul_right_inj' hc.ne']

theorem scal_mem_fund_iff {c : ℝ} (hc : 0 < c) (g : GL (Fin n) ℝ) :
    scal c g ∈ fund n ↔ g ∈ fund n := by
  simp only [fund, mem_ofPred_eq, ← scal_mul_left, scal_mem_siegel_iff hc, key_scal_le_iff hc]

def toOne (x : AdelicGL n) : AdelicGL n := (scal (adNorm x ^ (-(n : ℝ)⁻¹)) x.1, x.2)

theorem scalar_pos (x : AdelicGL n) : 0 < adNorm x ^ (-(n : ℝ)⁻¹) :=
  Real.rpow_pos_of_pos (adNorm_pos x) _

theorem adNorm_toOne (x : AdelicGL n) : adNorm (toOne x) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [adNorm, toOne, Matrix.det_fin_zero, finNorm_of_isIntUnit isUnit_one isIntUnit_one]
  · have hx := adNorm_pos x
    unfold toOne
    rw [adNorm, det_scal (scalar_pos x).ne', abs_mul, abs_of_pos (pow_pos (scalar_pos x) n), mul_assoc,
      ← adNorm, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, neg_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), Real.rpow_neg_one, inv_mul_cancel₀ hx.ne']

theorem toOne_mul {h : AdelicGL n} (hh : adNorm h = 1) (x : AdelicGL n) :
    toOne (h * x) = h * toOne x := by
  unfold toOne
  rw [adNorm_mul, hh, one_mul, Prod.fst_mul, Prod.snd_mul, scal_mul_left]
  rfl

theorem measurable_toOne : Measurable (toOne (n := n)) :=
  (measurable_scal.comp ((measurable_adNorm.pow_const _).prodMk measurable_fst)).prodMk measurable_snd

theorem toOne_mem_fundA_iff (x : AdelicGL n) : toOne x ∈ fundA n ↔ x ∈ fundA n := by
  simp only [fundA, toOne, mem_prod, scal_mem_fund_iff (scalar_pos x)]

def band (n : ℕ) : Set (AdelicGL n) := adNorm ⁻¹' Ico 1 (Real.exp n)

theorem measurableSet_band : MeasurableSet (band n) := measurable_adNorm measurableSet_Ico

def haar1 (n : ℕ) : Measure (AdelicGL n) := ((haarA n).restrict (band n)).map toOne

theorem map_mul_haar1 {h : AdelicGL n} (hh : adNorm h = 1) : (haar1 n).map (h * ·) = haar1 n := by
  unfold haar1
  rw [Measure.map_map (measurable_const_mul h) measurable_toOne]
  have e1 : ((h * ·) ∘ toOne) = toOne ∘ (h * ·) := by
    funext x
    exact (toOne_mul hh x).symm
  rw [e1, ← Measure.map_map measurable_toOne (measurable_const_mul h)]
  have hpre : (h * ·) ⁻¹' band n = band n := by
    ext x
    simp [band, adNorm_mul, hh]
  have e2 : ((haarA n).restrict (band n)).map (h * ·) = (haarA n).restrict (band n) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map (measurable_const_mul h) measurableSet_band, map_mul_left_eq_self]
  rw [e2]

instance sMulInvariantMeasure_haar1 : SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) (haar1 n) := by
  refine ⟨fun γ s hs => ?_⟩
  have e := congrArg (fun μ : Measure (AdelicGL n) => μ s)
    (map_mul_haar1 (adNorm_rationalPoint γ))
  rw [Measure.map_apply (measurable_const_mul _) hs] at e
  exact e

theorem ae_adNorm_haar1 : ∀ᵐ x ∂haar1 n, adNorm x = 1 := by
  rw [haar1, ae_map_iff measurable_toOne.aemeasurable
    (measurableSet_eq_fun measurable_adNorm measurable_const)]
  exact Eventually.of_forall adNorm_toOne

theorem isFundamentalDomain_haar1 : IsFundamentalDomain (GL (Fin n) ℚ) (fundA n) (haar1 n) :=
  isFundamentalDomain_fundA _

def rsMeasure (n : ℕ) : Measure (AdelicGL n) := (haar1 n).restrict (fundA n)

theorem ae_Kf_rsMeasure : ∀ᵐ x ∂rsMeasure n, x.2 ∈ Kf n :=
  (ae_restrict_mem measurableSet_fundA).mono fun _ hx => hx.2

theorem ae_det_rsMeasure : ∀ᵐ x ∂rsMeasure n, |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  filter_upwards [ae_restrict_of_ae (s := fundA n) ae_adNorm_haar1,
    ae_restrict_mem measurableSet_fundA] with x hx hxF
  rw [← adNorm_of_mem_Kf hxF.2, hx]

theorem lintegral_rsMeasure {f : AdelicGL n → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂rsMeasure n = ∫⁻ x in band n ∩ fundA n, f (toOne x) ∂haarA n := by
  rw [rsMeasure, ← lintegral_indicator measurableSet_fundA, haar1,
    lintegral_map (hf.indicator measurableSet_fundA) measurable_toOne,
    ← lintegral_indicator (measurableSet_band.inter measurableSet_fundA),
    ← lintegral_indicator measurableSet_band]
  refine lintegral_congr fun x => ?_
  by_cases hb : x ∈ band n <;> by_cases hF : x ∈ fundA n <;>
    simp [indicator, hb, hF, toOne_mem_fundA_iff]

theorem band_inter_fundA_subset :
    band n ∩ fundA n ⊆ {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|} ×ˢ
      (Kf n : Set (GL (Fin n) FiniteAdeles)) := by
  rintro x ⟨hb, hF⟩
  refine ⟨?_, hF.2⟩
  show 1 ≤ |(x.1 : Matrix (Fin n) (Fin n) ℝ).det|
  rw [← adNorm_of_mem_Kf hF.2]
  exact hb.1

theorem lintegral_rsMeasure_lt_top {f : AdelicGL n → ENNReal} (hf : Measurable f) {K : ℕ}
    (hK : n * n < K) {C : ENNReal} (hC : C ≠ ⊤)
    (hb : ∀ x ∈ band n ∩ fundA n, f (toOne x) ≤ C * ENNReal.ofReal ((realHeight x.1 ^ K)⁻¹)) :
    ∫⁻ x, f x ∂rsMeasure n < ⊤ := by
  set S := {g : GL (Fin n) ℝ | 1 ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const
      ((Units.continuous_val.matrix_det.abs).measurable)
  have hg : Measurable fun x : AdelicGL n => C * ENNReal.ofReal ((realHeight x.1 ^ K)⁻¹) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((continuous_realHeight.comp continuous_fst).pow K).measurable.inv))
  rw [lintegral_rsMeasure hf]
  calc ∫⁻ x in band n ∩ fundA n, f (toOne x) ∂haarA n
      ≤ ∫⁻ x in band n ∩ fundA n, C * ENNReal.ofReal ((realHeight x.1 ^ K)⁻¹) ∂haarA n :=
        setLIntegral_mono hg hb
    _ ≤ ∫⁻ x in S ×ˢ (Kf n : Set (GL (Fin n) FiniteAdeles)),
          C * ENNReal.ofReal ((realHeight x.1 ^ K)⁻¹) ∂haarA n :=
        lintegral_mono_set band_inter_fundA_subset
    _ = C * ((∫⁻ g in S, ENNReal.ofReal ((realHeight g ^ K)⁻¹) ∂haarR n) * haarF n (Kf n)) := by
        have hm : Measurable fun x : AdelicGL n => ENNReal.ofReal ((realHeight x.1 ^ K)⁻¹) :=
          ENNReal.measurable_ofReal.comp
            (((continuous_realHeight.comp continuous_fst).pow K).measurable.inv)
        rw [lintegral_const_mul _ hm, haarA, ← Measure.prod_restrict]
        congr 1
        have := lintegral_prod_mul (μ := (haarR n).restrict S)
          (ν := (haarF n).restrict (Kf n : Set (GL (Fin n) FiniteAdeles)))
          (f := fun g => ENNReal.ofReal ((realHeight g ^ K)⁻¹)) (g := fun _ => 1)
          (ENNReal.measurable_ofReal.comp ((continuous_realHeight.pow K).measurable.inv)).aemeasurable
          aemeasurable_const
        simpa using this
    _ < ⊤ := by
        rw [haarF_Kf, mul_one]
        exact ENNReal.mul_lt_top hC.lt_top (lintegral_height_lt_top hK)

end Selberg.Automorphic.Measure
