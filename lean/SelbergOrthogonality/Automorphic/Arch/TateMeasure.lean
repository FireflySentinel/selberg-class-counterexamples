module

public import SelbergOrthogonality.Automorphic.Arch.TateUnfold

@[expose] public section

noncomputable section

open MeasureTheory Matrix ENNReal

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

def blkE (r : ℕ) : E (r + 1) ≃ᵐ (ℝ × (Fin r → ℝ)) × (E r × (Fin r → ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Fin (r + 1) → ℝ) (Fin.last r)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last r))
      ((MeasurableEquiv.piCongrRight fun _ =>
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last r)).trans
        ((MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin r → ℝ) (Fin r)).trans
          MeasurableEquiv.prodComm)))

theorem blkE_apply (X : E (r + 1)) : blkE r X =
    ((X (Fin.last r) (Fin.last r), fun j => X (Fin.last r) j.castSucc),
      (fun i j => X i.castSucc j.castSucc, fun i => X i.castSucc (Fin.last r))) := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
  · funext j
    show X (Fin.last r) ((Fin.last r).succAbove j) = X (Fin.last r) j.castSucc
    rw [Fin.succAbove_last]
  · funext i j
    show X ((Fin.last r).succAbove i) ((Fin.last r).succAbove j) = X i.castSucc j.castSucc
    rw [Fin.succAbove_last]
  · funext i
    show X ((Fin.last r).succAbove i) (Fin.last r) = X i.castSucc (Fin.last r)
    rw [Fin.succAbove_last]

theorem measurePreserving_blkE : MeasurePreserving (blkE r) volume volume := by
  have h1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (r + 1) => (volume : Measure (Fin (r + 1) → ℝ))) (Fin.last r)
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => (volume : Measure ℝ))
    (Fin.last r)
  have h3 := measurePreserving_pi (fun _ : Fin r => (volume : Measure (Fin (r + 1) → ℝ)))
    (fun _ : Fin r => (volume : Measure ℝ).prod (Measure.pi fun _ : Fin r => (volume : Measure ℝ)))
    (fun _ => h2)
  have h4 := measurePreserving_arrowProdEquivProdArrow ℝ (Fin r → ℝ) (Fin r)
    (fun _ => (volume : Measure ℝ)) (fun _ => Measure.pi fun _ : Fin r => (volume : Measure ℝ))
  have h5 := Measure.measurePreserving_swap
    (μ := Measure.pi fun _ : Fin r => (volume : Measure ℝ))
    (ν := Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin r => (volume : Measure ℝ))
  exact (h2.prod ((h5.comp h4).comp h3)).comp h1

theorem lintegral_linear_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (f : V →ₗ[ℝ] V) (hf : LinearMap.det f ≠ 0) {g : V → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ v, g v ∂μ = ENNReal.ofReal |LinearMap.det f| * ∫⁻ v, g (f v) ∂μ := by
  rw [← lintegral_map hg (LinearMap.continuous_of_finiteDimensional f).measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hf, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hf, abs_one,
    ENNReal.ofReal_one, one_mul]

def nY (y : Fin r → ℝ) : (E r × (Fin r → ℝ)) →ₗ[ℝ] (E r × (Fin r → ℝ)) where
  toFun p := (fun i j => p.2 i * y j, 0)
  map_add' p q := by
    ext <;> simp [add_mul]
  map_smul' c p := by
    ext <;> simp [mul_assoc]

theorem isNilpotent_nY (y : Fin r → ℝ) : IsNilpotent (nY y) :=
  ⟨2, LinearMap.ext fun p => by
    rw [pow_two, Module.End.mul_apply]
    ext <;> simp [nY]⟩

def lDY (d : ℝ) (y : Fin r → ℝ) : (E r × (Fin r → ℝ)) →ₗ[ℝ] (E r × (Fin r → ℝ)) :=
  d • (1 + nY y)

theorem finrank_Ec : Module.finrank ℝ (E r × (Fin r → ℝ)) = r * r + r := by
  simp [Module.finrank_prod, E, Module.finrank_pi_fintype]

theorem det_lDY (d : ℝ) (y : Fin r → ℝ) : LinearMap.det (lDY d y) = d ^ (r * r + r) := by
  rw [lDY, LinearMap.det_smul, det_one_add_nilpotent (isNilpotent_nY y), mul_one, finrank_Ec]

theorem lDY_apply (d : ℝ) (y : Fin r → ℝ) (p : E r × (Fin r → ℝ)) :
    lDY d y p = (fun i j => d * (p.1 i j + p.2 i * y j), fun i => d * p.2 i) := by
  ext <;> simp [lDY, nY, mul_add]

def tMat (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  z • reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (Matrix.of H + vecMulVec c y) (replicateCol (Fin 1) c) (replicateRow (Fin 1) y) 1)

def tM (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) : E (r + 1) :=
  fun i j => tMat z y H c i j

theorem tMat_cc (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) (i j : Fin r) :
    tMat z y H c i.castSucc j.castSucc = z * (H i j + c i * y j) := by
  simp [tMat, show (i.castSucc : Fin (r + 1)) = Fin.castAdd 1 i from rfl,
    show (j.castSucc : Fin (r + 1)) = Fin.castAdd 1 j from rfl, finSumFinEquiv_symm_apply_castAdd,
    vecMulVec_apply]

theorem tMat_cl (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) (i : Fin r) :
    tMat z y H c i.castSucc (Fin.last r) = z * c i := by
  simp [tMat, show (i.castSucc : Fin (r + 1)) = Fin.castAdd 1 i from rfl,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_last]

theorem tMat_lc (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) (j : Fin r) :
    tMat z y H c (Fin.last r) j.castSucc = z * y j := by
  simp [tMat, show (j.castSucc : Fin (r + 1)) = Fin.castAdd 1 j from rfl,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_last]

theorem tMat_ll (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) :
    tMat z y H c (Fin.last r) (Fin.last r) = z := by
  simp [tMat, finSumFinEquiv_symm_last]

theorem det_tMat (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) :
    (tMat z y H c).det = z ^ (r + 1) * (Matrix.of H).det := by
  have hv : replicateCol (Fin 1) c * replicateRow (Fin 1) y = vecMulVec c y := by
    ext i j
    simp [mul_apply, vecMulVec_apply]
  rw [tMat, det_smul, det_reindex_self, det_fromBlocks_one₂₂, hv, add_sub_cancel_right,
    Fintype.card_fin]

theorem blkE_tM (z : ℝ) (y : Fin r → ℝ) (H : E r) (c : Fin r → ℝ) :
    blkE r (tM z y H c) = ((z, z • y), lDY z y (H, c)) := by
  rw [blkE_apply, lDY_apply]
  simp only [tM, tMat_cc, tMat_cl, tMat_lc, tMat_ll]
  rfl

instance isAddHaarMeasure_volume_E : (volume : Measure (E r)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _

instance isAddHaarMeasure_volume_Ec : (volume : Measure (E r × (Fin r → ℝ))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

theorem ae_ne_zero_real : ∀ᵐ z : ℝ, z ≠ 0 := by
  rw [ae_iff]
  simp

theorem lintegral_vol_prod {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z = ∫⁻ x, ∫⁻ y, f (x, y) := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod f hf.aemeasurable

theorem measurable_tM : Measurable fun p : (ℝ × (Fin r → ℝ)) × (E r × (Fin r → ℝ)) =>
    tM p.1.1 p.1.2 p.2.1 p.2.2 := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact Continuous.measurable (by unfold tM tMat; fun_prop)

theorem lintegral_E_tate {Q : E (r + 1) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ X, Q X = ∫⁻ zy : ℝ × (Fin r → ℝ), ∫⁻ Hc : E r × (Fin r → ℝ),
      ENNReal.ofReal (|zy.1| ^ (r * r + 2 * r)) * Q (tM zy.1 zy.2 Hc.1 Hc.2) := by
  have hm : Measurable fun p : (ℝ × (Fin r → ℝ)) × (E r × (Fin r → ℝ)) => Q ((blkE r).symm p) :=
    hQ.comp (blkE r).symm.measurable
  have hm2 : Measurable fun zy : ℝ × (Fin r → ℝ) => ∫⁻ Hc : E r × (Fin r → ℝ),
      ENNReal.ofReal (|zy.1| ^ (r * r + 2 * r)) * Q (tM zy.1 zy.2 Hc.1 Hc.2) :=
    Measurable.lintegral_prod_right' (f := fun p : (ℝ × (Fin r → ℝ)) × (E r × (Fin r → ℝ)) =>
      ENNReal.ofReal (|p.1.1| ^ (r * r + 2 * r)) * Q (tM p.1.1 p.1.2 p.2.1 p.2.2))
      ((ENNReal.measurable_ofReal.comp
        ((continuous_abs.comp continuous_fst.fst).pow _).measurable).mul (hQ.comp measurable_tM))
  rw [← (measurePreserving_blkE (r := r)).symm.lintegral_comp_emb
    (blkE r).symm.measurableEmbedding, lintegral_vol_prod hm,
    lintegral_vol_prod (f := fun zy : ℝ × (Fin r → ℝ) => ∫⁻ Ac : E r × (Fin r → ℝ),
      Q ((blkE r).symm (zy, Ac))) hm.lintegral_prod_right', lintegral_vol_prod hm2]
  refine lintegral_congr_ae (ae_ne_zero_real.mono fun z hz => ?_)
  dsimp only
  have hI : Measurable fun y' : Fin r → ℝ => ∫⁻ Ac : E r × (Fin r → ℝ),
      Q ((blkE r).symm ((z, y'), Ac)) :=
    (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  rw [lintegral_linear_comp volume (z • LinearMap.id) (by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; exact pow_ne_zero _ hz) hI]
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
    ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have hJ : Measurable fun Ac : E r × (Fin r → ℝ) => Q ((blkE r).symm ((z, z • y), Ac)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [LinearMap.smul_apply, LinearMap.id_apply, lintegral_linear_comp volume (lDY z y)
    (by rw [det_lDY]; exact pow_ne_zero _ hz) hJ, det_lDY, ← lintegral_const_mul' _ _ ofReal_ne_top,
    ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr fun Hc => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← pow_add, abs_pow,
    show r + (r * r + r) = r * r + 2 * r by ring, ← blkE_tM, MeasurableEquiv.symm_apply_apply]

theorem lintegral_haarR_eq {n : ℕ} {f : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR n = ∫⁻ X, wt X * Function.extend ev f 0 X := by
  have hev := measurableEmbedding_ev (n := n)
  have hext : Measurable (Function.extend ev f 0) := hev.measurable_extend hf measurable_const
  have h1 : ∀ g, Function.extend ev f 0 (ev g) = f g := fun g => hev.injective.extend_apply f 0 g
  calc ∫⁻ g, f g ∂haarR n = ∫⁻ g, Function.extend ev f 0 (ev g) ∂haarR n := by simp only [h1]
    _ = ∫⁻ X, Function.extend ev f 0 X ∂(Measure.map ev (haarR n)) := (hev.lintegral_map _).symm
    _ = ∫⁻ X in Set.range ev, Function.extend ev f 0 X ∂matHaar n := by rw [haarR, hev.map_comap]
    _ = ∫⁻ X, Function.extend ev f 0 X ∂matHaar n := by
        refine setLIntegral_eq_of_support_subset fun X hX => ?_
        by_contra hn
        exact hX (by rw [Function.extend_apply' _ _ _ hn]; rfl)
    _ = ∫⁻ X, wt X * Function.extend ev f 0 X := by
        rw [matHaar, lintegral_withDensity_eq_lintegral_mul _ measurable_wt hext]
        rfl

def nz (z : ℝ) : ℝ := if z = 0 then 1 else z

theorem nz_ne_zero (z : ℝ) : nz z ≠ 0 := by
  unfold nz
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem nz_of_ne {z : ℝ} (hz : z ≠ 0) : nz z = z := by simp [nz, hz]

theorem measurable_nz : Measurable nz :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id

def tauG (z : ℝ) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) : GL (Fin (r + 1)) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (tMat (nz z) y (ev h) c)
    (by rw [det_tMat]; exact mul_ne_zero (pow_ne_zero _ (nz_ne_zero z)) (det_ev_ne_zero h))

theorem ev_tauG (z : ℝ) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    ev (tauG z y h c) = tM (nz z) y (ev h) c := rfl

theorem continuous_tM4 : Continuous fun x : ℝ × (Fin r → ℝ) × E r × (Fin r → ℝ) =>
    tM x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold tM tMat
  fun_prop

def tauQ (q : (ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ)) : GL (Fin (r + 1)) ℝ :=
  tauG q.1.1 q.1.2 q.2.2 q.2.1

theorem measurable_tauQ : Measurable (tauQ (r := r)) := by
  refine (measurableEmbedding_ev (n := r + 1)).measurable_comp_iff.mp ?_
  change Measurable fun q : (ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ) =>
    tM (nz q.1.1) q.1.2 (ev q.2.2) q.2.1
  exact continuous_tM4.measurable.comp ((measurable_nz.comp measurable_fst.fst).prodMk
    (measurable_fst.snd.prodMk (((measurableEmbedding_ev (n := r)).measurable.comp
      measurable_snd.snd).prodMk measurable_snd.fst)))

def rhoT (q : (ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (|q.1.1|⁻¹ * |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹)

theorem measurable_rhoT : Measurable (rhoT (r := r)) := by
  have h1 : Measurable fun q : (ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ) => |q.1.1|⁻¹ :=
    (continuous_abs.measurable.comp measurable_fst.fst).inv
  have h2 : Measurable fun q : (ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ) =>
      |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹ :=
    (continuous_abs.measurable.comp ((Continuous.measurable
      (Continuous.matrix_det Units.continuous_val)).comp measurable_snd.snd)).inv
  exact ENNReal.measurable_ofReal.comp (h1.mul h2)

theorem ae_fst_ne_zero : ∀ᵐ zy : ℝ × (Fin r → ℝ), zy.1 ≠ 0 := by
  rw [ae_iff]
  have : {a : ℝ × (Fin r → ℝ) | ¬a.1 ≠ 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
    ext ⟨a, b⟩
    simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem lintegral_haarR_tate {f : GL (Fin (r + 1)) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarR (r + 1) = ∫⁻ zy : ℝ × (Fin r → ℝ), ∫⁻ c : Fin r → ℝ, ∫⁻ h,
      ENNReal.ofReal (|zy.1|⁻¹ * |(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) *
        f (tauG zy.1 zy.2 h c) ∂haarR r := by
  have hev := measurableEmbedding_ev (n := r + 1)
  have hext : Measurable (Function.extend ev f 0) := hev.measurable_extend hf measurable_const
  rw [lintegral_haarR_eq hf, lintegral_E_tate (Q := fun X => wt X * Function.extend ev f 0 X)
    (measurable_wt.mul hext)]
  refine lintegral_congr_ae (ae_fst_ne_zero.mono fun zy hz => ?_)
  obtain ⟨z, y⟩ := zy
  simp only at hz ⊢
  have hm : Measurable fun Hc : E r × (Fin r → ℝ) => ENNReal.ofReal (|z| ^ (r * r + 2 * r)) *
      (wt (tM z y Hc.1 Hc.2) * Function.extend ev f 0 (tM z y Hc.1 Hc.2)) := by
    refine measurable_const.mul ((measurable_wt.mul hext).comp ?_)
    exact continuous_tM4.measurable.comp (measurable_const.prodMk (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd)))
  rw [lintegral_vol_prod hm, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hk : Measurable fun h : GL (Fin r) ℝ =>
      ENNReal.ofReal (|z|⁻¹ * |(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) * f (tauG z y h c) := by
    have := (measurable_rhoT.mul (hf.comp measurable_tauQ)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable fun h : GL (Fin r) ℝ => ((z, y), (c, h)))
    exact this
  rw [lintegral_haarR_eq hk]
  refine lintegral_congr fun H => ?_
  by_cases hH : (Matrix.of H).det = 0
  · have h1 : wt (tM z y H c) = 0 := by
      change ENNReal.ofReal (|(tMat z y H c).det| ^ (r + 1))⁻¹ = 0
      rw [det_tMat, hH, mul_zero, abs_zero, zero_pow (Nat.succ_ne_zero _), _root_.inv_zero,
        ENNReal.ofReal_zero]
    have h2 : Function.extend ev (fun h : GL (Fin r) ℝ =>
        ENNReal.ofReal (|z|⁻¹ * |(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) * f (tauG z y h c)) 0 H = 0 := by
      rw [Function.extend_apply']
      · rfl
      · rintro ⟨g, rfl⟩
        exact det_ev_ne_zero g hH
    simp only [h1, h2, zero_mul, mul_zero]
  · set g : GL (Fin r) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of H) hH with hg
    have hHg : H = ev g := rfl
    have hT : tM z y H c = ev (tauG z y g c) := by rw [ev_tauG, nz_of_ne hz]; rfl
    rw [hT, hev.injective.extend_apply, hHg, (measurableEmbedding_ev (n := r)).injective.extend_apply]
    have hd : (g : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 := hH
    change ENNReal.ofReal (|z| ^ (r * r + 2 * r)) *
        (ENNReal.ofReal (|(tMat (nz z) y (ev g) c).det| ^ (r + 1))⁻¹ * f (tauG z y g c)) =
      ENNReal.ofReal (|(g : Matrix (Fin r) (Fin r) ℝ).det| ^ r)⁻¹ *
        (ENNReal.ofReal (|z|⁻¹ * |(g : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) * f (tauG z y g c))
    rw [det_tMat, nz_of_ne hz, det_ev, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hz' : |z| ≠ 0 := abs_ne_zero.mpr hz
    have hd' : |(g : Matrix (Fin r) (Fin r) ℝ).det| ≠ 0 := abs_ne_zero.mpr hd
    rw [abs_mul, abs_pow, mul_pow, ← pow_mul]
    field_simp
    ring

def muTate (r : ℕ) : Measure ((ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ)) :=
  (volume : Measure (ℝ × (Fin r → ℝ))).prod ((volume : Measure (Fin r → ℝ)).prod (haarR r))

theorem lintegral_muTate {F : (ℝ × (Fin r → ℝ)) × ((Fin r → ℝ) × GL (Fin r) ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F q ∂muTate r = ∫⁻ zy, ∫⁻ c, ∫⁻ h, F (zy, (c, h)) ∂haarR r := by
  rw [muTate, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun zy => ?_
  rw [lintegral_prod (fun y => F (zy, y)) (hF.comp measurable_prodMk_left).aemeasurable]

theorem haarR_tate : haarR (r + 1) = ((muTate r).withDensity rhoT).map tauQ := by
  ext s hs
  have hpre : MeasurableSet (tauQ (r := r) ⁻¹' s) := measurable_tauQ hs
  rw [Measure.map_apply measurable_tauQ hs, withDensity_apply _ hpre, ← lintegral_indicator_one hs,
    lintegral_haarR_tate (measurable_one.indicator hs), ← lintegral_indicator hpre,
    lintegral_muTate (measurable_rhoT.indicator hpre)]
  refine lintegral_congr fun zy => lintegral_congr fun c => lintegral_congr fun h => ?_
  by_cases hmem : tauG zy.1 zy.2 h c ∈ s
  · have hq : (zy, (c, h)) ∈ tauQ (r := r) ⁻¹' s := hmem
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hq]
    simp [rhoT]
  · have hq : (zy, (c, h)) ∉ tauQ (r := r) ⁻¹' s := hmem
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hq, mul_zero]

theorem integral_haarR_tate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : GL (Fin (r + 1)) ℝ → F} (hf : AEStronglyMeasurable f (haarR (r + 1))) :
    ∫ g, f g ∂haarR (r + 1) = ∫ q, (|q.1.1|⁻¹ * |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) •
      f (tauQ q) ∂muTate r := by
  rw [haarR_tate] at hf ⊢
  rw [integral_map measurable_tauQ.aemeasurable hf, integral_withDensity_eq_integral_toReal_smul
    measurable_rhoT (ae_of_all _ fun _ => ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [rhoT, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ |q.1.1|⁻¹ *
    |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹)]

theorem integrable_haarR_tate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : GL (Fin (r + 1)) ℝ → F} (hf : Integrable f (haarR (r + 1))) :
    Integrable (fun q => (|q.1.1|⁻¹ * |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) • f (tauQ q))
      (muTate r) := by
  have hf' := hf
  rw [haarR_tate, integrable_map_measure (by rw [← haarR_tate]; exact hf.1)
    measurable_tauQ.aemeasurable, integrable_withDensity_iff_integrable_smul' measurable_rhoT
      (ae_of_all _ fun _ => ofReal_lt_top)] at hf'
  refine hf'.congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp_apply, rhoT, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ |q.1.1|⁻¹ *
    |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹)]

end Selberg.Automorphic.Arch
