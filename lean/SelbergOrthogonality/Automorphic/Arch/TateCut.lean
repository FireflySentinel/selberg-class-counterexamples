module

public import SelbergOrthogonality.Automorphic.Arch.TateMeasure

@[expose] public section

noncomputable section

open MeasureTheory Matrix

open scoped ENNReal

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

theorem tidx_ext {n : ℕ} {a b : TIdx n} (h1 : a.row = b.row) (h2 : a.col = b.col) : a = b :=
  Subtype.ext (show toLex (a.col, a.row) = toLex (b.col, b.row) by rw [h1, h2])

def offL (p : OffIdx r) : OffIdx (r + 1) :=
  ⟨TIdx.mk p.1.row.castSucc p.1.col.castSucc (Fin.castSucc_le_castSucc_iff.mpr p.1.row_le), by
    simp only [TIdx.row_mk, TIdx.col_mk]
    exact fun h => p.2 (Fin.castSucc_injective _ h)⟩

def offR (i : Fin r) : OffIdx (r + 1) :=
  ⟨TIdx.mk i.castSucc (Fin.last r) (Fin.castSucc_lt_last i).le, by
    simp only [TIdx.row_mk, TIdx.col_mk]
    exact (Fin.castSucc_lt_last i).ne⟩

theorem offE_inj : Function.Injective (Sum.elim (offL (r := r)) offR) := by
  rintro (p | i) (q | j) h
  · have h1 := congrArg (fun x : OffIdx (r + 1) => x.1.row) h
    have h2 := congrArg (fun x : OffIdx (r + 1) => x.1.col) h
    simp only [Sum.elim_inl, offL, TIdx.row_mk, TIdx.col_mk, Fin.castSucc_inj] at h1 h2
    exact congrArg Sum.inl (Subtype.ext (tidx_ext h1 h2))
  · have h2 := congrArg (fun x : OffIdx (r + 1) => x.1.col) h
    simp only [Sum.elim_inl, Sum.elim_inr, offL, offR, TIdx.col_mk] at h2
    exact absurd h2 (Fin.castSucc_lt_last _).ne
  · have h2 := congrArg (fun x : OffIdx (r + 1) => x.1.col) h
    simp only [Sum.elim_inl, Sum.elim_inr, offL, offR, TIdx.col_mk] at h2
    exact absurd h2.symm (Fin.castSucc_lt_last _).ne
  · have h1 := congrArg (fun x : OffIdx (r + 1) => x.1.row) h
    simp only [Sum.elim_inr, offR, TIdx.row_mk, Fin.castSucc_inj] at h1
    rw [h1]

theorem offE_surj (q : OffIdx (r + 1)) : ∃ x, Sum.elim (offL (r := r)) offR x = q := by
  obtain ⟨p, hp⟩ := q
  have hlt : p.row < p.col := lt_of_le_of_ne p.row_le hp
  have hr : p.row ≠ Fin.last r := (hlt.trans_le (Fin.le_last _)).ne
  rcases Fin.eq_castSucc_or_eq_last p.col with ⟨j, hj⟩ | hj
  · have hle : p.row.castPred hr ≤ j := by
      rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred, ← hj]
      exact p.row_le
    have hne : p.row.castPred hr ≠ j := fun h => hp (by rw [hj, ← h, Fin.castSucc_castPred])
    refine ⟨Sum.inl ⟨TIdx.mk (p.row.castPred hr) j hle, hne⟩, Subtype.ext (tidx_ext ?_ ?_)⟩
    · simp [offL]
    · simp [offL, hj]
  · refine ⟨Sum.inr (p.row.castPred hr), Subtype.ext (tidx_ext ?_ ?_)⟩
    · simp [offR]
    · simp [offR, hj]

def offE (r : ℕ) : OffIdx r ⊕ Fin r ≃ OffIdx (r + 1) :=
  Equiv.ofBijective (Sum.elim offL offR) ⟨offE_inj, offE_surj⟩

def joinE (r : ℕ) : (OffIdx r → ℝ) × (Fin r → ℝ) ≃ᵐ (OffIdx (r + 1) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : OffIdx r ⊕ Fin r => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (offE r))

theorem measurePreserving_joinE : MeasurePreserving (joinE r) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : OffIdx r ⊕ Fin r => ℝ).symm
      volume volume := volume_measurePreserving_sumPiEquivProdPi_symm _
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (offE r)) volume volume :=
    measurePreserving_piCongrLeft (fun _ => volume) (offE r)
  exact h2.comp h1

theorem joinE_offL (x : (OffIdx r → ℝ) × (Fin r → ℝ)) (p : OffIdx r) :
    joinE r x (offL p) = x.1 p := by
  change Equiv.piCongrLeft (fun _ => ℝ) (offE r)
    ((Equiv.sumPiEquivProdPi fun _ : OffIdx r ⊕ Fin r => ℝ).symm x) (offE r (Sum.inl p)) = x.1 p
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem joinE_offR (x : (OffIdx r → ℝ) × (Fin r → ℝ)) (i : Fin r) :
    joinE r x (offR i) = x.2 i := by
  change Equiv.piCongrLeft (fun _ => ℝ) (offE r)
    ((Equiv.sumPiEquivProdPi fun _ : OffIdx r ⊕ Fin r => ℝ).symm x) (offE r (Sum.inr i)) = x.2 i
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem nMatU_join_cc (x : (OffIdx r → ℝ) × (Fin r → ℝ)) (i j : Fin r) :
    nMatU (joinE r x) i.castSucc j.castSucc = nMatU x.1 i j := by
  unfold nMatU
  by_cases h : i < j
  · have h' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    simp only [h, h', ↓reduceDIte]
    exact joinE_offL x ⟨TIdx.mk i j h.le, h.ne⟩
  · have h' : ¬ i.castSucc < j.castSucc := fun hh => h (Fin.castSucc_lt_castSucc_iff.mp hh)
    simp only [h, h', ↓reduceDIte, Fin.castSucc_inj]

theorem nMatU_join_cl (x : (OffIdx r → ℝ) × (Fin r → ℝ)) (i : Fin r) :
    nMatU (joinE r x) i.castSucc (Fin.last r) = x.2 i := by
  unfold nMatU
  simp only [Fin.castSucc_lt_last, ↓reduceDIte]
  exact joinE_offR x i

theorem nMatU_last (u : OffIdx (r + 1) → ℝ) (k : Fin (r + 1)) :
    nMatU u (Fin.last r) k = if k = Fin.last r then 1 else 0 := by
  unfold nMatU
  have h1 : ¬ Fin.last r < k := not_lt.mpr (Fin.le_last k)
  simp only [h1, ↓reduceDIte]
  by_cases hk : k = Fin.last r
  · simp [hk]
  · simp [hk, Ne.symm hk]

theorem val_nU {m : ℕ} (u : OffIdx m → ℝ) :
    ((nU u : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = nMatU u := rfl

theorem val_tauG (z : ℝ) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    ((tauG z y h c : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      tMat (nz z) y (ev h) c := rfl

theorem nU_join_mul_tauG (x : (OffIdx r → ℝ) × (Fin r → ℝ)) (z : ℝ) (y : Fin r → ℝ)
    (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    nU (joinE r x) * tauG z y h c = tauG z y (nU x.1 * h) (x.2 + nMatU x.1 *ᵥ c) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, val_tauG, val_tauG, val_nU, mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    simp only [nMatU_last, Fin.castSucc_ne_last, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      one_mul, zero_add]
    induction j using Fin.lastCases with
    | last => rw [tMat_ll, tMat_ll]
    | cast b => rw [tMat_lc, tMat_lc]
  | cast a =>
    have e3 : (nMatU x.1 *ᵥ c) a = ∑ k, nMatU x.1 a k * c k := rfl
    induction j using Fin.lastCases with
    | last =>
      simp only [nMatU_join_cc, nMatU_join_cl, tMat_cl, tMat_ll, Pi.add_apply, e3]
      have e : ∀ k, nMatU x.1 a k * (nz z * c k) = nz z * (nMatU x.1 a k * c k) := fun k => by
        ring
      simp only [e, ← Finset.mul_sum]
      ring
    | cast b =>
      have e2 : ev (nU x.1 * h) a b = ∑ k, nMatU x.1 a k * ev h k b := rfl
      simp only [nMatU_join_cc, nMatU_join_cl, tMat_cc, tMat_lc, Pi.add_apply, e2, e3]
      have e : ∀ k, nMatU x.1 a k * (nz z * (ev h k b + c k * y b)) =
          nz z * (nMatU x.1 a k * ev h k b) + nz z * y b * (nMatU x.1 a k * c k) := fun k => by
        ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

theorem nMatU_zero {m : ℕ} : nMatU (0 : OffIdx m → ℝ) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  unfold nMatU
  by_cases h : i < j
  · simp [h, h.ne]
  · by_cases h' : i = j
    · subst h'
      simp
    · simp [h, h', one_apply_ne h']

theorem nU_zero {m : ℕ} : nU (0 : OffIdx m → ℝ) = 1 := Units.ext nMatU_zero

theorem tauG_eq_nU_mul (z : ℝ) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    tauG z y h c = nU (joinE r (0, c)) * tauG z y h 0 := by
  rw [nU_join_mul_tauG, nU_zero, one_mul, mulVec_zero, add_zero]

def tCz (g : GL (Fin (r + 1)) ℝ) : ℝ :=
  (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) (Fin.last r)

def tCc (g : GL (Fin (r + 1)) ℝ) (i : Fin r) : ℝ :=
  (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i.castSucc (Fin.last r) / tCz g

def tCy (g : GL (Fin (r + 1)) ℝ) (j : Fin r) : ℝ :=
  (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j.castSucc / tCz g

def tCH (g : GL (Fin (r + 1)) ℝ) : E r := fun i j =>
  (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i.castSucc j.castSucc / tCz g - tCc g i * tCy g j

section TC

variable {z : ℝ} {y : Fin r → ℝ} {h : GL (Fin r) ℝ} {c : Fin r → ℝ}

theorem tCz_tauG (hz : z ≠ 0) : tCz (tauG z y h c) = z := by
  rw [tCz, val_tauG, tMat_ll, nz_of_ne hz]

theorem tCc_tauG (hz : z ≠ 0) : tCc (tauG z y h c) = c := by
  funext i
  rw [tCc, tCz_tauG hz, val_tauG, tMat_cl, nz_of_ne hz]
  field_simp

theorem tCy_tauG (hz : z ≠ 0) : tCy (tauG z y h c) = y := by
  funext j
  rw [tCy, tCz_tauG hz, val_tauG, tMat_lc, nz_of_ne hz]
  field_simp

theorem tCH_tauG (hz : z ≠ 0) : tCH (tauG z y h c) = ev h := by
  funext i j
  rw [tCH, tCc_tauG hz, tCy_tauG hz, tCz_tauG hz, val_tauG, tMat_cc, nz_of_ne hz]
  field_simp
  ring

end TC

theorem exists_tauG {g : GL (Fin (r + 1)) ℝ} (hg : tCz g ≠ 0) :
    ∃ h : GL (Fin r) ℝ, g = tauG (tCz g) (tCy g) h (tCc g) := by
  have hM : (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      tMat (tCz g) (tCy g) (tCH g) (tCc g) := by
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [tMat_ll]; rfl
      | cast b =>
        rw [tMat_lc, tCy]
        field_simp
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        rw [tMat_cl, tCc]
        field_simp
      | cast b =>
        rw [tMat_cc, tCH]
        field_simp
        ring_nf
  have hdg : (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hd : (Matrix.of (tCH g)).det ≠ 0 := by
    intro h0
    apply hdg
    rw [hM, det_tMat, h0, mul_zero]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of (tCH g)) hd, Units.ext ?_⟩
  rw [val_tauG, nz_of_ne hg]
  exact hM

theorem continuous_entry (i j : Fin (r + 1)) :
    Continuous fun g : GL (Fin (r + 1)) ℝ => (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) i j :=
  Continuous.matrix_elem Units.continuous_val i j

theorem measurable_tCz : Measurable (tCz (r := r)) := (continuous_entry _ _).measurable

theorem measurable_tCc : Measurable (tCc (r := r)) :=
  measurable_pi_iff.mpr fun i =>
    (continuous_entry i.castSucc (Fin.last r)).measurable.div measurable_tCz

theorem measurable_tCy : Measurable (tCy (r := r)) :=
  measurable_pi_iff.mpr fun j =>
    (continuous_entry (Fin.last r) j.castSucc).measurable.div measurable_tCz

theorem measurable_tCH : Measurable (tCH (r := r)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    ((continuous_entry _ _).measurable.div measurable_tCz).sub
      ((measurable_pi_apply i).comp measurable_tCc |>.mul ((measurable_pi_apply j).comp measurable_tCy))

theorem tCz_nU_mul (u : OffIdx (r + 1) → ℝ) (g : GL (Fin (r + 1)) ℝ) : tCz (nU u * g) = tCz g := by
  rw [tCz, tCz, Units.val_mul, val_nU, mul_apply]
  simp only [nMatU_last, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem iwCoord_nU_mul {m : ℕ} (u : OffIdx m → ℝ) (g : GL (Fin m) ℝ) :
    (iwCoord (nU u * g)).2 = tR (iwCoord g).2 u := by
  conv_lhs => rw [← iwPsi_iwCoord g]
  rw [show nU u * iwPsi m (iwCoord g) = iwPsi m ((iwCoord g).1, tR (iwCoord g).2 u) from
    (mul_assoc _ _ _).symm.trans (by rw [nU_mul_nU]; rfl), iwCoord_iwPsi]

def tCut (χ₁ : (Fin r → ℝ) → ℝ) (χ₂ : (OffIdx r → ℝ) → ℝ) (g : GL (Fin (r + 1)) ℝ) : ℝ :=
  if tCz g = 0 then χ₂ ((joinE r).symm (iwCoord g).2).1 * χ₁ ((joinE r).symm (iwCoord g).2).2
  else χ₁ (tCc g) * Function.extend ev (fun h : GL (Fin r) ℝ => χ₂ (iwCoord h).2) 0 (tCH g)

variable {χ₁ : (Fin r → ℝ) → ℝ} {χ₂ : (OffIdx r → ℝ) → ℝ}

theorem measurable_tCut (h₁ : Measurable χ₁) (h₂ : Measurable χ₂) :
    Measurable (tCut χ₁ χ₂) := by
  have hj : Measurable fun g : GL (Fin (r + 1)) ℝ => (joinE r).symm (iwCoord g).2 :=
    (joinE r).symm.measurable.comp measurable_iwCoord.snd
  refine Measurable.ite (measurable_tCz (measurableSet_singleton 0))
    ((h₂.comp hj.fst).mul (h₁.comp hj.snd)) ((h₁.comp measurable_tCc).mul ?_)
  exact ((measurableEmbedding_ev (n := r)).measurable_extend (h₂.comp measurable_iwCoord.snd)
    measurable_const).comp measurable_tCH

theorem tCut_nonneg (h₁ : ∀ c, 0 ≤ χ₁ c) (h₂ : ∀ u, 0 ≤ χ₂ u) (g : GL (Fin (r + 1)) ℝ) :
    0 ≤ tCut χ₁ χ₂ g := by
  unfold tCut
  split_ifs
  · exact mul_nonneg (h₂ _) (h₁ _)
  · refine mul_nonneg (h₁ _) ?_
    by_cases hr : ∃ h : GL (Fin r) ℝ, ev h = tCH g
    · obtain ⟨h, hh⟩ := hr
      rw [← hh, (measurableEmbedding_ev (n := r)).injective.extend_apply]
      exact h₂ _
    · rw [Function.extend_apply' _ _ _ hr]
      exact le_rfl

theorem tCut_tauG {z : ℝ} (hz : z ≠ 0) (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    tCut χ₁ χ₂ (tauG z y h c) = χ₁ c * χ₂ (iwCoord h).2 := by
  simp only [tCut, tCz_tauG hz, hz, ↓reduceIte, tCc_tauG hz, tCH_tauG hz]
  rw [(measurableEmbedding_ev (n := r)).injective.extend_apply]

def shearE (v : (OffIdx r → ℝ) → (Fin r → ℝ)) (hv : Measurable v) :
    ((OffIdx r → ℝ) × (Fin r → ℝ)) ≃ᵐ ((OffIdx r → ℝ) × (Fin r → ℝ)) where
  toFun x := (x.1, x.2 + v x.1)
  invFun x := (x.1, x.2 - v x.1)
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hv.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hv.comp measurable_fst))

theorem measurePreserving_shearE (v : (OffIdx r → ℝ) → (Fin r → ℝ)) (hv : Measurable v) :
    MeasurePreserving (shearE v hv) volume volume := by
  have := (MeasurePreserving.id (volume : Measure (OffIdx r → ℝ))).skew_product
    (g := fun a b => b + v a) (measurable_snd.add (hv.comp measurable_fst))
    (ae_of_all _ fun a => map_add_right_eq_self volume (v a))
  exact this

theorem integral_tCut_tauG (h₁ : ∫ c, χ₁ c = 1) (h₂ : ∫ u, χ₂ u = 1) {z : ℝ} (hz : z ≠ 0)
    (y : Fin r → ℝ) (h : GL (Fin r) ℝ) (c : Fin r → ℝ) :
    ∫ u, tCut χ₁ χ₂ (nU u * tauG z y h c) = 1 := by
  rw [← (measurePreserving_joinE (r := r)).integral_comp']
  have e : ∀ x : (OffIdx r → ℝ) × (Fin r → ℝ), tCut χ₁ χ₂ (nU (joinE r x) * tauG z y h c) =
      χ₁ (x.2 + ((nU x.1 : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *ᵥ c) *
        χ₂ (iwCoord (nU x.1 * h)).2 := fun x => by
    rw [nU_join_mul_tauG, tCut_tauG hz]
    rfl
  simp only [e]
  have hv : Measurable fun u : OffIdx r → ℝ => ((nU u : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *ᵥ c :=
    ((Units.continuous_val.comp continuous_nU).matrix_mulVec continuous_const).measurable
  have key : ∫ x : (OffIdx r → ℝ) × (Fin r → ℝ),
      χ₁ (x.2 + ((nU x.1 : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *ᵥ c) *
        χ₂ (iwCoord (nU x.1 * h)).2 =
      ∫ x : (OffIdx r → ℝ) × (Fin r → ℝ), χ₁ x.2 * χ₂ (iwCoord (nU x.1 * h)).2 :=
    (measurePreserving_shearE _ hv).integral_comp' (fun x => χ₁ x.2 * χ₂ (iwCoord (nU x.1 * h)).2)
  rw [key]
  simp only [mul_comm (χ₁ _)]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u => χ₂ (iwCoord (nU u * h)).2) χ₁, h₁,
    mul_one]
  simp only [iwCoord_nU_mul]
  rw [integral_tR _ χ₂, h₂]

theorem integral_tCut (h₁ : ∫ c, χ₁ c = 1) (h₂ : ∫ u, χ₂ u = 1) (g : GL (Fin (r + 1)) ℝ) :
    ∫ u, tCut χ₁ χ₂ (nU u * g) = 1 := by
  by_cases hg : tCz g = 0
  · have e : ∀ u, tCut χ₁ χ₂ (nU u * g) =
        (fun w => χ₂ ((joinE r).symm w).1 * χ₁ ((joinE r).symm w).2) (tR (iwCoord g).2 u) :=
      fun u => by simp only [tCut, tCz_nU_mul, hg, ↓reduceIte, iwCoord_nU_mul]
    simp only [e]
    rw [integral_tR _ (fun w => χ₂ ((joinE r).symm w).1 * χ₁ ((joinE r).symm w).2),
      ← (measurePreserving_joinE (r := r)).integral_comp']
    simp only [MeasurableEquiv.symm_apply_apply]
    rw [Measure.volume_eq_prod, integral_prod_mul χ₂ χ₁, h₁, h₂, one_mul]
  · obtain ⟨h, hh⟩ := exists_tauG hg
    rw [hh]
    exact integral_tCut_tauG h₁ h₂ hg _ h _

theorem integrable_cutoff {m : ℕ} {H : GL (Fin m) ℝ → ℂ} {φ : GL (Fin m) ℝ → ℝ}
    (hHc : Continuous H) (hH : ∀ u g : GL (Fin m) ℝ, UnipU u → H (u * g) = H g)
    (hφm : Measurable φ) (hφ0 : ∀ g, 0 ≤ φ g)
    (hφ : ∀ p, ∫ u : OffIdx m → ℝ, φ (nU u * iwPt p) = 1)
    (hint : Integrable (fun p => Real.exp (-rhoB p.1) • H (iwPt p)) (iwMeas m)) :
    Integrable (fun g => (φ g : ℂ) * H g) (haarR m) := by
  have hm : Measurable fun g => (φ g : ℂ) * H g :=
    (Complex.measurable_ofReal.comp hφm).mul hHc.measurable
  rw [haarR_eq_iw, integrable_smul_measure iwC_coe_ne_zero ENNReal.coe_ne_top,
    integrable_map_measure hm.aestronglyMeasurable continuous_iwPsi.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' measurable_iwDens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), iwMeasN]
  have hmeas : Measurable fun q : ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ) =>
      (iwDens q).toReal • ((fun g => (φ g : ℂ) * H g) ∘ iwPsi m) q :=
    measurable_iwDens.ennreal_toReal.smul (hm.comp continuous_iwPsi.measurable)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun p => ?_, ?_⟩
  · have hi : Integrable fun u => φ (nU u * iwPt p) :=
      Integrable.of_integral_ne_zero (by rw [hφ p]; exact one_ne_zero)
    have hi' : Integrable fun u => ((φ (nU u * iwPt p) : ℝ) : ℂ) := hi.ofReal
    have := (hi'.mul_const (H (iwPt p))).const_mul
      ((Real.exp (-rhoB p.1) : ℝ) : ℂ)
    refine this.congr (ae_of_all _ fun u => ?_)
    simp only [Function.comp_apply, iwDens, iwPsi, hH _ _ (unipU_nU u),
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]
  · refine hint.norm.congr (ae_of_all _ fun p => ?_)
    have e : ∀ u, ‖(iwDens (p, u)).toReal • ((fun g => (φ g : ℂ) * H g) ∘ iwPsi m) (p, u)‖ =
        Real.exp (-rhoB p.1) * ‖H (iwPt p)‖ * φ (nU u * iwPt p) := fun u => by
      simp only [Function.comp_apply, iwDens, iwPsi, hH _ _ (unipU_nU u),
        ENNReal.toReal_ofReal (Real.exp_pos _).le, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hφ0 _)]
      ring
    simp only [e]
    rw [integral_const_mul, hφ p, mul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

def cube (ι : Type*) [Fintype ι] (x : ι → ℝ) : ℝ := (Set.Icc (0 : ι → ℝ) 1).indicator 1 x

theorem measurable_cube (ι : Type*) [Fintype ι] : Measurable (cube ι) :=
  measurable_one.indicator measurableSet_Icc

theorem cube_nonneg (ι : Type*) [Fintype ι] (x : ι → ℝ) : 0 ≤ cube ι x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem integral_cube (ι : Type*) [Fintype ι] : ∫ x, cube ι x = 1 := by
  rw [show (fun x => cube ι x) = (Set.Icc (0 : ι → ℝ) 1).indicator 1 from rfl,
    integral_indicator_one measurableSet_Icc, measureReal_def, Real.volume_Icc_pi]
  simp

theorem integral_ofReal_cube (ι : Type*) [Fintype ι] : ∫ x, ((cube ι x : ℝ) : ℂ) = 1 := by
  rw [integral_complex_ofReal, integral_cube, Complex.ofReal_one]

theorem integrable_of_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → ℂ} {g : β → ℂ}
    (h : Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν)) (hf : ∫ x, f x ∂μ ≠ 0) :
    Integrable g ν := by
  by_contra hg
  apply hf
  refine integral_eq_zero_of_ae (h.prod_right_ae.mono fun x hx => show f x = 0 from ?_)
  by_contra hx0
  exact hg ((hx.const_mul (f x)⁻¹).congr (ae_of_all _ fun y => inv_mul_cancel_left₀ hx0 (g y)))

theorem det_ne_zero_GL {n : ℕ} (g : GL (Fin n) ℝ) : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

theorem iwInt_tate {F : GL (Fin (r + 1)) ℝ → ℂ} (hFc : Continuous F)
    (hF : ∀ u g : GL (Fin (r + 1)) ℝ, UnipU u → F (u * g) = F g) (s : ℂ)
    (hint : Integrable (fun p => F (iwPt p) *
      Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))) (iwMeas (r + 1))) :
    ((iwC (haarB (r + 1)) : ℝ) : ℂ) * iwInt (r + 1) F s =
      ((iwC (haarB r) : ℝ) : ℂ) * ∫ zy : ℝ × (Fin r → ℝ),
        ((|zy.1|⁻¹ : ℝ) : ℂ) * Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |zy.1| : ℝ)) *
          iwInt r (fun h => F (tauG zy.1 zy.2 h 0)) (s - 1) := by
  have hκ : ∀ p, ∫ u : OffIdx (r + 1) → ℝ,
      ((tCut (cube (Fin r)) (cube (OffIdx r)) (nU u * iwPt p) : ℝ) : ℂ) = 1 := fun p => by
    rw [integral_complex_ofReal, integral_tCut (integral_cube _) (integral_cube _),
      Complex.ofReal_one]
  have hGc : Continuous fun g : GL (Fin (r + 1)) ℝ =>
      F g * Complex.exp (s * Real.log |((g : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|) :=
    hFc.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Continuous.matrix_det Units.continuous_val).abs.log fun g =>
        abs_ne_zero.mpr (det_ne_zero_GL g)))))
  have hGinv : ∀ u g : GL (Fin (r + 1)) ℝ, UnipU u →
      F (u * g) * Complex.exp (s * Real.log |((u * g : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|) =
        F g * Complex.exp (s * Real.log |((g : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|) :=
    fun u g hu => by rw [hF u g hu, Units.val_mul, det_mul, det_eq_one_of_unipU hu, one_mul]
  have hGint : Integrable (fun p => Real.exp (-rhoB p.1) • (F (iwPt p) *
      Complex.exp (s * Real.log |((iwPt p : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|)))
      (iwMeas (r + 1)) := by
    refine hint.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [Complex.real_smul, abs_det_iwPt, Real.log_exp, Complex.ofReal_exp, sub_eq_add_neg,
      Complex.exp_add, Complex.ofReal_neg]
    ring
  have hI := integrable_cutoff hGc hGinv (measurable_tCut (measurable_cube _) (measurable_cube _))
    (tCut_nonneg (cube_nonneg _) (cube_nonneg _))
    (fun p => integral_tCut (integral_cube _) (integral_cube _) (iwPt p)) hGint
  rw [← integral_cutoff_iwInt (φ := fun g => ((tCut (cube (Fin r)) (cube (OffIdx r)) g : ℝ) : ℂ))
    s hF hκ hI, integral_haarR_tate hI.1]
  have hI2 : Integrable (fun q => (|q.1.1|⁻¹ * |(q.2.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) •
      (((tCut (cube (Fin r)) (cube (OffIdx r)) (tauQ q) : ℝ) : ℂ) * (F (tauQ q) *
        Complex.exp (s * Real.log |((tauQ q : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|))))
      ((volume : Measure (ℝ × (Fin r → ℝ))).prod
        ((volume : Measure (Fin r → ℝ)).prod (haarR r))) := integrable_haarR_tate hI
  rw [muTate, integral_prod _ hI2, ← integral_const_mul]
  refine integral_congr_ae ((hI2.prod_right_ae.and ae_fst_ne_zero).mono fun zy hzy => ?_)
  obtain ⟨hsl, hz⟩ := hzy
  obtain ⟨z, y⟩ := zy
  dsimp only at hsl hz ⊢
  have hFh : ∀ u g : GL (Fin r) ℝ, UnipU u →
      F (tauG z y (u * g) 0) = F (tauG z y g 0) := fun u g hu => by
    have hu' : u = nU (offC (u : Matrix (Fin r) (Fin r) ℝ)) :=
      Units.ext (nMatU_offC hu.2 fun i j h => hu.1 h).symm
    rw [hu', show tauG z y (nU (offC (u : Matrix (Fin r) (Fin r) ℝ)) * g) 0 =
      nU (joinE r (offC (u : Matrix (Fin r) (Fin r) ℝ), 0)) * tauG z y g 0 by
        rw [nU_join_mul_tauG, mulVec_zero, add_zero], hF _ _ (unipU_nU _)]
  have hpt : ∀ ch : (Fin r → ℝ) × GL (Fin r) ℝ,
      (|z|⁻¹ * |(ch.2 : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) •
        (((tCut (cube (Fin r)) (cube (OffIdx r)) (tauQ ((z, y), ch)) : ℝ) : ℂ) *
          (F (tauQ ((z, y), ch)) * Complex.exp (s * Real.log
            |((tauQ ((z, y), ch) : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|))) =
      ((cube (Fin r) ch.1 : ℝ) : ℂ) * (((|z|⁻¹ : ℝ) : ℂ) *
        Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) *
          (nCut (fun u => ((cube (OffIdx r) u : ℝ) : ℂ)) ch.2 * (F (tauG z y ch.2 0) *
            Complex.exp ((s - 1) * Real.log |((ch.2 : GL (Fin r) ℝ) : Mat r).det|)))) := by
    rintro ⟨c, h⟩
    have hd := det_ne_zero_GL h
    have hFτ : F (tauG z y h c) = F (tauG z y h 0) := by
      rw [tauG_eq_nU_mul z y h c, hF _ _ (unipU_nU _)]
    have hlog : Real.log |((tauG z y h c : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det| =
        ((r + 1 : ℕ) : ℝ) * Real.log |z| + Real.log |(h : Matrix (Fin r) (Fin r) ℝ).det| := by
      rw [val_tauG, det_tMat, nz_of_ne hz, det_ev, abs_mul, abs_pow,
        Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hz)) (abs_ne_zero.mpr hd), Real.log_pow]
    have hexp : ((|(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹ : ℝ) : ℂ) *
        Complex.exp (s * Real.log |(h : Matrix (Fin r) (Fin r) ℝ).det|) =
          Complex.exp ((s - 1) * Real.log |(h : Matrix (Fin r) (Fin r) ℝ).det|) := by
      rw [sub_mul, one_mul, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (abs_pos.mpr hd),
        div_eq_inv_mul, Complex.ofReal_inv]
    show (|z|⁻¹ * |(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) •
        (((tCut (cube (Fin r)) (cube (OffIdx r)) (tauG z y h c) : ℝ) : ℂ) *
          (F (tauG z y h c) * Complex.exp (s * Real.log
            |((tauG z y h c : GL (Fin (r + 1)) ℝ) : Mat (r + 1)).det|))) =
      ((cube (Fin r) c : ℝ) : ℂ) * (((|z|⁻¹ : ℝ) : ℂ) *
        Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) *
          (((cube (OffIdx r) (iwCoord h).2 : ℝ) : ℂ) * (F (tauG z y h 0) *
            Complex.exp ((s - 1) * Real.log |(h : Matrix (Fin r) (Fin r) ℝ).det|))))
    rw [tCut_tauG hz, hFτ, hlog, ← hexp, Complex.real_smul]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt)]
  have hsl' := hsl.congr (ae_of_all _ hpt)
  rw [integral_prod_mul (fun c => ((cube (Fin r) c : ℝ) : ℂ)) (fun h : GL (Fin r) ℝ =>
      ((|z|⁻¹ : ℝ) : ℂ) * Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) *
        (nCut (fun u => ((cube (OffIdx r) u : ℝ) : ℂ)) h * (F (tauG z y h 0) *
          Complex.exp ((s - 1) * Real.log |((h : GL (Fin r) ℝ) : Mat r).det|)))),
    integral_ofReal_cube, one_mul, integral_const_mul]
  have hK := integrable_of_prod_mul (f := fun c => ((cube (Fin r) c : ℝ) : ℂ))
    (g := fun h : GL (Fin r) ℝ =>
      ((|z|⁻¹ : ℝ) : ℂ) * Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) *
        (nCut (fun u => ((cube (OffIdx r) u : ℝ) : ℂ)) h * (F (tauG z y h 0) *
          Complex.exp ((s - 1) * Real.log |((h : GL (Fin r) ℝ) : Mat r).det|)))) hsl'
    (by rw [integral_ofReal_cube]; exact one_ne_zero)
  have hA : ((|z|⁻¹ : ℝ) : ℂ) * Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (abs_ne_zero.mpr hz)))
      (Complex.exp_ne_zero _)
  have hK' := (hK.const_mul (((|z|⁻¹ : ℝ) : ℂ) *
    Complex.exp (s * (((r + 1 : ℕ) : ℝ) * Real.log |z| : ℝ)))⁻¹).congr
      (ae_of_all _ fun h => inv_mul_cancel_left₀ hA _)
  rw [integral_cutoff_nCut_iwInt (s - 1) hFh (integral_ofReal_cube _) hK']
  ring

theorem lintegral_cutoffE {m : ℕ} {H ψ : GL (Fin m) ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hHm : Measurable H) (hH : ∀ u g : GL (Fin m) ℝ, UnipU u → H (u * g) = H g)
    (hψm : Measurable ψ) (hψ : ∀ p, ∫⁻ u : OffIdx m → ℝ, ψ (nU u * iwPt p) = c) :
    ∫⁻ g, ψ g * H g ∂haarR m =
      c * ((iwC (haarB m) : ℝ≥0∞) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) ∂iwMeas m) := by
  have hm : Measurable fun g => ψ g * H g := hψm.mul hHm
  have hm' : Measurable fun a => ψ (iwPsi m a) * H (iwPsi m a) :=
    hm.comp continuous_iwPsi.measurable
  have hX : Measurable fun p : (Fin m → ℝ) × Ksub m =>
      ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((continuous_rhoB m).measurable.comp measurable_fst).neg)).mul
      (hHm.comp (continuous_iwPt m).measurable)
  rw [haarR_eq_iw, lintegral_smul_measure, lintegral_map hm continuous_iwPsi.measurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_iwDens hm', iwMeasN,
    lintegral_prod _ (measurable_iwDens.mul hm').aemeasurable, smul_eq_mul]
  have hin : ∀ p : (Fin m → ℝ) × Ksub m, ∫⁻ u, ((iwDens * fun a => ψ (iwPsi m a) * H (iwPsi m a) :
      ((Fin m → ℝ) × Ksub m) × (OffIdx m → ℝ) → ℝ≥0∞)) (p, u) =
        ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) * c := fun p => by
    have hH' : ∀ u g, H (nU u * g) = H g := fun u g => hH _ _ (unipU_nU u)
    have hψ' : Measurable fun u => ψ (nU u * iwPt p) :=
      hψm.comp (continuous_nU.mul continuous_const).measurable
    simp only [Pi.mul_apply, iwDens, iwPsi, hH']
    rw [lintegral_const_mul _ (hψ'.mul_const _), lintegral_mul_const _ hψ', hψ p]
    ring
  rw [lintegral_congr hin, lintegral_mul_const _ hX]
  ring

theorem lintegral_cutoff {m : ℕ} {H : GL (Fin m) ℝ → ℝ≥0∞} {φ : GL (Fin m) ℝ → ℝ}
    (hHm : Measurable H) (hH : ∀ u g : GL (Fin m) ℝ, UnipU u → H (u * g) = H g)
    (hφm : Measurable φ) (hφ0 : ∀ g, 0 ≤ φ g)
    (hφ : ∀ p, ∫ u : OffIdx m → ℝ, φ (nU u * iwPt p) = 1) :
    ∫⁻ g, ENNReal.ofReal (φ g) * H g ∂haarR m =
      (iwC (haarB m) : ℝ≥0∞) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) ∂iwMeas m := by
  have hi : ∀ p, Integrable fun u => φ (nU u * iwPt p) := fun p =>
    Integrable.of_integral_ne_zero (by rw [hφ p]; exact one_ne_zero)
  rw [lintegral_cutoffE (c := 1) (ψ := fun g => ENNReal.ofReal (φ g)) hHm hH
    (ENNReal.measurable_ofReal.comp hφm) fun p => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi p) (ae_of_all _ fun u => hφ0 _), hφ p,
      ENNReal.ofReal_one], one_mul]

theorem lintegral_ofReal_cube (ι : Type*) [Fintype ι] :
    ∫⁻ x, ENNReal.ofReal (cube ι x) = 1 := by
  have hi : Integrable (cube ι) :=
    Integrable.of_integral_ne_zero (by rw [integral_cube]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (cube_nonneg ι)), integral_cube,
    ENNReal.ofReal_one]

theorem lintegral_iwMeas_tate {H : GL (Fin (r + 1)) ℝ → ℝ≥0∞} (hHm : Measurable H)
    (hH : ∀ u g : GL (Fin (r + 1)) ℝ, UnipU u → H (u * g) = H g) :
    (iwC (haarB (r + 1)) : ℝ≥0∞) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) * H (iwPt p) ∂iwMeas (r + 1) =
      (iwC (haarB r) : ℝ≥0∞) * ∫⁻ zy : ℝ × (Fin r → ℝ), ENNReal.ofReal (|zy.1|⁻¹) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (-rhoB p.1)) *
          (ENNReal.ofReal (|((iwPt p : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) *
            H (tauG zy.1 zy.2 (iwPt p) 0)) ∂iwMeas r := by
  have hκm := measurable_tCut (measurable_cube (Fin r)) (measurable_cube (OffIdx r))
  rw [← lintegral_cutoff hHm hH hκm (tCut_nonneg (cube_nonneg _) (cube_nonneg _))
    (fun p => integral_tCut (integral_cube _) (integral_cube _) (iwPt p)),
    lintegral_haarR_tate (f := fun g => ENNReal.ofReal (tCut (cube (Fin r)) (cube (OffIdx r)) g) * H g)
      ((ENNReal.measurable_ofReal.comp hκm).mul hHm),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr_ae (ae_fst_ne_zero.mono fun zy hz => ?_)
  obtain ⟨z, y⟩ := zy
  dsimp only at hz ⊢
  set H' : GL (Fin r) ℝ → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (|(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) * H (tauG z y h 0) with hH'
  have hτm : Measurable fun h : GL (Fin r) ℝ => tauG z y h 0 := by
    have := measurable_tauQ.comp ((measurable_prodMk_left (x := ((z, y) : ℝ × (Fin r → ℝ)))).comp
      (measurable_prodMk_left (x := (0 : Fin r → ℝ)) (β := GL (Fin r) ℝ)))
    exact this
  have hH'm : Measurable H' :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.comp (Continuous.matrix_det
      Units.continuous_val)).measurable.inv).mul (hHm.comp hτm)
  have hH'u : ∀ u g : GL (Fin r) ℝ, UnipU u → H' (u * g) = H' g := fun u g hu => by
    have hu' : u = nU (offC (u : Matrix (Fin r) (Fin r) ℝ)) :=
      Units.ext (nMatU_offC hu.2 fun i j h => hu.1 h).symm
    have hτ : tauG z y (u * g) 0 = nU (joinE r (offC (u : Matrix (Fin r) (Fin r) ℝ), 0)) *
        tauG z y g 0 := by
      conv_lhs => rw [hu']
      rw [nU_join_mul_tauG, mulVec_zero, add_zero]
    simp only [hH', hτ, hH _ _ (unipU_nU _), Units.val_mul, det_mul, det_eq_one_of_unipU hu,
      one_mul]
  have hpt : ∀ c (h : GL (Fin r) ℝ),
      ENNReal.ofReal (|z|⁻¹ * |(h : Matrix (Fin r) (Fin r) ℝ).det|⁻¹) *
        (ENNReal.ofReal (tCut (cube (Fin r)) (cube (OffIdx r)) (tauG z y h c)) *
          H (tauG z y h c)) =
      ENNReal.ofReal (|z|⁻¹) * ENNReal.ofReal (cube (Fin r) c) *
        (ENNReal.ofReal (cube (OffIdx r) (iwCoord h).2) * H' h) := fun c h => by
    rw [tCut_tauG hz, tauG_eq_nU_mul z y h c, hH _ _ (unipU_nU _),
      ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
      ENNReal.ofReal_mul (cube_nonneg _ _)]
    simp only [hH']
    ring
  simp only [hpt]
  have hcm : Measurable fun h : GL (Fin r) ℝ => ENNReal.ofReal (cube (OffIdx r) (iwCoord h).2) :=
    ENNReal.measurable_ofReal.comp ((measurable_cube _).comp measurable_iwCoord.snd)
  rw [lintegral_congr fun c => lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    lintegral_mul_const (f := fun c => ENNReal.ofReal |z|⁻¹ * ENNReal.ofReal (cube (Fin r) c)) _
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_cube (Fin r)))),
    lintegral_const_mul (f := fun c => ENNReal.ofReal (cube (Fin r) c)) _
      (ENNReal.measurable_ofReal.comp (measurable_cube (Fin r))), lintegral_ofReal_cube, mul_one,
    lintegral_cutoff (φ := fun h : GL (Fin r) ℝ => cube (OffIdx r) (iwCoord h).2) hH'm hH'u
      ((measurable_cube _).comp measurable_iwCoord.snd) (fun h => cube_nonneg _ _)
      (fun p => by
        simp only [show ∀ u, nU u * iwPt p = iwPsi r (p, u) from fun u => rfl, iwCoord_iwPsi]
        exact integral_cube _)]
  ring

end Selberg.Automorphic.Arch
