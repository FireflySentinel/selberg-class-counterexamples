module

public import SelbergOrthogonality.Automorphic.RS.WhitGlobal
public import SelbergOrthogonality.Automorphic.Cusp.Reduction
public import SelbergOrthogonality.Automorphic.Cusp.TorusCalc

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

section torus

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem torusAvg_swap {H : (ι → ℝ) → (κ → ℝ) → ℂ} (hH : Continuous (Function.uncurry H)) :
    torusAvg (fun x => torusAvg fun y => H x y) = torusAvg (fun y => torusAvg fun x => H x y) := by
  unfold torusAvg
  obtain ⟨C, hC⟩ := ((isCompact_box (ι := ι)).prod (isCompact_box (ι := κ))).exists_bound_of_continuousOn
    hH.continuousOn
  have hint : Integrable (Function.uncurry fun (s : UnitAddTorus ι) (t : UnitAddTorus κ) =>
      H (liftT s) (liftT t)) ((volume : Measure (UnitAddTorus ι)).prod volume) :=
    Integrable.of_bound ((hH.measurable.comp
      (measurable_liftT.prodMap measurable_liftT)).aestronglyMeasurable) C
      (Eventually.of_forall fun p => hC (liftT p.1, liftT p.2) ⟨Cusp.liftT_mem p.1, Cusp.liftT_mem p.2⟩)
  exact integral_integral_swap hint

theorem torusAvg_mul_const (G : (ι → ℝ) → ℂ) (c : ℂ) :
    torusAvg (fun x => G x * c) = torusAvg G * c := by
  unfold torusAvg
  exact integral_mul_const c _

theorem torusAvg_skew [DecidableEq ι] (p : ι → Prop) [DecidablePred p] {G : (ι → ℝ) → ℂ}
    (hG : ZPeriodic G) (hGm : Measurable G) (Δ : (ι → ℝ) → ι → ℝ) (hΔm : Measurable Δ)
    (h0 : ∀ x k, p k → Δ x k = 0) (hdep : ∀ x y, (∀ k, p k → x k = y k) → Δ x = Δ y) :
    torusAvg (fun x => G (x + Δ x)) = torusAvg G := by
  unfold torusAvg
  set S : UnitAddTorus ι → UnitAddTorus ι :=
    fun t => t + fun k => ((Δ (liftT t) k : ℝ) : UnitAddCircle) with hSdef
  have key : ∀ t, G (liftT t + Δ (liftT t)) = G (liftT (S t)) := by
    intro t
    refine hG.eq_of_coe fun k => ?_
    simp only [liftT, Pi.add_apply, hSdef, coe_liftC, AddCircle.coe_add]
  simp_rw [key]
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => UnitAddCircle) p
  have he : MeasurePreserving e volume (volume.prod volume) := by
    have h0 := measurePreserving_piEquivPiSubtypeProd
      (μ := fun _ : ι => (volume : Measure UnitAddCircle)) p
    simp only [volume_pi] at h0 ⊢
    convert h0
  set E0 : ({k : ι // p k} → UnitAddCircle) → ι → ℝ :=
    fun a i => if h : p i then liftC (a ⟨i, h⟩) else 0 with hE0
  have hE0m : Measurable E0 := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : p i
    · simp only [hE0, h, dite_true]
      exact measurable_liftC.comp (measurable_pi_apply _)
    · simp only [hE0, h, dite_false]
      exact measurable_const
  set F : ({k : ι // p k} → UnitAddCircle) → ({k : ι // ¬ p k} → UnitAddCircle) :=
    fun a k => ((Δ (E0 a) k : ℝ) : UnitAddCircle) with hFdef
  have hF : Measurable F := measurable_pi_iff.mpr fun k =>
    measurable_coe_circle.comp ((measurable_pi_apply k.1).comp (hΔm.comp hE0m))
  have hT : MeasurePreserving (fun q : ({k : ι // p k} → UnitAddCircle) ×
      ({k : ι // ¬ p k} → UnitAddCircle) => (q.1, q.2 + F q.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun a b => b + F a)
      (measurable_snd.add (hF.comp measurable_fst))
      (ae_of_all _ fun a => map_add_right_eq_self volume (F a))
  have hS : MeasurePreserving S volume volume := by
    have h3 := (he.symm e).comp (hT.comp he)
    convert h3 using 1
    funext t
    funext k
    have hd : Δ (liftT t) = Δ (E0 (e t).1) := hdep _ _ fun i hi => by
      simp [hE0, hi, liftT, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    by_cases hk : p k
    · simp [hSdef, e, hk, h0, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    · simp only [hSdef]
      rw [hd]
      simp [e, hk, hFdef, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have h := integral_map (μ := volume) hS.measurable.aemeasurable (f := fun s => G (liftT s)) (by
    rw [hS.map_eq]; exact (hGm.comp measurable_liftT).aestronglyMeasurable)
  rw [hS.map_eq] at h
  exact h.symm

end torus

theorem torusAvg_col {g : (Fin n → ℝ) → ℂ} (hg : Measurable g) (c : Fin n) :
    torusAvg (fun t : Idx n → ℝ => g fun r => t (r, c)) = torusAvg g := by
  unfold torusAvg
  set ψ : UnitAddTorus (Idx n) →+ UnitAddTorus (Fin n) :=
    { toFun := fun t r => t (r, c), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hcont : Continuous ψ := continuous_pi fun r => continuous_apply (r, c)
  have hsurj : Function.Surjective ψ := fun s => ⟨fun e => s e.1, rfl⟩
  have hmp := AddMonoidHom.measurePreserving (μ := (volume : Measure (UnitAddTorus (Idx n))))
    (ν := (volume : Measure (UnitAddTorus (Fin n)))) hcont hsurj (by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ])
  show ∫ t, g (liftT (ψ t)) = ∫ s, g (liftT s)
  have h := integral_map (μ := volume) hmp.measurable.aemeasurable (f := fun s => g (liftT s)) (by
    rw [hmp.map_eq]; exact (hg.comp measurable_liftT).aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

section mat

theorem colN_mul_nilp {i j : ℕ} (hji : j ≤ i) (w : Fin n → ℝ) (v : Idx n → ℝ) :
    colN i w * nilp j v = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun s _ => ?_
  simp only [colN, of_apply, nilp, InBlk]
  split_ifs <;> first | omega | simp

theorem nilp_mul_colN_mask (j i : ℕ) (v : Idx n → ℝ) (z : Fin n → ℝ) :
    nilp j v * colN i (mask j z) = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun s _ => ?_
  simp only [colN, of_apply, nilp, InBlk, mask]
  split_ifs <;> first | omega | simp

def zc (c : ℕ) (v : Idx n → ℝ) : Idx n → ℝ := fun e => if (e.2 : ℕ) = c then 0 else v e

theorem nilp_split {j : ℕ} (c : Fin n) (hjc : j ≤ (c : ℕ)) (v : Idx n → ℝ) :
    nilp j v = colN c (mask j fun r => v (r, c)) + nilp j (zc c v) := by
  ext r c'
  simp only [nilp, colN, of_apply, mask, zc, InBlk, Matrix.add_apply]
  by_cases hcc : c' = c
  · subst hcc
    split_ifs <;> first | omega | simp
  · have : (c' : ℕ) ≠ c := fun h => hcc (Fin.ext h)
    split_ifs <;> first | omega | simp

theorem unip_split {j : ℕ} (c : Fin n) (hjc : j ≤ (c : ℕ)) (v : Idx n → ℝ) :
    unip j v = unip j (zc c v) * colGL c (mask j fun r => v (r, c)) := by
  apply Units.ext
  show unipMat j v = unipMat j (zc c v) * colM c (mask j fun r => v (r, c))
  rw [unipMat, unipMat, colM, nilp_split c hjc v, add_mul, one_mul, mul_add, mul_one,
    nilp_mul_colN_mask, add_zero]
  abel

theorem unip_split' {j : ℕ} (c : Fin n) (hjc : j ≤ (c : ℕ)) (v : Idx n → ℝ) :
    unip j v = colGL c (mask j fun r => v (r, c)) * unip j (zc c v) := by
  apply Units.ext
  show unipMat j v = colM c (mask j fun r => v (r, c)) * unipMat j (zc c v)
  rw [unipMat, unipMat, colM, nilp_split c hjc v, add_mul, one_mul, mul_add, mul_one,
    colN_mul_nilp hjc, add_zero]
  abel

def shr (i j : ℕ) (w : Fin n → ℝ) (v : Idx n → ℝ) : Idx n → ℝ := fun e =>
  if (e.2 : ℕ) = i then -∑ s : Fin n, if j ≤ (s : ℕ) ∧ (s : ℕ) < i then v (e.1, s) * w s else 0
  else 0

theorem nilp_shr {i j : ℕ} (hji : j < i) (w : Fin n → ℝ) (v : Idx n → ℝ) :
    nilp j (shr i j w v) = -(nilp j v * colN i w) := by
  ext r c
  simp only [Matrix.neg_apply, Matrix.mul_apply, nilp, colN, of_apply, InBlk, shr]
  by_cases hc : (c : ℕ) = i
  · by_cases hr : (r : ℕ) < j
    · rw [ite_eq_left ⟨hr, by omega⟩, ite_eq_left hc]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> first | omega | simp
    · simp [hr]
  · simp [hc]

theorem colGL_mul_unip {i j : ℕ} (hji : j < i) (w : Fin n → ℝ) (v : Idx n → ℝ) :
    colGL i w * unip j v = unip j (v + shr i j w v) * colGL i w := by
  apply Units.ext
  show colM i w * unipMat j v = unipMat j (v + shr i j w v) * colM i w
  have h1 := colN_mul_nilp hji.le w v
  have h2 := colN_mul_colN i w w
  rw [unipMat, unipMat, colM, nilp_add, nilp_shr hji]
  calc (1 + colN i w) * (1 + nilp j v) = 1 + colN i w + nilp j v + colN i w * nilp j v := by
        noncomm_ring
    _ = 1 + colN i w + nilp j v - nilp j v * (colN i w * colN i w) := by rw [h1, h2]; simp
    _ = (1 + (nilp j v + -(nilp j v * colN i w))) * (1 + colN i w) := by noncomm_ring

theorem shr_scl (i j M : ℕ) (w : Fin n → ℝ) (t : Idx n → ℝ) :
    scl M t + shr i j w (scl M t) = scl M (t + shr i j w t) := by
  funext e
  simp only [scl, shr, Pi.add_apply]
  by_cases h : (e.2 : ℕ) = i
  · rw [ite_eq_left h, ite_eq_left h, mul_add, mul_neg, Finset.mul_sum]
    congr 2
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

theorem continuous_shr (i j : ℕ) (w : Fin n → ℝ) : Continuous (shr i j w) := by
  refine continuous_pi fun e => ?_
  by_cases h : (e.2 : ℕ) = i
  · simp only [shr, ite_eq_left h]
    refine (continuous_finsetSum _ fun s _ => ?_).neg
    by_cases hs : j ≤ (s : ℕ) ∧ (s : ℕ) < i
    · simp only [ite_eq_left hs]
      exact (continuous_apply _).mul continuous_const
    · simp only [ite_eq_right hs]
      exact continuous_const
  · simp only [shr, ite_eq_right h]
    exact continuous_const

theorem chi_neg_mask {i j : ℕ} (hij : i < j) (x : Fin n → ℝ) : chi j (-(mask i x)) = 1 := by
  have : lin j (-(mask i x)) = 0 := by rw [lin_neg, lin_mask hij, neg_zero]
  simp [chi, this]

end mat

theorem peelZ {F : GL (Fin n) ℝ → ℂ} {j : ℕ} (Q : Fin n → (Fin n → ℝ) → Prop)
    (hF : ∀ c : Fin n, j ≤ (c : ℕ) → ∀ z, Q c z → ∀ w, F (colGL c (mask j z) * w) = F w)
    (S : Finset (Fin n)) : ∀ v : Idx n → ℝ, (∀ e : Idx n, InBlk j e.1 e.2 → e.2 ∉ S → v e = 0) →
      (∀ c ∈ S, Q c fun r => v (r, c)) → ∀ w, F (unip j v * w) = F w := by
  induction S using Finset.induction_on with
  | empty =>
    intro v hv _ w
    have h0 : nilp j v = 0 := by
      ext r c
      simp only [nilp, Matrix.zero_apply]
      split_ifs with hb
      · exact hv (r, c) hb (notMem_empty _)
      · rfl
    have : unip j v = 1 := by
      apply Units.ext
      show unipMat j v = 1
      rw [unipMat, h0, add_zero]
    rw [this, one_mul]
  | insert c S hcS ih =>
    intro v hv hQ w
    by_cases hjc : j ≤ (c : ℕ)
    · rw [unip_split' c hjc v, mul_assoc, hF c hjc _ (hQ c (mem_insert_self c S))]
      refine ih (zc c v) (fun e hb heS => ?_) (fun c' hc' => ?_) w
      · simp only [zc]
        split_ifs with h
        · rfl
        · refine hv e hb ?_
          rw [mem_insert, not_or]
          exact ⟨fun h' => h (by rw [h']), heS⟩
      · have hne : (c' : ℕ) ≠ c := fun h => hcS (Fin.ext h ▸ hc')
        simpa [zc, hne] using hQ c' (mem_insert_of_mem hc')
    · refine ih v (fun e hb heS => hv e hb ?_) (fun c' hc' => hQ c' (mem_insert_of_mem hc')) w
      rw [mem_insert, not_or]
      refine ⟨fun h' => hjc ?_, heS⟩
      rw [← h']
      exact hb.2

theorem inv_unip_int {M e j : ℕ} {F : GL (Fin n) ℝ → ℂ} (I : Inv M e F) (hje : j < n - e)
    (k : Idx n → ℤ) (w : GL (Fin n) ℝ) : F (unip j (lat M k) * w) = F w := by
  refine peelZ (fun _ z => ∃ k' : Fin n → ℤ, z = (M : ℝ) • intV k') (fun c hjc z hz w => ?_) univ _
    (fun e _ he => absurd (mem_univ _) he) (fun c _ => ⟨fun r => k (r, c), ?_⟩) w
  · obtain ⟨k', rfl⟩ := hz
    by_cases hc : (c : ℕ) < n - e
    · have hm : mask j ((M : ℝ) • intV k') =
          (M : ℝ) • intV (fun r => if (r : ℕ) < j then k' r else 0) := by
        funext r
        simp only [mask, intV, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hm]
      exact I.per c hc _ w
    · rw [I.eqv c (by omega), chi_neg_mask (by omega), one_mul]
  · funext r
    simp [lat, intV]

theorem inv_unip_real {M e j : ℕ} {F : GL (Fin n) ℝ → ℂ} (I : Inv M e F) (hje : n - e ≤ j + 1)
    (v : Idx n → ℝ) (hv : ∀ q : Idx n, (q.2 : ℕ) = j → v q = 0) (w : GL (Fin n) ℝ) :
    F (unip j v * w) = F w := by
  refine peelZ (fun c _ => j < (c : ℕ)) (fun c hjc z hz w => ?_)
    (univ.filter fun c : Fin n => j < (c : ℕ)) v (fun q hb hq => hv q ?_)
    (fun c hc => (mem_filter.mp hc).2) w
  · rw [I.eqv c (by omega), chi_neg_mask hz, one_mul]
  · have : ¬ j < (q.2 : ℕ) := fun h => hq (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := hb.2
    omega

def nAvg (M j : ℕ) (F : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) : ℂ :=
  torusAvg fun t : Idx n → ℝ => F (unip j (scl M t) * y)

theorem nAvg_colAvg {M e j : ℕ} (hje : j < n - 1 - e) {F : GL (Fin n) ℝ → ℂ} (I : Inv M e F)
    (hF : ∀ z, nAvg M j F z = 0) (y : GL (Fin n) ℝ) :
    nAvg M j (colAvg M (n - 1 - e) F) y = 0 := by
  set i := n - 1 - e with hi
  have hcont : Continuous (Function.uncurry fun (t : Idx n → ℝ) (x : Fin n → ℝ) =>
      F (colGL i ((M : ℝ) • x) * (unip j (scl M t) * y)) * chi i ((M : ℝ) • x)) := by
    have h1 : Continuous fun q : (Idx n → ℝ) × (Fin n → ℝ) => (M : ℝ) • q.2 :=
      continuous_snd.const_smul (M : ℝ)
    have h2 : Continuous fun q : (Idx n → ℝ) × (Fin n → ℝ) =>
        colGL i ((M : ℝ) • q.2) * (unip j (scl M q.1) * y) :=
      ((continuous_colGL i).comp h1).mul
        (((continuous_unip_real j).comp ((continuous_scl M).comp continuous_fst)).mul
          continuous_const)
    exact (I.cont.comp h2).mul ((continuous_chi i).comp h1)
  have hx : ∀ x : Fin n → ℝ, torusAvg (fun t : Idx n → ℝ =>
      F (colGL i ((M : ℝ) • x) * (unip j (scl M t) * y)) * chi i ((M : ℝ) • x)) = 0 := by
    intro x
    set z := colGL i ((M : ℝ) • x) * y with hz
    have e1 : ∀ t : Idx n → ℝ, F (colGL i ((M : ℝ) • x) * (unip j (scl M t) * y)) *
        chi i ((M : ℝ) • x) =
        F (unip j (scl M (t + shr i j ((M : ℝ) • x) t)) * z) * chi i ((M : ℝ) • x) := by
      intro t
      rw [← mul_assoc, colGL_mul_unip hje, shr_scl, mul_assoc]
    simp_rw [e1]
    rw [torusAvg_mul_const]
    have hper : ZPeriodic fun t : Idx n → ℝ => F (unip j (scl M t) * z) := by
      intro k t
      have es : scl M (t + fun q => (k q : ℝ)) = lat M k + scl M t := by
        funext q
        simp only [scl, lat, Pi.add_apply]
        push_cast
        ring
      show F (unip j (scl M (t + fun q => (k q : ℝ))) * z) = F (unip j (scl M t) * z)
      rw [es, ← unip_mul, mul_assoc]
      exact inv_unip_int I (by omega) k _
    have hmeas : Measurable fun t : Idx n → ℝ => F (unip j (scl M t) * z) :=
      (I.cont.comp (((continuous_unip_real j).comp (continuous_scl M)).mul
        continuous_const)).measurable
    have hsk : torusAvg (fun t : Idx n → ℝ => F (unip j (scl M (t + shr i j ((M : ℝ) • x) t)) * z)) =
        torusAvg (fun t : Idx n → ℝ => F (unip j (scl M t) * z)) :=
      torusAvg_skew (fun q : Idx n => (q.2 : ℕ) ≠ i) hper hmeas (shr i j ((M : ℝ) • x))
        (continuous_shr i j _).measurable (fun t q hq => ite_eq_right hq) (fun t t' htt => by
          funext q
          simp only [shr]
          split_ifs with hq
          · congr 1
            refine sum_congr rfl fun s _ => ?_
            split_ifs with hs
            · rw [htt (q.1, s) (by simp only; omega)]
            · rfl
          · rfl)
    rw [hsk]
    have := hF z
    unfold nAvg at this
    rw [this, zero_mul]
  unfold nAvg colAvg
  rw [torusAvg_swap hcont]
  simp only [hx]
  simp [torusAvg]

theorem torusAvg_col_eq_nAvg {M d j : ℕ} {F : GL (Fin n) ℝ → ℂ} (I : Inv M d F)
    (hjd : n - d ≤ j + 1) (hj : j < n) (y : GL (Fin n) ℝ) :
    torusAvg (fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y)) = nAvg M j F y := by
  unfold nAvg
  have e1 : ∀ t : Idx n → ℝ, F (unip j (scl M t) * y) =
      F (colGL j ((M : ℝ) • fun r => t (r, ⟨j, hj⟩)) * y) := by
    intro t
    rw [unip_split ⟨j, hj⟩ le_rfl, mul_assoc, inv_unip_real I hjd _ (fun q hq => by simp [zc, hq])]
    show F (colGL j (mask j fun r => scl M t (r, ⟨j, hj⟩)) * y) = _
    rw [colGL_mask]
    have : (fun r => scl M t (r, ⟨j, hj⟩)) = (M : ℝ) • fun r => t (r, ⟨j, hj⟩) := by
      funext r
      simp [scl]
    rw [this]
  simp_rw [e1]
  have hg : Measurable fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y) :=
    (I.cont.comp (((continuous_colGL j).comp (continuous_const_smul (M : ℝ))).mul
      continuous_const)).measurable
  exact (torusAvg_col hg ⟨j, hj⟩).symm

theorem torusAvg_stage_col_eq_zero {φ : AdelicGL n → ℂ} (hok : WhitOK φ) (hcusp : IsCuspForm φ)
    {d : ℕ} (hd : d + 1 < n) (h : GL (Fin n) FiniteAdeles) {M : ℕ} (hM : 0 < M)
    (hP : PerR M (fun y => φ (y, h))) (y : GL (Fin n) ℝ) :
    torusAvg (fun x : Fin n → ℝ =>
      stage M (fun y => φ (y, h)) d (colGL (n - 1 - d) ((M : ℝ) • x) * y)) = 0 := by
  have hc : Continuous fun y : GL (Fin n) ℝ => φ (y, h) := hok.cont h
  set j := n - 1 - d with hj
  have hZ : ∀ e, e ≤ d → ∀ z, nAvg M j (stage M (fun y => φ (y, h)) e) z = 0 := by
    intro e
    induction e with
    | zero =>
      intro _ z
      have hPer : Per j φ h M := fun k w => inv_unip_int (inv_zero hP hc) (by omega) k w
      have h1 := ct_eq (g := (z, h)) hc hM hPer
      have h2 := congrFun (hcusp j (by omega) (by omega)) (z, h)
      rw [h1] at h2
      exact h2
    | succ e ih =>
      intro he z
      exact nAvg_colAvg (by omega) (inv_stage hM hP hc e (by omega)) (ih (by omega)) z
  rw [torusAvg_col_eq_nAvg (inv_stage hM hP hc d (by omega)) (by omega) (by omega) y]
  exact hZ d le_rfl y

end Selberg.Automorphic.RS
