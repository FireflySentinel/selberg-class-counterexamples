module

public import SelbergOrthogonality.Automorphic.RS.Parseval
public import SelbergOrthogonality.Automorphic.Measure.ColAvg

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset Matrix Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure
open Selberg.Automorphic.Eisenstein (finPart ratToR congrSet Euc FinSB)
open scoped ENNReal SchwartzMap ComplexOrder

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem lastRow_apply (γ : GL (Fin n) ℚ) (c : Fin n) :
    lastRow γ c = (γ : Matrix (Fin n) (Fin n) ℚ) ⟨n - 1, by have := c.2; omega⟩ c := by
  have hn : 0 < n := Fin.pos c
  simp only [lastRow, eLast, Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · rw [ite_eq_left (by simp; omega), one_mul]
  · intro r _ hr
    rw [ite_eq_right (fun e => hr (Fin.ext (by simp; omega))), zero_mul]
  · simp

theorem Hj_last_eq_mira : Hj (n := n) (n - 1) = mira n := by
  ext γ
  rw [mem_mira, mem_Hj]
  constructor
  · intro hγ
    funext c
    rw [lastRow_apply, hγ _ c (by simp) (Fin.le_def.mpr (by simp; omega)), eLast]
    by_cases hc : (c : ℕ) + 1 = n
    · rw [ite_eq_left (Fin.ext (by simp; omega)), ite_eq_left hc]
    · rw [ite_eq_right (fun e => hc (by rw [← e]; simp; omega)), ite_eq_right hc]
  · intro hγ r c hr hc
    have hr' : r = ⟨n - 1, by omega⟩ := Fin.ext (by have := r.2; simp; omega)
    rw [hr', ← lastRow_apply, hγ, eLast]
    by_cases h : (c : ℕ) + 1 = n
    · rw [ite_eq_left h, ite_eq_left (Fin.ext (by simp; omega))]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (by rw [← e]; simp; omega))]

theorem Hj_le_mira : Hj (n := n) (n - 1) ≤ mira n := Hj_last_eq_mira.le

def ColAvgB2 (μ : Measure (AdelicGL n)) (j : ℕ) : Prop :=
  ∀ F A : AdelicGL n → ℝ≥0∞, Measurable F → Measurable A →
    (∀ γ ∈ Hj (n := n) j, ∀ x, F (γ • x) = F x) →
    (∀ c, j < c → c < n → ∀ (a : Fin n → ℝ) x, F (colGL c a * x.1, x.2) = F x) →
    (∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, F (x.1, x.2 * u) = F x) →
    (∀ x, ∃ M : ℕ, 0 < M ∧
      (∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y, x.2) = F (y, x.2)) ∧
      ∫⁻ t : UnitAddTorus (Fin n), F (colGL j ((M : ℝ) • liftT t) * x.1, x.2) = A x) →
    ∫⁻ x in fundH (Hj j), F x ∂μ = ∫⁻ x in fundH (Hj j), A x ∂μ

theorem lintegral_step {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hcusp : IsCuspForm φ)
    (μ : Measure (AdelicGL n)) [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ]
    {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f) (hfm : ∀ γ ∈ mira n, ∀ x, f (γ • x) = f x)
    (hfc : ∀ c, c < n → ∀ (a : Fin n → ℝ) x, f (colGL c a * x.1, x.2) = f x)
    (hfU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, f (x.1, x.2 * u) = f x)
    {d : ℕ} (i : Fin n) (hd : d + (i : ℕ) + 2 = n) (hB2 : ColAvgB2 μ ((i : ℕ) + 1)) :
    ∫⁻ x in fundH (Hj ((i : ℕ) + 1)), ‖sA φ d x‖ₑ ^ 2 * f x ∂μ =
      ∫⁻ x in fundH (Hj (i : ℕ)), ‖sA φ (d + 1) x‖ₑ ^ 2 * f x ∂μ := by
  set j := (i : ℕ) + 1 with hj
  have hmira : ∀ {l : ℕ}, l ≤ n - 1 → ∀ γ ∈ Hj (n := n) l, ∀ x, f (γ • x) = f x :=
    fun hl γ hγ x => hfm γ (Hj_le_mira (Hj_mono hl hγ)) x
  have hm : ∀ e, e ≤ n → Measurable fun x => ‖sA φ e x‖ₑ ^ 2 * f x := fun e he =>
    ((continuous_sA hφ he).measurable.enorm.pow_const 2).mul hf
  set A : AdelicGL n → ℝ≥0∞ := fun x =>
    ∑' c : {c : Cos (Hj (n := n) (i : ℕ)) // rep c ∈ Hj j},
      ‖sA φ (d + 1) (rep c.1 • x)‖ₑ ^ 2 * f (rep c.1 • x) with hA
  have hAm : Measurable A := Measurable.tsum fun c =>
    (hm (d + 1) (by omega)).comp (measurable_const_smul _)
  rw [show ColAvgB2 μ j = _ from rfl] at hB2
  rw [hB2 _ A (hm d (by omega)) hAm ?_ ?_ ?_ ?_]
  · exact lintegral_unfold_rel μ (Hj_mono (by omega)) (hm (d + 1) (by omega))
      fun γ hγ x => by rw [sA_Hj hφ (by omega) hγ, hmira (by omega) γ hγ]
  · intro γ hγ x
    rw [sA_Hj hφ (by omega) hγ, hmira (by omega) γ hγ]
  · intro c hc hcn a x
    rw [hfc c hcn a x]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, norm_sA_colGL hφ (by omega) (by omega) a x]
  · obtain ⟨U, hU, hUf⟩ := hfU
    obtain ⟨V, hV, hVφ⟩ := hφ.loc
    refine ⟨U ⊓ V, hU.inter hV, fun x u hu => ?_⟩
    rw [hUf x u hu.1, sA_mem hVφ d x hu.2]
  · intro x
    obtain ⟨M, hM, hP⟩ := perR_of hφ x.2
    have I := inv_stage hM hP (hφ.cont x.2) d (by omega)
    have hS : ∀ y, sA φ d (y, x.2) = stage M (fun y => φ (y, x.2)) d y := fun y => by
      simp only [sA]
      rw [mstage_eq hM hP (hφ.cont x.2) d (by omega)]
    refine ⟨M, hM, fun k y => ?_, ?_⟩
    · show ‖sA φ d (colGL j ((M : ℝ) • intV k) * y, x.2)‖ₑ ^ 2 *
          f (colGL j ((M : ℝ) • intV k) * y, x.2) = ‖sA φ d (y, x.2)‖ₑ ^ 2 * f (y, x.2)
      rw [hS, hS, I.per j (by omega) k y, hfc j (by omega) _ (y, x.2)]
    · have e1 : (fun t : UnitAddTorus (Fin n) =>
          ‖sA φ d (colGL j ((M : ℝ) • liftT t) * x.1, x.2)‖ₑ ^ 2 *
            f (colGL j ((M : ℝ) • liftT t) * x.1, x.2)) = fun t =>
          ‖sA φ d (colGL j ((M : ℝ) • liftT t) * x.1, x.2)‖ₑ ^ 2 * f x := by
        funext t
        rw [hfc j (by omega) _ x]
      have hmt : Measurable fun t : UnitAddTorus (Fin n) =>
          ‖sA φ d (colGL j ((M : ℝ) • liftT t) * x.1, x.2)‖ₑ ^ 2 :=
        ((continuous_sA hφ (by omega)).measurable.comp
          ((((continuous_colGL j).comp (continuous_const_smul (M : ℝ))).measurable.comp
            measurable_liftT).mul_const _ |>.prodMk measurable_const)).enorm.pow_const 2
      rw [e1, lintegral_mul_const _ hmt]
      have hc0 : mean (kern φ d ((i : ℕ) + 1) x) = 0 := by
        have := mean_kern_eq_zero hφ hcusp (d := d) (by omega) x
        rwa [show n - 1 - d = (i : ℕ) + 1 by omega] at this
      rw [colAvg_sq hφ i hd x hM hP hc0, hA, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun c => ?_
      rw [hmira (by omega) _ c.2 x]

theorem torusAvg_const' (c : ℂ) : torusAvg (fun _ : Fin n → ℝ => c) = c := by
  unfold torusAvg
  rw [volume_torus_eq]
  simp

theorem sA_top {φ : AdelicGL n → ℂ} (hn : 0 < n) (g : AdelicGL n) :
    sA φ n g = sA φ (n - 1) g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show mean (fun z => mstage _ m (colGL (m + 1 - 1 - m) z * g.1) * chi (m + 1 - 1 - m) z) = _
  have h0 : m + 1 - 1 - m = 0 := by omega
  have hc : ∀ z : Fin (m + 1) → ℝ, colGL 0 z = 1 := fun z => Units.ext (by
    rw [coe_colGL, colM, Units.val_one, add_eq_left]
    funext r c
    simp [colN])
  have hchi : ∀ z : Fin (m + 1) → ℝ, chi 0 z = 1 := fun z => by
    simp [chi, lin]
  simp only [h0, hc, hchi, one_mul, mul_one]
  rw [mean_eq continuous_const one_pos (fun _ _ => rfl), torusAvg_const']
  rfl

theorem lintegral_chain {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hcusp : IsCuspForm φ)
    (μ : Measure (AdelicGL n)) [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ]
    {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f) (hfm : ∀ γ ∈ mira n, ∀ x, f (γ • x) = f x)
    (hfc : ∀ c, c < n → ∀ (a : Fin n → ℝ) x, f (colGL c a * x.1, x.2) = f x)
    (hfU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, f (x.1, x.2 * u) = f x)
    (hB2 : ∀ j, 1 ≤ j → j < n → ColAvgB2 μ j) :
    ∀ d, d + 1 ≤ n → ∫⁻ x in fundH (mira n), ‖φ x‖ₑ ^ 2 * f x ∂μ =
      ∫⁻ x in fundH (Hj (n := n) (n - 1 - d)), ‖sA φ d x‖ₑ ^ 2 * f x ∂μ := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.sub_zero, Hj_last_eq_mira]
    refine lintegral_congr fun x => ?_
    have e : sA φ 0 x = φ x := by
      show mstage (fun y => φ (y, x.2)) 0 x.1 = φ x
      rw [mstage]
    rw [e]
  | succ d ih =>
    intro hd
    rw [ih (by omega)]
    have e : n - 1 - d = (n - 2 - d) + 1 := by omega
    have e2 : n - 1 - (d + 1) = n - 2 - d := by omega
    rw [e, e2]
    have hs := lintegral_step hφ hcusp μ hf hfm hfc hfU (d := d) ⟨n - 2 - d, by omega⟩
      (by simp only; omega) (hB2 (n - 2 - d + 1) (by omega) (by omega))
    exact hs

theorem lintegral_mira_eq_whit {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hcusp : IsCuspForm φ)
    (hn : 0 < n)
    (μ : Measure (AdelicGL n)) [SMulInvariantMeasure (GL (Fin n) ℚ) (AdelicGL n) μ]
    {f : AdelicGL n → ℝ≥0∞} (hf : Measurable f) (hfm : ∀ γ ∈ mira n, ∀ x, f (γ • x) = f x)
    (hfc : ∀ c, c < n → ∀ (a : Fin n → ℝ) x, f (colGL c a * x.1, x.2) = f x)
    (hfU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, f (x.1, x.2 * u) = f x)
    (hB2 : ∀ j, 1 ≤ j → j < n → ColAvgB2 μ j) :
    ∫⁻ x in fundH (mira n), ‖φ x‖ₑ ^ 2 * f x ∂μ =
      ∫⁻ x in fundH (Hj (n := n) 0), ‖whit φ x‖ₑ ^ 2 * f x ∂μ := by
  rw [lintegral_chain hφ hcusp μ hf hfm hfc hfU hB2 (n - 1) (by omega),
    show n - 1 - (n - 1) = 0 by omega]
  refine lintegral_congr fun x => ?_
  rw [whit_eq_sA hφ, sA_top hn]

section Section

variable {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} {σ : ℝ}

theorem fs_smul_mira {γ : GL (Fin n) ℚ} (hγ : γ ∈ mira n) (x : AdelicGL n) :
    fs Φ Φf σ (γ • x) = fs Φ Φf σ x := by
  rw [← lintegral_term, ← lintegral_term]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← term_lastRow, mem_mira.mp hγ]

theorem vecMul_last_colM {c : ℕ} (hc : c < n) (v : Fin n → ℝ)
    (hv : ∀ r : Fin n, (r : ℕ) + 1 ≠ n → v r = 0) (a : Fin n → ℝ) :
    Matrix.vecMul v (colM c a) = v := by
  rw [colM, Matrix.vecMul_add, Matrix.vecMul_one, add_eq_left]
  funext k
  simp only [Matrix.vecMul, dotProduct, colN, Matrix.of_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : (r : ℕ) + 1 = n
  · rw [ite_eq_right (fun h => by omega), mul_zero]
  · rw [hv r hr, zero_mul]

theorem fs_colGL {c : ℕ} (hc : c < n) (a : Fin n → ℝ) (x : AdelicGL n) :
    fs Φ Φf σ (colGL c a * x.1, x.2) = fs Φ Φf σ x := by
  simp only [fs, fR]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, coe_colGL, vecMul_last_colM hc]
  intro r hr
  simp [ratToR, eLast, hr]

def fsStab (Φ : 𝓢(Euc n, ℂ)) (Φf : FinSB n) (σ : ℝ) : Subgroup (GL (Fin n) FiniteAdeles) where
  carrier := {u | ∀ x : AdelicGL n, fs Φ Φf σ (x.1, x.2 * u) = fs Φ Φf σ x}
  mul_mem' {a b} ha hb x := by
    rw [← mul_assoc]
    exact (hb (x.1, x.2 * a)).trans (ha x)
  one_mem' x := by rw [mul_one]
  inv_mem' {a} ha x := by
    have := ha (x.1, x.2 * a⁻¹)
    simp only [inv_mul_cancel_right] at this
    exact this.symm

theorem isOpen_fsStab : IsOpen ((fsStab Φ Φf σ : Subgroup _) : Set (GL (Fin n) FiniteAdeles)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  refine Filter.mem_of_superset ((Eisenstein.isOpen_congrSet (n := n) (Φf.N * Φf.M)).mem_nhds
    (Eisenstein.one_mem_congrSet _)) fun u hu x => ?_
  simp only [fs]
  congr 1
  simp only [finPart]
  rw [Units.val_mul, ← Matrix.vecMul_vecMul]
  exact congrArg _ (Φf.vecMul_congr hu _)

end Section

theorem colAvgB2_haar1 {j : ℕ} (hjn : j < n) : ColAvgB2 (haar1 n) j :=
  fun _ _ hF hA hH hR hU havg =>
    lintegral_fundH_colAvg_haar1 le_rfl (fun i _ q => colGL_mem_Hj j i q) hjn hF hA hH hR hU havg

theorem rsInt_eq_whit (hn : 0 < n) {Φ : 𝓢(Euc n, ℂ)} {Φf : FinSB n} (hΦ : ∀ x, 0 ≤ Φ x)
    (hΦf : ∀ x, 0 ≤ Φf.Φ x) {σ : ℝ} (hσ : 1 < σ) {φ : AdelicGL n → ℂ} (hφ : WhitOK φ)
    (hcusp : IsCuspForm φ)
    (hF : RSGlobal.Admissible (rsMeasure n) fun g => φ g * starRingEnd ℂ (φ g)) :
    (∫⁻ x in fundH (Hj (n := n) 0), ‖whit φ x‖ₑ ^ 2 * fs Φ Φf σ x ∂haar1 n) ≠ ⊤ ∧
    RSGlobal.rsInt (rsMeasure n) (fun g => φ g * starRingEnd ℂ (φ g)) Φ Φf σ =
      ((∫⁻ x in fundH (Hj (n := n) 0), ‖whit φ x‖ₑ ^ 2 * fs Φ Φf σ x ∂haar1 n).toReal : ℂ) := by
  have hc : Continuous φ := by
    have h := continuous_sA hφ (d := 0) (Nat.zero_le n)
    exact h
  have hn2 : ∀ x, ‖φ x * starRingEnd ℂ (φ x)‖ₑ = ‖φ x‖ₑ ^ 2 := fun x => by
    rw [enorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj, ← sq]
  have h := rsInt_eq_fundH hn hΦ hΦf hσ hF ?_ ?_ ((hc.mul (Complex.continuous_conj.comp hc)).measurable)
  · simp only [hn2] at h
    rw [lintegral_mira_eq_whit hφ hcusp hn (haar1 n) (measurable_fs Φ Φf σ)
      (fun γ hγ x => fs_smul_mira hγ x) (fun c hc a x => fs_colGL hc a x)
      ⟨fsStab Φ Φf σ, isOpen_fsStab, fun x u hu => hu x⟩ (fun _ _ hj => colAvgB2_haar1 hj)] at h
    exact h
  · intro x
    rw [Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _
  · intro γ x
    rw [Measure.smul_def, hφ.rat]

end Selberg.Automorphic.RS
