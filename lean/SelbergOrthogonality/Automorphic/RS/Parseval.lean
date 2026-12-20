module

public import SelbergOrthogonality.Automorphic.RS.StageInv
public import SelbergOrthogonality.Automorphic.RS.Cosets
public import SelbergOrthogonality.Automorphic.RS.ExpZero

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset Matrix Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure
open Selberg.Automorphic.Eisenstein (toTorus intVec dotR)
open scoped ENNReal

namespace Selberg.Automorphic.RS

section Torus

variable {k : ℕ}

theorem volume_torus_eq :
    (volume : Measure (UnitAddTorus (Fin k))) = Measure.pi fun _ => AddCircle.haarAddCircle := by
  show Measure.pi (fun _ => (volume : Measure UnitAddCircle)) = _
  congr 1
  funext _
  show ENNReal.ofReal 1 • _ = _
  rw [ENNReal.ofReal_one, one_smul]
  rfl

theorem lintegral_sq_eq_tsum {G : (Fin k → ℝ) → ℂ} (hc : Continuous G) (hp : ZPeriodic G) :
    ∫⁻ t : UnitAddTorus (Fin k), ‖G (liftT t)‖ₑ ^ 2 = ∑' m, ‖fco G m‖ₑ ^ 2 := by
  set μ₀ : Measure (UnitAddTorus (Fin k)) := Measure.pi fun _ => AddCircle.haarAddCircle
  have hq := Eisenstein.isOpenQuotientMap_toTorus (n := k)
  let F : C(UnitAddTorus (Fin k), ℂ) := ⟨fun t => G (liftT t), by
    rw [hq.isQuotientMap.continuous_iff]
    exact hc.congr fun x => (zper_lift hp x).symm⟩
  have hF : ∀ m, UnitAddTorus.mFourierCoeff F m = fco G m := by
    intro m
    have e : (fun t : UnitAddTorus (Fin k) => UnitAddTorus.mFourier (-m) t • F t) =
        fun t => G (liftT t) * ex (-m) (liftT t) := by
      funext t
      simp only [smul_eq_mul, ex, toTorus_liftT, F, ContinuousMap.coe_mk]
      ring
    rw [UnitAddTorus.mFourierCoeff, e]
    simp only [fco, torusAvg]
    rw [volume_torus_eq]
    rfl
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 μ₀ ℂ F)
  have h1 : ∀ m, UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 μ₀ ℂ F) m = fco G m :=
    fun m => (UnitAddTorus.mFourierCoeff_toLp F m).trans (hF m)
  have hint : ∫ t, ‖(ContinuousMap.toLp 2 μ₀ ℂ F) t‖ ^ 2 ∂μ₀ = ∫ t, ‖G (liftT t)‖ ^ 2 ∂μ₀ :=
    integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (μ := μ₀) (𝕜 := ℂ) F).mono
      fun t ht => by simp only; rw [ht]; rfl)
  have h2 : HasSum (fun m => ‖fco G m‖ ^ 2) (∫ t, ‖G (liftT t)‖ ^ 2 ∂μ₀) := by
    have := h
    simp only [h1] at this
    rw [← hint]
    exact this
  have hcont : Continuous fun t : UnitAddTorus (Fin k) => ‖G (liftT t)‖ ^ 2 :=
    (F.continuous.norm).pow 2
  have hI : Integrable (fun t : UnitAddTorus (Fin k) => ‖G (liftT t)‖ ^ 2) μ₀ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [e1]
  rw [volume_torus_eq, ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun t => by positivity),
    ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) h2.summable]

theorem fco_eq_zero_of_inv {G : (Fin k → ℝ) → ℂ} (hp : ZPeriodic G) {r : Fin k}
    (hG : ∀ x (t : ℝ), G (x + t • Pi.single r 1) = G x) {m : Fin k → ℤ} (hm : m r ≠ 0) :
    fco G m = 0 := by
  set y : Fin k → ℝ := (1 / (2 * (m r : ℝ))) • Pi.single r 1
  have hH : ZPeriodic fun x => G x * ex (-m) x := zper_mul hp (ex_periodic _)
  have h1 := hH.torusAvg_add y
  have hy : ex (-m) y = -1 := by
    rw [ex_single]
    have hmr : (m r : ℂ) ≠ 0 := by exact_mod_cast hm
    have e : 2 * (Real.pi : ℂ) * I * (((-m) r : ℤ) : ℂ) * ((1 / (2 * (m r : ℝ)) : ℝ) : ℂ) =
        -(Real.pi * I) := by
      simp only [Pi.neg_apply, Int.cast_neg]
      push_cast
      field_simp
    rw [e, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h2 : (fun x => G (x + y) * ex (-m) (x + y)) = fun x => -(G x * ex (-m) x) := by
    funext x
    rw [hG, ex_add, hy]
    ring
  rw [h2] at h1
  have h3 : torusAvg (fun x => -(G x * ex (-m) x)) = -torusAvg (fun x => G x * ex (-m) x) := by
    unfold torusAvg
    exact integral_neg _
  rw [h3] at h1
  show torusAvg (fun x => G x * ex (-m) x) = 0
  linear_combination -h1 / 2

end Torus

variable {n : ℕ}

def kern (φ : AdelicGL n → ℂ) (d j : ℕ) (g : AdelicGL n) (w : Fin n → ℝ) : ℂ :=
  sA φ d (colGL j w * g.1, g.2)

theorem kern_prop {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d j : ℕ} (hj : j < n - d) (hd : d ≤ n)
    (g : AdelicGL n) {M : ℕ} (hM : 0 < M) (hP : PerR M fun y => φ (y, g.2)) :
    Continuous (kern φ d j g) ∧ PerN M (kern φ d j g) := by
  have hI := inv_stage hM hP (hφ.cont _) d hd
  have e : kern φ d j g = fun w => stage M (fun y => φ (y, g.2)) d (colGL j w * g.1) := by
    funext w
    simp only [kern, sA]
    rw [mstage_eq hM hP (hφ.cont _) d hd]
  rw [e]
  refine ⟨hI.cont.comp ((continuous_colGL j).mul continuous_const), fun l x => ?_⟩
  show stage M _ d (colGL j ((M : ℝ) • (x + fun i => (l i : ℝ))) * g.1) =
    stage M _ d (colGL j ((M : ℝ) • x) * g.1)
  have e2 : (M : ℝ) • (x + fun i => (l i : ℝ)) = (M : ℝ) • intV l + (M : ℝ) • x := by
    rw [smul_add, add_comm]
    rfl
  rw [e2, ← colGL_mul, mul_assoc, hI.per j hj]

theorem sA_succ (φ : AdelicGL n → ℂ) (d : ℕ) (g : AdelicGL n) :
    sA φ (d + 1) g = mean fun w => kern φ d (n - 1 - d) g w * chi (n - 1 - d) w := rfl

theorem chi_levi_row {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) {a : Matrix (Fin n) (Fin n) ℚ}
    (ha : Levi j a) (w : Fin n → ℝ) :
    chi j ((a.map (algebraMap ℚ ℝ)) *ᵥ w) =
      eR (ratV (maskLe ⟨j - 1, by omega⟩ fun c => a ⟨j - 1, by omega⟩ c)) w := by
  have hl : lin j ((a.map (algebraMap ℚ ℝ)) *ᵥ w) =
      dotR (ratV (maskLe ⟨j - 1, by omega⟩ fun c => a ⟨j - 1, by omega⟩ c)) w := by
    simp only [lin, dotR]
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · rw [ite_eq_left ⟨by simp; omega, hjn⟩, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ratV, maskLe, Matrix.map_apply]
      by_cases hc : c ≤ (⟨j - 1, by omega⟩ : Fin n)
      · rw [ite_eq_left hc, eq_ratCast]
      · rw [ite_eq_right hc, ha _ c (Or.inr (by have := Fin.lt_def.mp (not_le.mp hc); simp at this; omega)),
          ite_eq_right (fun e => hc (le_of_eq e.symm))]
        simp
    · intro r _ hr
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      exact hr (Fin.ext (by simp; omega))
    · simp
  rw [chi, eR, hl]

theorem fourier_levi {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d j : ℕ} (hd : d + j + 1 = n)
    (hj : 1 ≤ j) (a : GL (Fin n) ℚ) (ha : Levi j (a : Matrix (Fin n) (Fin n) ℚ))
    (hai : Levi j ((a⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)) (g : AdelicGL n) :
    sA φ (d + 1) (a • g) =
      mean fun w => kern φ d j g w * eR (ratV (maskLe ⟨j - 1, by omega⟩
        fun c => (a : Matrix (Fin n) (Fin n) ℚ) ⟨j - 1, by omega⟩ c)) w := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  obtain ⟨hK, hKp⟩ := kern_prop hφ (d := d) (j := j) (by omega) (by omega) g hM hP
  set ξ := maskLe ⟨j - 1, by omega⟩ fun c => (a : Matrix (Fin n) (Fin n) ℚ) ⟨j - 1, by omega⟩ c
  obtain ⟨D, hD, hDz⟩ := exists_common_den ξ
  have hjd : n - 1 - d = j := by omega
  rw [sA_succ, hjd]
  set A := ((a⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)
  have h1 : ((rationalPoint a).1 : Matrix (Fin n) (Fin n) ℝ) =
      (a : Matrix (Fin n) (Fin n) ℚ).map (algebraMap ℚ ℝ) := rfl
  have h2 : (((rationalPoint a).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      A.map (algebraMap ℚ ℝ) := by
    rw [rationalPoint, ← map_inv]
    rfl
  have hpt : ∀ z, kern φ d j (a • g) z * chi j z =
      (fun w => kern φ d j g w * eR (ratV ξ) w) (A.map (Rat.cast : ℚ → ℝ) *ᵥ z) := by
    intro z
    simp only [kern]
    have hc := levi_conj (le_refl j) (rationalPoint a).1 (by rw [h1]; exact levi_map ha)
      (by rw [h2]; exact levi_map hai) z
    rw [h2] at hc
    have e3 : ((colGL j z * (a • g).1, (a • g).2) : AdelicGL n) =
        a • (colGL j (A.map (algebraMap ℚ ℝ) *ᵥ z) * g.1, g.2) := by
      rw [smul_def, smul_def, Prod.fst_mul, Prod.snd_mul, ← mul_assoc, hc, mul_assoc]
      rfl
    rw [e3, sA_levi hφ a ha hai (by omega), rat_map_eq]
    congr 1
    rw [← chi_levi_row hj (by omega) ha, Matrix.mulVec_mulVec]
    have e4 : (a : Matrix (Fin n) (Fin n) ℚ).map (algebraMap ℚ ℝ) * A.map (algebraMap ℚ ℝ) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _)
        (map_one _)]
    rw [e4, Matrix.one_mulVec]
  simp_rw [hpt]
  have hKc : Continuous fun w => kern φ d j g w * eR (ratV ξ) w := hK.mul (continuous_eR _)
  exact mean_comp hKc (Nat.mul_pos hM hD) (perN_mul_eR hKp hDz) A
    ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero

theorem rowJ_leviGL {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) (γ : GL (Fin n) ℚ)
    (hγ : UT j (γ : Matrix (Fin n) (Fin n) ℚ)) :
    (maskLe ⟨j - 1, by omega⟩ fun c =>
      ((leviGL γ hγ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) ⟨j - 1, by omega⟩ c) =
      rowJ ⟨j - 1, by omega⟩ γ := by
  funext c
  simp only [rowJ, maskLe]
  split_ifs with hc
  · show leviM j _ _ _ = _
    simp only [leviM, Matrix.of_apply]
    rw [ite_eq_left ⟨by simp; omega, by have := Fin.le_def.mp hc; simp at this; omega⟩]
  · rfl

theorem fourier_Hj {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d j : ℕ} (hd : d + j + 1 = n)
    (hj : 1 ≤ j) {γ : GL (Fin n) ℚ} (hγ : γ ∈ Hj j) (g : AdelicGL n) :
    sA φ (d + 1) (γ • g) =
      mean fun w => kern φ d j g w * eR (ratV (rowJ ⟨j - 1, by omega⟩ γ)) w := by
  set a := leviGL γ hγ
  have e : γ = (γ * a⁻¹) * a := by group
  rw [e, mul_smul, sA_closure hφ (by omega) (mem_closure_of_UT0 _ (UT_decomp γ hγ)),
    fourier_levi hφ hd hj a (levi_leviGL γ hγ) (levi_inv γ hγ), rowJ_leviGL hj (by omega) γ hγ]
  rw [← e]

def coef (φ : AdelicGL n → ℂ) (d j : ℕ) (g : AdelicGL n) (ξ : Fin n → ℚ) : ℂ :=
  mean fun w => kern φ d j g w * eR (ratV ξ) w

theorem fco_kern_eq {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d j : ℕ} (hj : j < n - d) (hd : d ≤ n)
    (g : AdelicGL n) {M : ℕ} (hM : 0 < M) (hP : PerR M fun y => φ (y, g.2)) (m : Fin n → ℤ) :
    fco (fun x => kern φ d j g ((M : ℝ) • x)) m =
      coef φ d j g (fun r => -(m r : ℚ) / M) := by
  obtain ⟨hK, hKp⟩ := kern_prop hφ hj hd g hM hP
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set ξ : Fin n → ℚ := fun r => -(m r : ℚ) / M
  have hξ : (M : ℝ) • ratV ξ = fun r => ((-m r : ℤ) : ℝ) := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, ratV, ξ]
    push_cast
    field_simp
  have hper : PerN M fun w => kern φ d j g w * eR (ratV ξ) w := by
    intro l x
    show kern φ d j g _ * eR _ _ = kern φ d j g _ * eR _ _
    have h1 := hKp l x
    simp only at h1
    rw [h1, smul_add, eR_add, eR_eq_one (x := (M : ℝ) • fun i => (l i : ℝ)), mul_one]
    refine ⟨∑ r, -(m r) * l r, ?_⟩
    simp only [dotR, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congrFun hξ r
    simp only [Pi.smul_apply, smul_eq_mul] at this
    calc ratV ξ r * ((M : ℝ) * (l r : ℝ)) = ((M : ℝ) * ratV ξ r) * l r := by ring
      _ = _ := by rw [this]; push_cast; ring
  rw [coef, mean_eq (H := fun w => kern φ d j g w * eR (ratV ξ) w) (hK.mul (continuous_eR _)) hM
    hper, fco]
  congr 1
  funext x
  rw [← eR_smul_left, hξ, eR_int]
  rfl

theorem kern_mask {φ : AdelicGL n → ℂ} {d j : ℕ} (g : AdelicGL n) {r : Fin n} (hr : j ≤ (r : ℕ))
    (M : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    kern φ d j g ((M : ℝ) • (x + t • Pi.single r 1)) = kern φ d j g ((M : ℝ) • x) := by
  simp only [kern]
  rw [← colGL_mask j ((M : ℝ) • (x + t • Pi.single r 1)), ← colGL_mask j ((M : ℝ) • x)]
  congr 4
  funext s
  simp only [mask, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs with hs
  · have : s ≠ r := fun e => by rw [e] at hs; omega
    simp [this]
  · rfl

theorem coef_zero (φ : AdelicGL n → ℂ) (d j : ℕ) (g : AdelicGL n) :
    coef φ d j g 0 = mean (kern φ d j g) := by
  rw [coef]
  congr 1
  funext w
  have : eR (ratV (0 : Fin n → ℚ)) w = 1 := eR_eq_one ⟨0, by simp [dotR, ratV]⟩
  rw [this, mul_one]

theorem colAvg_sq {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d : ℕ} (i : Fin n)
    (hd : d + (i : ℕ) + 2 = n) (g : AdelicGL n) {M : ℕ} (hM : 0 < M)
    (hP : PerR M fun y => φ (y, g.2)) (hcusp : mean (kern φ d ((i : ℕ) + 1) g) = 0) :
    ∫⁻ t : UnitAddTorus (Fin n), ‖sA φ d (colGL ((i : ℕ) + 1) ((M : ℝ) • liftT t) * g.1, g.2)‖ₑ ^ 2 =
      ∑' c : {c : Cos (Hj (n := n) (i : ℕ)) // rep c ∈ Hj ((i : ℕ) + 1)},
        ‖sA φ (d + 1) (rep c.1 • g)‖ₑ ^ 2 := by
  set j := (i : ℕ) + 1 with hjdef
  obtain ⟨hK, hKp⟩ := kern_prop hφ (d := d) (j := j) (by omega) (by omega) g hM hP
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hG : Continuous fun x : Fin n → ℝ => kern φ d j g ((M : ℝ) • x) :=
    hK.comp (continuous_const_smul _)
  have e0 : (fun t : UnitAddTorus (Fin n) =>
      ‖sA φ d (colGL j ((M : ℝ) • liftT t) * g.1, g.2)‖ₑ ^ 2) =
      fun t => ‖(fun x => kern φ d j g ((M : ℝ) • x)) (liftT t)‖ₑ ^ 2 := rfl
  rw [e0, lintegral_sq_eq_tsum hG hKp]
  set gm : (Fin n → ℤ) → (Fin n → ℚ) := fun m r => -(m r : ℚ) / M with hgm
  have hinj : Function.Injective gm := by
    intro m m' h
    funext r
    have := congrFun h r
    simp only [gm] at this
    have h2 : (m r : ℚ) = m' r := by
      field_simp at this
      linarith
    exact_mod_cast h2
  set F : (Fin n → ℚ) → ℝ≥0∞ := (Freq i).indicator fun ξ => ‖coef φ d j g ξ‖ₑ ^ 2
  have hA : ∀ m, ‖fco (fun x => kern φ d j g ((M : ℝ) • x)) m‖ₑ ^ 2 = F (gm m) := by
    intro m
    rw [fco_kern_eq hφ (by omega) (by omega) g hM hP m]
    simp only [F]
    by_cases hm : gm m ∈ Freq i
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      simp only [Freq, Set.mem_ofPred_eq, not_and_or, not_forall, not_not] at hm
      rcases hm with ⟨r, hr, hne⟩ | h0
      · have hmr : m r ≠ 0 := by
          intro e
          apply hne
          simp [gm, e]
        rw [← fco_kern_eq hφ (by omega) (by omega) g hM hP m,
          fco_eq_zero_of_inv hKp (r := r) (fun x t => kern_mask g (by
            have := Fin.lt_def.mp hr; omega) M x t) hmr]
        simp
      · have hm0 : (fun r => -(m r : ℚ) / M) = 0 := h0
        rw [hm0, coef_zero, hcusp]
        simp
  have hB : Function.support F ⊆ Set.range gm := by
    intro ξ hξ
    have hmem : ξ ∈ Freq i := by
      by_contra h
      exact hξ (by simp only [F]; exact Set.indicator_of_notMem h _)
    have hc : coef φ d j g ξ ≠ 0 := by
      intro h0
      apply hξ
      simp only [F]
      rw [Set.indicator_of_mem hmem, h0]
      simp
    have hint : ∀ r, ∃ z : ℤ, (M : ℚ) * ξ r = z := by
      intro r
      by_contra hr
      exact hc (mean_char_eq_zero hK hM hKp r hr)
    choose z hz using hint
    refine ⟨fun r => -z r, ?_⟩
    funext r
    simp only [gm]
    push_cast
    rw [← hz r]
    field_simp
  simp_rw [hA]
  rw [hinj.tsum_eq hB, ← tsum_subtype (Freq i) fun ξ => ‖coef φ d j g ξ‖ₑ ^ 2,
    ← (cosFreq i).tsum_eq]
  refine tsum_congr fun c => ?_
  rw [cosFreq_apply, fourier_Hj hφ (d := d) (j := j) (by omega) (by omega) c.2 g]
  have hi : (⟨j - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp [hjdef])
  rw [hi]
  rfl

theorem mean_kern_eq_zero {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hcusp : IsCuspForm φ) {d : ℕ}
    (hd : d + 1 < n) (g : AdelicGL n) : mean (kern φ d (n - 1 - d) g) = 0 := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  obtain ⟨hK, hKp⟩ := kern_prop hφ (d := d) (j := n - 1 - d) (by omega) (by omega) g hM hP
  rw [mean_eq hK hM hKp]
  have e : (fun x => kern φ d (n - 1 - d) g ((M : ℝ) • x)) = fun x =>
      stage M (fun y => φ (y, g.2)) d (colGL (n - 1 - d) ((M : ℝ) • x) * g.1) := by
    funext x
    simp only [kern, sA]
    rw [mstage_eq hM hP (hφ.cont _) d (by omega)]
  rw [e]
  exact torusAvg_stage_col_eq_zero hφ hcusp hd g.2 hM hP g.1

theorem sA_mem {φ : AdelicGL n → ℂ} {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hinv : ∀ h ∈ U, rightFinite h φ = φ) (d : ℕ) (g : AdelicGL n) {u : GL (Fin n) FiniteAdeles}
    (hu : u ∈ U) : sA φ d (g.1, g.2 * u) = sA φ d g := by
  have e : (fun y => φ (y, g.2 * u)) = fun y => φ (y, g.2) := by
    funext y
    exact congrFun (hinv u hu) (y, g.2)
  simp only [sA, e]

theorem continuous_sA {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d : ℕ} (hd : d ≤ n) :
    Continuous (sA φ d) := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, h₀⟩
  obtain ⟨M, hM, hP⟩ := perR_of hφ h₀
  have hopen : IsOpen {h : GL (Fin n) FiniteAdeles | h₀⁻¹ * h ∈ U} :=
    hU.preimage (continuous_const.mul continuous_id)
  have hev : ∀ᶠ g : AdelicGL n in 𝓝 (y₀, h₀),
      stage M (fun y => φ (y, h₀)) d g.1 = sA φ d g := by
    filter_upwards [(isOpen_univ.prod hopen).mem_nhds
      ⟨Set.mem_univ y₀, by simp [U.one_mem]⟩] with g hg
    calc stage M (fun y => φ (y, h₀)) d g.1 = sA φ d (g.1, h₀) := by
          simp only [sA]
          rw [mstage_eq hM hP (hφ.cont h₀) d hd]
      _ = sA φ d (g.1, h₀ * (h₀⁻¹ * g.2)) := (sA_mem hinv d (g.1, h₀) hg.2).symm
      _ = sA φ d g := by simp
  exact ((((inv_stage hM hP (hφ.cont h₀) d hd).cont).comp continuous_fst).continuousAt).congr hev

theorem norm_sA_colGL {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d : ℕ} (hd : d ≤ n) {j : ℕ}
    (hj : n - d ≤ j) (a : Fin n → ℝ) (g : AdelicGL n) :
    ‖sA φ d (colGL j a * g.1, g.2)‖ = ‖sA φ d g‖ := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  have I := inv_stage hM hP (hφ.cont g.2) d hd
  simp only [sA]
  rw [mstage_eq hM hP (hφ.cont g.2) d hd, I.eqv j hj a, norm_mul]
  have : ‖chi j (-a)‖ = 1 := by
    rw [chi, Complex.norm_exp]
    simp
  rw [this, one_mul]

end Selberg.Automorphic.RS
