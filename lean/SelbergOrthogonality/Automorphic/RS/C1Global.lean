module

public import SelbergOrthogonality.Automorphic.RS.WhitCut
public import SelbergOrthogonality.Automorphic.RS.WhitArchTate
public import SelbergOrthogonality.Automorphic.RS.Shift
public import SelbergOrthogonality.Automorphic.Arch.RSKFin
public import SelbergOrthogonality.Automorphic.Arch.WhitU
public import SelbergOrthogonality.Automorphic.RS.KirillovRS
public import SelbergOrthogonality.Automorphic.RS.HunfPair
public import SelbergOrthogonality.Automorphic.RS.GoodBox
public import SelbergOrthogonality.Automorphic.RS.Expansion
public import SelbergOrthogonality.Automorphic.RS.Orth
public import SelbergOrthogonality.Automorphic.RS.WhitFactor
public import SelbergOrthogonality.Automorphic.RS.KirHilb

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped SchwartzMap ComplexOrder
open Selberg.Automorphic.Arch (rsArch iwPt iwMeas lastRowE rhoB continuous_iwPt continuous_wgt
  expDiag blkHom diagGL diagM blkGL_expDiag coe_diagGL)
open Selberg.Automorphic.Measure (Ksub haarK)

namespace Selberg.Automorphic.RS

theorem logPole_of_factor {S : ParameterSystem} {N : ℕ} {I A L : ℝ → ℂ} {K R A1 : ℂ}
    (hK : K ≠ 0) (hR : R ≠ 0) (hA1 : A1 ≠ 0)
    (hI : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * I σ) (𝓝[>] 1) (𝓝 R))
    (hA : Tendsto A (𝓝[>] 1) (𝓝 A1))
    (hfac : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      HasProd (fun p : primesFrom N => rankinFactor S S p σ) (L σ) ∧ I σ = L σ * (K * A σ)) :
    LogPole S S N 1 := by
  have hAne : ∀ᶠ σ : ℝ in 𝓝[>] 1, A σ ≠ 0 := hA.eventually_ne hA1
  have hf : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * L σ) (𝓝[>] 1) (𝓝 (R / (K * A1))) := by
    have h := hI.div (hA.const_mul K) (mul_ne_zero hK hA1)
    refine h.congr' ?_
    filter_upwards [hfac, hAne] with σ hσ hAσ
    simp only [Pi.div_apply]
    rw [hσ.2]
    field_simp
  have hlam : R / (K * A1) ≠ 0 := div_ne_zero hR (mul_ne_zero hK hA1)
  have hlog : Tendsto (fun σ : ℝ => Real.log ‖((σ : ℂ) - 1) * L σ‖) (𝓝[>] 1)
      (𝓝 (Real.log ‖R / (K * A1)‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hlam)).tendsto.comp hf.norm
  have hclose : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      |Real.log ‖((σ : ℂ) - 1) * L σ‖ - Real.log ‖R / (K * A1)‖| < 1 := by
    have := hlog.eventually (Metric.ball_mem_nhds _ one_pos)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  refine ⟨|Real.log ‖R / (K * A1)‖| + 1, ?_⟩
  filter_upwards [hfac, hf.eventually_ne hlam, hclose, self_mem_nhdsWithin] with σ hσ hne hcl hσ1
  have hpos : 0 < σ - 1 := sub_pos.mpr hσ1
  have hn : ‖(σ : ℂ) - 1‖ = σ - 1 := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hL0 : L σ ≠ 0 := fun h => hne (by rw [h, mul_zero])
  refine ⟨L σ, hσ.1, hL0, ?_⟩
  have e : Real.log ‖L σ‖ - ((1 : ℕ) : ℝ) * Real.log (1 / (σ - 1)) =
      Real.log ‖((σ : ℂ) - 1) * L σ‖ := by
    rw [norm_mul, hn, Real.log_mul hpos.ne' (norm_ne_zero_iff.mpr hL0), one_div, Real.log_inv,
      Nat.cast_one, one_mul]
    ring
  rw [e]
  calc |Real.log ‖((σ : ℂ) - 1) * L σ‖|
      ≤ |Real.log ‖((σ : ℂ) - 1) * L σ‖ - Real.log ‖R / (K * A1)‖| +
          |Real.log ‖R / (K * A1)‖| := by
        have := abs_add_le (Real.log ‖((σ : ℂ) - 1) * L σ‖ - Real.log ‖R / (K * A1)‖)
          (Real.log ‖R / (K * A1)‖)
        simpa using this
    _ ≤ |Real.log ‖R / (K * A1)‖| + 1 := by linarith

def archF {r : ℕ} (W : GL (Fin (r + 1)) ℝ → ℂ) (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) (s : ℂ)
    (p : (Fin (r + 1) → ℝ) × Selberg.Automorphic.Measure.Ksub (r + 1)) : ℂ :=
  W (iwPt p) * starRingEnd ℂ (W (iwPt p)) * Φ (lastRowE (iwPt p)) *
    Complex.exp (s * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))

theorem rsArch_eq_archF {r : ℕ} (W : GL (Fin (r + 1)) ℝ → ℂ)
    (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ) (s : ℂ) :
    rsArch r s W W Φ = ∫ p, archF W Φ s p ∂iwMeas (r + 1) := rfl

theorem continuous_lastRowE {r : ℕ} : Continuous fun g : GL (Fin (r + 1)) ℝ => lastRowE g :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (r + 1) => ℝ)).comp
    (continuous_pi fun j => Continuous.matrix_elem Units.continuous_val (Fin.last r) j)

theorem continuous_archF {r : ℕ} {W : GL (Fin (r + 1)) ℝ → ℂ}
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hW : Continuous W) (hΦ : Continuous Φ) (s : ℂ) :
    Continuous (archF W Φ s) :=
  ((((hW.comp (continuous_iwPt _)).mul
    (Complex.continuous_conj.comp (hW.comp (continuous_iwPt _)))).mul
      (hΦ.comp (continuous_lastRowE.comp (continuous_iwPt _))))).mul (continuous_wgt (r + 1) s)

theorem norm_archF {r : ℕ} {W : GL (Fin (r + 1)) ℝ → ℂ}
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (σ : ℝ) (p) :
    ‖archF W Φ σ p‖ = ‖W (iwPt p)‖ ^ 2 * ‖Φ (lastRowE (iwPt p))‖ *
      Real.exp (σ * (∑ i, p.1 i) - rhoB p.1) := by
  rw [archF, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp, sq]
  congr 2
  simp [Complex.mul_re]

theorem exp_mul_le_add {x σ σ₀ : ℝ} (h1 : 1 ≤ σ) (h2 : σ ≤ σ₀) (c : ℝ) :
    Real.exp (σ * x - c) ≤ Real.exp (1 * x - c) + Real.exp (σ₀ * x - c) := by
  rcases le_total x 0 with hx | hx
  · have : Real.exp (σ * x - c) ≤ Real.exp (1 * x - c) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (σ₀ * x - c)]
  · have : Real.exp (σ * x - c) ≤ Real.exp (σ₀ * x - c) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (1 * x - c)]

theorem rsArch_tendsto_one' {r : ℕ} {W : GL (Fin (r + 1)) ℝ → ℂ}
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hW : Continuous W) (hΦ : Continuous Φ)
    (h1 : Integrable (archF W Φ 1) (iwMeas (r + 1))) {σ₀ : ℝ} (hσ₀1' : 1 < σ₀)
    (h0 : Integrable (archF W Φ σ₀) (iwMeas (r + 1))) :
    Tendsto (fun σ : ℝ => rsArch r σ W W Φ) (𝓝[>] 1) (𝓝 (rsArch r 1 W W Φ)) := by
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 1, σ < σ₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hσ₀1')
  simp only [rsArch_eq_archF]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖archF W Φ 1 p‖ + ‖archF W Φ σ₀ p‖)
    (Eventually.of_forall fun σ => (continuous_archF hW hΦ _).aestronglyMeasurable) ?_
    (h1.norm.add h0.norm) (ae_of_all _ fun p => ?_)
  · filter_upwards [hsmall, self_mem_nhdsWithin] with σ hσ hσ1
    refine ae_of_all _ fun p => ?_
    have hσ1' : (1 : ℝ) < σ := hσ1
    rw [norm_archF]
    have e1 := norm_archF (W := W) (Φ := Φ) 1 p
    have e0 := norm_archF (W := W) (Φ := Φ) σ₀ p
    rw [Complex.ofReal_one] at e1
    rw [e1, e0]
    have hb := exp_mul_le_add hσ1'.le hσ.le (x := ∑ i, p.1 i) (rhoB p.1)
    have ha : 0 ≤ ‖W (iwPt p)‖ ^ 2 * ‖Φ (lastRowE (iwPt p))‖ := by positivity
    nlinarith
  · have hc : Continuous fun σ : ℝ => archF W Φ σ p := by
      unfold archF
      fun_prop
    exact ((hc.tendsto 1).mono_left nhdsWithin_le_nhds).trans (by simp)

theorem rsArch_tendsto_one {r : ℕ} {W : GL (Fin (r + 1)) ℝ → ℂ}
    {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ} (hW : Continuous W) (hΦ : Continuous Φ)
    (h1 : Integrable (archF W Φ 1) (iwMeas (r + 1)))
    (hne : ∀ᶠ σ : ℝ in 𝓝[>] 1, rsArch r σ W W Φ ≠ 0) :
    Tendsto (fun σ : ℝ => rsArch r σ W W Φ) (𝓝[>] 1) (𝓝 (rsArch r 1 W W Φ)) := by
  obtain ⟨σ₀, hσ₀, hσ₀1⟩ := (hne.and self_mem_nhdsWithin).exists
  exact rsArch_tendsto_one' hW hΦ h1 hσ₀1 (Integrable.of_integral_ne_zero hσ₀)

section Shear

variable {r : ℕ}

def shear (a : Fin r → ℝ) (t : ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => a i + t) t

theorem expDiag_shear (a : Fin r → ℝ) (t : ℝ) :
    ((expDiag (shear a t) : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      Real.exp t • ((Arch.blkGL r 1 (expDiag a) : GL (Fin (r + 1)) ℝ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
  rw [blkGL_expDiag, coe_diagGL]
  ext i j
  change Matrix.diagonal (fun i => Real.exp (shear a t i)) i j =
    Real.exp t * Matrix.diagonal (fun i => Real.exp (Fin.snoc (α := fun _ => ℝ) a 0 i)) i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, shear]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [Real.exp_add, mul_comm]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem sum_shear (a : Fin r → ℝ) (t : ℝ) : ∑ i, shear a t i = ∑ i, a i + (r + 1) * t := by
  rw [Fin.sum_univ_castSucc]
  simp only [shear, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem rhoB_shear (a : Fin r → ℝ) (t : ℝ) : rhoB (shear a t) = rhoB a + ∑ i, a i := by
  unfold rhoB
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (f := fun j => if _ < j then _ else _)]
  have h1 : ∀ i j : Fin r, (if i.castSucc < j.castSucc then shear a t i.castSucc - shear a t j.castSucc
      else 0) = if i < j then a i - a j else 0 := fun i j => by
    simp only [shear, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
    split_ifs <;> ring
  have h2 : ∀ i : Fin r, (if i.castSucc < Fin.last r then shear a t i.castSucc - shear a t (Fin.last r)
      else 0) = a i := fun i => by
    simp [shear, Fin.castSucc_lt_last]
  have h3 : ∀ j : Fin r, (if Fin.last r < j.castSucc then shear a t (Fin.last r) - shear a t j.castSucc
      else 0) = 0 := fun j => by
    simp [not_lt.mpr (Fin.castSucc_lt_last j).le]
  simp only [h1, h2, h3, lt_irrefl, ite_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]

theorem lintegral_shear {F : (Fin (r + 1) → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ t : ℝ, ∫⁻ a : Fin r → ℝ, F (shear a t) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
  have hp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)).symm
  have he : ∀ q : ℝ × (Fin r → ℝ), e.symm q = Fin.snoc (α := fun _ => ℝ) q.2 q.1 := fun q => by
    show Fin.insertNth (α := fun _ => ℝ) (Fin.last r) q.1 q.2 = _
    exact Fin.insertNth_last' _ _
  rw [← hp.lintegral_comp_emb e.symm.measurableEmbedding F,
    lintegral_prod (fun q => F (e.symm q)) (hF.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_add_right_eq_self (μ := (volume : Measure (Fin r → ℝ)))
    (fun a => F (e.symm (t, a))) (fun _ => t)]
  refine lintegral_congr fun a => ?_
  rw [he]
  rfl

theorem norm_lastRowE_of_mem {k : GL (Fin (r + 1)) ℝ} (hk : k ∈ Ksub (r + 1)) :
    ‖lastRowE k‖ = 1 := by
  have hk' : (k : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) *
      Matrix.transpose (k : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = 1 :=
    mul_eq_one_comm.mp hk
  have h := congrFun (congrFun hk' (Fin.last r)) (Fin.last r)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  rw [EuclideanSpace.norm_eq]
  simp only [lastRowE, Real.norm_eq_abs, sq_abs]
  rw [show ∑ j, (k : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (Fin.last r) j ^ 2 = 1 by
    rw [← h]; exact Finset.sum_congr rfl fun j _ => sq _, Real.sqrt_one]

theorem lastRowE_shear (a : Fin r → ℝ) (t : ℝ) (k : GL (Fin (r + 1)) ℝ) :
    lastRowE (expDiag (shear a t) * k) = Real.exp t • lastRowE k := by
  ext j
  simp only [lastRowE, PiLp.smul_apply, smul_eq_mul, Units.val_mul]
  change (Matrix.diagonal (fun i => Real.exp (shear a t i)) *
    (k : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) (Fin.last r) j = _
  rw [Matrix.diagonal_mul]
  simp [shear]

theorem exists_schwartz_ray (Φ : 𝓢(EuclideanSpace ℝ (Fin (r + 1)), ℂ)) :
    ∃ A : ENNReal, A ≠ ⊤ ∧ ∀ v : EuclideanSpace ℝ (Fin (r + 1)), ‖v‖ = 1 →
      ∫⁻ t : ℝ, ‖Φ (Real.exp t • v)‖ₑ * ENNReal.ofReal (Real.exp ((r + 1) * t)) ≤ A := by
  set s0 := SchwartzMap.seminorm ℝ 0 0 Φ
  set s1 := SchwartzMap.seminorm ℝ (r + 2) 0 Φ
  have hint : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) :=
      (integrableOn_exp_Iic 0).congr_fun (fun t ht => by
        simp [abs_of_nonpos (show t ≤ 0 from ht)]) measurableSet_Iic
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht => by
        simp [abs_of_pos (show 0 < t from ht)]) measurableSet_Ioi
    have := h1.union h2
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨ENNReal.ofReal (s0 + s1) * ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-|t|)),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => (Real.exp_pos _).le)).mp hint.2).ne,
      fun v hv => ?_⟩
  rw [← lintegral_const_mul _ (show Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-|t|)) from
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg).measurable)]
  refine lintegral_mono fun t => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul
    (add_nonneg (by positivity) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : ‖Real.exp t • v‖ = Real.exp t := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  have b0 : ‖Φ (Real.exp t • v)‖ ≤ s0 := SchwartzMap.norm_le_seminorm ℝ Φ _
  have b1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ Φ (r + 2) (Real.exp t • v)
  rw [hn] at b1
  have hs0 : 0 ≤ s0 := apply_nonneg _ _
  have hs1 : 0 ≤ s1 := apply_nonneg _ _
  have hΦ0 : 0 ≤ ‖Φ (Real.exp t • v)‖ := norm_nonneg _
  rcases le_total t 0 with ht | ht
  · have e1 : Real.exp ((r + 1) * t) ≤ Real.exp (-|t|) := by
      rw [abs_of_nonpos ht, neg_neg]
      exact Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg r])
    calc ‖Φ (Real.exp t • v)‖ * Real.exp ((r + 1) * t) ≤ s0 * Real.exp (-|t|) :=
          mul_le_mul b0 e1 (Real.exp_pos _).le hs0
      _ ≤ (s0 + s1) * Real.exp (-|t|) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have e2 : Real.exp t ^ (r + 2) = Real.exp ((r + 1) * t) * Real.exp t := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have key : ‖Φ (Real.exp t • v)‖ * Real.exp ((r + 1) * t) ≤ s1 * Real.exp (-|t|) := by
      rw [e2] at b1
      rw [abs_of_nonneg ht]
      have h3 : ‖Φ (Real.exp t • v)‖ * Real.exp ((r + 1) * t) =
          (Real.exp ((r + 1) * t) * Real.exp t * ‖Φ (Real.exp t • v)‖) * Real.exp (-t) := by
        rw [Real.exp_neg]
        field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_right b1 (Real.exp_pos _).le
    calc _ ≤ s1 * Real.exp (-|t|) := key
      _ ≤ (s0 + s1) * Real.exp (-|t|) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

def CenUnit {r : ℕ} (W : GL (Fin (r + 1)) ℝ → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ g g' : GL (Fin (r + 1)) ℝ,
    (g' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = c • (g : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →
      ‖W g'‖ = ‖W g‖

theorem enorm_archF_shear {W : GL (Fin (r + 1)) ℝ → ℂ} {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ}
    (hcen : CenUnit W) (a : Fin r → ℝ) (t : ℝ) (k : Ksub (r + 1)) :
    ‖archF W Φ 1 (shear a t, k)‖ₑ =
      ‖W (Arch.blkGL r 1 (expDiag a) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB a)) *
        (‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
          ENNReal.ofReal (Real.exp ((r + 1) * t))) := by
  have hiw : iwPt (shear a t, k) = expDiag (shear a t) * (k : GL (Fin (r + 1)) ℝ) := rfl
  have hW' : ‖W (iwPt (shear a t, k))‖ = ‖W (Arch.blkGL r 1 (expDiag a) * k)‖ :=
    hcen (Real.exp t) (Real.exp_pos t) _ _ (by
      rw [hiw, Units.val_mul, expDiag_shear, Units.val_mul, smul_mul_assoc])
  have hn := norm_archF (W := W) (Φ := Φ) 1 (shear a t, k)
  rw [Complex.ofReal_one] at hn
  calc ‖archF W Φ 1 (shear a t, k)‖ₑ = ENNReal.ofReal (‖W (Arch.blkGL r 1 (expDiag a) * k)‖ ^ 2 *
        Real.exp (-rhoB a) * (‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ *
          Real.exp ((r + 1) * t))) := by
        rw [← ofReal_norm, hn, hW', hiw, lastRowE_shear, sum_shear, rhoB_shear]
        congr 1
        have e : 1 * (∑ i, a i + (r + 1) * t) - (rhoB a + ∑ i, a i) = -rhoB a + (r + 1) * t := by
          ring
        rw [e, Real.exp_add]
        ring
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ofReal_norm]

theorem integrable_archF_one {W : GL (Fin (r + 1)) ℝ → ℂ}
    {Φ : 𝓢(EuclideanSpace ℝ (Fin (r + 1)), ℂ)} (hW : Continuous W) (hcen : CenUnit W)
    (hC1 : ∫⁻ q : (Fin r → ℝ) × Ksub (r + 1), ‖W (Arch.blkGL r 1 (expDiag q.1) * q.2)‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂((volume : Measure (Fin r → ℝ)).prod (haarK (r + 1)))
        ≠ ⊤) :
    Integrable (archF W Φ 1) (iwMeas (r + 1)) := by
  refine ⟨(continuous_archF hW Φ.continuous 1).aestronglyMeasurable, ?_⟩
  obtain ⟨A, hA, hAb⟩ := exists_schwartz_ray Φ
  set G : Ksub (r + 1) → (Fin r → ℝ) → ENNReal := fun k a =>
    ‖W (Arch.blkGL r 1 (expDiag a) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB a)) with hG
  have hGc : Measurable fun q : (Fin r → ℝ) × Ksub (r + 1) => G q.2 q.1 := by
    have h1 : Continuous fun q : (Fin r → ℝ) × Ksub (r + 1) =>
        Arch.blkGL r 1 (expDiag q.1) * (q.2 : GL (Fin (r + 1)) ℝ) :=
      ((Arch.continuous_blkGL r 1).comp ((Arch.continuous_expDiag r).comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact ((hW.comp h1).enorm.measurable.pow_const 2).mul (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((Arch.continuous_rhoB r).comp continuous_fst).neg)).measurable
  have hFc : Continuous fun p : (Fin (r + 1) → ℝ) × Ksub (r + 1) => ‖archF W Φ 1 p‖ₑ :=
    (continuous_archF hW Φ.continuous 1).enorm
  have key : ∀ k : Ksub (r + 1), ∫⁻ x, ‖archF W Φ 1 (x, k)‖ₑ ≤ A * ∫⁻ a, G k a := by
    intro k
    have hYm : Measurable fun t : ℝ => ‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
        ENNReal.ofReal (Real.exp ((r + 1) * t)) := by
      exact ((Φ.continuous.comp (Real.continuous_exp.smul continuous_const)).enorm).measurable.mul
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
          continuous_id))).measurable
    rw [lintegral_shear (F := fun x => ‖archF W Φ 1 (x, k)‖ₑ)
      (hFc.comp (continuous_id.prodMk continuous_const)).measurable]
    simp only [enorm_archF_shear hcen]
    calc ∫⁻ t : ℝ, ∫⁻ a : Fin r → ℝ, G k a * (‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
          ENNReal.ofReal (Real.exp ((r + 1) * t)))
        = ∫⁻ t : ℝ, (∫⁻ a, G k a) * (‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
          ENNReal.ofReal (Real.exp ((r + 1) * t))) := by
          refine lintegral_congr fun t => ?_
          exact lintegral_mul_const' _ _ (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top)
      _ = (∫⁻ a, G k a) * ∫⁻ t : ℝ, ‖Φ (Real.exp t • lastRowE (k : GL (Fin (r + 1)) ℝ))‖ₑ *
          ENNReal.ofReal (Real.exp ((r + 1) * t)) := lintegral_const_mul _ hYm
      _ ≤ (∫⁻ a, G k a) * A := by gcongr; exact hAb _ (norm_lastRowE_of_mem k.2)
      _ = A * ∫⁻ a, G k a := mul_comm _ _
  have hiw : iwMeas (r + 1) = (volume : Measure (Fin (r + 1) → ℝ)).prod (haarK (r + 1)) := rfl
  calc ∫⁻ p, ‖archF W Φ 1 p‖ₑ ∂iwMeas (r + 1)
      = ∫⁻ k, ∫⁻ x, ‖archF W Φ 1 (x, k)‖ₑ ∂volume ∂haarK (r + 1) := by
        rw [hiw, lintegral_prod_symm _ hFc.aemeasurable]
    _ ≤ ∫⁻ k, A * (∫⁻ a, G k a) ∂haarK (r + 1) := lintegral_mono key
    _ = A * ∫⁻ k, (∫⁻ a, G k a) ∂haarK (r + 1) := lintegral_const_mul' _ _ hA
    _ = A * ∫⁻ q : (Fin r → ℝ) × Ksub (r + 1), G q.2 q.1
          ∂((volume : Measure (Fin r → ℝ)).prod (haarK (r + 1))) := by
        rw [lintegral_prod_symm _ hGc.aemeasurable]
    _ < ⊤ := ENNReal.mul_lt_top hA.lt_top hC1.lt_top

theorem blkHom_transpose (A : Matrix (Fin r) (Fin r) ℝ) :
    blkHom r 1 (Matrix.transpose A) = Matrix.transpose (blkHom r 1 A) := by
  simp only [blkHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply,
    Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one]

def blkK (k : Ksub r) : Ksub (r + 1) :=
  ⟨Arch.blkGL r 1 k, by
    show Matrix.transpose (blkHom r 1 ((k : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) *
      blkHom r 1 ((k : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1
    rw [← blkHom_transpose, ← map_mul, k.2, map_one]⟩

theorem c1_avg {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : Continuous W) {C : ENNReal}
    (hC : ∀ k : Ksub (r + 1), ∫⁻ q, ‖W (Arch.blkGL r 1 (iwPt q) * k)‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂iwMeas r ≤ C) :
    ∫⁻ q : (Fin r → ℝ) × Ksub (r + 1), ‖W (Arch.blkGL r 1 (expDiag q.1) * q.2)‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂((volume : Measure (Fin r → ℝ)).prod (haarK (r + 1)))
        ≤ C := by
  set G : Ksub (r + 1) → (Fin r → ℝ) → ENNReal := fun k a =>
    ‖W (Arch.blkGL r 1 (expDiag a) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB a)) with hG
  have hGm : ∀ g : (Fin r → ℝ) × Ksub (r + 1) → GL (Fin (r + 1)) ℝ, Continuous g →
      Measurable fun q => ‖W (g q)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB q.1)) := fun g hg =>
    ((hW.comp hg).enorm.measurable.pow_const 2).mul (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((Arch.continuous_rhoB r).comp continuous_fst).neg)).measurable
  have hcE : Continuous fun a : Fin r → ℝ => Arch.blkGL r 1 (expDiag a) :=
    (Arch.continuous_blkGL r 1).comp (Arch.continuous_expDiag r)
  have hGq : Measurable fun q : (Fin r → ℝ) × Ksub (r + 1) => G q.2 q.1 :=
    hGm _ ((hcE.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have hinv : ∀ k' : Ksub r, ∫⁻ k, ∫⁻ a, G k a ∂volume ∂haarK (r + 1) =
      ∫⁻ k, ∫⁻ a, G (blkK k' * k) a ∂volume ∂haarK (r + 1) := fun k' =>
    (lintegral_mul_left_eq_self (fun k => ∫⁻ a, G k a ∂volume) (blkK k')).symm
  have hcK : Continuous fun k : Ksub r => (blkK k : GL (Fin (r + 1)) ℝ) :=
    (Arch.continuous_blkGL r 1).comp continuous_subtype_val
  have hm3 : Measurable fun z : Ksub r × Ksub (r + 1) => ∫⁻ a, G (blkK z.1 * z.2) a ∂volume := by
    have : Measurable fun w : (Fin r → ℝ) × (Ksub r × Ksub (r + 1)) =>
        G (blkK w.2.1 * w.2.2) w.1 :=
      ((hW.comp ((hcE.comp continuous_fst).mul ((hcK.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).enorm.measurable.pow_const
          2).mul (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
            ((Arch.continuous_rhoB r).comp continuous_fst).neg)).measurable
    exact this.lintegral_prod_left'
  calc ∫⁻ q : (Fin r → ℝ) × Ksub (r + 1), G q.2 q.1
          ∂((volume : Measure (Fin r → ℝ)).prod (haarK (r + 1)))
      = ∫⁻ k, ∫⁻ a, G k a ∂volume ∂haarK (r + 1) := lintegral_prod_symm _ hGq.aemeasurable
    _ = ∫⁻ k' : Ksub r, ∫⁻ k, ∫⁻ a, G k a ∂volume ∂haarK (r + 1) ∂haarK r := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k' : Ksub r, ∫⁻ k, ∫⁻ a, G (blkK k' * k) a ∂volume ∂haarK (r + 1) ∂haarK r :=
        lintegral_congr fun k' => hinv k'
    _ = ∫⁻ k, ∫⁻ k' : Ksub r, ∫⁻ a, G (blkK k' * k) a ∂volume ∂haarK r ∂haarK (r + 1) :=
        lintegral_lintegral_swap hm3.aemeasurable
    _ = ∫⁻ k, ∫⁻ q, ‖W (Arch.blkGL r 1 (iwPt q) * k)‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂iwMeas r ∂haarK (r + 1) := by
        refine lintegral_congr fun k => ?_
        have hm4 : Measurable fun q : (Fin r → ℝ) × Ksub r =>
            ‖W (Arch.blkGL r 1 (iwPt q) * k)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-rhoB q.1)) :=
          ((hW.comp (((Arch.continuous_blkGL r 1).comp (Arch.continuous_iwPt r)).mul
            continuous_const)).enorm.measurable.pow_const 2).mul (ENNReal.continuous_ofReal.comp
              (Real.continuous_exp.comp ((Arch.continuous_rhoB r).comp continuous_fst).neg)).measurable
        rw [show iwMeas r = (volume : Measure (Fin r → ℝ)).prod (haarK r) from rfl,
          lintegral_prod_symm _ hm4.aemeasurable]
        refine lintegral_congr fun k' => lintegral_congr fun a => ?_
        simp only [hG, blkK, iwPt, map_mul, mul_assoc]
        rfl
    _ ≤ ∫⁻ k, C ∂haarK (r + 1) := lintegral_mono fun k => hC k
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

theorem c1_kdom {U : Submodule ℂ (GL (Fin (r + 1)) ℝ → ℂ)} [FiniteDimensional ℂ U]
    (hc : ∀ W ∈ U, Continuous W)
    (hK : ∀ κ : Ksub (r + 1), ∀ V ∈ U, (fun x => V (x * (κ : GL (Fin (r + 1)) ℝ))) ∈ U)
    (hI : ∀ W ∈ U, ∫⁻ q, ‖W (Arch.blkGL r 1 (iwPt q))‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂iwMeas r ≠ ⊤)
    {W : GL (Fin (r + 1)) ℝ → ℂ} (hW : W ∈ U) :
    ∃ G : (Fin r → ℝ) × Ksub r → ENNReal, Measurable G ∧ ∫⁻ q, G q ∂iwMeas r ≠ ⊤ ∧
      ∀ k : Ksub (r + 1), ∀ q, ‖W (Arch.blkGL r 1 (iwPt q) * k)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-rhoB q.1)) ≤ G q := by
  set b := Module.finBasis ℂ U
  set m := Module.finrank ℂ U
  set c : Ksub (r + 1) → Fin m → ℂ := fun κ =>
    b.equivFun ⟨fun x => W (x * (κ : GL (Fin (r + 1)) ℝ)), hK κ W hW⟩ with hcdef
  have hcc : Continuous c := by
    have h1 : Continuous fun κ : Ksub (r + 1) =>
        (⟨fun x => W (x * (κ : GL (Fin (r + 1)) ℝ)), hK κ W hW⟩ : U) :=
      (continuous_pi fun x => (hc W hW).comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
    exact (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap).comp h1
  have hsum : ∀ κ : Ksub (r + 1), (fun x => W (x * (κ : GL (Fin (r + 1)) ℝ))) =
      ∑ j, c κ j • ((b j : U) : GL (Fin (r + 1)) ℝ → ℂ) := fun κ => by
    have h := congrArg Subtype.val (b.sum_equivFun ⟨fun x => W (x * (κ : GL (Fin (r + 1)) ℝ)),
      hK κ W hW⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcc.continuousOn
  set B' := max B 0
  set F : Fin m → (Fin r → ℝ) × Ksub r → ENNReal := fun j q =>
    ‖((b j : U) : GL (Fin (r + 1)) ℝ → ℂ) (Arch.blkGL r 1 (iwPt q))‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1))
  have hFm : ∀ j, Measurable (F j) := fun j =>
    (((hc _ (b j).2).comp ((Arch.continuous_blkGL r 1).comp
      (Arch.continuous_iwPt r))).enorm.measurable.pow_const 2).mul (ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp ((Arch.continuous_rhoB r).comp continuous_fst).neg)).measurable
  refine ⟨fun q => ENNReal.ofReal (m * B' ^ 2) * ∑ j, F j q,
    measurable_const.mul (Finset.measurable_sum _ fun j _ => hFm j), ?_, fun k q => ?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => hFm j]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun j _ => hI _ (b j).2)
  show _ ≤ ENNReal.ofReal (m * B' ^ 2) * ∑ j, F j q
  have hk := congrFun (hsum k) (Arch.blkGL r 1 (iwPt q))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
  rw [hk]
  have hb : ∀ j, ‖c k j‖ ≤ B' := fun j =>
    ((norm_le_pi_norm (c k) j).trans (hB k (Set.mem_univ _))).trans (le_max_left _ _)
  set a : Fin m → ℝ := fun j => ‖((b j : U) : GL (Fin (r + 1)) ℝ → ℂ) (Arch.blkGL r 1 (iwPt q))‖
  have h1 : ‖∑ j, c k j * ((b j : U) : GL (Fin (r + 1)) ℝ → ℂ) (Arch.blkGL r 1 (iwPt q))‖ ≤
      ∑ j, B' * a j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
  have h2 : (∑ j, B' * a j) ^ 2 ≤ m * ∑ j, (B' * a j) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => B' * a j)
    simpa [m] using this
  have h3 : ‖∑ j, c k j * ((b j : U) : GL (Fin (r + 1)) ℝ → ℂ) (Arch.blkGL r 1 (iwPt q))‖ ^ 2 ≤
      m * B' ^ 2 * ∑ j, a j ^ 2 := by
    calc _ ≤ (∑ j, B' * a j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ m * ∑ j, (B' * a j) ^ 2 := h2
      _ = m * B' ^ 2 * ∑ j, a j ^ 2 := by
        rw [mul_assoc, Finset.mul_sum (s := Finset.univ) (a := B' ^ 2)]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
  have hp : 0 ≤ Real.exp (-rhoB q.1) := (Real.exp_pos _).le
  calc ‖∑ j, c k j * ((b j : U) : GL (Fin (r + 1)) ℝ → ℂ) (Arch.blkGL r 1 (iwPt q))‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-rhoB q.1))
      = ENNReal.ofReal (‖∑ j, c k j * ((b j : U) : GL (Fin (r + 1)) ℝ → ℂ)
          (Arch.blkGL r 1 (iwPt q))‖ ^ 2 * Real.exp (-rhoB q.1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (m * B' ^ 2 * ∑ j, a j ^ 2 * Real.exp (-rhoB q.1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hp
    _ = ENNReal.ofReal (m * B' ^ 2) * ∑ j, F j q := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
          (fun j _ => by positivity)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Shear

section C1V

variable {r : ℕ}

theorem cenUnit_whit {τ : ℝ} {ψ : AdelicGL (r + 1) → ℂ} (hτ : UnitCentral τ ψ)
    (gf : GL (Fin (r + 1)) FiniteAdeles) : CenUnit fun y => whit ψ (y, gf) := by
  intro c hc g g' e
  have h := whit_pair_central hτ hτ gf gf c hc g g' e
  rw [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, one_mul,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖whit ψ (g', gf)‖ ^ 2 = ‖whit ψ (g, gf)‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

def whitLin {V : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hV : ∀ ψ ∈ V, WhitOK ψ)
    (gf : GL (Fin (r + 1)) FiniteAdeles) : V →ₗ[ℂ] (GL (Fin (r + 1)) ℝ → ℂ) where
  toFun x := fun y => whit (x : AdelicGL (r + 1) → ℂ) (y, gf)
  map_add' x x' := funext fun y => whit_add (hV _ x.2) (hV _ x'.2) (y, gf)
  map_smul' c x := funext fun y => whit_smul (hV _ x.2) c (y, gf)

theorem c1_dom_of_V {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    {τ : ℝ} {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hC1 : ∀ ψ ∈ V, UnitCentral τ ψ →
      (∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt ψ (pr v) (β (pr v))) →
      Integrable (fun p : (Fin r → ℝ) × Ksub r =>
        ‖whit ψ (Arch.blkGL r 1 (iwPt p), 1)‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas r))
    {ψ : AdelicGL (r + 1) → ℂ} (hψ : ψ ∈ V) (hτ : UnitCentral τ ψ)
    (hE : ∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt ψ (pr v) (β (pr v))) :
    ∃ G : (Fin r → ℝ) × Ksub r → ENNReal, Measurable G ∧ ∫⁻ q, G q ∂iwMeas r ≠ ⊤ ∧
      ∀ k : Ksub (r + 1), ∀ q, ‖whit ψ (Arch.blkGL r 1 (iwPt q) * k, 1)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-rhoB q.1)) ≤ G q := by
  have hV : ∀ χ ∈ V, WhitOK χ := fun χ hχ => (hVW.1 χ hχ).whitOK
  set gf : GL (Fin (r + 1)) FiniteAdeles := 1
  set A : Submodule ℂ (AdelicGL (r + 1) → ℂ) :=
    Submodule.span ℂ {χ | ∃ k : GL (Fin (r + 1)) ℝ, IsOrthogonal k ∧ χ = rightReal k ψ} with hAdef
  have hAE : ∀ χ ∈ A, UnitCentral τ χ ∧
      ∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt χ (pr v) (β (pr v)) := by
    intro χ hχ
    induction hχ using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, -, rfl⟩ := hf
      exact ⟨hτ.rightReal k, fun v hv => exactAt_rightReal (hE v hv) k⟩
    | zero => exact ⟨UnitCentral.zero τ, fun _ _ => ExactAt.zero⟩
    | add f f' _ _ hf hf' =>
      exact ⟨hf.1.add hf'.1, fun v hv => ExactAt.add (hf.2 v hv) (hf'.2 v hv)⟩
    | smul c f _ hf => exact ⟨hf.1.smul c, fun v hv => ExactAt.smul (hf.2 v hv) c⟩
  have hAfd : FiniteDimensional ℂ A := (hVW.1 ψ hψ).kFinite
  have hAV : A ≤ V := Submodule.span_le.mpr fun _ ⟨k, hk, e⟩ => e ▸ hVW.2.1.2.1 ψ hψ k hk
  have hAst : ∀ χ ∈ A, ∀ k : GL (Fin (r + 1)) ℝ, IsOrthogonal k → rightReal k χ ∈ A := by
    intro χ hχ k hk
    induction hχ using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k', hk', rfl⟩ := hf
      exact Submodule.subset_span ⟨k * k', Reduce.isOrthogonal_mul hk' hk,
        Reduce.rightReal_rightReal k' k ψ⟩
    | zero => exact (show rightReal k (0 : AdelicGL (r + 1) → ℂ) = 0 from rfl) ▸ A.zero_mem
    | add f f' _ _ hf hf' =>
      exact (show rightReal k (f + f') = rightReal k f + rightReal k f' from rfl) ▸ A.add_mem hf hf'
    | smul c f _ hf =>
      exact (show rightReal k (c • f) = c • rightReal k f from rfl) ▸ A.smul_mem c hf
  set f := whitLin hV gf
  set A' : Submodule ℂ V := A.comap V.subtype
  have hA'fd : FiniteDimensional ℂ A' := by
    have hle : A'.map V.subtype ≤ A := Submodule.map_comap_le _ _
    have : FiniteDimensional ℂ (A'.map V.subtype) := Submodule.finiteDimensional_of_le hle
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective V.subtype V.injective_subtype A').symm
  set U := A'.map f
  have hUfd : FiniteDimensional ℂ U := inferInstance
  have hmemU : ∀ x : V, (x : AdelicGL (r + 1) → ℂ) ∈ A →
      (fun y => whit (x : AdelicGL (r + 1) → ℂ) (y, gf)) ∈ U := fun x hx =>
    Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hc : ∀ W ∈ U, Continuous W := by
    rintro W hW
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hW
    exact (continuous_whit (hV _ x.2)).comp (continuous_id.prodMk continuous_const)
  have hK : ∀ κ : Ksub (r + 1), ∀ V' ∈ U,
      (fun x => V' (x * (κ : GL (Fin (r + 1)) ℝ))) ∈ U := by
    rintro κ V' hV'
    obtain ⟨x, hxA, rfl⟩ := Submodule.mem_map.mp hV'
    have e := Arch.whit_rightReal (hV _ x.2) (κ : GL (Fin (r + 1)) ℝ) gf
    have hmem : rightReal (κ : GL (Fin (r + 1)) ℝ) (x : AdelicGL (r + 1) → ℂ) ∈ V :=
      hVW.2.1.2.1 _ x.2 _ κ.2
    have := hmemU ⟨_, hmem⟩ (hAst _ hxA _ κ.2)
    rw [show (fun y => whit (rightReal (κ : GL (Fin (r + 1)) ℝ) (x : AdelicGL (r + 1) → ℂ))
      (y, gf)) = _ from e] at this
    exact this
  have hI : ∀ W ∈ U, ∫⁻ q, ‖W (Arch.blkGL r 1 (iwPt q))‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂iwMeas r ≠ ⊤ := by
    rintro W hW
    obtain ⟨x, hxA, rfl⟩ := Submodule.mem_map.mp hW
    have h := (hC1 _ x.2 (hAE _ hxA).1 (hAE _ hxA).2).2
    refine ne_top_of_le_ne_top h.ne (le_of_eq (lintegral_congr fun q => ?_))
    have hnn : 0 ≤ ‖whit (x : AdelicGL (r + 1) → ℂ) (Arch.blkGL r 1 (iwPt q), gf)‖ ^ 2 *
        Real.exp (-rhoB q.1) := by positivity
    show ‖whit (x : AdelicGL (r + 1) → ℂ) (Arch.blkGL r 1 (iwPt q), gf)‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) = ‖‖whit (x : AdelicGL (r + 1) → ℂ)
        (Arch.blkGL r 1 (iwPt q), gf)‖ ^ 2 * Real.exp (-rhoB q.1)‖ₑ
    rw [← ofReal_norm (‖_‖ ^ 2 * _), Real.norm_of_nonneg hnn,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hWU : (fun y => whit ψ (y, gf)) ∈ U := by
    refine hmemU ⟨ψ, hψ⟩ (Submodule.subset_span ⟨1, ?_, ?_⟩)
    · show Matrix.transpose (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) * 1 = 1
      simp
    · funext g
      simp [rightReal]
  exact c1_kdom hc hK hI hWU

theorem c1_lint_of_V {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    {τ : ℝ} {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hC1 : ∀ ψ ∈ V, UnitCentral τ ψ →
      (∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt ψ (pr v) (β (pr v))) →
      Integrable (fun p : (Fin r → ℝ) × Ksub r =>
        ‖whit ψ (Arch.blkGL r 1 (iwPt p), 1)‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas r))
    {ψ : AdelicGL (r + 1) → ℂ} (hψ : ψ ∈ V) (hτ : UnitCentral τ ψ)
    (hE : ∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt ψ (pr v) (β (pr v))) :
    ∫⁻ q : (Fin r → ℝ) × Ksub (r + 1), ‖whit ψ (Arch.blkGL r 1 (expDiag q.1) * q.2, 1)‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-rhoB q.1)) ∂((volume : Measure (Fin r → ℝ)).prod (haarK (r + 1)))
        ≠ ⊤ := by
  obtain ⟨G, -, hG, hb⟩ := c1_dom_of_V hVW hC1 hψ hτ hE
  exact ne_top_of_le_ne_top hG (c1_avg ((continuous_whit (hVW.1 ψ hψ).whitOK).comp
    (continuous_id.prodMk continuous_const)) fun k => lintegral_mono fun q => hb k q)

theorem integrable_archF_of_C1 {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)}
    (hVW : IsAutomorphicRep V W') {τ : ℝ} {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hC1 : ∀ ψ ∈ V, UnitCentral τ ψ →
      (∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt ψ (pr v) (β (pr v))) →
      Integrable (fun p : (Fin r → ℝ) × Ksub r =>
        ‖whit ψ (Arch.blkGL r 1 (iwPt p), 1)‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas r))
    {ψ : AdelicGL (r + 1) → ℂ} (hψ : ψ ∈ V) (hτ : UnitCentral τ ψ)
    (hE : ∀ v : Reduce.Place, N ≤ pr v → Cusp.ExactAt ψ (pr v) (β (pr v)))
    (Φ : 𝓢(EuclideanSpace ℝ (Fin (r + 1)), ℂ)) :
    Integrable (archF (fun y => whit ψ (y, 1)) Φ 1) (iwMeas (r + 1)) :=
  integrable_archF_one ((continuous_whit (hVW.1 ψ hψ).whitOK).comp
    (continuous_id.prodMk continuous_const)) (cenUnit_whit hτ 1) (c1_lint_of_V hVW hC1 hψ hτ hE)

theorem archF_nonneg {W : GL (Fin (r + 1)) ℝ → ℂ} {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ}
    (hΦ0 : ∀ x, 0 ≤ Φ x) (σ : ℝ) (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) :
    0 ≤ archF W Φ σ p := by
  unfold archF
  refine mul_nonneg (mul_nonneg ?_ (hΦ0 _)) ?_
  · rw [Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _
  · rw [show (σ : ℂ) * ((∑ i, p.1 i : ℝ) : ℂ) - ((rhoB p.1 : ℝ) : ℂ) =
      ((σ * ∑ i, p.1 i - rhoB p.1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    exact_mod_cast (Real.exp_pos _).le

theorem archF_shift (W : GL (Fin (r + 1)) ℝ → ℂ) (Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ)
    (σ : ℝ) (p : (Fin (r + 1) → ℝ) × Ksub (r + 1)) :
    archF W Φ σ p = archF W Φ 1 p * Complex.exp (((σ - 1) * ∑ i, p.1 i : ℝ) : ℂ) := by
  unfold archF
  rw [mul_assoc _ (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem rsArch_one_ne_zero {W : GL (Fin (r + 1)) ℝ → ℂ} {Φ : EuclideanSpace ℝ (Fin (r + 1)) → ℂ}
    (hΦ0 : ∀ x, 0 ≤ Φ x) (h1 : Integrable (archF W Φ 1) (iwMeas (r + 1))) {σ : ℝ}
    (hσ : rsArch r σ W W Φ ≠ 0) : rsArch r 1 W W Φ ≠ 0 := by
  intro h0
  apply hσ
  have hre : ∀ p, archF W Φ 1 p = ((archF W Φ 1 p).re : ℂ) := fun p => by
    have h := archF_nonneg (W := W) hΦ0 1 p
    rw [Complex.ofReal_one] at h
    exact Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm
  have hg0 : ∀ p, 0 ≤ (archF W Φ 1 p).re := fun p => by
    have h := archF_nonneg (W := W) hΦ0 1 p
    rw [Complex.ofReal_one] at h
    exact (Complex.nonneg_iff.mp h).1
  have hint : ∫ p, (archF W Φ 1 p).re ∂iwMeas (r + 1) = 0 := by
    have e : rsArch r 1 W W Φ = ((∫ p, (archF W Φ 1 p).re ∂iwMeas (r + 1) : ℝ) : ℂ) := by
      rw [rsArch_eq_archF, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ hre)
    rw [e] at h0
    exact_mod_cast h0
  have hae := (integral_eq_zero_iff_of_nonneg hg0 h1.re).mp hint
  rw [rsArch_eq_archF]
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero _ _)
  filter_upwards [hae] with p hp
  rw [archF_shift, hre p]
  simp only [Pi.zero_apply] at hp
  simp [hp]

theorem c1_core {S : ParameterSystem} {N : ℕ} {W : GL (Fin (r + 1)) ℝ → ℂ}
    {Φ : 𝓢(EuclideanSpace ℝ (Fin (r + 1)), ℂ)} (hΦ0 : ∀ x, 0 ≤ Φ x) (hW : Continuous W)
    (h1 : Integrable (archF W Φ 1) (iwMeas (r + 1))) {I : ℝ → ℂ} {R K : ℂ} (hK : K ≠ 0)
    (hR : R ≠ 0) (hI : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * I σ) (𝓝[>] 1) (𝓝 R))
    (hfac' : ∀ᶠ σ : ℝ in 𝓝[>] 1, ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S S p σ) L' ∧
      I σ = L' * (K * rsArch r σ W W Φ)) :
    LogPole S S N 1 := by
  classical
  set L : ℝ → ℂ := fun σ => if h : ∃ L' : ℂ,
      HasProd (fun p : primesFrom N => rankinFactor S S p σ) L' ∧
      I σ = L' * (K * rsArch r σ W W Φ) then h.choose else 0
  have hfac : ∀ᶠ σ : ℝ in 𝓝[>] 1, HasProd (fun p : primesFrom N => rankinFactor S S p σ) (L σ) ∧
      I σ = L σ * (K * rsArch r σ W W Φ) := hfac'.mono fun σ h => by
    simp only [L, h, ↓reduceDIte]
    exact h.choose_spec
  have hIne : ∀ᶠ σ : ℝ in 𝓝[>] 1, I σ ≠ 0 :=
    (hI.eventually_ne hR).mono fun σ h h0 => h (by rw [h0, mul_zero])
  have hne : ∀ᶠ σ : ℝ in 𝓝[>] 1, rsArch r σ W W Φ ≠ 0 :=
    (hfac.and hIne).mono fun σ h h0 => h.2 (by rw [h.1.2, h0, mul_zero, mul_zero])
  have hA := rsArch_tendsto_one hW Φ.continuous h1 hne
  obtain ⟨σ₀, hσ₀⟩ := hne.exists
  exact logPole_of_factor hK hR (rsArch_one_ne_zero hΦ0 h1 hσ₀) hI hA hfac

theorem rs_residue_real {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ r + 1) {φ : AdelicGL (r + 1) → ℂ} (hφ : φ ∈ V) (hc : Cusp.IsCuspForm φ)
    (Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ)) (Φf : Eisenstein.FinSB (r + 1)) :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) *
        RSGlobal.rsInt (Measure.rsMeasure (r + 1)) (fun g => φ g * starRingEnd ℂ (φ g)) Φ Φf σ)
      (𝓝[>] 1) (𝓝 ((∫ v, Φ v) * Eisenstein.finMass Φf 1 / ((r + 1 : ℕ) : ℂ) *
        ∫ g, φ g * starRingEnd ℂ (φ g) ∂Measure.rsMeasure (r + 1))) := by
  have h := (rs_shift hVW hn hφ hc (hVW.1 φ hφ) Φ Φf (c := 0) Complex.zero_re).2
  simp only [add_zero, ite_true] at h
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro e
      have : σ = 1 := by exact_mod_cast (Set.mem_singleton_iff.mp e)
      exact (ne_of_gt (show (1 : ℝ) < σ from hσ)) this
  exact h.comp hof

end C1V

section Diag

open Selberg.Automorphic.Local Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp IsDedekindDomain
  Rat.HeightOneSpectrum
open scoped ComplexConjugate ContDiff

variable {n r : ℕ}

theorem pair_equal' {p : ℕ} [Fact p.Prime] {ψ ψ' : AddChar ℚ_[p] ℂ} {E E' F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup F] [Module ℂ F]
    (hψψ' : ∀ x, ψ x * ψ' x = 1) (B : E →ₗ[ℂ] E' →ₗ[ℂ] F) {n J m : ℕ}
    (hJ : 1 ≤ J) (hJm : J ≤ m) {W : GL (Fin (n + 1)) ℚ_[p] → E} {W' : GL (Fin (n + 1)) ℚ_[p] → E'}
    (hW : ∀ u h : GL (Fin (n + 1)) ℚ_[p], Unip (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) →
      W (u * h) = psiN ψ (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) • W h)
    (hW' : ∀ u h : GL (Fin (n + 1)) ℚ_[p], Unip (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) →
      W' (u * h) = psiN ψ' (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) • W' h)
    (hWm : ∀ h, ∀ k ∈ congr (n + 1) m, W (h * k) = W h)
    (hW'm : ∀ h, ∀ k ∈ congr (n + 1) m, W' (h * k) = W' h)
    (hfinv : ∀ h, ∀ k ∈ congr n J, W (emb (h * k)) = W (emb h))
    (hf'inv : ∀ h, ∀ k ∈ congr n J, W' (emb (h * k)) = W' (emb h))
    (hfsupp : ∀ h, W (emb h) ≠ 0 → h ∈ NK n J) :
    Set.indicator {g : GL (Fin (n + 1)) ℚ_[p] |
        InLoc m (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])} (fun g => B (W g) (W' g)) =
      Set.indicator ({g : GL (Fin (n + 1)) ℚ_[p] |
        InLoc m (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])} ∩ NK (n + 1) J)
        (fun _ => B (W 1) (W' 1)) := by
  classical
  have hm : 1 ≤ m := le_trans hJ hJm
  have hf : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      W (emb (u * h)) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) • W (emb h) := fun u h hu => by
    rw [map_mul, hW _ _ (by rw [coe_emb]; exact hu.blk 0), coe_emb, psiN_embM]
  have hf' : ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
      W' (emb (u * h)) = psiN ψ' (u : Matrix (Fin n) (Fin n) ℚ_[p]) • W' (emb h) := fun u h hu => by
    rw [map_mul, hW' _ _ (by rw [coe_emb]; exact hu.blk 0), coe_emb, psiN_embM]
  have key := pair_embIter (r := 0) hψψ' B (f := fun h => W (emb h)) (f' := fun h => W' (emb h))
    hf hfinv hfsupp hf' hf'inv
  funext g
  by_cases hg : InLoc m (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
  · rw [Set.indicator_of_mem (show g ∈ {g : GL (Fin (n + 1)) ℚ_[p] |
      InLoc m (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])} from hg)]
    obtain ⟨b, A, ℓ, hℓ, rfl⟩ := mirabolic_dec hm hg
    have e1 : W (colU b * emb A * ℓ) = psiN ψ ((colU b : GL (Fin (n + 1)) ℚ_[p]) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) • W (emb A) := by
      rw [hWm _ _ hℓ, hW _ _ (unip_coe_colU b)]
    have e2 : W' (colU b * emb A * ℓ) = psiN ψ' ((colU b : GL (Fin (n + 1)) ℚ_[p]) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) • W' (emb A) := by
      rw [hW'm _ _ hℓ, hW' _ _ (unip_coe_colU b)]
    rw [e1, e2, pair_psiN hψψ']
    have kA := key A
    simp only [map_one] at kA
    change B (W (emb A)) (W' (emb A)) = _ at kA
    rw [kA]
    by_cases hA : A ∈ NK n J
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem]
      refine ⟨hg, mem_NK_mul_congr (unip_mul_mem_NK (unip_coe_colU b) (emb_mem_NK hA))
        (congr_anti hJm hℓ)⟩
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem]
      rintro ⟨_, hNK⟩
      apply hA
      apply mem_NK_of_emb
      have h1 := mem_NK_mul_congr hNK ((congr (n + 1) J).inv_mem (congr_anti hJm hℓ))
      rw [mul_inv_cancel_right] at h1
      have h2 := unip_mul_mem_NK (v := colU (-b)) (unip_coe_colU (-b)) h1
      rwa [← mul_assoc, show colU (-b) * colU b = (1 : GL (Fin (n + 1)) ℚ_[p]) from
        by ext1; rw [Units.val_mul, coe_colU, coe_colU, ← Local.colM_add, neg_add_cancel, Local.colM_zero,
          Units.val_one], one_mul] at h2
  · rw [Set.indicator_of_notMem (show g ∉ {g : GL (Fin (n + 1)) ℚ_[p] |
      InLoc m (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])} from hg),
      Set.indicator_of_notMem (fun h => hg h.1)]

theorem rloc_of_vecW {m : ℕ} {Z : AdelicGL (m + 1) → ℂ} (hZ : WhitOK Z) (v : Place) {J L : ℕ}
    (hJ : 1 ≤ J) (hJL : J ≤ L)
    (hL : ∀ h, ∀ k ∈ congr (p := pr v) (m + 1) L, vecW Z v (h * k) = vecW Z v h)
    (hfinv : ∀ h, ∀ k ∈ congr (p := pr v) m J, vecW Z v (emb (h * k)) = vecW Z v (emb h))
    (hfsupp : ∀ h, vecW Z v (emb h) ≠ 0 → h ∈ NK m J) : RLoc v L J Z Z := by
  set W := vecW Z v
  set W' : GL (Fin (m + 1)) ℚ_[pr v] → Gp (m + 1) v → ℂ := fun h g => conj (W h g) with hW'def
  have key := pair_equal' (mul_negChar (stdChar (pr v))) (outerB (Gp (m + 1) v) (Gp (m + 1) v))
    hJ hJL (W := W) (W' := W') (fun u h hu => vecW_unip hZ v u h hu)
    (fun u h hu => funext fun g => by
      simp only [W', Pi.smul_apply, smul_eq_mul]
      rw [show W (u * h) = psiN (stdChar (pr v)) (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v]) •
        W h from vecW_unip hZ v u h hu, Pi.smul_apply, smul_eq_mul, map_mul, psiN_negChar])
    hL (fun h k hk => funext fun g => by simp only [W', hL h k hk])
    hfinv (fun h k hk => funext fun g => by simp only [W', hfinv h k hk]) hfsupp
  intro g g' hg hg' h hh
  have e := congrFun (congrFun key h) (⟨g, hg⟩, ⟨g', hg'⟩)
  rw [Set.indicator_of_mem (show h ∈ {h : GL (Fin (m + 1)) ℚ_[pr v] |
    InLoc L (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v])} from hh)] at e
  simp only [outerB, LinearMap.mk₂_apply, W'] at e
  rw [whit_vec v g, whit_vec v g']
  change W h ⟨g, hg⟩ * conj (W h ⟨g', hg'⟩) =
    (NK (m + 1) J).indicator (fun _ => W 1 ⟨g, hg⟩ * conj (W 1 ⟨g', hg'⟩)) h
  rw [e]
  by_cases hN : h ∈ NK (m + 1) J
  · rw [Set.indicator_of_mem (show h ∈ {h : GL (Fin (m + 1)) ℚ_[pr v] |
      InLoc L (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v])} ∩ NK (m + 1) J from
        ⟨hh, hN⟩), Set.indicator_of_mem hN]
  · rw [Set.indicator_of_notMem (show h ∉ {h : GL (Fin (m + 1)) ℚ_[pr v] |
      InLoc L (h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[pr v])} ∩ NK (m + 1) J from
        fun H => hN H.2), Set.indicator_of_notMem hN, Pi.zero_apply]

theorem rs_padic_self {m : ℕ} {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (v : Place)
    {k₀ : GL (Fin (m + 1)) ℚ_[pr v]}
    (hk₀ : ∃ g : AdelicGL (m + 1), localComponent v g.2 = 1 ∧ locW φ v g k₀ ≠ 0) :
    ∃ t : Finset (GL (Fin (m + 1)) FiniteAdeles), ∃ c : GL (Fin (m + 1)) FiniteAdeles → ℂ,
      (∀ x ∈ t, ∃ k : GL (Fin (m + 1)) ℚ_[pr v], x = liftGL v (ofP v k)) ∧
      ∃ M : ℕ, M ≠ 0 ∧ ∃ L J : ℕ, 1 ≤ J ∧ J ≤ L ∧
      (∀ g : AdelicGL (m + 1), localComponent v g.2 = 1 →
        whit (convF t c φ) g = M * whit φ (g.1, g.2 * liftGL v (ofP v k₀))) ∧
      RLoc v L J (convF t c φ) (convF t c φ) := by
  obtain ⟨g₀, hg₀, hne⟩ := hk₀
  obtain ⟨W, hW, J, hJ, -, hfinv, hfsupp, M, hM0, hM⟩ :=
    vec_shape hφ v (k₀ := k₀) (fun H => hne (congrFun H ⟨g₀, hg₀⟩)) 1
  obtain ⟨L₀, hL₀⟩ := (vecSpan_wspace hφ v).smooth W hW
  obtain ⟨t, c, ht, hWt⟩ := vec_convF hφ v hW
  have hWe : W = vecW (convF t c φ) v := funext fun h => funext fun g => hWt h g
  subst hWe
  refine ⟨t, c, ht, M, hM0, max L₀ J, J, hJ, le_max_right _ _, fun g hg => ?_,
    rloc_of_vecW (hφ.convF t c) v hJ (le_max_right _ _)
      (fun h k hk => hL₀ h k (congr_anti (le_max_left _ _) hk)) hfinv hfsupp⟩
  rw [whit_vec v g]
  change vecW (convF t c φ) v 1 ⟨g, hg⟩ = _
  rw [hM]
  show M • vecW φ v k₀ ⟨g, hg⟩ = _
  rw [nsmul_eq_mul]
  rfl

theorem RLoc.convF_right {v : Place} {L J : ℕ} {Φ φ' : AdelicGL n → ℂ} (hφ' : WhitOK φ')
    (hR : RLoc v L J Φ φ') {t : Finset (GL (Fin n) FiniteAdeles)} (c : GL (Fin n) FiniteAdeles → ℂ)
    (ht : ∀ x ∈ t, localComponent v x = 1) : RLoc v L J Φ (RS.convF t c φ') := by
  intro g g' hg hg' h hh
  rw [whit_convF_comm hφ' c ht, whit_convF hφ', map_sum, map_sum, Finset.mul_sum]
  have key : ∀ x ∈ t, whit Φ (g.1, g.2 * liftGL v (ofP v h)) *
      conj (whit φ' (g'.1, g'.2 * x * liftGL v (ofP v h))) =
        (NK n J).indicator (fun _ => whit Φ g * conj (whit φ' (g'.1, g'.2 * x))) h := fun x hx =>
    hR g (g'.1, g'.2 * x) hg (by rw [localComponent_mul', hg', ht x hx, one_mul]) h hh
  by_cases hN : h ∈ NK n J
  · rw [Set.indicator_of_mem hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have e := key x hx
    rw [Set.indicator_of_mem hN] at e
    rw [map_mul, mul_left_comm, e, map_mul]
    ring
  · rw [Set.indicator_of_notMem hN]
    refine Finset.sum_eq_zero fun x hx => ?_
    have e := key x hx
    rw [Set.indicator_of_notMem hN] at e
    rw [map_mul, mul_left_comm, e, mul_zero]

theorem rs_S_self {m : ℕ} {φ : AdelicGL (m + 1) → ℂ} (hφ : WhitOK φ) (S : Finset Place)
    {g₀ : AdelicGL (m + 1)} (hne : whit φ g₀ ≠ 0) :
    ∃ Ψ, Reach (S : Set Place) φ Ψ ∧ (∃ g : AdelicGL (m + 1), whit Ψ g ≠ 0) ∧
      ∀ v ∈ S, ∃ L J : ℕ, 1 ≤ J ∧ J ≤ L ∧ RLoc v L J Ψ Ψ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨φ, Reach.refl, ⟨g₀, hne⟩, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v S hvS ih =>
    obtain ⟨Ψ₁, hR₁, ⟨g₁, hg₁⟩, hL₁⟩ := ih
    have hΨ₁ := hR₁.whitOK hφ
    set k₀ : GL (Fin (m + 1)) ℚ_[pr v] := toP v (locG v g₁.2)
    set x₀ : GL (Fin (m + 1)) FiniteAdeles := liftGL v (ofP v k₀)
    set h' : GL (Fin (m + 1)) FiniteAdeles := g₁.2 * x₀⁻¹
    have hx₀ : locG v x₀ = locG v g₁.2 := by
      simp only [x₀, k₀, ofP_toP, locG_liftGL]
    have hh' : localComponent v h' = 1 := by
      have e : locG v h' = 1 := by
        simp only [h', map_mul, map_inv, hx₀, mul_inv_cancel]
      rw [← val_locG, e, Units.val_one]
    have hgx : h' * liftGL v (ofP v k₀) = g₁.2 := inv_mul_cancel_right _ _
    have hloc : locW Ψ₁ v (g₁.1, h') k₀ ≠ 0 := by
      show whit Ψ₁ (g₁.1, h' * liftGL v (ofP v k₀)) ≠ 0
      rw [hgx]
      exact hg₁
    obtain ⟨t, c, ht, M, hM0, L, J, hJ, hJL, hval, hRL⟩ :=
      rs_padic_self hΨ₁ v ⟨(g₁.1, h'), hh', hloc⟩
    refine ⟨convF t c Ψ₁, Reach.step v (by simp) t c
      (hR₁.mono (by intro w hw; simp [hw])) ht, ⟨(g₁.1, h'), ?_⟩, fun w hw => ?_⟩
    · rw [hval (g₁.1, h') hh']
      refine mul_ne_zero (Nat.cast_ne_zero.mpr hM0) ?_
      show whit Ψ₁ (g₁.1, h' * liftGL v (ofP v k₀)) ≠ 0
      rw [hgx]
      exact hg₁
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨L, J, hJ, hJL, hRL⟩
      · obtain ⟨L', J', hJ', hJL', hR'⟩ := hL₁ w hwS
        have htw := liftGL_ne_one (fun e : w = v => hvS (e ▸ hwS)) ht
        exact ⟨L', J', hJ', hJL', (hR'.convF hΨ₁ c htw).convF_right hΨ₁ c htw⟩

theorem rs_bad_self {r N : ℕ} {φ : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ) (β : ℕ → Fin (r + 1) → ℂ)
    (hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)))
    {g₀ : AdelicGL (r + 1)} (hne : whit φ g₀ ≠ 0) :
    ∃ Ψ, Reach {v | pr v < N} φ Ψ ∧ (∀ v : Place, N ≤ pr v → ExactAt Ψ (pr v) (β (pr v))) ∧
      (∃ g, whit Ψ g ≠ 0) ∧
      ∃ Φf : Eisenstein.FinSB (r + 1), (∀ x, 0 ≤ Φf.Φ x) ∧
        Eisenstein.finPart Φf 1 (eLast (r + 1)) = 1 ∧
        (∀ v : Place, N ≤ pr v → GoodPhi Φf v) ∧ Eisenstein.finMass Φf 1 ≠ 0 ∧
        ∃ CS : ℂ, CS ≠ 0 ∧
        ∀ (Φs : 𝓢(Eisenstein.Euc (r + 1), ℂ)) (σ : ℝ),
          ∑' a : JPSS.SPos (r + 1) N, boxT Ψ Ψ Φs Φf σ a.1 =
            CS * Arch.iwInt (r + 1) (fun y => psiW Ψ Ψ Φs Φf (y, 1)) σ := by
  classical
  set S := JPSS.smallS N
  obtain ⟨Ψ, hR, hg, hL⟩ := rs_S_self hφ S hne
  let L : Place → ℕ := fun v => if h : v ∈ S then Classical.choose (hL v h) else 0
  let J : Place → ℕ := fun v =>
    if h : v ∈ S then Classical.choose (Classical.choose_spec (hL v h)) else 0
  have hP : ∀ v ∈ S, RLoc v (L v) (J v) Ψ Ψ := fun v hv => by
    have := (Classical.choose_spec (Classical.choose_spec (hL v hv))).2.2
    simp only [L, J, hv, ↓reduceDIte]
    exact this
  have hSN : ∀ v, pr v < N → v ∈ S := fun v hv => JPSS.mem_smallS.mpr hv
  have hnS : ∀ v ∉ S, N ≤ pr v := fun v hv => by
    by_contra h
    exact hv (JPSS.mem_smallS.mpr (by omega))
  have hKΨ : ∀ v ∉ S, KInv v Ψ := fun v hv =>
    JPSS.Reach.kinv hR (Finset.mem_coe.not.mpr hv) ((hE v (hnS v hv)) v (asIdeal_eq_span_pr v)).1
  have hEΨ : ∀ v : Place, N ≤ pr v → ExactAt Ψ (pr v) (β (pr v)) := fun v hv =>
    JPSS.Reach.exactAt hR (hE v hv) fun w hw hwv => by
      have h1 : pr w = pr v := pr_eq hwv
      have h2 := JPSS.mem_smallS.mp (Finset.mem_coe.mp hw)
      omega
  have hΨ := hR.whitOK hφ
  refine ⟨Ψ, hR.mono fun v hv => JPSS.mem_smallS.mp (Finset.mem_coe.mp hv), hEΨ, hg,
    finSBS S L, finSBS_nonneg S L, finPart_finSBS_one S L,
    fun v hv => finSBS_good L fun h => by have := JPSS.mem_smallS.mp h; omega,
    finMass_finSBS_ne_zero S L, CSof (r := r) S L J, CSof_ne_zero S L J,
    fun Φs σ => hS_of_rloc hΨ hΨ S hSN L J hP hKΨ hKΨ Φs σ⟩

theorem prod_fRS_ne_top_self {φ : AdelicGL (r + 1) → ℂ} (hφ : WhitOK φ)
    {Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ)} {Φf : Eisenstein.FinSB (r + 1)} (σ : ℝ)
    (β : ℕ → Fin (r + 1) → ℂ) (S0 : Finset Place) (hE : ∀ v ∉ S0, ExactAt φ (pr v) (β (pr v)))
    (hΦ : ∀ v ∉ S0, GoodPhi Φf v) (hA : Summable fun t => ‖boxT φ φ Φ Φf σ t‖)
    (hB : ∑' t, boxT φ φ Φ Φf σ t ≠ 0) :
    ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤ := by
  have hL := boxT_split_ennreal hφ hφ (Φ := Φ) (Φf := Φf) σ β β S0 hE hE hΦ
  have hfin : ∑' t, ‖boxT φ φ Φ Φf σ t‖ₑ ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hA)
  have hpos : ∑' t, ‖boxT φ φ Φ Φf σ t‖ₑ ≠ 0 := by
    intro h0
    apply hB
    have : ∀ t, boxT φ φ Φ Φf σ t = 0 := fun t => enorm_eq_zero.mp (ENNReal.tsum_eq_zero.mp h0 t)
    simp [this]
  intro htop
  rw [hL, htop] at hfin hpos
  by_cases h0 : (∑' l : Supp (Fin (r + 1) → ℤ) S0, ‖boxT φ φ Φ Φf σ (posQEquiv.symm l)‖ₑ) = 0
  · rw [h0, zero_mul] at hpos
    exact hpos rfl
  · exact hfin (ENNReal.mul_top h0)

theorem cR_anti (m p : ℕ) (hp : 1 ≤ p) {σ σ' : ℝ} (h : σ ≤ σ') (μ : Fin m → ℤ) :
    cR m p σ' μ ≤ cR m p σ μ := by
  unfold cR
  split_ifs with hμ
  · refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
      (Real.log_nonneg (by exact_mod_cast hp)))
    exact mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hμ i)
  · exact le_rfl

theorem prod_fRS_anti (β : ℕ → Fin n → ℂ) (S0 : Finset Place) {σ σ' : ℝ} (h : σ ≤ σ') :
    ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ' β β v μ‖ₑ ≤
      ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β β v μ‖ₑ := by
  classical
  rw [(hasProd_finsupp_ennreal (fun (v : {v // v ∉ S0}) μ => ‖fRS σ' β β v.1 μ‖ₑ)
      fun v => by rw [fRS_zero, enorm_one]).tprod_eq,
    (hasProd_finsupp_ennreal (fun (v : {v // v ∉ S0}) μ => ‖fRS σ β β v.1 μ‖ₑ)
      fun v => by rw [fRS_zero, enorm_one]).tprod_eq]
  refine ENNReal.tsum_le_tsum fun l => ?_
  unfold Finsupp.prod
  refine Finset.prod_le_prod fun v _ => ?_
  show ‖fRS σ' β β v.1 (l v)‖ₑ ≤ ‖fRS σ β β v.1 (l v)‖ₑ
  rw [enorm_fRS_diag, enorm_fRS_diag]
  gcongr
  exact cR_anti _ _ (Fact.out : (pr v.1).Prime).one_le h _

theorem hd_all (β : ℕ → Fin n → ℂ) (S0 : Finset Place)
    (h : ∀ᶠ σ : ℝ in 𝓝[>] 1, ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤) :
    ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ S0}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤ := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hu1 : 1 < u := hu
  intro σ hσ
  by_cases hσu : σ < u
  · exact hsub ⟨hσ, hσu⟩
  · have hm : (1 + u) / 2 ∈ Set.Ioo 1 u := ⟨by linarith, by linarith⟩
    exact ne_top_of_le_ne_top (hsub hm) (prod_fRS_anti β S0 (by linarith))

theorem Reach.unitCentral {S : Set Place} {φ Ψ : AdelicGL n → ℂ} (h : Reach S φ Ψ) {τ : ℝ}
    (hτ : UnitCentral τ φ) : UnitCentral τ Ψ := by
  induction h with
  | refl => exact hτ
  | step v hv t c _ _ ih => exact ih.convF t c

theorem exists_whit_ne {φ : AdelicGL n → ℂ} (hn : 0 < n) (hφ : WhitOK φ) (hc : IsCuspForm φ)
    (hsm : RealSmooth φ) (h0 : φ ≠ 0) : ∃ g, whit φ g ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h0
  funext g
  have hs := whit_expansion hφ hc hsm hn g (by simp only [hne, norm_zero]; exact summable_zero)
  simp only [hne] at hs
  exact hs.unique hasSum_zero

theorem exists_schwartz_pos (m : ℕ) :
    ∃ Φ : 𝓢(Eisenstein.Euc m, ℂ), (∀ x, 0 ≤ Φ x) ∧ ∫ v, Φ v = 1 := by
  let f : ContDiffBump (0 : Eisenstein.Euc m) := ⟨1, 2, one_pos, one_lt_two⟩
  let F : Eisenstein.Euc m → ℂ := fun x => ((f.normed volume x : ℝ) : ℂ)
  have h1 : HasCompactSupport F := f.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp f.contDiff_normed
  refine ⟨h1.toSchwartzMap h2, fun x => ?_, ?_⟩
  · change 0 ≤ F x
    exact Complex.zero_le_real.mpr (f.nonneg_normed x)
  · change ∫ v, F v = 1
    simp only [F]
    rw [integral_complex_ofReal, f.integral_normed, Complex.ofReal_one]

theorem hd_of_ne {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ r + 1) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {Ψ : AdelicGL (r + 1) → ℂ} (hΨV : Ψ ∈ V)
    (hΨ0 : Ψ ≠ 0) {τ : ℝ} (hτΨ : UnitCentral τ Ψ) {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hEΨ : ∀ v : Place, N ≤ pr v → ExactAt Ψ (pr v) (β (pr v)))
    {Φf : Eisenstein.FinSB (r + 1)} (hΦf0 : ∀ x, 0 ≤ Φf.Φ x)
    (hgood : ∀ v : Place, N ≤ pr v → GoodPhi Φf v) (hmass : Eisenstein.finMass Φf 1 ≠ 0) :
    ∀ σ : ℝ, 1 < σ → ∏' v : {v // v ∉ placesBelow N}, ∑' μ, ‖fRS σ β β v μ‖ₑ ≠ ⊤ := by
  have hΨA := hVW.1 Ψ hΨV
  have hΨc := hc Ψ hΨV
  have hΨW : WhitOK Ψ := hΨA.whitOK
  obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_schwartz_pos (r + 1)
  have hAd := RSGlobal.admissible_cusp hVW hn hΨV hΨc hΨA.toSmoothAuto
  have hip : ∫ g, Ψ g * starRingEnd ℂ (Ψ g) ∂Measure.rsMeasure (r + 1) ≠ 0 :=
    ip_self_ne_zero (by omega) (RSGlobal.continuous_of_isAutomorphicForm hΨA) hΨA.rational
      hτΨ.realCentral hAd.integrable hΨ0
  have hR0 : (∫ v, Φ v) * Eisenstein.finMass Φf 1 / ((r + 1 : ℕ) : ℂ) *
      ∫ g, Ψ g * starRingEnd ℂ (Ψ g) ∂Measure.rsMeasure (r + 1) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (by rw [hΦ1]; exact one_ne_zero) hmass) ?_) hip
    exact_mod_cast (show r + 1 ≠ 0 by omega)
  refine hd_all β (placesBelow N) ?_
  filter_upwards [(rs_residue_real hVW hn hΨV hΨc Φ Φf).eventually_ne hR0, self_mem_nhdsWithin]
    with σ hσ hσ1
  have h := rsInt_eq_tsum_boxT hΦ0 hΦf0 hσ1 hΨW hΨW hΨc hΨc hτΨ hτΨ hAd hAd
  rw [show ((σ : ℂ) + ((τ - τ : ℝ) : ℂ) * Complex.I / ((r + 1 : ℕ) : ℂ)) = σ by simp] at h
  refine prod_fRS_ne_top_self hΨW σ β _ (fun v hv => hEΨ v (not_lt.mp (mt mem_placesBelow.mpr hv)))
    (fun v hv => hgood v (not_lt.mp (mt mem_placesBelow.mpr hv))) h.1 ?_
  rw [← h.2]
  exact fun h0 => hσ (by rw [h0, mul_zero])

theorem CSof_real (S : Finset Place) (L J : Place → ℕ) :
    ∃ c : ℝ, 0 < c ∧ CSof (r := r) S L J = c := by
  have h0 := CSof_ne_zero (r := r) S L J
  unfold CSof at h0 ⊢
  rw [← Complex.ofReal_mul] at h0 ⊢
  exact ⟨_, lt_of_le_of_ne (mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg)
    (Ne.symm (Complex.ofReal_ne_zero.mp h0)), rfl⟩

theorem c1_logPole {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ r + 1) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {φ : AdelicGL (r + 1) → ℂ} (hφ : φ ∈ V)
    (hφ0 : φ ≠ 0) {β : ℕ → Fin (r + 1) → ℂ} (hU : UnfoldClass β φ) {τ : ℝ}
    (hτ : UnitCentral τ φ)
    (hC1 : ∀ N : ℕ, ∀ ψ ∈ V, UnitCentral τ ψ →
      (∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v))) →
      Integrable (fun p : (Fin r → ℝ) × Ksub r =>
        ‖whit ψ (Arch.blkGL r 1 (iwPt p), 1)‖ ^ 2 * Real.exp (-rhoB p.1)) (iwMeas r)) :
    ∀ᶠ N in atTop,
      LogPole (fun p => Finset.univ.val.map (β p)) (fun p => Finset.univ.val.map (β p)) N 1 := by
  classical
  set Sβ : ParameterSystem := fun p => Finset.univ.val.map (β p)
  have hA0 := hVW.1 φ hφ
  have hφW : WhitOK φ := hU.whit
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp hU.exact
  filter_upwards [eventually_ge_atTop N₀] with N hN₀
  have hE : ∀ v : Place, N ≤ pr v → ExactAt φ (pr v) (β (pr v)) := fun v hv =>
    hN (pr v) (hN₀.trans hv) Fact.out
  obtain ⟨g₀, hg₀⟩ := exists_whit_ne (by omega) hφW (hc φ hφ) hA0.toSmoothAuto.realSmooth hφ0
  obtain ⟨Ψ, hR, hEΨ, ⟨g₁, hg₁⟩, Φf, hΦf0, hfin1, hgood, hmass, CS, hCS, hBS⟩ :=
    rs_bad_self hφW β hE hg₀
  have hΨV : Ψ ∈ V := Fspan_le_of_stable hVW.2.1.1 hφ hR.mem_Fspan
  have hΨA := hVW.1 Ψ hΨV
  have hΨc := hc Ψ hΨV
  have hΨW : WhitOK Ψ := hR.whitOK hφW
  have hτΨ : UnitCentral τ Ψ := hR.unitCentral hτ
  have hΨ0 : Ψ ≠ 0 := fun h => hg₁ (by rw [h]; exact whit_zero g₁)
  obtain ⟨Φ, hΦ0, hΦ1⟩ := exists_schwartz_pos (r + 1)
  have hAd := RSGlobal.admissible_cusp hVW hn hΨV hΨc hΨA.toSmoothAuto
  have hres := rs_residue_real hVW hn hΨV hΨc Φ Φf
  have hip : ∫ g, Ψ g * starRingEnd ℂ (Ψ g) ∂Measure.rsMeasure (r + 1) ≠ 0 :=
    ip_self_ne_zero (by omega) (RSGlobal.continuous_of_isAutomorphicForm hΨA) hΨA.rational
      hτΨ.realCentral hAd.integrable hΨ0
  have hR0 : (∫ v, Φ v) * Eisenstein.finMass Φf 1 / ((r + 1 : ℕ) : ℂ) *
      ∫ g, Ψ g * starRingEnd ℂ (Ψ g) ∂Measure.rsMeasure (r + 1) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (by rw [hΦ1]; exact one_ne_zero) hmass) ?_) hip
    exact_mod_cast (show r + 1 ≠ 0 by omega)
  set Iσ : ℝ → ℂ := fun σ => RSGlobal.rsInt (Measure.rsMeasure (r + 1))
    (fun g => Ψ g * starRingEnd ℂ (Ψ g)) Φ Φf σ
  have hshift : ∀ σ : ℝ, ((σ : ℂ) + ((τ - τ : ℝ) : ℂ) * Complex.I / ((r + 1 : ℕ) : ℂ)) = σ :=
    fun σ => by simp
  have hdβ := hd_of_ne hVW hn hc hΨV hΨ0 hτΨ hEΨ hΦf0 hgood hmass
  set Wf : GL (Fin (r + 1)) ℝ → ℂ := fun y => whit Ψ (y, 1)
  have hArch : ∀ σ : ℝ, 1 < σ → Arch.iwInt (r + 1) (fun y => psiW Ψ Ψ Φ Φf (y, 1)) σ =
      1 * rsArch r σ Wf Wf Φ := fun σ _ => by
    rw [iwInt_psiW, hfin1, norm_one, Complex.ofReal_one, one_mul, one_mul,
      iwInt_norm_eq_rsArch _ _ hΦ0]
  have hpair := hunf_pair hΦ0 hΦf0 hΨW hΨW hΨc hΨc hτΨ hτΨ hAd hAd hEΨ hEΨ hgood
    (S := Sβ) (T := Sβ) (fun p _ => rfl) (fun p _ => rfl) hdβ hdβ (fun σ _ => hBS Φ σ)
    (C := 1) (A := fun s => rsArch r s Wf Wf Φ) hArch (by rw [mul_one]; exact hCS)
  have hW : Continuous Wf := (continuous_whit hΨW).comp (Continuous.prodMk_left 1)
  refine c1_core hΦ0 hW (integrable_archF_of_C1 hVW (hC1 N) hΨV hτΨ hEΨ Φ) hCS hR0 hres ?_
  filter_upwards [hpair] with σ ⟨L', hL', he⟩
  refine ⟨L', hL', ?_⟩
  rw [hshift, mul_one] at he
  show Iσ σ = _
  rw [← inv_mul_cancel_right₀ hCS (Iσ σ)]
  change Iσ σ * CS⁻¹ * CS = _
  rw [he]
  ring

end Diag

section IwInt

open Selberg.Automorphic.JPSS Selberg.Automorphic.Measure Selberg.Automorphic.Reduce
  Selberg.Automorphic.Cusp RSGlobal

variable {r : ℕ}

theorem integrable_iw_of_cubeR {m : ℕ} {F : GL (Fin m) ℝ → ℂ} (σ : ℝ)
    (hF : ∀ u g : GL (Fin m) ℝ, Arch.UnipU u → F (u * g) = F g)
    (hint : IntegrableOn (fun g : GL (Fin m) ℝ => F g *
      Complex.exp ((σ : ℂ) * Real.log |((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|))
      (cubeR m) (haarR m)) :
    Integrable (fun p : (Fin m → ℝ) × Ksub m =>
      ‖F (iwPt p) * Complex.exp ((σ : ℂ) * (∑ i, p.1 i : ℝ) - (rhoB p.1 : ℝ))‖) (iwMeas m) := by
  set H : GL (Fin m) ℝ → ℂ := fun g => F g *
      Complex.exp ((σ : ℂ) * Real.log |((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|)
  have e : (cubeR m).indicator H = fun g => Arch.nCut (chiC m) g * H g := by
    funext g
    rw [nCut_chiC]
    by_cases hg : g ∈ cubeR m <;> simp [hg]
  have h1 : Integrable (fun g => Arch.nCut (chiC m) g * H g) (haarR m) := by
    rw [← e]
    exact (integrable_indicator_iff measurableSet_cubeR).mpr hint
  have h2 := Arch.integrable_iwasawa h1
  rw [Arch.iwMeasN] at h2
  have hcube : ∫ u : Arch.OffIdx m → ℝ, ‖chiC m u‖ = 1 := by
    have : (fun u => ‖chiC m u‖) = (cubeO m).indicator (fun _ => (1 : ℝ)) := by
      funext u
      by_cases hu : u ∈ cubeO m <;> simp [chiC, hu]
    rw [this, integral_indicator (show MeasurableSet (cubeO m) from
      MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
    simp [Measure.real, cubeO, Real.volume_pi_Ico]
  refine h2.integral_norm_prod_left.congr (ae_of_all _ fun p => ?_)
  have hH : ∀ u, H (Arch.iwPsi m (p, u)) = H (iwPt p) := fun u => by
    simp only [H, Arch.iwPsi]
    rw [hF _ _ (Arch.unipU_nU u), Units.val_mul, Matrix.det_mul,
      Arch.det_eq_one_of_unipU (Arch.unipU_nU u), one_mul]
  have hc : ∀ a, Arch.nCut (chiC m) (Arch.iwPsi m (p, a)) = chiC m a := fun a =>
    Arch.nCut_iwPsi _ p a
  simp only [hc, hH, norm_smul, norm_mul]
  rw [integral_const_mul, integral_mul_const, hcube, one_mul]
  simp only [H, norm_mul, Arch.abs_det_iwPt, Real.log_exp, Complex.norm_exp, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have e1 : ((σ : ℂ) * ((∑ i, p.1 i : ℝ) : ℂ)).re = σ * ∑ i, p.1 i := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have e2 : ((σ : ℂ) * ((∑ i, p.1 i : ℝ) : ℂ) - ((rhoB p.1 : ℝ) : ℂ)).re =
      σ * ∑ i, p.1 i - rhoB p.1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [e1, e2, Real.exp_sub, Real.exp_neg]
  field_simp

theorem integrable_archF_sigma {φ : AdelicGL (r + 1) → ℂ} {Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ)}
    {Φf : Eisenstein.FinSB (r + 1)} (hΦ : ∀ x, 0 ≤ Φ x) (hΦf : ∀ x, 0 ≤ Φf.Φ x)
    (hf1 : Eisenstein.finPart Φf 1 (eLast (r + 1)) = 1) {σ : ℝ} (hσ : 1 < σ)
    (hφ : WhitOK φ) (hc : IsCuspForm φ) {τ : ℝ} (hτ : UnitCentral τ φ)
    (hA : Admissible (rsMeasure (r + 1)) fun g => φ g * starRingEnd ℂ (φ g)) :
    Integrable (archF (fun y => whit φ (y, 1)) Φ σ) (iwMeas (r + 1)) := by
  obtain ⟨hI, -⟩ := rsInt_eq_haarA (n := r + 1) (by omega) hΦ hΦf hσ hφ hφ hc hc hτ hτ hA hA
  have hI' : IntegrableOn (rsF φ φ Φ Φf σ) (fundH (unipSub ℚ (r + 1))) (haarA (r + 1)) := by
    rw [← Hj_zero_eq_unipSub]
    exact hI
  have hD := integrableOn_domD (rsF_smul hφ hφ (Φ := Φ) (Φf := Φf) σ) hI'
  set t₁ : PosQ (r + 1) := ⟨fun _ => 1, fun _ => one_pos⟩
  have ht₁ : dP t₁ = 1 := by
    ext i j
    rw [coe_dP]
    simp [t₁, Matrix.one_apply, Matrix.diagonal_apply]
  have hB : IntegrableOn (rsF φ φ Φ Φf σ) (boxA (r + 1)) (haarA (r + 1)) := by
    have := integrableOn_boxA hD t₁
    simp only [ht₁, one_smul] at this
    exact this
  have hP : Integrable (rsF φ φ Φ Φf σ) (((haarR (r + 1)).restrict (cubeR (r + 1))).prod
      ((haarF (r + 1)).restrict (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)))) := by
    rw [Measure.prod_restrict]
    exact hB
  obtain ⟨U, hUo, hU⟩ := hφ.loc
  set O : Set (GL (Fin (r + 1)) FiniteAdeles) :=
    (U : Set (GL (Fin (r + 1)) FiniteAdeles)) ∩ Eisenstein.congrSet (r + 1) (Φf.N * Φf.M)
  have hOo : IsOpen O := hUo.inter (Eisenstein.isOpen_congrSet _)
  have hO1 : (1 : GL (Fin (r + 1)) FiniteAdeles) ∈ O := ⟨U.one_mem, Eisenstein.one_mem_congrSet _⟩
  have hpos : (haarF (r + 1)).restrict (Kf (r + 1) : Set (GL (Fin (r + 1)) FiniteAdeles)) O ≠ 0 := by
    rw [Measure.restrict_apply hOo.measurableSet]
    exact ((hOo.inter isOpen_Kf).measure_pos (haarF (r + 1)) ⟨1, hO1, (Kf (r + 1)).one_mem⟩).ne'
  obtain ⟨κ, hκO, hκ, hκK⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (hP.prod_left_ae.and (ae_restrict_mem isOpen_Kf.measurableSet)))
  have hw : ∀ y : GL (Fin (r + 1)) ℝ, whit φ (y, κ) = whit φ (y, 1) := fun y => by
    have := whit_rightFinite φ κ (y, 1)
    rw [hU κ hκO.1, one_mul] at this
    exact this.symm
  have hfp : Eisenstein.finPart Φf κ (eLast (r + 1)) = Eisenstein.finPart Φf 1 (eLast (r + 1)) := by
    unfold Eisenstein.finPart
    rw [Φf.vecMul_congr hκO.2, Units.val_one, Matrix.vecMul_one]
  set F : GL (Fin (r + 1)) ℝ → ℂ := fun y => psiW φ φ Φ Φf (y, 1)
  have hrs : (fun y : GL (Fin (r + 1)) ℝ => rsF φ φ Φ Φf σ (y, κ)) = fun y => F y *
      Complex.exp ((σ : ℂ) * Real.log |((y : GL (Fin (r + 1)) ℝ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det|) := by
    funext y
    have hpos : 0 < |((y : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det| :=
      abs_pos.mpr (Matrix.isUnits_det_units y).ne_zero
    simp only [rsF, F, psiW, term, hw, hfp]
    rw [adNorm_of_mem_Kf (x := (y, κ)) hκK, Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hF : ∀ u g : GL (Fin (r + 1)) ℝ, Arch.UnipU u → F (u * g) = F g := fun u g hu =>
    psiW_unip hφ hφ (mem_unipSub.mpr hu) g 1
  have hint : IntegrableOn (fun y : GL (Fin (r + 1)) ℝ => F y *
      Complex.exp ((σ : ℂ) * Real.log |((y : GL (Fin (r + 1)) ℝ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).det|)) (cubeR (r + 1)) (haarR (r + 1)) := by
    rw [← hrs]
    exact hκ
  have hn := integrable_iw_of_cubeR σ hF hint
  have hcont : Continuous (archF (fun y => whit φ (y, 1)) Φ σ) :=
    continuous_archF ((continuous_whit hφ).comp (Continuous.prodMk_left 1)) Φ.continuous σ
  refine (integrable_norm_iff hcont.aestronglyMeasurable).mp (hn.congr (ae_of_all _ fun p => ?_))
  simp only [archF, F, psiW, norm_term_eq, hf1, norm_one, mul_one, one_smul]
  rw [normPhi_eq hΦ]

end IwInt

section Iface

open Selberg.Automorphic.Local Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp IsDedekindDomain
  Rat.HeightOneSpectrum
open scoped ComplexConjugate

variable {r : ℕ}

theorem CutAt.add {m : ℕ} {v : Place} {J : ℕ} {Φ Ψ : AdelicGL (m + 1) → ℂ} (hΦ : WhitOK Φ)
    (hΨ : WhitOK Ψ) (h₁ : CutAt v J Φ) (h₂ : CutAt v J Ψ) : CutAt v J (Φ + Ψ) := by
  refine ⟨fun g hg h hne => ?_, fun g hg h k hk => ?_⟩
  · rw [whit_add hΦ hΨ] at hne
    by_cases h0 : whit Φ (g.1, g.2 * liftGL v (ofP v (emb h))) = 0
    · rw [h0, zero_add] at hne
      exact h₂.1 g hg h hne
    · exact h₁.1 g hg h h0
  · rw [whit_add hΦ hΨ, whit_add hΦ hΨ, h₁.2 g hg h k hk, h₂.2 g hg h k hk]

theorem CutAt.zero {m : ℕ} (v : Place) (J : ℕ) : CutAt v J (0 : AdelicGL (m + 1) → ℂ) :=
  ⟨fun _ _ _ hne => absurd (whit_zero _) hne, fun _ _ _ _ _ => by rw [whit_zero, whit_zero]⟩

theorem CutAt.rightReal {m : ℕ} {v : Place} {J : ℕ} {Ψ : AdelicGL (m + 1) → ℂ} (hΨ : WhitOK Ψ)
    (hC : CutAt v J Ψ) (k : GL (Fin (m + 1)) ℝ) : CutAt v J (Selberg.rightReal k Ψ) := by
  have e : ∀ (y : GL (Fin (m + 1)) ℝ) (x : GL (Fin (m + 1)) FiniteAdeles),
      whit (Selberg.rightReal k Ψ) (y, x) = whit Ψ (y * k, x) := fun y x =>
    congrFun (Arch.whit_rightReal hΨ k x) y
  refine ⟨fun g hg h hne => ?_, fun g hg h k' hk => ?_⟩
  · rw [e] at hne
    exact hC.1 (g.1 * k, g.2) hg h hne
  · rw [e, e]
    exact hC.2 (g.1 * k, g.2) hg h k' hk

theorem CutAt.lieDeriv {m : ℕ} {v : Place} {J : ℕ} {Ψ : AdelicGL (m + 1) → ℂ}
    (hs : RealSmooth Ψ) (hΨ : WhitOK Ψ) (hC : CutAt v J Ψ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : CutAt v J (Selberg.lieDeriv X Ψ) := by
  have e : ∀ (y : GL (Fin (m + 1)) ℝ) (x : GL (Fin (m + 1)) FiniteAdeles),
      whit (Selberg.lieDeriv X Ψ) (y, x) =
        deriv (fun t : ℝ => whit Ψ (y * expGL (t • X), x)) 0 := fun y x =>
    congrFun (Arch.whit_lieDeriv hs hΨ x X) y
  refine ⟨fun g hg h hne => ?_, fun g hg h k hk => ?_⟩
  · rw [e] at hne
    by_contra hN
    apply hne
    have h0 : (fun t : ℝ => whit Ψ (g.1 * expGL (t • X), g.2 * liftGL v (ofP v (emb h)))) =
        fun _ => 0 := funext fun t => by
      by_contra h1
      exact hN (hC.1 (g.1 * expGL (t • X), g.2) hg h h1)
    rw [h0, deriv_const]
  · rw [e, e]
    congr 1
    funext t
    exact hC.2 (g.1 * expGL (t • X), g.2) hg h k hk

def ifaceSub (V : Submodule ℂ (AdelicGL (r + 1) → ℂ)) (hW : ∀ Z ∈ V, WhitOK Z) (τ : ℝ) (N : ℕ)
    (β : ℕ → Fin (r + 1) → ℂ) (S : Finset Place) (J : Place → ℕ)
    (U : Subgroup (GL (Fin (r + 1)) FiniteAdeles)) : Submodule ℂ (AdelicGL (r + 1) → ℂ) where
  carrier := {Z | Z ∈ V ∧ UnitCentral τ Z ∧ (∀ v : Place, N ≤ pr v → ExactAt Z (pr v) (β (pr v))) ∧
    (∀ v ∈ S, CutAt v (J v) Z) ∧ ∀ u ∈ U, Selberg.rightFinite u Z = Z}
  add_mem' {a b} ha hb := ⟨V.add_mem ha.1 hb.1, ha.2.1.add hb.2.1,
    fun v hv => ExactAt.add (ha.2.2.1 v hv) (hb.2.2.1 v hv),
    fun v hv => (ha.2.2.2.1 v hv).add (hW a ha.1) (hW b hb.1) (hb.2.2.2.1 v hv), fun u hu => by
      show Selberg.rightFinite u a + Selberg.rightFinite u b = a + b
      rw [ha.2.2.2.2 u hu, hb.2.2.2.2 u hu]⟩
  zero_mem' := ⟨V.zero_mem, UnitCentral.zero τ, fun _ _ => ExactAt.zero,
    fun v _ => CutAt.zero v _, fun _ _ => rfl⟩
  smul_mem' c a ha := ⟨V.smul_mem c ha.1, ha.2.1.smul c, fun v hv => ExactAt.smul (ha.2.2.1 v hv) c,
    fun v hv => (ha.2.2.2.1 v hv).smul (hW a ha.1) c, fun u hu => by
      show c • Selberg.rightFinite u a = c • a
      rw [ha.2.2.2.2 u hu]⟩

theorem c1_arch_iface {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ r + 1) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {ψ : AdelicGL (r + 1) → ℂ} (hψ : ψ ∈ V)
    {τ : ℝ} (hτ : UnitCentral τ ψ) {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v))) :
    ∃ φ' : AdelicGL (r + 1) → ℂ,
      (∀ Q : Submodule ℂ (AdelicGL (r + 1) → ℂ), IsStable Q → ψ ∈ Q → φ' ∈ Q) ∧
      (∀ y, whit φ' (y, 1) = whit ψ (y, 1)) ∧ UnitCentral τ φ' ∧
      (∀ v : Place, N ≤ pr v → ExactAt φ' (pr v) (β (pr v))) ∧
      ∃ Φf : Eisenstein.FinSB (r + 1), Eisenstein.finMass Φf 1 ≠ 0 ∧
      ∃ L : ℝ → ℝ, (∀ σ : ℝ, 1 < σ → 0 < L σ) ∧
      ∀ Z ∈ ArchSpan φ', ∀ Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ), (∀ x, 0 ≤ Φ x) → ∀ σ : ℝ, 1 < σ →
        Integrable (archF (fun y => whit Z (y, 1)) Φ σ) (iwMeas (r + 1)) ∧
        RSGlobal.rsInt (Measure.rsMeasure (r + 1)) (fun g => Z g * starRingEnd ℂ (Z g)) Φ Φf σ =
          (L σ : ℂ) * rsArch r σ (fun y => whit Z (y, 1)) (fun y => whit Z (y, 1)) Φ := by
  classical
  have hWV : ∀ Z ∈ V, WhitOK Z := fun Z hZ => (hVW.1 Z hZ).whitOK
  by_cases hex : ∃ y, whit ψ (y, 1) ≠ 0
  swap
  · push Not at hex
    have hbot : ArchSpan (0 : AdelicGL (r + 1) → ℂ) ≤ ⊥ := archSpan_le (Submodule.zero_mem _)
      (fun Z hZ X => by
        rw [Submodule.mem_bot] at hZ ⊢
        subst hZ
        funext g
        simp [Selberg.lieDeriv])
      (fun Z hZ k _ => by
        rw [Submodule.mem_bot] at hZ ⊢
        subst hZ
        rfl)
    refine ⟨0, fun Q _ _ => Q.zero_mem, fun y => by rw [whit_zero, hex y], UnitCentral.zero τ,
      fun _ _ => ExactAt.zero, finSBS (r := r) ∅ (fun _ => 0), finMass_finSBS_ne_zero _ _,
      fun _ => 1, fun _ _ => one_pos, fun Z hZ Φ _ σ _ => ?_⟩
    · have hZ0 := hbot hZ
      rw [Submodule.mem_bot] at hZ0
      subst hZ0
      have hw : (fun y : GL (Fin (r + 1)) ℝ => whit (0 : AdelicGL (r + 1) → ℂ) (y, 1)) =
          fun _ => 0 := funext fun y => whit_zero _
      have ha : archF (fun _ : GL (Fin (r + 1)) ℝ => (0 : ℂ)) Φ σ = 0 :=
        funext fun p => by simp [archF]
      refine ⟨by rw [hw, ha]; exact integrable_zero _ _ _, ?_⟩
      rw [hw, rsArch_eq_archF, ha]
      simp [RSGlobal.rsInt]
  obtain ⟨y₀, hy₀⟩ := hex
  set S := JPSS.smallS N
  have h1 : ∀ v ∈ S, localComponent v ((y₀, 1) : AdelicGL (r + 1)).2 = 1 := fun v _ =>
    localComponent_one v
  obtain ⟨Φ₁, hR, hΦ₁W, M, hM0, hM, hC⟩ := cut_S (hWV ψ hψ) S h1 hy₀
  set Ψ : AdelicGL (r + 1) → ℂ := ((M : ℂ)⁻¹) • Φ₁
  have hΨV : Ψ ∈ V := V.smul_mem _ (Fspan_le_of_stable hVW.2.1.1 hψ hR.mem_Fspan)
  have hΨW : WhitOK Ψ := hWV Ψ hΨV
  have hΨw : ∀ y, whit Ψ (y, 1) = whit ψ (y, 1) := fun y => by
    rw [whit_smul hΦ₁W, hM (y, 1) fun v _ => localComponent_one v, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM0), one_mul]
  have hΨ0 : Ψ ≠ 0 := fun h => hy₀ (by rw [← hΨw, h, whit_zero])
  have hτΨ : UnitCentral τ Ψ := (hR.unitCentral hτ).smul _
  have hSN : ∀ v, pr v < N → v ∈ S := fun v hv => JPSS.mem_smallS.mpr hv
  have hnS : ∀ v ∉ S, N ≤ pr v := fun v hv => by
    by_contra h
    exact hv (JPSS.mem_smallS.mpr (by omega))
  have hEΨ : ∀ v : Place, N ≤ pr v → ExactAt Ψ (pr v) (β (pr v)) := fun v hv =>
    ExactAt.smul (JPSS.Reach.exactAt hR (hE v hv) fun w hw hwv => by
      have h1 : pr w = pr v := pr_eq hwv
      have h2 := JPSS.mem_smallS.mp (Finset.mem_coe.mp hw)
      omega) _
  let J : Place → ℕ := fun v => if h : v ∈ S then Classical.choose (hC v h) else 0
  have hJ : ∀ v ∈ S, 1 ≤ J v ∧ CutAt v (J v) Ψ := fun v hv => by
    have := Classical.choose_spec (hC v hv)
    simp only [J, hv, ↓reduceDIte]
    exact ⟨this.1, this.2.smul hΦ₁W _⟩
  obtain ⟨U, hUo, hU⟩ := hΨW.loc
  let L : Place → ℕ := fun v =>
    max (Classical.choose (exists_congr_le (n := r + 1) v hUo)) (J v)
  have hΨP : Ψ ∈ ifaceSub V hWV τ N β S J U := ⟨hΨV, hτΨ, hEΨ, fun v hv => (hJ v hv).2, hU⟩
  have hTP : ArchSpan Ψ ≤ ifaceSub V hWV τ N β S J U := by
    refine archSpan_le hΨP (fun Z hZ X => ?_) (fun Z hZ k hk => ?_)
    · have hs := (hVW.1 Z hZ.1).toSmoothAuto.realSmooth
      exact ⟨hVW.2.1.2.2 Z hZ.1 X, hZ.2.1.lieDeriv X,
        fun v hv => exactAt_lieDeriv hs (hZ.2.2.1 v hv) X,
        fun v hv => (hZ.2.2.2.1 v hv).lieDeriv hs (hWV Z hZ.1) X,
        fun u hu => by rw [← lieDeriv_rightFinite, hZ.2.2.2.2 u hu]⟩
    · exact ⟨hVW.2.1.2.1 Z hZ.1 k hk, hZ.2.1.rightReal k,
        fun v hv => exactAt_rightReal (hZ.2.2.1 v hv) k,
        fun v hv => (hZ.2.2.2.1 v hv).rightReal (hWV Z hZ.1) k, fun u hu => by
          show Selberg.rightReal k (Selberg.rightFinite u Z) = _
          rw [hZ.2.2.2.2 u hu]⟩
  have hgood : ∀ v : Place, N ≤ pr v → GoodPhi (finSBS (r := r) S L) v := fun v hv =>
    finSBS_good L fun h => by have := JPSS.mem_smallS.mp h; omega
  have hdβ := hd_of_ne hVW hn hc hΨV hΨ0 hτΨ hEΨ (finSBS_nonneg S L) hgood
    (finMass_finSBS_ne_zero S L)
  have hβ := hβ_of_diag N β hdβ
  set Sβ : ParameterSystem := fun p => Finset.univ.val.map (β p)
  have hshift : ∀ σ : ℝ, ((σ : ℂ) + ((τ - τ : ℝ) : ℂ) * Complex.I / ((r + 1 : ℕ) : ℂ)) = σ :=
    fun σ => by simp
  have hsplit : ∀ Z ∈ ArchSpan Ψ, ∀ Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ), (∀ x, 0 ≤ Φ x) →
      ∀ σ : ℝ, 1 < σ → HasProd (fun p : primesFrom N => rankinFactor Sβ Sβ p σ)
        (∏' p : primesFrom N, rankinFactor Sβ Sβ p σ) ∧
        RSGlobal.rsInt (Measure.rsMeasure (r + 1)) (fun g => Z g * starRingEnd ℂ (Z g)) Φ
          (finSBS S L) σ = (∏' p : primesFrom N, rankinFactor Sβ Sβ p σ) *
            ∑' a : JPSS.SPos (r + 1) N, boxT Z Z Φ (finSBS S L) σ a.1 := by
    intro Z hZ Φ hΦ σ hσ
    obtain ⟨hZV, hτZ, hEZ, -, -⟩ := hTP hZ
    have hZW := hWV Z hZV
    have hZc := hc Z hZV
    have hAd := RSGlobal.admissible_cusp hVW hn hZV hZc (hVW.1 Z hZV).toSmoothAuto
    have h := rsInt_eq_tsum_boxT hΦ (finSBS_nonneg S L) hσ hZW hZW hZc hZc hτZ hτZ hAd hAd
    rw [hshift] at h
    have hs := boxT_hsplit hZW hZW Sβ Sβ N σ β β hEZ hEZ hgood (fun p _ => rfl) (fun p _ => rfl)
      (hβ_strict hβ hσ) (hβ_strict hβ hσ) h.1 (hdβ σ hσ) (hdβ σ hσ)
    exact ⟨hs.1, h.2.trans hs.2⟩
  obtain ⟨c, hc0, hcS⟩ := CSof_real (r := r) S L J
  have hprod : ∀ σ : ℝ, 1 < σ → ∃ x : ℝ, 0 < x ∧
      (∏' p : primesFrom N, rankinFactor Sβ Sβ p σ) = x := fun σ hσ => by
    obtain ⟨Φb, hΦb, -⟩ := exists_schwartz_pos (r + 1)
    exact hasProd_self_pos (fun p _ => rfl) (hβ_strict hβ hσ)
      (hsplit Ψ (self_mem_archSpan Ψ) Φb hΦb σ hσ).1
  refine ⟨Ψ, fun Q hQ hψQ => Q.smul_mem _ (Fspan_le_of_stable hQ.1 hψQ hR.mem_Fspan), hΨw, hτΨ,
    hEΨ, finSBS S L, finMass_finSBS_ne_zero S L,
    fun σ => (∏' p : primesFrom N, rankinFactor Sβ Sβ p σ).re * c, fun σ hσ => ?_,
    fun Z hZ Φ hΦ σ hσ => ?_⟩
  · obtain ⟨x, hx0, hx⟩ := hprod σ hσ
    beta_reduce
    rw [hx, Complex.ofReal_re]
    exact mul_pos hx0 hc0
  obtain ⟨hZV, hτZ, hEZ, hCZ, hUZ⟩ := hTP hZ
  have hZW := hWV Z hZV
  have hZc := hc Z hZV
  have hAd := RSGlobal.admissible_cusp hVW hn hZV hZc (hVW.1 Z hZV).toSmoothAuto
  have hP : ∀ v ∈ S, RLoc v (L v) (J v) Z Z := fun v hv =>
    rloc_of_vecW hZW v (hJ v hv).1 (le_max_right _ _)
      (fun h k hk => funext fun g => by
        have hku : liftGL v (ofP v k) ∈ U := Classical.choose_spec
          (exists_congr_le (n := r + 1) v hUo) k (congr_anti (le_max_left _ _) hk)
        show whit Z (g.1.1, g.1.2 * liftGL v (ofP v (h * k))) =
          whit Z (g.1.1, g.1.2 * liftGL v (ofP v h))
        rw [map_mul, map_mul, ← mul_assoc]
        exact (whit_rightFinite Z _ (g.1.1, g.1.2 * liftGL v (ofP v h))).symm.trans
          (by rw [hUZ _ hku]))
      (fun h k hk => funext fun g => (hCZ v hv).2 g.1 g.2 h k hk)
      (fun h hne => by
        obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
        exact (hCZ v hv).1 g.1 g.2 h hg)
  have hKZ : ∀ v ∉ S, KInv v Z := fun v hv =>
    ((hEZ v (hnS v hv)) v (asIdeal_eq_span_pr v)).1
  refine ⟨integrable_archF_sigma hΦ (finSBS_nonneg S L) (finPart_finSBS_one S L) hσ hZW hZc hτZ hAd,
    ?_⟩
  obtain ⟨x, hx0, hx⟩ := hprod σ hσ
  rw [(hsplit Z hZ Φ hΦ σ hσ).2, hS_of_rloc hZW hZW S hSN L J hP hKZ hKZ Φ σ, iwInt_psiW,
    finPart_finSBS_one, norm_one, Complex.ofReal_one, one_mul, iwInt_norm_eq_rsArch _ _ hΦ, hx, hcS]
  push_cast
  rw [hx, Complex.ofReal_re]
  ring

theorem c1_local_iface {V W' : Submodule ℂ (AdelicGL (r + 1) → ℂ)} (hVW : IsAutomorphicRep V W')
    (hn : 2 ≤ r + 1) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {ψ : AdelicGL (r + 1) → ℂ} (hψ : ψ ∈ V)
    {τ : ℝ} (hτ : UnitCentral τ ψ) {N : ℕ} {β : ℕ → Fin (r + 1) → ℂ}
    (hE : ∀ v : Place, N ≤ pr v → ExactAt ψ (pr v) (β (pr v))) :
    ∃ T : Submodule ℂ (AdelicGL (r + 1) → ℂ), T ≤ V ∧
      (∀ Q : Submodule ℂ (AdelicGL (r + 1) → ℂ), IsStable Q → ψ ∈ Q → T ≤ Q) ∧
      (∀ Z ∈ T, ∀ X, Selberg.lieDeriv X Z ∈ T) ∧
      (∀ Z ∈ T, ∀ k, IsOrthogonal k → Selberg.rightReal k Z ∈ T) ∧
      (∃ φ' ∈ T, ∀ y, whit φ' (y, 1) = whit ψ (y, 1)) ∧
      ∃ Φf : Eisenstein.FinSB (r + 1), Eisenstein.finMass Φf 1 ≠ 0 ∧
      ∃ L : ℝ → ℝ, (∀ σ : ℝ, 1 < σ → 0 < L σ) ∧
      ∀ Z ∈ T, ∀ Φ : 𝓢(Eisenstein.Euc (r + 1), ℂ), (∀ x, 0 ≤ Φ x) → ∀ σ : ℝ, 1 < σ →
        Integrable (archF (fun y => whit Z (y, 1)) Φ σ) (iwMeas (r + 1)) ∧
        RSGlobal.rsInt (Measure.rsMeasure (r + 1)) (fun g => Z g * starRingEnd ℂ (Z g)) Φ Φf σ =
          (L σ : ℂ) * rsArch r σ (fun y => whit Z (y, 1)) (fun y => whit Z (y, 1)) Φ := by
  obtain ⟨φ', hQ, hw, -, -, Φf, hm, L, hL, hrel⟩ := c1_arch_iface hVW hn hc hψ hτ hE
  have hle : ∀ Q : Submodule ℂ (AdelicGL (r + 1) → ℂ), IsStable Q → ψ ∈ Q → ArchSpan φ' ≤ Q :=
    fun Q hQs hψQ => archSpan_le (hQ Q hQs hψQ) (fun Z hZ X => hQs.2.2 Z hZ X)
      (fun Z hZ k hk => hQs.2.1 Z hZ k hk)
  exact ⟨ArchSpan φ', hle V hVW.2.1 hψ, hle, fun Z hZ X => lieDeriv_mem_archSpan hZ X,
    fun Z hZ k hk => rightReal_mem_archSpan hZ hk, ⟨φ', self_mem_archSpan φ', hw⟩, Φf, hm, L, hL,
    hrel⟩

end Iface

end Selberg.Automorphic.RS
