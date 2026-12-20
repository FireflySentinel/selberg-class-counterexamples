module

public import SelbergOrthogonality.Automorphic.Measure.One
public import SelbergOrthogonality.Automorphic.Measure.Unimodular
public import SelbergOrthogonality.Automorphic.RS.EulerWhit
public import SelbergOrthogonality.Automorphic.Cusp.Hecke
public import SelbergOrthogonality.Automorphic.Cusp.Scalar
public import SelbergOrthogonality.Automorphic.RS.ConvFin
public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp
public import SelbergOrthogonality.Automorphic.Cusp.CentralReal
public import SelbergOrthogonality.Automorphic.Input
public import SelbergOrthogonality.Automorphic.Cusp.SatakeSplit

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Filter Matrix

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Measure Cusp Reduce

variable {n : ℕ}

theorem toOne_mul_right {a : AdelicGL n} (ha : adNorm a = 1) (x : AdelicGL n) :
    toOne (x * a) = toOne x * a := by
  unfold toOne
  rw [adNorm_mul, ha, mul_one, Prod.fst_mul, Prod.snd_mul, scal_mul_right]
  rfl

theorem map_mul_right_haar1 {a : AdelicGL n} (ha : adNorm a = 1) :
    (haar1 n).map (· * a) = haar1 n := by
  unfold haar1
  rw [Measure.map_map (measurable_mul_const a) measurable_toOne]
  have e1 : ((· * a) ∘ toOne) = toOne ∘ (· * a) := by
    funext x
    exact (toOne_mul_right ha x).symm
  rw [e1, ← Measure.map_map measurable_toOne (measurable_mul_const a)]
  have hpre : (· * a) ⁻¹' band n = band n := by
    ext x
    simp [band, adNorm_mul, ha]
  have e2 : ((haarA n).restrict (band n)).map (· * a) = (haarA n).restrict (band n) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map (measurable_mul_const a) measurableSet_band,
      map_mul_right_eq_self]
  rw [e2]

def LeftInv (f : AdelicGL n → ℂ) : Prop :=
  ∀ (γ : GL (Fin n) ℚ) (x : AdelicGL n), f (rationalPoint γ * x) = f x

theorem integral_rsMeasure_mul_right {a : AdelicGL n} (ha : adNorm a = 1) {F : AdelicGL n → ℂ}
    (hF : LeftInv F) : ∫ x, F (x * a) ∂rsMeasure n = ∫ x, F x ∂rsMeasure n := by
  have hmp : MeasurePreserving (· * a) (haar1 n) (haar1 n) :=
    ⟨measurable_mul_const a, map_mul_right_haar1 ha⟩
  have hemb : MeasurableEmbedding (· * a : AdelicGL n → AdelicGL n) :=
    (MeasurableEquiv.mulRight a).measurableEmbedding
  have hfd : IsFundamentalDomain (GL (Fin n) ℚ) ((· * a) ⁻¹' fundA n) (haar1 n) :=
    isFundamentalDomain_haar1.preimage_of_equiv hmp.quasiMeasurePreserving
      Function.bijective_id fun γ x => by simp only [id, smul_def, mul_assoc]
  rw [rsMeasure, ← hmp.setIntegral_preimage_emb hemb F (fundA n)]
  refine (hfd.setIntegral_eq isFundamentalDomain_haar1 fun γ x => ?_).symm
  show F (γ • x * a) = F (x * a)
  rw [smul_def, mul_assoc, hF]

def Rt (a : AdelicGL n) (f : AdelicGL n → ℂ) : AdelicGL n → ℂ := fun x => f (x * a)

theorem rt_rt (a b : AdelicGL n) (f : AdelicGL n → ℂ) : Rt a (Rt b f) = Rt (a * b) f := by
  funext x
  simp only [Rt, mul_assoc]

theorem LeftInv.rt {f : AdelicGL n → ℂ} (hf : LeftInv f) (a : AdelicGL n) : LeftInv (Rt a f) :=
  fun γ x => by
    simp only [Rt, mul_assoc]
    rw [hf]

theorem rt_fin (h : GL (Fin n) FiniteAdeles) (f : AdelicGL n → ℂ) :
    Rt ((1, h) : AdelicGL n) f = rightFinite h f := by
  funext x
  simp only [Rt, rightFinite]
  congr 1
  exact Prod.ext (mul_one _) rfl

theorem rt_pair (g : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (f : AdelicGL n → ℂ) :
    Rt ((g, h) : AdelicGL n) f = rightFinite h (rightReal g f) := rfl

def ip (f g : AdelicGL n → ℂ) : ℂ := ∫ x, f x * starRingEnd ℂ (g x) ∂rsMeasure n

theorem ip_rt {a : AdelicGL n} (ha : adNorm a = 1) {f g : AdelicGL n → ℂ} (hf : LeftInv f)
    (hg : LeftInv g) : ip (Rt a f) g = ip f (Rt a⁻¹ g) := by
  have h := integral_rsMeasure_mul_right ha
    (F := fun x => f x * starRingEnd ℂ (g (x * a⁻¹))) fun γ x => by
      simp only [mul_assoc]
      rw [hf, hg]
  simp only [mul_inv_cancel_right] at h
  exact h

theorem ip_rt_both {a : AdelicGL n} (ha : adNorm a = 1) {f g : AdelicGL n → ℂ} (hf : LeftInv f)
    (hg : LeftInv g) : ip (Rt a f) (Rt a g) = ip f g := by
  rw [ip_rt ha hf (hg.rt a), rt_rt, inv_mul_cancel]
  congr 1
  funext x
  simp [Rt]

theorem ip_smul_left (c : ℂ) (f g : AdelicGL n → ℂ) : ip (c • f) g = c * ip f g := by
  unfold ip
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem ip_smul_right (c : ℂ) (f g : AdelicGL n → ℂ) :
    ip f (c • g) = starRingEnd ℂ c * ip f g := by
  unfold ip
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem adNorm_one : adNorm (1 : AdelicGL n) = 1 := by
  rw [adNorm, Prod.fst_one, Prod.snd_one, Units.val_one, Units.val_one, det_one, abs_one, one_mul,
    det_one, finNorm_of_isIntUnit isUnit_one isIntUnit_one]

theorem adNorm_inv {a : AdelicGL n} (ha : adNorm a = 1) : adNorm a⁻¹ = 1 := by
  have h := adNorm_mul a a⁻¹
  rw [mul_inv_cancel, adNorm_one, ha, one_mul] at h
  exact h.symm

theorem ip_rt_right {a : AdelicGL n} (ha : adNorm a = 1) {f g : AdelicGL n → ℂ} (hf : LeftInv f)
    (hg : LeftInv g) : ip f (Rt a g) = ip (Rt a⁻¹ f) g := by
  rw [ip_rt (adNorm_inv ha) hf hg, inv_inv]

theorem heckePoint_unique {v : Place} {p k : ℕ} {t t' : GL (Fin n) FiniteAdeles}
    (ht : t ∈ heckePoint v p k) (ht' : t' ∈ heckePoint v p k) : t = t' := by
  apply Units.ext
  apply Reduce.matrix_ext_loc
  intro w
  rw [← Reduce.localComponent_eq_loc, ← Reduce.localComponent_eq_loc]
  by_cases hw : w = v
  · subst hw
    rw [ht.2, ht'.2]
  · rw [ht.1 w hw, ht'.1 w hw]

theorem finNorm_Kv {v : Place} {κ : GL (Fin n) FiniteAdeles} (hκ : κ ∈ localMaximalCompact v) :
    finNorm (κ : Matrix (Fin n) (Fin n) FiniteAdeles).det = 1 :=
  finNorm_of_isIntUnit (isUnit_det_GL _) (isIntUnit_det_Kf (localMaximalCompact_le_Kf v hκ))

theorem finNorm_dcoset (v : Place) {k : ℕ} (hk : k ≤ n) {r : GL (Fin n) FiniteAdeles}
    (hr : r ∈ heckeDoubleCoset v (pr v) k) :
    finNorm (r : Matrix (Fin n) (Fin n) FiniteAdeles).det = ((pr v : ℝ) ^ k)⁻¹ := by
  obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hr
  have e : ((κ₁ * t * κ₂ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles).det =
      (κ₁ : Matrix (Fin n) (Fin n) FiniteAdeles).det * (t : Matrix (Fin n) (Fin n) FiniteAdeles).det *
        (κ₂ : Matrix (Fin n) (Fin n) FiniteAdeles).det := by
    simp only [Units.val_mul, det_mul]
  rw [e, finNorm_mul ((isUnit_det_GL κ₁).mul (isUnit_det_GL t)) (isUnit_det_GL κ₂),
    finNorm_mul (isUnit_det_GL κ₁) (isUnit_det_GL t), finNorm_Kv h1, finNorm_Kv h2,
    finNorm_heckePoint (Fact.out : (pr v).Prime) (asIdeal_eq_span_pr v) hk ht, one_mul, mul_one]

def rsc (s : ℝ) : GL (Fin n) ℝ := expGL (s • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem rsc_val (s : ℝ) :
    ((rsc s : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar (Fin n) (Real.exp s) :=
  expGL_smul_one s

theorem rsc_add (a b : ℝ) : rsc (n := n) a * rsc b = rsc (a + b) := by
  apply Units.ext
  rw [Units.val_mul, rsc_val, rsc_val, rsc_val, ← map_mul, Real.exp_add]

theorem rsc_inv (a : ℝ) : (rsc (n := n) a)⁻¹ = rsc (-a) := by
  rw [inv_eq_iff_mul_eq_one, rsc_add, add_neg_cancel]
  apply Units.ext
  rw [rsc_val, Real.exp_zero, map_one, Units.val_one]

theorem abs_det_rsc (s : ℝ) :
    |((rsc s : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = Real.exp (n * s) := by
  rw [rsc_val, Matrix.scalar_apply, det_diagonal, prod_const, card_univ, Fintype.card_fin,
    abs_of_pos (pow_pos (Real.exp_pos s) n), ← Real.exp_nat_mul]

def RealCentral (φ : AdelicGL n → ℂ) (μ : ℂ) : Prop :=
  ∀ s : ℝ, rightReal (rsc s) φ = Complex.exp (μ * s) • φ

def sk (v : Place) (n k : ℕ) : ℝ := k * Real.log (pr v) / n

theorem exp_n_sk (v : Place) {k : ℕ} (hn : n ≠ 0) :
    Real.exp (n * sk v n k) = (pr v : ℝ) ^ k := by
  have hp : (0 : ℝ) < pr v := by exact_mod_cast (Fact.out : (pr v).Prime).pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [sk, show (n : ℝ) * (k * Real.log (pr v) / n) = k * Real.log (pr v) by field_simp,
    Real.exp_nat_mul, Real.exp_log hp]

theorem adNorm_sk (v : Place) {k : ℕ} (hn : n ≠ 0) (hk : k ≤ n) {r : GL (Fin n) FiniteAdeles}
    (hr : r ∈ heckeDoubleCoset v (pr v) k) :
    adNorm ((rsc (sk v n k), r) : AdelicGL n) = 1 := by
  have hp : (0 : ℝ) < pr v := by exact_mod_cast (Fact.out : (pr v).Prime).pos
  rw [adNorm, abs_det_rsc, exp_n_sk v hn, finNorm_dcoset v hk hr,
    mul_inv_cancel₀ (pow_pos hp k).ne']

def Tk (v : Place) (n k : ℕ) : GL (Fin n) FiniteAdeles :=
  liftGL v (ofP v (pN (p := pr v) (ind (tS n k))))

theorem tk_mem (v : Place) (k : ℕ) : Tk v n k ∈ heckePoint v (pr v) k := heckeT_mem v k

theorem pN_rev (v : Place) {k : ℕ} (hk : k ≤ n) :
    pN (p := pr v) (ind (tS n n)) * (pN (ind (tS n (n - k))))⁻¹ =
      pGL Fin.revPerm * pN (ind (tS n k)) * (pGL Fin.revPerm)⁻¹ := by
  rw [pGL_mul_pN_mul]
  have e : ind (tS n n) = (fun i => ind (tS n k) (Fin.revPerm⁻¹ i)) + ind (tS n (n - k)) := by
    funext i
    have hi := i.2
    simp only [Pi.add_apply, ind, tS, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> omega
  rw [e, pN_add, mul_inv_cancel_right]

theorem tk_mul_inv (v : Place) {k : ℕ} (hk : k ≤ n) :
    Tk v n n * (Tk v n (n - k))⁻¹ =
      liftGL v (ofP v (pGL Fin.revPerm)) * Tk v n k * (liftGL v (ofP v (pGL Fin.revPerm)))⁻¹ := by
  have h := congrArg (fun g => liftGL v (ofP v g)) (pN_rev v hk)
  simp only [map_mul, map_inv] at h
  exact h

theorem heckePt_mul_inv_mem (v : Place) {k : ℕ} (hk : k ≤ n) {r : GL (Fin n) FiniteAdeles}
    (hr : r ∈ heckeDoubleCoset v (pr v) (n - k)) :
    heckePt v (pr v) (Fact.out : (pr v).Prime).ne_zero * r⁻¹ ∈ heckeDoubleCoset v (pr v) k := by
  obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hr
  set z := heckePt (n := n) v (pr v) (Fact.out : (pr v).Prime).ne_zero with hzdef
  have hz : z = Tk v n n := heckePoint_unique (heckePt_mem v _ _) (heckeT_mem v n)
  have htt : t = Tk v n (n - k) := heckePoint_unique ht (heckeT_mem v (n - k))
  set W : GL (Fin n) FiniteAdeles := liftGL v (ofP v (pGL Fin.revPerm))
  have hW : W ∈ localMaximalCompact v := liftGL_mem_Kv v (pGL_mem_K _)
  have hc : z * κ₂⁻¹ = κ₂⁻¹ * z := scGL_comm _ _
  refine ⟨κ₂⁻¹ * W, mul_mem_localMaximalCompact (inv_mem_localMaximalCompact h2) hW, W⁻¹ * κ₁⁻¹,
    mul_mem_localMaximalCompact (inv_mem_localMaximalCompact hW) (inv_mem_localMaximalCompact h1),
    Tk v n k, heckeT_mem v k, ?_⟩
  calc z * (κ₁ * t * κ₂)⁻¹ = z * κ₂⁻¹ * t⁻¹ * κ₁⁻¹ := by group
    _ = κ₂⁻¹ * (z * t⁻¹) * κ₁⁻¹ := by rw [hc]; group
    _ = κ₂⁻¹ * W * Tk v n k * (W⁻¹ * κ₁⁻¹) := by
      rw [hz, htt, tk_mul_inv v hk]
      simp only [W, mul_assoc]

theorem ip_dcoset {v : Place} {f g : AdelicGL n → ℂ} (hf : LeftInv f) (hg : LeftInv g)
    (hfK : KInv v f) (hgK : KInv v g) (s : GL (Fin n) ℝ) {κ₁ κ₂ t : GL (Fin n) FiniteAdeles}
    (h1 : κ₁ ∈ localMaximalCompact v) (h2 : κ₂ ∈ localMaximalCompact v) :
    ip (Rt ((s, κ₁ * t * κ₂) : AdelicGL n) f) g = ip (Rt ((s, t) : AdelicGL n) f) g := by
  have e : Rt ((s, κ₁ * t * κ₂) : AdelicGL n) f = Rt ((1, κ₁) : AdelicGL n) (Rt (s, t) f) := by
    rw [rt_rt]
    have : ((s, κ₁ * t * κ₂) : AdelicGL n) = (1, κ₁) * (s, t) * (1, κ₂) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [this, ← rt_rt _ ((1, κ₂) : AdelicGL n), rt_fin, hfK κ₂ h2]
  have hn1 : adNorm ((1, κ₁) : AdelicGL n) = 1 := by
    rw [adNorm_of_mem_Kf (localMaximalCompact_le_Kf v h1)]
    simp
  rw [e, ip_rt hn1 (hf.rt _) hg, Prod.inv_mk, inv_one, rt_fin,
    hgK _ (inv_mem_localMaximalCompact h1)]

theorem ip_sum_left {ι : Type*} (s : Finset ι) (F : ι → AdelicGL n → ℂ) (g : AdelicGL n → ℂ)
    (hF : ∀ i ∈ s, Integrable (fun x => F i x * starRingEnd ℂ (g x)) (rsMeasure n)) :
    ip (∑ i ∈ s, F i) g = ∑ i ∈ s, ip (F i) g := by
  unfold ip
  rw [← integral_finsetSum s hF]
  congr 1
  funext x
  rw [Finset.sum_apply, Finset.sum_mul]

theorem ip_sum_right {ι : Type*} (s : Finset ι) (f : AdelicGL n → ℂ) (G : ι → AdelicGL n → ℂ)
    (hG : ∀ i ∈ s, Integrable (fun x => f x * starRingEnd ℂ (G i x)) (rsMeasure n)) :
    ip f (∑ i ∈ s, G i) = ∑ i ∈ s, ip f (G i) := by
  unfold ip
  rw [← integral_finsetSum s hG]
  congr 1
  funext x
  rw [Finset.sum_apply, map_sum, Finset.mul_sum]

theorem rt_rsc {f : AdelicGL n → ℂ} {μ : ℂ} (hc : RealCentral f μ) (s : ℝ)
    (r : GL (Fin n) FiniteAdeles) :
    Rt ((rsc s, r) : AdelicGL n) f = Complex.exp (μ * s) • rightFinite r f := by
  rw [rt_pair, hc]
  rfl

theorem sum_rt_rsc {v : Place} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {f : AdelicGL n → ℂ}
    {β : Fin n → ℂ} {μ : ℂ} (he : ExactAt f (pr v) β) (hc : RealCentral f μ) (s : ℝ) :
    ∑ r ∈ adR v n k, Rt ((rsc s, r) : AdelicGL n) f =
      (Complex.exp (μ * s) * satakeCoef n (pr v) k β) • f := by
  simp only [rt_rsc hc]
  rw [← Finset.smul_sum, ← heckeL_apply,
    (he v (asIdeal_eq_span_pr v)).2 k hk1 hk _ (isCosetReps_adR v hk), smul_smul]

theorem card_mul_ip {v : Place} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {f g : AdelicGL n → ℂ}
    {β : Fin n → ℂ} {μ : ℂ} (hf : LeftInv f) (hg : LeftInv g) (he : ExactAt f (pr v) β)
    (hgK : KInv v g) (hc : RealCentral f μ)
    (hI : ∀ h, Integrable (fun x => rightFinite h f x * starRingEnd ℂ (g x)) (rsMeasure n)) :
    ((adR v n k).card : ℂ) * ip (Rt ((rsc (sk v n k), Tk v n k) : AdelicGL n) f) g =
      Complex.exp (μ * sk v n k) * satakeCoef n (pr v) k β * ip f g := by
  have hK := (he v (asIdeal_eq_span_pr v)).1
  have hR := isCosetReps_adR (n := n) v hk
  have hconst : ∀ r ∈ adR v n k, ip (Rt ((rsc (sk v n k), r) : AdelicGL n) f) g =
      ip (Rt ((rsc (sk v n k), Tk v n k) : AdelicGL n) f) g := by
    intro r hr
    obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hR.1 r hr
    rw [ip_dcoset hf hg hK hgK _ h1 h2, heckePoint_unique ht (tk_mem v k)]
  have hint : ∀ r ∈ adR v n k, Integrable
      (fun x => Rt ((rsc (sk v n k), r) : AdelicGL n) f x * starRingEnd ℂ (g x)) (rsMeasure n) := by
    intro r _
    rw [rt_rsc hc]
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      (hI r).const_mul (Complex.exp (μ * sk v n k))
  rw [← ip_smul_left (Complex.exp (μ * sk v n k) * satakeCoef n (pr v) k β) f g,
    ← sum_rt_rsc hk1 hk he hc, ip_sum_left _ _ _ hint,
    Finset.sum_congr rfl hconst, sum_const, nsmul_eq_mul]

def cz (v : Place) (n : ℕ) : AdelicGL n :=
  (rsc (Real.log (pr v)), heckePt v (pr v) (Fact.out : (pr v).Prime).ne_zero)

theorem adNorm_cz (v : Place) : adNorm (cz v n) = 1 := by
  have hp : (0 : ℝ) < pr v := by exact_mod_cast (Fact.out : (pr v).Prime).pos
  rw [cz, adNorm, abs_det_rsc, Real.exp_nat_mul, Real.exp_log hp,
    finNorm_heckePoint (Fact.out : (pr v).Prime) (asIdeal_eq_span_pr v) le_rfl (heckePt_mem v _ _),
    mul_inv_cancel₀ (pow_pos hp n).ne']

theorem rt_cz {v : Place} (hn : 1 ≤ n) {f : AdelicGL n → ℂ} {β : Fin n → ℂ} {μ : ℂ}
    (he : ExactAt f (pr v) β) (hc : RealCentral f μ) :
    Rt (cz v n) f = (Complex.exp (μ * Real.log (pr v)) * satakeCoef n (pr v) n β) • f := by
  rw [cz, rt_rsc hc, ← smul_smul]
  congr 1
  have h := (he v (asIdeal_eq_span_pr v)).2 n hn le_rfl _
    (isCosetReps_heckePt v (pr v) (Fact.out : (pr v).Prime).ne_zero)
  rw [heckeL_apply, Finset.sum_singleton] at h
  exact h

theorem central_rel {v : Place} (hn : 1 ≤ n) {f g : AdelicGL n → ℂ} {β β' : Fin n → ℂ}
    {μ μ' : ℂ} (hf : LeftInv f) (hg : LeftInv g) (he : ExactAt f (pr v) β)
    (he' : ExactAt g (pr v) β') (hc : RealCentral f μ) (hc' : RealCentral g μ') :
    Complex.exp (μ * Real.log (pr v)) * satakeCoef n (pr v) n β *
      (starRingEnd ℂ (Complex.exp (μ' * Real.log (pr v)) * satakeCoef n (pr v) n β') * ip f g) =
      ip f g := by
  have h := ip_rt_both (adNorm_cz v (n := n)) hf hg
  rw [rt_cz hn he hc, rt_cz hn he' hc', ip_smul_left, ip_smul_right] at h
  exact h

theorem card_mul_ip_right {v : Place} {k : ℕ} (hk1 : k + 1 ≤ n) {f g : AdelicGL n → ℂ}
    {β' : Fin n → ℂ} {μ' : ℂ} (hf : LeftInv f) (hg : LeftInv g) (hfK : KInv v f)
    (he : ExactAt g (pr v) β') (hc : RealCentral g μ')
    (hI : ∀ h, Integrable (fun x => f x * starRingEnd ℂ (rightFinite h g x)) (rsMeasure n)) :
    ((adR v n (n - k)).card : ℂ) *
        starRingEnd ℂ (Complex.exp (μ' * Real.log (pr v)) * satakeCoef n (pr v) n β') *
        ip (Rt ((rsc (sk v n k), Tk v n k) : AdelicGL n) f) g =
      starRingEnd ℂ (Complex.exp (μ' * sk v n (n - k)) * satakeCoef n (pr v) (n - k) β') *
        ip f g := by
  have hn : n ≠ 0 := by omega
  have hk : k ≤ n := by omega
  have hgK := (he v (asIdeal_eq_span_pr v)).1
  have hR := isCosetReps_adR (n := n) v (Nat.sub_le n k)
  have hcz : cz v n = (rsc (Real.log (pr v)),
      heckePt v (pr v) (Fact.out : (pr v).Prime).ne_zero) := rfl
  have hterm : ∀ r ∈ adR v n (n - k), ip f (Rt ((rsc (sk v n (n - k)), r) : AdelicGL n) g) =
      starRingEnd ℂ (Complex.exp (μ' * Real.log (pr v)) * satakeCoef n (pr v) n β') *
        ip (Rt ((rsc (sk v n k), Tk v n k) : AdelicGL n) f) g := by
    intro r hr
    have hb := adNorm_sk v hn (Nat.sub_le n k) (hR.1 r hr)
    have hinv : ((rsc (sk v n (n - k)), r) : AdelicGL n)⁻¹ =
        (cz v n)⁻¹ * ((rsc (sk v n k),
          heckePt v (pr v) (Fact.out : (pr v).Prime).ne_zero * r⁻¹) : AdelicGL n) := by
      rw [hcz]
      refine Prod.ext ?_ ?_
      · simp only [Prod.inv_mk, Prod.mk_mul_mk, rsc_inv, rsc_add]
        congr 1
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        simp only [sk]
        rw [Nat.cast_sub hk]
        field_simp
        ring
      · simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel_left]
    obtain ⟨κ₁, h1, κ₂, h2, t, ht, ht'⟩ := heckePt_mul_inv_mem v hk (hR.1 r hr)
    rw [ip_rt_right hb hf hg, hinv, ← rt_rt, ip_rt (adNorm_inv (adNorm_cz v)) (hf.rt _) hg,
      inv_inv, rt_cz (by omega) he hc, ip_smul_right, ht',
      ip_dcoset hf hg hfK hgK _ h1 h2, heckePoint_unique ht (tk_mem v k)]
  have hint : ∀ r ∈ adR v n (n - k), Integrable
      (fun x => f x * starRingEnd ℂ (Rt ((rsc (sk v n (n - k)), r) : AdelicGL n) g x))
        (rsMeasure n) := by
    intro r _
    rw [rt_rsc hc]
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm] using
      (hI r).const_mul (starRingEnd ℂ (Complex.exp (μ' * sk v n (n - k))))
  rw [← ip_smul_right, ← sum_rt_rsc (by omega) (Nat.sub_le n k) he hc, ip_sum_right _ _ _ hint,
    Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_assoc]

theorem ae_zero_of_ip_self {g : AdelicGL n → ℂ}
    (hg : Integrable (fun x => g x * starRingEnd ℂ (g x)) (rsMeasure n)) (h0 : ip g g = 0) :
    ∀ᵐ x ∂rsMeasure n, g x = 0 := by
  have hre : Integrable (fun x => Complex.normSq (g x)) (rsMeasure n) := by
    have := hg.re
    simpa [Complex.mul_conj] using this
  have h1 : ∫ x, Complex.normSq (g x) ∂rsMeasure n = 0 := by
    have e : ip g g = ((∫ x, Complex.normSq (g x) ∂rsMeasure n : ℝ) : ℂ) := by
      rw [ip, ← integral_complex_ofReal]
      congr 1
      funext x
      rw [Complex.mul_conj]
    rw [e] at h0
    exact_mod_cast h0
  have hae : (fun x => Complex.normSq (g x)) =ᵐ[rsMeasure n] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg _) hre).mp h1
  filter_upwards [hae] with x hx
  exact Complex.normSq_eq_zero.mp hx

theorem ip_eq_zero_of_self {f g : AdelicGL n → ℂ}
    (hg : Integrable (fun x => g x * starRingEnd ℂ (g x)) (rsMeasure n)) (h0 : ip g g = 0) :
    ip f g = 0 := by
  unfold ip
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_zero_of_ip_self hg h0] with x hx
  simp [hx]

theorem card_adR_ne_zero (v : Place) {k : ℕ} (hk : k ≤ n) : ((adR v n k).card : ℂ) ≠ 0 := by
  have hR := isCosetReps_adR (n := n) v hk
  obtain ⟨r, ⟨hr, -⟩, -⟩ := hR.2 (Tk v n k) ⟨1, one_mem_localMaximalCompact v, 1,
    one_mem_localMaximalCompact v, Tk v n k, heckeT_mem v k, by group⟩
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨r, hr⟩)

theorem exact_rel {v : Place} {φ φ' : AdelicGL n → ℂ} {β β' : Fin n → ℂ} {μ μ' : ℂ}
    (hl : LeftInv φ) (hl' : LeftInv φ') (he : ExactAt φ (pr v) β) (he' : ExactAt φ' (pr v) β')
    (hc : RealCentral φ μ) (hc' : RealCentral φ' μ')
    (hI : ∀ h h', Integrable (fun x => rightFinite h φ x * starRingEnd ℂ (rightFinite h' φ' x))
      (rsMeasure n))
    (hI' : ∀ h h', Integrable (fun x => rightFinite h φ' x * starRingEnd ℂ (rightFinite h' φ' x))
      (rsMeasure n))
    (hX : ip φ φ' ≠ 0) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    Complex.exp (μ * sk v n k) * satakeCoef n (pr v) k β =
      Complex.exp (μ' * sk v n k) * satakeCoef n (pr v) k β' := by
  have hn : 1 ≤ n := hk1.trans hk
  have hX' : ip φ' φ' ≠ 0 := fun h0 =>
    hX (ip_eq_zero_of_self (by simpa only [rightFinite_one] using hI' 1 1) h0)
  set E' := Complex.exp (μ' * Real.log (pr v)) * satakeCoef n (pr v) n β' with hE'
  have hEE : E' * starRingEnd ℂ E' = 1 := by
    have h := central_rel hn hl' hl' he' he' hc' hc'
    rw [← hE', ← mul_assoc] at h
    exact mul_right_cancel₀ hX' (h.trans (one_mul _).symm)
  have hcE : starRingEnd ℂ E' ≠ 0 := right_ne_zero_of_mul_eq_one hEE
  rcases Nat.lt_or_ge k n with hkn | hkn
  · have hφK := (he v (asIdeal_eq_span_pr v)).1
    have hφK' := (he' v (asIdeal_eq_span_pr v)).1
    have h1 := card_mul_ip hk1 hk hl hl' he hφK' hc fun h => by
      simpa only [rightFinite_one] using hI h 1
    have h1' := card_mul_ip hk1 hk hl' hl' he' hφK' hc' fun h => by
      simpa only [rightFinite_one] using hI' h 1
    have h2 := card_mul_ip_right (k := k) (by omega) hl hl' hφK he' hc' fun h => by
      simpa only [rightFinite_one] using hI 1 h
    have h2' := card_mul_ip_right (k := k) (by omega) hl' hl' hφK' he' hc' fun h => by
      simpa only [rightFinite_one] using hI' 1 h
    rw [← hE'] at h2 h2'
    set N := ((adR v n k).card : ℂ)
    set N' := ((adR v n (n - k)).card : ℂ)
    set D := starRingEnd ℂ (Complex.exp (μ' * sk v n (n - k)) * satakeCoef n (pr v) (n - k) β')
    have k1 : N' * starRingEnd ℂ E' * (Complex.exp (μ * sk v n k) * satakeCoef n (pr v) k β) =
        N * D := by
      refine mul_right_cancel₀ hX ?_
      linear_combination (-(N' * starRingEnd ℂ E')) * h1 + N * h2
    have k1' : N' * starRingEnd ℂ E' * (Complex.exp (μ' * sk v n k) * satakeCoef n (pr v) k β') =
        N * D := by
      refine mul_right_cancel₀ hX' ?_
      linear_combination (-(N' * starRingEnd ℂ E')) * h1' + N * h2'
    exact mul_left_cancel₀ (mul_ne_zero (card_adR_ne_zero v (Nat.sub_le n k)) hcE) (k1.trans k1'.symm)
  · obtain rfl : k = n := le_antisymm hk hkn
    have hs : sk v k k = Real.log (pr v) := by
      have hn' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [sk]
      field_simp
    have h := central_rel hn hl hl' he he' hc hc'
    rw [← hE', ← mul_assoc] at h
    have h3 : Complex.exp (μ * Real.log (pr v)) * satakeCoef k (pr v) k β * starRingEnd ℂ E' =
        E' * starRingEnd ℂ E' :=
      (mul_right_cancel₀ hX (h.trans (one_mul _).symm)).trans hEE.symm
    rw [hs]
    exact mul_right_cancel₀ hcE h3

def g1par (v : Place) (n : ℕ) (β : Fin n → ℂ) (μ : ℂ) : Multiset ℂ :=
  univ.val.map fun i => β i * Complex.exp (μ * Real.log (pr v) / n)

theorem g1par_eq {v : Place} {φ φ' : AdelicGL n → ℂ} {β β' : Fin n → ℂ} {μ μ' : ℂ}
    (hl : LeftInv φ) (hl' : LeftInv φ') (he : ExactAt φ (pr v) β) (he' : ExactAt φ' (pr v) β')
    (hc : RealCentral φ μ) (hc' : RealCentral φ' μ')
    (hI : ∀ h h', Integrable (fun x => rightFinite h φ x * starRingEnd ℂ (rightFinite h' φ' x))
      (rsMeasure n))
    (hI' : ∀ h h', Integrable (fun x => rightFinite h φ' x * starRingEnd ℂ (rightFinite h' φ' x))
      (rsMeasure n))
    (hX : ip φ φ' ≠ 0) : g1par v n β μ = g1par v n β' μ' := by
  have hm : ∀ (γ : Fin n → ℂ) (ν : ℂ), g1par v n γ ν =
      (univ.val.map γ).map (· * Complex.exp (ν * Real.log (pr v) / n)) := fun γ ν => by
    rw [g1par, Multiset.map_map]
    rfl
  refine eq_of_esymm (by simp [g1par]) fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [Multiset.esymm]
  have hkn : k ≤ n := by simpa [g1par] using hk
  have h := exact_rel hl hl' he he' hc hc' hI hI' hX hk1 hkn
  have hck : ∀ ν : ℂ, Complex.exp (ν * Real.log (pr v) / n) ^ k = Complex.exp (ν * (sk v n k : ℝ)) := by
    intro ν
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [sk]
    push_cast
    ring
  have hp : (0 : ℝ) < pr v := by exact_mod_cast (Fact.out : (pr v).Prime).pos
  have hP : (((pr v : ℝ) ^ ((k * (n - k) : ℕ) / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hp _).ne'
  rw [hm, hm, esymm_map_mul, esymm_map_mul, hck, hck]
  unfold satakeCoef at h
  apply mul_left_cancel₀ hP
  linear_combination h

def exactSub (β : ℕ → Fin n → ℂ) : Submodule ℂ (AdelicGL n → ℂ) where
  carrier := {ψ | ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt ψ p (β p)}
  add_mem' := fun ha hb => by
    filter_upwards [ha, hb] with p h1 h2 hp
    exact ExactAt.add (h1 hp) (h2 hp)
  zero_mem' := Eventually.of_forall fun _ _ => ExactAt.zero
  smul_mem' := fun c _ ha => by
    filter_upwards [ha] with p h1 hp
    exact ExactAt.smul (h1 hp) c

theorem exactAt_lieDeriv {ψ : AdelicGL n → ℂ} (hψ : RealSmooth ψ) {p : ℕ} {β : Fin n → ℂ}
    (he : ExactAt ψ p β) (X : Matrix (Fin n) (Fin n) ℝ) :
    ExactAt (Selberg.lieDeriv X ψ) p β := by
  intro v hv
  obtain ⟨hK, hT⟩ := he v hv
  refine ⟨fun κ hκ => ?_, fun k hk1 hk R hR => ?_⟩
  · rw [← lieDeriv_rightFinite, hK κ hκ]
  · rw [heckeL_apply]
    simp only [← lieDeriv_rightFinite]
    rw [← lieDeriv_sum X R fun r _ => hψ.rightFinite r, ← heckeL_apply, hT k hk1 hk R hR,
      lieDeriv_smul]

theorem realCentral_of_lieDeriv {ψ : AdelicGL n → ℂ} (hψ : RealSmooth ψ) {μ : ℂ}
    (h : Selberg.lieDeriv 1 ψ = μ • ψ) : RealCentral ψ μ := by
  intro s
  funext g
  let u : ℕ → ℝ → ℂ := fun i t =>
    if i = 0 then ψ (g.1 * expGL (t • (1 : Matrix (Fin n) (Fin n) ℝ)), g.2) else 0
  have hu : ∀ i t, HasDerivAt (u i) (μ * u i t + u (i + 1) t) t := by
    intro i t
    rcases i with _ | i
    · have h1 := hψ.hasDerivAt_lie 1 g.1 g.2 t
      rw [h] at h1
      simpa [u] using h1
    · simpa [u] using hasDerivAt_const t (0 : ℂ)
  have h2 := ode_chain u μ 1 hu (fun t => by simp [u]) 1 0 (by simp) s
  simpa [u, polyExp, rightReal, rsc, Cusp.expGL_zero] using h2

theorem exists_realCentral {V W : Submodule ℂ (AdelicGL n → ℂ)} (hVW : IsAutomorphicRep V W)
    (hn : 1 ≤ n) {β : ℕ → Fin n → ℂ} {φ₀ : AdelicGL n → ℂ} (h0 : φ₀ ∈ V) (h0ne : φ₀ ≠ 0)
    (h0e : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ₀ p (β p)) :
    ∃ φ ∈ V, φ ≠ 0 ∧ (∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ p (β p)) ∧
      ∃ μ, RealCentral φ μ := by
  obtain ⟨W₀, hfin, hφW, hW₀⟩ := (hVW.1 φ₀ h0).zFinite
  let F : Submodule ℂ (AdelicGL n → ℂ) := W₀ ⊓ (V ⊓ exactSub β)
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_inf_left W₀ _
  have hsm : ∀ ψ ∈ F, RealSmooth ψ := fun ψ hψ => (hVW.1 ψ hψ.2.1).realSmooth
  have hFD : ∀ ψ ∈ F, Selberg.lieDeriv 1 ψ ∈ F := fun ψ hψ =>
    ⟨by rw [← (hsm ψ hψ).casimir_one]; exact hW₀ 1 le_rfl hn ψ hψ.1,
      hVW.2.1.2.2 ψ hψ.2.1 1,
      Eventually.mono (show ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt ψ p (β p) from hψ.2.2)
        fun p hp hpr => exactAt_lieDeriv (hsm ψ hψ) (hp hpr) 1⟩
  let D : Module.End ℂ F :=
    { toFun := fun ψ => ⟨Selberg.lieDeriv 1 ψ, hFD ψ ψ.2⟩
      map_add' := fun a b =>
        Subtype.ext (lieDeriv_add (hsm _ a.2).lieSmooth (hsm _ b.2).lieSmooth)
      map_smul' := fun c a => Subtype.ext (lieDeriv_smul 1 c (a : AdelicGL n → ℂ)) }
  have hF0 : (⟨φ₀, hφW, h0, h0e⟩ : F) ≠ 0 := fun h => h0ne (congrArg Subtype.val h)
  have : Nontrivial F := ⟨⟨_, 0, hF0⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue D
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hDx : D x = μ • x := hx.apply_eq_smul
  refine ⟨x, x.2.2.1, fun h => (Module.End.hasEigenvector_iff.mp hx).2 (Subtype.ext h), x.2.2.2,
    μ, realCentral_of_lieDeriv (hsm _ x.2) (congrArg Subtype.val hDx)⟩

theorem pr_symm {p : ℕ} (hp : p.Prime) :
    pr (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩ : Place) = p :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

theorem mul_rsc (g : GL (Fin n) ℝ) (s : ℝ) : g * rsc s = scal (Real.exp s) g := by
  apply Units.ext
  rw [Units.val_mul, rsc_val, val_scal (Real.exp_pos s).ne', Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

theorem toOne_eq_mul (x : AdelicGL n) : ∃ s : ℝ, toOne x = x * ((rsc s, 1) : AdelicGL n) := by
  refine ⟨Real.log (adNorm x ^ (-(n : ℝ)⁻¹)), Prod.ext ?_ ?_⟩
  · rw [Prod.fst_mul, mul_rsc, Real.exp_log (scalar_pos x)]
    rfl
  · rw [Prod.snd_mul, mul_one]
    rfl

theorem RealCentral.apply {φ : AdelicGL n → ℂ} {μ : ℂ} (hc : RealCentral φ μ) (s : ℝ)
    (x : AdelicGL n) : φ (x * ((rsc s, 1) : AdelicGL n)) = Complex.exp (μ * s) * φ x := by
  have h := congrFun (hc s) x
  simp only [rightReal, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact congrArg φ (Prod.ext rfl (mul_one _))

theorem adNorm_rsc (s : ℝ) : adNorm ((rsc s, 1) : AdelicGL n) = Real.exp (n * s) := by
  show |((rsc s : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| *
    finNorm ((1 : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles).det = _
  rw [abs_det_rsc, Units.val_one, det_one, finNorm_of_isIntUnit isUnit_one isIntUnit_one, mul_one]

theorem ip_self_ne_zero (hn : 1 ≤ n) {φ : AdelicGL n → ℂ} (hφc : Continuous φ) (hl : LeftInv φ)
    {μ : ℂ} (hc : RealCentral φ μ)
    (hI : Integrable (fun x => φ x * starRingEnd ℂ (φ x)) (rsMeasure n)) (h0 : φ ≠ 0) :
    ip φ φ ≠ 0 := by
  intro hz
  set S : Set (AdelicGL n) := {x | φ x ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun hφc continuous_const
  have hS : MeasurableSet S := hSo.measurableSet
  have h1 : rsMeasure n S = 0 := ae_iff.mp (ae_zero_of_ip_self hI hz)
  rw [rsMeasure, Measure.restrict_apply hS] at h1
  have h2 : haar1 n S = 0 := isFundamentalDomain_haar1.measure_zero_of_invariant S
    (fun γ => by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      show φ (γ⁻¹ • x) ≠ 0 ↔ φ x ≠ 0
      rw [smul_def, hl]) h1
  rw [haar1, Measure.map_apply measurable_toOne hS,
    Measure.restrict_apply (measurable_toOne hS)] at h2
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp h0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set s₀ : ℝ := 1 / 2 - Real.log (adNorm x₀) / n
  have hy : adNorm (x₀ * ((rsc s₀, 1) : AdelicGL n)) = Real.exp (n / 2) := by
    rw [adNorm_mul, adNorm_rsc, ← Real.exp_log (adNorm_pos x₀), ← Real.exp_add]
    congr 1
    simp only [s₀]
    field_simp
    ring
  set U : Set (AdelicGL n) := S ∩ adNorm ⁻¹' Ioo 1 (Real.exp n)
  have hUo : IsOpen U := hSo.inter (isOpen_Ioo.preimage continuous_adNorm)
  have hUne : U.Nonempty := by
    refine ⟨x₀ * ((rsc s₀, 1) : AdelicGL n), ?_, ?_⟩
    · show φ (x₀ * ((rsc s₀, 1) : AdelicGL n)) ≠ 0
      rw [hc.apply]
      exact mul_ne_zero (Complex.exp_ne_zero _) hx₀
    · show adNorm (x₀ * ((rsc s₀, 1) : AdelicGL n)) ∈ Ioo 1 (Real.exp n)
      rw [hy]
      exact ⟨Real.one_lt_exp_iff.mpr (by positivity), Real.exp_lt_exp.mpr (by linarith)⟩
  have hUsub : U ⊆ toOne ⁻¹' S ∩ band n := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, Ioo_subset_Ico_self hz2⟩
    obtain ⟨s, hs⟩ := toOne_eq_mul z
    show φ (toOne z) ≠ 0
    rw [hs, hc.apply]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz1
  exact (hUo.measure_pos (haarA n) hUne).ne' (measure_mono_null hUsub h2)

theorem satakeCoef_top (p : ℕ) (β : Fin n → ℂ) : satakeCoef n p n β = (univ.val.map β).prod := by
  have hc : Multiset.card (univ.val.map β) = n := by simp
  have hs := Multiset.powersetCard_self (univ.val.map β)
  rw [hc] at hs
  rw [satakeCoef, Nat.sub_self, mul_zero, Nat.cast_zero, zero_div, Real.rpow_zero,
    Complex.ofReal_one, one_mul, Multiset.esymm, hs]
  simp

theorem re_eq_zero_of_central (hn : 2 ≤ n) {V W : Submodule ℂ (AdelicGL n → ℂ)}
    (hVW : IsAutomorphicRep V W) (hc : ∀ ψ ∈ V, IsCuspForm ψ) {φ : AdelicGL n → ℂ} (hφ : φ ∈ V)
    (h0 : φ ≠ 0) {β : ℕ → Fin n → ℂ} (he : ∀ᶠ p : ℕ in atTop, p.Prime → ExactAt φ p (β p))
    (hN : ∀ᶠ p : ℕ in atTop, p.Prime → ‖(univ.val.map (β p)).prod‖ = 1) {μ : ℂ}
    (hμ : RealCentral φ μ) : μ.re = 0 := by
  have hA := hVW.1 φ hφ
  have hl : LeftInv φ := hA.rational
  have hX : ip φ φ ≠ 0 := ip_self_ne_zero (by omega) (RSGlobal.continuous_of_isAutomorphicForm hA)
    hl hμ (RSGlobal.admissible_cusp hVW hn hφ (hc φ hφ) hA.toSmoothAuto).integrable h0
  have hall := he.and hN
  rw [eventually_atTop] at hall
  obtain ⟨N, hNp⟩ := hall
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hh := hNp p (le_of_max_le_left hpN)
  have hpv := pr_symm hp
  set v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hev : ExactAt φ (pr v) (β p) := hpv ▸ hh.1 hp
  have h := central_rel (by omega) hl hl hev hev hμ hμ
  rw [← mul_assoc] at h
  set E := Complex.exp (μ * Real.log (pr v)) * satakeCoef n (pr v) n (β p) with hEdef
  have hE : E * starRingEnd ℂ E = 1 := mul_right_cancel₀ hX (h.trans (one_mul _).symm)
  have hE2 : ‖E‖ ^ 2 = 1 := by
    have := congrArg (fun z => ‖z‖) hE
    simp only [norm_mul, Complex.norm_conj, norm_one] at this
    rw [sq]
    exact this
  have hE1 : ‖E‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hE2
  rw [hEdef, norm_mul, satakeCoef_top, hh.2 hp, mul_one, Complex.norm_exp, Real.exp_eq_one_iff,
    hpv] at hE1
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (le_of_max_le_right hpN))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hE1
  rcases mul_eq_zero.mp hE1 with h' | h'
  · exact h'
  · exact absurd h' hlog.ne'

theorem UnitCentral.realCentral {τ : ℝ} {φ : AdelicGL n → ℂ} (h : UnitCentral τ φ) :
    RealCentral φ ((τ : ℂ) * Complex.I) := by
  intro s
  funext x
  show φ (x.1 * rsc s, x.2) = Complex.exp ((τ : ℂ) * Complex.I * s) * φ x
  rw [mul_rsc, h _ (Real.exp_pos s) x,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos s).ne'),
    ← Complex.ofReal_log (Real.exp_pos s).le, Real.log_exp]
  congr 2
  ring

theorem unitCentral_of_realCentral {φ : AdelicGL n → ℂ} {μ : ℂ} (h : RealCentral φ μ)
    (hre : μ.re = 0) : UnitCentral μ.im φ := by
  intro c hc x
  have e : scal c x.1 = x.1 * rsc (Real.log c) := by rw [mul_rsc, Real.exp_log hc]
  have h1 := congrFun (h (Real.log c)) x
  simp only [rightReal, Pi.smul_apply, smul_eq_mul] at h1
  rw [e, h1, Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ← Complex.ofReal_log hc.le]
  congr 2
  have hμ : μ = (μ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  conv_lhs => rw [hμ]
  ring

theorem exists_unfoldClass (hn : 2 ≤ n) {σ : ℕ → Multiset ℂ} (hσ : σ ∈ CuspSet n) :
    ∃ (V W : Submodule ℂ (AdelicGL n → ℂ)) (β : ℕ → Fin n → ℂ) (φ : AdelicGL n → ℂ) (τ : ℝ),
      IsAutomorphicRep V W ∧ (∀ ψ ∈ V, IsCuspForm ψ) ∧ φ ∈ V ∧ φ ≠ 0 ∧ UnfoldClass β φ ∧
      UnitCentral τ φ ∧
      (∀ᶠ p in atTop, p.Prime → SatakeAt V W p (β p) ∧ σ p = univ.val.map (β p)) ∧
      ∀ᶠ p in atTop, p.Prime → ‖(σ p).prod‖ = 1 := by
  classical
  obtain ⟨V, W, hVW, hc, hβ, hnorm⟩ := cuspSet_exact hσ
  let β : ℕ → Fin n → ℂ := fun p =>
    if h : ∃ b : Fin n → ℂ, SatakeAt V W p b ∧ σ p = univ.val.map b then h.choose else 0
  have hβ' : ∀ᶠ p in atTop, p.Prime → SatakeAt V W p (β p) ∧ σ p = univ.val.map (β p) := by
    filter_upwards [hβ] with p hp hpr
    have h := hp hpr
    simp only [β, h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨φ₀, h0V, h00, hex0⟩ := exists_exact_eigen_of (hcFinite hn) (by omega) hVW hc
    (hβ'.mono fun p hp hpr => (hp hpr).1)
  obtain ⟨φ, hφV, hφ0, hex, μ, hμ⟩ := exists_realCentral hVW (by omega) h0V h00 hex0
  have hre : μ.re = 0 := re_eq_zero_of_central hn hVW hc hφV hφ0 hex
    (by
      filter_upwards [hβ', hnorm] with p h1 h2 hp
      rw [← (h1 hp).2]
      exact h2 hp) hμ
  exact ⟨V, W, β, φ, μ.im, hVW, hc, hφV, hφ0, unfoldClass_of_mem hn hVW hc hφV hex,
    unitCentral_of_realCentral hμ hre, hβ', hnorm⟩

theorem exactAt_tw (χ : TwChar n) {p : ℕ}
    (hH : ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ κ ∈ localMaximalCompact (n := n) v, χ.om (1, κ) = 1)
    (hP : ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ k : ℕ, k ≤ n → ∀ t ∈ heckePoint (n := n) v p k, χ.om (1, t) = χ.zp p ^ k)
    {φ : AdelicGL n → ℂ} {β : Fin n → ℂ} (h : ExactAt φ p β) :
    ExactAt (χ.tw φ) p fun i => χ.zp p * β i := by
  intro v hv
  obtain ⟨hK, hE⟩ := h v hv
  refine ⟨fun κ hκ => by rw [χ.rightFinite_tw, hH v hv κ hκ, one_smul, hK κ hκ],
    fun k hk1 hkn R hR => ?_⟩
  have hr : ∀ r ∈ R, rightFinite r (χ.tw φ) = χ.zp p ^ k • χ.tw (rightFinite r φ) := by
    intro r hr
    obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hR.1 r hr
    rw [χ.rightFinite_tw, χ.om_fin_mul, χ.om_fin_mul, hH v hv κ₁ h1, hH v hv κ₂ h2,
      hP v hv k hkn t ht, one_mul, mul_one]
  have hes : (univ.val.map fun i => χ.zp p * β i).esymm k =
      χ.zp p ^ k * (univ.val.map β).esymm k := by
    rw [← smul_eq_mul, Multiset.pow_smul_esymm, Multiset.map_map]
    rfl
  have hsc : satakeCoef n p k (fun i => χ.zp p * β i) = χ.zp p ^ k * satakeCoef n p k β := by
    rw [satakeCoef, satakeCoef, hes]
    ring
  have hs : ∑ r ∈ R, χ.tw (rightFinite r φ) = χ.tw (heckeL R φ) := by
    rw [heckeL_apply, ← χ.twL_apply, map_sum]
    rfl
  rw [heckeL_apply, sum_congr rfl hr, ← smul_sum, hs, hE k hk1 hkn R hR, χ.tw_smul, smul_smul, hsc,
    mul_comm]

theorem unitCentral_tw {τ : ℝ} {φ : AdelicGL n → ℂ} (h : UnitCentral τ φ) (a : ℝ) :
    UnitCentral (τ - n * a) ((normTw (n := n) ((a : ℂ) * Complex.I)).tw φ) := by
  intro c hc x
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e : ((scal c x.1, x.2) : AdelicGL n) = x * ((rsc (Real.log c), 1) : AdelicGL n) :=
    Prod.ext (by rw [Prod.fst_mul, mul_rsc, Real.exp_log hc]) (mul_one _).symm
  show φ (scal c x.1, x.2) * nω ((a : ℂ) * Complex.I) (scal c x.1, x.2) =
    _ * (φ x * nω ((a : ℂ) * Complex.I) x)
  rw [h c hc x, e, nω_mul]
  unfold nω
  rw [adNorm_rsc, Real.log_exp]
  simp only [Complex.cpow_def_of_ne_zero hc0, ← Complex.ofReal_log hc.le]
  have e2 : Complex.exp ((Real.log c : ℂ) * (((τ - n * a : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((Real.log c : ℂ) * ((τ : ℂ) * Complex.I)) *
        Complex.exp (-((a : ℂ) * Complex.I) * ((n * Real.log c : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e2]
  ring

end Selberg.Automorphic.RS
