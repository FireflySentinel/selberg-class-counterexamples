module

public import SelbergDefinitions.Induction.PadicTempered
public import SelbergOrthogonality.Induction.PadicHaar
public import SelbergOrthogonality.Induction.PadicWhittaker

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [prod_insert hx, sum_insert hx, ih, zpow_add₀ ha]

theorem normChar_ne_zero {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) (i : Fin n) :
    normChar (fun _ => α) p i ≠ 0 :=
  mul_ne_zero (norm_ne_zero_iff.mp (by rw [hα i]; exact one_ne_zero))
    (zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Fact.out : p.Prime).pos)).ne'))

theorem trivNorm_ne_zero (i : Fin n) : trivNorm p n i ≠ 0 :=
  normChar_ne_zero (fun _ => norm_one) i

theorem value_trivNorm (b : G p n) :
    value (trivNorm p n) b = ((Real.sqrt (modChar p n b) : ℝ) : ℂ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hval : value (trivNorm p n) b =
      ((∏ i : Fin n, (Real.sqrt p) ^ (-(((n : ℤ) - 1 - 2 * i.val) * (b.val i i).valuation)) : ℝ) : ℂ) := by
    unfold value trivNorm normChar
    push_cast
    refine prod_congr rfl fun i _ => ?_
    rw [one_mul, ← _root_.zpow_mul, neg_mul]
  rw [hval]
  congr 1
  have hnn : 0 ≤ ∏ i : Fin n, (Real.sqrt p) ^ (-(((n : ℤ) - 1 - 2 * i.val) * (b.val i i).valuation)) :=
    prod_nonneg fun i _ => (zpow_pos hsq _).le
  have hsq_eq : (∏ i : Fin n, (Real.sqrt p) ^ (-(((n : ℤ) - 1 - 2 * i.val) * (b.val i i).valuation))) ^ 2 =
      modChar p n b := by
    rw [← prod_pow]
    unfold modChar
    refine prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
      Real.sq_sqrt hp.le]
  rw [← hsq_eq, Real.sqrt_sq hnn]

theorem vector_trivNorm (g : G p n) :
    vector (p := p) (trivNorm p n) g = ((Real.sqrt (modChar p n (iw g).choose) : ℝ) : ℂ) :=
  by
    obtain ⟨hb, k, hk, hg⟩ := (iw g).choose_spec
    exact (congrArg (vector (p := p) (trivNorm p n)) hg).trans
      ((vector_iw trivNorm_ne_zero hb hk).trans (value_trivNorm _))

theorem XiPadic_eq_sqrt (g : G p n) :
    XiPadic p n g =
      (avg (fun k : K p n => ((Real.sqrt (modChar p n (iw (k.val * g)).choose) : ℝ) : ℂ))).re := by
  unfold XiPadic
  simp_rw [vector_trivNorm]

theorem XiPadic_pos (g : G p n) : 0 < XiPadic p n g := by
  have hc : Continuous fun k : K p n => vector (p := p) (trivNorm p n) (k.val * g) :=
    (eval_cont trivNorm_ne_zero (mem_cyclic _)).comp (continuous_subtype_val.mul continuous_const)
  borelize ↥(K p n)
  have hint : Integrable (fun k : K p n => vector (p := p) (trivNorm p n) (k.val * g))
      (prob (K p n)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : XiPadic p n g =
      ∫ k : K p n, Real.sqrt (modChar p n (iw (k.val * g)).choose) ∂prob (K p n) := by
    change RCLike.re (∫ k : K p n, vector (p := p) (trivNorm p n) (k.val * g) ∂prob (K p n)) = _
    rw [← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change (vector (p := p) (trivNorm p n) (k.val * g)).re = _
    rw [vector_trivNorm]
    exact Complex.ofReal_re _
  rw [heq]
  have hcr : Continuous fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose) := by
    have h1 : (fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose)) =
        fun k => (vector (p := p) (trivNorm p n) (k.val * g)).re := by
      funext k; rw [vector_trivNorm, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp hc
  exact hcr.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := prob (K p n))
    (HasCompactSupport.of_compactSpace _) (fun _ => Real.sqrt_nonneg _)
    (x := (1 : K p n)) (Real.sqrt_pos.mpr (modChar_pos _)).ne'

theorem XiPadic_nonneg (g : G p n) : 0 ≤ XiPadic p n g := (XiPadic_pos g).le

theorem XiPadic_mul_K_right (g : G p n) {k : G p n} (hk : k ∈ K p n) :
    XiPadic p n (g * k) = XiPadic p n g := by
  unfold XiPadic
  congr 1
  congr 1
  funext j
  rw [← mul_assoc, vector_right trivNorm_ne_zero _ hk]

theorem XiPadic_mul_K_left {k : G p n} (hk : k ∈ K p n) (g : G p n) :
    XiPadic p n (k * g) = XiPadic p n g := by
  unfold XiPadic
  have h : (fun j : K p n => vector (p := p) (trivNorm p n) (j.val * (k * g))) =
      fun j : K p n => vector (p := p) (trivNorm p n) ((j * ⟨k, hk⟩).val * g) := by
    funext j; simp [mul_assoc]
  rw [h, avg_right ⟨k, hk⟩ (fun j : K p n => vector (p := p) (trivNorm p n) (j.val * g))]

theorem XiPadic_biInv {k₁ k₂ : G p n} (h₁ : k₁ ∈ K p n) (h₂ : k₂ ∈ K p n) (g : G p n) :
    XiPadic p n (k₁ * g * k₂) = XiPadic p n g := by
  rw [XiPadic_mul_K_right _ h₂, XiPadic_mul_K_left h₁]

theorem XiPadic_locallyConstant : IsLocallyConstant (XiPadic p n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : G p n => x⁻¹ * y := by fun_prop
  have hx : x⁻¹ * x ∈ K p n := by rw [inv_mul_cancel]; exact (K p n).one_mem
  filter_upwards [((JPSS.isOpen_congr 0).preimage hc).mem_nhds hx] with y hy
  have hxy : y = x * (x⁻¹ * y) := by group
  rw [hxy, XiPadic_mul_K_right x hy]

theorem XiPadic_continuous : Continuous (XiPadic p n) :=
  XiPadic_locallyConstant.continuous

theorem scalarGL_comm (z : ℚ_[p]ˣ) (g : G p n) :
    scalarGL z * g = g * scalarGL z := by
  apply Units.ext
  change z.val • (1 : Mat p n) * g.val = g.val * (z.val • (1 : Mat p n))
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

theorem scalarGL_mem_B (z : ℚ_[p]ˣ) : scalarGL (p := p) (n := n) z ∈ B p n := by
  intro i j hij
  change j < i at hij
  change (z.val • (1 : Mat p n)) i j = 0
  rw [Matrix.smul_apply, Matrix.one_apply_ne hij.ne', smul_zero]

theorem sum_twoRho_int (n : ℕ) : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) = 0 := by
  have hrev : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.rev.val : ℤ)) :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin n => ((n : ℤ) - 1 - 2 * (i.val : ℤ)))).symm
  have hadd : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ))) +
      (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.rev.val : ℤ))) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    have hi : (i.rev.val : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by
      simp only [Fin.val_rev]
      omega
    linarith
  linarith

theorem modChar_scalarGL (z : ℚ_[p]ˣ) : modChar p n (scalarGL z) = 1 := by
  unfold modChar
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : ∀ i : Fin n, ((scalarGL (p := p) (n := n) z).val i i).valuation = z.val.valuation := by
    intro i
    change ((z.val • (1 : Mat p n)) i i).valuation = _
    simp
  simp_rw [hv]
  rw [prod_zpow_eq_zpow_sum _ hp]
  have hs : ∑ i : Fin n, -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * z.val.valuation) = 0 := by
    rw [sum_neg_distrib, ← sum_mul, sum_twoRho_int, zero_mul, neg_zero]
  rw [hs, zpow_zero]

theorem XiPadic_scalar_mul (z : ℚ_[p]ˣ) (g : G p n) :
    XiPadic p n (scalarGL z * g) = XiPadic p n g := by
  unfold XiPadic
  congr 1
  congr 1
  funext k
  rw [← mul_assoc, ← scalarGL_comm, mul_assoc,
    vector_left trivNorm_ne_zero _ (scalarGL_mem_B z), value_trivNorm, modChar_scalarGL,
    Real.sqrt_one, Complex.ofReal_one, one_mul]

theorem XiPadic_central {z : G p n} (hz : z ∈ Z p n) (g : G p n) :
    XiPadic p n (z * g) = XiPadic p n g := by
  obtain ⟨c, rfl⟩ := hz
  exact XiPadic_scalar_mul c g

theorem norm_value_normChar {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) (b : G p n) :
    ‖value (normChar (fun _ => α) p) b‖ = Real.sqrt (modChar p n b) := by
  have hsq : ‖value (normChar (fun _ => α) p) b‖ ^ 2 = modChar p n b := norm_sq_value hα b
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem matrix_coeff_tempered_bound {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1)
    {f₁ f₂ : Fun p n}
    (h₁ : f₁ ∈ cyclic (vector (normChar (fun _ => α) p)))
    (h₂ : f₂ ∈ cyclic (vector (normChar (fun _ => α) p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G p n, ‖innerP (R g f₁) f₂‖ ≤ C * XiPadic p n g := by
  have ha := normChar_ne_zero (p := p) hα
  have hc1 : Continuous fun k : K p n => f₁ k.val :=
    (eval_cont ha h₁).comp continuous_subtype_val
  have hc2 : Continuous fun k : K p n => f₂ k.val :=
    (eval_cont ha h₂).comp continuous_subtype_val
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hc2.continuousOn
  set B₁ := max M₁ 0
  set B₂ := max M₂ 0
  have hB₁ : 0 ≤ B₁ := le_max_right _ _
  have hB₂ : 0 ≤ B₂ := le_max_right _ _
  have hf₁ : ∀ k : K p n, ‖f₁ k.val‖ ≤ B₁ := fun k =>
    (hM₁ k (Set.mem_univ k)).trans (le_max_left _ _)
  have hf₂ : ∀ k : K p n, ‖f₂ k.val‖ ≤ B₂ := fun k =>
    (hM₂ k (Set.mem_univ k)).trans (le_max_left _ _)
  refine ⟨B₁ * B₂, mul_nonneg hB₁ hB₂, fun g => ?_⟩
  borelize ↥(K p n)
  have hcb : Continuous fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose) := by
    have h1 : (fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose)) =
        fun k => (vector (p := p) (trivNorm p n) (k.val * g)).re := by
      funext k; rw [vector_trivNorm, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp ((eval_cont trivNorm_ne_zero (mem_cyclic _)).comp
      (continuous_subtype_val.mul continuous_const))
  have hcf : Continuous fun k : K p n => R g f₁ k.val * starRingEnd ℂ (f₂ k.val) :=
    ((eval_cont ha h₁).comp (continuous_subtype_val.mul continuous_const)).mul
      (Complex.continuous_conj.comp hc2)
  have hXi : XiPadic p n g =
      ∫ k : K p n, Real.sqrt (modChar p n (iw (k.val * g)).choose) ∂prob (K p n) := by
    have hcv : Continuous fun k : K p n => vector (p := p) (trivNorm p n) (k.val * g) :=
      (eval_cont trivNorm_ne_zero (mem_cyclic _)).comp (continuous_subtype_val.mul continuous_const)
    have hint := hcv.integrable_of_hasCompactSupport (μ := prob (K p n))
      (HasCompactSupport.of_compactSpace _)
    change RCLike.re (∫ k : K p n, vector (p := p) (trivNorm p n) (k.val * g) ∂prob (K p n)) = _
    rw [← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change (vector (p := p) (trivNorm p n) (k.val * g)).re = _
    rw [vector_trivNorm]
    exact Complex.ofReal_re _
  rw [hXi, ← integral_const_mul]
  change ‖∫ k : K p n, R g f₁ k.val * starRingEnd ℂ (f₂ k.val) ∂prob (K p n)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono
    (hcf.norm.integrable_of_hasCompactSupport (μ := prob (K p n)) (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul hcb).integrable_of_hasCompactSupport (μ := prob (K p n))
      (HasCompactSupport.of_compactSpace _)) fun k => ?_
  dsimp only
  rw [R_apply, norm_mul, RCLike.norm_conj]
  generalize hy : (iw (k.val * g)).choose = b
  have hspec := (iw (k.val * g)).choose_spec
  rw [hy] at hspec
  obtain ⟨hb, k', hk', heq⟩ := hspec
  rw [heq, transforms_cyclic (vector_left ha) h₁ b hb k', norm_mul, norm_value_normChar hα b]
  have h1 : ‖f₁ k'‖ ≤ B₁ := hf₁ ⟨k', hk'⟩
  have h2 : ‖f₂ k.val‖ ≤ B₂ := hf₂ k
  have hsq : 0 ≤ Real.sqrt (modChar p n b) := Real.sqrt_nonneg _
  calc Real.sqrt (modChar p n b) * ‖f₁ k'‖ * ‖f₂ k.val‖
      = (‖f₁ k'‖ * ‖f₂ k.val‖) * Real.sqrt (modChar p n b) := by ring
    _ ≤ (B₁ * B₂) * Real.sqrt (modChar p n b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hB₁) hsq

def realChar (lam : Fin n → ℝ) (b : G p n) : ℝ :=
  ∏ i : Fin n, (p : ℝ) ^ (-(lam i * ((b.val i i).valuation : ℝ)))

def realVec (lam : Fin n → ℝ) (g : G p n) : ℝ :=
  realChar lam (iw g).choose

def twoRho (n : ℕ) (i : Fin n) : ℝ := (n : ℝ) - 1 - 2 * (i.val : ℝ)

theorem realChar_pos (lam : Fin n → ℝ) (b : G p n) : 0 < realChar lam b := by
  unfold realChar
  refine prod_pos fun i _ => Real.rpow_pos_of_pos ?_ _
  exact_mod_cast (Fact.out : p.Prime).pos

theorem realChar_mul (lam : Fin n → ℝ) {a b : G p n} (ha : a ∈ B p n) (hb : b ∈ B p n) :
    realChar lam (a * b) = realChar lam a * realChar lam b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold realChar
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [diag_basic ha hb, Padic.valuation_mul (diag_nz ha i) (diag_nz hb i), Int.cast_add,
    mul_add, neg_add, Real.rpow_add hp]

theorem realChar_unit (lam : Fin n → ℝ) {b : G p n} (hb : b ∈ B p n) (hk : b ∈ K p n) :
    realChar lam b = 1 := by
  unfold realChar
  refine prod_eq_one fun i _ => ?_
  have e := diag_unit_norm hb hk i
  rw [Padic.norm_eq_zpow_neg_valuation (diag_nz hb i)] at e
  have h := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective (e.trans (zpow_zero _).symm)
  rw [neg_eq_zero.mp h, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero]

theorem realChar_twoRho (b : G p n) : realChar (twoRho n) b = modChar p n b := by
  unfold realChar modChar twoRho
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_intCast]
  congr 1
  push_cast
  ring

theorem realChar_smul (s : ℝ) (lam : Fin n → ℝ) (b : G p n) :
    realChar (s • lam) b = (realChar lam b) ^ s := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold realChar
  symm
  rw [← Real.finsetProd_rpow univ (fun i : Fin n => (p : ℝ) ^ (-(lam i * ((b.val i i).valuation : ℝ))))
    (fun i _ => (Real.rpow_pos_of_pos hp _).le) s]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← Real.rpow_mul hp.le]
  congr 1
  ring

theorem realVec_iw (lam : Fin n → ℝ) {b k : G p n} (hb : b ∈ B p n) (hk : k ∈ K p n) :
    realVec lam (b * k) = realChar lam b := by
  unfold realVec
  generalize hy : (iw (b * k)).choose = y
  have hh := (iw (b * k)).choose_spec
  rw [hy] at hh
  obtain ⟨hu, j, hj, he⟩ := hh
  have eq : b⁻¹ * y = k * j⁻¹ := by rw [← mul_inv_eq_of_eq_mul he]; group
  have hc := (B p n).mul_mem ((B p n).inv_mem hb) hu
  have h1 := realChar_unit lam hc (eq.symm ▸ (K p n).mul_mem hk ((K p n).inv_mem hj))
  calc realChar lam y = realChar lam (b * (b⁻¹ * y)) := by rw [mul_inv_cancel_left]
    _ = realChar lam b := by rw [realChar_mul lam hb hc, h1, mul_one]

theorem realVec_K (lam : Fin n → ℝ) {k : G p n} (hk : k ∈ K p n) : realVec lam k = 1 := by
  simpa using (realVec_iw lam (B p n).one_mem hk).trans
    (realChar_unit lam (B p n).one_mem (K p n).one_mem)

theorem realVec_right (lam : Fin n → ℝ) (g : G p n) {k : G p n} (hk : k ∈ K p n) :
    realVec lam (g * k) = realVec lam g := by
  obtain ⟨b, hb, j, hj, rfl⟩ := iw g
  rw [mul_assoc, realVec_iw lam hb ((K p n).mul_mem hj hk), realVec_iw lam hb hj]

theorem realVec_left (lam : Fin n → ℝ) {b : G p n} (hb : b ∈ B p n) (g : G p n) :
    realVec lam (b * g) = realChar lam b * realVec lam g := by
  obtain ⟨c, hc, k, hk, rfl⟩ := iw g
  rw [← mul_assoc, realVec_iw lam ((B p n).mul_mem hb hc) hk, realVec_iw lam hc hk,
    realChar_mul lam hb hc]

theorem realVec_pos (lam : Fin n → ℝ) (g : G p n) : 0 < realVec lam g := realChar_pos lam _

theorem realVec_locallyConstant (lam : Fin n → ℝ) : IsLocallyConstant (realVec (p := p) lam) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : G p n => x⁻¹ * y := by fun_prop
  have hx : x⁻¹ * x ∈ K p n := by rw [inv_mul_cancel]; exact (K p n).one_mem
  filter_upwards [((JPSS.isOpen_congr 0).preimage hc).mem_nhds hx] with y hy
  have hxy : y = x * (x⁻¹ * y) := by group
  rw [hxy, realVec_right lam x hy]

theorem realVec_continuous (lam : Fin n → ℝ) : Continuous (realVec (p := p) lam) :=
  (realVec_locallyConstant lam).continuous

theorem realVec_twoRho (g : G p n) : realVec (twoRho n) g = modChar p n (iw g).choose :=
  realChar_twoRho _

theorem realVec_smul (s : ℝ) (lam : Fin n → ℝ) (g : G p n) :
    realVec (s • lam) g = (realVec lam g) ^ s :=
  realChar_smul s lam _

theorem modChar_le_one_of_N {u : G p n} (hu : u ∈ N p n) :
    modChar p n (iw u).choose ≤ 1 := by
  generalize hy : (iw u).choose = b
  have hspec := (iw u).choose_spec
  rw [hy] at hspec
  obtain ⟨hb, k, hk, heq⟩ := hspec
  have hu' := mem_N.mp hu
  have hdet_u : u.val.det = 1 := by
    have htr : u.valᵀ.IsUpperTriangular := fun i j hij => hu'.1 hij
    rw [← det_transpose, det_of_isUpperTriangular htr]
    exact prod_eq_one fun i _ => hu'.2 i
  have hdet_b : b.val.det = ∏ i : Fin n, b.val i i := det_of_isUpperTriangular hb
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsum0 : ∑ i : Fin n, (b.val i i).valuation = 0 := by
    have hnorm : ‖b.val.det‖ = 1 := by
      have h1 := congrArg (fun M : Mat p n => ‖M.det‖) (congrArg Units.val heq)
      rw [Units.val_mul, det_mul, norm_mul, norm_det_K hk, mul_one, hdet_u, norm_one] at h1
      exact h1.symm
    rw [hdet_b, norm_prod] at hnorm
    have h2 : ∏ i : Fin n, ‖b.val i i‖ = (p : ℝ) ^ (-(∑ i : Fin n, (b.val i i).valuation)) := by
      rw [← sum_neg_distrib, ← prod_zpow_eq_zpow_sum _ hp]
      refine prod_congr rfl fun i _ => Padic.norm_eq_zpow_neg_valuation (diag_nz hb i)
    rw [h2] at hnorm
    have h3 := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective
      (hnorm.trans (zpow_zero _).symm)
    exact neg_eq_zero.mp h3
  have htail : ∀ r : ℕ, ∑ i : Fin n, (if r ≤ i.val then (b.val i i).valuation else 0) ≤ 0 := by
    intro r
    by_cases hr : r < n
    · set m := n - r
      let emb : Fin m ↪ Fin n :=
        ⟨fun a => ⟨r + a.val, by omega⟩, fun a b h => Fin.ext (by simp at h; omega)⟩
      have hemb_val : ∀ a : Fin m, (emb a).val = r + a.val := fun _ => rfl
      let uS : Matrix (Fin m) (Fin m) ℚ_[p] := u.val.submatrix emb emb
      let bS : Matrix (Fin m) (Fin m) ℚ_[p] := b.val.submatrix emb emb
      let kS : Matrix (Fin m) (Fin m) ℚ_[p] := k.val.submatrix emb emb
      have hmul : uS = bS * kS := by
        ext a c
        simp only [uS, bS, kS, submatrix_apply, Matrix.mul_apply]
        have he : u.val = b.val * k.val := by rw [heq, Units.val_mul]
        rw [he, Matrix.mul_apply,
          ← Finset.sum_filter_add_sum_filter_not univ (fun l : Fin n => r ≤ l.val)]
        have hzero : ∑ l ∈ univ.filter (fun l : Fin n => ¬ r ≤ l.val),
            b.val (emb a) l * k.val l (emb c) = 0 := by
          refine sum_eq_zero fun l hl => ?_
          have hlt : l < emb a := by
            have h1 : ¬ r ≤ l.val := (mem_filter.mp hl).2
            exact Fin.lt_def.mpr (by rw [hemb_val]; omega)
          rw [hb hlt, zero_mul]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_bij (fun (l : Fin m) _ => emb l)
          (fun l _ => mem_filter.mpr ⟨mem_univ _, by rw [hemb_val]; omega⟩)
          (fun _ _ _ _ h => emb.injective h) ?_ (fun _ _ => rfl)
        intro l hl
        have hrl : r ≤ l.val := (mem_filter.mp hl).2
        exact ⟨⟨l.val - r, by omega⟩, mem_univ _, Fin.ext (by rw [hemb_val]; dsimp; omega)⟩
      have hdet_uS : uS.det = 1 := by
        have htr : uSᵀ.IsUpperTriangular := fun a c hac => by
          change c < a at hac
          exact hu'.1 (Fin.lt_def.mpr (by rw [hemb_val, hemb_val]; have := Fin.lt_def.mp hac; omega))
        rw [← det_transpose, det_of_isUpperTriangular htr]
        exact prod_eq_one fun a _ => hu'.2 (emb a)
      have hdet_bS : bS.det = ∏ a : Fin m, b.val (emb a) (emb a) := by
        refine det_of_isUpperTriangular fun a c hac => ?_
        change c < a at hac
        have hlt : emb c < emb a := Fin.lt_def.mpr (by rw [hemb_val, hemb_val]; have := Fin.lt_def.mp hac; omega)
        exact hb hlt
      have hkS_int : Integral kS := fun a c => (mem_K_iff.mp hk).1 (emb a) (emb c)
      have hdet_kS : ‖kS.det‖ ≤ 1 := norm_det_le_one hkS_int
      have h1 : 1 ≤ ‖bS.det‖ := by
        have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) ℚ_[p] => ‖M.det‖) hmul
        rw [hdet_uS, norm_one, det_mul, norm_mul] at h2
        calc (1 : ℝ) = ‖bS.det‖ * ‖kS.det‖ := h2
          _ ≤ ‖bS.det‖ * 1 := mul_le_mul_of_nonneg_left hdet_kS (norm_nonneg _)
          _ = ‖bS.det‖ := mul_one _
      rw [hdet_bS, norm_prod] at h1
      have h2 : ∏ a : Fin m, ‖b.val (emb a) (emb a)‖ =
          (p : ℝ) ^ (-(∑ a : Fin m, (b.val (emb a) (emb a)).valuation)) := by
        rw [← sum_neg_distrib, ← prod_zpow_eq_zpow_sum _ hp]
        refine prod_congr rfl fun a _ => Padic.norm_eq_zpow_neg_valuation (diag_nz hb (emb a))
      rw [h2, ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ (one_lt_p (p := p))] at h1
      have hsum_eq : ∑ i : Fin n, (if r ≤ i.val then (b.val i i).valuation else 0) =
          ∑ a : Fin m, (b.val (emb a) (emb a)).valuation := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun (a : Fin m) _ => emb a)
          (fun a _ => mem_filter.mpr ⟨mem_univ _, by rw [hemb_val]; omega⟩)
          (fun _ _ _ _ h => emb.injective h) ?_ (fun _ _ => rfl)
        intro i hi
        have hir : r ≤ i.val := (mem_filter.mp hi).2
        exact ⟨⟨i.val - r, by omega⟩, mem_univ _, Fin.ext (by rw [hemb_val]; dsimp; omega)⟩
      rw [hsum_eq]
      omega
    · have h0 : ∀ i : Fin n, ¬ r ≤ i.val := fun i => by omega
      simp [h0]
  have hsum_i : ∑ i : Fin n, (i.val : ℤ) * (b.val i i).valuation ≤ 0 := by
    have h1 : ∑ r ∈ Finset.Ico 1 n, ∑ i : Fin n, (if r ≤ i.val then (b.val i i).valuation else 0) ≤ 0 :=
      sum_nonpos fun r _ => htail r
    have h2 : ∑ r ∈ Finset.Ico 1 n, ∑ i : Fin n, (if r ≤ i.val then (b.val i i).valuation else 0) =
        ∑ i : Fin n, (i.val : ℤ) * (b.val i i).valuation := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have hf : (Finset.Ico 1 n).filter (fun r => r ≤ i.val) = Finset.Ico 1 (i.val + 1) := by
        ext r
        simp only [mem_filter, mem_Ico]
        omega
      rw [hf, Nat.card_Ico]
      omega
    rwa [h2] at h1
  unfold modChar
  rw [prod_zpow_eq_zpow_sum _ hp]
  refine zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le ?_
  have hexp : ∑ i : Fin n, -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * (b.val i i).valuation) =
      2 * (∑ i : Fin n, (i.val : ℤ) * (b.val i i).valuation) -
        ((n : ℤ) - 1) * (∑ i : Fin n, (b.val i i).valuation) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, hsum0, mul_zero, sub_zero]
  omega

instance padicMeasurableSpace : MeasurableSpace ℚ_[p] := borel ℚ_[p]

instance padicBorelSpace : BorelSpace ℚ_[p] := ⟨rfl⟩

def padicUnitBall (p : ℕ) [Fact p.Prime] : TopologicalSpace.PositiveCompacts ℚ_[p] where
  carrier := Metric.closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  interior_nonempty' := ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩

def μp (p : ℕ) [Fact p.Prime] : Measure ℚ_[p] := Measure.addHaarMeasure (padicUnitBall p)

instance isAddHaarMeasure_μp : IsAddHaarMeasure (μp p) :=
  isAddHaarMeasure_addHaarMeasure (padicUnitBall p)

theorem μp_closedBall_one : μp p (Metric.closedBall 0 1) = 1 :=
  addHaarMeasure_self (K₀ := padicUnitBall p)

theorem μp_mul_map_isAddLeftInvariant {c : ℚ_[p]} (hc : c ≠ 0) :
    IsAddLeftInvariant ((μp p).map (c * ·)) := by
  refine ⟨fun a => ?_⟩
  rw [Measure.map_map (measurable_const_add a) (measurable_const_mul c)]
  have hcomp : (fun x => a + x) ∘ (c * ·) = (c * ·) ∘ (fun x => c⁻¹ * a + x) := by
    funext x; simp [mul_add, mul_inv_cancel_left₀ hc]
  rw [hcomp, ← Measure.map_map (measurable_const_mul c) (measurable_const_add (c⁻¹ * a)),
    map_add_left_eq_self]

theorem μp_mul_map_isFiniteOnCompacts {c : ℚ_[p]} (hc : c ≠ 0) :
    IsFiniteMeasureOnCompacts ((μp p).map (c * ·)) := by
  refine ⟨fun K hK => ?_⟩
  rw [Measure.map_apply (measurable_const_mul c) hK.isClosed.measurableSet]
  have hpre : (c * ·) ⁻¹' K = (c⁻¹ * ·) '' K := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun h => ⟨c * x, h, inv_mul_cancel_left₀ hc x⟩,
      fun ⟨y, hy, hx⟩ => by simpa [← hx, mul_inv_cancel_left₀ hc] using hy⟩
  rw [hpre]
  exact (hK.image (continuous_const_mul c⁻¹)).measure_lt_top

theorem μp_mul_map_eq_smul {c : ℚ_[p]} (hc : c ≠ 0) :
    (μp p).map (c * ·) = ENNReal.ofReal ‖c‖⁻¹ • μp p := by
  have hcoeff : ∀ (d : ℚ_[p]), d ≠ 0 →
      ((μp p).map (d * ·)) (Metric.closedBall 0 1) = ENNReal.ofReal ‖d‖⁻¹ := by
    intro d hd
    have hunit : ∀ u : ℚ_[p], u ≠ 0 → ‖u‖ = 1 →
        ((μp p).map (u * ·)) (Metric.closedBall 0 1) = 1 := by
      intro u hu hu1
      rw [Measure.map_apply (measurable_const_mul u) Metric.isClosed_closedBall.measurableSet]
      have hpre : (u * ·) ⁻¹' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
        ext x
        simp [Metric.mem_closedBall, dist_zero_right, norm_mul, hu1]
      rw [hpre, μp_closedBall_one]
    have hp_val : ((μp p).map ((p : ℚ_[p]) * ·)) (Metric.closedBall 0 1) = (p : ENNReal) := by
      have hdecomp : Metric.closedBall (0 : ℚ_[p]) 1 =
          ⋃ a : Fin p, ((a.val : ℚ_[p]) + ·) '' Metric.closedBall 0 (q p) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro hx
          refine ⟨digit x, x - (digit x).val, digit_spec hx, by ring⟩
        · rintro ⟨a, y, hy, rfl⟩
          refine (Padic.nonarchimedean _ _).trans (max_le ?_ (hy.trans (q_lt p).le))
          exact_mod_cast Padic.norm_int_le_one (a.val : ℤ)
      have hdisj : Pairwise fun a b : Fin p =>
          Disjoint (((a.val : ℚ_[p]) + ·) '' Metric.closedBall 0 (q p))
            (((b.val : ℚ_[p]) + ·) '' Metric.closedBall 0 (q p)) := by
        intro a b hab
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        apply hab
        apply digit_sep
        have hsub : (a.val : ℚ_[p]) - (b.val : ℚ_[p]) = y - x := by
          linear_combination -heq
        rw [hsub, sub_eq_add_neg]
        simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
        exact (Padic.nonarchimedean _ _).trans (max_le hy (by rwa [norm_neg]))
      have hmeas_ball : ∀ a : Fin p,
          MeasurableSet (((a.val : ℚ_[p]) + ·) '' Metric.closedBall 0 (q p)) := fun a =>
        ((isCompact_closedBall (0 : ℚ_[p]) (q p)).image
          (continuous_const_add (a.val : ℚ_[p]))).isClosed.measurableSet
      have hball_eq : ∀ a : Fin p,
          μp p (((a.val : ℚ_[p]) + ·) '' Metric.closedBall 0 (q p)) =
            μp p (Metric.closedBall 0 (q p)) := fun a => by
        have hpre : ((-(a.val : ℚ_[p])) + ·) ⁻¹' Metric.closedBall 0 (q p) =
            ((a.val : ℚ_[p]) + ·) '' Metric.closedBall 0 (q p) := by
          ext x; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun h => ⟨-(a.val : ℚ_[p]) + x, h, by ring⟩,
            fun ⟨y, hy, hx⟩ => by simpa [← hx] using hy⟩
        rw [← hpre, ← Measure.map_apply (measurable_const_add (-(a.val : ℚ_[p])))
          Metric.isClosed_closedBall.measurableSet, map_add_left_eq_self]
      have h1 : (1 : ENNReal) = (p : ENNReal) * μp p (Metric.closedBall 0 (q p)) := by
        rw [← μp_closedBall_one (p := p), hdecomp, measure_iUnion hdisj hmeas_ball]
        simp_rw [hball_eq, tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hp0 : (p : ENNReal) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
      have hball_p : μp p (Metric.closedBall 0 (q p)) = ((p : ENNReal))⁻¹ := by
        rw [← ENNReal.mul_right_inj hp0 hptop, ENNReal.mul_inv_cancel hp0 hptop, ← h1]
      have hmap_p : ((μp p).map ((p : ℚ_[p]) * ·)) (Metric.closedBall 0 (q p)) = 1 := by
        rw [Measure.map_apply (measurable_const_mul (p : ℚ_[p])) Metric.isClosed_closedBall.measurableSet]
        have hpre2 : ((p : ℚ_[p]) * ·) ⁻¹' Metric.closedBall 0 (q p) =
            Metric.closedBall 0 1 := by
          ext x
          have hqp : 0 < ‖(p : ℚ_[p])‖ := q_pos p
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul, q]
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        rw [hpre2, μp_closedBall_one]
      have _ := μp_mul_map_isAddLeftInvariant (p := p) p_ne_zero'
      have _ := μp_mul_map_isFiniteOnCompacts (p := p) p_ne_zero'
      have hsmul_p := isAddLeftInvariant_eq_smul ((μp p).map ((p : ℚ_[p]) * ·)) (μp p)
      have h1' := congrArg (fun m : Measure ℚ_[p] => m (Metric.closedBall 0 (q p))) hsmul_p
      have h2' := congrArg (fun m : Measure ℚ_[p] => m (Metric.closedBall 0 1)) hsmul_p
      simp only [Measure.smul_apply, hmap_p, hball_p, μp_closedBall_one, ENNReal.smul_def,
        smul_eq_mul, mul_one] at h1' h2'
      rw [h2']
      have h3 := congrArg (· * (p : ENNReal)) h1'
      rw [one_mul, mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, mul_one] at h3
      exact h3.symm
    have hmul_comp : ∀ (a b : ℚ_[p]), a ≠ 0 → b ≠ 0 →
        ((μp p).map ((a * b) * ·)) (Metric.closedBall 0 1) =
          ((μp p).map (a * ·)) (Metric.closedBall 0 1) *
          ((μp p).map (b * ·)) (Metric.closedBall 0 1) := by
      intro a b ha hb
      have heq_f : ((a * b) * ·) = (a * ·) ∘ (b * ·) := by
        funext x; simp [mul_assoc]
      rw [heq_f, ← Measure.map_map (measurable_const_mul a) (measurable_const_mul b)]
      have _ := μp_mul_map_isAddLeftInvariant (p := p) hb
      have _ := μp_mul_map_isFiniteOnCompacts (p := p) hb
      have hsb := isAddLeftInvariant_eq_smul ((μp p).map (b * ·)) (μp p)
      have hcb := congrArg (fun m : Measure ℚ_[p] => m (Metric.closedBall 0 1)) hsb
      simp only [Measure.smul_apply, μp_closedBall_one, ENNReal.smul_def, smul_eq_mul, mul_one] at hcb
      conv_lhs => rw [hsb]
      rw [Measure.map_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ← hcb, mul_comm]
      exact (measurable_const_mul a).aemeasurable
    have hinv_comp : ∀ (a : ℚ_[p]), a ≠ 0 →
        ((μp p).map (a⁻¹ * ·)) (Metric.closedBall 0 1) *
        ((μp p).map (a * ·)) (Metric.closedBall 0 1) = 1 := by
      intro a ha
      rw [← hmul_comp a⁻¹ a (inv_ne_zero ha) ha, inv_mul_cancel₀ ha]
      simp [μp_closedBall_one]
    have hp_zpow : ∀ v : ℤ,
        ((μp p).map ((p : ℚ_[p]) ^ v * ·)) (Metric.closedBall 0 1) =
          ENNReal.ofReal ((p : ℝ) ^ v) := by
      have hp_nat : ∀ k : ℕ,
          ((μp p).map ((p : ℚ_[p]) ^ k * ·)) (Metric.closedBall 0 1) =
            (p : ENNReal) ^ k := by
        intro k
        induction k with
        | zero => simp [μp_closedBall_one]
        | succ k ih =>
          rw [pow_succ, hmul_comp _ _ (pow_ne_zero k p_ne_zero') p_ne_zero', ih, hp_val, pow_succ]
      intro v
      rcases v with k | k
      · simp only [Int.ofNat_eq_natCast, zpow_natCast]
        rw [hp_nat k, ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]
      · rw [zpow_negSucc, zpow_negSucc,
          ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _),
          ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]
        have hi := hinv_comp ((p : ℚ_[p]) ^ (k + 1)) (pow_ne_zero _ p_ne_zero')
        rw [hp_nat (k + 1)] at hi
        have hne0 : ((p : ENNReal) ^ (k + 1)) ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
        have hnetop : ((p : ENNReal) ^ (k + 1)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
        have hmul := congrArg (· * ((p : ENNReal) ^ (k + 1))⁻¹) hi
        rw [mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, mul_one, one_mul] at hmul
        exact hmul
    obtain ⟨v, u, hu0, hu1, rfl⟩ := exists_unit_pow hd
    rw [hmul_comp u _ hu0 (zpow_ne_zero v p_ne_zero'), hunit u hu0 hu1, one_mul, hp_zpow v,
      norm_mul, hu1, one_mul, Padic.norm_p_zpow, _root_.zpow_neg, inv_inv]
  have _ := μp_mul_map_isAddLeftInvariant (p := p) hc
  have _ := μp_mul_map_isFiniteOnCompacts (p := p) hc
  have hsmul := isAddLeftInvariant_eq_smul ((μp p).map (c * ·)) (μp p)
  have hev := congrArg (fun m : Measure ℚ_[p] => m (Metric.closedBall 0 1)) hsmul
  simp only [Measure.smul_apply, μp_closedBall_one, ENNReal.smul_def, smul_eq_mul, mul_one] at hev
  conv_lhs => rw [hsmul]
  rw [ENNReal.smul_def, ← hev, hcoeff c hc]

theorem lintegral_mul_padic {c : ℚ_[p]} (hc : c ≠ 0) {f : ℚ_[p] → ENNReal} (hf : Measurable f) :
    ∫⁻ x : ℚ_[p], f (c * x) ∂μp p = ENNReal.ofReal ‖c‖⁻¹ * ∫⁻ x : ℚ_[p], f x ∂μp p := by
  rw [← lintegral_map hf (measurable_const_mul c), μp_mul_map_eq_smul hc, lintegral_smul_measure]
  rfl

theorem μp_closedBall_zpow (k : ℤ) :
    μp p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)) = ENNReal.ofReal ((p : ℝ) ^ k) := by
  have hc : (p : ℚ_[p]) ^ k ≠ 0 := zpow_ne_zero _ p_ne_zero'
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpre : ((p : ℚ_[p]) ^ k * ·) ⁻¹' Metric.closedBall 0 1 =
      Metric.closedBall 0 ((p : ℝ) ^ k) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul,
      Padic.norm_p_zpow]
    have hpk : (0 : ℝ) < (p : ℝ) ^ k := bnd_pos k
    have hpmk : (0 : ℝ) < (p : ℝ) ^ (-k) := bnd_pos (-k)
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h hpk.le
      rwa [← mul_assoc, ← zpow_add₀ hpne, add_neg_cancel, zpow_zero, one_mul, mul_one] at h1
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h hpmk.le
      rwa [← zpow_add₀ hpne, neg_add_cancel, zpow_zero] at h1
  have h := congrArg (fun m : Measure ℚ_[p] => m (Metric.closedBall 0 1)) (μp_mul_map_eq_smul hc)
  rw [Measure.map_apply (measurable_const_mul ((p : ℚ_[p]) ^ k))
    Metric.isClosed_closedBall.measurableSet, hpre, Measure.smul_apply, μp_closedBall_one,
    smul_eq_mul, mul_one, Padic.norm_p_zpow, _root_.zpow_neg, inv_inv] at h
  exact h

theorem μp_singleton_zero : μp p {(0 : ℚ_[p])} = 0 := by
  refine le_antisymm ?_ bot_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have ht : Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (one_lt_p (p := p)))
  rcases eq_or_ne ε ⊤ with rfl | hne
  · exact le_top
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hne
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
    have hsub : {(0 : ℚ_[p])} ⊆ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(k : ℤ))) := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp [Metric.mem_closedBall]
    calc μp p {(0 : ℚ_[p])} ≤ μp p (Metric.closedBall 0 ((p : ℝ) ^ (-(k : ℤ)))) :=
          measure_mono hsub
      _ = ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) := μp_closedBall_zpow _
      _ = ENNReal.ofReal (((p : ℝ)⁻¹) ^ k) := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hk.le
      _ ≤ ε := ENNReal.ofReal_toReal_le

theorem μp_sphere_zpow (k : ℤ) :
    μp p {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ k} =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ k) := by
  have hset : {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ k} =
      Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) \ Metric.closedBall 0 ((p : ℝ) ^ (k - 1)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      refine ⟨hx.le, not_le.mpr ?_⟩
      rw [hx]
      exact zpow_lt_zpow_right₀ (one_lt_p (p := p)) (by omega)
    · rintro ⟨h1, h2⟩
      have hx0 : x ≠ 0 := by
        intro h0
        apply h2
        rw [h0, norm_zero]
        exact (bnd_pos (p := p) _).le
      rw [Padic.norm_eq_zpow_neg_valuation hx0] at h1 h2 ⊢
      have hle := (zpow_le_zpow_iff_right₀ (one_lt_p (p := p))).mp h1
      have hgt := (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp (not_le.mp h2)
      congr 1
      omega
  have hsub : Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (k - 1)) ⊆
      Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k) :=
    Metric.closedBall_subset_closedBall (zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega))
  rw [hset, measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet
    (by rw [μp_closedBall_zpow]; exact ENNReal.ofReal_ne_top),
    μp_closedBall_zpow, μp_closedBall_zpow,
    ← ENNReal.ofReal_sub _ (bnd_pos (p := p) _).le]
  congr 1
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hkm : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k * (p : ℝ)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hpne, _root_.zpow_neg_one]
  rw [hkm]
  ring

theorem lintegral_padic_max_rpow {r : ℝ} (hr : 1 < r) :
    ∫⁻ t : ℚ_[p], ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p < ⊤ := by
  have hcov : (Set.univ : Set ℚ_[p]) =
      Metric.closedBall 0 1 ∪ ⋃ k : ℕ, {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)} := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, true_iff]
    by_cases h1 : ‖x‖ ≤ 1
    · exact Or.inl h1
    · right
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact h1 zero_le_one
      have hgt : 1 < ‖x‖ := not_le.mp h1
      rw [Padic.norm_eq_zpow_neg_valuation hx0] at hgt ⊢
      have hv : 0 < -x.valuation := by
        rw [← zpow_zero (p : ℝ)] at hgt
        exact (zpow_lt_zpow_iff_right₀ (one_lt_p (p := p))).mp hgt
      refine ⟨(-x.valuation - 1).toNat, ?_⟩
      congr 1
      omega
  have hstep : ∫⁻ t : ℚ_[p], ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p ≤
      (∫⁻ t in Metric.closedBall (0 : ℚ_[p]) 1, ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p) +
        ∑' k : ℕ, ∫⁻ t in {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)},
          ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p := by
    calc ∫⁻ t : ℚ_[p], ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p
        = ∫⁻ t in Set.univ, ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p := (setLIntegral_univ _).symm
      _ ≤ (∫⁻ t in Metric.closedBall 0 1, ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p) +
          ∫⁻ t in ⋃ k : ℕ, {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)},
            ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p := by
          rw [hcov]; exact lintegral_union_le _ _ _
      _ ≤ _ := by gcongr; exact lintegral_iUnion_le _ _
  refine lt_of_le_of_lt hstep ?_
  have hball : ∫⁻ t in Metric.closedBall (0 : ℚ_[p]) 1,
      ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p ≤ 1 := by
    calc _ ≤ ∫⁻ _ in Metric.closedBall (0 : ℚ_[p]) 1, (1 : ENNReal) ∂μp p := by
          refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun t ht => ?_
          simp only [Metric.mem_closedBall, dist_zero_right] at ht
          rw [max_eq_left ht, Real.one_rpow, ENNReal.ofReal_one]
      _ = 1 := by rw [setLIntegral_one, μp_closedBall_one]
  have hp1 : (1 : ℝ) < p := one_lt_p (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hterm : ∀ k : ℕ,
      ∫⁻ t in {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)},
        ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p ≤
        ENNReal.ofReal (((p : ℝ) ^ (1 - r)) ^ (k + 1)) := by
    intro k
    have hmeas : MeasurableSet {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    calc _ ≤ ∫⁻ _ in {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)},
            ENNReal.ofReal (((p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (-r)) ∂μp p := by
          refine setLIntegral_mono' hmeas fun t ht => ?_
          simp only [Set.mem_ofPred_eq] at ht
          have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((k + 1 : ℕ) : ℤ) := by
            rw [zpow_natCast]; exact one_le_pow₀ hp1.le
          rw [ht, max_eq_right hge1]
      _ = ENNReal.ofReal (((p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (-r)) *
            μp p {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)} := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (((p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (-r)) *
            ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) := by
          rw [μp_sphere_zpow]
      _ ≤ ENNReal.ofReal (((p : ℝ) ^ (1 - r)) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (bnd_pos (p := p) _).le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 - (p : ℝ)⁻¹ ≤ 1 := by linarith [inv_pos.mpr hp0]
          have h2 : ((p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (-r) * ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ≤
              ((p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) ^ (-r) * (1 * (p : ℝ) ^ ((k + 1 : ℕ) : ℤ)) := by
            gcongr
          refine h2.trans_eq ?_
          rw [one_mul, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
            ← Real.rpow_add hp0, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          congr 1
          ring
  have hlt1 : (p : ℝ) ^ (1 - r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hge0 : 0 ≤ (p : ℝ) ^ (1 - r) := (Real.rpow_pos_of_pos hp0 _).le
  have hsum_fin : ∑' k : ℕ, ENNReal.ofReal (((p : ℝ) ^ (1 - r)) ^ (k + 1)) < ⊤ := by
    have hsumm : Summable fun k : ℕ => ((p : ℝ) ^ (1 - r)) ^ (k + 1) :=
      (summable_geometric_of_lt_one hge0 hlt1).comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hge0 _) hsumm]
    exact ENNReal.ofReal_lt_top
  refine ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hball ENNReal.one_lt_top, ?_⟩
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) hsum_fin

def unitSphere (p : ℕ) [Fact p.Prime] : Set ℚ_[p] := {x : ℚ_[p] | ‖x‖ = 1}

theorem isCompact_unitSphere : IsCompact (unitSphere p) := by
  have hcl : IsClosed (unitSphere p) := isClosed_eq continuous_norm continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℚ_[p]) 1) hcl ?_
  intro x hx
  simp only [unitSphere, Set.mem_ofPred_eq] at hx
  simp [Metric.mem_closedBall, dist_zero_right, hx]

theorem lintegral_unitSphere_inv {f : ℚ_[p] → ENNReal} (hf : Measurable f) :
    ∫⁻ u in unitSphere p, f u⁻¹ ∂μp p = ∫⁻ u in unitSphere p, f u ∂μp p := by
  let U : Type := {u : ℚ_[p] // ‖u‖ = 1}
  let _ : Group U :=
    { mul := fun a b => ⟨a.val * b.val, by rw [norm_mul, a.property, b.property, mul_one]⟩
      one := ⟨1, norm_one⟩
      inv := fun a => ⟨a.val⁻¹, by rw [norm_inv, a.property, inv_one]⟩
      mul_assoc := fun a b c => Subtype.ext (mul_assoc _ _ _)
      one_mul := fun a => Subtype.ext (one_mul _)
      mul_one := fun a => Subtype.ext (mul_one _)
      inv_mul_cancel := fun a => Subtype.ext (inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [a.property]; exact one_ne_zero))) }
  let _ : TopologicalSpace U := instTopologicalSpaceSubtype
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_unitSphere (p := p))
  have _ : T2Space U := inferInstance
  have _ : SecondCountableTopology U := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : IsTopologicalGroup U :=
    { continuous_mul := Continuous.subtype_mk (continuous_subtype_val.fst'.mul continuous_subtype_val.snd') _
      continuous_inv := Continuous.subtype_mk
        (continuous_subtype_val.inv₀ fun a => norm_ne_zero_iff.mp (by rw [a.property]; exact one_ne_zero)) _ }
  let _ : MeasurableSpace U := Subtype.instMeasurableSpace
  have _ : BorelSpace U := Subtype.borelSpace (fun x : ℚ_[p] => ‖x‖ = 1)
  let ν : Measure U := (μp p).comap Subtype.val
  have hU_meas : MeasurableSet (unitSphere p) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hval_emb : MeasurableEmbedding (Subtype.val : U → ℚ_[p]) :=
    MeasurableEmbedding.subtype_coe hU_meas
  have hν_map : ν.map Subtype.val = (μp p).restrict (unitSphere p) := by
    ext s hs
    have hrg : Set.range (Subtype.val : U → ℚ_[p]) = unitSphere p := Subtype.range_coe
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht => hval_emb.measurableSet_image.mpr ht) _ (hs.preimage measurable_subtype_coe),
      Measure.restrict_apply hs, Set.image_preimage_eq_inter_range, hrg]
  have hν_inv : IsMulLeftInvariant ν := by
    refine ⟨fun a => ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs,
      Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hval_emb.measurableSet_image.mpr ht) _
        ((measurable_const_mul a) hs),
      Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hval_emb.measurableSet_image.mpr ht) _ hs]
    have ha0 : a.val ≠ 0 := norm_ne_zero_iff.mp (by rw [a.property]; exact one_ne_zero)
    have hpre_eq : Subtype.val '' ((fun x : U => a * x) ⁻¹' s) =
        (a.val * ·) ⁻¹' (Subtype.val '' s) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨a * u, hu, rfl⟩
      · rintro ⟨u, hu, heq⟩
        have hx1 : ‖x‖ = 1 := by
          have := congrArg norm heq
          rw [norm_mul, a.property, one_mul, u.property] at this
          exact this.symm
        refine ⟨⟨x, hx1⟩, ?_, rfl⟩
        have hmul : a * ⟨x, hx1⟩ = u := Subtype.ext heq.symm
        rwa [hmul]
    rw [hpre_eq]
    have hsm := congrArg (fun m : Measure ℚ_[p] => m (Subtype.val '' s)) (μp_mul_map_eq_smul ha0)
    rw [Measure.map_apply (measurable_const_mul a.val)
      (hval_emb.measurableSet_image.mpr hs), Measure.smul_apply, a.property, inv_one,
      ENNReal.ofReal_one, one_smul] at hsm
    exact hsm
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have h1 : ν Set.univ = μp p (unitSphere p) := by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun t ht => hval_emb.measurableSet_image.mpr ht) _ MeasurableSet.univ]
      congr 1
      ext x
      simp [unitSphere]
    rw [h1]
    exact isCompact_unitSphere.measure_lt_top
  have hν_open : IsOpenPosMeasure ν := by
    refine ⟨fun W hW hne => ?_⟩
    obtain ⟨u, huW⟩ := hne
    rw [isOpen_induced_iff] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => hval_emb.measurableSet_image.mpr ht) _ (hVW ▸ hV.measurableSet.preimage measurable_subtype_coe)]
    have hsub : V ∩ Metric.ball u.val 1 ⊆ Subtype.val '' W := by
      intro x ⟨hxV, hxb⟩
      have hx1 : ‖x‖ = 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hxb
        have hlt : ‖x - u.val‖ < ‖u.val‖ := by rwa [u.property]
        have heq := Padic.add_eq_max_of_ne (q := x - u.val) (r := u.val) (ne_of_lt hlt)
        rw [sub_add_cancel, max_eq_right hlt.le, u.property] at heq
        exact heq
      refine ⟨⟨x, hx1⟩, ?_, rfl⟩
      rw [← hVW]
      exact hxV
    have hopen : IsOpen (V ∩ Metric.ball u.val 1) := hV.inter Metric.isOpen_ball
    have hne' : (V ∩ Metric.ball u.val 1).Nonempty :=
      ⟨u.val, by rw [← hVW] at huW; exact huW, Metric.mem_ball_self zero_lt_one⟩
    exact (lt_of_lt_of_le (hopen.measure_pos (μp p) hne') (measure_mono hsub)).ne'
  have hν_haar : IsHaarMeasure ν := {}
  let ν' : Measure U := ν.map Inv.inv
  have hν'_inv : IsMulLeftInvariant ν' := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (measurable_const_mul a) continuous_inv.measurable]
    have hcomp : (fun x : U => a * x) ∘ Inv.inv = Inv.inv ∘ (fun x : U => x * a⁻¹) := by
      funext x
      apply Subtype.ext
      change a.val * x.val⁻¹ = (x.val * a.val⁻¹)⁻¹
      rw [mul_inv, inv_inv, mul_comm]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (measurable_mul_const a⁻¹)]
    have _ : IsMulRightInvariant ν := by
      refine ⟨fun b => ?_⟩
      have hcomm : (fun x : U => x * b) = (fun x : U => b * x) := by
        funext x; apply Subtype.ext; exact mul_comm _ _
      rw [hcomm, map_mul_left_eq_self]
    rw [map_mul_right_eq_self]
  have hν'_fin : IsFiniteMeasureOnCompacts ν' := by
    refine ⟨fun K _ => ?_⟩
    have : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map ν Inv.inv
    exact measure_lt_top ν' K
  have hν'_eq : ν' = ν := by
    have hs := isMulInvariant_eq_smul_of_compactSpace ν' ν
    have hu := congrArg (fun m : Measure U => m Set.univ) hs
    have huniv : ν' Set.univ = ν Set.univ := by
      rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [Measure.smul_apply, huniv, ENNReal.smul_def, smul_eq_mul] at hu
    have hpos : ν Set.univ ≠ 0 := (IsOpen.measure_pos ν isOpen_univ ⟨1, Set.mem_univ _⟩).ne'
    have htop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    have hsf1 : (haarScalarFactor ν' ν : ENNReal) = 1 :=
      (ENNReal.mul_left_inj hpos htop).mp (by simpa [mul_comm] using hu.symm)
    have hsf1' : haarScalarFactor ν' ν = 1 := ENNReal.coe_injective hsf1
    rw [hs, hsf1', one_smul]
  have h1 : ∫⁻ u in unitSphere p, f u⁻¹ ∂μp p = ∫⁻ u : U, f (u⁻¹).val ∂ν := by
    rw [← hν_map]
    exact lintegral_map (f := fun x : ℚ_[p] => f x⁻¹) (hf.comp measurable_inv) measurable_subtype_coe
  have h2 : ∫⁻ u in unitSphere p, f u ∂μp p = ∫⁻ u : U, f u.val ∂ν := by
    rw [← hν_map, lintegral_map hf measurable_subtype_coe]
  rw [h1, h2]
  have h3 : ∫⁻ u : U, f (u⁻¹).val ∂ν = ∫⁻ u : U, f u.val ∂ν' :=
    (lintegral_map (hf.comp measurable_subtype_coe) continuous_inv.measurable).symm
  rw [h3, hν'_eq]

theorem lintegral_inv_padic {f : ℚ_[p] → ENNReal} (hf : Measurable f) :
    ∫⁻ t : ℚ_[p], ENNReal.ofReal (‖t‖ ^ (-2 : ℤ)) * f t⁻¹ ∂μp p = ∫⁻ t : ℚ_[p], f t ∂μp p := by
  let S : ℤ → Set ℚ_[p] := fun k => {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ k}
  have hSm : ∀ k : ℤ, MeasurableSet (S k) := fun k =>
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hSdisj : Pairwise fun k l : ℤ => Disjoint (S k) (S l) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro x hxk hxl
    apply hkl
    exact (zpow_right_strictMono₀ (one_lt_p (p := p))).injective (hxk.symm.trans hxl)
  have hcov : (Set.univ : Set ℚ_[p]) \ {(0 : ℚ_[p])} = ⋃ k : ℤ, S k := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_iUnion,
      S, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩
    · rintro ⟨k, hk⟩ h0
      rw [h0, norm_zero] at hk
      exact (bnd_pos (p := p) k).ne hk
  have hae : ((Set.univ : Set ℚ_[p]) \ {(0 : ℚ_[p])} : Set ℚ_[p]) =ᵐ[μp p] Set.univ := by
    rw [ae_eq_set]
    constructor
    · simp
    · have hsub : (Set.univ : Set ℚ_[p]) \ (Set.univ \ {(0 : ℚ_[p])}) ⊆ {(0 : ℚ_[p])} := by
        intro x hx; simp only [Set.mem_sdiff, Set.mem_univ, true_and, not_not] at hx; exact hx
      exact measure_mono_null hsub μp_singleton_zero
  have hcompl : ∀ g : ℚ_[p] → ENNReal,
      ∫⁻ t : ℚ_[p], g t ∂μp p = ∑' k : ℤ, ∫⁻ t in S k, g t ∂μp p := by
    intro g
    have h1 : ∫⁻ t : ℚ_[p], g t ∂μp p = ∫⁻ t in (Set.univ : Set ℚ_[p]) \ {(0 : ℚ_[p])}, g t ∂μp p := by
      rw [← setLIntegral_univ, Measure.restrict_congr_set hae]
    rw [h1, hcov, lintegral_iUnion hSm hSdisj]
  rw [hcompl, hcompl]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun k => ?_
  change ∫⁻ t in S (-k), ENNReal.ofReal (‖t‖ ^ (-2 : ℤ)) * f t⁻¹ ∂μp p =
    ∫⁻ t in S k, f t ∂μp p
  have hmul_S : ∀ m : ℤ, ∀ g : ℚ_[p] → ENNReal, Measurable g →
      ∫⁻ t in S m, g t ∂μp p =
        ENNReal.ofReal ((p : ℝ) ^ m) * ∫⁻ u in unitSphere p, g ((p : ℚ_[p]) ^ (-m) * u) ∂μp p := by
    intro m g hg
    have hc : (p : ℚ_[p]) ^ (-m) ≠ 0 := zpow_ne_zero _ p_ne_zero'
    have hpre : ((p : ℚ_[p]) ^ (-m) * ·) ⁻¹' S m = unitSphere p := by
      ext u
      simp only [Set.mem_preimage, S, unitSphere, Set.mem_ofPred_eq, norm_mul,
        Padic.norm_p_zpow, neg_neg]
      exact ⟨fun h => by nlinarith [bnd_pos (p := p) m], fun h => by rw [h, mul_one]⟩
    have h1 := lintegral_mul_padic (p := p) hc (hg.indicator (hSm m))
    have hind : (fun x : ℚ_[p] => (S m).indicator g ((p : ℚ_[p]) ^ (-m) * x)) =
        (unitSphere p).indicator (fun x => g ((p : ℚ_[p]) ^ (-m) * x)) := by
      funext x
      by_cases hx : x ∈ unitSphere p
      · have hx' : (p : ℚ_[p]) ^ (-m) * x ∈ S m := by rw [← hpre] at hx; exact hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      · have hx' : (p : ℚ_[p]) ^ (-m) * x ∉ S m := by rw [← hpre] at hx; exact hx
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    have hU : MeasurableSet (unitSphere p) :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [hind, lintegral_indicator (hSm m), lintegral_indicator hU,
      Padic.norm_p_zpow, neg_neg, ← _root_.zpow_neg] at h1
    have hmul_inv : ENNReal.ofReal ((p : ℝ) ^ m) * ENNReal.ofReal ((p : ℝ) ^ (-m)) = 1 := by
      rw [← ENNReal.ofReal_mul (bnd_pos (p := p) _).le,
        ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), add_neg_cancel, zpow_zero,
        ENNReal.ofReal_one]
    have h2 := congrArg (ENNReal.ofReal ((p : ℝ) ^ m) * ·) h1
    rw [← mul_assoc, hmul_inv, one_mul] at h2
    exact h2.symm
  have hmeas_lhs : Measurable fun t : ℚ_[p] => ENNReal.ofReal (‖t‖ ^ (-2 : ℤ)) * f t⁻¹ :=
    (ENNReal.measurable_ofReal.comp ((continuous_norm.measurable).pow_const (-2 : ℤ))).mul
      (hf.comp measurable_inv)
  rw [hmul_S (-k) (fun t => ENNReal.ofReal (‖t‖ ^ (-2 : ℤ)) * f t⁻¹) hmeas_lhs,
    hmul_S k f hf]
  have hsim : ∀ u ∈ unitSphere p,
      ENNReal.ofReal (‖(p : ℚ_[p]) ^ (-(-k)) * u‖ ^ (-2 : ℤ)) * f ((p : ℚ_[p]) ^ (-(-k)) * u)⁻¹ =
        ENNReal.ofReal ((p : ℝ) ^ (2 * k)) * f ((p : ℚ_[p]) ^ (-k) * u⁻¹) := by
    intro u hu
    simp only [unitSphere, Set.mem_ofPred_eq] at hu
    rw [neg_neg, norm_mul, hu, mul_one, Padic.norm_p_zpow, ← _root_.zpow_mul, mul_inv,
      ← _root_.zpow_neg]
    congr 2
    congr 1; ring
  have hU : MeasurableSet (unitSphere p) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hmeas_in : Measurable fun x : ℚ_[p] => f ((p : ℚ_[p]) ^ (-k) * x⁻¹) :=
    hf.comp ((measurable_const_mul ((p : ℚ_[p]) ^ (-k))).comp measurable_inv)
  rw [setLIntegral_congr_fun hU hsim, lintegral_const_mul _ hmeas_in,
    ← mul_assoc, ← ENNReal.ofReal_mul (bnd_pos (p := p) _).le,
    ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),
    show -k + 2 * k = k by ring]
  congr 1
  exact lintegral_unitSphere_inv (hf.comp (measurable_const_mul ((p : ℚ_[p]) ^ (-k))))

abbrev LowerIdx (n : ℕ) := { e : Fin n × Fin n // e.2 < e.1 }

def lowerMat (x : LowerIdx n → ℚ_[p]) : Mat p n :=
  Matrix.of fun i j => if i = j then 1 else if h : j < i then x ⟨(i, j), h⟩ else 0

theorem lowerMat_det (x : LowerIdx n → ℚ_[p]) : (lowerMat (p := p) x).det = 1 := by
  have htr : (lowerMat (p := p) x)ᵀ.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change lowerMat x j i = 0
    simp [lowerMat, hij.ne, hij.not_gt]
  rw [← det_transpose, det_of_isUpperTriangular htr]
  exact prod_eq_one fun i _ => by simp [lowerMat]

def lowerGL (x : LowerIdx n → ℚ_[p]) : G p n :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (lowerMat x) (by rw [lowerMat_det]; exact one_ne_zero)

theorem lowerGL_val (x : LowerIdx n → ℚ_[p]) : (lowerGL (p := p) x).val = lowerMat x := rfl

theorem lowerGL_mem_N (x : LowerIdx n → ℚ_[p]) : lowerGL (p := p) x ∈ N p n := by
  rw [mem_N]
  refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
  · simp [lowerGL_val, lowerMat, hij.ne, hij.not_gt]
  · simp [lowerGL_val, lowerMat]

theorem lowerGL_of_mem_N {u : G p n} (hu : u ∈ N p n) :
    lowerGL (fun e : LowerIdx n => u.val e.1.1 e.1.2) = u := by
  have hu' := mem_N.mp hu
  apply Units.ext
  ext i j
  rw [lowerGL_val, lowerMat, of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij.ne, hij.not_gt, hu'.1 hij]
  · simp [hu'.2]
  · simp [hij.ne', hij]

theorem lowerGL_continuous : Continuous (lowerGL (p := p) (n := n)) := by
  have hmat : Continuous (lowerMat (p := p) (n := n)) := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun x : LowerIdx n → ℚ_[p] =>
      if i = j then (1 : ℚ_[p]) else if h : j < i then x ⟨(i, j), h⟩ else 0
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact continuous_const
    · simp only [hij, ↓reduceIte]
      by_cases hlt : j < i
      · simp only [hlt, ↓reduceDIte]; exact continuous_apply _
      · simp only [hlt, ↓reduceDIte]; exact continuous_const
  have hdet_cont : Continuous fun M : Mat p n => M.det := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => continuous_const.smul ?_
    exact continuous_finsetProd _ fun i _ => continuous_apply_apply (σ i) i
  have hadj_cont : Continuous fun M : Mat p n => M.adjugate := by
    refine continuous_matrix fun i j => ?_
    simp_rw [Matrix.adjugate_apply]
    have hupd : Continuous fun M : Mat p n => M.updateRow j (Pi.single i 1) := by
      refine continuous_matrix fun a b => ?_
      by_cases haj : a = j
      · subst haj
        simp only [Matrix.updateRow_self]
        exact continuous_const
      · simp only [Matrix.updateRow_ne haj]
        exact continuous_apply_apply a b
    exact hdet_cont.comp hupd
  have hinv : Continuous fun x : LowerIdx n → ℚ_[p] => ((lowerGL (p := p) x)⁻¹).val := by
    have heq : (fun x : LowerIdx n → ℚ_[p] => ((lowerGL (p := p) x)⁻¹).val) =
        fun x => (lowerMat x).adjugate := by
      funext x
      rw [Matrix.coe_units_inv, lowerGL_val, Matrix.inv_def, lowerMat_det, Ring.inverse_one, one_smul]
    rw [heq]
    exact hadj_cont.comp hmat
  rw [Units.isInducing_embedProduct.continuous_iff]
  exact hmat.prodMk (MulOpposite.continuous_op.comp hinv)

instance sigmaFinite_μp : SigmaFinite (μp p) := inferInstance

def μN (p n : ℕ) [Fact p.Prime] : Measure (LowerIdx n → ℚ_[p]) :=
  Measure.pi (fun _ : LowerIdx n => μp p)

instance sigmaFinite_μN : SigmaFinite (μN p n) := by
  unfold μN; infer_instance

def intN (F : G p n → ENNReal) : ENNReal :=
  ∫⁻ x : LowerIdx n → ℚ_[p], F (lowerGL x) ∂μN p n

theorem lintegral_pi_add {ι : Type*} [Fintype ι] (c : ι → ℚ_[p])
    {g : (ι → ℚ_[p]) → ENNReal} (hg : Measurable g) :
    ∫⁻ x : ι → ℚ_[p], g (fun i => x i + c i) ∂Measure.pi (fun _ : ι => μp p) =
      ∫⁻ x : ι → ℚ_[p], g x ∂Measure.pi (fun _ : ι => μp p) := by
  let f : (ι → ℚ_[p]) → (ι → ℚ_[p]) := fun x i => x i + c i
  have hmp : MeasurePreserving f
      (Measure.pi fun _ : ι => μp p) (Measure.pi fun _ : ι => μp p) :=
    measurePreserving_pi (α := fun _ : ι => ℚ_[p]) (β := fun _ : ι => ℚ_[p])
      (fun _ => μp p) (fun _ => μp p) (f := fun i (y : ℚ_[p]) => y + c i) fun i =>
      ⟨measurable_add_const (c i), map_add_right_eq_self (μp p) (c i)⟩
  conv_rhs => rw [← hmp.map_eq]
  rw [lintegral_map hg hmp.measurable]

theorem sigmaFinite_smul_ofReal (r : ℝ) : SigmaFinite (ENNReal.ofReal r • μp p) := by
  refine ⟨⟨⟨fun k => Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (k : ℤ)), fun _ => trivial,
    fun k => ?_, ?_⟩⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul, μp_closedBall_zpow]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · refine ⟨0, ?_⟩; rw [hx, norm_zero]; exact (bnd_pos (p := p) 0).le
    · rw [Padic.norm_eq_zpow_neg_valuation hx]
      refine ⟨(-x.valuation).toNat, zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)⟩

theorem lintegral_pi_mul {ι : Type*} [Fintype ι] (c : ι → ℚ_[p]) (hc : ∀ i, c i ≠ 0)
    {g : (ι → ℚ_[p]) → ENNReal} (hg : Measurable g) :
    ∫⁻ x : ι → ℚ_[p], g (fun i => c i * x i) ∂Measure.pi (fun _ : ι => μp p) =
      (∏ i : ι, ENNReal.ofReal ‖c i‖⁻¹) *
        ∫⁻ x : ι → ℚ_[p], g x ∂Measure.pi (fun _ : ι => μp p) := by
  have hsf : ∀ i : ι, SigmaFinite ((μp p).map (c i * ·)) := fun i => by
    rw [μp_mul_map_eq_smul (hc i)]
    exact sigmaFinite_smul_ofReal _
  let μs : ι → Measure ℚ_[p] := fun i => ENNReal.ofReal ‖c i‖⁻¹ • μp p
  have hsf2 : ∀ i : ι, SigmaFinite (μs i) := fun i => sigmaFinite_smul_ofReal _
  have hmap : (Measure.pi fun _ : ι => μp p).map (fun (x : ι → ℚ_[p]) i => c i * x i) =
      (∏ i : ι, ENNReal.ofReal ‖c i‖⁻¹) • Measure.pi (fun _ : ι => μp p) := by
    rw [Measure.pi_map_pi (X := fun _ : ι => ℚ_[p]) (Y := fun _ : ι => ℚ_[p])
      (μ := fun _ : ι => μp p) (f := fun i (y : ℚ_[p]) => c i * y)
      (fun i => (measurable_const_mul (c i)).aemeasurable)]
    have hsm : (fun i : ι => (μp p).map (c i * ·)) = μs := funext fun i => μp_mul_map_eq_smul (hc i)
    rw [hsm]
    refine Measure.pi_eq (μ := μs) (μ' := (∏ i : ι, ENNReal.ofReal ‖c i‖⁻¹) •
        Measure.pi (fun _ : ι => μp p)) fun s hs => ?_
    rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    change ENNReal.ofReal ‖c i‖⁻¹ * μp p (s i) = (ENNReal.ofReal ‖c i‖⁻¹ • μp p) (s i)
    rw [Measure.smul_apply, smul_eq_mul]
  have hm : Measurable (fun (x : ι → ℚ_[p]) i => c i * x i) :=
    measurable_pi_iff.mpr fun i => (measurable_const_mul (c i)).comp (measurable_pi_apply i)
  rw [← lintegral_map hg hm, hmap, lintegral_smul_measure]
  rfl

theorem piSplit_symm_apply {ι : Type*} (P : ι → Prop) [DecidablePred P]
    (a : {i : ι // P i} → ℚ_[p]) (b : {i : ι // ¬ P i} → ℚ_[p]) (q : ι) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℚ_[p]) P).symm (a, b) q =
      if hq : P q then a ⟨q, hq⟩ else b ⟨q, hq⟩ :=
  Equiv.piEquivPiSubtypeProd_symm_apply P (fun _ => ℚ_[p]) (a, b) q

def piSingletonEquiv {ι : Type*} (x₀ : ι) (P : ι → Prop) (hP : ∀ x, P x ↔ x = x₀) :
    ({x : ι // P x} → ℚ_[p]) ≃ᵐ ℚ_[p] :=
  (MeasurableEquiv.piCongrLeft (fun _ : Unit => ℚ_[p])
    { toFun := fun _ => ()
      invFun := fun _ => ⟨x₀, (hP x₀).mpr rfl⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext ((hP x).mp hx).symm
      right_inv := fun () => rfl }).trans
    (MeasurableEquiv.piUnique (fun _ : Unit => ℚ_[p]))

theorem measurePreserving_piSingletonEquiv {ι : Type*} [Fintype ι]
    (x₀ : ι) (P : ι → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ x = x₀) :
    MeasurePreserving (piSingletonEquiv (p := p) x₀ P hP)
      (Measure.pi fun _ : {x : ι // P x} => μp p) (μp p) :=
  (measurePreserving_piUnique (fun _ : Unit => μp p)).comp
    (measurePreserving_piCongrLeft (fun _ : Unit => μp p) _)

theorem piSingletonEquiv_symm_apply {ι : Type*} (x₀ : ι) (P : ι → Prop) (hP : ∀ x, P x ↔ x = x₀)
    (t : ℚ_[p]) (y : {x : ι // P x}) :
    (piSingletonEquiv (p := p) x₀ P hP).symm t y = t := rfl

theorem intN_mul_N {f : G p n → ℝ} (hf : Continuous f) {u₀ : G p n} (hu₀ : u₀ ∈ N p n) :
    intN (fun u => ENNReal.ofReal (f (u * u₀))) = intN (fun u => ENNReal.ofReal (f u)) := by
  have hu₀' := mem_N.mp hu₀
  let colStep : ℕ → (LowerIdx n → ℚ_[p]) → (LowerIdx n → ℚ_[p]) := fun m x e =>
    if e.1.2.val = m then
      x e + ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
        (lowerMat x e.1.1 k) * u₀.val k e.1.2
    else x e
  have hm_step_all : ∀ m : ℕ, Measurable (colStep m) := by
    intro m
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases hm : e.1.2.val = m
    · simp only [colStep, hm, ↓reduceIte]
      refine (measurable_pi_apply e).add ?_
      refine Finset.measurable_sum _ fun k _ => ?_
      refine Measurable.mul ?_ measurable_const
      by_cases hek : e.1.1 = k
      · simp [lowerMat, hek]
      · by_cases hlt : k < e.1.1
        · simp only [lowerMat, of_apply, hek, ↓reduceIte, hlt, ↓reduceDIte]
          exact measurable_pi_apply _
        · simp [lowerMat, hek, hlt]
    · simp only [colStep, hm, ↓reduceIte]
      exact measurable_pi_apply e
  have hstep_pres : ∀ m : ℕ, ∀ g : (LowerIdx n → ℚ_[p]) → ENNReal, Measurable g →
      ∫⁻ x, g (colStep m x) ∂μN p n = ∫⁻ x, g x ∂μN p n := by
    intro m g hg
    let P : LowerIdx n → Prop := fun e => e.1.2.val = m
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : LowerIdx n => ℚ_[p]) P
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : LowerIdx n => μp p) P
    have hm_rhs : Measurable fun y : ({e : LowerIdx n // P e} → ℚ_[p]) × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) =>
        g (eSplit.symm y) := hg.comp eSplit.symm.measurable
    have hm_lhs : Measurable fun y : ({e : LowerIdx n // P e} → ℚ_[p]) × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) =>
        g (colStep m (eSplit.symm y)) := (hg.comp (hm_step_all m)).comp eSplit.symm.measurable
    have hlhs : ∫⁻ x, g (colStep m x) ∂μN p n =
        ∫⁻ y : ({e : LowerIdx n // P e} → ℚ_[p]) × ({e : LowerIdx n // ¬ P e} → ℚ_[p]),
          g (colStep m (eSplit.symm y)) ∂((Measure.pi fun _ => μp p).prod (Measure.pi fun _ => μp p)) := by
      rw [← hmp.map_eq, lintegral_map hm_lhs eSplit.measurable]
      refine lintegral_congr fun x => ?_
      rw [eSplit.symm_apply_apply]
    have hrhs : ∫⁻ x, g x ∂μN p n =
        ∫⁻ y : ({e : LowerIdx n // P e} → ℚ_[p]) × ({e : LowerIdx n // ¬ P e} → ℚ_[p]),
          g (eSplit.symm y) ∂((Measure.pi fun _ => μp p).prod (Measure.pi fun _ => μp p)) := by
      rw [← hmp.map_eq, lintegral_map hm_rhs eSplit.measurable]
      refine lintegral_congr fun x => ?_
      rw [eSplit.symm_apply_apply]
    rw [hlhs, hrhs, lintegral_prod_symm _ hm_lhs.aemeasurable, lintegral_prod_symm _ hm_rhs.aemeasurable]
    refine lintegral_congr fun z => ?_
    let shift : {e : LowerIdx n // P e} → ℚ_[p] := fun e =>
      ∑ k : Fin n,
        if h : e.val.1.2 < k ∧ k ≤ e.val.1.1 then
          (if e.val.1.1 = k then (1 : ℚ_[p])
            else if hk : k < e.val.1.1 then z ⟨⟨(e.val.1.1, k), hk⟩, by
              have h1 : e.val.1.2.val = m := e.property
              change ¬ k.val = m
              have h2 := Fin.lt_def.mp h.1
              omega⟩
            else 0) * u₀.val k e.val.1.2
        else 0
    have hEq : ∀ w : {e : LowerIdx n // P e} → ℚ_[p],
        colStep m (eSplit.symm (w, z)) = eSplit.symm (fun e => w e + shift e, z) := by
      intro w
      funext e
      have hsymm : ∀ (a : {e : LowerIdx n // P e} → ℚ_[p]) (b : {e : LowerIdx n // ¬ P e} → ℚ_[p])
          (q : LowerIdx n),
          eSplit.symm (a, b) q = if hq : P q then a ⟨q, hq⟩ else b ⟨q, hq⟩ := fun a b q =>
        piSplit_symm_apply P a b q
      by_cases he : P e
      · have hem : e.1.2.val = m := he
        change (if e.1.2.val = m then eSplit.symm (w, z) e +
            ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
              lowerMat (eSplit.symm (w, z)) e.1.1 k * u₀.val k e.1.2
          else eSplit.symm (w, z) e) = eSplit.symm (fun e => w e + shift e, z) e
        rw [ite_eq_left hem, hsymm, hsymm, dite_eq_left he, dite_eq_left he]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : e.1.2 < k ∧ k ≤ e.1.1
        · rw [ite_eq_left h, dite_eq_left h]
          congr 1
          simp only [lowerMat, of_apply]
          by_cases hek : e.1.1 = k
          · simp [hek]
          · have hklt : k < e.1.1 := lt_of_le_of_ne h.2 (Ne.symm hek)
            have hnotP : ¬ P ⟨(e.1.1, k), hklt⟩ := by
              change ¬ k.val = m
              have h2 := Fin.lt_def.mp h.1
              omega
            rw [ite_eq_right hek, ite_eq_right hek, dite_eq_left hklt, dite_eq_left hklt,
              hsymm, dite_eq_right hnotP]
        · rw [ite_eq_right h, dite_eq_right h]
      · have hem : e.1.2.val ≠ m := he
        change (if e.1.2.val = m then eSplit.symm (w, z) e +
            ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
              lowerMat (eSplit.symm (w, z)) e.1.1 k * u₀.val k e.1.2
          else eSplit.symm (w, z) e) = eSplit.symm (fun e => w e + shift e, z) e
        rw [ite_eq_right hem, hsymm, hsymm, dite_eq_right he, dite_eq_right he]
    simp_rw [hEq]
    exact lintegral_pi_add shift (hm_rhs.comp (measurable_id.prodMk measurable_const))
  let colMap : ℕ → (LowerIdx n → ℚ_[p]) → (LowerIdx n → ℚ_[p]) := fun m x e =>
    if e.1.2.val < m then (lowerGL x * u₀).val e.1.1 e.1.2 else x e
  have hcol_rec : ∀ m : ℕ, ∀ x : LowerIdx n → ℚ_[p],
      colMap (m + 1) x = colStep m (colMap m x) := by
    intro m x
    funext e
    by_cases hlt : e.1.2.val < m
    · have hlt1 : e.1.2.val < m + 1 := by omega
      have hne : e.1.2.val ≠ m := by omega
      simp only [colMap, colStep, hlt1, hlt, hne, ↓reduceIte]
    · by_cases heq : e.1.2.val = m
      · have hlt1 : e.1.2.val < m + 1 := by omega
        have hmul_entry : (lowerGL x * u₀).val e.1.1 e.1.2 =
            x e + ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
              lowerMat x e.1.1 k * u₀.val k e.1.2 := by
          rw [Units.val_mul, Matrix.mul_apply, lowerGL_val,
            ← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin n => e.1.2 ≤ k ∧ k ≤ e.1.1)]
          have hzero : ∑ k ∈ univ.filter (fun k : Fin n => ¬ (e.1.2 ≤ k ∧ k ≤ e.1.1)),
              lowerMat x e.1.1 k * u₀.val k e.1.2 = 0 := by
            refine sum_eq_zero fun k hk => ?_
            have hnot := (mem_filter.mp hk).2
            by_cases hkj : k < e.1.2
            · rw [hu₀'.1 hkj, mul_zero]
            · have hik : e.1.1 < k := by
                have h1 : e.1.2 ≤ k := not_lt.mp hkj
                exact not_le.mp (fun h2 => hnot ⟨h1, h2⟩)
              simp [lowerMat, hik.ne, hik.not_gt]
          rw [hzero, add_zero]
          have hmem_j : e.1.2 ∈ univ.filter (fun k : Fin n => e.1.2 ≤ k ∧ k ≤ e.1.1) :=
            mem_filter.mpr ⟨mem_univ _, le_rfl, e.property.le⟩
          rw [← add_sum_erase _ _ hmem_j, hu₀'.2, mul_one, lowerMat, of_apply,
            ite_eq_right e.property.ne', dite_eq_left e.property]
          congr 1
          have hfilt : (univ.filter (fun k : Fin n => e.1.2 ≤ k ∧ k ≤ e.1.1)).erase e.1.2 =
              univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1) := by
            ext k
            simp only [mem_erase, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨hne, h1, h2⟩ => ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
              fun ⟨h1, h2⟩ => ⟨h1.ne', h1.le, h2⟩⟩
          rw [hfilt]
        have hsum_eq : ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
            lowerMat x e.1.1 k * u₀.val k e.1.2 =
          ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
            lowerMat (colMap m x) e.1.1 k * u₀.val k e.1.2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨hjk, hki⟩ := (mem_filter.mp hk).2
          congr 1
          simp only [lowerMat, of_apply]
          by_cases hek : e.1.1 = k
          · simp [hek]
          · have hklt : k < e.1.1 := lt_of_le_of_ne hki (Ne.symm hek)
            have hkm : ¬ k.val < m := by
              have := Fin.lt_def.mp hjk
              omega
            simp [hek, hklt, colMap, hkm]
        change (if e.1.2.val < m + 1 then (lowerGL x * u₀).val e.1.1 e.1.2 else x e) =
          if e.1.2.val = m then
            (if e.1.2.val < m then (lowerGL x * u₀).val e.1.1 e.1.2 else x e) +
              ∑ k ∈ univ.filter (fun k : Fin n => e.1.2 < k ∧ k ≤ e.1.1),
                lowerMat (colMap m x) e.1.1 k * u₀.val k e.1.2
          else if e.1.2.val < m then (lowerGL x * u₀).val e.1.1 e.1.2 else x e
        rw [ite_eq_left hlt1, ite_eq_left heq, ite_eq_right hlt, hmul_entry, hsum_eq]
      · have hlt1 : ¬ e.1.2.val < m + 1 := by omega
        simp only [colMap, colStep, hlt1, hlt, heq, ↓reduceIte]
  have hcomp_pres : ∀ m : ℕ, ∀ g : (LowerIdx n → ℚ_[p]) → ENNReal, Measurable g →
      ∫⁻ x, g (colMap m x) ∂μN p n = ∫⁻ x, g x ∂μN p n := by
    intro m
    induction m with
    | zero =>
      intro g _
      have h0 : colMap 0 = id := by funext x e; simp [colMap]
      rw [h0]; rfl
    | succ k ihk =>
      intro g hg
      have hrec' : (fun x => g (colMap (k + 1) x)) = fun x => g (colStep k (colMap k x)) := by
        funext x; rw [hcol_rec]
      rw [hrec', ihk (fun x => g (colStep k x)) (hg.comp (hm_step_all k)), hstep_pres k g hg]
  have hmeas_F : Measurable fun x : LowerIdx n → ℚ_[p] => ENNReal.ofReal (f (lowerGL x)) :=
    (ENNReal.continuous_ofReal.comp (hf.comp lowerGL_continuous)).measurable
  have hn : ∀ x : LowerIdx n → ℚ_[p], lowerGL (colMap n x) = lowerGL x * u₀ := by
    intro x
    have hmem : lowerGL x * u₀ ∈ N p n := (N p n).mul_mem (lowerGL_mem_N x) hu₀
    rw [← lowerGL_of_mem_N hmem]
    congr 1
    funext e
    simp [colMap, e.1.2.isLt]
  unfold intN
  simp_rw [← hn]
  exact hcomp_pres n _ hmeas_F

theorem intN_mul_diag {f : G p n → ℝ} (hf : Continuous f)
    (hfb : ∀ b ∈ B p n, ∀ g, f (b * g) = modChar p n b * f g)
    {d : G p n} (hd : ∀ i j : Fin n, i ≠ j → d.val i j = 0) :
    intN (fun u => ENNReal.ofReal (f (u * d))) = intN (fun u => ENNReal.ofReal (f u)) := by
  have hdB : d ∈ B p n := fun i j hij => hd i j hij.ne'
  have hdnz : ∀ i : Fin n, d.val i i ≠ 0 := diag_nz hdB
  have hconj : ∀ x : LowerIdx n → ℚ_[p],
      d⁻¹ * lowerGL x * d = lowerGL (fun e => (d.val e.1.1 e.1.1)⁻¹ * d.val e.1.2 e.1.2 * x e) := by
    intro x
    have hdinv : ∀ i j : Fin n, (d⁻¹).val i j = if i = j then (d.val i i)⁻¹ else 0 := by
      intro i j
      set v : Fin n → ℚ_[p] := fun k => d.val k k
      have h1 : d.val = diagonal v := by
        ext a b; by_cases hab : a = b <;> simp [hab, hd, v]
      have h2 : (d⁻¹).val = diagonal (fun k => (v k)⁻¹) := by
        rw [Matrix.coe_units_inv]
        apply Matrix.inv_eq_right_inv
        calc d.val * diagonal (fun k => (v k)⁻¹)
            = diagonal v * diagonal (fun k => (v k)⁻¹) := by rw [h1]
          _ = diagonal (fun k => v k * (v k)⁻¹) := diagonal_mul_diagonal _ _
          _ = diagonal (fun _ => (1 : ℚ_[p])) := by
              congr 1; funext a; exact mul_inv_cancel₀ (hdnz a)
          _ = 1 := diagonal_one
      rw [h2, diagonal_apply]
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
    have hsum1 : ∑ k : Fin n, ((d⁻¹).val * (lowerGL x).val) i k * d.val k j =
        ((d⁻¹).val * (lowerGL x).val) i j * d.val j j := by
      refine Fintype.sum_eq_single j fun k hkj => ?_
      rw [hd k j hkj, mul_zero]
    rw [hsum1, Matrix.mul_apply]
    have hsum2 : ∑ k : Fin n, (d⁻¹).val i k * (lowerGL x).val k j =
        (d.val i i)⁻¹ * (lowerGL x).val i j := by
      rw [Fintype.sum_eq_single i]
      · rw [hdinv i i, ite_eq_left rfl]
      · intro k hki; rw [hdinv i k, ite_eq_right hki.symm, zero_mul]
    rw [hsum2, lowerGL_val, lowerGL_val, lowerMat, lowerMat, of_apply, of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hij.not_gt]
    · simp [inv_mul_cancel₀ (hdnz i)]
    · simp only [hij.ne', ↓reduceIte, hij, ↓reduceDIte]
      ring
  have hmul : ∀ x : LowerIdx n → ℚ_[p],
      lowerGL x * d = d * lowerGL (fun e => (d.val e.1.1 e.1.1)⁻¹ * d.val e.1.2 e.1.2 * x e) := by
    intro x
    rw [← hconj x]; group
  unfold intN
  simp_rw [hmul, hfb d hdB]
  have hof : ∀ x : LowerIdx n → ℚ_[p],
      ENNReal.ofReal (modChar p n d * f (lowerGL (fun e => (d.val e.1.1 e.1.1)⁻¹ * d.val e.1.2 e.1.2 * x e))) =
        ENNReal.ofReal (modChar p n d) *
          ENNReal.ofReal (f (lowerGL (fun e => (d.val e.1.1 e.1.1)⁻¹ * d.val e.1.2 e.1.2 * x e))) := fun x =>
    ENNReal.ofReal_mul (modChar_pos d).le
  simp_rw [hof]
  have hmeas_g : Measurable fun x : LowerIdx n → ℚ_[p] => ENNReal.ofReal (f (lowerGL x)) :=
    (ENNReal.continuous_ofReal.comp (hf.comp lowerGL_continuous)).measurable
  let c : LowerIdx n → ℚ_[p] := fun e => (d.val e.1.1 e.1.1)⁻¹ * d.val e.1.2 e.1.2
  have hc_nz : ∀ e : LowerIdx n, c e ≠ 0 := fun e =>
    mul_ne_zero (inv_ne_zero (hdnz _)) (hdnz _)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (modChar p n d) *
      (∫⁻ x : LowerIdx n → ℚ_[p], ENNReal.ofReal (f (lowerGL (fun e => c e * x e))) ∂Measure.pi fun _ => μp p) =
    ∫⁻ x : LowerIdx n → ℚ_[p], ENNReal.ofReal (f (lowerGL x)) ∂Measure.pi fun _ => μp p
  rw [lintegral_pi_mul c hc_nz hmeas_g, ← mul_assoc]
  have hprod : ENNReal.ofReal (modChar p n d) * ∏ e : LowerIdx n, ENNReal.ofReal ‖c e‖⁻¹ = 1 := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => inv_nonneg.mpr (norm_nonneg _)),
      ← ENNReal.ofReal_mul (modChar_pos d).le]
    suffices h : modChar p n d * ∏ e : LowerIdx n, ‖c e‖⁻¹ = 1 by
      rw [h, ENNReal.ofReal_one]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hnorm_e : ∀ e : LowerIdx n,
        ‖c e‖⁻¹ =
          (p : ℝ) ^ ((d.val e.1.2 e.1.2).valuation - (d.val e.1.1 e.1.1).valuation) := by
      intro e
      change ‖(d.val e.1.1 e.1.1)⁻¹ * d.val e.1.2 e.1.2‖⁻¹ = _
      rw [norm_mul, norm_inv, mul_inv, inv_inv,
        Padic.norm_eq_zpow_neg_valuation (hdnz e.1.1),
        Padic.norm_eq_zpow_neg_valuation (hdnz e.1.2),
        ← _root_.zpow_neg, neg_neg, ← zpow_add₀ hp]
      congr 1; ring
    simp_rw [hnorm_e, prod_zpow_eq_zpow_sum _ hp]
    unfold modChar
    rw [prod_zpow_eq_zpow_sum _ hp, ← zpow_add₀ hp]
    have hexp : (∑ i : Fin n, -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * (d.val i i).valuation)) +
        ∑ e : LowerIdx n, ((d.val e.1.2 e.1.2).valuation - (d.val e.1.1 e.1.1).valuation) = 0 := by
      have h1 : ∑ e : LowerIdx n, ((d.val e.1.2 e.1.2).valuation - (d.val e.1.1 e.1.1).valuation) =
          ∑ i : Fin n, ∑ j : Fin n,
            if j < i then (d.val j j).valuation - (d.val i i).valuation else 0 := by
        rw [← Fintype.sum_prod_type']
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (e : LowerIdx n) _ => e.1)
          (fun e _ => mem_filter.mpr ⟨mem_univ _, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, (mem_filter.mp hq).2⟩, mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      have h2 : ∑ i : Fin n, ∑ j : Fin n,
          (if j < i then (d.val j j).valuation - (d.val i i).valuation else 0) =
          ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i.val : ℤ)) * (d.val i i).valuation := by
        have hsplit : ∀ i j : Fin n,
            (if j < i then (d.val j j).valuation - (d.val i i).valuation else 0) =
            (if j < i then (d.val j j).valuation else 0) -
            (if j < i then (d.val i i).valuation else 0) := fun i j => by split_ifs <;> ring
        simp_rw [hsplit, sum_sub_distrib]
        rw [Finset.sum_comm (f := fun i j : Fin n => if j < i then (d.val j j).valuation else 0)]
        rw [← sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc1 : (univ.filter fun j : Fin n => i < j).card = n - 1 - i.val := by
          have : univ.filter (fun j : Fin n => i < j) = Ioi i := by ext; simp
          rw [this, Fin.card_Ioi]
        have hc2 : (univ.filter fun j : Fin n => j < i).card = i.val := by
          have : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
          rw [this, Fin.card_Iio]
        rw [hc1, hc2]
        have hi : i.val ≤ n - 1 := by omega
        have hcast : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
        rw [hcast]
        ring
      rw [h2, ← sum_add_distrib]
      exact sum_eq_zero fun i _ => by ring
    rw [hexp, zpow_zero]
  rw [hprod, one_mul]

def adjSwap (i : Fin n) (hi : i.val + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap i ⟨i.val + 1, hi⟩

def adjSwapGL (i : Fin n) (hi : i.val + 1 < n) : G p n :=
  pGL (adjSwap i hi)

theorem adjSwapGL_sq (i : Fin n) (hi : i.val + 1 < n) :
    adjSwapGL (p := p) i hi * adjSwapGL i hi = 1 := by
  unfold adjSwapGL adjSwap
  apply Units.ext
  ext a b
  rw [Units.val_mul, pGL_mul_apply, coe_pGL, Units.val_one]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.swap_inv, Equiv.swap_apply_self, Matrix.one_apply]

theorem adjSwapGL_inv (i : Fin n) (hi : i.val + 1 < n) :
    (adjSwapGL (p := p) i hi)⁻¹ = adjSwapGL i hi :=
  inv_eq_of_mul_eq_one_right (adjSwapGL_sq i hi)

def bSwapMat (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) : Mat p n :=
  Matrix.of fun a b =>
    let j : Fin n := ⟨i.val + 1, hi⟩
    if a = i ∧ b = i then -t⁻¹
    else if a = i ∧ b = j then 1
    else if a = j ∧ b = j then t
    else if a = b then 1
    else 0

def bSwapInvMat (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) : Mat p n :=
  Matrix.of fun a b =>
    let j : Fin n := ⟨i.val + 1, hi⟩
    if a = i ∧ b = i then -t
    else if a = i ∧ b = j then 1
    else if a = j ∧ b = j then t⁻¹
    else if a = b then 1
    else 0

theorem padic_valuation_neg (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have h1 := Padic.norm_eq_zpow_neg_valuation hx
    have h2 := Padic.norm_eq_zpow_neg_valuation hnx
    rw [norm_neg] at h2
    have h3 := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective (h2.symm.trans h1)
    omega

theorem bSwapMat_ii (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    bSwapMat i hi t i i = -t⁻¹ := by simp [bSwapMat]

theorem bSwapMat_ij (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    bSwapMat i hi t i ⟨i.val + 1, hi⟩ = 1 := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapMat, hij.symm]

theorem bSwapMat_jj (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    bSwapMat i hi t ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ = t := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapMat, hij.symm]

theorem bSwapMat_row_i (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) {k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ ⟨i.val + 1, hi⟩) :
    bSwapMat i hi t i k = 0 := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapMat, hki, hki.symm, hkj, hij]

theorem bSwapMat_row_j (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) {k : Fin n}
    (hkj : k ≠ ⟨i.val + 1, hi⟩) :
    bSwapMat i hi t ⟨i.val + 1, hi⟩ k = 0 := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapMat, hij.symm, hkj, hkj.symm]

theorem bSwapMat_other (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) {a : Fin n}
    (hai : a ≠ i) (haj : a ≠ ⟨i.val + 1, hi⟩) (b : Fin n) :
    bSwapMat i hi t a b = if a = b then 1 else 0 := by
  simp [bSwapMat, hai, haj]

theorem bSwapInvMat_ii (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    bSwapInvMat i hi t i i = -t := by simp [bSwapInvMat]

theorem bSwapInvMat_ij (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    bSwapInvMat i hi t i ⟨i.val + 1, hi⟩ = 1 := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapInvMat, hij.symm]

theorem bSwapInvMat_jj (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    bSwapInvMat i hi t ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ = t⁻¹ := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapInvMat, hij.symm]

theorem bSwapInvMat_row_i (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) {k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ ⟨i.val + 1, hi⟩) :
    bSwapInvMat i hi t i k = 0 := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapInvMat, hki, hki.symm, hkj, hij]

theorem bSwapInvMat_row_j (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) {k : Fin n}
    (hkj : k ≠ ⟨i.val + 1, hi⟩) :
    bSwapInvMat i hi t ⟨i.val + 1, hi⟩ k = 0 := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp [bSwapInvMat, hij.symm, hkj, hkj.symm]

theorem bSwapInvMat_other (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) {a : Fin n}
    (hai : a ≠ i) (haj : a ≠ ⟨i.val + 1, hi⟩) (b : Fin n) :
    bSwapInvMat i hi t a b = if a = b then 1 else 0 := by
  simp [bSwapInvMat, hai, haj]

def bSwapGL (i : Fin n) (hi : i.val + 1 < n) {t : ℚ_[p]} (ht : t ≠ 0) : G p n where
  val := bSwapMat i hi t
  inv := bSwapInvMat i hi t
  val_inv := by
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases eq_or_ne a i with rfl | hai
    · rw [← add_sum_erase _ _ (mem_univ a),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
      have hrest : ∑ k ∈ (univ.erase a).erase j, bSwapMat a hi t a k * bSwapInvMat a hi t k b = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hkj := (mem_erase.mp hk).1
        have hka := (mem_erase.mp (mem_erase.mp hk).2).1
        rw [bSwapMat_row_i a hi t hka hkj, zero_mul]
      rw [hrest, add_zero, bSwapMat_ii, bSwapMat_ij, one_mul]
      rcases eq_or_ne b a with rfl | hba
      · rw [bSwapInvMat_ii, bSwapInvMat_row_j b hi t hij, add_zero, neg_mul_neg,
          inv_mul_cancel₀ ht, ite_eq_left rfl]
      · rcases eq_or_ne b j with rfl | hbj
        · rw [bSwapInvMat_ij, bSwapInvMat_jj, mul_one, neg_add_cancel, ite_eq_right hij]
        · rw [bSwapInvMat_row_i a hi t hba hbj, bSwapInvMat_row_j a hi t hbj,
            mul_zero, add_zero, ite_eq_right hba.symm]
    · rcases eq_or_ne a j with rfl | haj
      · rw [Fintype.sum_eq_single j]
        · rw [bSwapMat_jj]
          rcases eq_or_ne b j with rfl | hbj
          · rw [bSwapInvMat_jj, mul_inv_cancel₀ ht, ite_eq_left rfl]
          · rw [bSwapInvMat_row_j i hi t hbj, mul_zero, ite_eq_right hbj.symm]
        · intro k hkj
          rw [bSwapMat_row_j i hi t hkj, zero_mul]
      · rw [Fintype.sum_eq_single a]
        · rw [bSwapMat_other i hi t hai haj, ite_eq_left rfl, one_mul,
            bSwapInvMat_other i hi t hai haj]
        · intro k hka
          rw [bSwapMat_other i hi t hai haj, ite_eq_right hka.symm, zero_mul]
  inv_val := by
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases eq_or_ne a i with rfl | hai
    · rw [← add_sum_erase _ _ (mem_univ a),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
      have hrest : ∑ k ∈ (univ.erase a).erase j, bSwapInvMat a hi t a k * bSwapMat a hi t k b = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hkj := (mem_erase.mp hk).1
        have hka := (mem_erase.mp (mem_erase.mp hk).2).1
        rw [bSwapInvMat_row_i a hi t hka hkj, zero_mul]
      rw [hrest, add_zero, bSwapInvMat_ii, bSwapInvMat_ij, one_mul]
      rcases eq_or_ne b a with rfl | hba
      · rw [bSwapMat_ii, bSwapMat_row_j b hi t hij, add_zero, neg_mul_neg,
          mul_inv_cancel₀ ht, ite_eq_left rfl]
      · rcases eq_or_ne b j with rfl | hbj
        · rw [bSwapMat_ij, bSwapMat_jj, mul_one, neg_add_cancel, ite_eq_right hij]
        · rw [bSwapMat_row_i a hi t hba hbj, bSwapMat_row_j a hi t hbj,
            mul_zero, add_zero, ite_eq_right hba.symm]
    · rcases eq_or_ne a j with rfl | haj
      · rw [Fintype.sum_eq_single j]
        · rw [bSwapInvMat_jj]
          rcases eq_or_ne b j with rfl | hbj
          · rw [bSwapMat_jj, inv_mul_cancel₀ ht, ite_eq_left rfl]
          · rw [bSwapMat_row_j i hi t hbj, mul_zero, ite_eq_right hbj.symm]
        · intro k hkj
          rw [bSwapInvMat_row_j i hi t hkj, zero_mul]
      · rw [Fintype.sum_eq_single a]
        · rw [bSwapInvMat_other i hi t hai haj, ite_eq_left rfl, one_mul,
            bSwapMat_other i hi t hai haj]
        · intro k hka
          rw [bSwapInvMat_other i hi t hai haj, ite_eq_right hka.symm, zero_mul]

theorem bSwapGL_mem_B (i : Fin n) (hi : i.val + 1 < n) {t : ℚ_[p]} (ht : t ≠ 0) :
    bSwapGL i hi ht ∈ B p n := by
  intro a b hab
  change b < a at hab
  change bSwapMat i hi t a b = 0
  have h1 : a ≠ b := hab.ne'
  have h2 : ¬ (a = i ∧ b = ⟨i.val + 1, hi⟩) := by
    rintro ⟨rfl, rfl⟩
    have := Fin.lt_def.mp hab
    dsimp at this; omega
  have h3 : ¬ (a = i ∧ b = i) := fun h => h1 (h.1.trans h.2.symm)
  have h4 : ¬ (a = ⟨i.val + 1, hi⟩ ∧ b = ⟨i.val + 1, hi⟩) := fun h => h1 (h.1.trans h.2.symm)
  simp [bSwapMat, h1, h2, h3, h4]

theorem modChar_bSwapGL (i : Fin n) (hi : i.val + 1 < n) {t : ℚ_[p]} (ht : t ≠ 0) :
    modChar p n (bSwapGL i hi ht) = ‖t‖ ^ (-2 : ℤ) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
  unfold modChar
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have hrest : ∏ k ∈ (univ.erase i).erase j,
      (p : ℝ) ^ (-(((n : ℤ) - 1 - 2 * (k.val : ℤ)) * ((bSwapGL i hi ht).val k k).valuation)) = 1 := by
    refine prod_eq_one fun k hk => ?_
    have hkj := (mem_erase.mp hk).1
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    have hv : (bSwapGL i hi ht).val k k = 1 := by simp [bSwapGL, bSwapMat, j, hki, hkj]
    rw [hv, Padic.valuation_one, mul_zero, neg_zero, zpow_zero]
  rw [hrest, mul_one]
  have hvi : ((bSwapGL i hi ht).val i i).valuation = -t.valuation := by
    have h1 : (bSwapGL i hi ht).val i i = -t⁻¹ := by simp [bSwapGL, bSwapMat]
    rw [h1, padic_valuation_neg, Padic.valuation_inv]
  have hvj : ((bSwapGL i hi ht).val j j).valuation = t.valuation := by
    have h1 : (bSwapGL i hi ht).val j j = t := by simp [bSwapGL, bSwapMat, j, hij.symm]
    rw [h1]
  rw [hvi, hvj, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),
    Padic.norm_eq_zpow_neg_valuation ht, ← _root_.zpow_mul]
  congr 1
  have hjv : (j.val : ℤ) = (i.val : ℤ) + 1 := by simp [j]
  rw [hjv]
  ring

theorem tGL_mul_adjSwap (i : Fin n) (hi : i.val + 1 < n) {t : ℚ_[p]} (ht : t ≠ 0) :
    tGL ⟨i.val + 1, hi⟩ i (fun h => by have := congrArg Fin.val h; dsimp at this; omega) t *
      adjSwapGL i hi =
    bSwapGL i hi ht *
      tGL ⟨i.val + 1, hi⟩ i (fun h => by have := congrArg Fin.val h; dsimp at this; omega) t⁻¹ := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
  apply Units.ext
  ext a b
  rw [Units.val_mul, Units.val_mul, adjSwapGL, mul_pGL_apply, adjSwap]
  change transvection j i t a (Equiv.swap i j b) =
    (bSwapMat i hi t * transvection j i t⁻¹) a b
  rw [Matrix.mul_apply]
  have htrans : ∀ (c : ℚ_[p]) (r s : Fin n),
      transvection j i c r s = (if r = s then 1 else 0) + if r = j ∧ s = i then c else 0 := by
    intro c r s
    simp [transvection, Matrix.one_apply, Matrix.single, eq_comm]
  rw [htrans]
  rcases eq_or_ne a i with rfl | hai
  · rw [← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
    have hrest : ∑ k ∈ (univ.erase a).erase j,
        bSwapMat a hi t a k * transvection j a t⁻¹ k b = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkj := (mem_erase.mp hk).1
      have hka := (mem_erase.mp (mem_erase.mp hk).2).1
      rw [bSwapMat_row_i a hi t hka hkj, zero_mul]
    rw [hrest, add_zero, htrans, htrans, bSwapMat_ii, bSwapMat_ij, one_mul]
    rcases eq_or_ne b a with rfl | hba
    · simp [hij, hij.symm, Equiv.swap_apply_left, neg_add_cancel]
    · rcases eq_or_ne b j with rfl | hbj
      · simp [hij, hij.symm, Equiv.swap_apply_right]
      · simp [hij, hba, hba.symm, hbj.symm, Equiv.swap_apply_of_ne_of_ne hba hbj]
  · rcases eq_or_ne a j with rfl | haj
    · rw [Fintype.sum_eq_single j]
      · rw [bSwapMat_jj, htrans]
        rcases eq_or_ne b i with rfl | hbi
        · simp [hij.symm, Equiv.swap_apply_left, mul_inv_cancel₀ ht]
        · rcases eq_or_ne b j with rfl | hbj
          · simp [hij.symm, Equiv.swap_apply_right]
          · simp [hbi, hbj.symm, Equiv.swap_apply_of_ne_of_ne hbi hbj]
      · intro k hkj
        rw [bSwapMat_row_j i hi t hkj, zero_mul]
    · rw [Fintype.sum_eq_single a]
      · rw [bSwapMat_other i hi t hai haj, ite_eq_left rfl, one_mul, htrans]
        have hba_iff : a = Equiv.swap i j b ↔ a = b := by
          constructor
          · intro h
            have hbi : b ≠ i := fun hb => by subst hb; rw [Equiv.swap_apply_left] at h; exact haj h
            have hbj : b ≠ j := fun hb => by subst hb; rw [Equiv.swap_apply_right] at h; exact hai h
            rwa [Equiv.swap_apply_of_ne_of_ne hbi hbj] at h
          · rintro rfl
            rw [Equiv.swap_apply_of_ne_of_ne hai haj]
        by_cases hab : a = b
        · subst hab
          simp [haj, Equiv.swap_apply_of_ne_of_ne hai haj]
        · simp [haj, hab, mt hba_iff.mp hab]
      · intro k hka
        rw [bSwapMat_other i hi t hai haj, ite_eq_right hka.symm, zero_mul]

theorem intN_mul_swap {f : G p n → ℝ} (hf : Continuous f)
    (hfb : ∀ b ∈ B p n, ∀ g, f (b * g) = modChar p n b * f g)
    (i : Fin n) (hi : i.val + 1 < n) :
    intN (fun u => ENNReal.ofReal (f (u * adjSwapGL i hi))) =
      intN (fun u => ENNReal.ofReal (f u)) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij_lt : i < j := Fin.lt_def.mpr (by dsimp [j]; omega)
  have hji_ne : j ≠ i := hij_lt.ne'
  let e0 : LowerIdx n := ⟨(j, i), hij_lt⟩
  let P : LowerIdx n → Prop := fun e => e = e0
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : LowerIdx n => ℚ_[p]) P
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : LowerIdx n => μp p) P
  let eUnit : ({e : LowerIdx n // P e} → ℚ_[p]) ≃ᵐ ℚ_[p] :=
    piSingletonEquiv (p := p) e0 P (fun _ => Iff.rfl)
  have hmp_unit := measurePreserving_piSingletonEquiv (p := p) e0 P (fun _ => Iff.rfl)
  let mkLower : ℚ_[p] → ({e : LowerIdx n // ¬ P e} → ℚ_[p]) → (LowerIdx n → ℚ_[p]) :=
    fun t z => eSplit.symm (eUnit.symm t, z)
  have hmk_meas : Measurable (Function.uncurry mkLower) :=
    eSplit.symm.measurable.comp ((eUnit.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have hmk_cont : Continuous (Function.uncurry mkLower) := by
    rw [continuous_pi_iff]
    intro e
    change Continuous fun tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) => mkLower tz.1 tz.2 e
    have hsymm : ∀ (a : {e : LowerIdx n // P e} → ℚ_[p]) (b : {e : LowerIdx n // ¬ P e} → ℚ_[p]),
        eSplit.symm (a, b) e = if he : P e then a ⟨e, he⟩ else b ⟨e, he⟩ := fun a b =>
      piSplit_symm_apply P a b e
    by_cases he : P e
    · have h1 : (fun tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) => mkLower tz.1 tz.2 e) =
          Prod.fst := by
        funext tz
        change eSplit.symm (eUnit.symm tz.1, tz.2) e = tz.1
        rw [hsymm, dite_eq_left he]
        rfl
      rw [h1]; exact continuous_fst
    · have h1 : (fun tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) => mkLower tz.1 tz.2 e) =
          fun tz => tz.2 ⟨e, he⟩ := by
        funext tz
        change eSplit.symm (eUnit.symm tz.1, tz.2) e = tz.2 ⟨e, he⟩
        rw [hsymm, dite_eq_right he]
      rw [h1]; exact (continuous_apply (⟨e, he⟩ : {e : LowerIdx n // ¬ P e})).comp continuous_snd
  have hsplit_int : ∀ g : (LowerIdx n → ℚ_[p]) → ENNReal, Measurable g →
      ∫⁻ x, g x ∂μN p n =
        ∫⁻ t : ℚ_[p], ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
          g (mkLower t z) ∂(Measure.pi fun _ => μp p) ∂μp p := by
    intro g hg
    have h1 := hmp_unit.prod (MeasurePreserving.id (Measure.pi fun _ : {e : LowerIdx n // ¬ P e} => μp p))
    have hcomp := h1.comp hmp
    have hm_g : Measurable fun tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) =>
        g (mkLower tz.1 tz.2) := hg.comp hmk_meas
    have heq : ∫⁻ x, g x ∂μN p n =
        ∫⁻ tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]),
          g (mkLower tz.1 tz.2) ∂((μp p).prod (Measure.pi fun _ => μp p)) := by
      rw [← hcomp.map_eq, lintegral_map hm_g hcomp.measurable]
      refine lintegral_congr fun x => ?_
      change g x = g (eSplit.symm (eUnit.symm (eUnit (eSplit x).1), (eSplit x).2))
      rw [eUnit.symm_apply_apply, Prod.mk.eta, eSplit.symm_apply_apply]
    rw [heq, lintegral_prod _ hm_g.aemeasurable]
  let lowerRest : ({e : LowerIdx n // ¬ P e} → ℚ_[p]) → G p n := fun z => lowerGL (mkLower 0 z)
  let shearZ : ℚ_[p] → ({e : LowerIdx n // ¬ P e} → ℚ_[p]) → ({e : LowerIdx n // ¬ P e} → ℚ_[p]) :=
    fun t z e =>
      if h : e.val.1.1 = j ∧ e.val.1.2 < i then
        z e + t * z ⟨⟨(i, e.val.1.2), h.2⟩, fun heq => by
          have := congrArg (fun q : LowerIdx n => q.1.1) heq
          exact hji_ne.symm this⟩
      else z e
  have hmul_decomp : ∀ (t : ℚ_[p]) (z : {e : LowerIdx n // ¬ P e} → ℚ_[p]),
      tGL j i hji_ne t * lowerRest z = lowerGL (mkLower t (shearZ t z)) := by
    intro t z
    apply Units.ext
    ext a b
    rw [Units.val_mul, lowerGL_val, lowerGL_val]
    change (transvection j i t * lowerMat (mkLower 0 z)) a b = lowerMat (mkLower t (shearZ t z)) a b
    have htrans_mul : (transvection j i t * lowerMat (mkLower 0 z)) a b =
        lowerMat (mkLower 0 z) a b + if a = j then t * lowerMat (mkLower 0 z) i b else 0 := by
      rw [Matrix.mul_apply]
      rcases eq_or_ne a j with rfl | haj
      · rw [ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ j),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hji_ne.symm, mem_univ i⟩)]
        have hrest : ∑ k ∈ (univ.erase j).erase i,
            transvection j i t j k * lowerMat (mkLower 0 z) k b = 0 := by
          refine sum_eq_zero fun k hk => ?_
          have hki := (mem_erase.mp hk).1
          have hkj := (mem_erase.mp (mem_erase.mp hk).2).1
          simp [transvection, Matrix.single, hkj.symm, hki.symm]
        rw [hrest, add_zero]
        have hjj : transvection j i t j j = 1 := by
          simp [transvection, Matrix.single, hji_ne.symm]
        have hji : transvection j i t j i = t := by
          simp [transvection, Matrix.single, hji_ne]
        rw [hjj, hji, one_mul]
      · rw [ite_eq_right haj, add_zero, Fintype.sum_eq_single a]
        · have haa : transvection j i t a a = 1 := by
            simp [transvection, Matrix.single, haj.symm]
          rw [haa, one_mul]
        · intro k hka
          have hak : transvection j i t a k = 0 := by
            simp [transvection, Matrix.single, haj.symm, hka.symm]
          rw [hak, zero_mul]
    rw [htrans_mul]
    have hmk_e0 : ∀ s : ℚ_[p], ∀ w : {e : LowerIdx n // ¬ P e} → ℚ_[p], mkLower s w e0 = s := by
      intro s w
      change eSplit.symm (eUnit.symm s, w) e0 = s
      rw [piSplit_symm_apply P (eUnit.symm s) w e0, dite_eq_left (rfl : P e0)]
      exact piSingletonEquiv_symm_apply e0 P (fun _ => Iff.rfl) s _
    have hmk_ne : ∀ (s : ℚ_[p]) (w : {e : LowerIdx n // ¬ P e} → ℚ_[p])
        (e : LowerIdx n) (he : ¬ P e), mkLower s w e = w ⟨e, he⟩ := by
      intro s w e he
      simp [mkLower, eSplit, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd_symm_apply, he]
    rcases eq_or_ne a b with rfl | hab
    · simp only [lowerMat, of_apply, ↓reduceIte]
      rcases eq_or_ne a j with rfl | haj
      · simp [hji_ne.symm, hij_lt.not_gt]
      · simp [haj]
    · simp only [lowerMat, of_apply, hab, ↓reduceIte]
      by_cases hlt : b < a
      · simp only [hlt, ↓reduceDIte]
        rcases eq_or_ne a j with rfl | haj
        · simp only [↓reduceIte]
          rcases eq_or_ne b i with rfl | hbi
          · have h1 : (⟨(j, b), hlt⟩ : LowerIdx n) = e0 := rfl
            rw [h1, hmk_e0 0 z, hmk_e0 t (shearZ t z), zero_add, ite_eq_left rfl, mul_one]
          · have hb_lt : b < i := by
              have h1 := Fin.lt_def.mp hlt
              have h2 : b.val ≠ i.val := fun h => hbi (Fin.ext h)
              exact Fin.lt_def.mpr (by dsimp [j] at h1; omega)
            have hnotP : ¬ P ⟨(j, b), hlt⟩ := fun h => by
              have := congrArg (fun q : LowerIdx n => q.1.2) h
              exact hbi this
            have hnotP2 : ¬ P ⟨(i, b), hb_lt⟩ := fun h => by
              have := congrArg (fun q : LowerIdx n => q.1.1) h
              exact hji_ne.symm this
            rw [ite_eq_right hb_lt.ne', dite_eq_left hb_lt,
              hmk_ne 0 z _ hnotP, hmk_ne 0 z _ hnotP2, hmk_ne t (shearZ t z) _ hnotP]
            simp only [shearZ, true_and, hb_lt, ↓reduceDIte]
        · simp only [haj, ↓reduceIte, add_zero]
          have hnotP : ¬ P ⟨(a, b), hlt⟩ := fun h => by
            have := congrArg (fun q : LowerIdx n => q.1.1) h
            exact haj this
          rw [hmk_ne 0 z _ hnotP, hmk_ne t (shearZ t z) _ hnotP]
          simp only [shearZ, haj, false_and, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte]
        rcases eq_or_ne a j with rfl | haj
        · have hnotlt : ¬ b < i := fun h => hlt (h.trans hij_lt)
          have hne : i ≠ b := fun h => by subst h; exact hlt hij_lt
          simp [hne, hnotlt]
        · simp [haj]
  have hshear_pres : ∀ (t : ℚ_[p]) (g : ({e : LowerIdx n // ¬ P e} → ℚ_[p]) → ENNReal),
      Measurable g →
      ∫⁻ z, g (shearZ t z) ∂(Measure.pi fun _ => μp p) =
        ∫⁻ z, g z ∂(Measure.pi fun _ => μp p) := by
    intro t g hg
    let Q : {e : LowerIdx n // ¬ P e} → Prop := fun e => e.val.1.1 = j ∧ e.val.1.2 < i
    let eQ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {e : LowerIdx n // ¬ P e} => ℚ_[p]) Q
    have hmpQ := measurePreserving_piEquivPiSubtypeProd (fun _ : {e : LowerIdx n // ¬ P e} => μp p) Q
    have hm_sh : Measurable (shearZ t) := by
      refine measurable_pi_iff.mpr fun e => ?_
      by_cases hQ : e.val.1.1 = j ∧ e.val.1.2 < i
      · simp only [shearZ, hQ]
        exact (measurable_pi_apply e).add ((measurable_const_mul t).comp (measurable_pi_apply _))
      · simp only [shearZ, hQ, ↓reduceDIte]
        exact measurable_pi_apply e
    have hm1 : Measurable fun y : ({e : {e : LowerIdx n // ¬ P e} // Q e} → ℚ_[p]) ×
        ({e : {e : LowerIdx n // ¬ P e} // ¬ Q e} → ℚ_[p]) => g (shearZ t (eQ.symm y)) :=
      (hg.comp hm_sh).comp eQ.symm.measurable
    have hm2 : Measurable fun y : ({e : {e : LowerIdx n // ¬ P e} // Q e} → ℚ_[p]) ×
        ({e : {e : LowerIdx n // ¬ P e} // ¬ Q e} → ℚ_[p]) => g (eQ.symm y) :=
      hg.comp eQ.symm.measurable
    have h1 : ∫⁻ z, g (shearZ t z) ∂(Measure.pi fun _ => μp p) =
        ∫⁻ y, g (shearZ t (eQ.symm y)) ∂((Measure.pi fun _ => μp p).prod (Measure.pi fun _ => μp p)) := by
      rw [← hmpQ.map_eq, lintegral_map hm1 hmpQ.measurable]
      refine lintegral_congr fun z => ?_
      change g (shearZ t z) = g (shearZ t (eQ.symm (eQ z)))
      rw [eQ.symm_apply_apply]
    have h2 : ∫⁻ z, g z ∂(Measure.pi fun _ => μp p) =
        ∫⁻ y, g (eQ.symm y) ∂((Measure.pi fun _ => μp p).prod (Measure.pi fun _ => μp p)) := by
      rw [← hmpQ.map_eq, lintegral_map hm2 hmpQ.measurable]
      refine lintegral_congr fun z => ?_
      change g z = g (eQ.symm (eQ z))
      rw [eQ.symm_apply_apply]
    rw [h1, h2, lintegral_prod_symm _ hm1.aemeasurable, lintegral_prod_symm _ hm2.aemeasurable]
    refine lintegral_congr fun z2 => ?_
    let cvec : {e : {e : LowerIdx n // ¬ P e} // Q e} → ℚ_[p] := fun e =>
      t * z2 ⟨⟨⟨(i, e.val.val.1.2), e.property.2⟩, fun heq => by
        have := congrArg (fun q : LowerIdx n => q.1.1) heq
        exact hji_ne.symm this⟩, fun h => hji_ne.symm h.1⟩
    have hEq : ∀ z1, shearZ t (eQ.symm (z1, z2)) = eQ.symm (fun e => z1 e + cvec e, z2) := by
      intro z1
      funext e
      have hsymmQ : ∀ (a : {e : {e : LowerIdx n // ¬ P e} // Q e} → ℚ_[p])
          (b : {e : {e : LowerIdx n // ¬ P e} // ¬ Q e} → ℚ_[p])
          (q : {e : LowerIdx n // ¬ P e}),
          eQ.symm (a, b) q = if hq : Q q then a ⟨q, hq⟩ else b ⟨q, hq⟩ := fun a b q =>
        piSplit_symm_apply Q a b q
      by_cases he : Q e
      · have hnotQ : ¬ Q ⟨⟨(i, e.val.1.2), he.2⟩, fun heq => by
            have := congrArg (fun q : LowerIdx n => q.1.1) heq
            exact hji_ne.symm this⟩ := fun h => hji_ne.symm h.1
        change (if h : e.val.1.1 = j ∧ e.val.1.2 < i then
            eQ.symm (z1, z2) e + t * eQ.symm (z1, z2) ⟨⟨(i, e.val.1.2), h.2⟩, _⟩
          else eQ.symm (z1, z2) e) = eQ.symm (fun e => z1 e + cvec e, z2) e
        rw [dite_eq_left he, hsymmQ, hsymmQ, hsymmQ, dite_eq_left he, dite_eq_right hnotQ,
          dite_eq_left he]
      · change (if h : e.val.1.1 = j ∧ e.val.1.2 < i then
            eQ.symm (z1, z2) e + t * eQ.symm (z1, z2) ⟨⟨(i, e.val.1.2), h.2⟩, _⟩
          else eQ.symm (z1, z2) e) = eQ.symm (fun e => z1 e + cvec e, z2) e
        rw [dite_eq_right he, hsymmQ, hsymmQ, dite_eq_right he, dite_eq_right he]
    simp_rw [hEq]
    have hm2' : Measurable fun z1 : {e : {e : LowerIdx n // ¬ P e} // Q e} → ℚ_[p] =>
        g (eQ.symm (z1, z2)) := hm2.comp (measurable_id.prodMk measurable_const)
    exact lintegral_pi_add cvec hm2'
  let swapIdx : {e : LowerIdx n // ¬ P e} ≃ {e : LowerIdx n // ¬ P e} :=
    let sw := adjSwap i hi
    let toF : {e : LowerIdx n // ¬ P e} → {e : LowerIdx n // ¬ P e} := fun e =>
      ⟨⟨(sw e.val.1.1, sw e.val.1.2), by
        have hlt := Fin.lt_def.mp e.val.2
        have hne : e.val.1 ≠ (j, i) := fun h => e.property (Subtype.ext h)
        change (sw e.val.1.2).val < (sw e.val.1.1).val
        by_cases h1 : e.val.1.1 = i
        · have h2 : e.val.1.2.val < i.val := by rw [h1] at hlt; exact hlt
          have h2ni : e.val.1.2 ≠ i := fun h => by rw [h] at h2; omega
          have h2nj : e.val.1.2 ≠ j := fun h => by rw [h] at h2; dsimp [j] at h2; omega
          rw [h1]
          change (Equiv.swap i j e.val.1.2).val < (Equiv.swap i j i).val
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2ni h2nj]
          dsimp [j]; omega
        · by_cases h1j : e.val.1.1 = j
          · have h2 : e.val.1.2 ≠ i := fun h => hne (Prod.ext h1j h)
            have h2lt : e.val.1.2.val < i.val := by
              rw [h1j] at hlt; dsimp [j] at hlt
              have : e.val.1.2.val ≠ i.val := fun h => h2 (Fin.ext h)
              omega
            have h2nj : e.val.1.2 ≠ j := fun h => by rw [h] at h2lt; dsimp [j] at h2lt; omega
            rw [h1j]
            change (Equiv.swap i j e.val.1.2).val < (Equiv.swap i j j).val
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2 h2nj]
            exact h2lt
          · change (Equiv.swap i j e.val.1.2).val < (Equiv.swap i j e.val.1.1).val
            rw [Equiv.swap_apply_of_ne_of_ne h1 h1j]
            by_cases h2i : e.val.1.2 = i
            · rw [h2i, Equiv.swap_apply_left]
              have h1gt : i.val + 1 < e.val.1.1.val := by
                rw [h2i] at hlt
                have : e.val.1.1.val ≠ i.val + 1 := fun h => h1j (Fin.ext h)
                omega
              dsimp [j]; omega
            · by_cases h2j : e.val.1.2 = j
              · rw [h2j, Equiv.swap_apply_right]
                rw [h2j] at hlt; dsimp [j] at hlt; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h2i h2j]; exact hlt⟩,
      fun heq => by
        have h1 := congrArg (fun q : LowerIdx n => q.1) heq
        dsimp at h1
        have ha : sw e.val.1.1 = j := congrArg Prod.fst h1
        have hb : sw e.val.1.2 = i := congrArg Prod.snd h1
        have ha' : e.val.1.1 = i := by
          have := congrArg sw ha
          simpa [sw, adjSwap, j, Equiv.swap_apply_self, Equiv.swap_apply_right] using this
        have hb' : e.val.1.2 = j := by
          have := congrArg sw hb
          simpa [sw, adjSwap, j, Equiv.swap_apply_self, Equiv.swap_apply_left] using this
        have := Fin.lt_def.mp e.val.2
        rw [ha', hb'] at this; dsimp [j] at this; omega⟩
    { toFun := toF
      invFun := toF
      left_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact Equiv.swap_apply_self _ _ _
        · exact Equiv.swap_apply_self _ _ _
      right_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact Equiv.swap_apply_self _ _ _
        · exact Equiv.swap_apply_self _ _ _ }
  have hconj_rest : ∀ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
      adjSwapGL i hi * lowerRest z * adjSwapGL i hi = lowerRest (z ∘ swapIdx) := by
    intro z
    have hmk_e0 : ∀ w : {e : LowerIdx n // ¬ P e} → ℚ_[p], mkLower 0 w e0 = 0 := fun w => by
      change eSplit.symm (eUnit.symm 0, w) e0 = 0
      rw [piSplit_symm_apply P (eUnit.symm 0) w e0, dite_eq_left (rfl : P e0)]
      rfl
    have hmk_ne : ∀ (w : {e : LowerIdx n // ¬ P e} → ℚ_[p])
        (e : LowerIdx n) (he : ¬ P e), mkLower 0 w e = w ⟨e, he⟩ := fun w e he => by
      change eSplit.symm (eUnit.symm 0, w) e = w ⟨e, he⟩
      rw [piSplit_symm_apply P (eUnit.symm 0) w e, dite_eq_right he]
    apply Units.ext
    ext a b
    rw [Units.val_mul, Units.val_mul, adjSwapGL, mul_pGL_apply, pGL_mul_apply]
    simp only [lowerRest, lowerGL_val, lowerMat, of_apply, adjSwap, Equiv.swap_inv]
    let sw := adjSwap i hi
    rcases eq_or_ne a b with rfl | hab
    · simp
    · have hsw_ne : Equiv.swap i j a ≠ Equiv.swap i j b := fun h => hab ((Equiv.swap i j).injective h)
      rw [ite_eq_right hsw_ne, ite_eq_right hab]
      by_cases hlt : b < a
      · rw [dite_eq_left hlt]
        by_cases he0 : (a, b) = (j, i)
        · have ha : a = j := congrArg Prod.fst he0
          have hb : b = i := congrArg Prod.snd he0
          have hnotlt : ¬ Equiv.swap i j b < Equiv.swap i j a := by
            rw [ha, hb, Equiv.swap_apply_right, Equiv.swap_apply_left]
            exact hij_lt.not_gt
          rw [dite_eq_right hnotlt]
          have h1 : (⟨(a, b), hlt⟩ : LowerIdx n) = e0 := Subtype.ext he0
          rw [h1, hmk_e0]
        · have hnotP : ¬ P ⟨(a, b), hlt⟩ := fun h => he0 (congrArg Subtype.val h)
          have hsw_lt : Equiv.swap i j b < Equiv.swap i j a :=
            (swapIdx ⟨⟨(a, b), hlt⟩, hnotP⟩).val.2
          have hsw_notP : ¬ P ⟨(Equiv.swap i j a, Equiv.swap i j b), hsw_lt⟩ :=
            (swapIdx ⟨⟨(a, b), hlt⟩, hnotP⟩).property
          rw [dite_eq_left hsw_lt, hmk_ne z _ hsw_notP, hmk_ne (z ∘ swapIdx) _ hnotP]
          rfl
      · rw [dite_eq_right hlt]
        have hba : a < b := lt_of_le_of_ne (not_lt.mp hlt) hab
        by_cases he0 : (b, a) = (j, i)
        · have hb : b = j := congrArg Prod.fst he0
          have ha : a = i := congrArg Prod.snd he0
          rw [ha, hb, Equiv.swap_apply_left, Equiv.swap_apply_right, dite_eq_left hij_lt]
          exact hmk_e0 z
        · have hnotP : ¬ P ⟨(b, a), hba⟩ := fun h => he0 (congrArg Subtype.val h)
          have hsw_gt : Equiv.swap i j a < Equiv.swap i j b :=
            (swapIdx ⟨⟨(b, a), hba⟩, hnotP⟩).val.2
          rw [dite_eq_right hsw_gt.not_gt]
  have hmeas_lhs : Measurable fun x : LowerIdx n → ℚ_[p] =>
      ENNReal.ofReal (f (lowerGL x * adjSwapGL i hi)) :=
    (ENNReal.continuous_ofReal.comp (hf.comp (lowerGL_continuous.mul continuous_const))).measurable
  have hmeas_rhs : Measurable fun x : LowerIdx n → ℚ_[p] => ENNReal.ofReal (f (lowerGL x)) :=
    (ENNReal.continuous_ofReal.comp (hf.comp lowerGL_continuous)).measurable
  unfold intN
  rw [hsplit_int _ hmeas_lhs, hsplit_int _ hmeas_rhs]
  have hstep1 : ∀ (h : G p n → ENNReal), Continuous h →
      ∀ t : ℚ_[p],
        ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p], h (lowerGL (mkLower t z)) ∂(Measure.pi fun _ => μp p) =
          ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
            h (tGL j i hji_ne t * lowerRest z) ∂(Measure.pi fun _ => μp p) := by
    intro h hh t
    simp_rw [hmul_decomp]
    have hm1 : Measurable fun z : {e : LowerIdx n // ¬ P e} → ℚ_[p] => h (lowerGL (mkLower t z)) :=
      (hh.comp (lowerGL_continuous.comp (hmk_cont.comp (continuous_const.prodMk continuous_id)))).measurable
    exact (hshear_pres t (fun z => h (lowerGL (mkLower t z))) hm1).symm
  have hc_lhs : Continuous fun u : G p n => ENNReal.ofReal (f (u * adjSwapGL i hi)) :=
    ENNReal.continuous_ofReal.comp (hf.comp (continuous_id.mul continuous_const))
  have hc_rhs : Continuous fun u : G p n => ENNReal.ofReal (f u) :=
    ENNReal.continuous_ofReal.comp hf
  simp_rw [hstep1 _ hc_lhs, hstep1 _ hc_rhs]
  have hinner_eq : ∀ t : ℚ_[p], t ≠ 0 →
      ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
        ENNReal.ofReal (f (tGL j i hji_ne t * lowerRest z * adjSwapGL i hi)) ∂(Measure.pi fun _ => μp p) =
      ENNReal.ofReal (‖t‖ ^ (-2 : ℤ)) *
        ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
          ENNReal.ofReal (f (tGL j i hji_ne t⁻¹ * lowerRest z)) ∂(Measure.pi fun _ => μp p) := by
    intro t ht
    have hrewrite : ∀ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
        tGL j i hji_ne t * lowerRest z * adjSwapGL i hi =
          bSwapGL i hi ht * (tGL j i hji_ne t⁻¹ * lowerRest (z ∘ swapIdx)) := by
      intro z
      calc tGL j i hji_ne t * lowerRest z * adjSwapGL i hi
          = tGL j i hji_ne t * (adjSwapGL i hi * adjSwapGL i hi) * lowerRest z * adjSwapGL i hi := by
              rw [adjSwapGL_sq, mul_one]
        _ = (tGL j i hji_ne t * adjSwapGL i hi) * (adjSwapGL i hi * lowerRest z * adjSwapGL i hi) := by
              group
        _ = (bSwapGL i hi ht * tGL j i hji_ne t⁻¹) * lowerRest (z ∘ swapIdx) := by
              rw [tGL_mul_adjSwap i hi ht, hconj_rest z]
        _ = bSwapGL i hi ht * (tGL j i hji_ne t⁻¹ * lowerRest (z ∘ swapIdx)) := by group
    simp_rw [hrewrite, hfb _ (bSwapGL_mem_B i hi ht), modChar_bSwapGL i hi ht,
      ENNReal.ofReal_mul (zpow_nonneg (norm_nonneg t) _)]
    have hm_rest : Measurable fun z : {e : LowerIdx n // ¬ P e} → ℚ_[p] =>
        ENNReal.ofReal (f (tGL j i hji_ne t⁻¹ * lowerRest z)) :=
      (ENNReal.continuous_ofReal.comp (hf.comp (continuous_const.mul
        (lowerGL_continuous.comp (hmk_cont.comp (continuous_const.prodMk continuous_id)))))).measurable
    have hmp_sw : MeasurePreserving (fun (z : {e : LowerIdx n // ¬ P e} → ℚ_[p]) => z ∘ swapIdx)
        (Measure.pi fun _ => μp p) (Measure.pi fun _ => μp p) := by
      have h1 := measurePreserving_piCongrLeft (fun _ : {e : LowerIdx n // ¬ P e} => μp p) swapIdx.symm
      have heq_f : (fun (z : {e : LowerIdx n // ¬ P e} → ℚ_[p]) => z ∘ swapIdx) =
          (MeasurableEquiv.piCongrLeft (fun _ : {e : LowerIdx n // ¬ P e} => ℚ_[p]) swapIdx.symm) := by
        funext z e
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [heq_f]
      exact h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    conv_rhs => rw [← hmp_sw.map_eq]
    rw [lintegral_map hm_rest hmp_sw.measurable]
  have hae_ne0 : ∀ᵐ t ∂μp p, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hcongr_t :
      (∫⁻ t : ℚ_[p], ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
        ENNReal.ofReal (f (tGL j i hji_ne t * lowerRest z * adjSwapGL i hi)) ∂(Measure.pi fun _ => μp p) ∂μp p) =
      ∫⁻ t : ℚ_[p], ENNReal.ofReal (‖t‖ ^ (-2 : ℤ)) *
        (∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
          ENNReal.ofReal (f (tGL j i hji_ne t⁻¹ * lowerRest z)) ∂(Measure.pi fun _ => μp p)) ∂μp p := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne0] with t ht
    exact hinner_eq t ht
  rw [hcongr_t]
  have hmeas_inner : Measurable fun t : ℚ_[p] =>
      ∫⁻ z : {e : LowerIdx n // ¬ P e} → ℚ_[p],
        ENNReal.ofReal (f (tGL j i hji_ne t * lowerRest z)) ∂(Measure.pi fun _ => μp p) := by
    have hjoint : Measurable fun tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) =>
        ENNReal.ofReal (f (tGL j i hji_ne tz.1 * lowerRest tz.2)) := by
      have h1 : ∀ tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]),
          tGL j i hji_ne tz.1 * lowerRest tz.2 = lowerGL (mkLower tz.1 (shearZ tz.1 tz.2)) :=
        fun tz => hmul_decomp tz.1 tz.2
      simp_rw [h1]
      have hsh_joint : Measurable fun tz : ℚ_[p] × ({e : LowerIdx n // ¬ P e} → ℚ_[p]) =>
          shearZ tz.1 tz.2 := by
        refine measurable_pi_iff.mpr fun e => ?_
        by_cases hQ : e.val.1.1 = j ∧ e.val.1.2 < i
        · simp only [shearZ, hQ]
          exact ((measurable_pi_apply e).comp measurable_snd).add
            (measurable_fst.mul ((measurable_pi_apply _).comp measurable_snd))
        · simp only [shearZ, hQ, ↓reduceDIte]
          exact (measurable_pi_apply e).comp measurable_snd
      exact (ENNReal.continuous_ofReal.comp (hf.comp lowerGL_continuous)).measurable.comp
        (hmk_meas.comp (measurable_fst.prodMk hsh_joint))
    exact hjoint.lintegral_prod_right'
  exact lintegral_inv_padic hmeas_inner

theorem pGL_mul_tGL_mul_pGL {m : ℕ} (σ : Equiv.Perm (Fin m)) {r c : Fin m} (hrc : r ≠ c)
    (t : ℚ_[p]) :
    pGL σ * tGL r c hrc t * (pGL σ)⁻¹ =
      tGL (σ r) (σ c) (fun h => hrc (σ.injective h)) t := by
  apply Units.ext
  ext a b
  rw [Units.val_mul, pGL_inv, mul_pGL_apply, Units.val_mul, pGL_mul_apply]
  change transvection r c t (σ⁻¹ a) (σ⁻¹ b) = transvection (σ r) (σ c) t a b
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, of_apply,
    Equiv.Perm.inv_def]
  have h1 : σ.symm a = σ.symm b ↔ a = b := σ.symm.injective.eq_iff
  have h2 : (r = σ.symm a ∧ c = σ.symm b) ↔ (σ r = a ∧ σ c = b) := by
    constructor
    · rintro ⟨hr, hc⟩
      exact ⟨by rw [hr, Equiv.apply_symm_apply], by rw [hc, Equiv.apply_symm_apply]⟩
    · rintro ⟨hr, hc⟩
      exact ⟨by rw [← hr, Equiv.symm_apply_apply], by rw [← hc, Equiv.symm_apply_apply]⟩
  have h2' : (σ.symm a = r ∧ σ.symm b = c) ↔ (a = σ r ∧ b = σ c) := by
    simpa only [eq_comm] using h2
  simp [h1, h2]

theorem colU_eq_prod_tGL {m : ℕ} (y : Fin m → ℚ_[p]) :
    colU (p := p) y =
      ((List.finRange m).map fun i =>
        tGL i.castSucc (Fin.last m) (Fin.castSucc_ne_last i) (y i)).prod := by
  have hlist : ∀ l : List (Fin m), l.Nodup →
      (((l.map fun i => tGL i.castSucc (Fin.last m) (Fin.castSucc_ne_last i) (y i)).prod :
        G p (m + 1)) : Mat p (m + 1)) =
      Local.colM (fun i : Fin m => if i ∈ l then y i else 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, Units.val_one]
      ext a b
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp [Local.colM, Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
          (Fin.castSucc_ne_last _).symm]
    | cons a l ih =>
      intro hnd
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih hl]
      change transvection a.castSucc (Fin.last m) (y a) *
          Local.colM (fun i => if i ∈ l then y i else 0) = _
      have htr : transvection a.castSucc (Fin.last m) (y a) =
          Local.colM (fun i : Fin m => if i = a then y a else 0) := by
        ext r c
        simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, of_apply]
        induction r using Fin.lastCases <;> induction c using Fin.lastCases <;>
          simp [Local.colM, Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
            (Fin.castSucc_ne_last _).symm, eq_comm]
      rw [htr, Local.colM, Local.colM, Local.colM, Local.blk_mul]
      simp only [mul_one, add_zero, zero_add, one_mulVec,
        vecMulVec_zero, zero_dotProduct, zero_vecMul, smul_zero]
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia]
  apply Units.ext
  rw [coe_colU, hlist (List.finRange m) (List.nodup_finRange m)]
  congr 1
  funext i
  simp [List.mem_finRange]

theorem lowGL_one_eq_prod_tGL {m : ℕ} (c : Fin m → ℚ_[p]) :
    lowGL (p := p) c 1 one_ne_zero =
      ((List.finRange m).map fun j =>
        tGL (Fin.last m) j.castSucc (Fin.castSucc_ne_last j).symm (c j)).prod := by
  have hlist : ∀ l : List (Fin m), l.Nodup →
      (((l.map fun j => tGL (Fin.last m) j.castSucc (Fin.castSucc_ne_last j).symm (c j)).prod :
        G p (m + 1)) : Mat p (m + 1)) =
      Local.blk 1 0 (fun j : Fin m => if j ∈ l then c j else 0) 1 := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, Units.val_one]
      ext a b
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp [Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
          (Fin.castSucc_ne_last _).symm]
    | cons a l ih =>
      intro hnd
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih hl]
      change transvection (Fin.last m) a.castSucc (c a) *
          Local.blk 1 0 (fun j => if j ∈ l then c j else 0) 1 = _
      have htr : transvection (Fin.last m) a.castSucc (c a) =
          Local.blk 1 0 (fun j : Fin m => if j = a then c a else 0) 1 := by
        ext r s
        simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, of_apply]
        induction r using Fin.lastCases <;> induction s using Fin.lastCases <;>
          simp [Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last,
            (Fin.castSucc_ne_last _).symm, eq_comm]
      rw [htr, Local.blk_mul]
      simp only [mul_one, add_zero, zero_add, vecMul_one,
        zero_vecMulVec, dotProduct_zero, mulVec_zero, one_smul]
      congr 1
      funext j
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  apply Units.ext
  change Local.blk 1 0 c 1 = _
  rw [hlist (List.finRange m) (List.nodup_finRange m)]
  congr 1
  funext j
  simp [List.mem_finRange]

theorem mem_closure_gen : ∀ (m : ℕ) (g : G p m),
    g ∈ Subgroup.closure
      ((N p m : Set (G p m)) ∪
        {d : G p m | ∀ i j : Fin m, i ≠ j → d.val i j = 0} ∪
        {s : G p m | ∃ (i : Fin m) (hi : i.val + 1 < m), s = adjSwapGL i hi}) := by
  intro m
  let genSet (k : ℕ) : Set (G p k) :=
    (N p k : Set (G p k)) ∪
      {d : G p k | ∀ i j : Fin k, i ≠ j → d.val i j = 0} ∪
      {s : G p k | ∃ (i : Fin k) (hi : i.val + 1 < k), s = adjSwapGL i hi}
  have hperm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), pGL (p := p) σ ∈ Subgroup.closure (genSet k) := by
    intro k σ
    have hadj : ∀ (i : Fin k) (hi : i.val + 1 < k),
        pGL (p := p) (Equiv.swap i ⟨i.val + 1, hi⟩) ∈ Subgroup.closure (genSet k) := fun i hi =>
      Subgroup.subset_closure (Or.inr ⟨i, hi, rfl⟩)
    have hswap_lt : ∀ d : ℕ, ∀ (a b : Fin k), a < b → b.val - a.val = d →
        pGL (p := p) (Equiv.swap a b) ∈ Subgroup.closure (genSet k) := by
      intro d
      induction d with
      | zero => intro a b hab hd; have := Fin.lt_def.mp hab; omega
      | succ d ih =>
        intro a b hab hd
        rcases eq_or_ne d 0 with rfl | hd0
        · have hab' : a.val < b.val := Fin.lt_def.mp hab
          have hb_lt : b.val < k := b.isLt
          have hi_a : a.val + 1 < k := by omega
          have hb : b = ⟨a.val + 1, hi_a⟩ := Fin.ext (by dsimp; omega)
          rw [hb]
          exact hadj a hi_a
        · have hab' : a.val < b.val := Fin.lt_def.mp hab
          have hb_lt : b.val < k := b.isLt
          let c : Fin k := ⟨b.val - 1, by omega⟩
          have hac : a < c := Fin.lt_def.mpr (by dsimp [c]; omega)
          have hcb : b = ⟨c.val + 1, by dsimp [c]; omega⟩ := Fin.ext (by dsimp [c]; omega)
          have hsw_eq : Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
            ext x
            have hne1 : a ≠ c := hac.ne
            have hne2 : a ≠ b := hab.ne
            have hne3 : c ≠ b := fun h => by
              have h2 := congrArg Fin.val h; dsimp [c] at h2; omega
            by_cases hxa : x = a
            · subst hxa
              simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            · by_cases hxb : x = b
              · subst hxb
                simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              · by_cases hxc : x = c
                · subst hxc
                  simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1.symm hne3,
                    Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm]
                · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hxc hxb,
                    Equiv.swap_apply_of_ne_of_ne hxa hxc]
          have hmul_pGL : ∀ τ₁ τ₂ : Equiv.Perm (Fin k),
              pGL (p := p) (τ₁ * τ₂) = pGL τ₁ * pGL τ₂ := fun τ₁ τ₂ =>
            map_mul (permMatrixHom (n := Fin k) (R := ℚ_[p])).toHomUnits τ₁ τ₂
          rw [hsw_eq, hmul_pGL, hmul_pGL]
          have h1 : pGL (p := p) (Equiv.swap c b) ∈ Subgroup.closure (genSet k) := by
            rw [hcb]; exact hadj c (by dsimp [c]; omega)
          have h2 : pGL (p := p) (Equiv.swap a c) ∈ Subgroup.closure (genSet k) :=
            ih a c hac (by dsimp [c]; omega)
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1
    have hswap : ∀ a b : Fin k, pGL (p := p) (Equiv.swap a b) ∈ Subgroup.closure (genSet k) := by
      intro a b
      rcases lt_trichotomy a b with h | rfl | h
      · exact hswap_lt (b.val - a.val) a b h rfl
      · rw [Equiv.swap_self]
        change (permMatrixHom (n := Fin k) (R := ℚ_[p])).toHomUnits 1 ∈ _
        rw [map_one]
        exact Subgroup.one_mem _
      · rw [Equiv.swap_comm]
        exact hswap_lt (a.val - b.val) b a h rfl
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · change (permMatrixHom (n := Fin k) (R := ℚ_[p])).toHomUnits 1 ∈ _
      rw [map_one]
      exact Subgroup.one_mem _
    · intro τ a b _ hτ
      have hmul : pGL (p := p) (Equiv.swap a b * τ) = pGL (Equiv.swap a b) * pGL τ :=
        map_mul (permMatrixHom (n := Fin k) (R := ℚ_[p])).toHomUnits _ _
      rw [hmul]
      exact Subgroup.mul_mem _ (hswap a b) hτ
  have htGL : ∀ (k : ℕ) (r c : Fin k) (hrc : r ≠ c) (t : ℚ_[p]),
      tGL (p := p) r c hrc t ∈ Subgroup.closure (genSet k) := by
    intro k r c hrc t
    rcases lt_or_gt_of_ne hrc with hlt | hgt
    · have heq := pGL_mul_tGL_mul_pGL (p := p) (Equiv.swap r c) hrc.symm t
      have heq' : pGL (p := p) (Equiv.swap r c) * tGL c r hrc.symm t * (pGL (Equiv.swap r c))⁻¹ =
          tGL r c hrc t := by
        refine heq.trans ?_
        apply Units.ext
        simp only [tGL, Equiv.swap_apply_right, Equiv.swap_apply_left]
      rw [← heq']
      have hN : tGL (p := p) c r hrc.symm t ∈ Subgroup.closure (genSet k) := by
        refine Subgroup.subset_closure (Or.inl (Or.inl ?_))
        change tGL (p := p) c r hrc.symm t ∈ N p k
        rw [mem_N]
        refine ⟨fun {a b} hab => ?_, fun a => ?_⟩
        · change transvection c r t a b = 0
          have h1 : a ≠ b := hab.ne
          have h2 : ¬ (c = a ∧ r = b) := by
            rintro ⟨rfl, rfl⟩
            exact lt_asymm hlt hab
          simp [transvection, Matrix.single, h1, h2]
        · change transvection c r t a a = 1
          have h2 : ¬ (c = a ∧ r = a) := fun h => hrc (h.2.trans h.1.symm)
          simp [transvection, Matrix.single, h2]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hperm k _) hN)
        (Subgroup.inv_mem _ (hperm k _))
    · refine Subgroup.subset_closure (Or.inl (Or.inl ?_))
      change tGL (p := p) r c hrc t ∈ N p k
      rw [mem_N]
      refine ⟨fun {a b} hab => ?_, fun a => ?_⟩
      · change transvection r c t a b = 0
        have h1 : a ≠ b := hab.ne
        have h2 : ¬ (r = a ∧ c = b) := by
          rintro ⟨rfl, rfl⟩
          exact lt_asymm hgt hab
        simp [transvection, Matrix.single, h1, h2]
      · change transvection r c t a a = 1
        have h2 : ¬ (r = a ∧ c = a) := fun h => hrc (h.1.trans h.2.symm)
        simp [transvection, Matrix.single, h2]
  have hemb_mem : ∀ (k : ℕ) (A : G p k),
      A ∈ Subgroup.closure (genSet k) → emb A ∈ Subgroup.closure (genSet (k + 1)) := by
    intro k A hA
    let embHom : G p k →* G p (k + 1) :=
      { toFun := emb
        map_one' := Units.ext (by rw [coe_emb, Units.val_one, Units.val_one, embM, Local.blk_one])
        map_mul' := fun x y => Units.ext (by
          rw [Units.val_mul, coe_emb, coe_emb, coe_emb, Units.val_mul, embM, embM, embM, Local.blk_mul]
          simp) }
    change embHom A ∈ Subgroup.closure (genSet (k + 1))
    have hle : Subgroup.closure (genSet k) ≤ (Subgroup.closure (genSet (k + 1))).comap embHom := by
      rw [Subgroup.closure_le]
      rintro x ((hx | hx) | ⟨i, hi, rfl⟩)
      · change embHom x ∈ Subgroup.closure (genSet (k + 1))
        refine Subgroup.subset_closure (Or.inl (Or.inl ?_))
        change embHom x ∈ N p (k + 1)
        have hx' : x ∈ N p k := hx
        rw [mem_N] at hx' ⊢
        refine ⟨fun {a b} hab => ?_, fun a => ?_⟩
        · change embM x.val a b = 0
          induction a using Fin.lastCases with
          | last => exact absurd hab (not_lt.mpr (Fin.le_last b))
          | cast a => induction b using Fin.lastCases with
            | last => simp [embM]
            | cast b => simp [embM, hx'.1 (Fin.castSucc_lt_castSucc_iff.mp hab)]
        · change embM x.val a a = 1
          induction a using Fin.lastCases with
          | last => simp [embM]
          | cast a => simp [embM, hx'.2 a]
      · change embHom x ∈ Subgroup.closure (genSet (k + 1))
        refine Subgroup.subset_closure (Or.inl (Or.inr ?_))
        intro a b hab
        change embM x.val a b = 0
        induction a using Fin.lastCases with
        | last => induction b using Fin.lastCases with
          | last => exact absurd rfl hab
          | cast b => simp [embM]
        | cast a => induction b using Fin.lastCases with
          | last => simp [embM]
          | cast b => simp [embM, hx a b (fun h => hab (congrArg Fin.castSucc h))]
      · change embHom (adjSwapGL i hi) ∈ Subgroup.closure (genSet (k + 1))
        set j : Fin k := ⟨i.val + 1, hi⟩
        have hi' : i.castSucc.val + 1 < k + 1 := by simp only [Fin.val_castSucc]; omega
        have hsw_eq : adjSwap i.castSucc hi' = Equiv.swap i.castSucc j.castSucc := by
          unfold adjSwap
          congr 1
        have hsw_i : adjSwap i hi = Equiv.swap i j := rfl
        have heq : embHom (adjSwapGL i hi) = adjSwapGL i.castSucc hi' := by
          apply Units.ext
          ext a b
          change embM (pGL (adjSwap i hi)).val a b = (pGL (adjSwap i.castSucc hi')).val a b
          rw [coe_pGL, coe_pGL, hsw_eq, hsw_i]
          simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq, Equiv.swap_inv]
          induction a using Fin.lastCases with
          | last => induction b using Fin.lastCases with
            | last =>
              have h1 : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
              have h2 : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
              simp [embM, Equiv.swap_apply_of_ne_of_ne h1 h2]
            | cast b =>
              have h1 : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
              have h2 : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
              simp [embM, Equiv.swap_apply_of_ne_of_ne h1 h2, (Fin.castSucc_ne_last b).symm]
          | cast a => induction b using Fin.lastCases with
            | last =>
              have hne : Equiv.swap i.castSucc j.castSucc a.castSucc ≠ Fin.last k := by
                intro h
                have h' := congrArg (Equiv.swap i.castSucc j.castSucc) h
                rw [Equiv.swap_apply_self] at h'
                have h1 : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
                have h2 : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h'
                exact Fin.castSucc_ne_last a h'
              simp [embM, hne]
            | cast b =>
              have hiff : Equiv.swap i j a = b ↔
                  Equiv.swap i.castSucc j.castSucc a.castSucc = b.castSucc := by
                rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
                by_cases h1 : a = i
                · simp [h1]
                · by_cases h2 : a = j
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              simp [embM, hiff]
        rw [heq]
        exact Subgroup.subset_closure (Or.inr ⟨i.castSucc, hi', rfl⟩)
    exact hle hA
  induction m with
  | zero =>
    intro g
    have hg : g = 1 := Units.ext (by ext i; exact i.elim0)
    rw [hg]
    exact Subgroup.one_mem _
  | succ m ih =>
    intro g
    set Gmat : Mat p (m + 1) := g.val with hG
    obtain ⟨ij, -, hij⟩ := exists_max_image univ
      (fun ij : Fin (m + 1) × Fin (m + 1) => ‖Gmat ij.1 ij.2‖) univ_nonempty
    have hmax : ∀ i j, ‖Gmat i j‖ ≤ ‖Gmat ij.1 ij.2‖ := fun i j => hij (i, j) (mem_univ _)
    have hr0 : Gmat ij.1 ij.2 ≠ 0 := by
      intro h0
      apply det_ne_zero_GL g
      rw [← hG]
      refine det_eq_zero_of_row_eq_zero (Fin.last m) fun j => ?_
      have := hmax (Fin.last m) j
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    set σ := Equiv.swap ij.1 (Fin.last m)
    set τ := Equiv.swap ij.2 (Fin.last m)
    set H : G p (m + 1) := pGL σ * g * pGL τ with hHdef
    have hH : ∀ i j, H.val i j = Gmat (σ⁻¹ i) (τ j) := fun i j => by
      rw [hHdef, Units.val_mul, Units.val_mul, mul_pGL_apply, pGL_mul_apply]
    have hd : H.val (Fin.last m) (Fin.last m) = Gmat ij.1 ij.2 := by
      rw [hH]; simp [σ, τ, Equiv.swap_inv, Equiv.swap_apply_right]
    set A : Matrix (Fin m) (Fin m) ℚ_[p] := fun i j => H.val i.castSucc j.castSucc
    set b : Fin m → ℚ_[p] := fun i => H.val i.castSucc (Fin.last m)
    set c : Fin m → ℚ_[p] := fun j => H.val (Fin.last m) j.castSucc
    set d := Gmat ij.1 ij.2
    have hHblk : H.val = blk A b c d := by rw [← hd]; exact (blk_eta _).symm
    set U := colU (p := p) (-(d⁻¹ • b))
    set Lw := lowGL (p := p) (-(d⁻¹ • c)) 1 one_ne_zero
    set A' := A + vecMulVec (-(d⁻¹ • b)) c
    have hUHL : (U * H * Lw).val = blk A' 0 0 d := by
      rw [Units.val_mul, Units.val_mul, hHblk]
      exact pivot_step A b c d hr0
    set X : Mat p (m + 1) := ((U * H * Lw)⁻¹).val
    have hX : blk A' 0 0 d * X = 1 := by
      rw [← hUHL, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hA'X : A' * (Matrix.of fun (i j : Fin m) => X i.castSucc j.castSucc) = 1 := by
      ext i j
      have := congrFun (congrFun hX i.castSucc) j.castSucc
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at this
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using this
    set A'GL : G p m := ⟨A', _, hA'X, mul_eq_one_comm.mp hA'X⟩
    let Dd : G p (m + 1) :=
      { val := blk 1 0 0 d
        inv := blk 1 0 0 d⁻¹
        val_inv := by rw [Local.blk_mul, ← Local.blk_one]; simp [mul_inv_cancel₀ hr0]
        inv_val := by rw [Local.blk_mul, ← Local.blk_one]; simp [inv_mul_cancel₀ hr0] }
    have hDd_mem : Dd ∈ Subgroup.closure (genSet (m + 1)) := by
      refine Subgroup.subset_closure (Or.inl (Or.inr ?_))
      intro r s hrs
      change blk (1 : Matrix (Fin m) (Fin m) ℚ_[p]) 0 0 d r s = 0
      induction r using Fin.lastCases with
      | last => induction s using Fin.lastCases with
        | last => exact absurd rfl hrs
        | cast s => simp
      | cast r => induction s using Fin.lastCases with
        | last => simp
        | cast s => simp [Matrix.one_apply_ne (fun h => hrs (congrArg Fin.castSucc h))]
    have hUHL_eq : U * H * Lw = emb A'GL * Dd := by
      apply Units.ext
      rw [hUHL, Units.val_mul, coe_emb, embM]
      change Local.blk A' 0 0 d = Local.blk A' 0 0 1 * Local.blk 1 0 0 d
      rw [Local.blk_mul]
      simp
    have hU_mem : U ∈ Subgroup.closure (genSet (m + 1)) := by
      change colU (p := p) (-(d⁻¹ • b)) ∈ _
      rw [colU_eq_prod_tGL]
      refine Subgroup.list_prod_mem _ fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact htGL (m + 1) _ _ _ _
    have hLw_mem : Lw ∈ Subgroup.closure (genSet (m + 1)) := by
      change lowGL (p := p) (-(d⁻¹ • c)) 1 one_ne_zero ∈ _
      rw [lowGL_one_eq_prod_tGL]
      refine Subgroup.list_prod_mem _ fun x hx => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact htGL (m + 1) _ _ _ _
    have hg_eq : g = (pGL σ)⁻¹ * U⁻¹ * (emb A'GL * Dd) * Lw⁻¹ * (pGL τ)⁻¹ := by
      rw [← hUHL_eq, hHdef]; group
    rw [hg_eq]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hperm _ σ)) (Subgroup.inv_mem _ hU_mem))
      (Subgroup.mul_mem _ (hemb_mem m A'GL (ih A'GL)) hDd_mem))
      (Subgroup.inv_mem _ hLw_mem)) (Subgroup.inv_mem _ (hperm _ τ))

theorem intN_mul_right {f : G p n → ℝ} (hf : Continuous f)
    (hfb : ∀ b ∈ B p n, ∀ g, f (b * g) = modChar p n b * f g) (g : G p n) :
    intN (fun u => ENNReal.ofReal (f (u * g))) = intN (fun u => ENNReal.ofReal (f u)) := by
  let S : Subgroup (G p n) :=
    { carrier := {x | ∀ (f : G p n → ℝ), Continuous f →
        (∀ b ∈ B p n, ∀ y, f (b * y) = modChar p n b * f y) →
        intN (fun u => ENNReal.ofReal (f (u * x))) = intN (fun u => ENNReal.ofReal (f u))}
      one_mem' := fun f _ _ => by simp
      mul_mem' := fun {a b} ha hb f hf hfb => by
        have h1 := ha (fun y => f (y * b)) (by fun_prop) (fun c hc y => by
          rw [mul_assoc, hfb c hc])
        simpa only [mul_assoc] using h1.trans (hb f hf hfb)
      inv_mem' := fun {a} ha f hf hfb => by
        have h1 := ha (fun y => f (y * a⁻¹)) (by fun_prop) (fun c hc y => by
          rw [mul_assoc, hfb c hc])
        simpa only [mul_assoc, mul_inv_cancel, mul_one] using h1.symm }
  have hle : Subgroup.closure
      ((N p n : Set (G p n)) ∪
        {d : G p n | ∀ i j : Fin n, i ≠ j → d.val i j = 0} ∪
        {s : G p n | ∃ (i : Fin n) (hi : i.val + 1 < n), s = adjSwapGL i hi}) ≤ S := by
    rw [Subgroup.closure_le]
    rintro x ((hx | hx) | ⟨i, hi, rfl⟩)
    · exact fun f hf _ => intN_mul_N hf hx
    · exact fun f hf hfb => intN_mul_diag hf hfb hx
    · exact fun f hf hfb => intN_mul_swap hf hfb i hi
  exact hle (mem_closure_gen n g) f hf hfb

theorem bruhat_iwasawa_eq {f : G p n → ℝ} (hf : Continuous f) (hf0 : ∀ g, 0 ≤ f g)
    (hfb : ∀ b ∈ B p n, ∀ g, f (b * g) = modChar p n b * f g) :
    intN (fun u => ENNReal.ofReal (modChar p n (iw u).choose)) *
      ENNReal.ofReal (avg (fun k : K p n => (f k.val : ℂ))).re =
    intN (fun u => ENNReal.ofReal (f u)) := by
  borelize ↥(K p n)
  have havg_eq : ENNReal.ofReal (avg (fun k : K p n => (f k.val : ℂ))).re =
      ∫⁻ k : K p n, ENNReal.ofReal (f k.val) ∂prob (K p n) := by
    have hck : Continuous fun k : K p n => f k.val := hf.comp continuous_subtype_val
    have hintC : Integrable (fun k : K p n => (f k.val : ℂ)) (prob (K p n)) :=
      (Complex.continuous_ofReal.comp hck).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR : Integrable (fun k : K p n => f k.val) (prob (K p n)) :=
      hck.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre : (avg (fun k : K p n => (f k.val : ℂ))).re = ∫ k : K p n, f k.val ∂prob (K p n) := by
      change RCLike.re (∫ k : K p n, (f k.val : ℂ) ∂prob (K p n)) = _
      rw [← integral_re hintC]
      refine integral_congr_ae (Eventually.of_forall fun k => Complex.ofReal_re _)
    rw [hre, ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall fun k => hf0 k.val)]
  rw [havg_eq]
  have hjoint : Continuous fun p0 : (LowerIdx n → ℚ_[p]) × K p n =>
      ENNReal.ofReal (f (lowerGL p0.1 * p0.2.val)) :=
    ENNReal.continuous_ofReal.comp (hf.comp
      ((lowerGL_continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)))
  have hswap := lintegral_lintegral_swap (μ := μN p n) (ν := prob (K p n))
    (f := fun x (k : K p n) => ENNReal.ofReal (f (lowerGL x * k.val)))
    hjoint.measurable.aemeasurable
  have hconst_k : ∀ k : K p n,
      ∫⁻ x, ENNReal.ofReal (f (lowerGL x * k.val)) ∂μN p n =
        intN (fun u => ENNReal.ofReal (f u)) := fun k => intN_mul_right hf hfb k.val
  have hlhs_swap : (∫⁻ k : K p n, ∫⁻ x, ENNReal.ofReal (f (lowerGL x * k.val)) ∂μN p n ∂prob (K p n)) =
      intN (fun u => ENNReal.ofReal (f u)) := by
    simp_rw [hconst_k, lintegral_const, measure_univ, mul_one]
  have hinner_u : ∀ x : LowerIdx n → ℚ_[p],
      ∫⁻ k : K p n, ENNReal.ofReal (f (lowerGL x * k.val)) ∂prob (K p n) =
        ENNReal.ofReal (modChar p n (iw (lowerGL x)).choose) *
          ∫⁻ k : K p n, ENNReal.ofReal (f k.val) ∂prob (K p n) := by
    intro x
    generalize hb : (iw (lowerGL x)).choose = b
    have hspec := (iw (lowerGL x)).choose_spec
    rw [hb] at hspec
    obtain ⟨hbB, k0, hk0, heq⟩ := hspec
    have hfun : (fun k : K p n => ENNReal.ofReal (f (lowerGL x * k.val))) =
        fun k : K p n => ENNReal.ofReal (modChar p n b) *
          ENNReal.ofReal (f ((⟨k0, hk0⟩ * k).val)) := by
      funext k
      rw [heq, mul_assoc, hfb b hbB, ENNReal.ofReal_mul (modChar_pos b).le]
      rfl
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_mul_left_eq_self (fun k : K p n => ENNReal.ofReal (f k.val)) ⟨k0, hk0⟩
  rw [← hlhs_swap, ← hswap]
  simp_rw [hinner_u]
  have hmeas_mc : Measurable fun x : LowerIdx n → ℚ_[p] =>
      ENNReal.ofReal (modChar p n (iw (lowerGL x)).choose) := by
    have heq : (fun x : LowerIdx n → ℚ_[p] => ENNReal.ofReal (modChar p n (iw (lowerGL x)).choose)) =
        fun x => ENNReal.ofReal (realVec (twoRho n) (lowerGL x)) := by
      funext x; rw [realVec_twoRho]
    rw [heq]
    exact (ENNReal.continuous_ofReal.comp ((realVec_continuous (twoRho n)).comp lowerGL_continuous)).measurable
  rw [lintegral_mul_const _ hmeas_mc]
  rfl

theorem one_le_intN_modChar :
    (1 : ENNReal) ≤ intN (fun u => ENNReal.ofReal (modChar p n (iw u).choose)) := by
  let S : Set (LowerIdx n → ℚ_[p]) := Set.univ.pi fun _ => Metric.closedBall 0 1
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hS_meas : μN p n S = 1 := by
    unfold μN S
    rw [Measure.pi_pi]
    exact prod_eq_one fun _ _ => μp_closedBall_one
  have hsub : ∀ x ∈ S, ENNReal.ofReal (modChar p n (iw (lowerGL x)).choose) = 1 := by
    intro x hx
    have hK : lowerGL x ∈ K p n := by
      refine mem_K_of_det ?_ (by rw [lowerGL_val, lowerMat_det, norm_one])
      intro i j
      rw [lowerGL_val, lowerMat, of_apply]
      split_ifs with h1 h2
      · exact norm_one.le
      · have := hx ⟨(i, j), h2⟩ (Set.mem_univ _)
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      · simp
    have h1 : modChar p n (iw (lowerGL x)).choose = 1 := by
      rw [← realVec_twoRho, realVec_K _ hK]
    rw [h1, ENNReal.ofReal_one]
  calc (1 : ENNReal) = ∫⁻ _ in S, (1 : ENNReal) ∂μN p n := by rw [setLIntegral_one, hS_meas]
    _ = ∫⁻ x in S, ENNReal.ofReal (modChar p n (iw (lowerGL x)).choose) ∂μN p n :=
        (setLIntegral_congr_fun hSm hsub).symm
    _ ≤ intN (fun u => ENNReal.ofReal (modChar p n (iw u).choose)) := setLIntegral_le_lintegral _ _

theorem bruhat_iwasawa_le {f : G p n → ℝ} (hf : Continuous f) (hf0 : ∀ g, 0 ≤ f g)
    (hfb : ∀ b ∈ B p n, ∀ g, f (b * g) = modChar p n b * f g) :
    ENNReal.ofReal (avg (fun k : K p n => (f k.val : ℂ))).re ≤
      intN (fun u => ENNReal.ofReal (f u)) := by
  calc ENNReal.ofReal (avg (fun k : K p n => (f k.val : ℂ))).re
      = 1 * ENNReal.ofReal (avg (fun k : K p n => (f k.val : ℂ))).re := (one_mul _).symm
    _ ≤ intN (fun u => ENNReal.ofReal (modChar p n (iw u).choose)) *
        ENNReal.ofReal (avg (fun k : K p n => (f k.val : ℂ))).re := by
        gcongr; exact one_le_intN_modChar
    _ = intN (fun u => ENNReal.ofReal (f u)) := bruhat_iwasawa_eq hf hf0 hfb

def gkFactor (p : ℕ) [Fact p.Prime] (r : ℝ) : ENNReal :=
  ∫⁻ t : ℚ_[p], ENNReal.ofReal ((max 1 ‖t‖) ^ (-r)) ∂μp p

theorem gkFactor_lt_top {r : ℝ} (hr : 1 < r) : gkFactor p r < ⊤ :=
  lintegral_padic_max_rpow hr

def swapWeight (i j : Fin n) (lam : Fin n → ℝ) : Fin n → ℝ :=
  fun k => if k = i then lam j + 1 else if k = j then lam i - 1 else lam k

theorem tGL_mem_K {r c : Fin n} (hrc : r ≠ c) {t : ℚ_[p]} (ht : ‖t‖ ≤ 1) :
    tGL (p := p) r c hrc t ∈ K p n := by
  have hdet : (tGL (p := p) r c hrc t).val.det = 1 := by
    change (transvection r c t).det = 1
    exact det_transvection_of_ne r c hrc t
  refine mem_K_of_det (fun a b => ?_) (by rw [hdet, norm_one])
  change ‖transvection r c t a b‖ ≤ 1
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, of_apply]
  by_cases hab : a = b
  · subst hab
    have hnot : ¬ (r = a ∧ c = a) := fun h => hrc (h.1.trans h.2.symm)
    simp [hnot]
  · simp only [hab, ↓reduceIte, zero_add]
    split_ifs
    · exact ht
    · simp

theorem tGL_mem_B {r c : Fin n} (hlt : r < c) (t : ℚ_[p]) :
    tGL (p := p) r c hlt.ne t ∈ B p n := by
  intro a b hab
  change b < a at hab
  change transvection r c t a b = 0
  have h1 : a ≠ b := hab.ne'
  have h2 : ¬ (r = a ∧ c = b) := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hlt hab
  simp [transvection, Matrix.single, h1, h2]

theorem realVec_tGL_lower (lam : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 < n) (t : ℚ_[p]) :
    realVec (p := p) lam
      (tGL ⟨i.val + 1, hi⟩ i (fun h => by have := congrArg Fin.val h; dsimp at this; omega) t) =
      (max 1 ‖t‖) ^ (-(lam i - lam ⟨i.val + 1, hi⟩)) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
  have hji : j ≠ i := hij.symm
  by_cases ht1 : ‖t‖ ≤ 1
  · have hK : tGL (p := p) j i hji t ∈ K p n := tGL_mem_K hji ht1
    rw [realVec_K lam hK, max_eq_left ht1, Real.one_rpow]
  · have hgt : 1 < ‖t‖ := not_le.mp ht1
    have ht0 : t ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have htinv : ‖t⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hgt.le
    have hK2 : tGL (p := p) j i hji t⁻¹ * adjSwapGL i hi ∈ K p n :=
      (K p n).mul_mem (tGL_mem_K hji htinv) (pGL_mem_K _)
    have hdecomp : tGL (p := p) j i hji t =
        bSwapGL i hi ht0 * (tGL j i hji t⁻¹ * adjSwapGL i hi) := by
      have h1 := tGL_mul_adjSwap (p := p) i hi ht0
      calc tGL j i hji t = tGL j i hji t * adjSwapGL i hi * adjSwapGL i hi := by
              rw [mul_assoc, adjSwapGL_sq, mul_one]
        _ = bSwapGL i hi ht0 * tGL j i hji t⁻¹ * adjSwapGL i hi := by rw [h1]
        _ = bSwapGL i hi ht0 * (tGL j i hji t⁻¹ * adjSwapGL i hi) := by group
    rw [hdecomp, realVec_iw lam (bSwapGL_mem_B i hi ht0) hK2, max_eq_right hgt.le]
    unfold realChar
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
    have hrest : ∏ k ∈ (univ.erase i).erase j,
        (p : ℝ) ^ (-(lam k * (((bSwapGL i hi ht0).val k k).valuation : ℝ))) = 1 := by
      refine prod_eq_one fun k hk => ?_
      have hkj := (mem_erase.mp hk).1
      have hki := (mem_erase.mp (mem_erase.mp hk).2).1
      have hv : (bSwapGL i hi ht0).val k k = 1 := by simp [bSwapGL, bSwapMat, j, hki, hkj]
      rw [hv, Padic.valuation_one, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    rw [hrest, mul_one]
    have hvi : ((bSwapGL i hi ht0).val i i).valuation = -t.valuation := by
      have h1 : (bSwapGL i hi ht0).val i i = -t⁻¹ := by simp [bSwapGL, bSwapMat]
      rw [h1, padic_valuation_neg, Padic.valuation_inv]
    have hvj : ((bSwapGL i hi ht0).val j j).valuation = t.valuation := by
      have h1 : (bSwapGL i hi ht0).val j j = t := by simp [bSwapGL, bSwapMat, j, hij.symm]
      rw [h1]
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [hvi, hvj, ← Real.rpow_add hp, Padic.norm_eq_zpow_neg_valuation ht0,
      ← Real.rpow_intCast, ← Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring

theorem intertwine_simple (lam : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 < n) (g : G p n) :
    ∫⁻ t : ℚ_[p], ENNReal.ofReal (realVec (p := p) lam
      (tGL ⟨i.val + 1, hi⟩ i (fun h => by have := congrArg Fin.val h; dsimp at this; omega) t *
        adjSwapGL i hi * g)) ∂μp p =
    gkFactor p (lam i - lam ⟨i.val + 1, hi⟩) *
      ENNReal.ofReal (realVec (p := p) (swapWeight i ⟨i.val + 1, hi⟩ lam) g) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij_lt : i < j := Fin.lt_def.mpr (by dsimp [j]; omega)
  have hij : i ≠ j := hij_lt.ne
  have hji : j ≠ i := hij.symm
  obtain ⟨b, hb, k, hk, rfl⟩ := iw g
  have hbi : b.val i i ≠ 0 := diag_nz hb i
  have hbj : b.val j j ≠ 0 := diag_nz hb j
  let c : ℚ_[p] := (b.val i i)⁻¹ * b.val j j
  let u : ℚ_[p] := (b.val i i)⁻¹ * b.val i j
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hbi) hbj
  have hconj_tGL : ∀ s : ℚ_[p],
      adjSwapGL (p := p) i hi * tGL i j hij s = tGL j i hji s * adjSwapGL i hi := by
    intro s
    have h1 := pGL_mul_tGL_mul_pGL (p := p) (adjSwap i hi) hij s
    have h2 : (adjSwapGL (p := p) i hi)⁻¹ = adjSwapGL i hi := adjSwapGL_inv i hi
    have h3 : adjSwapGL (p := p) i hi * tGL i j hij s * adjSwapGL i hi = tGL j i hji s := by
      have h1' : adjSwapGL (p := p) i hi * tGL i j hij s * (adjSwapGL i hi)⁻¹ =
          tGL (adjSwap i hi i) (adjSwap i hi j) (fun h => hij ((adjSwap i hi).injective h)) s := h1
      rw [h2] at h1'
      refine h1'.trans ?_
      apply Units.ext
      change transvection (adjSwap i hi i) (adjSwap i hi j) s = transvection j i s
      have ha1 : adjSwap i hi i = j := Equiv.swap_apply_left i j
      have ha2 : adjSwap i hi j = i := Equiv.swap_apply_right i j
      rw [ha1, ha2]
    calc adjSwapGL i hi * tGL i j hij s
        = adjSwapGL i hi * tGL i j hij s * adjSwapGL i hi * adjSwapGL i hi := by
            rw [mul_assoc, adjSwapGL_sq, mul_one]
      _ = tGL j i hji s * adjSwapGL i hi := by rw [h3]
  have hpoint : ∀ t : ℚ_[p],
      realVec (p := p) lam (tGL j i hji t * adjSwapGL i hi * (b * k)) =
        (∏ r : Fin n, (p : ℝ) ^ (-(lam r * ((b.val (adjSwap i hi r) (adjSwap i hi r)).valuation : ℝ)))) *
          (max 1 ‖c * t + u‖) ^ (-(lam i - lam j)) := by
    intro t
    let t' : ℚ_[p] := c * t + u
    let X : G p n := tGL i j hij t * b * tGL i j hij (-t')
    have hXB : X ∈ B p n :=
      (B p n).mul_mem ((B p n).mul_mem (tGL_mem_B hij_lt t) hb) (tGL_mem_B hij_lt (-t'))
    have hXdiag : ∀ r : Fin n, X.val r r = b.val r r := by
      intro r
      have h1 : (tGL (p := p) i j hij t).val r r = 1 := by
        change transvection i j t r r = 1
        have hnot : ¬ (i = r ∧ j = r) := fun h => hij (h.1.trans h.2.symm)
        simp [transvection, Matrix.single, hnot]
      have h2 : (tGL (p := p) i j hij (-t')).val r r = 1 := by
        change transvection i j (-t') r r = 1
        have hnot : ¬ (i = r ∧ j = r) := fun h => hij (h.1.trans h.2.symm)
        simp [transvection, Matrix.single, hnot]
      change ((tGL i j hij t * b) * tGL i j hij (-t')).val r r = _
      rw [diag_basic ((B p n).mul_mem (tGL_mem_B hij_lt t) hb) (tGL_mem_B hij_lt (-t')),
        diag_basic (tGL_mem_B hij_lt t) hb, h1, h2, one_mul, mul_one]
    have hXij : X.val i j = 0 := by
      have hleft : ∀ d : Fin n, (tGL (p := p) i j hij t * b).val i d =
          b.val i d + t * b.val j d := by
        intro d
        rw [Units.val_mul, Matrix.mul_apply]
        change ∑ l : Fin n, transvection i j t i l * b.val l d = _
        rw [← add_sum_erase _ _ (mem_univ i),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hji, mem_univ j⟩)]
        have hrest : ∑ l ∈ (univ.erase i).erase j, transvection i j t i l * b.val l d = 0 := by
          refine sum_eq_zero fun l hl => ?_
          have hlj := (mem_erase.mp hl).1
          have hli := (mem_erase.mp (mem_erase.mp hl).2).1
          simp [transvection, Matrix.single, hli.symm, hlj.symm]
        rw [hrest, add_zero]
        have hii : transvection i j t i i = 1 := by simp [transvection, Matrix.single, hji]
        have hij' : transvection i j t i j = t := by simp [transvection, Matrix.single, hij]
        rw [hii, hij', one_mul]
      change ((tGL i j hij t * b) * tGL i j hij (-t')).val i j = 0
      rw [Units.val_mul, Matrix.mul_apply]
      change ∑ l : Fin n, (tGL i j hij t * b).val i l * transvection i j (-t') l j = 0
      rw [← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)]
      have hrest : ∑ l ∈ (univ.erase j).erase i,
          (tGL i j hij t * b).val i l * transvection i j (-t') l j = 0 := by
        refine sum_eq_zero fun l hl => ?_
        have hli := (mem_erase.mp hl).1
        have hlj := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [transvection, Matrix.single, hli.symm, hlj]
      rw [hrest, add_zero]
      have hjj : transvection i j (-t') j j = 1 := by simp [transvection, Matrix.single, hij]
      have hij' : transvection i j (-t') i j = -t' := by simp [transvection, Matrix.single, hij]
      rw [hjj, hij', mul_one, hleft j, hleft i, hb hij_lt, mul_zero, add_zero]
      dsimp only [t', c, u]
      have h1 : b.val i i * ((b.val i i)⁻¹ * b.val j j * t + (b.val i i)⁻¹ * b.val i j) =
          b.val j j * t + b.val i j := by
        simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hbi, one_mul]
      rw [mul_neg, h1]
      ring
    let Y : G p n := adjSwapGL i hi * X * adjSwapGL i hi
    have hYval : ∀ a d : Fin n, Y.val a d = X.val (adjSwap i hi a) (adjSwap i hi d) := by
      intro a d
      dsimp only [Y]
      rw [Units.val_mul, Units.val_mul, adjSwapGL, mul_pGL_apply, pGL_mul_apply]
      simp [adjSwap, Equiv.swap_inv]
    have hYB : Y ∈ B p n := by
      intro a d had
      change d < a at had
      rw [hYval]
      by_cases h1 : a = j ∧ d = i
      · rcases h1 with ⟨ha, hd⟩
        rw [ha, hd]
        have ha1 : adjSwap i hi j = i := Equiv.swap_apply_right i j
        have ha2 : adjSwap i hi i = j := Equiv.swap_apply_left i j
        rw [ha1, ha2]
        exact hXij
      · apply hXB
        change adjSwap i hi d < adjSwap i hi a
        have hlt := Fin.lt_def.mp had
        dsimp only [adjSwap]
        by_cases ha : a = i
        · have hd_lt : d.val < i.val := by rw [ha] at hlt; exact hlt
          have hdi : d ≠ i := by rw [ha] at had; exact had.ne
          have hdj : d ≠ j := fun h => by rw [h] at hd_lt; dsimp [j] at hd_lt; omega
          rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdi hdj]
          exact Fin.lt_def.mpr (by dsimp [j]; omega)
        · by_cases haj : a = j
          · have hdi : d ≠ i := fun h => h1 ⟨haj, h⟩
            have hd_lt : d.val < i.val := by
              rw [haj] at hlt; dsimp [j] at hlt
              have : d.val ≠ i.val := fun h => hdi (Fin.ext h)
              omega
            have hdj : d ≠ j := fun h => by rw [h] at hd_lt; dsimp [j] at hd_lt; omega
            rw [haj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdi hdj]
            exact Fin.lt_def.mpr hd_lt
          · rw [Equiv.swap_apply_of_ne_of_ne ha haj]
            by_cases hdi : d = i
            · rw [hdi, Equiv.swap_apply_left]
              have ha_gt : i.val + 1 < a.val := by
                rw [hdi] at hlt
                have : a.val ≠ i.val + 1 := fun h => haj (Fin.ext h)
                omega
              exact Fin.lt_def.mpr (by dsimp [j]; omega)
            · by_cases hdj : d = j
              · rw [hdj, Equiv.swap_apply_right]
                rw [hdj] at hlt; dsimp [j] at hlt
                exact Fin.lt_def.mpr (by omega)
              · rw [Equiv.swap_apply_of_ne_of_ne hdi hdj]; exact had
    have hmul_eq : tGL j i hji t * adjSwapGL i hi * (b * k) =
        Y * tGL j i hji t' * (adjSwapGL i hi * k) := by
      have hXeq : tGL i j hij t * b = X * tGL i j hij t' := by
        dsimp only [X]
        have hinv : tGL (p := p) i j hij (-t') * tGL i j hij t' = 1 := by
          have heq : tGL (p := p) i j hij (-t') = (tGL i j hij t')⁻¹ := Units.ext rfl
          rw [heq, inv_mul_cancel]
        rw [mul_assoc, hinv, mul_one]
      calc tGL j i hji t * adjSwapGL i hi * (b * k)
          = (adjSwapGL i hi * tGL i j hij t) * (b * k) := by rw [← hconj_tGL]
        _ = adjSwapGL i hi * (tGL i j hij t * b) * k := by group
        _ = adjSwapGL i hi * (X * tGL i j hij t') * k := by rw [hXeq]
        _ = (adjSwapGL i hi * X * adjSwapGL i hi) * (adjSwapGL i hi * tGL i j hij t') * k := by
            have : adjSwapGL (p := p) i hi * adjSwapGL i hi = 1 := adjSwapGL_sq i hi
            calc adjSwapGL i hi * (X * tGL i j hij t') * k
                = adjSwapGL i hi * X * (adjSwapGL i hi * adjSwapGL i hi) * tGL i j hij t' * k := by
                    rw [this, mul_one]; group
              _ = _ := by group
        _ = Y * (tGL j i hji t' * adjSwapGL i hi) * k := by rw [hconj_tGL]
        _ = Y * tGL j i hji t' * (adjSwapGL i hi * k) := by group
    have hK_ak : adjSwapGL (p := p) i hi * k ∈ K p n :=
      (K p n).mul_mem (show adjSwapGL i hi ∈ K p n from pGL_mem_K _) hk
    rw [hmul_eq, realVec_right lam _ hK_ak, realVec_left lam hYB, realVec_tGL_lower lam i hi t']
    congr 1
    unfold realChar
    refine prod_congr rfl fun r _ => ?_
    rw [hYval, hXdiag]
  change (∫⁻ t : ℚ_[p], ENNReal.ofReal (realVec (p := p) lam
      (tGL j i hji t * adjSwapGL i hi * (b * k))) ∂μp p) = _
  simp_rw [hpoint]
  set Pval : ℝ := ∏ r : Fin n,
    (p : ℝ) ^ (-(lam r * ((b.val (adjSwap i hi r) (adjSwap i hi r)).valuation : ℝ)))
  have hPpos : 0 < Pval := prod_pos fun r _ => Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hof : ∀ t : ℚ_[p],
      ENNReal.ofReal (Pval * (max 1 ‖c * t + u‖) ^ (-(lam i - lam j))) =
        ENNReal.ofReal Pval * ENNReal.ofReal ((max 1 ‖c * t + u‖) ^ (-(lam i - lam j))) := fun t =>
    ENNReal.ofReal_mul hPpos.le
  simp_rw [hof]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_f : Measurable fun x : ℚ_[p] => ENNReal.ofReal ((max 1 ‖x‖) ^ (-(lam i - lam j))) := by
    have hcont : Continuous fun x : ℚ_[p] => (max 1 ‖x‖) ^ (-(lam i - lam j)) :=
      (continuous_const.max continuous_norm).rpow_const fun x =>
        Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)).ne'
    exact (ENNReal.continuous_ofReal.comp hcont).measurable
  have hshift : (∫⁻ t : ℚ_[p], ENNReal.ofReal ((max 1 ‖c * t + u‖) ^ (-(lam i - lam j))) ∂μp p) =
      ENNReal.ofReal ‖c‖⁻¹ * gkFactor p (lam i - lam j) := by
    have h1 : ∀ t : ℚ_[p], c * t + u = c * (t + c⁻¹ * u) := fun t => by
      rw [mul_add, mul_inv_cancel_left₀ hc]
    simp_rw [h1]
    rw [lintegral_add_right_eq_self (fun t => ENNReal.ofReal ((max 1 ‖c * t‖) ^ (-(lam i - lam j))))
      (c⁻¹ * u)]
    exact lintegral_mul_padic hc hmeas_f
  rw [hshift, ← mul_assoc, mul_comm (ENNReal.ofReal Pval * ENNReal.ofReal ‖c‖⁻¹)]
  congr 1
  rw [← ENNReal.ofReal_mul hPpos.le, realVec_iw _ hb hk]
  congr 1
  have hcinv : ‖c‖⁻¹ = (p : ℝ) ^ ((b.val j j).valuation - (b.val i i).valuation) := by
    dsimp only [c]
    rw [norm_mul, norm_inv, mul_inv, inv_inv,
      Padic.norm_eq_zpow_neg_valuation hbi, Padic.norm_eq_zpow_neg_valuation hbj,
      ← _root_.zpow_neg, neg_neg, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    congr 1; ring
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  dsimp only [Pval]
  unfold realChar swapWeight
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  symm
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have hrest : ∏ k ∈ (univ.erase i).erase j,
      (p : ℝ) ^ (-((if k = i then lam j + 1 else if k = j then lam i - 1 else lam k) *
        ((b.val k k).valuation : ℝ))) =
    ∏ k ∈ (univ.erase i).erase j,
      (p : ℝ) ^ (-(lam k * ((b.val (adjSwap i hi k) (adjSwap i hi k)).valuation : ℝ))) := by
    refine prod_congr rfl fun k hk => ?_
    have hkj := (mem_erase.mp hk).1
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    have hkj' : k ≠ ⟨i.val + 1, hi⟩ := hkj
    simp [hki, hkj, adjSwap, Equiv.swap_apply_of_ne_of_ne hki hkj']
  rw [hrest]
  have h12 :
      (p : ℝ) ^ (-((lam j + 1) * ((b.val i i).valuation : ℝ))) *
        (p : ℝ) ^ (-((lam i - 1) * ((b.val j j).valuation : ℝ))) =
      (p : ℝ) ^ (-(lam i * ((b.val j j).valuation : ℝ))) *
        (p : ℝ) ^ (-(lam j * ((b.val i i).valuation : ℝ))) * ‖c‖⁻¹ := by
    rw [hcinv, ← Real.rpow_intCast, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  simp only [↓reduceIte, hji, j, adjSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  calc (p : ℝ) ^ (-((lam ⟨i.val + 1, hi⟩ + 1) * ((b.val i i).valuation : ℝ))) *
        ((p : ℝ) ^ (-((lam i - 1) * ((b.val ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩).valuation : ℝ))) *
          ∏ k ∈ (univ.erase i).erase ⟨i.val + 1, hi⟩,
            (p : ℝ) ^ (-(lam k * ((b.val (Equiv.swap i ⟨i.val + 1, hi⟩ k)
              (Equiv.swap i ⟨i.val + 1, hi⟩ k)).valuation : ℝ))))
      = ((p : ℝ) ^ (-((lam ⟨i.val + 1, hi⟩ + 1) * ((b.val i i).valuation : ℝ))) *
          (p : ℝ) ^ (-((lam i - 1) * ((b.val ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩).valuation : ℝ)))) *
          ∏ k ∈ (univ.erase i).erase ⟨i.val + 1, hi⟩,
            (p : ℝ) ^ (-(lam k * ((b.val (Equiv.swap i ⟨i.val + 1, hi⟩ k)
              (Equiv.swap i ⟨i.val + 1, hi⟩ k)).valuation : ℝ))) := by ring
    _ = ((p : ℝ) ^ (-(lam i * ((b.val ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩).valuation : ℝ))) *
          (p : ℝ) ^ (-(lam ⟨i.val + 1, hi⟩ * ((b.val i i).valuation : ℝ))) * ‖c‖⁻¹) *
          ∏ k ∈ (univ.erase i).erase ⟨i.val + 1, hi⟩,
            (p : ℝ) ^ (-(lam k * ((b.val (Equiv.swap i ⟨i.val + 1, hi⟩ k)
              (Equiv.swap i ⟨i.val + 1, hi⟩ k)).valuation : ℝ))) := by rw [h12]
    _ = _ := by ring

theorem emb_realVec {m : ℕ} (lam : Fin (m + 1) → ℝ) (g : G p m) :
    realVec (p := p) lam (emb g) = realVec (fun i : Fin m => lam i.castSucc) g := by
  obtain ⟨b, hb, k, hk, rfl⟩ := iw g
  have hmul : emb (b * k) = emb b * emb k := Units.ext (by
    rw [Units.val_mul, coe_emb, coe_emb, coe_emb, Units.val_mul, embM, embM, embM, Local.blk_mul]
    simp)
  have hb' : emb b ∈ B p (m + 1) := by
    intro a c hac
    change c < a at hac
    change embM b.val a c = 0
    induction a using Fin.lastCases with
    | last => induction c using Fin.lastCases with
      | last => exact absurd hac (lt_irrefl _)
      | cast c => simp [embM]
    | cast a => induction c using Fin.lastCases with
      | last => exact absurd hac (not_lt.mpr (Fin.le_last _))
      | cast c => simp [embM, hb (Fin.castSucc_lt_castSucc_iff.mp hac)]
  have hk' : emb k ∈ K p (m + 1) := by
    have hk_iff := mem_K_iff.mp hk
    refine mem_K_iff.mpr ⟨fun a c => ?_, fun a c => ?_⟩
    · change ‖embM k.val a c‖ ≤ 1
      induction a using Fin.lastCases with
      | last => induction c using Fin.lastCases <;> simp [embM]
      | cast a => induction c using Fin.lastCases with
        | last => simp [embM]
        | cast c => simpa [embM] using hk_iff.1 a c
    · have hinv : (emb k)⁻¹ = emb k⁻¹ := by
        apply inv_eq_of_mul_eq_one_right
        apply Units.ext
        rw [Units.val_mul, Units.val_one, coe_emb, coe_emb, embM, embM, Local.blk_mul, ← Local.blk_one]
        simp
      rw [hinv]
      change ‖embM (k⁻¹).val a c‖ ≤ 1
      induction a using Fin.lastCases with
      | last => induction c using Fin.lastCases <;> simp [embM]
      | cast a => induction c using Fin.lastCases with
        | last => simp [embM]
        | cast c => simpa [embM] using hk_iff.2 a c
  rw [hmul, realVec_iw lam hb' hk', realVec_iw _ hb hk]
  unfold realChar
  rw [Fin.prod_univ_castSucc]
  have hlast : (emb b).val (Fin.last m) (Fin.last m) = 1 := by simp [coe_emb, embM]
  rw [hlast, Padic.valuation_one, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
  refine prod_congr rfl fun i _ => ?_
  simp [coe_emb, embM]

theorem lintegral_pi_fin_succ {d : ℕ} {g : (Fin (d + 1) → ℚ_[p]) → ENNReal} (hg : Measurable g) :
    ∫⁻ t : Fin (d + 1) → ℚ_[p], g t ∂Measure.pi (fun _ => μp p) =
      ∫⁻ t0 : ℚ_[p], ∫⁻ t' : Fin d → ℚ_[p],
        g (Fin.cons t0 t') ∂Measure.pi (fun _ => μp p) ∂μp p := by
  let P : Fin (d + 1) → Prop := fun i => i = 0
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (d + 1) => ℚ_[p]) P
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (d + 1) => μp p) P
  let eUnit : ({i : Fin (d + 1) // P i} → ℚ_[p]) ≃ᵐ ℚ_[p] :=
    piSingletonEquiv (p := p) 0 P (fun _ => Iff.rfl)
  have hmp_unit := measurePreserving_piSingletonEquiv (p := p) 0 P (fun _ => Iff.rfl)
  let eIdx : {i : Fin (d + 1) // ¬ P i} ≃ Fin d :=
    { toFun := fun i => i.val.pred i.property
      invFun := fun j => ⟨j.succ, Fin.succ_ne_zero j⟩
      left_inv := fun i => Subtype.ext (Fin.succ_pred i.val i.property)
      right_inv := fun j => Fin.pred_succ j }
  let eTail : ({i : Fin (d + 1) // ¬ P i} → ℚ_[p]) ≃ᵐ (Fin d → ℚ_[p]) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℚ_[p]) eIdx
  have hmp_tail : MeasurePreserving eTail
      (Measure.pi fun _ : {i : Fin (d + 1) // ¬ P i} => μp p)
      (Measure.pi fun _ : Fin d => μp p) :=
    measurePreserving_piCongrLeft (fun _ : Fin d => μp p) eIdx
  have hcomp := (hmp_unit.prod hmp_tail).comp hmp
  let mkCons : ℚ_[p] × (Fin d → ℚ_[p]) → (Fin (d + 1) → ℚ_[p]) := fun q => Fin.cons q.1 q.2
  have hmk_eq : ∀ q : ℚ_[p] × (Fin d → ℚ_[p]),
      eSplit.symm (eUnit.symm q.1, eTail.symm q.2) = mkCons q := by
    rintro ⟨t0, t'⟩
    funext i
    rw [piSplit_symm_apply P (eUnit.symm t0) (eTail.symm t') i]
    induction i using Fin.cases with
    | zero =>
      rw [dite_eq_left (rfl : P 0)]
      exact piSingletonEquiv_symm_apply 0 P (fun _ => Iff.rfl) t0 _
    | succ j =>
      have hne : ¬ P j.succ := Fin.succ_ne_zero j
      rw [dite_eq_right hne]
      simp [mkCons, eTail, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eIdx]
  have hmk_meas : Measurable mkCons := by
    have h1 : mkCons = fun q => eSplit.symm (eUnit.symm q.1, eTail.symm q.2) :=
      funext fun q => (hmk_eq q).symm
    rw [h1]
    exact eSplit.symm.measurable.comp ((eUnit.symm.measurable.comp measurable_fst).prodMk
      (eTail.symm.measurable.comp measurable_snd))
  have hm_g : Measurable fun q : ℚ_[p] × (Fin d → ℚ_[p]) => g (mkCons q) := hg.comp hmk_meas
  have hlhs : ∫⁻ t : Fin (d + 1) → ℚ_[p], g t ∂Measure.pi (fun _ => μp p) =
      ∫⁻ q : ℚ_[p] × (Fin d → ℚ_[p]), g (mkCons q) ∂((μp p).prod (Measure.pi fun _ => μp p)) := by
    rw [← hcomp.map_eq, lintegral_map hm_g hcomp.measurable]
    refine lintegral_congr fun t => ?_
    change g t = g (mkCons (eUnit (eSplit t).1, eTail (eSplit t).2))
    rw [← hmk_eq, eUnit.symm_apply_apply, eTail.symm_apply_apply, Prod.mk.eta, eSplit.symm_apply_apply]
  rw [hlhs, lintegral_prod _ hm_g.aemeasurable]

def finCycle (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last m) Fin.castSucc
  left_inv x := by induction x using Fin.lastCases <;> simp
  right_inv x := by induction x using Fin.cases <;> simp

def finCycleTail (m : ℕ) : (d : ℕ) → d ≤ m → Equiv.Perm (Fin (m + 1))
  | 0, _ => 1
  | d + 1, hd =>
      adjSwap ⟨m - (d + 1), by omega⟩ (by dsimp; omega) * finCycleTail m d (by omega)

theorem finCycleTail_full (m : ℕ) : finCycleTail m m le_rfl = finCycle m := by
  have hval : ∀ (d : ℕ) (hd : d ≤ m) (x : Fin (m + 1)),
      (finCycleTail m d hd x).val =
        if x.val < m - d then x.val
        else if x.val = m then m - d
        else x.val + 1 := by
    intro d
    induction d with
    | zero =>
      intro _ x
      simp only [finCycleTail, Equiv.Perm.coe_one, id_eq, Nat.sub_zero]
      have hx : x.val ≤ m := Nat.lt_succ_iff.mp x.isLt
      split_ifs with h1 h2 <;> omega
    | succ d ih =>
      intro hd x
      simp only [finCycleTail, Equiv.Perm.coe_mul, Function.comp_apply]
      set y := finCycleTail m d (by omega) x
      have hy := ih (by omega) x
      dsimp only [adjSwap]
      set r : Fin (m + 1) := ⟨m - (d + 1), by omega⟩
      set r1 : Fin (m + 1) := ⟨r.val + 1, by dsimp [r]; omega⟩
      have hr : r.val = m - (d + 1) := rfl
      have hr1 : r1.val = m - d := by dsimp [r1, r]; omega
      by_cases h1 : x.val < m - (d + 1)
      · have h1' : x.val < m - d := by omega
        have hy_val : y.val = x.val := by rw [hy, ite_eq_left h1']
        have hnr : y ≠ r := fun h => by have := congrArg Fin.val h; omega
        have hnr1 : y ≠ r1 := fun h => by have := congrArg Fin.val h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hnr hnr1, hy_val, ite_eq_left h1]
      · by_cases h2 : x.val = m
        · have h1' : ¬ x.val < m - d := by omega
          have hy_val : y.val = m - d := by rw [hy, ite_eq_right h1', ite_eq_left h2]
          have hy_eq : y = r1 := Fin.ext (by omega)
          rw [hy_eq, Equiv.swap_apply_right, hr, ite_eq_right h1, ite_eq_left h2]
        · by_cases h3 : x.val = m - (d + 1)
          · have h1' : x.val < m - d := by omega
            have hy_val : y.val = x.val := by rw [hy, ite_eq_left h1']
            have hy_eq : y = r := Fin.ext (by omega)
            rw [hy_eq, Equiv.swap_apply_left, hr1, ite_eq_right h1, ite_eq_right h2]
            omega
          · have h1' : ¬ x.val < m - d := by omega
            have hy_val : y.val = x.val + 1 := by rw [hy, ite_eq_right h1', ite_eq_right h2]
            have hnr : y ≠ r := fun h => by have := congrArg Fin.val h; omega
            have hnr1 : y ≠ r1 := fun h => by have := congrArg Fin.val h; omega
            rw [Equiv.swap_apply_of_ne_of_ne hnr hnr1, hy_val, ite_eq_right h1, ite_eq_right h2]
  ext x
  rw [hval m le_rfl x, Nat.sub_self]
  induction x using Fin.lastCases with
  | last => simp [finCycle]
  | cast j =>
    have hj : j.val ≠ m := by omega
    simp [finCycle, hj]

def stepGL (m : ℕ) (k : Fin m) (t : ℚ_[p]) : G p (m + 1) :=
  tGL k.succ k.castSucc (fun h => by have := congrArg Fin.val h; simp at this) t *
    adjSwapGL k.castSucc (by simp)

def bubbleProd (m : ℕ) : (d : ℕ) → d ≤ m → (Fin d → ℚ_[p]) → G p (m + 1)
  | 0, _, _ => 1
  | d + 1, hd, t =>
      stepGL m ⟨m - (d + 1), by omega⟩ (t 0) * bubbleProd m d (by omega) (fun j => t j.succ)

def subColMat (m r : ℕ) (t : Fin m → ℚ_[p]) : Mat p (m + 1) :=
  Matrix.of fun a b =>
    if a = b then 1
    else if h : r < a.val ∧ b.val = r then t ⟨a.val - 1, by omega⟩
    else 0

theorem bubbleProd_eq_subColMat (m : ℕ) (t : Fin m → ℚ_[p]) :
    ∀ (d : ℕ) (hd : d ≤ m),
      (bubbleProd (p := p) m d hd (fun j => t ⟨m - d + j.val, by omega⟩)).val =
        subColMat m (m - d) t * (pGL (finCycleTail m d hd)).val := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [bubbleProd, finCycleTail, Units.val_one, Nat.sub_zero]
    have hp1 : (pGL (p := p) (1 : Equiv.Perm (Fin (m + 1)))).val = 1 := by
      have : pGL (p := p) (1 : Equiv.Perm (Fin (m + 1))) = 1 :=
        map_one (permMatrixHom (n := Fin (m + 1)) (R := ℚ_[p])).toHomUnits
      rw [this, Units.val_one]
    rw [hp1, mul_one]
    ext a b
    simp only [subColMat, of_apply, Matrix.one_apply]
    have hna : ¬ (m < a.val ∧ b.val = m) := fun h => by omega
    simp [hna]
  | succ d ih =>
    intro hd
    set k : Fin m := ⟨m - (d + 1), by omega⟩
    have hshift : (fun j : Fin d => t ⟨m - (d + 1) + j.succ.val, by omega⟩) =
        fun j : Fin d => t ⟨m - d + j.val, by omega⟩ := by
      funext j; congr 1; apply Fin.ext; simp; omega
    have h0 : (⟨m - (d + 1) + (0 : Fin (d + 1)).val, by omega⟩ : Fin m) = k :=
      Fin.ext (by simp [k])
    change (stepGL m k (t ⟨m - (d + 1) + (0 : Fin (d + 1)).val, by omega⟩) *
        bubbleProd m d (by omega) (fun j => t ⟨m - (d + 1) + j.succ.val, by omega⟩)).val = _
    rw [h0, hshift, Units.val_mul, ih (by omega)]
    have hmul_pGL : pGL (p := p) (finCycleTail m (d + 1) hd) =
        adjSwapGL k.castSucc (by simp) * pGL (finCycleTail m d (by omega)) := by
      have h1 : finCycleTail m (d + 1) hd =
          adjSwap k.castSucc (by simp) * finCycleTail m d (by omega) := rfl
      rw [h1]
      exact map_mul (permMatrixHom (n := Fin (m + 1)) (R := ℚ_[p])).toHomUnits _ _
    rw [hmul_pGL, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    dsimp only [stepGL]
    rw [Units.val_mul, Matrix.mul_assoc]
    have hconj : (adjSwapGL (p := p) k.castSucc (by simp)).val * subColMat m (m - d) t =
        Matrix.of (fun a b : Fin (m + 1) =>
          if a = b then 1
          else if h : k.val + 1 < a.val ∧ b.val = k.val then t ⟨a.val - 1, by omega⟩
          else 0) * (adjSwapGL (p := p) k.castSucc (by simp)).val := by
      have hsq := congrArg Units.val (adjSwapGL_sq (p := p) k.castSucc (by simp))
      rw [Units.val_mul, Units.val_one] at hsq
      have hmid : (adjSwapGL (p := p) k.castSucc (by simp)).val * subColMat m (m - d) t *
          (adjSwapGL (p := p) k.castSucc (by simp)).val =
        Matrix.of (fun a b : Fin (m + 1) =>
          if a = b then 1
          else if h : k.val + 1 < a.val ∧ b.val = k.val then t ⟨a.val - 1, by omega⟩
          else 0) := by
        ext a b
        rw [adjSwapGL, mul_pGL_apply, pGL_mul_apply]
        simp only [adjSwap, Equiv.swap_inv, subColMat, of_apply]
        set s := Equiv.swap k.castSucc (⟨k.castSucc.val + 1, by simp⟩ : Fin (m + 1))
        have hks : (⟨k.castSucc.val + 1, by simp⟩ : Fin (m + 1)).val = m - d := by
          dsimp [k]; omega
        have hkval : k.castSucc.val = m - (d + 1) := by dsimp [k]
        rcases eq_or_ne a b with rfl | hab
        · simp
        · have hsne : s a ≠ s b := fun h => hab (s.injective h)
          rw [ite_eq_right hsne, ite_eq_right hab]
          have hiff : (m - d < (s a).val ∧ (s b).val = m - d) ↔
              (k.val + 1 < a.val ∧ b.val = k.val) := by
            have h1 : m - d < (s a).val ↔ k.val + 1 < a.val := by
              have hne1 : a = k.castSucc → ¬ k.val + 1 < a.val := fun h => by rw [h]; simp
              have hne2 : a = ⟨k.castSucc.val + 1, by simp⟩ → ¬ k.val + 1 < a.val := fun h => by
                rw [h]; simp
              by_cases ha1 : a = k.castSucc
              · rw [ha1]; dsimp only [s]; rw [Equiv.swap_apply_left]; simp [k]; omega
              · by_cases ha2 : a = ⟨k.castSucc.val + 1, by simp⟩
                · rw [ha2]; dsimp only [s]; rw [Equiv.swap_apply_right]; simp [k]; omega
                · dsimp only [s]; rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]; dsimp [k]; omega
            have h2 : (s b).val = m - d ↔ b.val = k.val := by
              have hsb : s b = ⟨k.castSucc.val + 1, by simp⟩ ↔ b = k.castSucc := by
                constructor
                · intro h
                  have h' := congrArg s h
                  have h1 : s (s b) = b := Equiv.swap_apply_self _ _ _
                  have h2 : s ⟨k.castSucc.val + 1, by simp⟩ = k.castSucc :=
                    Equiv.swap_apply_right _ _
                  rwa [h1, h2] at h'
                · rintro rfl; exact Equiv.swap_apply_left _ _
              constructor
              · intro h
                have : s b = ⟨k.castSucc.val + 1, by simp⟩ := Fin.ext (by omega)
                have hb := hsb.mp this
                rw [hb]; rfl
              · intro h
                have hb : b = k.castSucc := Fin.ext h
                have := hsb.mpr hb
                rw [this]; exact hks
            exact and_congr h1 h2
          by_cases hcond : k.val + 1 < a.val ∧ b.val = k.val
          · rw [dite_eq_left (hiff.mpr hcond), dite_eq_left hcond]
            congr 1
            have ha1 : a ≠ k.castSucc := fun h => by rw [h] at hcond; simp at hcond
            have ha2 : a ≠ ⟨k.castSucc.val + 1, by simp⟩ := fun h => by
              rw [h] at hcond; simp at hcond
            have hsa : s a = a := Equiv.swap_apply_of_ne_of_ne ha1 ha2
            apply Fin.ext; dsimp; rw [hsa]
          · rw [dite_eq_right (mt hiff.mp hcond), dite_eq_right hcond]
      calc (adjSwapGL (p := p) k.castSucc (by simp)).val * subColMat m (m - d) t
          = (adjSwapGL (p := p) k.castSucc (by simp)).val * subColMat m (m - d) t *
              ((adjSwapGL (p := p) k.castSucc (by simp)).val *
                (adjSwapGL (p := p) k.castSucc (by simp)).val) := by rw [hsq, Matrix.mul_one]
        _ = ((adjSwapGL (p := p) k.castSucc (by simp)).val * subColMat m (m - d) t *
              (adjSwapGL (p := p) k.castSucc (by simp)).val) *
              (adjSwapGL (p := p) k.castSucc (by simp)).val := by rw [← Matrix.mul_assoc]
        _ = _ := by rw [hmid]
    rw [hconj, ← Matrix.mul_assoc]
    congr 1
    ext a b
    rw [Matrix.mul_apply]
    simp only [tGL, of_apply]
    change ∑ l : Fin (m + 1), transvection k.succ k.castSucc (t k) a l *
        (if l = b then (1 : ℚ_[p])
          else if h : k.val + 1 < l.val ∧ b.val = k.val then t ⟨l.val - 1, by omega⟩
          else 0) =
      subColMat m (m - (d + 1)) t a b
    have htrans_mul : ∀ M : Mat p (m + 1),
        (∑ l : Fin (m + 1), transvection k.succ k.castSucc (t k) a l * M l b) =
        M a b + if a = k.succ then t k * M k.castSucc b else 0 := by
      intro M
      have hne : k.succ ≠ k.castSucc := fun h => by have := congrArg Fin.val h; simp at this
      by_cases ha : a = k.succ
      · subst ha
        rw [ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ k.succ),
          ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ k.castSucc⟩)]
        have hrest : ∑ l ∈ (univ.erase k.succ).erase k.castSucc,
            transvection k.succ k.castSucc (t k) k.succ l * M l b = 0 := by
          refine sum_eq_zero fun l hl => ?_
          have hl1 := (mem_erase.mp hl).1
          have hl2 := (mem_erase.mp (mem_erase.mp hl).2).1
          simp [transvection, Matrix.single, hl1.symm, hl2.symm]
        rw [hrest, add_zero]
        have h1 : transvection k.succ k.castSucc (t k) k.succ k.succ = 1 := by
          simp [transvection, Matrix.single, hne.symm]
        have h2 : transvection k.succ k.castSucc (t k) k.succ k.castSucc = t k := by
          simp [transvection, Matrix.single, hne]
        rw [h1, h2, one_mul]
      · rw [ite_eq_right ha, add_zero, Fintype.sum_eq_single a]
        · have h1 : transvection k.succ k.castSucc (t k) a a = 1 := by
            simp [transvection, Matrix.single, Ne.symm ha]
          rw [h1, one_mul]
        · intro l hla
          have h1 : transvection k.succ k.castSucc (t k) a l = 0 := by
            simp [transvection, Matrix.single, Ne.symm ha, hla.symm]
          rw [h1, zero_mul]
    let M0 : Mat p (m + 1) := Matrix.of fun l b =>
      if l = b then (1 : ℚ_[p])
      else if h : k.val + 1 < l.val ∧ b.val = k.val then t ⟨l.val - 1, by omega⟩
      else 0
    change (∑ l : Fin (m + 1), transvection k.succ k.castSucc (t k) a l * M0 l b) = _
    rw [htrans_mul M0]
    simp only [M0, subColMat, of_apply]
    have hkd : m - (d + 1) = k.val := rfl
    rw [hkd]
    by_cases hab : a = b
    · subst hab
      have hne : k.castSucc ≠ k.succ := fun h0 => by have := congrArg Fin.val h0; simp at this
      by_cases ha : a = k.succ
      · simp [ha, hne]
      · simp [ha]
    · rw [ite_eq_right hab, ite_eq_right hab]
      by_cases ha : a = k.succ
      · subst ha
        rw [ite_eq_left rfl]
        have hnot1 : ¬ (k.val + 1 < k.succ.val ∧ b.val = k.val) := by simp
        rw [dite_eq_right hnot1, zero_add]
        by_cases hb : b = k.castSucc
        · subst hb
          have hcond : k.val < k.succ.val ∧ k.castSucc.val = k.val := by simp
          rw [ite_eq_left rfl, mul_one, dite_eq_left hcond]
          congr 1
        · have hnot2 : ¬ (k.val < k.succ.val ∧ b.val = k.val) := fun h =>
            hb (Fin.ext h.2)
          have hnot3 : ¬ (k.val + 1 < k.castSucc.val ∧ b.val = k.val) := by simp
          rw [ite_eq_right (Ne.symm hb), dite_eq_right hnot3, mul_zero, dite_eq_right hnot2]
      · rw [ite_eq_right ha, add_zero]
        have hiff : (k.val + 1 < a.val ∧ b.val = k.val) ↔ (k.val < a.val ∧ b.val = k.val) := by
          have hne : a.val ≠ k.val + 1 := fun h => ha (Fin.ext (by simpa using h))
          omega
        by_cases hcond : k.val < a.val ∧ b.val = k.val
        · rw [dite_eq_left (hiff.mpr hcond), dite_eq_left hcond]
        · rw [dite_eq_right (mt hiff.mp hcond), dite_eq_right hcond]

def embBot {m : ℕ} (g : G p m) : G p (m + 1) where
  val := Matrix.of fun a b =>
    Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun j => g.val i j) b) a
  inv := Matrix.of fun a b =>
    Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun j => (g⁻¹).val i j) b) a
  val_inv := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => simp [of_apply]
      | succ j => simp [of_apply, (Fin.succ_ne_zero j).symm]
    | succ i => induction b using Fin.cases with
      | zero => simp [of_apply]
      | succ j =>
        simp only [Fin.cases_succ, of_apply, Fin.succ_inj]
        have h := congrFun (congrFun g.val_inv i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
  inv_val := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => simp [of_apply]
      | succ j => simp [of_apply, (Fin.succ_ne_zero j).symm]
    | succ i => induction b using Fin.cases with
      | zero => simp [of_apply]
      | succ j =>
        simp only [Fin.cases_succ, of_apply, Fin.succ_inj]
        have h := congrFun (congrFun g.inv_val i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem pGL_finCycle_mul_emb {m : ℕ} (g : G p m) :
    pGL (finCycle m) * emb g = embBot g * pGL (finCycle m) := by
  have hconj : pGL (finCycle m) * emb g * (pGL (finCycle m))⁻¹ = embBot g := by
    apply Units.ext
    ext a b
    rw [Units.val_mul, pGL_inv, mul_pGL_apply, Units.val_mul, pGL_mul_apply, coe_emb]
    have hinv : ∀ x : Fin (m + 1), (finCycle m)⁻¹ x = Fin.cases (Fin.last m) Fin.castSucc x :=
      fun _ => rfl
    rw [hinv a, hinv b]
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => simp [embM, embBot]
      | succ j => simp [embM, embBot]
    | succ i => induction b using Fin.cases with
      | zero => simp [embM, embBot]
      | succ j => simp [embM, embBot]
  calc pGL (finCycle m) * emb g
      = pGL (finCycle m) * emb g * (pGL (finCycle m))⁻¹ * pGL (finCycle m) := by group
    _ = embBot g * pGL (finCycle m) := by rw [hconj]

def joinCol {m : ℕ} (t : Fin m → ℚ_[p]) (y : LowerIdx m → ℚ_[p]) : LowerIdx (m + 1) → ℚ_[p] :=
  fun e =>
    if h : e.1.2 = 0 then t (e.1.1.pred (Fin.ne_of_gt (by rw [← h]; exact e.2)))
    else y ⟨(e.1.1.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.2)), e.1.2.pred h),
      Fin.lt_def.mpr (by
        have hlt := Fin.lt_def.mp e.2
        have h2 : e.1.2.val ≠ 0 := fun h0 => h (Fin.ext h0)
        simp only [Fin.val_pred]
        omega)⟩

theorem bubble_decomp {m : ℕ} (t : Fin m → ℚ_[p]) (y : LowerIdx m → ℚ_[p]) :
    bubbleProd (p := p) m m le_rfl t * emb (lowerGL y) =
      lowerGL (joinCol t y) * pGL (finCycle m) := by
  have ht_eq : (fun j : Fin m => t ⟨m - m + j.val, by omega⟩) = t := by
    funext j; congr 1; apply Fin.ext; simp
  have h1 := bubbleProd_eq_subColMat (p := p) m t m le_rfl
  rw [ht_eq, Nat.sub_self, finCycleTail_full] at h1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, h1, Matrix.mul_assoc, ← Units.val_mul,
    pGL_finCycle_mul_emb, Units.val_mul, ← Matrix.mul_assoc]
  congr 1
  ext a b
  rw [Matrix.mul_apply, lowerGL_val, lowerMat, of_apply]
  change ∑ l : Fin (m + 1), subColMat m 0 t a l * (embBot (lowerGL y)).val l b = _
  rw [Fin.sum_univ_succ]
  induction a using Fin.cases with
  | zero =>
    have hsum : ∑ i : Fin m, subColMat m 0 t 0 i.succ * (embBot (lowerGL y)).val i.succ b = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [subColMat, hne]
    rw [hsum, add_zero]
    have h00 : subColMat m 0 t 0 0 = 1 := by simp [subColMat]
    rw [h00, one_mul]
    induction b using Fin.cases with
    | zero => simp [embBot]
    | succ j =>
      have hne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      have hnot : ¬ j.succ < (0 : Fin (m + 1)) := not_lt.mpr (Fin.zero_le _)
      simp [embBot, hne, hnot]
  | succ i =>
    have hi0 : subColMat m 0 t i.succ 0 = t i := by
      have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp [subColMat, hne]
    have his : ∀ l : Fin m, subColMat m 0 t i.succ l.succ = if i = l then 1 else 0 := by
      intro l
      simp [subColMat, Fin.succ_inj]
    simp_rw [hi0, his]
    rw [Fintype.sum_eq_single i (fun l hl => by rw [ite_eq_right hl.symm, zero_mul]),
      ite_eq_left rfl, one_mul]
    induction b using Fin.cases with
    | zero =>
      have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
      have hlt : (0 : Fin (m + 1)) < i.succ := Fin.succ_pos i
      simp only [embBot, of_apply, Fin.cases_zero, Fin.cases_succ, mul_one, add_zero,
        hne, ↓reduceIte, hlt, ↓reduceDIte, joinCol, Fin.pred_succ]
    | succ j =>
      have h0j : (embBot (lowerGL y)).val 0 j.succ = 0 := by simp [embBot]
      have hij : (embBot (lowerGL y)).val i.succ j.succ = (lowerGL y).val i j := by simp [embBot]
      rw [h0j, hij, mul_zero, zero_add, lowerGL_val, lowerMat, of_apply]
      by_cases heq : i = j
      · subst heq; simp
      · have hne : i.succ ≠ j.succ := fun h => heq (Fin.succ_inj.mp h)
        rw [ite_eq_right heq, ite_eq_right hne]
        by_cases hlt : j < i
        · have hlt' : j.succ < i.succ := Fin.succ_lt_succ_iff.mpr hlt
          rw [dite_eq_left hlt, dite_eq_left hlt']
          simp only [joinCol, Fin.succ_ne_zero, ↓reduceDIte]
          rfl
        · have hlt' : ¬ j.succ < i.succ := fun h => hlt (Fin.succ_lt_succ_iff.mp h)
          rw [dite_eq_right hlt, dite_eq_right hlt']

def bubbleWeight (m : ℕ) : (d : ℕ) → d ≤ m → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)
  | 0, _, lam => lam
  | d + 1, hd, lam =>
      bubbleWeight m d (by omega)
        (swapWeight ⟨m - (d + 1), by omega⟩ ⟨m - d, by omega⟩ lam)

def bubbleFactor (p m : ℕ) [Fact p.Prime] : (d : ℕ) → d ≤ m → (Fin (m + 1) → ℝ) → ENNReal
  | 0, _, _ => 1
  | d + 1, hd, lam =>
      gkFactor p (lam ⟨m - (d + 1), by omega⟩ - lam ⟨m - d, by omega⟩) *
        bubbleFactor p m d (by omega)
          (swapWeight ⟨m - (d + 1), by omega⟩ ⟨m - d, by omega⟩ lam)

theorem bubbleProd_succ (m d : ℕ) (hd : d + 1 ≤ m) (t0 : ℚ_[p]) (t' : Fin d → ℚ_[p]) :
    bubbleProd (p := p) m (d + 1) hd (Fin.cons t0 t') =
      stepGL m ⟨m - (d + 1), by omega⟩ t0 * bubbleProd m d (by omega) t' := by
  simp [bubbleProd]

theorem bubble_intertwine (m : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ m) (lam : Fin (m + 1) → ℝ) (g : G p (m + 1)),
      ∫⁻ t : Fin d → ℚ_[p],
        ENNReal.ofReal (realVec (p := p) lam (bubbleProd m d hd t * g)) ∂Measure.pi (fun _ => μp p) =
      bubbleFactor p m d hd lam *
        ENNReal.ofReal (realVec (p := p) (bubbleWeight m d hd lam) g) := by
  intro d
  induction d with
  | zero =>
    intro _ lam g
    simp only [bubbleProd, bubbleFactor, bubbleWeight, one_mul]
    have hpi : (Set.univ : Set (Fin 0 → ℚ_[p])) = Set.univ.pi fun _ => Set.univ := by ext; simp
    have huniv : (Measure.pi fun _ : Fin 0 => μp p) Set.univ = 1 := by
      rw [hpi, Measure.pi_pi]
      exact prod_eq_one fun i _ => i.elim0
    rw [lintegral_const, huniv, mul_one]
  | succ d ih =>
    intro hd lam g
    set k : Fin m := ⟨m - (d + 1), by omega⟩
    have hbp_cont : ∀ (h : G p (m + 1)),
        Continuous fun t : Fin (d + 1) → ℚ_[p] => bubbleProd (p := p) m (d + 1) hd t * h := by
      have haux : ∀ (r : ℕ) (hr : r ≤ m),
          Continuous fun t : Fin r → ℚ_[p] => bubbleProd (p := p) m r hr t := by
        intro r
        induction r with
        | zero => intro _; exact continuous_const
        | succ r ihr =>
          intro hr
          have hstep_c : Continuous fun s : ℚ_[p] => stepGL (p := p) m ⟨m - (r + 1), by omega⟩ s := by
            unfold stepGL
            let rk : Fin m := ⟨m - (r + 1), by omega⟩
            have hrne : rk.succ ≠ rk.castSucc := fun h => by
              have := congrArg Fin.val h; simp at this
            have htGL_c : Continuous fun s : ℚ_[p] => tGL (p := p) rk.succ rk.castSucc hrne s := by
              rw [Units.isInducing_embedProduct.continuous_iff]
              have hc_mat : ∀ c : ℚ_[p], Continuous fun s : ℚ_[p] =>
                  transvection rk.succ rk.castSucc (c * s) := fun c => by
                refine continuous_matrix fun a b => ?_
                simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, of_apply]
                refine continuous_const.add ?_
                by_cases h : rk.succ = a ∧ rk.castSucc = b
                · simp only [h, and_self, ↓reduceIte]; exact continuous_const_mul c
                · simp only [h, ↓reduceIte]; exact continuous_const
              have hval_c : Continuous fun s : ℚ_[p] =>
                  (tGL (p := p) rk.succ rk.castSucc hrne s).val := by
                change Continuous fun s : ℚ_[p] => transvection rk.succ rk.castSucc s
                simpa using hc_mat 1
              have hinv_c : Continuous fun s : ℚ_[p] =>
                  ((tGL (p := p) rk.succ rk.castSucc hrne s)⁻¹).val := by
                have heq : (fun s : ℚ_[p] => ((tGL (p := p) rk.succ rk.castSucc hrne s)⁻¹).val) =
                    fun s => transvection rk.succ rk.castSucc ((-1 : ℚ_[p]) * s) := by
                  funext s; simp [tGL, Units.inv_mk]
                rw [heq]; exact hc_mat (-1)
              exact hval_c.prodMk (MulOpposite.continuous_op.comp hinv_c)
            exact htGL_c.mul continuous_const
          refine (hstep_c.comp (continuous_apply 0)).mul ?_
          exact (ihr (by omega)).comp (continuous_pi fun j => continuous_apply j.succ)
      intro h
      exact (haux (d + 1) hd).mul continuous_const
    have hmeas : Measurable fun t : Fin (d + 1) → ℚ_[p] =>
        ENNReal.ofReal (realVec (p := p) lam (bubbleProd m (d + 1) hd t * g)) :=
      (ENNReal.continuous_ofReal.comp ((realVec_continuous lam).comp (hbp_cont g))).measurable
    rw [lintegral_pi_fin_succ hmeas]
    have hcons : ∀ (t0 : ℚ_[p]) (t' : Fin d → ℚ_[p]),
        bubbleProd (p := p) m (d + 1) hd (Fin.cons t0 t') * g =
          stepGL m k t0 * (bubbleProd m d (by omega) t' * g) := fun t0 t' => by
      rw [bubbleProd_succ, mul_assoc]
    simp_rw [hcons]
    have hjoint_meas : Measurable fun q : ℚ_[p] × (Fin d → ℚ_[p]) =>
        ENNReal.ofReal (realVec (p := p) lam (stepGL m k q.1 * (bubbleProd m d (by omega) q.2 * g))) := by
      have h1 : (fun q : ℚ_[p] × (Fin d → ℚ_[p]) =>
          ENNReal.ofReal (realVec (p := p) lam (stepGL m k q.1 * (bubbleProd m d (by omega) q.2 * g)))) =
          fun q => ENNReal.ofReal (realVec (p := p) lam (bubbleProd m (d + 1) hd (Fin.cons q.1 q.2) * g)) := by
        funext q; rw [hcons]
      rw [h1]
      have hcons_c : Continuous fun q : ℚ_[p] × (Fin d → ℚ_[p]) =>
          Fin.cons (α := fun _ => ℚ_[p]) q.1 q.2 := by
        rw [continuous_pi_iff]
        intro j
        induction j using Fin.cases with
        | zero => exact continuous_fst
        | succ j => exact (continuous_apply j).comp continuous_snd
      exact (ENNReal.continuous_ofReal.comp ((realVec_continuous lam).comp ((hbp_cont g).comp hcons_c))).measurable
    rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
    have hinner : ∀ t' : Fin d → ℚ_[p],
        ∫⁻ t0 : ℚ_[p],
          ENNReal.ofReal (realVec (p := p) lam (stepGL m k t0 * (bubbleProd m d (by omega) t' * g))) ∂μp p =
        gkFactor p (lam ⟨m - (d + 1), by omega⟩ - lam ⟨m - d, by omega⟩) *
          ENNReal.ofReal (realVec (p := p)
            (swapWeight ⟨m - (d + 1), by omega⟩ ⟨m - d, by omega⟩ lam)
            (bubbleProd m d (by omega) t' * g)) := by
      intro t'
      have hint := intertwine_simple (p := p) lam k.castSucc (by simp) (bubbleProd m d (by omega) t' * g)
      have hcast_eq2 : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)) = k.castSucc := Fin.ext rfl
      have hcast_eq3 : (⟨m - d, by omega⟩ : Fin (m + 1)) = ⟨k.castSucc.val + 1, by simp⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hcast_eq2, hcast_eq3]
      have hstep_eq : ∀ t0 : ℚ_[p],
          stepGL (p := p) m k t0 =
            tGL ⟨k.castSucc.val + 1, by simp⟩ k.castSucc
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega) t0 *
              adjSwapGL k.castSucc (by simp) := fun t0 => by
        unfold stepGL
        congr 1
      simp_rw [hstep_eq]
      exact hint
    simp_rw [hinner]
    have hmeas_inner : Measurable fun t' : Fin d → ℚ_[p] =>
        ENNReal.ofReal (realVec (p := p)
          (swapWeight ⟨m - (d + 1), by omega⟩ ⟨m - d, by omega⟩ lam)
          (bubbleProd m d (by omega) t' * g)) := by
      have hc : Continuous fun t' : Fin d → ℚ_[p] =>
          bubbleProd (p := p) m d (by omega) t' * g := by
        have h1 : (fun t' : Fin d → ℚ_[p] => bubbleProd (p := p) m d (by omega) t' * g) =
            fun t' => (stepGL m k 0)⁻¹ * (bubbleProd m (d + 1) hd (Fin.cons 0 t') * g) := by
          funext t'; rw [hcons]; group
        rw [h1]
        have hcons0 : Continuous fun t' : Fin d → ℚ_[p] =>
            Fin.cons (α := fun _ => ℚ_[p]) (0 : ℚ_[p]) t' := by
          rw [continuous_pi_iff]
          intro j
          induction j using Fin.cases with
          | zero => simpa using continuous_const
          | succ j => simpa using continuous_apply j
        exact continuous_const.mul ((hbp_cont g).comp hcons0)
      exact (ENNReal.continuous_ofReal.comp ((realVec_continuous _).comp hc)).measurable
    rw [lintegral_const_mul _ hmeas_inner, ih (by omega), ← mul_assoc]
    rfl

theorem bubbleWeight_eval (m : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ m) (lam : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
      bubbleWeight m d hd lam i =
        if i.val < m - d then lam i
        else if h : i.val < m then lam ⟨i.val + 1, by omega⟩ + 1
        else lam ⟨m - d, by omega⟩ - (d : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro _ lam i
    simp only [bubbleWeight, Nat.sub_zero, Nat.cast_zero, sub_zero]
    have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    by_cases h1 : i.val < m
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, dite_eq_right h1]
      congr 1; apply Fin.ext; dsimp; omega
  | succ d ih =>
    intro hd lam i
    simp only [bubbleWeight]
    rw [ih (by omega)]
    set r : Fin (m + 1) := ⟨m - (d + 1), by omega⟩
    set r1 : Fin (m + 1) := ⟨m - d, by omega⟩
    have hne : r ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r, r1] at this; omega
    by_cases h1 : i.val < m - (d + 1)
    · have h1' : i.val < m - d := by omega
      have hnr : i ≠ r := fun h => by rw [h] at h1; dsimp [r] at h1; omega
      have hnr1 : i ≠ r1 := fun h => by rw [h] at h1; dsimp [r1] at h1; omega
      rw [ite_eq_left h1', ite_eq_left h1]
      simp [swapWeight, hnr, hnr1]
    · by_cases h2 : i.val < m
      · by_cases h3 : i.val = m - (d + 1)
        · have h1' : i.val < m - d := by omega
          have hir : i = r := Fin.ext h3
          rw [ite_eq_left h1', ite_eq_right h1, dite_eq_left h2]
          have hsw : swapWeight r r1 lam i = lam r1 + 1 := by rw [hir]; simp [swapWeight]
          rw [hsw]
          congr 2; apply Fin.ext; dsimp [r1]; omega
        · have h1' : ¬ i.val < m - d := by omega
          have hnr : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ r := fun h => by
            have := congrArg Fin.val h; dsimp [r] at this; omega
          have hnr1 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ r1 := fun h => by
            have := congrArg Fin.val h; dsimp [r1] at this; omega
          rw [ite_eq_right h1', dite_eq_left h2, ite_eq_right h1, dite_eq_left h2]
          simp [swapWeight, hnr, hnr1]
      · have h1' : ¬ i.val < m - d := by omega
        rw [ite_eq_right h1', dite_eq_right h2, ite_eq_right h1, dite_eq_right h2]
        have hsw : swapWeight r r1 lam r1 = lam r - 1 := by simp [swapWeight, hne.symm]
        change swapWeight r r1 lam r1 - (d : ℝ) = lam r - ((d + 1 : ℕ) : ℝ)
        rw [hsw, Nat.cast_add, Nat.cast_one]
        ring

theorem bubbleFactor_lt_top (m : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ m) (lam : Fin (m + 1) → ℝ),
      (∀ j : Fin (m + 1), m - d < j.val →
        (j.val : ℝ) - ((m - d : ℕ) : ℝ) < lam ⟨m - d, by omega⟩ - lam j) →
      bubbleFactor p m d hd lam < ⊤ := by
  intro d
  induction d with
  | zero =>
    intro _ _ _
    exact ENNReal.one_lt_top
  | succ d ih =>
    intro hd lam hcond
    simp only [bubbleFactor]
    have hgk : gkFactor p (lam ⟨m - (d + 1), by omega⟩ - lam ⟨m - d, by omega⟩) < ⊤ := by
      refine gkFactor_lt_top ?_
      have h1 := hcond ⟨m - d, by omega⟩ (by dsimp; omega)
      have hdiff : ((m - d : ℕ) : ℝ) - ((m - (d + 1) : ℕ) : ℝ) = 1 := by
        have : m - d = m - (d + 1) + 1 := by omega
        rw [this]; push_cast; ring
      dsimp at h1
      linarith
    refine ENNReal.mul_lt_top hgk (ih (by omega) _ fun j hj => ?_)
    set r : Fin (m + 1) := ⟨m - (d + 1), by omega⟩
    set r1 : Fin (m + 1) := ⟨m - d, by omega⟩
    have hne : r ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r, r1] at this; omega
    have hjnr : j ≠ r := fun h => by rw [h] at hj; dsimp [r] at hj; omega
    have hjnr1 : j ≠ r1 := fun h => by rw [h] at hj; dsimp [r1] at hj; omega
    have hsw1 : swapWeight r r1 lam r1 = lam r - 1 := by simp [swapWeight, hne.symm]
    have hswj : swapWeight r r1 lam j = lam j := by simp [swapWeight, hjnr, hjnr1]
    rw [hsw1, hswj]
    have h2 := hcond j (by omega)
    have hdiff : ((m - d : ℕ) : ℝ) = ((m - (d + 1) : ℕ) : ℝ) + 1 := by
      have : m - d = m - (d + 1) + 1 := by omega
      rw [this]; push_cast; ring
    linarith

theorem lintegral_lowerIdx_succ {m : ℕ} {g : (LowerIdx (m + 1) → ℚ_[p]) → ENNReal}
    (hg : Measurable g) :
    ∫⁻ x : LowerIdx (m + 1) → ℚ_[p], g x ∂μN p (m + 1) =
      ∫⁻ y : LowerIdx m → ℚ_[p], ∫⁻ t : Fin m → ℚ_[p],
        g (joinCol t y) ∂Measure.pi (fun _ => μp p) ∂μN p m := by
  let P : LowerIdx (m + 1) → Prop := fun e => e.1.2 = 0
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : LowerIdx (m + 1) => ℚ_[p]) P
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : LowerIdx (m + 1) => μp p) P
  let eCol : {e : LowerIdx (m + 1) // P e} ≃ Fin m :=
    { toFun := fun e => e.val.1.1.pred (Fin.ne_of_gt (by rw [← e.property]; exact e.val.2))
      invFun := fun i => ⟨⟨(i.succ, 0), Fin.succ_pos i⟩, rfl⟩
      left_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact Fin.succ_pred e.val.1.1 (Fin.ne_of_gt (by rw [← e.property]; exact e.val.2))
        · exact e.property.symm
      right_inv := fun i => Fin.pred_succ i }
  let eRest : {e : LowerIdx (m + 1) // ¬ P e} ≃ LowerIdx m :=
    { toFun := fun e =>
        ⟨(e.val.1.1.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.val.2)),
          e.val.1.2.pred e.property),
          Fin.lt_def.mpr (by
            have hlt := Fin.lt_def.mp e.val.2
            have h2 : e.val.1.2.val ≠ 0 := fun h0 => e.property (Fin.ext h0)
            simp only [Fin.val_pred]
            omega)⟩
      invFun := fun e =>
        ⟨⟨(e.1.1.succ, e.1.2.succ), Fin.succ_lt_succ_iff.mpr e.2⟩, Fin.succ_ne_zero _⟩
      left_inv := fun e => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact Fin.succ_pred e.val.1.1 (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.val.2))
        · exact Fin.succ_pred e.val.1.2 e.property
      right_inv := fun e => by
        apply Subtype.ext; apply Prod.ext <;> simp }
  let mCol := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℚ_[p]) eCol
  let mRest := MeasurableEquiv.piCongrLeft (fun _ : LowerIdx m => ℚ_[p]) eRest
  have hmp_col := measurePreserving_piCongrLeft (fun _ : Fin m => μp p) eCol
  have hmp_rest := measurePreserving_piCongrLeft (fun _ : LowerIdx m => μp p) eRest
  have hcomp : MeasurePreserving ((mCol.prodCongr mRest) ∘ eSplit)
      (μN p (m + 1)) ((Measure.pi fun _ : Fin m => μp p).prod (μN p m)) :=
    (hmp_col.prod hmp_rest).comp hmp
  have hjoin_eq : ∀ q : (Fin m → ℚ_[p]) × (LowerIdx m → ℚ_[p]),
      eSplit.symm (mCol.symm q.1, mRest.symm q.2) = joinCol q.1 q.2 := by
    rintro ⟨t, y⟩
    funext e
    rw [piSplit_symm_apply P (mCol.symm t) (mRest.symm y) e]
    unfold joinCol
    by_cases he : P e
    · rw [dite_eq_left he, dite_eq_left he]
      simp [mCol, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eCol]
    · rw [dite_eq_right he, dite_eq_right he]
      simp [mRest, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eRest]
  have hm_join : Measurable fun q : (Fin m → ℚ_[p]) × (LowerIdx m → ℚ_[p]) => joinCol q.1 q.2 := by
    have h1 : (fun q : (Fin m → ℚ_[p]) × (LowerIdx m → ℚ_[p]) => joinCol q.1 q.2) =
        fun q => eSplit.symm (mCol.symm q.1, mRest.symm q.2) := funext fun q => (hjoin_eq q).symm
    rw [h1]
    exact eSplit.symm.measurable.comp ((mCol.symm.measurable.comp measurable_fst).prodMk
      (mRest.symm.measurable.comp measurable_snd))
  have hm_g : Measurable fun q : (Fin m → ℚ_[p]) × (LowerIdx m → ℚ_[p]) =>
      g (joinCol q.1 q.2) := hg.comp hm_join
  have hlhs : ∫⁻ x : LowerIdx (m + 1) → ℚ_[p], g x ∂μN p (m + 1) =
      ∫⁻ q : (Fin m → ℚ_[p]) × (LowerIdx m → ℚ_[p]),
        g (joinCol q.1 q.2) ∂((Measure.pi fun _ : Fin m => μp p).prod (μN p m)) := by
    rw [← hcomp.map_eq, lintegral_map hm_g hcomp.measurable]
    refine lintegral_congr fun x => ?_
    change g x = g (joinCol (mCol (eSplit x).1) (mRest (eSplit x).2))
    rw [← hjoin_eq (mCol (eSplit x).1, mRest (eSplit x).2), mCol.symm_apply_apply,
      mRest.symm_apply_apply, Prod.mk.eta, eSplit.symm_apply_apply]
  rw [hlhs, lintegral_prod_symm _ hm_g.aemeasurable]

theorem gindikin_karpelevich_lt_top :
    ∀ (m : ℕ) (lam : Fin m → ℝ),
      (∀ a b : Fin m, a < b → (b.val : ℝ) - (a.val : ℝ) < lam a - lam b) →
      intN (p := p) (fun u => ENNReal.ofReal (realVec lam u)) < ⊤ := by
  intro m
  induction m with
  | zero =>
    intro lam _
    unfold intN
    have huniv : μN p 0 Set.univ = 1 := by
      unfold μN
      have hpi : (Set.univ : Set (LowerIdx 0 → ℚ_[p])) = Set.univ.pi fun _ => Set.univ := by ext; simp
      rw [hpi, Measure.pi_pi]
      refine prod_eq_one fun e _ => e.1.1.elim0
    have hconst : (fun x : LowerIdx 0 → ℚ_[p] => ENNReal.ofReal (realVec (p := p) lam (lowerGL x))) =
        fun _ => 1 := by
      funext x
      have h1 : lowerGL (p := p) x = 1 := Units.ext (by ext i; exact i.elim0)
      rw [h1, realVec_K lam (K p 0).one_mem, ENNReal.ofReal_one]
    rw [hconst, lintegral_const, huniv, mul_one]
    exact ENNReal.one_lt_top
  | succ m ih =>
    intro lam hcond
    unfold intN
    have hmeas : Measurable fun x : LowerIdx (m + 1) → ℚ_[p] =>
        ENNReal.ofReal (realVec (p := p) lam (lowerGL x)) :=
      (ENNReal.continuous_ofReal.comp ((realVec_continuous lam).comp lowerGL_continuous)).measurable
    rw [lintegral_lowerIdx_succ hmeas]
    have hstep : ∀ y : LowerIdx m → ℚ_[p],
        ∫⁻ t : Fin m → ℚ_[p],
          ENNReal.ofReal (realVec (p := p) lam (lowerGL (joinCol t y))) ∂Measure.pi (fun _ => μp p) =
        bubbleFactor p m m le_rfl lam *
          ENNReal.ofReal (realVec (p := p) (fun i : Fin m => lam i.succ + 1) (lowerGL y)) := by
      intro y
      have heq : ∀ t : Fin m → ℚ_[p],
          realVec (p := p) lam (lowerGL (joinCol t y)) =
            realVec lam (bubbleProd m m le_rfl t * emb (lowerGL y)) := by
        intro t
        rw [bubble_decomp, realVec_right lam _ (pGL_mem_K _)]
      simp_rw [heq]
      rw [bubble_intertwine m m le_rfl lam (emb (lowerGL y)), emb_realVec]
      congr 2
      have hw : (fun i : Fin m => bubbleWeight m m le_rfl lam i.castSucc) =
          fun i : Fin m => lam i.succ + 1 := by
        funext i
        rw [bubbleWeight_eval m m le_rfl lam i.castSucc]
        have h1 : ¬ i.castSucc.val < m - m := by omega
        have h2 : i.castSucc.val < m := i.isLt
        rw [ite_eq_right h1, dite_eq_left h2]
        congr 2
      rw [hw]
    simp_rw [hstep]
    have hbf : bubbleFactor p m m le_rfl lam < ⊤ := by
      refine bubbleFactor_lt_top m m le_rfl lam fun j hj => ?_
      have h0eq : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
      have h0lt : (0 : Fin (m + 1)) < j := Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)
      have hsub0 : ((m - m : ℕ) : ℝ) = 0 := by simp
      rw [h0eq, hsub0]
      simpa using hcond 0 j h0lt
    rw [lintegral_const_mul' _ _ hbf.ne]
    refine ENNReal.mul_lt_top hbf (ih (fun i : Fin m => lam i.succ + 1) fun a b hab => ?_)
    have h1 := hcond a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab)
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 ⊢
    linarith

def PhiPadic (p n : ℕ) [Fact p.Prime] (α : ℝ) (g : G p n) : ℝ :=
  (avg (fun k : K p n => ((realVec (p := p) (α • twoRho n) (k.val * g) : ℝ) : ℂ))).re

theorem PhiPadic_biInv (α : ℝ) {k₁ k₂ : G p n} (hk₁ : k₁ ∈ K p n) (hk₂ : k₂ ∈ K p n) (g : G p n) :
    PhiPadic p n α (k₁ * g * k₂) = PhiPadic p n α g := by
  unfold PhiPadic
  have hfun : (fun k : K p n => ((realVec (p := p) (α • twoRho n) (k.val * (k₁ * g * k₂)) : ℝ) : ℂ)) =
      fun k : K p n => ((realVec (p := p) (α • twoRho n) ((k * ⟨k₁, hk₁⟩).val * g) : ℝ) : ℂ) := by
    funext k
    have h1 : k.val * (k₁ * g * k₂) = (k.val * k₁ * g) * k₂ := by group
    rw [h1, realVec_right _ _ hk₂]
    rfl
  rw [hfun, avg_right ⟨k₁, hk₁⟩ (fun k : K p n => ((realVec (p := p) (α • twoRho n) (k.val * g) : ℝ) : ℂ))]

theorem PhiPadic_one_sub (α : ℝ) (g : G p n) :
    PhiPadic p n (1 - α) g = PhiPadic p n α g⁻¹ := by
  let F : G p n → ℂ := fun x =>
    ((realVec (p := p) ((1 - α) • twoRho n) x * realVec (p := p) (α • twoRho n) (x * g⁻¹) : ℝ) : ℂ)
  have hFc : Continuous F :=
    Complex.continuous_ofReal.comp ((realVec_continuous _).mul
      ((realVec_continuous _).comp (continuous_id.mul continuous_const)))
  have hFb : ∀ b ∈ B p n, ∀ x : G p n, F (b * x) = (modChar p n b : ℂ) * F x := by
    intro b hb x
    dsimp only [F]
    rw [mul_assoc, realVec_left _ hb, realVec_left _ hb, realChar_smul, realChar_smul,
      realChar_twoRho, ← Complex.ofReal_mul]
    congr 1
    have hmp : 0 < modChar p n b := modChar_pos b
    have hpow : (modChar p n b) ^ (1 - α) * (modChar p n b) ^ α = modChar p n b := by
      rw [← Real.rpow_add hmp, sub_add_cancel, Real.rpow_one]
    calc (modChar p n b) ^ (1 - α) * realVec ((1 - α) • twoRho n) x *
          ((modChar p n b) ^ α * realVec (α • twoRho n) (x * g⁻¹))
        = ((modChar p n b) ^ (1 - α) * (modChar p n b) ^ α) *
            (realVec ((1 - α) • twoRho n) x * realVec (α • twoRho n) (x * g⁻¹)) := by ring
      _ = modChar p n b * (realVec ((1 - α) • twoRho n) x * realVec (α • twoRho n) (x * g⁻¹)) := by
          rw [hpow]
  have havg := iwasawa_avg g F hFc hFb
  have hlhs : (fun k : K p n => F (k.val * g)) =
      fun k : K p n => ((realVec (p := p) ((1 - α) • twoRho n) (k.val * g) : ℝ) : ℂ) := by
    funext k
    dsimp only [F]
    rw [mul_assoc, mul_inv_cancel, mul_one, realVec_K _ k.property, mul_one]
  have hrhs : (fun k : K p n => F k.val) =
      fun k : K p n => ((realVec (p := p) (α • twoRho n) (k.val * g⁻¹) : ℝ) : ℂ) := by
    funext k
    dsimp only [F]
    rw [realVec_K _ k.property, one_mul]
  rw [hlhs, hrhs] at havg
  exact congrArg Complex.re havg

theorem pD_mem_B (μ : Fin n → ℤ) : pD (p := p) μ ∈ B p n := by
  intro a b hab
  change b < a at hab
  rw [coe_pD, Matrix.diagonal_apply_ne _ hab.ne']

theorem pD_conj_N (μ : Fin n → ℤ) {u : G p n} (hu : u ∈ N p n) :
    (pD (p := p) μ)⁻¹ * u * pD μ ∈ N p n := by
  have hu' := mem_N.mp hu
  have hinv : ((pD (p := p) μ)⁻¹).val = diagonal (fun i : Fin n => (p : ℚ_[p]) ^ (-μ i)) := by
    rw [Matrix.coe_units_inv]
    apply Matrix.inv_eq_right_inv
    rw [coe_pD, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← zpow_add₀ p_ne_zero', add_neg_cancel, zpow_zero]
  rw [mem_N]
  refine ⟨fun {a b} hab => ?_, fun a => ?_⟩
  · rw [Units.val_mul, Units.val_mul, hinv, coe_pD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [hu'.1 hab]
  · rw [Units.val_mul, Units.val_mul, hinv, coe_pD, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hu'.2 a, mul_one, ← zpow_add₀ p_ne_zero', neg_add_cancel, zpow_zero]

theorem PhiPadic_le_modChar {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Fin n → ℤ,
      PhiPadic p n α (pD μ) ≤ C * (modChar p n (pD μ)) ^ α := by
  let I : ENNReal := intN (p := p) (fun u => ENNReal.ofReal (realVec ((1 - α) • twoRho n) u))
  have hI_fin : I < ⊤ := by
    refine gindikin_karpelevich_lt_top n ((1 - α) • twoRho n) fun a b hab => ?_
    simp only [Pi.smul_apply, smul_eq_mul, twoRho]
    have hlt : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hab)
    have h2 : 1 < 2 * (1 - α) := by linarith
    have hsub : (1 - α) * ((n : ℝ) - 1 - 2 * (a.val : ℝ)) -
        (1 - α) * ((n : ℝ) - 1 - 2 * (b.val : ℝ)) = 2 * (1 - α) * ((b.val : ℝ) - (a.val : ℝ)) := by
      ring
    rw [hsub]
    nlinarith
  refine ⟨I.toReal + 1, by linarith [ENNReal.toReal_nonneg (a := I)], fun μ => ?_⟩
  let a : G p n := pD μ
  let F : G p n → ℝ := fun x =>
    realVec (p := p) (α • twoRho n) (x * a) * realVec (p := p) ((1 - α) • twoRho n) x
  have hFc : Continuous F :=
    ((realVec_continuous _).comp (continuous_id.mul continuous_const)).mul (realVec_continuous _)
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (realVec_pos _ _).le (realVec_pos _ _).le
  have hFb : ∀ b ∈ B p n, ∀ x, F (b * x) = modChar p n b * F x := by
    intro b hb x
    dsimp only [F]
    rw [mul_assoc, realVec_left _ hb, realVec_left _ hb, realChar_smul, realChar_smul, realChar_twoRho]
    have hpow : (modChar p n b) ^ α * (modChar p n b) ^ (1 - α) = modChar p n b := by
      rw [← Real.rpow_add (modChar_pos b), add_sub_cancel, Real.rpow_one]
    calc (modChar p n b) ^ α * realVec (α • twoRho n) (x * a) *
          ((modChar p n b) ^ (1 - α) * realVec ((1 - α) • twoRho n) x)
        = ((modChar p n b) ^ α * (modChar p n b) ^ (1 - α)) *
            (realVec (α • twoRho n) (x * a) * realVec ((1 - α) • twoRho n) x) := by ring
      _ = modChar p n b * F x := by rw [hpow]
  have hle := bruhat_iwasawa_le hFc hF0 hFb
  have havg_eq : (avg (fun k : K p n => (F k.val : ℂ))).re = PhiPadic p n α a := by
    unfold PhiPadic
    congr 2
    funext k
    dsimp only [F]
    rw [realVec_K _ k.property, mul_one]
  rw [havg_eq] at hle
  have hpoint : ∀ u : LowerIdx n → ℚ_[p],
      ENNReal.ofReal (F (lowerGL u)) ≤
        ENNReal.ofReal ((modChar p n a) ^ α) *
          ENNReal.ofReal (realVec (p := p) ((1 - α) • twoRho n) (lowerGL u)) := by
    intro u
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (modChar_pos a).le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [F]
    have hconj : lowerGL u * a = a * (a⁻¹ * lowerGL u * a) := by group
    rw [hconj, realVec_left _ (pD_mem_B μ), realChar_smul, realChar_twoRho, realVec_smul, realVec_twoRho]
    have hN : a⁻¹ * lowerGL u * a ∈ N p n := pD_conj_N μ (lowerGL_mem_N u)
    have hmc1 : (modChar p n (iw (a⁻¹ * lowerGL u * a)).choose) ^ α ≤ 1 :=
      Real.rpow_le_one (modChar_pos _).le (modChar_le_one_of_N hN) hα0
    have hpos1 : 0 ≤ (modChar p n a) ^ α := Real.rpow_nonneg (modChar_pos a).le α
    have hpos2 : 0 ≤ realVec (p := p) ((1 - α) • twoRho n) (lowerGL u) := (realVec_pos _ _).le
    have h1 : (modChar p n a) ^ α * (modChar p n (iw (a⁻¹ * lowerGL u * a)).choose) ^ α ≤
        (modChar p n a) ^ α * 1 := mul_le_mul_of_nonneg_left hmc1 hpos1
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 hpos2
  have hint_le : intN (fun u => ENNReal.ofReal (F u)) ≤
      ENNReal.ofReal ((modChar p n a) ^ α) * I := by
    calc intN (fun u => ENNReal.ofReal (F u))
        ≤ ∫⁻ u, ENNReal.ofReal ((modChar p n a) ^ α) *
            ENNReal.ofReal (realVec (p := p) ((1 - α) • twoRho n) (lowerGL u)) ∂μN p n :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal ((modChar p n a) ^ α) * I :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfinal := hle.trans hint_le
  have hPhi_nn : 0 ≤ PhiPadic p n α a := by
    unfold PhiPadic
    borelize ↥(K p n)
    have hc : Continuous fun k : K p n => realVec (p := p) (α • twoRho n) (k.val * a) :=
      (realVec_continuous _).comp (continuous_subtype_val.mul continuous_const)
    have hintC : Integrable (fun k : K p n => ((realVec (p := p) (α • twoRho n) (k.val * a) : ℝ) : ℂ))
        (prob (K p n)) :=
      (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre : (avg (fun k : K p n => ((realVec (p := p) (α • twoRho n) (k.val * a) : ℝ) : ℂ))).re =
        ∫ k : K p n, realVec (p := p) (α • twoRho n) (k.val * a) ∂prob (K p n) := by
      change RCLike.re (∫ k : K p n,
        ((realVec (p := p) (α • twoRho n) (k.val * a) : ℝ) : ℂ) ∂prob (K p n)) = _
      rw [← integral_re hintC]
      exact integral_congr_ae (Eventually.of_forall fun k => Complex.ofReal_re _)
    rw [hre]
    exact integral_nonneg fun k => (realVec_pos _ _).le
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin.ne) hfinal
  rw [ENNReal.toReal_ofReal hPhi_nn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (modChar_pos a).le _)] at hto
  have hpos_m : 0 ≤ (modChar p n a) ^ α := Real.rpow_nonneg (modChar_pos a).le _
  nlinarith

theorem padic_valuation_p_zpow (k : ℤ) : ((p : ℚ_[p]) ^ k).valuation = k := by
  have h1 := Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero k (p_ne_zero' (p := p)))
  rw [Padic.norm_p_zpow] at h1
  have h2 := (zpow_right_strictMono₀ (one_lt_p (p := p))).injective h1
  omega

theorem modChar_pD (μ : Fin n → ℤ) :
    modChar p n (pD μ) =
      (p : ℝ) ^ (∑ i : Fin n, -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * μ i)) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold modChar
  rw [prod_zpow_eq_zpow_sum _ hp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [coe_pD, diagonal_apply_eq, padic_valuation_p_zpow]

theorem modChar_pD_le_one {μ : Fin n → ℤ} (hμ : Antitone μ) :
    modChar p n (pD μ) ≤ 1 := by
  rw [modChar_pD]
  refine zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le ?_
  have hsum : ∑ i : Fin n, -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * μ i) =
      -(∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0) := by
    have hsplit : ∀ i j : Fin n,
        (if i < j then μ i - μ j else 0) =
        (if i < j then μ i else 0) - (if i < j then μ j else 0) := fun i j => by split_ifs <;> ring
    simp_rw [hsplit, sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j : Fin n => if i < j then μ j else 0), ← sum_sub_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (univ.filter fun j : Fin n => i < j).card = n - 1 - i.val := by
      have : univ.filter (fun j : Fin n => i < j) = Ioi i := by ext; simp
      rw [this, Fin.card_Ioi]
    have hc2 : (univ.filter fun j : Fin n => j < i).card = i.val := by
      have : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
      rw [this, Fin.card_Iio]
    rw [hc1, hc2]
    have hi : i.val ≤ n - 1 := by omega
    have hcast : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
    rw [hcast]
    ring
  rw [hsum]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if i < j then μ i - μ j else 0 := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split_ifs with h
    · linarith [hμ h.le]
    · exact le_rfl
  omega

theorem XiPadic_le_half_Phi (α : ℝ) (g : G p n) :
    XiPadic p n g ≤ (PhiPadic p n α g + PhiPadic p n (1 - α) g) / 2 := by
  rw [XiPadic_eq_sqrt]
  unfold PhiPadic
  borelize ↥(K p n)
  have hre : ∀ (f : K p n → ℝ), Continuous f →
      (avg (fun k : K p n => (f k : ℂ))).re = ∫ k : K p n, f k ∂prob (K p n) := by
    intro f hf
    have hintC : Integrable (fun k : K p n => (f k : ℂ)) (prob (K p n)) :=
      (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change RCLike.re (∫ k : K p n, (f k : ℂ) ∂prob (K p n)) = _
    rw [← integral_re hintC]
    exact integral_congr_ae (Eventually.of_forall fun k => Complex.ofReal_re _)
  have hc1 : Continuous fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose) := by
    have heq : (fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose)) =
        fun k => realVec (p := p) (((1 : ℝ) / 2) • twoRho n) (k.val * g) := by
      funext k; rw [realVec_smul, realVec_twoRho, Real.sqrt_eq_rpow]
    rw [heq]
    exact (realVec_continuous _).comp (continuous_subtype_val.mul continuous_const)
  have hc2 : Continuous fun k : K p n => realVec (p := p) (α • twoRho n) (k.val * g) :=
    (realVec_continuous _).comp (continuous_subtype_val.mul continuous_const)
  have hc3 : Continuous fun k : K p n => realVec (p := p) ((1 - α) • twoRho n) (k.val * g) :=
    (realVec_continuous _).comp (continuous_subtype_val.mul continuous_const)
  rw [hre _ hc1, hre _ hc2, hre _ hc3]
  have hint1 : Integrable (fun k : K p n => Real.sqrt (modChar p n (iw (k.val * g)).choose)) (prob (K p n)) :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun k : K p n => realVec (p := p) (α • twoRho n) (k.val * g)) (prob (K p n)) :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun k : K p n => realVec (p := p) ((1 - α) • twoRho n) (k.val * g)) (prob (K p n)) :=
    hc3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_add hint2 hint3, ← integral_div]
  refine integral_mono hint1 ((hint2.add hint3).div_const 2) fun k => ?_
  rw [realVec_smul, realVec_smul, realVec_twoRho]
  set x := modChar p n (iw (k.val * g)).choose
  have hx : 0 < x := modChar_pos _
  have ha : 0 ≤ x ^ (α / 2) := Real.rpow_nonneg hx.le _
  have hb : 0 ≤ x ^ ((1 - α) / 2) := Real.rpow_nonneg hx.le _
  have hsq : (x ^ (α / 2) - x ^ ((1 - α) / 2)) ^ 2 ≥ 0 := sq_nonneg _
  have hp1 : (x ^ (α / 2)) ^ 2 = x ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  have hp2 : (x ^ ((1 - α) / 2)) ^ 2 = x ^ (1 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  have hprod : x ^ (α / 2) * x ^ ((1 - α) / 2) = Real.sqrt x := by
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; congr 1; ring
  nlinarith [hsq, hp1, hp2, hprod]

theorem XiPadic_decay {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Fin n → ℤ, Antitone μ →
      XiPadic p n (pD μ) ≤ C * (modChar p n (pD μ)) ^ ((1 : ℝ) / 2 - ε) := by
  let α : ℝ := if ε < 1 / 2 then 1 / 2 - ε else 1 / 4
  have hα0 : 0 ≤ α := by dsimp [α]; split_ifs <;> linarith
  have hα1 : α < 1 / 2 := by dsimp [α]; split_ifs <;> linarith
  have hα_ge : 1 / 2 - ε ≤ α := by dsimp [α]; split_ifs <;> linarith
  obtain ⟨C, hCpos, hC⟩ := PhiPadic_le_modChar (p := p) (n := n) hα0 hα1
  refine ⟨C, hCpos, fun μ hμ => ?_⟩
  let revPerm : Equiv.Perm (Fin n) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  let μ' : Fin n → ℤ := fun i => -μ (Fin.rev i)
  have hconj : pGL (p := p) revPerm * (pD μ)⁻¹ * (pGL revPerm)⁻¹ = pD μ' := by
    have hinv : ((pD (p := p) μ)⁻¹).val = diagonal (fun i : Fin n => (p : ℚ_[p]) ^ (-μ i)) := by
      rw [Matrix.coe_units_inv]
      apply Matrix.inv_eq_right_inv
      rw [coe_pD, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      rw [← zpow_add₀ p_ne_zero', add_neg_cancel, zpow_zero]
    apply Units.ext
    ext a b
    rw [Units.val_mul, pGL_inv, mul_pGL_apply, Units.val_mul, pGL_mul_apply, hinv, coe_pD]
    have hrev : ∀ x : Fin n, revPerm⁻¹ x = Fin.rev x := fun _ => rfl
    rw [hrev a, hrev b]
    by_cases hab : a = b
    · subst hab; simp [μ']
    · have hne : Fin.rev a ≠ Fin.rev b := fun h => hab (Fin.rev_injective h)
      simp [hab, hne]
  have hmc_eq : modChar p n (pD μ') = modChar p n (pD μ) := by
    rw [modChar_pD, modChar_pD]
    congr 1
    rw [← Equiv.sum_comp revPerm (fun i : Fin n => -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * μ i))]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [μ', revPerm, Equiv.coe_fn_mk]
    rw [Fin.val_rev]
    have hi : i.val ≤ n - 1 := by omega
    have hcast : ((n - (i.val + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
    rw [hcast]
    ring
  have hPhi2 : PhiPadic p n (1 - α) (pD μ) ≤ C * (modChar p n (pD μ)) ^ α := by
    rw [PhiPadic_one_sub, ← PhiPadic_biInv α (pGL_mem_K (p := p) revPerm)
      ((K p n).inv_mem (pGL_mem_K (p := p) revPerm)), hconj, ← hmc_eq]
    exact hC μ'
  have hXi_α : XiPadic p n (pD μ) ≤ C * (modChar p n (pD μ)) ^ α := by
    have h1 := XiPadic_le_half_Phi (p := p) α (pD μ)
    have h2 := hC μ
    linarith
  have hpow : (modChar p n (pD μ)) ^ α ≤ (modChar p n (pD μ)) ^ ((1 : ℝ) / 2 - ε) :=
    Real.rpow_le_rpow_of_exponent_ge (modChar_pos (p := p) (pD μ)) (modChar_pD_le_one hμ) hα_ge
  exact hXi_α.trans (mul_le_mul_of_nonneg_left hpow hCpos.le)

theorem cartan_antitone (g : G p n) :
    ∃ k₁ ∈ K p n, ∃ k₂ ∈ K p n, ∃ μ : Fin n → ℤ, Antitone μ ∧ g = k₁ * pD μ * k₂ := by
  obtain ⟨k₁, hk₁, k₂, hk₂, ν, rfl⟩ := cartan n g
  let revPerm : Equiv.Perm (Fin n) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  let σ : Equiv.Perm (Fin n) := revPerm.trans (Tuple.sort ν)
  have hanti : Antitone (ν ∘ σ) := by
    intro i j hij
    have hrev : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
    exact Tuple.monotone_sort ν hrev
  have hconj : (pGL (p := p) σ)⁻¹ * pD ν * pGL σ = pD (ν ∘ σ) := by
    apply Units.ext
    ext a b
    rw [Units.val_mul, Units.val_mul, pGL_inv, mul_pGL_apply, pGL_mul_apply, coe_pD, coe_pD]
    have hinv : (σ⁻¹)⁻¹ a = σ a := by simp
    rw [hinv]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : σ a ≠ σ b := fun h => hab (σ.injective h)
      simp [hab, hne]
  refine ⟨k₁ * pGL σ, (K p n).mul_mem hk₁ (pGL_mem_K σ),
    (pGL σ)⁻¹ * k₂, (K p n).mul_mem ((K p n).inv_mem (pGL_mem_K σ)) hk₂, ν ∘ σ, hanti, ?_⟩
  rw [← hconj]
  group

def dcosetK (p n : ℕ) [Fact p.Prime] (μ : Fin n → ℤ) : Set (G p n) :=
  dcoset (K p n) (pD μ)

def cartanStab (μ : Fin n → ℤ) : Subgroup (K p n) where
  carrier := {k : K p n | (pD (p := p) μ)⁻¹ * k.val * pD μ ∈ K p n}
  one_mem' := by simp [(K p n).one_mem]
  mul_mem' := by
    intro a b ha hb
    change (pD (p := p) μ)⁻¹ * (a.val * b.val) * pD μ ∈ K p n
    have h : (pD (p := p) μ)⁻¹ * (a.val * b.val) * pD μ =
        ((pD μ)⁻¹ * a.val * pD μ) * ((pD μ)⁻¹ * b.val * pD μ) := by group
    rw [h]
    exact (K p n).mul_mem ha hb
  inv_mem' := by
    intro a ha
    change (pD (p := p) μ)⁻¹ * a.val⁻¹ * pD μ ∈ K p n
    have h : (pD (p := p) μ)⁻¹ * a.val⁻¹ * pD μ = ((pD μ)⁻¹ * a.val * pD μ)⁻¹ := by group
    rw [h]
    exact (K p n).inv_mem ha

theorem pD_inv_val (μ : Fin n → ℤ) :
    ((pD (p := p) μ)⁻¹).val = diagonal (fun i : Fin n => (p : ℚ_[p]) ^ (-μ i)) := by
  rw [Matrix.coe_units_inv]
  apply Matrix.inv_eq_right_inv
  rw [coe_pD, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  rw [← zpow_add₀ p_ne_zero', add_neg_cancel, zpow_zero]

theorem pD_conj_entry (μ : Fin n → ℤ) (g : G p n) (i j : Fin n) :
    ((pD (p := p) μ)⁻¹ * g * pD μ).val i j =
      (p : ℚ_[p]) ^ (-μ i) * g.val i j * (p : ℚ_[p]) ^ (μ j) := by
  rw [Units.val_mul, Units.val_mul, pD_inv_val, coe_pD, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem cartanStab_mem_iff {μ : Fin n → ℤ} (hμ : Antitone μ) (k : K p n) :
    k ∈ cartanStab (p := p) μ ↔
      ∀ i j : Fin n, i < j → ‖k.val.val i j‖ ≤ (p : ℝ) ^ (-(μ i - μ j)) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hnorm_entry : ∀ i j : Fin n,
      ‖((pD (p := p) μ)⁻¹ * k.val * pD μ).val i j‖ =
        (p : ℝ) ^ (μ i - μ j) * ‖k.val.val i j‖ := by
    intro i j
    rw [pD_conj_entry, norm_mul, norm_mul, Padic.norm_p_zpow, Padic.norm_p_zpow, neg_neg]
    have h1 : (p : ℝ) ^ (μ i) * ‖k.val.val i j‖ * (p : ℝ) ^ (-μ j) =
        ((p : ℝ) ^ (μ i) * (p : ℝ) ^ (-μ j)) * ‖k.val.val i j‖ := by ring
    rw [h1, ← zpow_add₀ hp, ← sub_eq_add_neg]
  have hdet : ‖(((pD (p := p) μ)⁻¹ * k.val * pD μ).val).det‖ = 1 := by
    have hmul : Ring.inverse (pD (p := p) μ).val.det * (pD μ).val.det = 1 :=
      Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.mpr (det_ne_zero_GL (pD μ)))
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, Matrix.coe_units_inv, det_nonsing_inv]
    have heq : Ring.inverse (pD (p := p) μ).val.det * k.val.val.det * (pD μ).val.det =
        (Ring.inverse (pD μ).val.det * (pD μ).val.det) * k.val.val.det := by ring
    rw [heq, hmul, one_mul]
    exact norm_det_K k.property
  constructor
  · intro hk i j hij
    have hle := (mem_K_iff.mp hk).1 i j
    rw [hnorm_entry] at hle
    have hpos : 0 < (p : ℝ) ^ (-(μ i - μ j)) := bnd_pos _
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [← mul_assoc, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, one_mul, mul_one] at hmul
    exact hmul
  · intro h
    refine mem_K_of_det (fun i j => ?_) hdet
    rw [hnorm_entry]
    by_cases hij : i < j
    · have h1 := h i j hij
      have hpos : 0 < (p : ℝ) ^ (μ i - μ j) := bnd_pos _
      calc (p : ℝ) ^ (μ i - μ j) * ‖k.val.val i j‖
          ≤ (p : ℝ) ^ (μ i - μ j) * (p : ℝ) ^ (-(μ i - μ j)) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = 1 := by rw [← zpow_add₀ hp, add_neg_cancel, zpow_zero]
    · have hji : j ≤ i := not_lt.mp hij
      have hle_exp : μ i - μ j ≤ 0 := by linarith [hμ hji]
      have h1 : (p : ℝ) ^ (μ i - μ j) ≤ 1 := zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le hle_exp
      have h2 : ‖k.val.val i j‖ ≤ 1 := (mem_K_iff.mp k.property).1 i j
      calc (p : ℝ) ^ (μ i - μ j) * ‖k.val.val i j‖
          ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem isOpen_cartanStab (μ : Fin n → ℤ) : IsOpen (cartanStab (p := p) μ : Set (K p n)) := by
  have hc : Continuous fun k : K p n => (pD (p := p) μ)⁻¹ * k.val * pD μ := by fun_prop
  exact (JPSS.isOpen_congr 0).preimage hc

theorem finite_quot_cartanStab (μ : Fin n → ℤ) : Finite (K p n ⧸ cartanStab (p := p) μ) := by
  obtain ⟨ι, hfin, r, _, ht⟩ := open_subgroup_tiles (cartanStab (p := p) μ) (isOpen_cartanStab μ)
  let _ := hfin
  refine Finite.of_surjective (fun i : ι => (r i : K p n ⧸ cartanStab (p := p) μ)) ?_
  intro q
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨i, ⟨v, hv⟩, -⟩ := ht k
  refine ⟨i, ?_⟩
  rw [QuotientGroup.eq]
  have heq : (r i)⁻¹ * k = v.val := by rw [hv]; group; rfl
  rw [heq]
  exact v.property

def dcosetVol (p n : ℕ) [Fact p.Prime] (μ : Fin n → ℤ) : ℕ :=
  (cartanStab (p := p) μ).index

theorem padic_trunc_approx :
    ∀ (k : ℕ) (x : ℚ_[p]), ‖x‖ ≤ 1 →
      ∃ a : Fin (p ^ k), ‖x - (a.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨⟨0, by simp⟩, ?_⟩
    simpa using hx
  | succ k ih =>
    intro x hx
    let d : Fin p := digit x
    have hd : ‖x - (d.val : ℚ_[p])‖ ≤ q p := digit_spec hx
    let y : ℚ_[p] := (p : ℚ_[p])⁻¹ * (x - (d.val : ℚ_[p]))
    have hy : ‖y‖ ≤ 1 := by
      dsimp only [y]
      rw [norm_mul, norm_inv]
      have hqp : ‖(p : ℚ_[p])‖ = q p := rfl
      rw [hqp]
      exact (inv_mul_le_iff₀ (q_pos p)).mpr (by simpa using hd)
    obtain ⟨b, hb⟩ := ih y hy
    have hlt : d.val + p * b.val < p ^ (k + 1) := by
      have h1 : d.val < p := d.isLt
      have h2 : b.val < p ^ k := b.isLt
      rw [pow_succ']
      nlinarith
    refine ⟨⟨d.val + p * b.val, hlt⟩, ?_⟩
    have hsub : x - ((d.val + p * b.val : ℕ) : ℚ_[p]) = (p : ℚ_[p]) * (y - (b.val : ℚ_[p])) := by
      dsimp only [y]
      push_cast
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ p_ne_zero', one_mul]
      ring
    rw [hsub, norm_mul]
    have hqp : ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-1 : ℤ) := by
      have h1 : (p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) := (zpow_one _).symm
      conv_lhs => rw [h1]
      rw [Padic.norm_p_zpow]
    rw [hqp]
    calc (p : ℝ) ^ (-1 : ℤ) * ‖y - (b.val : ℚ_[p])‖
        ≤ (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_left hb (bnd_pos _).le
      _ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
          congr 1; push_cast; ring

theorem norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ q p) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ q p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(q_pos p).le]
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 : f a * (∏ i ∈ s, f i) - 1 = (f a - 1) * (∏ i ∈ s, f i) + ((∏ i ∈ s, f i) - 1) := by
      ring
    rw [h1]
    have hih := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hprod_le : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      have : ∏ i ∈ s, f i = ((∏ i ∈ s, f i) - 1) + 1 := by ring
      rw [this]
      exact (Padic.nonarchimedean _ _).trans (max_le (hih.trans (q_lt p).le) norm_one.le)
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ hih)
    rw [norm_mul]
    calc ‖f a - 1‖ * ‖∏ i ∈ s, f i‖ ≤ q p * 1 :=
          mul_le_mul (hf a (mem_insert_self a s)) hprod_le (norm_nonneg _) (q_pos p).le
      _ = q p := mul_one _

theorem norm_det_sub_one_of_near_one {m : ℕ} {A : Mat p m} (hA : Near 1 A) :
    ‖A.det - 1‖ ≤ q p := by
  have hqp : (p : ℝ) ^ (-(1 : ℕ) : ℤ) = q p := by
    change (p : ℝ) ^ (-1 : ℤ) = ‖(p : ℚ_[p])‖
    have h1 : (p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) := (zpow_one _).symm
    conv_rhs => rw [h1]
    rw [Padic.norm_p_zpow]
  have hA' : ∀ i j : Fin m, ‖A i j - (1 : Mat p m) i j‖ ≤ q p := fun i j => by
    rw [← hqp]; exact hA i j
  have hInt : Integral A := hA.integral
  rw [Matrix.det_apply, ← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin m)))]
  have h1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) • ∏ i : Fin m, A ((1 : Equiv.Perm (Fin m)) i) i) +
      (∑ σ ∈ univ.erase 1, Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i) - 1 =
      ((∏ i : Fin m, A i i) - 1) +
        ∑ σ ∈ univ.erase 1, Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i := by
    simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    ring
  rw [h1]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · refine norm_prod_sub_one_le univ (fun i => A i i) fun i _ => ?_
    simpa [Matrix.one_apply] using hA' i i
  · refine norm_sum_le' _ _ (q_pos p).le fun σ hσ => ?_
    have hne : σ ≠ 1 := (mem_erase.mp hσ).1
    have hex : ∃ i₀ : Fin m, σ i₀ ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsign : ‖(Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i : ℚ_[p])‖ =
        ‖∏ i : Fin m, A (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, norm_prod, ← mul_prod_erase _ _ (mem_univ i₀)]
    have h0 : ‖A (σ i₀) i₀‖ ≤ q p := by
      have := hA' (σ i₀) i₀
      simpa [Matrix.one_apply, hi₀] using this
    have hrest : ∏ i ∈ univ.erase i₀, ‖A (σ i) i‖ ≤ 1 := by
      have haux : ∀ s : Finset (Fin m), (∀ i ∈ s, ‖A (σ i) i‖ ≤ 1) → ∏ i ∈ s, ‖A (σ i) i‖ ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          rw [prod_insert ha]
          calc ‖A (σ a) a‖ * ∏ i ∈ s, ‖A (σ i) i‖
              ≤ 1 * 1 := mul_le_mul (hs a (mem_insert_self a s))
                (ih fun i hi => hs i (mem_insert_of_mem hi))
                (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      exact haux _ fun i _ => hInt (σ i) i
    calc ‖A (σ i₀) i₀‖ * ∏ i ∈ univ.erase i₀, ‖A (σ i) i‖ ≤ q p * 1 :=
          mul_le_mul h0 hrest (prod_nonneg fun i _ => norm_nonneg _) (q_pos p).le
      _ = q p := mul_one _

theorem norm_det_eq_one_of_near_one {m : ℕ} {A : Mat p m} (hA : Near 1 A) :
    ‖A.det‖ = 1 := by
  have h1 : ‖A.det - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt (norm_det_sub_one_of_near_one hA) (q_lt p)
  have h2 := Padic.add_eq_max_of_ne (q := A.det - 1) (r := 1) (ne_of_lt h1)
  rw [sub_add_cancel, max_eq_right h1.le, norm_one] at h2
  exact h2

def K1 (p n : ℕ) [Fact p.Prime] : Subgroup (K p n) :=
  (congr (p := p) n 1).comap (K p n).subtype

theorem K1_cover :
    ∃ T : Finset (K p n), T.card ≤ p ^ (n * n) ∧
      ∀ k : K p n, ∃ t ∈ T, t⁻¹ * k ∈ K1 p n := by
  classical
  have hqp : (p : ℝ) ^ (-(1 : ℕ) : ℤ) = q p := by
    change (p : ℝ) ^ (-1 : ℤ) = ‖(p : ℚ_[p])‖
    have h1 : (p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) := (zpow_one _).symm
    conv_rhs => rw [h1]
    rw [Padic.norm_p_zpow]
  let φ : K p n → (Fin n × Fin n → Fin p) := fun k ij => digit (k.val.val ij.1 ij.2)
  have hnear_of_eq : ∀ {k₁ k₂ : K p n}, φ k₁ = φ k₂ → k₁⁻¹ * k₂ ∈ K1 p n := by
    intro k₁ k₂ heq
    have hdiff : ∀ i j : Fin n, ‖k₂.val.val i j - k₁.val.val i j‖ ≤ q p := by
      intro i j
      have hd := congrFun heq (i, j)
      dsimp only [φ] at hd
      have h1 := digit_spec ((mem_K_iff.mp k₁.property).1 i j)
      have h2 := digit_spec ((mem_K_iff.mp k₂.property).1 i j)
      rw [← hd] at h2
      have hsub : k₂.val.val i j - k₁.val.val i j =
          (k₂.val.val i j - ((digit (k₁.val.val i j)).val : ℚ_[p])) +
          (-(k₁.val.val i j - ((digit (k₁.val.val i j)).val : ℚ_[p]))) := by ring
      rw [hsub]
      exact (Padic.nonarchimedean _ _).trans (max_le h2 (by rwa [norm_neg]))
    have hmul_near : ∀ (a b : K p n), (∀ i j, ‖b.val.val i j - a.val.val i j‖ ≤ q p) →
        Near 1 ((a⁻¹ * b).val.val) := by
      intro a b hab i j
      rw [hqp]
      have hmat : ((a⁻¹ * b).val : Mat p n) - 1 = (a.val⁻¹).val * (b.val.val - a.val.val) := by
        change (a.val⁻¹ * b.val : G p n).val - 1 = _
        rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hEntry : ((a⁻¹ * b).val : Mat p n) i j - (1 : Mat p n) i j =
          ∑ l : Fin n, (a.val⁻¹).val i l * (b.val.val l j - a.val.val l j) := by
        have := congrFun (congrFun hmat i) j
        simpa [Matrix.sub_apply, Matrix.mul_apply] using this
      rw [hEntry]
      refine norm_sum_le' _ _ (q_pos p).le fun l _ => ?_
      rw [norm_mul]
      calc ‖(a.val⁻¹).val i l‖ * ‖b.val.val l j - a.val.val l j‖
          ≤ 1 * q p := mul_le_mul ((mem_K_iff.mp a.property).2 i l) (hab l j) (norm_nonneg _) zero_le_one
        _ = q p := one_mul _
    refine ⟨hmul_near k₁ k₂ hdiff, ?_⟩
    have hinv : (k₁⁻¹ * k₂)⁻¹ = k₂⁻¹ * k₁ := by group
    change Near 1 ((((k₁⁻¹ * k₂)⁻¹ : K p n).val : Mat p n))
    rw [hinv]
    exact hmul_near k₂ k₁ fun i j => by rw [← norm_neg, neg_sub]; exact hdiff i j
  let img : Finset (Fin n × Fin n → Fin p) :=
    univ.filter fun m => ∃ k : K p n, φ k = m
  let T : Finset (K p n) := img.attach.image fun m => (mem_filter.mp m.property).2.choose
  refine ⟨T, ?_, fun k => ?_⟩
  · calc T.card ≤ img.attach.card := Finset.card_image_le
      _ = img.card := Finset.card_attach
      _ ≤ (univ : Finset (Fin n × Fin n → Fin p)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = p ^ (n * n) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · have hmem : φ k ∈ img := mem_filter.mpr ⟨mem_univ _, ⟨k, rfl⟩⟩
    let t : K p n := (mem_filter.mp hmem).2.choose
    have htT : t ∈ T := Finset.mem_image.mpr ⟨⟨φ k, hmem⟩, Finset.mem_attach _ _, rfl⟩
    have ht_eq : φ t = φ k := (mem_filter.mp hmem).2.choose_spec
    exact ⟨t, htT, hnear_of_eq ht_eq⟩

def IsUnitUpperK (u : K p n) : Prop :=
  u.val ∈ B p n ∧ ∀ i : Fin n, u.val.val i i = 1

def IsLowerK (l : K p n) : Prop :=
  ∀ i j : Fin n, i < j → l.val.val i j = 0

theorem K1_decomp :
    ∀ (m : ℕ) (k : K p m), k ∈ K1 p m →
      ∃ (u l : K p m), IsUnitUpperK u ∧ IsLowerK l ∧ k = u * l := by
  intro m
  induction m with
  | zero =>
    intro k _
    refine ⟨1, 1, ⟨(B p 0).one_mem, fun i => i.elim0⟩, fun i => i.elim0, ?_⟩
    apply Subtype.ext; apply Units.ext; ext i; exact i.elim0
  | succ m ih =>
    intro k hk
    have hnear : Near 1 k.val.val := hk.1
    have hqp : (p : ℝ) ^ (-(1 : ℕ) : ℤ) = q p := by
      change (p : ℝ) ^ (-1 : ℤ) = ‖(p : ℚ_[p])‖
      have h1 : (p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) := (zpow_one _).symm
      conv_rhs => rw [h1]
      rw [Padic.norm_p_zpow]
    set A : Matrix (Fin m) (Fin m) ℚ_[p] := fun i j => k.val.val i.castSucc j.castSucc
    set b : Fin m → ℚ_[p] := fun i => k.val.val i.castSucc (Fin.last m)
    set c : Fin m → ℚ_[p] := fun j => k.val.val (Fin.last m) j.castSucc
    set d : ℚ_[p] := k.val.val (Fin.last m) (Fin.last m)
    have hk_blk : k.val.val = Local.blk A b c d := (blk_eta k.val.val).symm
    have hd_sub : ‖d - 1‖ ≤ q p := by
      have := hnear (Fin.last m) (Fin.last m)
      rw [hqp] at this
      simpa [d, Matrix.one_apply] using this
    have hd_norm : ‖d‖ = 1 := by
      have hlt : ‖d - 1‖ < ‖(1 : ℚ_[p])‖ := by rw [norm_one]; exact lt_of_le_of_lt hd_sub (q_lt p)
      have h2 := Padic.add_eq_max_of_ne (q := d - 1) (r := 1) (ne_of_lt hlt)
      rw [sub_add_cancel, max_eq_right hlt.le, norm_one] at h2
      exact h2
    have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd_norm]; exact one_ne_zero)
    have hb_le : ∀ i : Fin m, ‖b i‖ ≤ q p := fun i => by
      have := hnear i.castSucc (Fin.last m)
      rw [hqp] at this
      simpa [b, Matrix.one_apply, Fin.castSucc_ne_last] using this
    have hc_le : ∀ j : Fin m, ‖c j‖ ≤ q p := fun j => by
      have := hnear (Fin.last m) j.castSucc
      rw [hqp] at this
      simpa [c, Matrix.one_apply, (Fin.castSucc_ne_last j).symm] using this
    let v : Fin m → ℚ_[p] := d⁻¹ • b
    have hv_le : ∀ i : Fin m, ‖v i‖ ≤ q p := fun i => by
      simp only [v, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hd_norm, inv_one, one_mul]
      exact hb_le i
    let u₁G : G p (m + 1) := colU (p := p) v
    have hu₁K : u₁G ∈ K p (m + 1) := by
      have hdet : u₁G.val.det = 1 := by
        rw [coe_colU]
        have htr : (Local.colM v).IsUpperTriangular := by
          intro r s hrs
          change s < r at hrs
          induction r using Fin.lastCases with
          | last => induction s using Fin.lastCases with
            | last => exact absurd hrs (lt_irrefl _)
            | cast s => simp [Local.colM]
          | cast r => induction s using Fin.lastCases with
            | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
            | cast s => simp [Local.colM, (Fin.castSucc_lt_castSucc_iff.mp hrs).ne']
        rw [det_of_isUpperTriangular htr]
        refine prod_eq_one fun r _ => ?_
        induction r using Fin.lastCases <;> simp [Local.colM]
      refine mem_K_of_det (fun r s => ?_) (by rw [hdet, norm_one])
      rw [coe_colU]
      induction r using Fin.lastCases with
      | last => induction s using Fin.lastCases <;> simp [Local.colM]
      | cast r => induction s using Fin.lastCases with
        | last => simpa [Local.colM] using (hv_le r).trans (q_lt p).le
        | cast s => simp [Local.colM, norm_one_apply_le]
    let u₁ : K p (m + 1) := ⟨u₁G, hu₁K⟩
    have hu₁_U : IsUnitUpperK u₁ := by
      refine ⟨fun r s hrs => ?_, fun r => ?_⟩
      · change s < r at hrs
        change (Local.colM v) r s = 0
        induction r using Fin.lastCases with
        | last => induction s using Fin.lastCases with
          | last => exact absurd hrs (lt_irrefl _)
          | cast s => simp [Local.colM]
        | cast r => induction s using Fin.lastCases with
          | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
          | cast s => simp [Local.colM, (Fin.castSucc_lt_castSucc_iff.mp hrs).ne']
      · change (Local.colM v) r r = 1
        induction r using Fin.lastCases <;> simp [Local.colM]
    let A' : Mat p m := A - vecMulVec v c
    have hA'_near : Near 1 A' := by
      intro i j
      rw [hqp]
      have hAij : ‖A i j - (1 : Mat p m) i j‖ ≤ q p := by
        have := hnear i.castSucc j.castSucc
        rw [hqp] at this
        simpa [A, Matrix.one_apply, Fin.castSucc_inj] using this
      have hsub : A' i j - (1 : Mat p m) i j = (A i j - (1 : Mat p m) i j) + (-(v i * c j)) := by
        simp [A', vecMulVec_apply]; ring
      rw [hsub]
      refine (Padic.nonarchimedean _ _).trans (max_le hAij ?_)
      rw [norm_neg, norm_mul]
      calc ‖v i‖ * ‖c j‖ ≤ q p * 1 :=
            mul_le_mul (hv_le i) ((hc_le j).trans (q_lt p).le) (norm_nonneg _) (q_pos p).le
        _ = q p := mul_one _
    have hA'_det : ‖A'.det‖ = 1 := norm_det_eq_one_of_near_one hA'_near
    have hA'_det0 : A'.det ≠ 0 := norm_ne_zero_iff.mp (by rw [hA'_det]; exact one_ne_zero)
    let A'GL : G p m := Matrix.nonsingInvUnit A' (isUnit_iff_ne_zero.mpr hA'_det0)
    have hA'K : A'GL ∈ K p m := mem_K_of_det hA'_near.integral hA'_det
    have hA'inv_near : Near 1 ((A'GL⁻¹).val) := by
      intro i j
      rw [hqp]
      have hmat : ((A'GL⁻¹).val : Mat p m) - 1 = -(A'GL⁻¹).val * (A' - 1) := by
        have h1 : (A'GL⁻¹).val * A' = 1 := A'GL.inv_val
        rw [Matrix.neg_mul, Matrix.mul_sub, h1, Matrix.mul_one]
        abel
      have hEntry : (A'GL⁻¹).val i j - (1 : Mat p m) i j =
          ∑ l : Fin m, (-(A'GL⁻¹).val) i l * (A' l j - (1 : Mat p m) l j) := by
        have := congrFun (congrFun hmat i) j
        simpa [Matrix.sub_apply, Matrix.mul_apply] using this
      rw [hEntry]
      refine norm_sum_le' _ _ (q_pos p).le fun l _ => ?_
      rw [Matrix.neg_apply, norm_mul, norm_neg]
      have h1 := (mem_K_iff.mp hA'K).2 i l
      have h2 := hA'_near l j
      rw [hqp] at h2
      calc ‖(A'GL⁻¹).val i l‖ * ‖A' l j - (1 : Mat p m) l j‖ ≤ 1 * q p :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = q p := one_mul _
    obtain ⟨u', l', hu'_U, hl'_L, hA'_eq⟩ := ih ⟨A'GL, hA'K⟩ ⟨hA'_near, hA'inv_near⟩
    have hemb_u'K : emb u'.val ∈ K p (m + 1) := by
      have hk_iff := mem_K_iff.mp u'.property
      refine mem_K_iff.mpr ⟨fun r s => ?_, fun r s => ?_⟩
      · change ‖embM u'.val.val r s‖ ≤ 1
        induction r using Fin.lastCases with
        | last => induction s using Fin.lastCases <;> simp [embM]
        | cast r => induction s using Fin.lastCases with
          | last => simp [embM]
          | cast s => simpa [embM] using hk_iff.1 r s
      · have hinv : (emb u'.val)⁻¹ = emb u'.val⁻¹ := by
          apply inv_eq_of_mul_eq_one_right
          apply Units.ext
          rw [Units.val_mul, Units.val_one, coe_emb, coe_emb, embM, embM, Local.blk_mul, ← Local.blk_one]
          simp
        rw [hinv]
        change ‖embM (u'.val⁻¹).val r s‖ ≤ 1
        induction r using Fin.lastCases with
        | last => induction s using Fin.lastCases <;> simp [embM]
        | cast r => induction s using Fin.lastCases with
          | last => simp [embM]
          | cast s => simpa [embM] using hk_iff.2 r s
    let u : K p (m + 1) := u₁ * ⟨emb u'.val, hemb_u'K⟩
    have hu_U : IsUnitUpperK u := by
      have hemb_B : emb u'.val ∈ B p (m + 1) := by
        intro r s hrs
        change s < r at hrs
        change embM u'.val.val r s = 0
        induction r using Fin.lastCases with
        | last => induction s using Fin.lastCases with
          | last => exact absurd hrs (lt_irrefl _)
          | cast s => simp [embM]
        | cast r => induction s using Fin.lastCases with
          | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
          | cast s => simp [embM, hu'_U.1 (Fin.castSucc_lt_castSucc_iff.mp hrs)]
      have hemb_d : ∀ r : Fin (m + 1), (emb u'.val).val r r = 1 := fun r => by
        change embM u'.val.val r r = 1
        induction r using Fin.lastCases with
        | last => simp [embM]
        | cast r => simpa [embM] using hu'_U.2 r
      refine ⟨(B p (m + 1)).mul_mem hu₁_U.1 hemb_B, fun r => ?_⟩
      change (u₁.val * emb u'.val).val r r = 1
      rw [diag_basic hu₁_U.1 hemb_B, hu₁_U.2 r, hemb_d r, mul_one]
    let lMat : Mat p (m + 1) := Local.blk l'.val.val 0 c d
    have hl_Lmat : ∀ r s : Fin (m + 1), r < s → lMat r s = 0 := by
      intro r s hrs
      dsimp only [lMat]
      induction r using Fin.lastCases with
      | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
      | cast r => induction s using Fin.lastCases with
        | last => simp
        | cast s => simpa using hl'_L r s (Fin.castSucc_lt_castSucc_iff.mp hrs)
    have hl_det : ‖lMat.det‖ = 1 := by
      have htr : lMatᵀ.IsUpperTriangular := fun r s hrs => hl_Lmat s r hrs
      rw [← det_transpose, det_of_isUpperTriangular htr]
      have hprod : ∏ r : Fin (m + 1), lMatᵀ r r = l'.val.val.det * d := by
        rw [Fin.prod_univ_castSucc]
        have hlast : lMatᵀ (Fin.last m) (Fin.last m) = d := by simp [lMat]
        rw [hlast]
        congr 1
        have htr' : l'.val.valᵀ.IsUpperTriangular := fun r s hrs => hl'_L s r hrs
        rw [← det_transpose, det_of_isUpperTriangular htr']
        refine prod_congr rfl fun r _ => by simp [lMat]
      rw [hprod, norm_mul, norm_det_K l'.property, hd_norm, mul_one]
    have hl_det0 : lMat.det ≠ 0 := norm_ne_zero_iff.mp (by rw [hl_det]; exact one_ne_zero)
    let lG : G p (m + 1) := Matrix.nonsingInvUnit lMat (isUnit_iff_ne_zero.mpr hl_det0)
    have hlK : lG ∈ K p (m + 1) := by
      refine mem_K_of_det (fun r s => ?_) hl_det
      change ‖lMat r s‖ ≤ 1
      dsimp only [lMat]
      induction r using Fin.lastCases with
      | last => induction s using Fin.lastCases with
        | last => simp [hd_norm]
        | cast s => simpa [lMat] using (hc_le s).trans (q_lt p).le
      | cast r => induction s using Fin.lastCases with
        | last => simp
        | cast s => simpa using (mem_K_iff.mp l'.property).1 r s
    let l : K p (m + 1) := ⟨lG, hlK⟩
    refine ⟨u, l, hu_U, hl_Lmat, ?_⟩
    apply Subtype.ext; apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul, Units.val_mul, hk_blk]
    change Local.blk A b c d = Local.colM v * embM u'.val.val * lMat
    rw [Local.colM, embM, Matrix.mul_assoc]
    have h1 : Local.blk u'.val.val 0 0 1 * Local.blk l'.val.val 0 c d = Local.blk A' 0 c d := by
      rw [Local.blk_mul]
      have hmul' : u'.val.val * l'.val.val = A' := by
        have := congrArg (fun x : K p m => x.val.val) hA'_eq
        exact this.symm
      simp [hmul']
    change Local.blk A b c d = Local.blk 1 v 0 1 * (Local.blk u'.val.val 0 0 1 * Local.blk l'.val.val 0 c d)
    rw [h1, Local.blk_mul]
    have hv_d : d • v = b := by
      funext i
      simp only [v, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
    have hA_rec : A' + vecMulVec v c = A := by simp [A']
    simp [hv_d, hA_rec]

theorem upper_unip_cover :
    ∀ (m : ℕ) (μ : Fin m → ℤ), Antitone μ →
      ∃ S : Finset (K p m),
        (S.card : ℝ) ≤ (modChar p m (pD μ))⁻¹ ∧
        ∀ u : K p m, IsUnitUpperK u → ∃ r ∈ S, r⁻¹ * u ∈ cartanStab (p := p) μ := by
  classical
  intro m
  induction m with
  | zero =>
    intro μ _
    refine ⟨{1}, ?_, fun u _ => ⟨1, mem_singleton_self 1, ?_⟩⟩
    · simp [modChar]
    · have hu : u = 1 := Subtype.ext (Units.ext (by ext i; exact i.elim0))
      rw [hu]; simp [(cartanStab (p := p) μ).one_mem]
  | succ m ih =>
    intro μ hμ
    let μ' : Fin m → ℤ := fun i => μ i.castSucc
    have hμ' : Antitone μ' := fun a b hab => hμ (Fin.castSucc_le_castSucc_iff.mpr hab)
    obtain ⟨S', hS'_card, hS'_cov⟩ := ih μ' hμ'
    let d : Fin m → ℕ := fun i => (μ i.castSucc - μ (Fin.last m)).toNat
    have hd_cast : ∀ i : Fin m, (d i : ℤ) = μ i.castSucc - μ (Fin.last m) := fun i => by
      have hge : 0 ≤ μ i.castSucc - μ (Fin.last m) := by linarith [hμ (Fin.le_last i.castSucc)]
      exact Int.toNat_of_nonneg hge
    let embK : K p m → K p (m + 1) := fun x =>
      ⟨emb x.val, by
        have hk_iff := mem_K_iff.mp x.property
        refine mem_K_iff.mpr ⟨fun r s => ?_, fun r s => ?_⟩
        · change ‖embM x.val.val r s‖ ≤ 1
          induction r using Fin.lastCases with
          | last => induction s using Fin.lastCases <;> simp [embM]
          | cast r => induction s using Fin.lastCases with
            | last => simp [embM]
            | cast s => simpa [embM] using hk_iff.1 r s
        · have hinv : (emb x.val)⁻¹ = emb x.val⁻¹ := by
            apply inv_eq_of_mul_eq_one_right
            apply Units.ext
            rw [Units.val_mul, Units.val_one, coe_emb, coe_emb, embM, embM, Local.blk_mul, ← Local.blk_one]
            simp
          rw [hinv]
          change ‖embM (x.val⁻¹).val r s‖ ≤ 1
          induction r using Fin.lastCases with
          | last => induction s using Fin.lastCases <;> simp [embM]
          | cast r => induction s using Fin.lastCases with
            | last => simp [embM]
            | cast s => simpa [embM] using hk_iff.2 r s⟩
    let colUK : ∀ (w : Fin m → ℚ_[p]), (∀ i, ‖w i‖ ≤ 1) → K p (m + 1) := fun w hw =>
      ⟨colU (p := p) w, by
        have hdet : (colU (p := p) w).val.det = 1 := by
          rw [coe_colU]
          have htr : (Local.colM w).IsUpperTriangular := by
            intro r s hrs
            change s < r at hrs
            induction r using Fin.lastCases with
            | last => induction s using Fin.lastCases with
              | last => exact absurd hrs (lt_irrefl _)
              | cast s => simp [Local.colM]
            | cast r => induction s using Fin.lastCases with
              | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
              | cast s => simp [Local.colM, (Fin.castSucc_lt_castSucc_iff.mp hrs).ne']
          rw [det_of_isUpperTriangular htr]
          refine prod_eq_one fun r _ => ?_
          induction r using Fin.lastCases <;> simp [Local.colM]
        refine mem_K_of_det (fun r s => ?_) (by rw [hdet, norm_one])
        rw [coe_colU]
        induction r using Fin.lastCases with
        | last => induction s using Fin.lastCases <;> simp [Local.colM]
        | cast r => induction s using Fin.lastCases with
          | last => simpa [Local.colM] using hw r
          | cast s => simp [Local.colM, norm_one_apply_le]⟩
    let repCol : (∀ i : Fin m, Fin (p ^ d i)) → K p (m + 1) := fun a =>
      colUK (fun i => ((a i).val : ℚ_[p])) fun i => by
        exact_mod_cast Padic.norm_int_le_one ((a i).val : ℤ)
    let S : Finset (K p (m + 1)) :=
      (S' ×ˢ (univ : Finset (∀ i : Fin m, Fin (p ^ d i)))).image fun q => embK q.1 * repCol q.2
    refine ⟨S, ?_, fun u hu => ?_⟩
    · have hcard : S.card ≤ S'.card * ∏ i : Fin m, p ^ d i := by
        calc S.card ≤ (S' ×ˢ (univ : Finset (∀ i : Fin m, Fin (p ^ d i)))).card := Finset.card_image_le
          _ = S'.card * Fintype.card (∀ i : Fin m, Fin (p ^ d i)) := by rw [Finset.card_product, Finset.card_univ]
          _ = S'.card * ∏ i : Fin m, p ^ d i := by simp [Fintype.card_pi]
      have hcardR : (S.card : ℝ) ≤ (S'.card : ℝ) * ∏ i : Fin m, (p : ℝ) ^ d i := by
        exact_mod_cast hcard
      have hmod_rel : (modChar p (m + 1) (pD μ))⁻¹ =
          (modChar p m (pD μ'))⁻¹ * ∏ i : Fin m, (p : ℝ) ^ d i := by
        have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
        rw [modChar_pD, modChar_pD, ← _root_.zpow_neg, ← _root_.zpow_neg]
        have hprod_d : ∏ i : Fin m, (p : ℝ) ^ d i = (p : ℝ) ^ (∑ i : Fin m, (d i : ℤ)) := by
          simp_rw [← zpow_natCast]
          exact prod_zpow_eq_zpow_sum univ hp _
        rw [hprod_d, ← zpow_add₀ hp]
        congr 1
        rw [Fin.sum_univ_castSucc, neg_add, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
        have h1 : ∀ i : Fin m,
            -(-((((m + 1 : ℕ) : ℤ) - 1 - 2 * (i.castSucc.val : ℤ)) * μ i.castSucc)) =
            -(-(((m : ℤ) - 1 - 2 * (i.val : ℤ)) * μ' i)) + μ i.castSucc := fun i => by
          simp only [μ', Fin.val_castSucc]; push_cast; ring
        have h2 : -(-((((m + 1 : ℕ) : ℤ) - 1 - 2 * ((Fin.last m).val : ℤ)) * μ (Fin.last m))) =
            -(m : ℤ) * μ (Fin.last m) := by
          simp only [Fin.val_last]; push_cast; ring
        simp_rw [h1, h2, hd_cast]
        rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hmod_rel]
      exact hcardR.trans (mul_le_mul_of_nonneg_right hS'_card
        (prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg p) _))
    · set A : Matrix (Fin m) (Fin m) ℚ_[p] := fun i j => u.val.val i.castSucc j.castSucc
      set v : Fin m → ℚ_[p] := fun i => u.val.val i.castSucc (Fin.last m)
      have hu_blk : u.val.val = Local.blk A v 0 1 := by
        have h1 := (blk_eta u.val.val).symm
        have hc0 : (fun j : Fin m => u.val.val (Fin.last m) j.castSucc) = 0 := by
          funext s
          exact hu.1 (Fin.castSucc_lt_last s)
        have hd1 : u.val.val (Fin.last m) (Fin.last m) = 1 := hu.2 (Fin.last m)
        rw [hc0, hd1] at h1
        exact h1
      have hA_tr : A.IsUpperTriangular := fun i j hij =>
        hu.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hA_diag : ∀ i : Fin m, A i i = 1 := fun i => hu.2 i.castSucc
      have hA_det : A.det = 1 := by
        rw [det_of_isUpperTriangular hA_tr]
        exact prod_eq_one fun i _ => hA_diag i
      let u'G : G p m := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr (by rw [hA_det]; exact one_ne_zero))
      have hu'K : u'G ∈ K p m :=
        mem_K_of_det (fun i j => (mem_K_iff.mp u.property).1 i.castSucc j.castSucc)
          (by change ‖A.det‖ = 1; rw [hA_det, norm_one])
      let u' : K p m := ⟨u'G, hu'K⟩
      have hu'_U : IsUnitUpperK u' := ⟨hA_tr, hA_diag⟩
      obtain ⟨r', hr'S', hr'h⟩ := hS'_cov u' hu'_U
      let h' : K p m := r'⁻¹ * u'
      have hu'_eq : u' = r' * h' := by dsimp [h']; group
      let w : Fin m → ℚ_[p] := (u'.val⁻¹).val *ᵥ v
      have hw_le : ∀ i : Fin m, ‖w i‖ ≤ 1 := fun i => by
        dsimp only [w, mulVec, dotProduct]
        refine norm_sum_le' _ _ zero_le_one fun l _ => ?_
        rw [norm_mul]
        calc ‖(u'.val⁻¹).val i l‖ * ‖v l‖ ≤ 1 * 1 :=
              mul_le_mul ((mem_K_iff.mp u'.property).2 i l)
                ((mem_K_iff.mp u.property).1 l.castSucc (Fin.last m)) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      let w' : Fin m → ℚ_[p] := h'.val.val *ᵥ w
      have hw'_le : ∀ i : Fin m, ‖w' i‖ ≤ 1 := fun i => by
        dsimp only [w', mulVec, dotProduct]
        refine norm_sum_le' _ _ zero_le_one fun l _ => ?_
        rw [norm_mul]
        calc ‖h'.val.val i l‖ * ‖w l‖ ≤ 1 * 1 :=
              mul_le_mul ((mem_K_iff.mp h'.property).1 i l) (hw_le l) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have happrox : ∀ i : Fin m, ∃ a : Fin (p ^ d i),
          ‖w' i - (a.val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(d i : ℤ)) := fun i =>
        padic_trunc_approx (d i) (w' i) (hw'_le i)
      let a : ∀ i : Fin m, Fin (p ^ d i) := fun i => (happrox i).choose
      have ha_spec : ∀ i : Fin m, ‖w' i - ((a i).val : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(d i : ℤ)) :=
        fun i => (happrox i).choose_spec
      let rem : Fin m → ℚ_[p] := fun i => w' i - ((a i).val : ℚ_[p])
      have hrem_le : ∀ i : Fin m, ‖rem i‖ ≤ 1 := fun i =>
        (ha_spec i).trans (bnd_le_one (d i))
      let r : K p (m + 1) := embK r' * repCol a
      have hrS : r ∈ S := Finset.mem_image.mpr ⟨(r', a), Finset.mem_product.mpr ⟨hr'S', mem_univ a⟩, rfl⟩
      have hdecomp : u = r * (colUK rem hrem_le * embK h') := by
        apply Subtype.ext; apply Units.ext
        rw [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_mul, Units.val_mul,
          Subgroup.coe_mul, Units.val_mul, hu_blk]
        change Local.blk A v 0 1 =
          Local.blk r'.val.val 0 0 1 * Local.colM (fun i => ((a i).val : ℚ_[p])) *
            (Local.colM rem * Local.blk h'.val.val 0 0 1)
        simp only [Local.colM]
        rw [Local.blk_mul, Local.blk_mul, Local.blk_mul]
        have hrl : r'.val.val * h'.val.val = A := by
          have := congrArg (fun x : K p m => x.val.val) hu'_eq
          exact this.symm
        have hvec : r'.val.val *ᵥ ((fun i => ((a i).val : ℚ_[p])) + rem) = v := by
          have hsum : (fun i => ((a i).val : ℚ_[p])) + rem = w' := by
            funext i; simp [rem]
          rw [hsum]
          dsimp only [w', w]
          rw [Matrix.mulVec_mulVec, hrl, Matrix.mulVec_mulVec]
          have hinv : A * (u'.val⁻¹).val = 1 := u'G.val_inv
          rw [hinv, one_mulVec]
        simp [hrl, ← Matrix.mulVec_add, add_comm rem, hvec]
      have hrem_stab : colUK rem hrem_le ∈ cartanStab (p := p) μ := by
        rw [cartanStab_mem_iff hμ]
        intro r s hrs
        change ‖Local.colM rem r s‖ ≤ (p : ℝ) ^ (-(μ r - μ s))
        induction r using Fin.lastCases with
        | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
        | cast r => induction s using Fin.lastCases with
          | last =>
            have hEntry : Local.colM rem r.castSucc (Fin.last m) = rem r := by simp [Local.colM]
            rw [hEntry, ← hd_cast r]
            exact ha_spec r
          | cast s =>
            have hne : r ≠ s := (Fin.castSucc_lt_castSucc_iff.mp hrs).ne
            simp [Local.colM, hne, (bnd_pos _).le]
      have hemb_stab : embK h' ∈ cartanStab (p := p) μ := by
        rw [cartanStab_mem_iff hμ]
        intro r s hrs
        change ‖embM h'.val.val r s‖ ≤ (p : ℝ) ^ (-(μ r - μ s))
        induction r using Fin.lastCases with
        | last => exact absurd hrs (not_lt.mpr (Fin.le_last _))
        | cast r => induction s using Fin.lastCases with
          | last => simp [embM, (bnd_pos _).le]
          | cast s =>
            simpa [embM] using (cartanStab_mem_iff hμ' h').mp hr'h r s
              (Fin.castSucc_lt_castSucc_iff.mp hrs)
      refine ⟨r, hrS, ?_⟩
      have heq : r⁻¹ * u = colUK rem hrem_le * embK h' := by rw [hdecomp]; group
      rw [heq]
      exact (cartanStab (p := p) μ).mul_mem hrem_stab hemb_stab

theorem dcosetVol_le {μ : Fin n → ℤ} (hμ : Antitone μ) :
    (dcosetVol p n μ : ℝ) ≤ (p : ℝ) ^ (n * n) * (modChar p n (pD μ))⁻¹ := by
  classical
  obtain ⟨T, hT_card, hT_cov⟩ := K1_cover (p := p) (n := n)
  obtain ⟨S, hS_card, hS_cov⟩ := upper_unip_cover (p := p) n μ hμ
  have hsurj : Function.Surjective
      (fun q : {x // x ∈ T ×ˢ S} =>
        ((q.val.1 * q.val.2 : K p n) : K p n ⧸ cartanStab (p := p) μ)) := by
    intro c
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨t, htT, htk⟩ := hT_cov k
    obtain ⟨u, l, huU, hlL, hEq⟩ := K1_decomp n (t⁻¹ * k) htk
    obtain ⟨r, hrS, hru⟩ := hS_cov u huU
    have hl_stab : l ∈ cartanStab (p := p) μ := by
      rw [cartanStab_mem_iff hμ]
      intro i j hij
      rw [hlL i j hij, norm_zero]
      exact (bnd_pos _).le
    refine ⟨⟨(t, r), Finset.mem_product.mpr ⟨htT, hrS⟩⟩, ?_⟩
    rw [QuotientGroup.eq]
    have h1 : (t * r)⁻¹ * k = (r⁻¹ * u) * l := by
      calc (t * r)⁻¹ * k = r⁻¹ * (t⁻¹ * k) := by group
        _ = r⁻¹ * (u * l) := by rw [hEq]
        _ = (r⁻¹ * u) * l := by group
    rw [h1]
    exact (cartanStab (p := p) μ).mul_mem hru hl_stab
  have hle : Nat.card (K p n ⧸ cartanStab (p := p) μ) ≤ Nat.card {x // x ∈ T ×ˢ S} :=
    Nat.card_le_card_of_surjective _ hsurj
  have hcard_ts : Nat.card {x // x ∈ T ×ˢ S} = T.card * S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product]
  have hvol_nat : dcosetVol p n μ ≤ T.card * S.card := by
    unfold dcosetVol Subgroup.index
    rwa [hcard_ts] at hle
  have hvol_R : (dcosetVol p n μ : ℝ) ≤ (T.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hvol_nat
  have hT_R : (T.card : ℝ) ≤ (p : ℝ) ^ (n * n) := by exact_mod_cast hT_card
  exact hvol_R.trans (mul_le_mul hT_R hS_card (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) _))

theorem dcosetK_eq_iUnion_cosets (μ : Fin n → ℤ) :
    dcosetK p n μ =
      ⋃ q : K p n ⧸ cartanStab (p := p) μ,
        (fun k : K p n => q.out.val * pD μ * k.val) '' Set.univ := by
  ext x
  simp only [dcosetK, dcoset, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    let q : K p n ⧸ cartanStab (p := p) μ := QuotientGroup.mk ⟨k₁, hk₁⟩
    have hrel : q.out⁻¹ * ⟨k₁, hk₁⟩ ∈ cartanStab (p := p) μ := by
      rw [← QuotientGroup.eq]
      exact QuotientGroup.out_eq' q
    let s : G p n := (pD μ)⁻¹ * (q.out.val⁻¹ * k₁) * pD μ
    have hsK : s ∈ K p n := hrel
    refine ⟨q, ⟨s * k₂, (K p n).mul_mem hsK hk₂⟩, ?_⟩
    dsimp only [s]
    group
  · rintro ⟨q, k, rfl⟩
    exact ⟨q.out.val, q.out.property, k.val, k.property, rfl⟩

abbrev DomWeight (n : ℕ) :=
  { μ : Fin n → ℤ // Antitone μ ∧ ∀ h : 0 < n, μ ⟨0, h⟩ = 0 }

def domWeightEquiv (n : ℕ) : DomWeight n ≃ (Fin (n - 1) → ℕ) where
  toFun μ k := (μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩).toNat
  invFun d :=
    ⟨fun i => -(∑ k : Fin (n - 1), if k.val < i.val then (d k : ℤ) else 0),
      by
        intro i j hij
        simp only [neg_le_neg_iff]
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le h1 hij) h2
        · exact Int.natCast_nonneg _
        · exact le_rfl,
      by
        intro h
        have hzero : ∀ k : Fin (n - 1), ¬ k.val < (⟨0, h⟩ : Fin n).val := fun k => by simp
        simp [hzero]⟩
  left_inv μ := by
    apply Subtype.ext
    funext i
    have hrec : ∀ (r : ℕ) (hr : r < n),
        -(∑ k : Fin (n - 1), if k.val < r then
          ((μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩).toNat : ℤ) else 0) =
        μ.val ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr
        have h0 : ∀ k : Fin (n - 1), ¬ k.val < 0 := fun k => by omega
        simp [h0, μ.property.2 hr]
      | succ r ihr =>
        intro hr
        have hr' : r < n := by omega
        let kr : Fin (n - 1) := ⟨r, by omega⟩
        have hsum_split :
            (∑ k : Fin (n - 1), if k.val < r + 1 then
              ((μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩).toNat : ℤ) else 0) =
            (∑ k : Fin (n - 1), if k.val < r then
              ((μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩).toNat : ℤ) else 0) +
            ((μ.val ⟨r, hr'⟩ - μ.val ⟨r + 1, hr⟩).toNat : ℤ) := by
          rw [← add_sum_erase _ _ (mem_univ kr)]
          conv_rhs => rw [← add_sum_erase _ _ (mem_univ kr)]
          have hlt1 : kr.val < r + 1 := by simp [kr]
          have hlt2 : ¬ kr.val < r := by simp [kr]
          rw [ite_eq_left hlt1, ite_eq_right hlt2, zero_add]
          have hrest :
              ∑ k ∈ univ.erase kr, (if k.val < r + 1 then
                ((μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩).toNat : ℤ) else 0) =
              ∑ k ∈ univ.erase kr, (if k.val < r then
                ((μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩).toNat : ℤ) else 0) := by
            refine sum_congr rfl fun k hk => ?_
            have hne : k.val ≠ r := fun h => (mem_erase.mp hk).1 (Fin.ext h)
            have hiff : k.val < r + 1 ↔ k.val < r := by omega
            simp only [hiff]
          rw [hrest, add_comm]
        rw [hsum_split, neg_add, ihr hr']
        have hnn : 0 ≤ μ.val ⟨r, hr'⟩ - μ.val ⟨r + 1, hr⟩ := by
          linarith [μ.property.1 (show (⟨r, hr'⟩ : Fin n) ≤ ⟨r + 1, hr⟩ from Fin.le_def.mpr (by dsimp; omega))]
        rw [Int.toNat_of_nonneg hnn]
        ring
    exact hrec i.val i.isLt
  right_inv d := by
    funext k
    have hsplit :
        (∑ j : Fin (n - 1), if j.val < k.val + 1 then (d j : ℤ) else 0) -
        (∑ j : Fin (n - 1), if j.val < k.val then (d j : ℤ) else 0) = (d k : ℤ) := by
      rw [← sum_sub_distrib, Fintype.sum_eq_single k]
      · simp
      · intro j hj
        have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
        have hiff : j.val < k.val + 1 ↔ j.val < k.val := by omega
        simp [hiff]
    dsimp only
    have hsub : -(∑ j : Fin (n - 1), if j.val < k.val then (d j : ℤ) else 0) -
        -(∑ j : Fin (n - 1), if j.val < k.val + 1 then (d j : ℤ) else 0) = (d k : ℤ) := by
      linarith [hsplit]
    rw [hsub, Int.toNat_natCast]

theorem summable_fin_prod_pow :
    ∀ (m : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
      Summable fun d : Fin m → ℕ => ∏ k : Fin m, r ^ (d k) := by
  intro m
  induction m with
  | zero =>
    intro r _ _
    have h : (fun d : Fin 0 → ℕ => ∏ k : Fin 0, r ^ (d k)) = fun _ => 1 := by
      funext d; exact prod_eq_one fun k _ => k.elim0
    rw [h]
    exact hasSum_fintype _ |>.summable
  | succ m ih =>
    intro r hr0 hr1
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun := fun d => (d 0, fun j => d j.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun d => by
          funext i
          induction i using Fin.cases <;> simp
        right_inv := fun ⟨a, b⟩ => by
          ext
          · simp
          · simp }
    rw [← Equiv.summable_iff e.symm]
    change Summable fun q : ℕ × (Fin m → ℕ) => ∏ k : Fin (m + 1), r ^ (e.symm q k)
    have hfun : (fun q : ℕ × (Fin m → ℕ) => ∏ k : Fin (m + 1), r ^ (e.symm q k)) =
        fun q => r ^ q.1 * ∏ j : Fin m, r ^ (q.2 j) := by
      funext ⟨a, b⟩
      change ∏ k : Fin (m + 1), r ^ (Fin.cons a b k) = _
      rw [Fin.prod_univ_succ]
      simp
    rw [hfun]
    have h1 : Summable fun a : ℕ => r ^ a := summable_geometric_of_lt_one hr0 hr1
    have h2 : Summable fun b : Fin m → ℕ => ∏ j : Fin m, r ^ (b j) := ih hr0 hr1
    have hnn1 : ∀ a : ℕ, 0 ≤ r ^ a := fun a => pow_nonneg hr0 a
    have hnn2 : ∀ b : Fin m → ℕ, 0 ≤ ∏ j : Fin m, r ^ (b j) := fun b =>
      prod_nonneg fun j _ => pow_nonneg hr0 _
    classical
    refine summable_of_sum_le (c := (∑' a : ℕ, r ^ a) * (∑' b : Fin m → ℕ, ∏ j : Fin m, r ^ (b j)))
      (fun q => mul_nonneg (hnn1 q.1) (hnn2 q.2)) fun s => ?_
    have hsub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    calc ∑ q ∈ s, r ^ q.1 * ∏ j : Fin m, r ^ (q.2 j)
        ≤ ∑ q ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), r ^ q.1 * ∏ j : Fin m, r ^ (q.2 j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (hnn1 q.1) (hnn2 q.2)
      _ = (∑ a ∈ s.image Prod.fst, r ^ a) * (∑ b ∈ s.image Prod.snd, ∏ j : Fin m, r ^ (b j)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
      _ ≤ (∑' a : ℕ, r ^ a) * (∑' b : Fin m → ℕ, ∏ j : Fin m, r ^ (b j)) :=
          mul_le_mul (h1.sum_le_tsum _ fun a _ => hnn1 a) (h2.sum_le_tsum _ fun b _ => hnn2 b)
            (sum_nonneg fun b _ => hnn2 b) (tsum_nonneg hnn1)

theorem modChar_pD_le_prod_domWeight (μ : DomWeight n) {θ : ℝ} (hθ : 0 ≤ θ) :
    (modChar p n (pD μ.val)) ^ θ ≤
      ∏ k : Fin (n - 1), ((p : ℝ) ^ (-θ)) ^ (domWeightEquiv n μ k) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsum_eq : ∑ i : Fin n, -(((n : ℤ) - 1 - 2 * (i.val : ℤ)) * μ.val i) =
      -(∑ i : Fin n, ∑ j : Fin n, if i < j then μ.val i - μ.val j else 0) := by
    have hsplit : ∀ i j : Fin n,
        (if i < j then μ.val i - μ.val j else 0) =
        (if i < j then μ.val i else 0) - (if i < j then μ.val j else 0) := fun i j => by
      split_ifs <;> ring
    simp_rw [hsplit, sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j : Fin n => if i < j then μ.val j else 0), ← sum_sub_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (univ.filter fun j : Fin n => i < j).card = n - 1 - i.val := by
      have : univ.filter (fun j : Fin n => i < j) = Ioi i := by ext; simp
      rw [this, Fin.card_Ioi]
    have hc2 : (univ.filter fun j : Fin n => j < i).card = i.val := by
      have : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
      rw [this, Fin.card_Iio]
    rw [hc1, hc2]
    have hi : i.val ≤ n - 1 := by omega
    have hcast : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
    rw [hcast]
    ring
  have hle_sum : (∑ k : Fin (n - 1), (domWeightEquiv n μ k : ℤ)) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then μ.val i - μ.val j else 0 := by
    rw [← Fintype.sum_prod_type']
    let f : Fin (n - 1) → Fin n × Fin n := fun k => (⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)
    have hf_inj : Function.Injective f := fun a b hab => by
      have h1 := congrArg (fun q : Fin n × Fin n => q.1.val) hab
      exact Fin.ext h1
    calc ∑ k : Fin (n - 1), (domWeightEquiv n μ k : ℤ)
        = ∑ k : Fin (n - 1), (if (f k).1 < (f k).2 then μ.val (f k).1 - μ.val (f k).2 else 0) := by
          refine sum_congr rfl fun k _ => ?_
          have hlt : (f k).1 < (f k).2 := Fin.lt_def.mpr (by dsimp [f]; omega)
          rw [ite_eq_left hlt]
          dsimp only [domWeightEquiv, Equiv.coe_fn_mk, f]
          have hnn : 0 ≤ μ.val ⟨k.val, by omega⟩ - μ.val ⟨k.val + 1, by omega⟩ := by
            linarith [μ.property.1 (show (⟨k.val, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ from
              Fin.le_def.mpr (by dsimp; omega))]
          exact Int.toNat_of_nonneg hnn
      _ = ∑ q ∈ univ.image f, (if q.1 < q.2 then μ.val q.1 - μ.val q.2 else 0) :=
          (Finset.sum_image (f := fun q : Fin n × Fin n =>
            if q.1 < q.2 then μ.val q.1 - μ.val q.2 else 0) (g := f) fun _ _ _ _ h => hf_inj h).symm
      _ ≤ ∑ q : Fin n × Fin n, (if q.1 < q.2 then μ.val q.1 - μ.val q.2 else 0) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun q => ?_
          split_ifs with h
          · linarith [μ.property.1 h.le]
          · exact le_rfl
  rw [modChar_pD, hsum_eq, ← Real.rpow_intCast, ← Real.rpow_mul hp.le]
  have hrhs : ∏ k : Fin (n - 1), ((p : ℝ) ^ (-θ)) ^ (domWeightEquiv n μ k) =
      (p : ℝ) ^ (-((∑ k : Fin (n - 1), (domWeightEquiv n μ k : ℤ) : ℤ) : ℝ) * θ) := by
    have h1 : ∀ k : Fin (n - 1),
        ((p : ℝ) ^ (-θ)) ^ (domWeightEquiv n μ k) =
          (p : ℝ) ^ (-((domWeightEquiv n μ k : ℤ) : ℝ) * θ) := fun k => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    simp_rw [h1]
    rw [← Real.rpow_sum_of_pos hp]
    congr 1
    push_cast
    rw [← sum_mul, ← sum_neg_distrib]
  rw [hrhs]
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_p (p := p)).le ?_
  have hle_R : ((∑ k : Fin (n - 1), (domWeightEquiv n μ k : ℤ) : ℤ) : ℝ) ≤
      ((∑ i : Fin n, ∑ j : Fin n, if i < j then μ.val i - μ.val j else 0 : ℤ) : ℝ) := by
    exact_mod_cast hle_sum
  rw [Int.cast_neg]
  nlinarith

theorem XiPadic_cartan_summable {ε : ℝ} (hε : 0 < ε) :
    Summable fun μ : DomWeight n =>
      (dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε) := by
  let δ : ℝ := ε / (4 * (2 + ε))
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hCpos, hC⟩ := XiPadic_decay (p := p) (n := n) hδ
  let θ : ℝ := ε / 4
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let r : ℝ := (p : ℝ) ^ (-θ)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hp _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_p (p := p)) (by linarith)
  have hdom_summ : Summable fun μ : DomWeight n =>
      ((p : ℝ) ^ (n * n) * C ^ (2 + ε)) *
        ∏ k : Fin (n - 1), r ^ (domWeightEquiv n μ k) := by
    refine Summable.mul_left _ ?_
    exact (summable_fin_prod_pow (n - 1) hr0 hr1).comp_injective (domWeightEquiv n).injective
  refine Summable.of_nonneg_of_le (fun μ => mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (XiPadic_nonneg _) _)) (fun μ => ?_) hdom_summ
  have hvol := dcosetVol_le (p := p) μ.property.1
  have hXi := hC μ.val μ.property.1
  have hmc_pos : 0 < modChar p n (pD μ.val) := modChar_pos _
  have hXi_pow : (XiPadic p n (pD μ.val)) ^ (2 + ε) ≤
      C ^ (2 + ε) * (modChar p n (pD μ.val)) ^ (((1 : ℝ) / 2 - δ) * (2 + ε)) := by
    calc (XiPadic p n (pD μ.val)) ^ (2 + ε)
        ≤ (C * (modChar p n (pD μ.val)) ^ ((1 : ℝ) / 2 - δ)) ^ (2 + ε) :=
          Real.rpow_le_rpow (XiPadic_nonneg _) hXi (by linarith)
      _ = C ^ (2 + ε) * ((modChar p n (pD μ.val)) ^ ((1 : ℝ) / 2 - δ)) ^ (2 + ε) :=
          Real.mul_rpow hCpos.le (Real.rpow_nonneg hmc_pos.le _)
      _ = C ^ (2 + ε) * (modChar p n (pD μ.val)) ^ (((1 : ℝ) / 2 - δ) * (2 + ε)) := by
          rw [← Real.rpow_mul hmc_pos.le]
  have hexp : -1 + ((1 : ℝ) / 2 - δ) * (2 + ε) = θ := by
    dsimp only [δ, θ]
    have hne : (2 + ε : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  calc (dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε)
      ≤ ((p : ℝ) ^ (n * n) * (modChar p n (pD μ.val))⁻¹) *
          (C ^ (2 + ε) * (modChar p n (pD μ.val)) ^ (((1 : ℝ) / 2 - δ) * (2 + ε))) :=
        mul_le_mul hvol hXi_pow (Real.rpow_nonneg (XiPadic_nonneg _) _)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (inv_nonneg.mpr hmc_pos.le))
    _ = ((p : ℝ) ^ (n * n) * C ^ (2 + ε)) *
          ((modChar p n (pD μ.val)) ^ (-1 : ℝ) *
            (modChar p n (pD μ.val)) ^ (((1 : ℝ) / 2 - δ) * (2 + ε))) := by
        rw [Real.rpow_neg_one]; ring
    _ = ((p : ℝ) ^ (n * n) * C ^ (2 + ε)) * (modChar p n (pD μ.val)) ^ θ := by
        rw [← Real.rpow_add hmc_pos, hexp]
    _ ≤ ((p : ℝ) ^ (n * n) * C ^ (2 + ε)) * ∏ k : Fin (n - 1), r ^ (domWeightEquiv n μ k) :=
        mul_le_mul_of_nonneg_left (modChar_pD_le_prod_domWeight μ hθ.le)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (Real.rpow_nonneg hCpos.le _))

theorem Z_isClosed : IsClosed (Z (p := p) (n := n) : Set (G p n)) := by
  have heq : (Z (p := p) (n := n) : Set (G p n)) =
      (⋂ (i : Fin n) (j : Fin n), if i ≠ j then {g : G p n | g.val i j = 0} else Set.univ) ∩
      (⋂ (i : Fin n) (j : Fin n), {g : G p n | g.val i i = g.val j j}) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · split_ifs with h
        · change (z.val • (1 : Mat p n)) i j = 0
          simp [h]
        · trivial
      · change (z.val • (1 : Mat p n)) i i = (z.val • (1 : Mat p n)) j j
        simp
    · rintro ⟨hoff, hdiag⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨1, Units.ext (by ext i; exact i.elim0)⟩
      · let i0 : Fin n := ⟨0, hn⟩
        let c : ℚ_[p] := g.val i0 i0
        have hc : c ≠ 0 := by
          intro hc0
          apply det_ne_zero_GL g
          refine det_eq_zero_of_row_eq_zero i0 fun j => ?_
          by_cases h : i0 = j
          · subst h; exact hc0
          · have := hoff i0 j
            simpa [h] using this
        refine ⟨Units.mk0 c hc, Units.ext ?_⟩
        ext i j
        change (c • (1 : Mat p n)) i j = g.val i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          exact hdiag i0 i
        · simp only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero]
          have h0 := hoff i j
          simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h0
          exact h0.symm
  rw [heq]
  have hval_c : Continuous fun g : G p n => g.val := Units.continuous_val
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    split_ifs
    · exact isClosed_eq ((continuous_apply_apply i j).comp hval_c) continuous_const
    · exact isClosed_univ
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq ((continuous_apply_apply i i).comp hval_c)
      ((continuous_apply_apply j j).comp hval_c)

def XiPadicQuot (p n : ℕ) [Fact p.Prime] : G p n ⧸ Z (p := p) (n := n) → ℝ :=
  Quotient.lift (XiPadic p n) fun a b hab => by
    have hmem : a⁻¹ * b ∈ Z (p := p) (n := n) := QuotientGroup.leftRel_apply.mp hab
    have hba : b = (a⁻¹ * b) * a := by
      obtain ⟨z, hze⟩ := hmem
      calc b = a * (a⁻¹ * b) := by group
        _ = a * scalarGL z := by rw [← hze]
        _ = scalarGL z * a := (scalarGL_comm z a).symm
        _ = (a⁻¹ * b) * a := by rw [hze]
    rw [hba, XiPadic_central hmem]

theorem XiPadicQuot_mk (g : G p n) :
    XiPadicQuot p n (QuotientGroup.mk g) = XiPadic p n g := rfl

theorem XiPadicQuot_pos (x : G p n ⧸ Z (p := p) (n := n)) : 0 < XiPadicQuot p n x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact XiPadic_pos g

theorem XiPadicQuot_continuous : Continuous (XiPadicQuot p n) :=
  Continuous.quotient_lift XiPadic_continuous _

theorem quot_cartan_cover :
    ⋃ μ : DomWeight n,
      (QuotientGroup.mk : G p n → G p n ⧸ Z (p := p) (n := n)) '' dcosetK p n μ.val = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k₁, hk₁, k₂, hk₂, μ₀, hanti, rfl⟩ := cartan_antitone g
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨μ₀, hanti, fun h => absurd h (lt_irrefl 0)⟩,
      k₁ * pD μ₀ * k₂, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
  · let m0 : ℤ := μ₀ ⟨0, hn⟩
    let μ : DomWeight n :=
      ⟨fun i => μ₀ i - m0, fun a b hab => by linarith [hanti hab], fun _ => sub_self m0⟩
    let zu : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ m0) (zpow_ne_zero m0 p_ne_zero')
    let z : G p n := scalarGL (p := p) (n := n) zu
    have hzZ : z ∈ Z (p := p) (n := n) := ⟨zu, rfl⟩
    have hpD_eq : pD (p := p) μ₀ = z * pD μ.val := by
      apply Units.ext
      ext i j
      rw [Units.val_mul, coe_pD, coe_pD]
      change diagonal (fun i => (p : ℚ_[p]) ^ μ₀ i) i j =
        (((p : ℚ_[p]) ^ m0 • (1 : Mat p n)) * diagonal (fun i => (p : ℚ_[p]) ^ (μ₀ i - m0))) i j
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, smul_eq_mul, ← zpow_add₀ p_ne_zero']
        congr 1; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    refine ⟨μ, k₁ * pD μ.val * k₂, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, ?_⟩
    rw [QuotientGroup.eq]
    have hz_comm : ∀ x : G p n, z * x = x * z := fun x => scalarGL_comm zu x
    have hmul : (k₁ * pD μ.val * k₂)⁻¹ * (k₁ * pD μ₀ * k₂) = z := by
      rw [hpD_eq]
      calc (k₁ * pD μ.val * k₂)⁻¹ * (k₁ * (z * pD μ.val) * k₂)
          = (k₁ * pD μ.val * k₂)⁻¹ * (z * (k₁ * pD μ.val * k₂)) := by
              rw [← mul_assoc k₁ z, ← hz_comm k₁]; group
        _ = (k₁ * pD μ.val * k₂)⁻¹ * (k₁ * pD μ.val * k₂) * z := by
              rw [hz_comm (k₁ * pD μ.val * k₂)]; group
        _ = z := by group
    rw [hmul]
    exact hzZ

theorem XiPadicQuot_integrable
    [MeasurableSpace (G p n ⧸ Z (p := p) (n := n))]
    [BorelSpace (G p n ⧸ Z (p := p) (n := n))]
    (ν : Measure (G p n ⧸ Z (p := p) (n := n)))
    [IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => (XiPadicQuot p n x) ^ (2 + ε)) ν := by
  let f : G p n ⧸ Z (p := p) (n := n) → ℝ := fun x => (XiPadicQuot p n x) ^ (2 + ε)
  have hf_cont : Continuous f :=
    XiPadicQuot_continuous.rpow_const fun x => Or.inl (XiPadicQuot_pos x).ne'
  have hf_nn : ∀ x, 0 ≤ f x := fun x => Real.rpow_nonneg (XiPadicQuot_pos x).le _
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq : (fun x => ‖f x‖ₑ) = fun x => ENNReal.ofReal (f x) := by
    funext x
    rw [Real.enorm_eq_ofReal (hf_nn x)]
  rw [hnorm_eq]
  let mk : G p n → G p n ⧸ Z (p := p) (n := n) := QuotientGroup.mk
  let Kbar : Set (G p n ⧸ Z (p := p) (n := n)) := mk '' (K p n : Set (G p n))
  have hKbar_comp : IsCompact Kbar :=
    (isCompact_iff_compactSpace.mpr (compactK (p := p) (n := n))).image continuous_quot_mk
  have hKbar_fin : ν Kbar < ⊤ := hKbar_comp.measure_lt_top
  have hmeas_dcoset : ∀ μ : Fin n → ℤ,
      ν (mk '' dcosetK p n μ) ≤ (dcosetVol p n μ : ENNReal) * ν Kbar := by
    intro μ
    have : Finite (K p n ⧸ cartanStab (p := p) μ) := finite_quot_cartanStab μ
    let : Fintype (K p n ⧸ cartanStab (p := p) μ) := Fintype.ofFinite _
    have hsub : mk '' dcosetK p n μ ⊆
        ⋃ q : K p n ⧸ cartanStab (p := p) μ, (mk (q.out.val * pD μ) * ·) '' Kbar := by
      rintro _ ⟨g, hg, rfl⟩
      rw [dcosetK_eq_iUnion_cosets] at hg
      obtain ⟨_, ⟨q, rfl⟩, k, -, rfl⟩ := hg
      refine Set.mem_iUnion.mpr ⟨q, mk k.val, ⟨k.val, k.property, rfl⟩, ?_⟩
      change mk (q.out.val * pD μ) * mk k.val = mk (q.out.val * pD μ * k.val)
      rfl
    have htrans : ∀ a : G p n ⧸ Z (p := p) (n := n), ν ((a * ·) '' Kbar) = ν Kbar := by
      intro a
      have hpre : (a⁻¹ * ·) ⁻¹' Kbar = (a * ·) '' Kbar := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy => ⟨a⁻¹ * y, hy, by group⟩, fun ⟨z, hz, hy⟩ => by simpa [← hy] using hz⟩
      rw [← hpre, measure_preimage_mul]
    calc ν (mk '' dcosetK p n μ)
        ≤ ν (⋃ q : K p n ⧸ cartanStab (p := p) μ, (mk (q.out.val * pD μ) * ·) '' Kbar) :=
          measure_mono hsub
      _ ≤ ∑' q : K p n ⧸ cartanStab (p := p) μ, ν ((mk (q.out.val * pD μ) * ·) '' Kbar) :=
          measure_iUnion_le _
      _ = ∑' _ : K p n ⧸ cartanStab (p := p) μ, ν Kbar := by simp_rw [htrans]
      _ = (dcosetVol p n μ : ENNReal) * ν Kbar := by
          rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul]
          congr 1
          unfold dcosetVol Subgroup.index
          rw [Nat.card_eq_fintype_card]
  have : Countable (DomWeight n) := (domWeightEquiv n).countable_iff.mpr inferInstance
  have hstep : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤
      ∑' μ : DomWeight n, ∫⁻ x in mk '' dcosetK p n μ.val, ENNReal.ofReal (f x) ∂ν := by
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂ν
        = ∫⁻ x in Set.univ, ENNReal.ofReal (f x) ∂ν := (setLIntegral_univ _).symm
      _ = ∫⁻ x in ⋃ μ : DomWeight n, mk '' dcosetK p n μ.val, ENNReal.ofReal (f x) ∂ν := by
          rw [quot_cartan_cover]
      _ ≤ ∑' μ : DomWeight n, ∫⁻ x in mk '' dcosetK p n μ.val, ENNReal.ofReal (f x) ∂ν :=
          lintegral_iUnion_le _ _
  have hterm : ∀ μ : DomWeight n,
      ∫⁻ x in mk '' dcosetK p n μ.val, ENNReal.ofReal (f x) ∂ν ≤
        ν Kbar * ENNReal.ofReal ((dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε)) := by
    intro μ
    have hconst : ∀ x ∈ mk '' dcosetK p n μ.val,
        ENNReal.ofReal (f x) = ENNReal.ofReal ((XiPadic p n (pD μ.val)) ^ (2 + ε)) := by
      rintro _ ⟨g, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
      dsimp only [f]
      rw [XiPadicQuot_mk, XiPadic_biInv hk₁ hk₂]
    calc ∫⁻ x in mk '' dcosetK p n μ.val, ENNReal.ofReal (f x) ∂ν
        ≤ ∫⁻ _ in mk '' dcosetK p n μ.val,
            ENNReal.ofReal ((XiPadic p n (pD μ.val)) ^ (2 + ε)) ∂ν := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' (by
            have hcomp : IsCompact (mk '' dcosetK p n μ.val) := by
              have hdc : IsCompact (dcosetK p n μ.val) := by
                have : Finite (K p n ⧸ cartanStab (p := p) μ.val) := finite_quot_cartanStab μ.val
                rw [dcosetK_eq_iUnion_cosets]
                exact isCompact_iUnion fun q =>
                  isCompact_univ.image (continuous_const.mul continuous_subtype_val)
              exact hdc.image continuous_quot_mk
            have : IsClosed (Z (p := p) (n := n) : Set (G p n)) := Z_isClosed
            exact hcomp.isClosed.measurableSet)]
          exact Eventually.of_forall fun x hx => (hconst x hx).le
      _ = ENNReal.ofReal ((XiPadic p n (pD μ.val)) ^ (2 + ε)) * ν (mk '' dcosetK p n μ.val) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((XiPadic p n (pD μ.val)) ^ (2 + ε)) *
            ((dcosetVol p n μ.val : ENNReal) * ν Kbar) := by
          gcongr; exact hmeas_dcoset μ.val
      _ = ν Kbar * (ENNReal.ofReal (dcosetVol p n μ.val : ℝ) *
            ENNReal.ofReal ((XiPadic p n (pD μ.val)) ^ (2 + ε))) := by
          rw [ENNReal.ofReal_natCast]; ring
      _ = ν Kbar * ENNReal.ofReal ((dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hsum_fin : ∑' μ : DomWeight n,
      ENNReal.ofReal ((dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun μ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (XiPadic_nonneg _) _))
      (XiPadic_cartan_summable hε)]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂ν
      ≤ ∑' μ : DomWeight n, ∫⁻ x in mk '' dcosetK p n μ.val, ENNReal.ofReal (f x) ∂ν := hstep
    _ ≤ ∑' μ : DomWeight n,
          ν Kbar * ENNReal.ofReal ((dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε)) :=
        ENNReal.tsum_le_tsum hterm
    _ = ν Kbar * ∑' μ : DomWeight n,
          ENNReal.ofReal ((dcosetVol p n μ.val : ℝ) * (XiPadic p n (pD μ.val)) ^ (2 + ε)) :=
        ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top hKbar_fin hsum_fin

end Selberg.Induction.PadicModel
