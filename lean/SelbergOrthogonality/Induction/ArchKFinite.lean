module

public import SelbergOrthogonality.Automorphic.Measure.Iwasawa
public import SelbergOrthogonality.Automorphic.Arch.CasK
public import SelbergOrthogonality.Automorphic.Arch.ParamSmooth
public import SelbergOrthogonality.Automorphic.Reduce.Kfin
public import SelbergOrthogonality.Automorphic.Cusp.ConstantTerm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

open MeasureTheory Measure Filter Topology Finset Matrix Set
open scoped ContDiff InnerProductSpace ENNReal NNReal
open Selberg.Automorphic.Measure Selberg.Automorphic.Arch Selberg.Automorphic.Reduce

namespace Selberg.Induction.ArchKFinite

section PolyKernel

variable {n : ℕ}

theorem ksub_entry_sq_sum (k : Ksub n) (j : Fin n) :
    ∑ i : Fin n, (k.1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 = 1 := by
  have h := congrFun (congrFun (show (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * k.1 = 1 from k.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa [Matrix.transpose_apply, sq] using h

theorem ksub_entry_abs_le_one (k : Ksub n) (i j : Fin n) :
    |(k.1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
  have hsq : (k.1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 ≤ 1 := by
    rw [← ksub_entry_sq_sum k j]
    exact Finset.single_le_sum (f := fun a : Fin n => (k.1 : Matrix (Fin n) (Fin n) ℝ) a j ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith

theorem frob_sub_one_sq (k : Ksub n) :
    ∑ i : Fin n, ∑ j : Fin n,
      ((k.1 : Matrix (Fin n) (Fin n) ℝ) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 =
      2 * ((n : ℝ) - Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have h1 : ∀ i j : Fin n,
      ((k.1 : Matrix (Fin n) (Fin n) ℝ) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 =
      (k.1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 -
        2 * ((k.1 : Matrix (Fin n) (Fin n) ℝ) i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
        (1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 := fun i j => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∑ i : Fin n, ∑ j : Fin n, (k.1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 = (n : ℝ) := by
    rw [Finset.sum_comm]
    simp [ksub_entry_sq_sum]
  have s2 : ∑ i : Fin n, ∑ j : Fin n,
      (k.1 : Matrix (Fin n) (Fin n) ℝ) i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Matrix.one_apply_ne (Ne.symm hji), mul_zero]
    · simp
  have s3 : ∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 = (n : ℝ) := by
    have hi : ∀ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j ^ 2 = 1 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Matrix.one_apply_ne (Ne.symm hji), zero_pow (by norm_num)]
      · simp
    simp [hi]
  rw [s1, s2, s3]
  ring

theorem trace_ksub_le (k : Ksub n) : Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ) ≤ (n : ℝ) := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      ((k.1 : Matrix (Fin n) (Fin n) ℝ) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [frob_sub_one_sq] at hnn
  linarith

theorem neg_le_trace_ksub (k : Ksub n) : -(n : ℝ) ≤ Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [Matrix.trace, Matrix.diag]
  calc -(n : ℝ) = ∑ _i : Fin n, (-1 : ℝ) := by simp
    _ ≤ ∑ i : Fin n, (k.1 : Matrix (Fin n) (Fin n) ℝ) i i :=
      Finset.sum_le_sum fun i _ => (abs_le.mp (ksub_entry_abs_le_one k i i)).1

theorem trace_ksub_eq_iff (k : Ksub n) :
    Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) ↔ k = 1 := by
  constructor
  · intro h
    have h0 : ∑ i : Fin n, ∑ j : Fin n,
        ((k.1 : Matrix (Fin n) (Fin n) ℝ) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 = 0 := by
      rw [frob_sub_one_sq, h, sub_self, mul_zero]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)).mp h0
    apply Subtype.ext
    apply Units.ext
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hsub : (k.1 : Matrix (Fin n) (Fin n) ℝ) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 :=
      sq_eq_zero_iff.mp hij
    exact sub_eq_zero.mp hsub
  · rintro rfl
    simp [Matrix.trace]

theorem ksub_inv_val (k : Ksub n) :
    ((k⁻¹ : Ksub n).1 : Matrix (Fin n) (Fin n) ℝ) = (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  change ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = _
  rw [Matrix.coe_units_inv]
  exact Matrix.inv_eq_left_inv k.2

def baseKernel (n : ℕ) (k : Ksub n) : ℝ :=
  if n = 0 then 1
  else ((n : ℝ) + Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ)) / (2 * (n : ℝ))

theorem continuous_baseKernel (n : ℕ) : Continuous (baseKernel n) := by
  unfold baseKernel
  split_ifs
  · exact continuous_const
  · have ht : Continuous fun k : Ksub n => Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ) := by
      simp only [Matrix.trace, Matrix.diag]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_entry i i).comp continuous_subtype_val
    exact (continuous_const.add ht).div_const _

theorem baseKernel_nonneg (n : ℕ) (k : Ksub n) : 0 ≤ baseKernel n k := by
  unfold baseKernel
  split_ifs with h0
  · exact zero_le_one
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact div_nonneg (by linarith [neg_le_trace_ksub k]) (by positivity)

theorem baseKernel_one (n : ℕ) : baseKernel n 1 = 1 := by
  unfold baseKernel
  split_ifs with h0
  · rfl
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have ht : Matrix.trace ((1 : Ksub n).1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
      simp [Matrix.trace]
    rw [ht]
    field_simp
    ring

theorem baseKernel_lt_one_of_ne (n : ℕ) {k : Ksub n} (hk : k ≠ 1) : baseKernel n k < 1 := by
  unfold baseKernel
  split_ifs with h0
  · subst h0
    exfalso
    apply hk
    apply Subtype.ext
    apply Units.ext
    ext i
    exact i.elim0
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hlt : Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ) < (n : ℝ) :=
      lt_of_le_of_ne (trace_ksub_le k) (mt (trace_ksub_eq_iff k).mp hk)
    rw [div_lt_one (by positivity)]
    linarith

def phiMass (n N : ℕ) : ℝ := ∫ k : Ksub n, (baseKernel n k) ^ N ∂haarK n

theorem phiMass_ge_of_lt_one (n N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r < 1) :
    r ^ N * (haarK n {k : Ksub n | r < baseKernel n k}).toReal ≤ phiMass n N := by
  set W : Set (Ksub n) := {k : Ksub n | r < baseKernel n k}
  have hWo : IsOpen W := isOpen_lt continuous_const (continuous_baseKernel n)
  have hf_int : Integrable (fun k : Ksub n => (baseKernel n k) ^ N) (haarK n) :=
    ((continuous_baseKernel n).pow N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ k in W, (r ^ N : ℝ) ∂haarK n ≤ ∫ k in W, (baseKernel n k) ^ N ∂haarK n := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn hWo.measurableSet ?_
    intro k hk
    exact pow_le_pow_left₀ hr0 (le_of_lt hk) N
  have h2 : ∫ k in W, (baseKernel n k) ^ N ∂haarK n ≤ ∫ k : Ksub n, (baseKernel n k) ^ N ∂haarK n :=
    setIntegral_le_integral hf_int (Eventually.of_forall fun k => pow_nonneg (baseKernel_nonneg n k) N)
  have h3 : ∫ k in W, (r ^ N : ℝ) ∂haarK n = r ^ N * (haarK n W).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  unfold phiMass
  linarith

theorem phiMass_pos (n N : ℕ) : 0 < phiMass n N := by
  set W : Set (Ksub n) := {k : Ksub n | (1 / 2 : ℝ) < baseKernel n k}
  have hWo : IsOpen W := isOpen_lt continuous_const (continuous_baseKernel n)
  have h1W : (1 : Ksub n) ∈ W := by
    show (1 / 2 : ℝ) < baseKernel n 1
    rw [baseKernel_one]
    norm_num
  have hmeas : 0 < (haarK n W).toReal :=
    ENNReal.toReal_pos (hWo.measure_pos (haarK n) ⟨1, h1W⟩).ne' (measure_ne_top (haarK n) W)
  have hle := phiMass_ge_of_lt_one n N (r := 1 / 2) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) N) hmeas) hle

def phiNormConst (n N : ℕ) : ℝ := (phiMass n N)⁻¹

def phiKernel (n N : ℕ) (k : Ksub n) : ℝ := phiNormConst n N * (baseKernel n k) ^ N

def phiKernelC (n N : ℕ) (k : Ksub n) : ℂ := (phiKernel n N k : ℂ)

theorem continuous_phiKernel (n N : ℕ) : Continuous (phiKernel n N) :=
  continuous_const.mul ((continuous_baseKernel n).pow N)

theorem continuous_phiKernelC (n N : ℕ) : Continuous (phiKernelC n N) :=
  Complex.continuous_ofReal.comp (continuous_phiKernel n N)

theorem phiKernel_nonneg (n N : ℕ) (k : Ksub n) : 0 ≤ phiKernel n N k :=
  mul_nonneg (inv_nonneg.mpr (phiMass_pos n N).le) (pow_nonneg (baseKernel_nonneg n k) N)

theorem integral_phiKernel (n N : ℕ) : ∫ k : Ksub n, phiKernel n N k ∂haarK n = 1 := by
  simp only [phiKernel, phiNormConst, integral_const_mul]
  exact inv_mul_cancel₀ (phiMass_pos n N).ne'

theorem integral_phiKernelC (n N : ℕ) : ∫ k : Ksub n, phiKernelC n N k ∂haarK n = 1 := by
  unfold phiKernelC
  have h : ∫ k : Ksub n, ((phiKernel n N k : ℝ) : ℂ) ∂haarK n =
      ((∫ k : Ksub n, phiKernel n N k ∂haarK n : ℝ) : ℂ) := integral_ofReal
  rw [h, integral_phiKernel, Complex.ofReal_one]

theorem exists_geom_bound_phiKernel_outside (n : ℕ) {U : Set (Ksub n)} (hU : U ∈ 𝓝 (1 : Ksub n)) :
    ∃ C > 0, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ N : ℕ, ∀ k ∈ Uᶜ, phiKernel n N k ≤ C * q ^ N := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  by_cases hne : Vᶜ.Nonempty
  · have hVc : IsCompact Vᶜ := (isClosed_compl_iff.mpr hVo).isCompact
    obtain ⟨k₀, hk₀V, hmax⟩ := hVc.exists_isMaxOn hne (continuous_baseKernel n).continuousOn
    have hk₀ne : k₀ ≠ 1 := fun h => hk₀V (h ▸ h1V)
    have hlt : baseKernel n k₀ < 1 := baseKernel_lt_one_of_ne n hk₀ne
    let ρ : ℝ := max (1 / 2) (baseKernel n k₀)
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hρ1 : ρ < 1 := max_lt (by norm_num) hlt
    let r : ℝ := (1 + ρ) / 2
    have hρr : ρ < r := by dsimp [r]; linarith
    have hr0 : 0 < r := lt_trans hρ0 hρr
    have hr1 : r < 1 := by dsimp [r]; linarith
    set W : Set (Ksub n) := {k : Ksub n | r < baseKernel n k}
    have hWo : IsOpen W := isOpen_lt continuous_const (continuous_baseKernel n)
    have h1W : (1 : Ksub n) ∈ W := by
      show r < baseKernel n 1
      rw [baseKernel_one]
      exact hr1
    have hWpos : 0 < (haarK n W).toReal :=
      ENNReal.toReal_pos (hWo.measure_pos (haarK n) ⟨1, h1W⟩).ne' (measure_ne_top (haarK n) W)
    refine ⟨(haarK n W).toReal⁻¹, inv_pos.mpr hWpos, ρ / r, div_nonneg hρ0.le hr0.le,
      (div_lt_one hr0).mpr hρr, fun N k hk => ?_⟩
    have hkV : k ∈ Vᶜ := fun h => hk (hVU h)
    have hbk : baseKernel n k ≤ ρ := (hmax hkV).trans (le_max_right _ _)
    have hmass : r ^ N * (haarK n W).toReal ≤ phiMass n N :=
      phiMass_ge_of_lt_one n N hr0.le hr1
    have hinv : phiNormConst n N ≤ (r ^ N * (haarK n W).toReal)⁻¹ :=
      inv_anti₀ (mul_pos (pow_pos hr0 N) hWpos) hmass
    calc phiKernel n N k = phiNormConst n N * (baseKernel n k) ^ N := rfl
      _ ≤ (r ^ N * (haarK n W).toReal)⁻¹ * ρ ^ N :=
        mul_le_mul hinv (pow_le_pow_left₀ (baseKernel_nonneg n k) hbk N)
          (pow_nonneg (baseKernel_nonneg n k) N) (inv_nonneg.mpr (mul_pos (pow_pos hr0 N) hWpos).le)
      _ = (haarK n W).toReal⁻¹ * (ρ / r) ^ N := by
        have halg : ∀ x y z : ℝ, (x ^ N * y)⁻¹ * z ^ N = y⁻¹ * (z / x) ^ N := fun x y z => by
          rw [mul_inv, div_pow, div_eq_mul_inv]
          ring
        exact halg r (haarK n W).toReal ρ
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, 0, le_rfl, zero_lt_one, fun N k hk => ?_⟩
    exfalso
    have hkV : k ∈ Vᶜ := fun h => hk (hVU h)
    rw [hne] at hkV
    exact hkV

theorem tendsto_phiKernel_outside (n : ℕ) {U : Set (Ksub n)} (hU : U ∈ 𝓝 (1 : Ksub n)) :
    Tendsto (fun N => ∫ k in Uᶜ, phiKernel n N k ∂haarK n) atTop (𝓝 0) := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hC, q, hq0, hq1, hbd⟩ :=
    exists_geom_bound_phiKernel_outside n (hVo.mem_nhds h1V)
  have hVcm : MeasurableSet Vᶜ := (isClosed_compl_iff.mpr hVo).measurableSet
  refine squeeze_zero
    (fun N => setIntegral_nonneg_of_ae (Eventually.of_forall fun k => phiKernel_nonneg n N k))
    (fun N => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C)
  have hint : Integrable (phiKernel n N) (haarK n) :=
    (continuous_phiKernel n N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ k in Uᶜ, phiKernel n N k ∂haarK n ≤ ∫ k in Vᶜ, phiKernel n N k ∂haarK n :=
    setIntegral_mono_set hint.integrableOn
      (Eventually.of_forall fun k => phiKernel_nonneg n N k)
      (Eventually.of_forall fun k hk => fun h => hk (hVU h))
  have h2 : ∫ k in Vᶜ, phiKernel n N k ∂haarK n ≤ ∫ _k in Vᶜ, (C * q ^ N) ∂haarK n :=
    setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp)) hVcm (hbd N)
  have h3 : ∫ _k in Vᶜ, (C * q ^ N) ∂haarK n ≤ C * q ^ N := by
    rw [setIntegral_const, smul_eq_mul]
    have hm : (haarK n Vᶜ).toReal ≤ 1 := by
      have hle1 : haarK n Vᶜ ≤ 1 := by
        simpa [haarK_univ] using measure_mono (μ := haarK n) (Set.subset_univ Vᶜ)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
    have hnn : 0 ≤ C * q ^ N := mul_nonneg hC.le (pow_nonneg hq0 N)
    calc (haarK n Vᶜ).toReal * (C * q ^ N) ≤ 1 * (C * q ^ N) :=
          mul_le_mul_of_nonneg_right hm hnn
      _ = C * q ^ N := one_mul _
  exact (h1.trans h2).trans h3

def polyMono (n : ℕ) {d : ℕ} (idx : Fin d → Fin n × Fin n) (k : Ksub n) : ℂ :=
  ∏ r : Fin d, (((k.1 : Matrix (Fin n) (Fin n) ℝ) (idx r).1 (idx r).2 : ℝ) : ℂ)

def polySpace (n N : ℕ) : Submodule ℂ (Ksub n → ℂ) :=
  Submodule.span ℂ {f | ∃ (d : ℕ) (_ : d ≤ N) (idx : Fin d → Fin n × Fin n), f = polyMono n idx}

theorem finiteDimensional_polySpace (n N : ℕ) : FiniteDimensional ℂ (polySpace n N) := by
  let gen : (Σ d : Fin (N + 1), Fin d.val → Fin n × Fin n) → (Ksub n → ℂ) :=
    fun ⟨d, idx⟩ => polyMono n idx
  have hset : {f : Ksub n → ℂ | ∃ (d : ℕ) (_ : d ≤ N) (idx : Fin d → Fin n × Fin n),
      f = polyMono n idx} = Set.range gen := by
    ext f
    constructor
    · rintro ⟨d, hd, idx, rfl⟩
      exact ⟨⟨⟨d, Nat.lt_succ_of_le hd⟩, idx⟩, rfl⟩
    · rintro ⟨⟨d, idx⟩, rfl⟩
      exact ⟨d.val, Nat.lt_succ_iff.mp d.isLt, idx, rfl⟩
  rw [polySpace, hset]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range gen)

theorem polyMono_mem_polySpace (n N : ℕ) {d : ℕ} (hd : d ≤ N) (idx : Fin d → Fin n × Fin n) :
    polyMono n idx ∈ polySpace n N :=
  Submodule.subset_span ⟨d, hd, idx, rfl⟩

theorem one_mem_polySpace (n N : ℕ) : (fun _ : Ksub n => (1 : ℂ)) ∈ polySpace n N := by
  have e : (fun _ : Ksub n => (1 : ℂ)) = polyMono n (Fin.elim0 : Fin 0 → Fin n × Fin n) := by
    funext k
    simp [polyMono]
  rw [e]
  exact polyMono_mem_polySpace n N (Nat.zero_le N) _

theorem polyMono_mul_polyMono (n : ℕ) {d₁ d₂ : ℕ}
    (idx₁ : Fin d₁ → Fin n × Fin n) (idx₂ : Fin d₂ → Fin n × Fin n) :
    (fun k => polyMono n idx₁ k * polyMono n idx₂ k) =
      polyMono n (Sum.elim idx₁ idx₂ ∘ finSumFinEquiv.symm) := by
  funext k
  unfold polyMono
  rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  simp

theorem polySpace_mul (n N₁ N₂ : ℕ) {f g : Ksub n → ℂ}
    (hf : f ∈ polySpace n N₁) (hg : g ∈ polySpace n N₂) :
    (fun k => f k * g k) ∈ polySpace n (N₁ + N₂) := by
  induction hf using Submodule.span_induction with
  | zero =>
    have e : (fun k : Ksub n => (0 : Ksub n → ℂ) k * g k) = 0 := by funext k; simp
    rw [e]
    exact (polySpace n (N₁ + N₂)).zero_mem
  | mem f₀ hf₀ =>
    obtain ⟨d₁, hd₁, idx₁, rfl⟩ := hf₀
    induction hg using Submodule.span_induction with
    | zero =>
      have e : (fun k : Ksub n => polyMono n idx₁ k * (0 : Ksub n → ℂ) k) = 0 := by funext k; simp
      rw [e]
      exact (polySpace n (N₁ + N₂)).zero_mem
    | mem g₀ hg₀ =>
      obtain ⟨d₂, hd₂, idx₂, rfl⟩ := hg₀
      rw [polyMono_mul_polyMono]
      exact polyMono_mem_polySpace n (N₁ + N₂) (Nat.add_le_add hd₁ hd₂) _
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have e : (fun k => polyMono n idx₁ k * (g₁ + g₂) k) =
          (fun k => polyMono n idx₁ k * g₁ k) + (fun k => polyMono n idx₁ k * g₂ k) := by
        funext k
        simp [mul_add]
      rw [e]
      exact (polySpace n (N₁ + N₂)).add_mem ih₁ ih₂
    | smul c g₁ _ ih =>
      have e : (fun k => polyMono n idx₁ k * (c • g₁) k) =
          c • (fun k => polyMono n idx₁ k * g₁ k) := by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact (polySpace n (N₁ + N₂)).smul_mem c ih
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    have e : (fun k => (f₁ + f₂) k * g k) =
        (fun k => f₁ k * g k) + (fun k => f₂ k * g k) := by
      funext k
      simp [add_mul]
    rw [e]
    exact (polySpace n (N₁ + N₂)).add_mem ih₁ ih₂
  | smul c f₁ _ ih =>
    have e : (fun k => (c • f₁) k * g k) = c • (fun k => f₁ k * g k) := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact (polySpace n (N₁ + N₂)).smul_mem c ih

theorem polySpace_pow (n : ℕ) {f : Ksub n → ℂ} (hf : f ∈ polySpace n 1) (N : ℕ) :
    (fun k => f k ^ N) ∈ polySpace n N := by
  induction N with
  | zero =>
    simpa using one_mem_polySpace n 0
  | succ N ih =>
    have e : (fun k => f k ^ (N + 1)) = fun k => f k ^ N * f k := by
      funext k
      exact pow_succ (f k) N
    rw [e]
    exact polySpace_mul n N 1 ih hf

theorem baseKernelC_mem_polySpace (n : ℕ) :
    (fun k : Ksub n => (baseKernel n k : ℂ)) ∈ polySpace n 1 := by
  unfold baseKernel
  split_ifs with h0
  · simpa using one_mem_polySpace n 1
  · have e : (fun k : Ksub n =>
        ((((n : ℝ) + Matrix.trace (k.1 : Matrix (Fin n) (Fin n) ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)) =
        (((n : ℝ) / (2 * (n : ℝ)) : ℝ) : ℂ) • (fun _ : Ksub n => (1 : ℂ)) +
        (((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) •
          ∑ i : Fin n, polyMono n (fun _ : Fin 1 => (i, i)) := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, polyMono,
        Fintype.prod_unique, Matrix.trace, Matrix.diag]
      push_cast
      ring
    rw [e]
    refine (polySpace n 1).add_mem ((polySpace n 1).smul_mem _ (one_mem_polySpace n 1)) ?_
    refine (polySpace n 1).smul_mem _ ((polySpace n 1).sum_mem fun i _ => ?_)
    exact polyMono_mem_polySpace n 1 le_rfl _

theorem phiKernelC_mem_polySpace (n N : ℕ) : phiKernelC n N ∈ polySpace n N := by
  have e : phiKernelC n N = (phiNormConst n N : ℂ) • (fun k : Ksub n => (baseKernel n k : ℂ) ^ N) := by
    funext k
    simp [phiKernelC, phiKernel]
  rw [e]
  exact (polySpace n N).smul_mem _ (polySpace_pow n (baseKernelC_mem_polySpace n) N)

theorem polySpace_left_inv (n N : ℕ) {f : Ksub n → ℂ} (hf : f ∈ polySpace n N) (h : Ksub n) :
    (fun k => f (h * k)) ∈ polySpace n N := by
  induction hf using Submodule.span_induction with
  | zero => exact (polySpace n N).zero_mem
  | mem f₀ hf₀ =>
    obtain ⟨d, hd, idx, rfl⟩ := hf₀
    have e : (fun k => polyMono n idx (h * k)) =
        ∑ σ : Fin d → Fin n,
          (∏ r : Fin d, (((h.1 : Matrix (Fin n) (Fin n) ℝ) (idx r).1 (σ r) : ℝ) : ℂ)) •
            polyMono n (fun r => (σ r, (idx r).2)) := by
      funext k
      simp only [polyMono, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : ∀ r : Fin d,
          ((((h * k).1 : Matrix (Fin n) (Fin n) ℝ) (idx r).1 (idx r).2 : ℝ) : ℂ) =
          ∑ a : Fin n, (((h.1 : Matrix (Fin n) (Fin n) ℝ) (idx r).1 a : ℝ) : ℂ) *
            (((k.1 : Matrix (Fin n) (Fin n) ℝ) a (idx r).2 : ℝ) : ℂ) := fun r => by
        change (((((h.1 : Matrix (Fin n) (Fin n) ℝ) * (k.1 : Matrix (Fin n) (Fin n) ℝ))
          (idx r).1 (idx r).2 : ℝ) : ℂ)) = _
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul]
      simp_rw [hmul, Fintype.prod_sum, Finset.prod_mul_distrib]
    rw [e]
    exact (polySpace n N).sum_mem fun σ _ =>
      (polySpace n N).smul_mem _ (polyMono_mem_polySpace n N hd _)
  | add f₁ f₂ _ _ ih₁ ih₂ => exact (polySpace n N).add_mem ih₁ ih₂
  | smul c f₁ _ ih => exact (polySpace n N).smul_mem c ih

theorem continuous_of_mem_polySpace {N : ℕ} {Ψ : Ksub n → ℂ} (hΨ : Ψ ∈ polySpace n N) :
    Continuous Ψ := by
  induction hΨ using Submodule.span_induction with
  | zero => exact continuous_const
  | mem ψ hψ =>
    obtain ⟨d, _, idx, rfl⟩ := hψ
    exact continuous_finsetProd _ fun r _ =>
      Complex.continuous_ofReal.comp
        ((continuous_entry (idx r).1 (idx r).2).comp continuous_subtype_val)
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul _ _ _ h1 => exact continuous_const.smul h1

def kOrbitSpan {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : Ksub n → V →ₗ[ℂ] V) (v : V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun k : Ksub n => act k v)

def IsKFinite {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : Ksub n → V →ₗ[ℂ] V) (v : V) : Prop :=
  FiniteDimensional ℂ (kOrbitSpan act v)

def rTrK {E : Type*} [AddCommGroup E] [Module ℂ E] (h : Ksub n) :
    (Ksub n → E) →ₗ[ℂ] (Ksub n → E) where
  toFun f k := f (k * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rTrG {E : Type*} [AddCommGroup E] [Module ℂ E] (h : Ksub n) :
    (GL (Fin n) ℝ → E) →ₗ[ℂ] (GL (Fin n) ℝ → E) where
  toFun f g := f (g * h.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PolyKernel

section SmoothConvolution

variable {n : ℕ}

def SkewMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | Xᵀ = -X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ = -(X + Y)
    rw [Matrix.transpose_add, show Xᵀ = -X from hX, show Yᵀ = -Y from hY, neg_add]
  smul_mem' c X hX := by
    change (c • X)ᵀ = -(c • X)
    rw [Matrix.transpose_smul, show Xᵀ = -X from hX, smul_neg]

abbrev SkewIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def skewBasis (n : ℕ) (p : SkewIdx n) : SkewMat n :=
  ⟨Matrix.single p.1.1 p.1.2 (1 : ℝ) - Matrix.single p.1.2 p.1.1 (1 : ℝ), by
    change (Matrix.single p.1.1 p.1.2 (1 : ℝ) - Matrix.single p.1.2 p.1.1 (1 : ℝ))ᵀ =
      -(Matrix.single p.1.1 p.1.2 (1 : ℝ) - Matrix.single p.1.2 p.1.1 (1 : ℝ))
    rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
    abel⟩

theorem skew_diag_zero (X : SkewMat n) (i : Fin n) : X.1 i i = 0 := by
  have h := congrFun (congrFun (show X.1ᵀ = -X.1 from X.2) i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

theorem skew_expand (X : SkewMat n) :
    X = ∑ p : SkewIdx n, X.1 p.1.1 p.1.2 • skewBasis n p := by
  apply Subtype.ext
  ext i j
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, skewBasis, Matrix.sub_apply,
    Matrix.single_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · simp [hij.ne]
    · intro p _ hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h =>
        hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2
        rw [h.1, h.2] at this
        exact lt_asymm hij this
      simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [skew_diag_zero X i]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => by
      have := p.2
      rw [h.1, h.2] at this
      exact lt_irrefl _ this
    have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => by
      have := p.2
      rw [h.1, h.2] at this
      exact lt_irrefl _ this
    simp [h1, h2]
  · rw [Finset.sum_eq_single ⟨(j, i), hji⟩]
    · have hneg := congrFun (congrFun (show X.1ᵀ = -X.1 from X.2) j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hneg
      simp [hji.ne', hneg]
    · intro p _ hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2
        rw [h.1, h.2] at this
        exact lt_asymm hji this
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h =>
        hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ _) h

def expK (X : SkewMat n) : Ksub n :=
  ⟨expGL X.1, by
    change ((expGL X.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (expGL X.1 : GL (Fin n) ℝ) = 1
    have h := isOrthogonal_expGL (show X.1ᵀ = -X.1 from X.2) 1
    simpa only [one_smul, IsOrthogonal] using h⟩

theorem expK_zero : expK (0 : SkewMat n) = 1 := by
  apply Subtype.ext
  exact expGL_zero

theorem expK_add_smul (X : SkewMat n) (s t : ℝ) :
    expK ((s + t) • X) = expK (s • X) * expK (t • X) := by
  apply Subtype.ext
  apply Units.ext
  change NormedSpace.exp (((s + t) • X.1 : Matrix (Fin n) (Fin n) ℝ)) =
    NormedSpace.exp (s • X.1) * NormedSpace.exp (t • X.1)
  rw [add_smul]
  have hcomm : Commute (s • X.1) (t • X.1) :=
    (Commute.refl X.1).smul_left s |>.smul_right t
  exact Matrix.exp_add_of_commute (s • X.1) (t • X.1) hcomm

theorem continuous_expK_smul (X : SkewMat n) : Continuous (fun t : ℝ => expK (t • X)) :=
  Continuous.subtype_mk (Selberg.Automorphic.Cusp.continuous_expGL X.1) _

def AdK (k : Ksub n) (X : SkewMat n) : SkewMat n :=
  ⟨Ad k.1 X.1, by
    change (Ad k.1 X.1)ᵀ = -(Ad k.1 X.1)
    have hk : ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ := ksub_inv_val k
    have hX : X.1ᵀ = -X.1 := X.2
    simp only [Ad, hk, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]⟩

theorem AdK_add (k : Ksub n) (X Y : SkewMat n) : AdK k (X + Y) = AdK k X + AdK k Y := by
  apply Subtype.ext
  simp [AdK, Ad, Matrix.mul_add, Matrix.add_mul]

theorem AdK_smul (k : Ksub n) (c : ℝ) (X : SkewMat n) : AdK k (c • X) = c • AdK k X := by
  apply Subtype.ext
  change ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (c • X.1) *
      (k.1 : Matrix (Fin n) (Fin n) ℝ) =
    c • (((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X.1 *
      (k.1 : Matrix (Fin n) (Fin n) ℝ))
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem AdK_one (X : SkewMat n) : AdK (1 : Ksub n) X = X := by
  apply Subtype.ext
  simp [AdK, Ad]

theorem continuous_AdK_entry (X : SkewMat n) (i j : Fin n) :
    Continuous (fun k : Ksub n => (AdK k X).1 i j) := by
  have he : (fun k : Ksub n => (AdK k X).1 i j) = fun k : Ksub n =>
      ∑ a : Fin n, ∑ b : Fin n,
        (k.1 : Matrix (Fin n) (Fin n) ℝ) a i * X.1 a b * (k.1 : Matrix (Fin n) (Fin n) ℝ) b j := by
    funext k
    have hk : ((k.1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (k.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ := ksub_inv_val k
    simp only [AdK, Ad, hk, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((continuous_entry a i).comp continuous_subtype_val).mul continuous_const).mul
      ((continuous_entry b j).comp continuous_subtype_val)

theorem expK_AdK (k : Ksub n) (X : SkewMat n) (t : ℝ) :
    expK (t • AdK k X) = k⁻¹ * expK (t • X) * k := by
  apply Subtype.ext
  exact expGL_Ad k.1 X.1 t

theorem mul_expK_comm (k u : Ksub n) (X : SkewMat n) (t : ℝ) :
    k * expK (t • X) * u = (k * u) * expK (t • AdK u X) := by
  rw [expK_AdK]
  group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def lieK (X : SkewMat n) (f : Ksub n → E) (k : Ksub n) : E :=
  deriv (fun t : ℝ => f (k * expK (t • X))) 0

def lieKw (w : List (SkewMat n)) (f : Ksub n → E) : Ksub n → E :=
  w.foldr lieK f

theorem lieKw_nil (f : Ksub n → E) : lieKw [] f = f := rfl

theorem lieKw_cons (X : SkewMat n) (w : List (SkewMat n)) (f : Ksub n → E) :
    lieKw (X :: w) f = lieK X (lieKw w f) := rfl

def IsCK : ℕ → (Ksub n → E) → Prop
  | 0, f => Continuous f
  | m + 1, f =>
      Continuous f ∧
      (∀ (X : SkewMat n) (k : Ksub n),
        HasDerivAt (fun t : ℝ => f (k * expK (t • X))) (lieK X f k) 0) ∧
      (∀ (k : Ksub n) (X Y : SkewMat n), lieK (X + Y) f k = lieK X f k + lieK Y f k) ∧
      (∀ (k : Ksub n) (c : ℝ) (X : SkewMat n), lieK (c • X) f k = c • lieK X f k) ∧
      (∀ X : SkewMat n, IsCK m (lieK X f))

theorem IsCK.continuous {m : ℕ} {f : Ksub n → E} (hf : IsCK m f) : Continuous f := by
  cases m with
  | zero => exact hf
  | succ _ => exact hf.1

theorem IsCK.mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {f : Ksub n → E} (hf : IsCK m₂ f) : IsCK m₁ f := by
  induction m₁ generalizing m₂ f with
  | zero => exact hf.continuous
  | succ m₁ ih =>
    cases m₂ with
    | zero => omega
    | succ m₂ =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun X =>
        ih (Nat.succ_le_succ_iff.mp h) (hf.2.2.2.2 X)⟩

theorem IsCK.hasDerivAt_curve {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f)
    (X : SkewMat n) (k : Ksub n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (k * expK (s • X))) (lieK X f (k * expK (t • X))) t := by
  have h0 := hf.2.1 X (k * expK (t • X))
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.scomp t (by simpa [sub_self] using h0) hshift
  simp only [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, mul_assoc, ← expK_add_smul, add_sub_cancel]

theorem lieK_zero_fun (X : SkewMat n) : lieK X (0 : Ksub n → E) = 0 := by
  funext k
  simp [lieK]

theorem lieKw_zero_fun (w : List (SkewMat n)) : lieKw w (0 : Ksub n → E) = 0 := by
  induction w with
  | nil => rfl
  | cons X w ih => rw [lieKw_cons, ih, lieK_zero_fun]

theorem lieK_add_fun {m : ℕ} {f g : Ksub n → E} (hf : IsCK (m + 1) f) (hg : IsCK (m + 1) g)
    (X : SkewMat n) : lieK X (f + g) = lieK X f + lieK X g := by
  funext k
  exact ((hf.2.1 X k).add (hg.2.1 X k)).deriv

theorem lieK_smul_fun (c : ℂ) (f : Ksub n → E) (X : SkewMat n) :
    lieK X (c • f) = c • lieK X f := by
  funext k
  simp only [lieK, Pi.smul_apply]
  let L : E →L[ℝ] E := (c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  by_cases hd : DifferentiableAt ℝ (fun t : ℝ => f (k * expK (t • X))) 0
  · exact (L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  · by_cases hc : c = 0
    · subst hc; simp
    · have hnd : ¬ DifferentiableAt ℝ (fun t : ℝ => c • f (k * expK (t • X))) 0 := by
        intro hdc
        apply hd
        have hinv : (fun t : ℝ => f (k * expK (t • X))) =
            fun t : ℝ => c⁻¹ • (c • f (k * expK (t • X))) := by
          funext t
          rw [inv_smul_smul₀ hc]
        rw [hinv]
        exact hdc.const_smul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, smul_zero]

theorem lieK_sub_fun {m : ℕ} {f g : Ksub n → E} (hf : IsCK (m + 1) f) (hg : IsCK (m + 1) g)
    (X : SkewMat n) : lieK X (f - g) = lieK X f - lieK X g := by
  funext k
  exact ((hf.2.1 X k).sub (hg.2.1 X k)).deriv

theorem IsCK.zero (m : ℕ) : IsCK m (0 : Ksub n → E) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    refine ⟨continuous_const, fun X k => ?_, fun k X Y => ?_, fun k c X => ?_, fun X => ?_⟩
    · simpa [lieK_zero_fun] using hasDerivAt_const (0 : ℝ) (0 : E)
    · simp [lieK_zero_fun]
    · simp [lieK_zero_fun]
    · rw [lieK_zero_fun]; exact ih

theorem isCK_add {m : ℕ} {f g : Ksub n → E} (hf : IsCK m f) (hg : IsCK m g) :
    IsCK m (f + g) := by
  induction m generalizing f g with
  | zero => exact Continuous.add hf hg
  | succ m ih =>
    refine ⟨Continuous.add hf.1 hg.1, fun X k => ?_, fun k X Y => ?_, fun k c X => ?_, fun X => ?_⟩
    · rw [lieK_add_fun hf hg]
      exact (hf.2.1 X k).add (hg.2.1 X k)
    · simp only [lieK_add_fun hf hg, Pi.add_apply, hf.2.2.1, hg.2.2.1]
      abel
    · simp only [lieK_add_fun hf hg, Pi.add_apply, hf.2.2.2.1, hg.2.2.2.1, smul_add]
    · rw [lieK_add_fun hf hg]
      exact ih (hf.2.2.2.2 X) (hg.2.2.2.2 X)

theorem isCK_smul {m : ℕ} (c : ℂ) {f : Ksub n → E} (hf : IsCK m f) : IsCK m (c • f) := by
  induction m generalizing f with
  | zero => exact Continuous.smul continuous_const hf
  | succ m ih =>
    refine ⟨Continuous.smul continuous_const hf.1, fun X k => ?_, fun k X Y => ?_, fun k r X => ?_,
      fun X => ?_⟩
    · rw [lieK_smul_fun]
      exact (hf.2.1 X k).const_smul c
    · simp only [lieK_smul_fun, Pi.smul_apply, hf.2.2.1, smul_add]
    · rw [lieK_smul_fun, lieK_smul_fun, Pi.smul_apply, Pi.smul_apply, hf.2.2.2.1, smul_comm]
    · rw [lieK_smul_fun]
      exact ih (hf.2.2.2.2 X)

theorem isCK_sum {ι : Type*} (s : Finset ι) {m : ℕ} {f : ι → Ksub n → E}
    (hf : ∀ i ∈ s, IsCK m (f i)) : IsCK m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCK.zero (n := n) (E := E) m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCK_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsCK.lieK_zero_mat {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f) (k : Ksub n) :
    lieK 0 f k = 0 := by
  have h := hf.2.2.2.1 k 0 0
  rw [zero_smul, zero_smul] at h
  exact h

theorem IsCK.lieK_sum_mat {ι : Type*} (s : Finset ι) {m : ℕ} {f : Ksub n → E}
    (hf : IsCK (m + 1) f) (X : ι → SkewMat n) (k : Ksub n) :
    lieK (∑ i ∈ s, X i) f k = ∑ i ∈ s, lieK (X i) f k := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hf.lieK_zero_mat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hf.2.2.1, ih]

theorem IsCK.lieK_expand {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f)
    (X : SkewMat n) (k : Ksub n) :
    lieK X f k = ∑ p : SkewIdx n, X.1 p.1.1 p.1.2 • lieK (skewBasis n p) f k := by
  conv_lhs => rw [skew_expand X]
  rw [hf.lieK_sum_mat]
  refine Finset.sum_congr rfl fun p _ => hf.2.2.2.1 k _ _

theorem isCK_lieKw {m : ℕ} {f : Ksub n → E} (hf : IsCK m f)
    {w : List (SkewMat n)} (hw : w.length ≤ m) : IsCK (m - w.length) (lieKw w f) := by
  induction w generalizing m f with
  | nil =>
    simpa [lieKw_nil] using hf
  | cons X w ih =>
    simp only [List.length_cons] at hw ⊢
    cases m with
    | zero => omega
    | succ m =>
      have h1 : IsCK (m + 1 - w.length) (lieKw w f) := ih hf (by omega)
      have hsub : m + 1 - w.length = (m - w.length) + 1 := by omega
      rw [hsub] at h1
      have h2 := h1.2.2.2.2 X
      simpa [lieKw_cons, Nat.succ_sub_succ] using h2

theorem lieKw_add_fun {m : ℕ} {f g : Ksub n → E} (hf : IsCK m f) (hg : IsCK m g)
    {w : List (SkewMat n)} (hw : w.length ≤ m) :
    lieKw w (f + g) = lieKw w f + lieKw w g := by
  induction w generalizing m with
  | nil => rfl
  | cons X w ih =>
    simp only [List.length_cons] at hw
    cases m with
    | zero => omega
    | succ m =>
      rw [lieKw_cons, lieKw_cons, lieKw_cons, ih hf hg (by omega)]
      have hf' := isCK_lieKw hf (w := w) (by omega)
      have hg' := isCK_lieKw hg (w := w) (by omega)
      have hsub : m + 1 - w.length = (m - w.length) + 1 := by omega
      rw [hsub] at hf' hg'
      exact lieK_add_fun hf' hg' X

theorem lieKw_sub_fun {m : ℕ} {f g : Ksub n → E} (hf : IsCK m f) (hg : IsCK m g)
    {w : List (SkewMat n)} (hw : w.length ≤ m) :
    lieKw w (f - g) = lieKw w f - lieKw w g := by
  induction w generalizing m with
  | nil => rfl
  | cons X w ih =>
    simp only [List.length_cons] at hw
    cases m with
    | zero => omega
    | succ m =>
      rw [lieKw_cons, lieKw_cons, lieKw_cons, ih hf hg (by omega)]
      have hf' := isCK_lieKw hf (w := w) (by omega)
      have hg' := isCK_lieKw hg (w := w) (by omega)
      have hsub : m + 1 - w.length = (m - w.length) + 1 := by omega
      rw [hsub] at hf' hg'
      exact lieK_sub_fun hf' hg' X

theorem lieKw_smul_fun (c : ℂ) (f : Ksub n → E) (w : List (SkewMat n)) :
    lieKw w (c • f) = c • lieKw w f := by
  induction w with
  | nil => rfl
  | cons X w ih => rw [lieKw_cons, lieKw_cons, ih, lieK_smul_fun]

theorem lieKw_sum_fun {ι : Type*} (s : Finset ι) {m : ℕ} {f : ι → Ksub n → E}
    (hf : ∀ i ∈ s, IsCK m (f i)) {w : List (SkewMat n)} (hw : w.length ≤ m) :
    lieKw w (∑ i ∈ s, f i) = ∑ i ∈ s, lieKw w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, lieKw_zero_fun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lieKw_add_fun (hf a (Finset.mem_insert_self a s))
        (isCK_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)) hw,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem ofReal_smul_eq (r : ℝ) (v : E) : (r : ℂ) • v = r • v :=
  algebraMap_smul ℂ r v

theorem lieKw_expand {d : ℕ} {f : Ksub n → E} (hf : IsCK d f)
    (X : Fin d → SkewMat n) (k : Ksub n) :
    lieKw (List.ofFn X) f k =
      ∑ p : Fin d → SkewIdx n,
        (∏ q : Fin d, (X q).1 (p q).1.1 (p q).1.2) •
          lieKw (List.ofFn fun q => skewBasis n (p q)) f k := by
  induction d generalizing f k with
  | zero =>
    rw [Fintype.sum_unique]
    simp [lieKw_nil]
  | succ d ih =>
    rw [List.ofFn_succ, lieKw_cons]
    have hfw : IsCK 1 (lieKw (List.ofFn fun i : Fin d => X i.succ) f) := by
      have h := isCK_lieKw hf (w := List.ofFn fun i : Fin d => X i.succ) (by simp)
      simpa using h
    rw [hfw.lieK_expand (X 0) k]
    have hinner : lieKw (List.ofFn fun i : Fin d => X i.succ) f =
        ∑ p : Fin d → SkewIdx n,
          ((∏ q : Fin d, (X q.succ).1 (p q).1.1 (p q).1.2 : ℝ) : ℂ) •
            lieKw (List.ofFn fun q => skewBasis n (p q)) f := by
      funext k'
      rw [ih (hf.mono (Nat.le_succ d)) (fun i => X i.succ) k', Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.smul_apply, ofReal_smul_eq]
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => SkewIdx n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hinner]
    have hsm : ∀ p : Fin d → SkewIdx n,
        IsCK 1 (((∏ q : Fin d, (X q.succ).1 (p q).1.1 (p q).1.2 : ℝ) : ℂ) •
          lieKw (List.ofFn fun q => skewBasis n (p q)) f) := fun p => by
      have h1 := isCK_lieKw hf (w := List.ofFn fun q => skewBasis n (p q)) (by simp)
      simpa using isCK_smul _ h1
    have hsum : lieK (skewBasis n a)
        (∑ p : Fin d → SkewIdx n,
          ((∏ q : Fin d, (X q.succ).1 (p q).1.1 (p q).1.2 : ℝ) : ℂ) •
            lieKw (List.ofFn fun q => skewBasis n (p q)) f) k =
        ∑ p : Fin d → SkewIdx n,
          (∏ q : Fin d, (X q.succ).1 (p q).1.1 (p q).1.2) •
            lieK (skewBasis n a) (lieKw (List.ofFn fun q => skewBasis n (p q)) f) k := by
      have h1 := lieKw_sum_fun Finset.univ (m := 1) (w := [skewBasis n a]) (fun p _ => hsm p) (by simp)
      have h2 := congrFun h1 k
      simp only [lieKw_cons, lieKw_nil, Finset.sum_apply] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lieK_smul_fun, Pi.smul_apply, ofReal_smul_eq]
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, lieKw_cons, mul_smul]

theorem continuous_lieKw_AdK {m : ℕ} {f : Ksub n → E} (hf : IsCK m f)
    {w : List (SkewMat n)} (hw : w.length ≤ m) :
    Continuous (fun p : Ksub n × Ksub n => lieKw (w.map (AdK p.2)) f (p.1 * p.2)) := by
  set d := w.length
  let X : Fin d → SkewMat n := fun q => w.get q
  have hwX : w = List.ofFn X := (List.ofFn_get w).symm
  have he : (fun p : Ksub n × Ksub n => lieKw (w.map (AdK p.2)) f (p.1 * p.2)) =
      fun p : Ksub n × Ksub n =>
        ∑ q : Fin d → SkewIdx n,
          (∏ r : Fin d, (AdK p.2 (X r)).1 (q r).1.1 (q r).1.2) •
            lieKw (List.ofFn fun r => skewBasis n (q r)) f (p.1 * p.2) := by
    funext p
    rw [hwX, List.map_ofFn]
    exact lieKw_expand (hf.mono hw) (AdK p.2 ∘ X) (p.1 * p.2)
  rw [he]
  refine continuous_finsetSum _ fun q _ => Continuous.smul ?_ ?_
  · have hprod : Continuous fun p : Ksub n × Ksub n =>
        ∏ r : Fin d, (AdK p.2 (X r)).1 (q r).1.1 (q r).1.2 :=
      continuous_finsetProd Finset.univ fun r _ =>
        (continuous_AdK_entry (X r) (q r).1.1 (q r).1.2).comp continuous_snd
    exact Complex.continuous_ofReal.comp hprod
  · have hc := (isCK_lieKw hf (w := List.ofFn fun r => skewBasis n (q r)) (by simp [d, hw])).continuous
    exact hc.comp (continuous_fst.mul continuous_snd)

section SmoothOnG

open scoped Classical in
def extVec (f : GL (Fin n) ℝ → E) : Automorphic.Arch.Mat n → E :=
  fun M => if h : IsUnit (Matrix.of M) then f h.unit else 0

def SmoothVec (f : GL (Fin n) ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ (extVec f) (unitSet n)

def lieRVec (X : Matrix (Fin n) (Fin n) ℝ) (f : GL (Fin n) ℝ → E) (g : GL (Fin n) ℝ) : E :=
  deriv (fun t : ℝ => f (g * expGL (t • X))) 0

omit [NormedSpace ℂ E] in
theorem extVec_toMat (f : GL (Fin n) ℝ → E) (g : GL (Fin n) ℝ) :
    extVec f (toMat (g : Matrix (Fin n) (Fin n) ℝ)) = f g := by
  have h : IsUnit (Matrix.of (toMat (g : Matrix (Fin n) (Fin n) ℝ))) := g.isUnit
  have hu : h.unit = g := Units.ext (rfl : ((h.unit : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = g)
  simp only [extVec, h, ↓reduceDIte, hu]

theorem SmoothVec.continuous {f : GL (Fin n) ℝ → E} (hf : SmoothVec f) : Continuous f := by
  have h : f = fun g : GL (Fin n) ℝ => extVec f (toMat (g : Matrix (Fin n) (Fin n) ℝ)) :=
    funext fun g => (extVec_toMat f g).symm
  rw [h]
  exact hf.continuousOn.comp_continuous
    (continuous_pi fun i => continuous_pi fun j => Units.continuous_val.matrix_elem i j) toMat_mem

theorem SmoothVec.hasDerivAt_lieRVec {f : GL (Fin n) ℝ → E} (hf : SmoothVec f)
    (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => f (g * expGL (t • X)))
      (fderiv ℝ (extVec f) (toMat (g : Matrix (Fin n) (Fin n) ℝ))
        (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X))) 0 := by
  have hd : DifferentiableAt ℝ (extVec f) (toMat (g : Matrix (Fin n) (Fin n) ℝ)) :=
    (hf.contDiffAt (isOpen_unitSet.mem_nhds (toMat_mem g))).differentiableAt (by simp)
  have hfun : (fun t : ℝ => f (g * expGL (t • X))) =
      extVec f ∘ fun t : ℝ => toMat ((g : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X)) := by
    funext t
    rw [Function.comp_apply, ← extVec_toMat f (g * expGL (t • X))]
    rfl
  have h0 : (fun t : ℝ => toMat ((g : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • X))) 0 =
      toMat (g : Matrix (Fin n) (Fin n) ℝ) := by
    simp [NormedSpace.exp_zero]
  have hc := hasDerivAt_curve g X
  rw [← h0] at hd
  rw [hfun]
  have := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  rwa [h0] at this

theorem SmoothVec.lieRVec_eq {f : GL (Fin n) ℝ → E} (hf : SmoothVec f)
    (X : Matrix (Fin n) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    lieRVec X f g = fderiv ℝ (extVec f) (toMat (g : Matrix (Fin n) (Fin n) ℝ))
      (toMat ((g : Matrix (Fin n) (Fin n) ℝ) * X)) :=
  (hf.hasDerivAt_lieRVec X g).deriv

theorem SmoothVec.lieRVec_smooth {f : GL (Fin n) ℝ → E} (hf : SmoothVec f)
    (X : Matrix (Fin n) (Fin n) ℝ) : SmoothVec (lieRVec X f) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (extVec f)) (unitSet n) :=
    hf.fderiv_of_isOpen isOpen_unitSet (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun M => fderiv ℝ (extVec f) M (toMat (Matrix.of M * X))) (unitSet n) :=
    h1.clm_apply (contDiff_mulRight X).contDiffOn
  refine h2.congr fun M hM => ?_
  have hM' : IsUnit (Matrix.of M) := hM
  have he : extVec (lieRVec X f) M = lieRVec X f hM'.unit := by simp only [extVec, hM', ↓reduceDIte]
  rw [he, hf.lieRVec_eq X hM'.unit]
  rfl

theorem SmoothVec.isCK_restrict {f : GL (Fin n) ℝ → E} (hf : SmoothVec f) (m : ℕ) :
    IsCK m (fun k : Ksub n => f k.1) := by
  induction m generalizing f with
  | zero => exact hf.continuous.comp continuous_subtype_val
  | succ m ih =>
    have hlie : ∀ (X : SkewMat n) (k : Ksub n),
        lieK X (fun u : Ksub n => f u.1) k = lieRVec X.1 f k.1 := fun _ _ => rfl
    refine ⟨hf.continuous.comp continuous_subtype_val, fun X k => ?_, fun k X Y => ?_,
      fun k c X => ?_, fun X => ?_⟩
    · rw [hlie X k, hf.lieRVec_eq X.1 k.1]
      exact hf.hasDerivAt_lieRVec X.1 k.1
    · simp only [hlie, hf.lieRVec_eq]
      change fderiv ℝ (extVec f) (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ))
        (toMat ((k.1 : Matrix (Fin n) (Fin n) ℝ) * (X.1 + Y.1))) = _
      rw [Matrix.mul_add]
      exact (fderiv ℝ (extVec f) (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ))).map_add _ _
    · simp only [hlie, hf.lieRVec_eq]
      change fderiv ℝ (extVec f) (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ))
        (toMat ((k.1 : Matrix (Fin n) (Fin n) ℝ) * (c • X.1))) = _
      rw [Matrix.mul_smul]
      exact (fderiv ℝ (extVec f) (toMat (k.1 : Matrix (Fin n) (Fin n) ℝ))).map_smul c _
    · have heq : lieK X (fun u : Ksub n => f u.1) = fun u : Ksub n => lieRVec X.1 f u.1 := rfl
      rw [heq]
      exact ih (hf.lieRVec_smooth X.1)

end SmoothOnG

def convK (f : Ksub n → E) (Φ : Ksub n → ℂ) (k : Ksub n) : E :=
  ∫ u : Ksub n, Φ u • f (k * u) ∂haarK n

theorem continuous_convK {f : Ksub n → E} (hf : Continuous f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) : Continuous (convK f Φ) := by
  unfold convK
  have hc : Continuous (Function.uncurry fun k u : Ksub n => Φ u • f (k * u)) :=
    (hΦ.comp continuous_snd).smul (hf.comp (continuous_fst.mul continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := haarK n) hc isCompact_univ
  simpa only [setIntegral_univ] using h

theorem hasDerivAt_convK [CompleteSpace E] {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) (X : SkewMat n) (k : Ksub n) :
    HasDerivAt (fun t : ℝ => convK f Φ (k * expK (t • X)))
      (∫ u : Ksub n, Φ u • lieK (AdK u X) f (k * u) ∂haarK n) 0 := by
  let F : ℝ → Ksub n → E := fun t u => Φ u • f ((k * u) * expK (t • AdK u X))
  let F' : ℝ → Ksub n → E := fun t u => Φ u • lieK (AdK u X) f ((k * u) * expK (t • AdK u X))
  have hFeq : (fun t : ℝ => convK f Φ (k * expK (t • X))) = fun t => ∫ u, F t u ∂haarK n := by
    funext t
    simp only [convK, F, mul_expK_comm]
  have hF0 : (∫ u : Ksub n, F' 0 u ∂haarK n) =
      ∫ u : Ksub n, Φ u • lieK (AdK u X) f (k * u) ∂haarK n := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [F', expK_zero]
  have hexp : Continuous (fun p : ℝ × Ksub n => expK (p.1 • AdK p.2 X)) := by
    have heq : (fun p : ℝ × Ksub n => expK (p.1 • AdK p.2 X)) =
        fun p => p.2⁻¹ * expK (p.1 • X) * p.2 := by
      funext p
      exact expK_AdK p.2 X p.1
    rw [heq]
    exact (continuous_snd.inv.mul ((continuous_expK_smul X).comp continuous_fst)).mul continuous_snd
  have hF'cont : Continuous (fun p : ℝ × Ksub n => F' p.1 p.2) := by
    have he : (fun p : ℝ × Ksub n => F' p.1 p.2) = fun p =>
        Φ p.2 • ∑ q : SkewIdx n,
          (AdK p.2 X).1 q.1.1 q.1.2 • lieK (skewBasis n q) f ((k * p.2) * expK (p.1 • AdK p.2 X)) := by
      funext p
      simp only [F']
      rw [hf.lieK_expand (AdK p.2 X)]
    rw [he]
    refine (hΦ.comp continuous_snd).smul (continuous_finsetSum _ fun q _ => ?_)
    refine ((continuous_AdK_entry X q.1.1 q.1.2).comp continuous_snd).smul ?_
    exact (hf.2.2.2.2 (skewBasis n q)).continuous.comp
      ((continuous_const.mul continuous_snd).mul hexp)
  have hcomp : IsCompact ((Set.Icc (-1 : ℝ) 1) ×ˢ (Set.univ : Set (Ksub n))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'cont.continuousOn
  have hbound : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ u : Ksub n, ‖F' t u‖ ≤ max C 0 := by
    intro t ht u
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      exact ⟨ht.1.le, ht.2.le⟩
    exact (hC (t, u) ⟨htI, Set.mem_univ u⟩).trans (le_max_left _ _)
  have hFmeas : ∀ t : ℝ, AEStronglyMeasurable (F t) (haarK n) := fun t =>
    (hΦ.smul (hf.1.comp ((continuous_const.mul continuous_id).mul
      (hexp.comp (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
  have hF0int : Integrable (F 0) (haarK n) := by
    have h0 : F 0 = fun u => Φ u • f (k * u) := by
      funext u; simp [F, expK_zero]
    rw [h0]
    exact (hΦ.smul (hf.1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'0meas : AEStronglyMeasurable (F' 0) (haarK n) :=
    (hF'cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarK n)
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall hFmeas) hF0int hF'0meas
    (Eventually.of_forall fun u t ht => hbound t ht u)
    (integrable_const (max C 0))
    (Eventually.of_forall fun u t _ => (hf.hasDerivAt_curve (AdK u X) (k * u) t).const_smul (Φ u))).2
  rw [hFeq, ← hF0]
  exact key

theorem lieK_convK [CompleteSpace E] {m : ℕ} {f : Ksub n → E} (hf : IsCK (m + 1) f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) (X : SkewMat n) (k : Ksub n) :
    lieK X (convK f Φ) k = ∫ u : Ksub n, Φ u • lieK (AdK u X) f (k * u) ∂haarK n :=
  (hasDerivAt_convK hf hΦ X k).deriv

theorem isCK_convK [CompleteSpace E] {m : ℕ} {f : Ksub n → E} (hf : IsCK m f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) : IsCK m (convK f Φ) := by
  induction m generalizing f Φ with
  | zero => exact continuous_convK hf hΦ
  | succ m ih =>
    refine ⟨continuous_convK hf.1 hΦ, fun X k => ?_, fun k X Y => ?_, fun k c X => ?_, fun X => ?_⟩
    · rw [lieK_convK hf hΦ X k]
      exact hasDerivAt_convK hf hΦ X k
    · simp only [lieK_convK hf hΦ, AdK_add, hf.2.2.1, smul_add]
      have hint : ∀ Z : SkewMat n,
          Integrable (fun u : Ksub n => Φ u • lieK (AdK u Z) f (k * u)) (haarK n) := fun Z =>
        (hΦ.smul ((continuous_lieKw_AdK (w := [Z]) hf (by simp)).comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact integral_add (hint X) (hint Y)
    · simp only [lieK_convK hf hΦ, AdK_smul, hf.2.2.2.1, smul_comm _ c]
      exact integral_smul c _
    · have he : lieK X (convK f Φ) =
          ∑ p : SkewIdx n, convK (lieK (skewBasis n p) f)
            (fun u => ((AdK u X).1 p.1.1 p.1.2 : ℂ) * Φ u) := by
        funext k
        rw [lieK_convK hf hΦ X k, Finset.sum_apply]
        have h1 : ∀ u : Ksub n, Φ u • lieK (AdK u X) f (k * u) =
            ∑ p : SkewIdx n, (((AdK u X).1 p.1.1 p.1.2 : ℂ) * Φ u) •
              lieK (skewBasis n p) f (k * u) := fun u => by
          rw [hf.lieK_expand (AdK u X) (k * u), Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_comm, mul_smul, ofReal_smul_eq]
        simp_rw [h1]
        refine integral_finsetSum Finset.univ fun p _ => ?_
        exact (((Complex.continuous_ofReal.comp (continuous_AdK_entry X p.1.1 p.1.2)).mul hΦ).smul
          ((hf.2.2.2.2 (skewBasis n p)).continuous.comp
            (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [he]
      refine isCK_sum Finset.univ fun p _ => ?_
      exact ih (hf.2.2.2.2 (skewBasis n p))
        ((Complex.continuous_ofReal.comp (continuous_AdK_entry X p.1.1 p.1.2)).mul hΦ)

theorem lieKw_convK [CompleteSpace E] {m : ℕ} {f : Ksub n → E} (hf : IsCK m f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) {w : List (SkewMat n)} (hw : w.length ≤ m) (k : Ksub n) :
    lieKw w (convK f Φ) k = ∫ u : Ksub n, Φ u • lieKw (w.map (AdK u)) f (k * u) ∂haarK n := by
  induction w generalizing m f Φ k with
  | nil => rfl
  | cons X w ih =>
    simp only [List.length_cons] at hw
    cases m with
    | zero => omega
    | succ m =>
      have hconv_w : lieKw w (convK f Φ) =
          fun k' => ∫ u : Ksub n, Φ u • lieKw (w.map (AdK u)) f (k' * u) ∂haarK n :=
        funext fun k' => ih hf hΦ (by omega) k'
      set d := w.length
      let Y : Fin d → SkewMat n := fun q => w.get q
      have hwY : w = List.ofFn Y := (List.ofFn_get w).symm
      let cP : (Fin d → SkewIdx n) → Ksub n → ℂ := fun p u =>
        ((∏ r : Fin d, (AdK u (Y r)).1 (p r).1.1 (p r).1.2 : ℝ) : ℂ) * Φ u
      let fP : (Fin d → SkewIdx n) → Ksub n → E := fun p =>
        lieKw (List.ofFn fun r => skewBasis n (p r)) f
      have hcP : ∀ p, Continuous (cP p) := fun p =>
        (Complex.continuous_ofReal.comp
          (continuous_finsetProd (f := fun r u => (AdK u (Y r)).1 (p r).1.1 (p r).1.2)
            Finset.univ fun r _ => continuous_AdK_entry (Y r) (p r).1.1 (p r).1.2)).mul hΦ
      have hfP1 : ∀ p, IsCK 1 (fP p) := fun p =>
        (isCK_lieKw hf (w := List.ofFn fun r => skewBasis n (p r)) (by simp [d]; omega)).mono
          (by simp [d]; omega)
      have hexp : lieKw w (convK f Φ) = ∑ p : Fin d → SkewIdx n, convK (fP p) (cP p) := by
        funext k'
        rw [hconv_w, Finset.sum_apply]
        have h1 : ∀ u : Ksub n, Φ u • lieKw (w.map (AdK u)) f (k' * u) =
            ∑ p : Fin d → SkewIdx n, cP p u • fP p (k' * u) := fun u => by
          rw [hwY, List.map_ofFn, lieKw_expand (hf.mono (by omega)) (AdK u ∘ Y) (k' * u),
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [cP, fP, Function.comp_apply]
          rw [mul_comm, mul_smul, ofReal_smul_eq]
        simp_rw [h1]
        refine integral_finsetSum Finset.univ fun p _ => ?_
        exact ((hcP p).smul ((hfP1 p).continuous.comp
          (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hterm_ck : ∀ p : Fin d → SkewIdx n, IsCK 1 (convK (fP p) (cP p)) := fun p =>
        isCK_convK (hfP1 p) (hcP p)
      rw [lieKw_cons, hexp]
      have hsum := congrFun (lieKw_sum_fun Finset.univ (m := 1) (w := [X])
        (fun p _ => hterm_ck p) (by simp)) k
      simp only [lieKw_cons, lieKw_nil, Finset.sum_apply] at hsum
      rw [hsum]
      have hstep : ∀ p : Fin d → SkewIdx n,
          lieK X (convK (fP p) (cP p)) k =
          ∫ u : Ksub n, cP p u • lieK (AdK u X) (fP p) (k * u) ∂haarK n := fun p =>
        lieK_convK (hfP1 p) (hcP p) X k
      simp_rw [hstep]
      have hint_p : ∀ p : Fin d → SkewIdx n,
          Integrable (fun u : Ksub n => cP p u • lieK (AdK u X) (fP p) (k * u)) (haarK n) := fun p => by
        have hcg : Continuous fun u : Ksub n => lieK (AdK u X) (fP p) (k * u) := by
          have h1 : (fun u : Ksub n => lieK (AdK u X) (fP p) (k * u)) = fun u =>
              ∑ q : SkewIdx n, (AdK u X).1 q.1.1 q.1.2 • lieK (skewBasis n q) (fP p) (k * u) := by
            funext u
            exact (hfP1 p).lieK_expand (AdK u X) (k * u)
          rw [h1]
          exact continuous_finsetSum _ fun q _ =>
            (continuous_AdK_entry X q.1.1 q.1.2).smul
              (((hfP1 p).2.2.2.2 (skewBasis n q)).continuous.comp (continuous_const.mul continuous_id))
        exact ((hcP p).smul hcg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum Finset.univ (fun p _ => hint_p p)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [List.map_cons, lieKw_cons]
      have heu : lieKw (w.map (AdK u)) f =
          ∑ p : Fin d → SkewIdx n,
            ((∏ r : Fin d, (AdK u (Y r)).1 (p r).1.1 (p r).1.2 : ℝ) : ℂ) • fP p := by
        funext k'
        rw [hwY, List.map_ofFn, lieKw_expand (hf.mono (by omega)) (AdK u ∘ Y) k',
          Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ => by
          dsimp only [fP, Function.comp_apply]
          rw [Pi.smul_apply, ofReal_smul_eq]
      rw [heu]
      have hsm1 : ∀ p : Fin d → SkewIdx n,
          IsCK 1 (((∏ r : Fin d, (AdK u (Y r)).1 (p r).1.1 (p r).1.2 : ℝ) : ℂ) • fP p) := fun p =>
        isCK_smul _ (hfP1 p)
      have hls := congrFun (lieKw_sum_fun Finset.univ (m := 1) (w := [AdK u X])
        (fun p _ => hsm1 p) (by simp)) (k * u)
      simp only [lieKw_cons, lieKw_nil, Finset.sum_apply] at hls
      rw [hls, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lieK_smul_fun, Pi.smul_apply]
      dsimp only [cP]
      rw [mul_comm, mul_smul]

theorem tendsto_lieKw_convK_phiKernel [CompleteSpace E] {m : ℕ} {f : Ksub n → E} (hf : IsCK m f)
    {w : List (SkewMat n)} (hw : w.length ≤ m) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : Ksub n,
      ‖lieKw w (convK f (phiKernelC n N)) k - lieKw w f k‖ < ε := by
  intro ε hε
  let G : Ksub n × Ksub n → E := fun p => lieKw (w.map (AdK p.2)) f (p.1 * p.2)
  have hGc : Continuous G := continuous_lieKw_AdK hf hw
  have hG1 : ∀ k : Ksub n, G (k, 1) = lieKw w f k := fun k => by
    dsimp only [G]
    rw [mul_one, show w.map (AdK 1) = w from by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left fun X _ => AdK_one X]
  have hcover : ∀ k₀ : Ksub n, ∃ (V U : Set (Ksub n)),
      IsOpen V ∧ k₀ ∈ V ∧ IsOpen U ∧ (1 : Ksub n) ∈ U ∧
      ∀ k ∈ V, ∀ u ∈ U, ‖G (k, u) - G (k₀, 1)‖ < ε / 4 := by
    intro k₀
    have hmem : G ⁻¹' Metric.ball (G (k₀, 1)) (ε / 4) ∈ 𝓝 (k₀, (1 : Ksub n)) :=
      hGc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨V', hV', U', hU', hsub⟩ := hmem
    obtain ⟨V, hVV', hVo, hk₀V⟩ := mem_nhds_iff.mp hV'
    obtain ⟨U, hUU', hUo, h1U⟩ := mem_nhds_iff.mp hU'
    refine ⟨V, U, hVo, hk₀V, hUo, h1U, fun k hk u hu => ?_⟩
    have hmem' : (k, u) ∈ G ⁻¹' Metric.ball (G (k₀, 1)) (ε / 4) :=
      hsub ⟨hVV' hk, hUU' hu⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hmem'
  choose V U hVo hkV hUo h1U hVU using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun k _ => Set.mem_iUnion.mpr ⟨k, hkV k⟩)
  set U₀ : Set (Ksub n) := ⋂ k₀ ∈ s, U k₀
  have hU₀o : IsOpen U₀ := isOpen_biInter_finset fun k₀ _ => hUo k₀
  have h1U₀ : (1 : Ksub n) ∈ U₀ := Set.mem_iInter₂.mpr fun k₀ _ => h1U k₀
  have hsmall : ∀ k : Ksub n, ∀ u ∈ U₀, ‖G (k, u) - lieKw w f k‖ < ε / 2 := by
    intro k u hu
    obtain ⟨k₀, hk₀s, hkk₀⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ k))
    have hu₀ : u ∈ U k₀ := Set.mem_iInter₂.mp hu k₀ hk₀s
    have h1 := hVU k₀ k hkk₀ u hu₀
    have h2 := hVU k₀ k hkk₀ 1 (h1U k₀)
    rw [← hG1 k]
    calc ‖G (k, u) - G (k, 1)‖ = ‖(G (k, u) - G (k₀, 1)) - (G (k, 1) - G (k₀, 1))‖ := by abel_nf
      _ ≤ ‖G (k, u) - G (k₀, 1)‖ + ‖G (k, 1) - G (k₀, 1)‖ := norm_sub_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Ksub n × Ksub n))).exists_bound_of_continuousOn
    (hGc.sub (hGc.comp (continuous_fst.prodMk continuous_const))).continuousOn
  set B : ℝ := max M 0 + 1
  have hBpos : 0 < B := by positivity
  have hBbd : ∀ k u : Ksub n, ‖G (k, u) - lieKw w f k‖ ≤ B := fun k u => by
    rw [← hG1 k]
    have := hM (k, u) (Set.mem_univ _)
    exact this.trans ((le_max_left M 0).trans (by linarith))
  have hlim := tendsto_phiKernel_outside n (hU₀o.mem_nhds h1U₀)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim (ε / (2 * B)) (by positivity)
  refine ⟨N₀, fun N hN k => ?_⟩
  have hdiff : lieKw w (convK f (phiKernelC n N)) k - lieKw w f k =
      ∫ u : Ksub n, phiKernelC n N u • (G (k, u) - lieKw w f k) ∂haarK n := by
    rw [lieKw_convK hf (continuous_phiKernelC n N) hw k]
    have hconst : lieKw w f k = ∫ u : Ksub n, phiKernelC n N u • lieKw w f k ∂haarK n := by
      rw [integral_smul_const, integral_phiKernelC, one_smul]
    conv_lhs => rw [hconst]
    rw [← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [G]
      rw [smul_sub]
    · exact ((continuous_phiKernelC n N).smul
        (hGc.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((continuous_phiKernelC n N).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hdiff]
  have hnorm : ‖∫ u : Ksub n, phiKernelC n N u • (G (k, u) - lieKw w f k) ∂haarK n‖ ≤
      ∫ u : Ksub n, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n := by
    calc ‖∫ u : Ksub n, phiKernelC n N u • (G (k, u) - lieKw w f k) ∂haarK n‖
        ≤ ∫ u : Ksub n, ‖phiKernelC n N u • (G (k, u) - lieKw w f k)‖ ∂haarK n :=
          norm_integral_le_integral_norm _
      _ = ∫ u : Ksub n, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [norm_smul, phiKernelC, Complex.norm_real,
            Real.norm_of_nonneg (phiKernel_nonneg n N u)]
  have hsplit : ∫ u : Ksub n, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n =
      (∫ u in U₀, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n) +
      (∫ u in U₀ᶜ, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n) := by
    have hint : Integrable (fun u : Ksub n => phiKernel n N u * ‖G (k, u) - lieKw w f k‖) (haarK n) :=
      ((continuous_phiKernel n N).mul
        ((hGc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (integral_add_compl hU₀o.measurableSet hint).symm
  have hpart1 : ∫ u in U₀, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n ≤ ε / 2 := by
    have h1 : ∫ u in U₀, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n ≤
        ∫ u in U₀, phiKernel n N u * (ε / 2) ∂haarK n := by
      refine setIntegral_mono_on
        (((continuous_phiKernel n N).mul
          ((hGc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
        (((continuous_phiKernel n N).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
        hU₀o.measurableSet fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (hsmall k u hu).le (phiKernel_nonneg n N u)
    have h2 : ∫ u in U₀, phiKernel n N u * (ε / 2) ∂haarK n ≤
        ∫ u : Ksub n, phiKernel n N u * (ε / 2) ∂haarK n :=
      setIntegral_le_integral
        (((continuous_phiKernel n N).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun u => mul_nonneg (phiKernel_nonneg n N u) (by positivity))
    have h3 : ∫ u : Ksub n, phiKernel n N u * (ε / 2) ∂haarK n = ε / 2 := by
      rw [integral_mul_const, integral_phiKernel, one_mul]
    linarith
  have hpart2 : ∫ u in U₀ᶜ, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n < ε / 2 := by
    have h1 : ∫ u in U₀ᶜ, phiKernel n N u * ‖G (k, u) - lieKw w f k‖ ∂haarK n ≤
        ∫ u in U₀ᶜ, phiKernel n N u * B ∂haarK n := by
      refine setIntegral_mono_on
        (((continuous_phiKernel n N).mul
          ((hGc.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
        (((continuous_phiKernel n N).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
        hU₀o.measurableSet.compl fun u _ => ?_
      exact mul_le_mul_of_nonneg_left (hBbd k u) (phiKernel_nonneg n N u)
    have h2 : ∫ u in U₀ᶜ, phiKernel n N u * B ∂haarK n =
        (∫ u in U₀ᶜ, phiKernel n N u ∂haarK n) * B := integral_mul_const _ _
    have h3 := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun u =>
      phiKernel_nonneg n N u))] at h3
    have h4 : (∫ u in U₀ᶜ, phiKernel n N u ∂haarK n) * B < ε / 2 := by
      have := mul_lt_mul_of_pos_right h3 hBpos
      have hdiv : ε / (2 * B) * B = ε / 2 := by field_simp
      linarith
    linarith
  linarith

def basisWord {d : ℕ} (w : Fin d → SkewIdx n) : List (SkewMat n) :=
  List.ofFn fun q => skewBasis n (w q)

def cmNorm (m : ℕ) (f : Ksub n → E) : ℝ :=
  ∑ d ∈ Finset.range (m + 1), ∑ w : Fin d → SkewIdx n,
    ⨆ k : Ksub n, ‖lieKw (basisWord w) f k‖

theorem cmNorm_nonneg (m : ℕ) (f : Ksub n → E) : 0 ≤ cmNorm m f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Real.iSup_nonneg fun _ => norm_nonneg _

theorem cmNorm_zero (m : ℕ) : cmNorm m (0 : Ksub n → E) = 0 := by
  unfold cmNorm
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun w _ => ?_
  simp [lieKw_zero_fun]

theorem cmNorm_add_le {m : ℕ} {f g : Ksub n → E} (hf : IsCK m f) (hg : IsCK m g) :
    cmNorm m (f + g) ≤ cmNorm m f + cmNorm m g := by
  unfold cmNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw : (basisWord w).length ≤ m := by
    simp only [basisWord, List.length_ofFn]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hbf : BddAbove (Set.range fun k : Ksub n => ‖lieKw (basisWord w) f k‖) :=
    (isCompact_univ.image (isCK_lieKw hf hw).continuous.norm).bddAbove.mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨k, Set.mem_univ k, rfl⟩)
  have hbg : BddAbove (Set.range fun k : Ksub n => ‖lieKw (basisWord w) g k‖) :=
    (isCompact_univ.image (isCK_lieKw hg hw).continuous.norm).bddAbove.mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨k, Set.mem_univ k, rfl⟩)
  refine ciSup_le fun k => ?_
  rw [lieKw_add_fun hf hg hw, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (le_ciSup hbf k) (le_ciSup hbg k))

theorem cmNorm_smul (m : ℕ) (c : ℂ) (f : Ksub n → E) :
    cmNorm m (c • f) = ‖c‖ * cmNorm m f := by
  unfold cmNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [lieKw_smul_fun, Pi.smul_apply, norm_smul]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem tendsto_cmNorm_convK_phiKernel [CompleteSpace E] {m : ℕ} {f : Ksub n → E} (hf : IsCK m f) :
    Tendsto (fun N => cmNorm m (convK f (phiKernelC n N) - f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set T : ℕ := ∑ d ∈ Finset.range (m + 1), Fintype.card (Fin d → SkewIdx n)
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hidx : ∀ (d : Fin (m + 1)) (w : Fin d.val → SkewIdx n),
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : Ksub n,
        ‖lieKw (basisWord w) (convK f (phiKernelC n N)) k - lieKw (basisWord w) f k‖ <
          ε / ((T : ℝ) + 1) := fun d w =>
    tendsto_lieKw_convK_phiKernel hf (w := basisWord w)
      (by simp only [basisWord, List.length_ofFn]; exact Nat.lt_succ_iff.mp d.isLt)
      (ε / ((T : ℝ) + 1)) (div_pos hε hTpos)
  choose N₀ hN₀ using hidx
  let Nmax : ℕ := Finset.univ.sup fun p : Σ d : Fin (m + 1), Fin d.val → SkewIdx n => N₀ p.1 p.2
  refine ⟨Nmax, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cmNorm_nonneg m _)]
  have hconv_ck : IsCK m (convK f (phiKernelC n N)) := isCK_convK hf (continuous_phiKernelC n N)
  have hle : cmNorm m (convK f (phiKernelC n N) - f) ≤
      (T : ℝ) * (ε / ((T : ℝ) + 1)) := by
    unfold cmNorm
    have hTcast : (T : ℝ) * (ε / ((T : ℝ) + 1)) =
        ∑ d ∈ Finset.range (m + 1), ∑ _w : Fin d → SkewIdx n, (ε / ((T : ℝ) + 1)) := by
      simp [T, Finset.sum_mul, Nat.cast_sum]
    rw [hTcast]
    refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun w _ => ?_
    have hdlt : d < m + 1 := Finset.mem_range.mp hd
    have hw : (basisWord w).length ≤ m := by
      simp only [basisWord, List.length_ofFn]
      exact Nat.lt_succ_iff.mp hdlt
    refine ciSup_le fun k => ?_
    rw [lieKw_sub_fun hconv_ck hf hw, Pi.sub_apply]
    have hge : N₀ ⟨d, hdlt⟩ w ≤ N :=
      (Finset.le_sup (f := fun p : Σ d : Fin (m + 1), Fin d.val → SkewIdx n => N₀ p.1 p.2)
        (Finset.mem_univ ⟨⟨d, hdlt⟩, w⟩)).trans hN
    exact (hN₀ ⟨d, hdlt⟩ w N hge k).le
  have hlt : (T : ℝ) * (ε / ((T : ℝ) + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hTpos]
    nlinarith
  exact hle.trans_lt hlt

def convG (f : GL (Fin n) ℝ → E) (Φ : Ksub n → ℂ) (g : GL (Fin n) ℝ) : E :=
  ∫ u : Ksub n, Φ u • f (g * u.1) ∂haarK n

theorem convG_left_equiv [CompleteSpace E] {f : GL (Fin n) ℝ → E} (hf : Continuous f)
    {Φ : Ksub n → ℂ} (hΦ : Continuous Φ) (p : GL (Fin n) ℝ) (L : E →L[ℂ] E)
    (heq : ∀ g : GL (Fin n) ℝ, f (p * g) = L (f g)) (g : GL (Fin n) ℝ) :
    convG f Φ (p * g) = L (convG f Φ g) := by
  have hint : Integrable (fun u : Ksub n => Φ u • f (g * u.1)) (haarK n) :=
    (hΦ.smul (hf.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold convG
  rw [← L.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [mul_assoc, heq (g * u.1), map_smul]

theorem rTrG_convG (f : GL (Fin n) ℝ → E) (Φ : Ksub n → ℂ) (h : Ksub n) :
    rTrG h (convG f Φ) = convG f (fun u => Φ (h⁻¹ * u)) := by
  funext g
  change ∫ u : Ksub n, Φ u • f (g * h.1 * u.1) ∂haarK n =
    ∫ u : Ksub n, Φ (h⁻¹ * u) • f (g * u.1) ∂haarK n
  rw [← integral_mul_left_eq_self (μ := haarK n) (fun u => Φ (h⁻¹ * u) • f (g * u.1)) h]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [mul_assoc]

theorem convG_isKFinite_of_mem_polySpace {N : ℕ} {f : GL (Fin n) ℝ → E} (hf : Continuous f)
    {Φ : Ksub n → ℂ} (hΦ : Φ ∈ polySpace n N) :
    IsKFinite (rTrG (n := n) (E := E)) (convG f Φ) := by
  have : FiniteDimensional ℂ (polySpace n N) := finiteDimensional_polySpace n N
  let L : polySpace n N →ₗ[ℂ] (GL (Fin n) ℝ → E) :=
    { toFun := fun Ψ => convG f Ψ.1
      map_add' := fun Ψ₁ Ψ₂ => by
        funext g
        simp only [convG, Submodule.coe_add, Pi.add_apply, add_smul]
        exact integral_add
          (((continuous_of_mem_polySpace Ψ₁.2).smul
            (hf.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((continuous_of_mem_polySpace Ψ₂.2).smul
            (hf.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c Ψ => by
        funext g
        simp only [convG, SetLike.val_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact integral_smul c _ }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) ?_
  rw [kOrbitSpan, Submodule.span_le]
  rintro _ ⟨h, rfl⟩
  dsimp only
  rw [rTrG_convG]
  exact ⟨⟨fun u => Φ (h⁻¹ * u), polySpace_left_inv n N hΦ h⁻¹⟩, rfl⟩

end SmoothConvolution

section UnitaryGKDecomposition

structure UnitaryGKModule (K 𝔤 M : Type*) [Group K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] where
  kAct : K → M →ₗ[ℂ] M
  kAct_one : ∀ x, kAct 1 x = x
  kAct_mul : ∀ k₁ k₂ x, kAct (k₁ * k₂) x = kAct k₁ (kAct k₂ x)
  kAct_unitary : ∀ k x y, ⟪kAct k x, kAct k y⟫_ℂ = ⟪x, y⟫_ℂ
  kFinite : ∀ x : M, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => kAct k x))
  gAct : 𝔤 → M →ₗ[ℂ] M
  gAct_skew : ∀ X x y, ⟪gAct X x, y⟫_ℂ + ⟪x, gAct X y⟫_ℂ = 0

namespace UnitaryGKModule

variable {K 𝔤 M : Type*} [Group K] [NormedAddCommGroup M] [InnerProductSpace ℂ M]

def orth (U : Submodule ℂ M) : Submodule ℂ M := Submodule.orthogonal U

theorem mem_orth {U : Submodule ℂ M} {y : M} : y ∈ orth U ↔ ∀ x ∈ U, ⟪x, y⟫_ℂ = 0 :=
  Submodule.mem_orthogonal U y

def IsKSubmodule (m : UnitaryGKModule K 𝔤 M) (U : Submodule ℂ M) : Prop :=
  ∀ k : K, ∀ x ∈ U, m.kAct k x ∈ U

def IsGKSubmodule (m : UnitaryGKModule K 𝔤 M) (U : Submodule ℂ M) : Prop :=
  m.IsKSubmodule U ∧ ∀ X : 𝔤, ∀ x ∈ U, m.gAct X x ∈ U

def IsKIrreducible (m : UnitaryGKModule K 𝔤 M) (S : Submodule ℂ M) : Prop :=
  m.IsKSubmodule S ∧ S ≠ ⊥ ∧ ∀ U : Submodule ℂ M, m.IsKSubmodule U → U ≤ S → U = ⊥ ∨ U = S

def IsGKIrreducible (m : UnitaryGKModule K 𝔤 M) (U : Submodule ℂ M) : Prop :=
  m.IsGKSubmodule U ∧ U ≠ ⊥ ∧ ∀ V : Submodule ℂ M, m.IsGKSubmodule V → V ≤ U → V = ⊥ ∨ V = U

def genGK (m : UnitaryGKModule K 𝔤 M) (S : Submodule ℂ M) : Submodule ℂ M :=
  sInf {U : Submodule ℂ M | m.IsGKSubmodule U ∧ S ≤ U}

theorem le_genGK (m : UnitaryGKModule K 𝔤 M) (S : Submodule ℂ M) : S ≤ m.genGK S :=
  le_sInf fun _ h => h.2

theorem isGKSubmodule_genGK (m : UnitaryGKModule K 𝔤 M) (S : Submodule ℂ M) :
    m.IsGKSubmodule (m.genGK S) := by
  refine ⟨fun k x hx => ?_, fun X x hx => ?_⟩
  · refine Submodule.mem_sInf.mpr fun U hU => hU.1.1 k x (Submodule.mem_sInf.mp hx U hU)
  · refine Submodule.mem_sInf.mpr fun U hU => hU.1.2 X x (Submodule.mem_sInf.mp hx U hU)

theorem genGK_le (m : UnitaryGKModule K 𝔤 M) {S U : Submodule ℂ M}
    (hU : m.IsGKSubmodule U) (hSU : S ≤ U) : m.genGK S ≤ U :=
  sInf_le ⟨hU, hSU⟩

theorem isKSubmodule_orth (m : UnitaryGKModule K 𝔤 M) {U : Submodule ℂ M}
    (hU : m.IsKSubmodule U) : m.IsKSubmodule (orth U) := by
  intro k y hy
  rw [mem_orth] at hy ⊢
  intro x hx
  have h1 := m.kAct_unitary k⁻¹ x (m.kAct k y)
  rw [← m.kAct_mul, inv_mul_cancel, m.kAct_one] at h1
  rw [← h1]
  exact hy (m.kAct k⁻¹ x) (hU k⁻¹ x hx)

theorem isGKSubmodule_orth (m : UnitaryGKModule K 𝔤 M) {U : Submodule ℂ M}
    (hU : m.IsGKSubmodule U) : m.IsGKSubmodule (orth U) := by
  refine ⟨m.isKSubmodule_orth hU.1, fun X y hy => ?_⟩
  rw [mem_orth] at hy ⊢
  intro x hx
  have hskew := m.gAct_skew X x y
  have h0 : ⟪m.gAct X x, y⟫_ℂ = 0 := hy (m.gAct X x) (hU.2 X x hx)
  rw [h0, zero_add] at hskew
  exact hskew

theorem isKSubmodule_inf (m : UnitaryGKModule K 𝔤 M) {U V : Submodule ℂ M}
    (hU : m.IsKSubmodule U) (hV : m.IsKSubmodule V) : m.IsKSubmodule (U ⊓ V) :=
  fun k x hx => ⟨hU k x hx.1, hV k x hx.2⟩

theorem isGKSubmodule_inf (m : UnitaryGKModule K 𝔤 M) {U V : Submodule ℂ M}
    (hU : m.IsGKSubmodule U) (hV : m.IsGKSubmodule V) : m.IsGKSubmodule (U ⊓ V) :=
  ⟨m.isKSubmodule_inf hU.1 hV.1, fun X x hx => ⟨hU.2 X x hx.1, hV.2 X x hx.2⟩⟩

theorem isKSubmodule_sup (m : UnitaryGKModule K 𝔤 M) {U V : Submodule ℂ M}
    (hU : m.IsKSubmodule U) (hV : m.IsKSubmodule V) : m.IsKSubmodule (U ⊔ V) := by
  intro k x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (hU k u hu) (hV k v hv)

def finProj (F : Submodule ℂ M) [FiniteDimensional ℂ F] : M →ₗ[ℂ] M where
  toFun x := ∑ i, ⟪((stdOrthonormalBasis ℂ F i : F) : M), x⟫_ℂ •
    ((stdOrthonormalBasis ℂ F i : F) : M)
  map_add' x y := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem finProj_mem (F : Submodule ℂ M) [FiniteDimensional ℂ F] (x : M) : finProj F x ∈ F := by
  change ∑ i, ⟪((stdOrthonormalBasis ℂ F i : F) : M), x⟫_ℂ •
    ((stdOrthonormalBasis ℂ F i : F) : M) ∈ F
  exact F.sum_mem fun i _ => F.smul_mem _ (stdOrthonormalBasis ℂ F i).2

theorem sub_finProj_mem_orth (F : Submodule ℂ M) [FiniteDimensional ℂ F] (x : M) :
    x - finProj F x ∈ orth F := by
  rw [mem_orth]
  intro y hy
  set b := stdOrthonormalBasis ℂ F
  have hy_eq : (⟨y, hy⟩ : F) = ∑ j, ⟪b j, (⟨y, hy⟩ : F)⟫_ℂ • b j := (b.sum_repr' ⟨y, hy⟩).symm
  have hy_val : y = ∑ j, ⟪((b j : F) : M), y⟫_ℂ • ((b j : F) : M) := by
    have := congrArg Subtype.val hy_eq
    simpa [AddSubmonoidClass.coe_finsetSum] using this
  have hbasis : ∀ j, ⟪((b j : F) : M), x - finProj F x⟫_ℂ = 0 := fun j => by
    rw [inner_sub_right, finProj, LinearMap.coe_mk, AddHom.coe_mk, inner_sum]
    have hsum : ∑ i, ⟪((b j : F) : M), ⟪((b i : F) : M), x⟫_ℂ • ((b i : F) : M)⟫_ℂ =
        ⟪((b j : F) : M), x⟫_ℂ := by
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right]
        have h1 : ⟪((b j : F) : M), ((b j : F) : M)⟫_ℂ = 1 := by
          change ⟪b j, b j⟫_ℂ = 1
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
          simp
        rw [h1, mul_one]
      · intro i _ hij
        rw [inner_smul_right]
        have h0 : ⟪((b j : F) : M), ((b i : F) : M)⟫_ℂ = 0 := by
          change ⟪b j, b i⟫_ℂ = 0
          exact b.orthonormal.2 hij.symm
        rw [h0, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum, sub_self]
  rw [hy_val, sum_inner]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_smul_left, hbasis j, mul_zero]

theorem finProj_unique (F : Submodule ℂ M) [FiniteDimensional ℂ F] {x u w : M}
    (hu : u ∈ F) (hw : w ∈ orth F) (heq : x = u + w) : u = finProj F x := by
  have h1 : u - finProj F x ∈ F := F.sub_mem hu (finProj_mem F x)
  have h2 : u - finProj F x ∈ orth F := by
    have e : u - finProj F x = (x - finProj F x) - w := by rw [heq]; abel
    rw [e]
    exact (orth F).sub_mem (sub_finProj_mem_orth F x) hw
  have h0 : ⟪u - finProj F x, u - finProj F x⟫_ℂ = 0 :=
    mem_orth.mp h2 _ h1
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem finProj_eq_self_of_mem (F : Submodule ℂ M) [FiniteDimensional ℂ F] {x : M} (hx : x ∈ F) :
    finProj F x = x :=
  (finProj_unique F hx (orth F).zero_mem (add_zero x).symm).symm

theorem finProj_kAct (m : UnitaryGKModule K 𝔤 M) (F : Submodule ℂ M) [FiniteDimensional ℂ F]
    (hF : m.IsKSubmodule F) (k : K) (x : M) :
    finProj F (m.kAct k x) = m.kAct k (finProj F x) := by
  have heq : m.kAct k x = m.kAct k (finProj F x) + m.kAct k (x - finProj F x) := by
    rw [← map_add, add_sub_cancel]
  exact (finProj_unique F (hF k _ (finProj_mem F x))
    (m.isKSubmodule_orth hF k _ (sub_finProj_mem_orth F x)) heq).symm

theorem finite_k_decomp_step {E U : Submodule ℂ M}
    [FiniteDimensional ℂ E] (hU : U ≤ E) :
    ∀ x ∈ E, ∃ u ∈ U, ∃ w ∈ E ⊓ orth U, x = u + w := by
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  intro x hx
  refine ⟨finProj U x, finProj_mem U x, x - finProj U x,
    ⟨E.sub_mem hx (hU (finProj_mem U x)), sub_finProj_mem_orth U x⟩, by abel⟩

theorem exists_fin_k_irred_decomp (m : UnitaryGKModule K 𝔤 M) (E : Submodule ℂ M)
    [FiniteDimensional ℂ E] (hE : m.IsKSubmodule E) :
    ∃ L : List (Submodule ℂ M), (∀ S ∈ L, m.IsKIrreducible S ∧ S ≤ E) ∧
      E = L.foldr (· ⊔ ·) ⊥ := by
  suffices h : ∀ d : ℕ, ∀ E : Submodule ℂ M, [FiniteDimensional ℂ E] →
      Module.finrank ℂ E ≤ d → m.IsKSubmodule E →
      ∃ L : List (Submodule ℂ M), (∀ S ∈ L, m.IsKIrreducible S ∧ S ≤ E) ∧
        E = L.foldr (· ⊔ ·) ⊥ from
    h (Module.finrank ℂ E) E le_rfl hE
  intro d
  induction d with
  | zero =>
    intro E _ hd _
    have hbot : E = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    exact ⟨[], by simp, by simp [hbot]⟩
  | succ d ih =>
    intro E _ hd hE
    by_cases hbot : E = ⊥
    · exact ⟨[], by simp, by simp [hbot]⟩
    · have hex : ∃ n : ℕ, ∃ S : Submodule ℂ M, m.IsKSubmodule S ∧ S ≤ E ∧ S ≠ ⊥ ∧
          Module.finrank ℂ S = n :=
        ⟨Module.finrank ℂ E, E, hE, le_rfl, hbot, rfl⟩
      classical
      let n₀ := Nat.find hex
      obtain ⟨S, hSK, hSE, hSne, hSdim⟩ := Nat.find_spec hex
      have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSE
      have hSirr : m.IsKIrreducible S := by
        refine ⟨hSK, hSne, fun U hUK hUS => ?_⟩
        by_cases hUbot : U = ⊥
        · exact Or.inl hUbot
        · right
          have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le (hUS.trans hSE)
          have hle : Module.finrank ℂ U ≤ Module.finrank ℂ S := Submodule.finrank_mono hUS
          have hge : n₀ ≤ Module.finrank ℂ U :=
            Nat.find_min' hex ⟨U, hUK, hUS.trans hSE, hUbot, rfl⟩
          exact Submodule.eq_of_le_of_finrank_eq hUS (le_antisymm hle (hSdim.symm ▸ hge))
      let E' : Submodule ℂ M := E ⊓ orth S
      have : FiniteDimensional ℂ E' := Submodule.finiteDimensional_of_le inf_le_left
      have hE'K : m.IsKSubmodule E' := m.isKSubmodule_inf hE (m.isKSubmodule_orth hSK)
      have hsup : E = S ⊔ E' := by
        apply le_antisymm
        · intro x hx
          obtain ⟨u, hu, w, hw, rfl⟩ := finite_k_decomp_step hSE x hx
          exact Submodule.add_mem_sup hu hw
        · exact sup_le hSE inf_le_left
      have hdisj : Disjoint S E' := by
        rw [Submodule.disjoint_def]
        intro x hxS hxE'
        exact inner_self_eq_zero.mp (mem_orth.mp hxE'.2 x hxS)
      have hsum_dim : Module.finrank ℂ S + Module.finrank ℂ E' = Module.finrank ℂ E := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq S E'
        rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at h1
        exact h1.symm
      have hSpos : 0 < Module.finrank ℂ S :=
        Nat.pos_of_ne_zero (fun h0 => hSne (Submodule.finrank_eq_zero.mp h0))
      have hE'le : Module.finrank ℂ E' ≤ d := by omega
      obtain ⟨L, hL, hE'eq⟩ := ih E' hE'le hE'K
      refine ⟨S :: L, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hTL
        · exact ⟨hSirr, hSE⟩
        · exact ⟨(hL T hTL).1, (hL T hTL).2.trans inf_le_left⟩
      · simp only [List.foldr_cons, ← hE'eq, hsup]

def isotypicSpan (m : UnitaryGKModule K 𝔤 M) (S : Submodule ℂ M) : Submodule ℂ M :=
  Submodule.span ℂ {y : M | ∃ (f : S →ₗ[ℂ] M),
    (∀ (k : K) (x : S), ∀ hx : m.kAct k x.1 ∈ S, f ⟨m.kAct k x.1, hx⟩ = m.kAct k (f x)) ∧
    y ∈ LinearMap.range f}

theorem isKSubmodule_isotypicSpan (m : UnitaryGKModule K 𝔤 M) {S : Submodule ℂ M}
    (hS : m.IsKSubmodule S) : m.IsKSubmodule (m.isotypicSpan S) := by
  intro k y hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | mem y₀ hy₀ =>
    obtain ⟨f, hf, x, rfl⟩ := hy₀
    have hkx : m.kAct k x.1 ∈ S := hS k x.1 x.2
    rw [← hf k x hkx]
    exact Submodule.subset_span ⟨f, hf, ⟨m.kAct k x.1, hkx⟩, rfl⟩
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact (m.isotypicSpan S).add_mem ih1 ih2
  | smul c _ _ ih => rw [map_smul]; exact (m.isotypicSpan S).smul_mem c ih

theorem le_isotypicSpan (m : UnitaryGKModule K 𝔤 M) (S : Submodule ℂ M) :
    S ≤ m.isotypicSpan S := by
  intro x hx
  exact Submodule.subset_span ⟨S.subtype, fun _ _ _ => rfl, ⟨x, hx⟩, rfl⟩

def IsKAdmissible (m : UnitaryGKModule K 𝔤 M) : Prop :=
  ∀ S : Submodule ℂ M, m.IsKIrreducible S → FiniteDimensional ℂ (m.isotypicSpan S)

def IsSaturatedKSpace (m : UnitaryGKModule K 𝔤 M) (F : Submodule ℂ M) : Prop :=
  m.IsKSubmodule F ∧ FiniteDimensional ℂ F ∧
  ∀ f : F →ₗ[ℂ] orth F,
    (∀ (k : K) (x : F) (hx : m.kAct k x.1 ∈ F), (f ⟨m.kAct k x.1, hx⟩).1 = m.kAct k (f x).1) →
    f = 0

theorem foldr_iso_le (m : UnitaryGKModule K 𝔤 M) {F : Submodule ℂ M} :
    ∀ L' : List (Submodule ℂ M), (∀ S ∈ L', m.isotypicSpan S ≤ F) →
      L'.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥ ≤ F
  | [], _ => bot_le
  | S :: L', h => by
    simp only [List.foldr_cons]
    exact sup_le (h S (List.mem_cons_self ..))
      (foldr_iso_le m L' fun T hT => h T (List.mem_cons_of_mem _ hT))

theorem exists_saturated_of_admissible (m : UnitaryGKModule K 𝔤 M) (hadm : m.IsKAdmissible)
    (E : Submodule ℂ M) [FiniteDimensional ℂ E] (hE : m.IsKSubmodule E) :
    ∃ F : Submodule ℂ M, E ≤ F ∧ m.IsSaturatedKSpace F := by
  obtain ⟨L, hL, hEeq⟩ := m.exists_fin_k_irred_decomp E hE
  let F : Submodule ℂ M := L.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥
  have hFK : m.IsKSubmodule F := by
    have haux : ∀ L' : List (Submodule ℂ M), (∀ S ∈ L', m.IsKIrreducible S) →
        m.IsKSubmodule (L'.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥) := by
      intro L'
      induction L' with
      | nil => intro _ k x hx; simp only [List.foldr_nil, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
      | cons S L' ih =>
        intro h
        simp only [List.foldr_cons]
        exact m.isKSubmodule_sup (m.isKSubmodule_isotypicSpan (h S (List.mem_cons_self ..)).1)
          (ih fun T hT => h T (List.mem_cons_of_mem _ hT))
    exact haux L fun S hS => (hL S hS).1
  have hFfd : FiniteDimensional ℂ F := by
    have haux : ∀ L' : List (Submodule ℂ M), (∀ S ∈ L', m.IsKIrreducible S) →
        FiniteDimensional ℂ ↥(L'.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥) := by
      intro L'
      induction L' with
      | nil => intro _; simp only [List.foldr_nil]; exact inferInstanceAs (FiniteDimensional ℂ ↥(⊥ : Submodule ℂ M))
      | cons S L' ih =>
        intro h
        simp only [List.foldr_cons]
        have h1 : FiniteDimensional ℂ ↥(m.isotypicSpan S) := hadm S (h S (List.mem_cons_self ..))
        have h2 : FiniteDimensional ℂ ↥(L'.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥) :=
          ih fun T hT => h T (List.mem_cons_of_mem _ hT)
        exact Submodule.finiteDimensional_sup (m.isotypicSpan S) _
    exact haux L fun S hS => (hL S hS).1
  have hEF : E ≤ F := by
    rw [hEeq]
    have haux : ∀ L' : List (Submodule ℂ M),
        L'.foldr (· ⊔ ·) ⊥ ≤ L'.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥ := by
      intro L'
      induction L' with
      | nil => exact le_rfl
      | cons S L' ih =>
        simp only [List.foldr_cons]
        exact sup_le_sup (m.le_isotypicSpan S) ih
    exact haux L
  have hS_le_F : ∀ S ∈ L, m.isotypicSpan S ≤ F := by
    have haux : ∀ L' : List (Submodule ℂ M), ∀ S ∈ L',
        m.isotypicSpan S ≤ L'.foldr (fun T acc => m.isotypicSpan T ⊔ acc) ⊥ := by
      intro L'
      induction L' with
      | nil => intro _ h; exact absurd h List.not_mem_nil
      | cons T L' ih =>
        intro S hS
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hS with rfl | hTL'
        · exact le_sup_left
        · exact (ih S hTL').trans le_sup_right
    exact haux L
  refine ⟨F, hEF, hFK, hFfd, fun φ hφ => ?_⟩
  have hiso_zero : ∀ S : Submodule ℂ M, (hSF : m.isotypicSpan S ≤ F) →
      ∀ (w : M) (hw : w ∈ m.isotypicSpan S), (φ ⟨w, hSF hw⟩).1 = 0 := by
    intro S hSF w hw
    induction hw using Submodule.span_induction with
    | zero =>
      change (φ 0).1 = 0
      rw [map_zero]
      rfl
    | mem w₀ hw₀ =>
      obtain ⟨g, hg, z, rfl⟩ := hw₀
      let ψ : S →ₗ[ℂ] M :=
        { toFun := fun s => (φ ⟨g s, hSF (Submodule.subset_span ⟨g, hg, s, rfl⟩)⟩).1
          map_add' := fun s₁ s₂ => by
            have hadd : (⟨g (s₁ + s₂), hSF (Submodule.subset_span ⟨g, hg, s₁ + s₂, rfl⟩)⟩ : F) =
                ⟨g s₁, hSF (Submodule.subset_span ⟨g, hg, s₁, rfl⟩)⟩ +
                ⟨g s₂, hSF (Submodule.subset_span ⟨g, hg, s₂, rfl⟩)⟩ := by
              ext; exact map_add g s₁ s₂
            rw [hadd, map_add, Submodule.coe_add]
          map_smul' := fun c s => by
            have hsm : (⟨g (c • s), hSF (Submodule.subset_span ⟨g, hg, c • s, rfl⟩)⟩ : F) =
                c • ⟨g s, hSF (Submodule.subset_span ⟨g, hg, s, rfl⟩)⟩ := by
              ext; exact map_smul g c s
            rw [hsm, map_smul]; rfl }
      have hψ_eq : ∀ (k : K) (s : S) (hs : m.kAct k s.1 ∈ S),
          ψ ⟨m.kAct k s.1, hs⟩ = m.kAct k (ψ s) := fun k s hs => by
        change (φ ⟨g ⟨m.kAct k s.1, hs⟩,
          hSF (Submodule.subset_span ⟨g, hg, ⟨m.kAct k s.1, hs⟩, rfl⟩)⟩).1 =
          m.kAct k (φ ⟨g s, hSF (Submodule.subset_span ⟨g, hg, s, rfl⟩)⟩).1
        have hgs : g ⟨m.kAct k s.1, hs⟩ = m.kAct k (g s) := hg k s hs
        have hmk : (⟨g ⟨m.kAct k s.1, hs⟩, hSF (Submodule.subset_span ⟨g, hg, ⟨m.kAct k s.1, hs⟩, rfl⟩)⟩ : F) =
            ⟨m.kAct k (g s), hFK k (g s) (hSF (Submodule.subset_span ⟨g, hg, s, rfl⟩))⟩ :=
          Subtype.ext hgs
        rw [hmk]
        exact hφ k ⟨g s, hSF (Submodule.subset_span ⟨g, hg, s, rfl⟩)⟩ _
      have hmemF : ψ z ∈ F := hSF (Submodule.subset_span ⟨ψ, hψ_eq, z, rfl⟩)
      have hmemO : ψ z ∈ orth F := (φ _).2
      exact inner_self_eq_zero.mp (mem_orth.mp hmemO _ hmemF)
    | add w₁ w₂ hw₁ hw₂ ih1 ih2 =>
      have hadd : (⟨w₁ + w₂, F.add_mem (hSF hw₁) (hSF hw₂)⟩ : F) =
          ⟨w₁, hSF hw₁⟩ + ⟨w₂, hSF hw₂⟩ := rfl
      rw [hadd, map_add, Submodule.coe_add, ih1, ih2, add_zero]
    | smul c w₁ hw₁ ih1 =>
      have hsm : (⟨c • w₁, F.smul_mem c (hSF hw₁)⟩ : F) = c • ⟨w₁, hSF hw₁⟩ := rfl
      rw [hsm, map_smul, SetLike.val_smul, ih1, smul_zero]
  have hfold_zero : ∀ L' : List (Submodule ℂ M), (hsub : ∀ S ∈ L', m.isotypicSpan S ≤ F) →
      ∀ (y : M) (hy : y ∈ L'.foldr (fun S acc => m.isotypicSpan S ⊔ acc) ⊥),
        (φ ⟨y, foldr_iso_le m L' hsub hy⟩).1 = 0 := by
    intro L'
    induction L' with
    | nil =>
      intro _ y hy
      simp only [List.foldr_nil, Submodule.mem_bot] at hy
      subst hy
      change (φ 0).1 = 0
      rw [map_zero]
      rfl
    | cons S L'' ih =>
      intro hsub y hy
      simp only [List.foldr_cons] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
      have huF : u ∈ F := hsub S (List.mem_cons_self ..) hu
      have hsub'' : ∀ T ∈ L'', m.isotypicSpan T ≤ F := fun T hT => hsub T (List.mem_cons_of_mem _ hT)
      have hvF : v ∈ F := foldr_iso_le m L'' hsub'' hv
      have heq : (⟨u + v, foldr_iso_le m (S :: L'') hsub (Submodule.add_mem_sup hu hv)⟩ : F) =
          ⟨u, huF⟩ + ⟨v, hvF⟩ := rfl
      rw [heq, map_add, Submodule.coe_add, hiso_zero S (hsub S (List.mem_cons_self ..)) u hu,
        ih hsub'' v hv, add_zero]
  ext x
  exact hfold_zero L hS_le_F x.1 x.2

theorem finProj_mem_of_saturated (m : UnitaryGKModule K 𝔤 M) {F U : Submodule ℂ M}
    [FiniteDimensional ℂ F] (hF : m.IsSaturatedKSpace F) (hU : m.IsKSubmodule U) {u : M}
    (hu : u ∈ U) : finProj F u ∈ U := by
  let W : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : K => m.kAct k u)
  have : FiniteDimensional ℂ W := m.kFinite u
  have hWK : m.IsKSubmodule W := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | mem x₀ hx₀ =>
      obtain ⟨k', rfl⟩ := hx₀
      rw [← m.kAct_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact W.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih
  have hWU : W ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hU k u hu
  have huW : u ∈ W := Submodule.subset_span ⟨1, m.kAct_one u⟩
  let P_W : W →ₗ[ℂ] F :=
    { toFun := fun w => ⟨finProj F w.1, finProj_mem F w.1⟩
      map_add' := fun w₁ w₂ => by ext; exact map_add (finProj F) w₁.1 w₂.1
      map_smul' := fun c w => by ext; exact map_smul (finProj F) c w.1 }
  let K₀ : Submodule ℂ M := (LinearMap.ker P_W).map W.subtype
  have hK₀W : K₀ ≤ W := Submodule.map_subtype_le W _
  have hK₀K : m.IsKSubmodule K₀ := by
    intro k x hx
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨⟨m.kAct k w.1, hWK k w.1 w.2⟩, ?_, rfl⟩
    have hw0 : finProj F w.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    change ⟨m.kAct k w.1, hWK k w.1 w.2⟩ ∈ LinearMap.ker P_W
    rw [LinearMap.mem_ker]
    ext
    change finProj F (m.kAct k w.1) = 0
    rw [m.finProj_kAct F hF.1 k w.1, hw0, map_zero]
  let W₁ : Submodule ℂ M := W ⊓ orth K₀
  have : FiniteDimensional ℂ W₁ := Submodule.finiteDimensional_of_le inf_le_left
  have hW₁K : m.IsKSubmodule W₁ := m.isKSubmodule_inf hWK (m.isKSubmodule_orth hK₀K)
  have hW₁inj : ∀ w ∈ W₁, finProj F w = 0 → w = 0 := by
    intro w hw hfw
    have hwK₀ : w ∈ K₀ := ⟨⟨w, hw.1⟩, LinearMap.mem_ker.mpr (Subtype.ext hfw), rfl⟩
    exact inner_self_eq_zero.mp (mem_orth.mp hw.2 w hwK₀)
  let Q : W₁ →ₗ[ℂ] F :=
    { toFun := fun w => ⟨finProj F w.1, finProj_mem F w.1⟩
      map_add' := fun w₁ w₂ => by ext; exact map_add (finProj F) w₁.1 w₂.1
      map_smul' := fun c w => by ext; exact map_smul (finProj F) c w.1 }
  have hQinj : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    exact Subtype.ext (hW₁inj w.1 w.2 (congrArg Subtype.val (LinearMap.mem_ker.mp hw)))
  let R : Submodule ℂ M := (LinearMap.range Q).map F.subtype
  have hRF : R ≤ F := Submodule.map_subtype_le F _
  have : FiniteDimensional ℂ R := Submodule.finiteDimensional_of_le hRF
  have hRK : m.IsKSubmodule R := by
    intro k x hx
    obtain ⟨y, ⟨w, rfl⟩, rfl⟩ := hx
    refine ⟨⟨m.kAct k (finProj F w.1), hF.1 k _ (finProj_mem F w.1)⟩,
      ⟨⟨m.kAct k w.1, hW₁K k w.1 w.2⟩, ?_⟩, rfl⟩
    ext
    exact m.finProj_kAct F hF.1 k w.1
  have hQsurj : ∀ y ∈ R, ∃! w : W₁, finProj F w.1 = y := by
    intro y hy
    obtain ⟨z, ⟨w, hzw⟩, rfl⟩ := hy
    refine ⟨w, congrArg Subtype.val hzw, fun w' hw' =>
      hQinj (Subtype.ext (hw'.trans (congrArg Subtype.val hzw).symm))⟩
  let invQ : R →ₗ[ℂ] W₁ :=
    { toFun := fun y => (hQsurj y.1 y.2).choose
      map_add' := fun y₁ y₂ => by
        apply hQinj
        ext
        change finProj F ((hQsurj (y₁.1 + y₂.1) (R.add_mem y₁.2 y₂.2)).choose.1) =
          finProj F ((hQsurj y₁.1 y₁.2).choose.1 + (hQsurj y₂.1 y₂.2).choose.1)
        rw [map_add, (hQsurj (y₁.1 + y₂.1) (R.add_mem y₁.2 y₂.2)).choose_spec.1,
          (hQsurj y₁.1 y₁.2).choose_spec.1, (hQsurj y₂.1 y₂.2).choose_spec.1]
      map_smul' := fun c y => by
        apply hQinj
        ext
        change finProj F ((hQsurj (c • y.1) (R.smul_mem c y.2)).choose.1) =
          finProj F (c • (hQsurj y.1 y.2).choose.1)
        rw [map_smul, (hQsurj (c • y.1) (R.smul_mem c y.2)).choose_spec.1,
          (hQsurj y.1 y.2).choose_spec.1] }
  have hinvQ_spec : ∀ y : R, finProj F (invQ y).1 = y.1 := fun y =>
    (hQsurj y.1 y.2).choose_spec.1
  let φ : F →ₗ[ℂ] orth F :=
    { toFun := fun x =>
        ⟨(invQ ⟨finProj R x.1, finProj_mem R x.1⟩).1 -
          finProj F (invQ ⟨finProj R x.1, finProj_mem R x.1⟩).1,
          sub_finProj_mem_orth F _⟩
      map_add' := fun x₁ x₂ => by
        ext
        dsimp only
        have hadd : (⟨finProj R (x₁ + x₂).1, finProj_mem R (x₁ + x₂).1⟩ : R) =
            ⟨finProj R x₁.1, finProj_mem R x₁.1⟩ + ⟨finProj R x₂.1, finProj_mem R x₂.1⟩ := by
          ext; exact map_add (finProj R) x₁.1 x₂.1
        rw [hadd, map_add, Submodule.coe_add, map_add, Submodule.coe_add, add_sub_add_comm]
      map_smul' := fun c x => by
        ext
        dsimp only
        have hsm : (⟨finProj R (c • x).1, finProj_mem R (c • x).1⟩ : R) =
            c • ⟨finProj R x.1, finProj_mem R x.1⟩ := by
          ext; exact map_smul (finProj R) c x.1
        rw [hsm, map_smul, SetLike.val_smul, map_smul, RingHom.id_apply, SetLike.val_smul, smul_sub] }
  have hφ_eq : ∀ (k : K) (x : F) (hx : m.kAct k x.1 ∈ F),
      (φ ⟨m.kAct k x.1, hx⟩).1 = m.kAct k (φ x).1 := by
    intro k x hx
    set w := invQ ⟨finProj R x.1, finProj_mem R x.1⟩
    set w' := invQ ⟨finProj R (m.kAct k x.1), finProj_mem R (m.kAct k x.1)⟩
    have hww' : w'.1 = m.kAct k w.1 := by
      have hw'_spec : finProj F w'.1 = finProj R (m.kAct k x.1) :=
        hinvQ_spec ⟨finProj R (m.kAct k x.1), finProj_mem R (m.kAct k x.1)⟩
      have hw_spec : finProj F w.1 = finProj R x.1 :=
        hinvQ_spec ⟨finProj R x.1, finProj_mem R x.1⟩
      have hkw : finProj F (m.kAct k w.1) = finProj R (m.kAct k x.1) := by
        rw [m.finProj_kAct F hF.1 k w.1, hw_spec, ← m.finProj_kAct R hRK k x.1]
      have hQeq : Q w' = Q ⟨m.kAct k w.1, hW₁K k w.1 w.2⟩ :=
        Subtype.ext (hw'_spec.trans hkw.symm)
      exact congrArg Subtype.val (hQinj hQeq)
    change w'.1 - finProj F w'.1 = m.kAct k (w.1 - finProj F w.1)
    rw [hww', m.finProj_kAct F hF.1 k w.1, map_sub]
  have hφ0 : φ = 0 := hF.2.2 φ hφ_eq
  have hW₁_le_F : W₁ ≤ F := by
    intro w hw
    have hfwR : finProj F w ∈ R := ⟨Q ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
    have h0 := congrArg Subtype.val (LinearMap.congr_fun hφ0 ⟨finProj F w, finProj_mem F w⟩)
    change (invQ ⟨finProj R (finProj F w), finProj_mem R (finProj F w)⟩).1 -
      finProj F (invQ ⟨finProj R (finProj F w), finProj_mem R (finProj F w)⟩).1 = 0 at h0
    have hinv_eq : (invQ ⟨finProj R (finProj F w), finProj_mem R (finProj F w)⟩).1 = w := by
      have h1 : finProj F (invQ ⟨finProj R (finProj F w), finProj_mem R (finProj F w)⟩).1 =
          finProj F w :=
        (hinvQ_spec ⟨finProj R (finProj F w), finProj_mem R (finProj F w)⟩).trans
          (finProj_eq_self_of_mem R hfwR)
      exact congrArg Subtype.val (hQinj (show Q (invQ _) = Q ⟨w, hw⟩ from Subtype.ext h1))
    rw [hinv_eq, sub_eq_zero] at h0
    rw [h0]
    exact finProj_mem F w
  obtain ⟨u₀, hu₀, u₁, hu₁, hu_eq⟩ := finite_k_decomp_step hK₀W u huW
  have hu₀_proj : finProj F u₀ = 0 := by
    obtain ⟨w, hw, rfl⟩ := hu₀
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hw)
  have hproj : finProj F u = u₁ := by
    rw [hu_eq, map_add, hu₀_proj, zero_add, finProj_eq_self_of_mem F (hW₁_le_F hu₁)]
  rw [hproj]
  exact hWU hu₁.1

theorem saturated_inter_decomp (m : UnitaryGKModule K 𝔤 M) {F U : Submodule ℂ M}
    (hF : m.IsSaturatedKSpace F) (hU : m.IsKSubmodule U) {x : M} (hx : x ∈ F) :
    ∃ u ∈ F ⊓ U, ∃ w ∈ F ⊓ orth U, x = u + w := by
  have : FiniteDimensional ℂ F := hF.2.1
  have : FiniteDimensional ℂ ↥(F ⊓ U) := Submodule.finiteDimensional_of_le inf_le_left
  let u := finProj (F ⊓ U) x
  let w := x - u
  have hu : u ∈ F ⊓ U := finProj_mem (F ⊓ U) x
  have hwF : w ∈ F := F.sub_mem hx hu.1
  have hwO : w ∈ orth U := by
    rw [mem_orth]
    intro y hy
    have hpy : finProj F y ∈ F ⊓ U := ⟨finProj_mem F y, m.finProj_mem_of_saturated hF hU hy⟩
    have horth1 : ⟪y - finProj F y, w⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      have := mem_orth.mp (sub_finProj_mem_orth F y) w hwF
      rw [this, map_zero]
    have horth2 : ⟪finProj F y, w⟫_ℂ = 0 :=
      mem_orth.mp (sub_finProj_mem_orth (F ⊓ U) x) _ hpy
    have hsplit : y = (y - finProj F y) + finProj F y := by abel
    rw [hsplit, inner_add_left, horth1, horth2, add_zero]
  refine ⟨u, hu, w, ⟨hwF, hwO⟩, ?_⟩
  dsimp only [w]
  abel

theorem finite_orthogonal_gk_decomp (m : UnitaryGKModule K 𝔤 M) {F : Submodule ℂ M}
    (hF : m.IsSaturatedKSpace F) (N : Submodule ℂ M) (hN : m.IsGKSubmodule N) :
    ∃ L : List (Submodule ℂ M),
      (∀ U ∈ L, m.IsGKIrreducible U ∧ U ≤ N ∧ F ⊓ U ≠ ⊥) ∧
      L.Pairwise (fun U V => U ≤ orth V) ∧
      ∀ v ∈ F ⊓ N, ∃ c : Fin L.length → M,
        (∀ i : Fin L.length, c i ∈ F ⊓ L.get i) ∧ v = ∑ i : Fin L.length, c i := by
  have : FiniteDimensional ℂ F := hF.2.1
  suffices h : ∀ d : ℕ, ∀ N : Submodule ℂ M, m.IsGKSubmodule N →
      Module.finrank ℂ ↥(F ⊓ N) ≤ d →
      ∃ L : List (Submodule ℂ M),
        (∀ U ∈ L, m.IsGKIrreducible U ∧ U ≤ N ∧ F ⊓ U ≠ ⊥) ∧
        L.Pairwise (fun U V => U ≤ orth V) ∧
        ∀ v ∈ F ⊓ N, ∃ c : Fin L.length → M,
          (∀ i : Fin L.length, c i ∈ F ⊓ L.get i) ∧ v = ∑ i : Fin L.length, c i from
    h (Module.finrank ℂ ↥(F ⊓ N)) N hN le_rfl
  intro d
  induction d with
  | zero =>
    intro N _ hd
    have : FiniteDimensional ℂ ↥(F ⊓ N) := Submodule.finiteDimensional_of_le inf_le_left
    have hbot : F ⊓ N = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    refine ⟨[], by simp, List.Pairwise.nil, fun v hv => ?_⟩
    rw [hbot, Submodule.mem_bot] at hv
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hv]⟩
  | succ d ih =>
    intro N hN hd
    have : FiniteDimensional ℂ ↥(F ⊓ N) := Submodule.finiteDimensional_of_le inf_le_left
    by_cases hbot : F ⊓ N = ⊥
    · refine ⟨[], by simp, List.Pairwise.nil, fun v hv => ?_⟩
      rw [hbot, Submodule.mem_bot] at hv
      exact ⟨Fin.elim0, fun i => i.elim0, by simp [hv]⟩
    · have hex : ∃ n : ℕ, ∃ U : Submodule ℂ M, m.IsGKSubmodule U ∧ U ≤ N ∧ F ⊓ U ≠ ⊥ ∧
          Module.finrank ℂ ↥(F ⊓ U) = n :=
        ⟨Module.finrank ℂ ↥(F ⊓ N), N, hN, le_rfl, hbot, rfl⟩
      classical
      let n₀ := Nat.find hex
      obtain ⟨U₀, hU₀GK, hU₀N, hU₀ne, hU₀dim⟩ := Nat.find_spec hex
      let M₀ : Submodule ℂ M := m.genGK (F ⊓ U₀)
      have hM₀GK : m.IsGKSubmodule M₀ := m.isGKSubmodule_genGK (F ⊓ U₀)
      have hM₀U₀ : M₀ ≤ U₀ := m.genGK_le hU₀GK inf_le_right
      have hM₀N : M₀ ≤ N := hM₀U₀.trans hU₀N
      have hFM₀_eq : F ⊓ M₀ = F ⊓ U₀ := by
        apply le_antisymm
        · exact inf_le_inf_left F hM₀U₀
        · exact le_inf inf_le_left (m.le_genGK (F ⊓ U₀))
      have hFM₀ne : F ⊓ M₀ ≠ ⊥ := hFM₀_eq.symm ▸ hU₀ne
      have hM₀ne : M₀ ≠ ⊥ := fun h0 => hFM₀ne (by simp [h0])
      have : FiniteDimensional ℂ ↥(F ⊓ M₀) := Submodule.finiteDimensional_of_le inf_le_left
      have hM₀irr : m.IsGKIrreducible M₀ := by
        refine ⟨hM₀GK, hM₀ne, fun A hAGK hAM₀ => ?_⟩
        let B : Submodule ℂ M := M₀ ⊓ orth A
        have hBGK : m.IsGKSubmodule B := m.isGKSubmodule_inf hM₀GK (m.isGKSubmodule_orth hAGK)
        have hFA_le : F ⊓ A ≤ F ⊓ M₀ := inf_le_inf_left F hAM₀
        have hFB_le : F ⊓ B ≤ F ⊓ M₀ := inf_le_inf_left F inf_le_left
        have hsup : F ⊓ M₀ = (F ⊓ A) ⊔ (F ⊓ B) := by
          apply le_antisymm
          · intro x hx
            obtain ⟨u, hu, w, hw, rfl⟩ := m.saturated_inter_decomp hF hAGK.1 hx.1
            have huM₀ : u ∈ M₀ := hAM₀ hu.2
            have hwM₀ : w ∈ M₀ := by
              have : w = (u + w) - u := by abel
              rw [this]
              exact M₀.sub_mem hx.2 huM₀
            exact Submodule.add_mem_sup hu ⟨hw.1, hwM₀, hw.2⟩
          · exact sup_le hFA_le hFB_le
        have hdisj : Disjoint (F ⊓ A) (F ⊓ B) := by
          rw [Submodule.disjoint_def]
          intro x hxA hxB
          exact inner_self_eq_zero.mp (mem_orth.mp hxB.2.2 x hxA.2)
        have : FiniteDimensional ℂ ↥(F ⊓ A) := Submodule.finiteDimensional_of_le inf_le_left
        have : FiniteDimensional ℂ ↥(F ⊓ B) := Submodule.finiteDimensional_of_le inf_le_left
        have hdimsum : Module.finrank ℂ ↥(F ⊓ A) + Module.finrank ℂ ↥(F ⊓ B) =
            Module.finrank ℂ ↥(F ⊓ M₀) := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ A) (F ⊓ B)
          rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at h1
          exact h1.symm
        by_cases hFAbot : F ⊓ A = ⊥
        · left
          rw [hFAbot, bot_sup_eq] at hsup
          have hFU₀_le_Aorth : F ⊓ U₀ ≤ orth A := by
            rw [← hFM₀_eq, hsup]
            exact inf_le_right.trans inf_le_right
          have hM₀_le_Aorth : M₀ ≤ orth A := m.genGK_le (m.isGKSubmodule_orth hAGK) hFU₀_le_Aorth
          rw [Submodule.eq_bot_iff]
          intro x hxA
          exact inner_self_eq_zero.mp (mem_orth.mp (hM₀_le_Aorth (hAM₀ hxA)) x hxA)
        · right
          have hFBbot : F ⊓ B = ⊥ := by
            by_contra hFBne
            have hgeA : n₀ ≤ Module.finrank ℂ ↥(F ⊓ A) :=
              Nat.find_min' hex ⟨A, hAGK, hAM₀.trans hM₀N, hFAbot, rfl⟩
            have hgeB : n₀ ≤ Module.finrank ℂ ↥(F ⊓ B) :=
              Nat.find_min' hex ⟨B, hBGK, inf_le_left.trans hM₀N, hFBne, rfl⟩
            have hn₀pos : 0 < n₀ := by
              change 0 < Nat.find hex
              rw [← hU₀dim]
              have : FiniteDimensional ℂ ↥(F ⊓ U₀) := Submodule.finiteDimensional_of_le inf_le_left
              exact Nat.pos_of_ne_zero fun h0 => hU₀ne (Submodule.finrank_eq_zero.mp h0)
            have hM₀dim : Module.finrank ℂ ↥(F ⊓ M₀) = n₀ := by rw [hFM₀_eq, hU₀dim]
            omega
          rw [hFBbot, sup_bot_eq] at hsup
          have hFU₀_le_A : F ⊓ U₀ ≤ A := by
            rw [← hFM₀_eq, hsup]
            exact inf_le_right
          exact le_antisymm hAM₀ (m.genGK_le hAGK hFU₀_le_A)
      let N' : Submodule ℂ M := N ⊓ orth M₀
      have hN'GK : m.IsGKSubmodule N' := m.isGKSubmodule_inf hN (m.isGKSubmodule_orth hM₀GK)
      have : FiniteDimensional ℂ ↥(F ⊓ N') := Submodule.finiteDimensional_of_le inf_le_left
      have hsupN : F ⊓ N = (F ⊓ M₀) ⊔ (F ⊓ N') := by
        apply le_antisymm
        · intro x hx
          obtain ⟨u, hu, w, hw, rfl⟩ := m.saturated_inter_decomp hF hM₀GK.1 hx.1
          have hwN : w ∈ N := by
            have : w = (u + w) - u := by abel
            rw [this]
            exact N.sub_mem hx.2 (hM₀N hu.2)
          exact Submodule.add_mem_sup hu ⟨hw.1, hwN, hw.2⟩
        · exact sup_le (inf_le_inf_left F hM₀N) (inf_le_inf_left F inf_le_left)
      have hdisjN : Disjoint (F ⊓ M₀) (F ⊓ N') := by
        rw [Submodule.disjoint_def]
        intro x hxM hxN'
        exact inner_self_eq_zero.mp (mem_orth.mp hxN'.2.2 x hxM.2)
      have hdimN : Module.finrank ℂ ↥(F ⊓ M₀) + Module.finrank ℂ ↥(F ⊓ N') =
          Module.finrank ℂ ↥(F ⊓ N) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ M₀) (F ⊓ N')
        rw [← hsupN, hdisjN.eq_bot, finrank_bot, add_zero] at h1
        exact h1.symm
      have hFM₀pos : 0 < Module.finrank ℂ ↥(F ⊓ M₀) :=
        Nat.pos_of_ne_zero fun h0 => hFM₀ne (Submodule.finrank_eq_zero.mp h0)
      have hN'le : Module.finrank ℂ ↥(F ⊓ N') ≤ d := by omega
      obtain ⟨L', hL', hL'pair, hL'dec⟩ := ih N' hN'GK hN'le
      refine ⟨M₀ :: L', ?_, ?_, ?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl | hUL'
        · exact ⟨hM₀irr, hM₀N, hFM₀ne⟩
        · exact ⟨(hL' U hUL').1, (hL' U hUL').2.1.trans inf_le_left, (hL' U hUL').2.2⟩
      · refine List.Pairwise.cons (fun V hVL' => ?_) hL'pair
        intro x hxM₀
        rw [mem_orth]
        intro y hyV
        have hyO : y ∈ orth M₀ := ((hL' V hVL').2.1 hyV).2
        rw [← inner_conj_symm, mem_orth.mp hyO x hxM₀, map_zero]
      · intro v hv
        obtain ⟨u, hu, w, hw, rfl⟩ := m.saturated_inter_decomp hF hM₀GK.1 hv.1
        have hwN' : w ∈ F ⊓ N' := by
          refine ⟨hw.1, ?_, hw.2⟩
          have : w = (u + w) - u := by abel
          rw [this]
          exact N.sub_mem hv.2 (hM₀N hu.2)
        obtain ⟨c', hc', hw_eq⟩ := hL'dec w hwN'
        refine ⟨Fin.cons u c', fun i => ?_, ?_⟩
        · refine Fin.cases ?_ ?_ i
          · simpa using hu
          · intro j
            simpa using hc' j
        · simp [Fin.sum_univ_succ, hw_eq]

theorem exists_finite_irred_decomp_of_admissible (m : UnitaryGKModule K 𝔤 M)
    (hadm : m.IsKAdmissible) (E : Submodule ℂ M) [FiniteDimensional ℂ E] (hE : m.IsKSubmodule E) :
    ∃ L : List (Submodule ℂ M),
      (∀ U ∈ L, m.IsGKIrreducible U ∧ U ≤ m.genGK E) ∧
      L.Pairwise (fun U V => U ≤ orth V) ∧
      ∀ v ∈ E, ∃ c : Fin L.length → M,
        (∀ i : Fin L.length, c i ∈ L.get i) ∧
        (∀ i j : Fin L.length, i ≠ j → ⟪c i, c j⟫_ℂ = 0) ∧
        v = ∑ i : Fin L.length, c i := by
  obtain ⟨F, hEF, hF⟩ := m.exists_saturated_of_admissible hadm E hE
  obtain ⟨L, hL, hLpair, hLdec⟩ := m.finite_orthogonal_gk_decomp hF (m.genGK E) (m.isGKSubmodule_genGK E)
  refine ⟨L, fun U hU => ⟨(hL U hU).1, (hL U hU).2.1⟩, hLpair, fun v hv => ?_⟩
  obtain ⟨c, hc, hv_eq⟩ := hLdec v ⟨hEF hv, m.le_genGK E hv⟩
  refine ⟨c, fun i => (hc i).2, fun i j hij => ?_, hv_eq⟩
  have hpair := List.pairwise_iff_get.mp hLpair
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : L.get i ≤ orth (L.get j) := hpair i j hlt
    rw [← inner_conj_symm, mem_orth.mp (hle (hc i).2) (c j) (hc j).2, map_zero]
  · have hle : L.get j ≤ orth (L.get i) := hpair j i hgt
    exact mem_orth.mp (hle (hc j).2) (c i) (hc i).2

theorem exists_irred_submodule_functional_ne_zero (m : UnitaryGKModule K 𝔤 M)
    (hadm : m.IsKAdmissible) {v : M} (W : M →ₗ[ℂ] ℂ) (hWv : W v ≠ 0) :
    ∃ M₀ : Submodule ℂ M, m.IsGKIrreducible M₀ ∧ M₀ ≤ m.genGK (Submodule.span ℂ {v}) ∧
      ∃ u ∈ M₀, W u ≠ 0 := by
  let E : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : K => m.kAct k v)
  have : FiniteDimensional ℂ E := m.kFinite v
  have hEK : m.IsKSubmodule E := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | mem x₀ hx₀ =>
      obtain ⟨k', rfl⟩ := hx₀
      rw [← m.kAct_mul]
      exact Submodule.subset_span ⟨k * k', rfl⟩
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact E.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact E.smul_mem c ih
  have hvE : v ∈ E := Submodule.subset_span ⟨1, m.kAct_one v⟩
  have hE_le : E ≤ m.genGK (Submodule.span ℂ {v}) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (m.isGKSubmodule_genGK _).1 k v (m.le_genGK _ (Submodule.subset_span rfl))
  have hgen_le : m.genGK E ≤ m.genGK (Submodule.span ℂ {v}) :=
    m.genGK_le (m.isGKSubmodule_genGK _) hE_le
  obtain ⟨L, hL, _, hLdec⟩ := m.exists_finite_irred_decomp_of_admissible hadm E hEK
  obtain ⟨c, hc, _, hv_eq⟩ := hLdec v hvE
  have hsum_ne : ∑ i : Fin L.length, W (c i) ≠ 0 := by
    rw [← _root_.map_sum, ← hv_eq]
    exact hWv
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact ⟨L.get i, (hL (L.get i) (List.get_mem L i)).1,
    (hL (L.get i) (List.get_mem L i)).2.trans hgen_le, c i, hc i, hi⟩

end UnitaryGKModule

end UnitaryGKDecomposition

end Selberg.Induction.ArchKFinite
