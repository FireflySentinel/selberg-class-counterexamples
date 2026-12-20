module

public import SelbergDefinitions.Positive.PropE
public import SelbergOrthogonality.Positive.Error
public import SelbergOrthogonality.Positive.Interp
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter
open scoped Matrix

namespace Selberg.Positive

theorem cAR_nonneg (d : ℕ) : 0 ≤ cAR d := by
  unfold cAR
  have := Cg_pos
  have : 0 ≤ ∫ t, jb (kapR d) t := integral_nonneg fun t => jb_nonneg _ t
  positivity

theorem cARJ_nonneg (d : ℕ) : 0 ≤ cARJ d := by
  unfold cARJ
  have := Cg_pos
  have : 0 ≤ ∫ t, jb (kapR d - JJ) t := integral_nonneg fun t => jb_nonneg _ t
  positivity

theorem AR_eq (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) :
    AR d Q f = cAR d * Q ^ (-1 + 2 * varpi) * N0 f := by
  unfold AR ampR cAR; ring

theorem ARJ_eq (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) :
    ARJ d Q f = cARJ d * Q ^ (-1 + 2 * varpi) * N0 f := by
  unfold ARJ ampR cARJ; ring

theorem integral_Ioc_rpow {L r : ℝ} (hL : 0 ≤ L) (hr : -1 < r) :
    ∫ y in Set.Ioc 0 L, y ^ r = L ^ (r + 1) / (r + 1) := by
  rw [← intervalIntegral.integral_of_le hL, integral_rpow (Or.inl hr), zero_rpow (by linarith),
    sub_zero]

theorem integrableOn_Ioc_rpow {L r : ℝ} (hL : 0 ≤ L) (hr : -1 < r) :
    IntegrableOn (fun y : ℝ => y ^ r) (Set.Ioc 0 L) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (intervalIntegral.intervalIntegrable_rpow' hr)

def aT (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (X : ℝ) (r : ℕ) (m : ℝ) : ℝ :=
  (linePoly (coefR d Q f) (m * X) r).re * m ^ r

def remF (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (X y m : ℝ) : ℝ :=
  Rop d Q f (m * y) - ∑ r ∈ range JJ, aT d Q f X r m * (y - X) ^ r

theorem RPoly_eq_aT (d : ℕ) (Q : ℝ) (f : ℝ → ℝ) (X y m : ℝ) :
    RPoly d Q f JJ (m * X) (m * (y - X)) = ∑ r ∈ range JJ, aT d Q f X r m * (y - X) ^ r := by
  unfold RPoly aT
  refine sum_congr rfl fun r _ => ?_
  rw [mul_pow]
  ring

theorem abs_remF_le (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {X y m : ℝ} (hX : 0 < X) (hy : X ≤ y) (hm : 0 < m) :
    |remF d Q f X y m| ≤ ARJ d Q f * (y - X) ^ JJ * X ^ (-varpi - JJ) * m ^ (-varpi) := by
  have ht := Rop_taylor d hQ hd hf (mul_pos hm hX) (mul_nonneg hm.le (sub_nonneg.mpr hy))
  rw [show m * X + m * (y - X) = m * y by ring, RPoly_eq_aT] at ht
  unfold remF
  refine ht.trans (le_of_eq ?_)
  unfold ARJ
  rw [mul_pow, mul_rpow hm.le hX.le]
  have e : (m:ℝ) ^ JJ * m ^ (-varpi - JJ) = m ^ (-varpi) := by
    rw [← rpow_natCast, ← rpow_add hm]; ring_nf
  calc ampR d Q * N0 f * (∫ t, jb (kapR d - JJ) t) * (m ^ JJ * (y - X) ^ JJ) *
        (m ^ (-varpi - JJ) * X ^ (-varpi - JJ))
      = ampR d Q * N0 f * (∫ t, jb (kapR d - JJ) t) * (y - X) ^ JJ * X ^ (-varpi - JJ) *
          ((m:ℝ) ^ JJ * m ^ (-varpi - JJ)) := by ring
    _ = _ := by rw [e]

theorem continuousOn_aT (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {X : ℝ} (hX : 0 < X) {r : ℕ} (hr : r < JJ) :
    ContinuousOn (aT d Q f X r) (Set.Ioi 0) := by
  have hr' : (r:ℝ) + 1 < kapR d := by
    have : (r:ℝ) < JJ := by exact_mod_cast hr
    linarith
  have h1 := continuousOn_linePoly (coefR_lineCoef d hQ hf) hr'
  unfold aT
  refine ContinuousOn.mul ?_ (continuous_pow r).continuousOn
  refine Complex.continuous_re.comp_continuousOn (h1.comp (continuous_id.mul continuous_const).continuousOn
    fun m hm => ?_)
  exact mul_pos hm hX

theorem abs_aT_le (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {X : ℝ} (hX : 0 < X) {r : ℕ} (hr : r < JJ) {m : ℝ} (hm : 0 < m) :
    |aT d Q f X r m| ≤ (ampR d Q * N0 f * (∫ t, jb (kapR d - r) t) * X ^ (-varpi - r)) *
      m ^ (-varpi) := by
  have hr' : (r:ℝ) + 1 < kapR d := by
    have : (r:ℝ) < JJ := by exact_mod_cast hr
    linarith
  have h1 := norm_linePoly_le (coefR_lineCoef d hQ hf) hr' (mul_pos hm hX)
  unfold aT
  rw [abs_mul, abs_pow, abs_of_pos hm]
  have h2 : |(linePoly (coefR d Q f) (m * X) r).re| ≤ ampR d Q * N0 f * (∫ t, jb (kapR d - r) t) *
      (m * X) ^ (-varpi - r) := (Complex.abs_re_le_norm _).trans h1
  calc |(linePoly (coefR d Q f) (m * X) r).re| * m ^ r
      ≤ ampR d Q * N0 f * (∫ t, jb (kapR d - r) t) * (m * X) ^ (-varpi - r) * m ^ r := by gcongr
    _ = _ := by
        rw [mul_rpow hm.le hX.le]
        have e : m ^ (-varpi - r) * (m:ℝ) ^ r = m ^ (-varpi) := by
          rw [← rpow_natCast, ← rpow_add hm]; ring_nf
        calc ampR d Q * N0 f * (∫ t, jb (kapR d - r) t) * (m ^ (-varpi - r) * X ^ (-varpi - r)) * m ^ r
            = ampR d Q * N0 f * (∫ t, jb (kapR d - r) t) * X ^ (-varpi - r) *
                (m ^ (-varpi - r) * (m:ℝ) ^ r) := by ring
          _ = _ := by rw [e]

theorem continuousOn_remF (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) {f : ℝ → ℝ}
    (hf : N0OK f) {X y : ℝ} (hX : 0 < X) (hy : 0 < y) :
    ContinuousOn (remF d Q f X y) (Set.Ioi 0) := by
  have hd1 : 1 < kapR d := by have : (0:ℝ) ≤ JJ := Nat.cast_nonneg _; linarith
  unfold remF
  refine (continuousOn_Rop_mul d hQ hd1 hf hy).sub ?_
  refine continuousOn_finsetSum _ fun r hr => ?_
  exact (continuousOn_aT d hQ hd hf hX (Finset.mem_range.mp hr)).mul continuousOn_const

theorem Ws_decomp {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1/2) (d : ℕ)
    {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f)
    {X H y : ℝ} (hX : 0 < X) (hH : 0 < H) (hy : X ≤ y) :
    Ws d Q c ρ j0 f y = -(∑ r : Fin JJ, (sInt c ρ 0 ((2:ℝ) ^ j0) (aT d Q f X r) * H ^ (r : ℕ)) *
      ((y - X) / H) ^ (r : ℕ)) - sInt c ρ 0 ((2:ℝ) ^ j0) (remF d Q f X y) := by
  have hd1 : 1 < kapR d := by have : (0:ℝ) ≤ JJ := Nat.cast_nonneg _; linarith
  have hy0 : 0 < y := hX.trans_le hy
  have hs : varpi + β < 1 := by have := varpi_lt; linarith
  set P : ℝ := (2:ℝ) ^ j0
  have hP : 0 ≤ P := by positivity
  have hiR := h.intInt varpi_pos.le hs (continuousOn_remF d hQ hd hf hX hy0)
    (fun m hm => abs_remF_le d hQ hd hf hX hy hm) hP
  have hiA : ∀ r ∈ range JJ, IntervalIntegrable (fun m => ρ m * (aT d Q f X r m * (y - X) ^ r))
      volume 0 P := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have := h.intInt varpi_pos.le hs (continuousOn_aT d hQ hd hf hX hr')
      (fun m hm => abs_aT_le d hQ hd hf hX hr' hm) hP
    exact (this.mul_const ((y - X) ^ r)).congr fun m _ => mul_assoc _ _ _
  have hiS : IntervalIntegrable (fun m => ρ m * ∑ r ∈ range JJ, aT d Q f X r m * (y - X) ^ r)
      volume 0 P := by
    have := IntervalIntegrable.sum (range JJ) hiA
    refine this.congr fun m _ => ?_
    simp only [Finset.sum_apply, mul_sum]
  have e1 : Ws d Q c ρ j0 f y = -sInt c ρ 0 P
      (fun m => (∑ r ∈ range JJ, aT d Q f X r m * (y - X) ^ r) + remF d Q f X y m) := by
    unfold Ws
    congr 2
    funext m
    unfold remF
    ring
  rw [e1, sInt_add hiS hiR, sInt_sum (range JJ) hiA]
  have e2 : ∀ r ∈ range JJ, sInt c ρ 0 P (fun m => aT d Q f X r m * (y - X) ^ r) =
      sInt c ρ 0 P (aT d Q f X r) * H ^ r * ((y - X) / H) ^ r := by
    intro r _
    have := sInt_const_mul c ρ 0 P ((y - X) ^ r) (aT d Q f X r)
    rw [show (fun m => aT d Q f X r m * (y - X) ^ r) = (fun m => (y - X) ^ r * aT d Q f X r m) by
      funext m; ring, this, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hH.ne')]
    ring
  rw [sum_congr rfl e2, ← Fin.sum_univ_eq_sum_range (fun r => sInt c ρ 0 P (aT d Q f X r) * H ^ r *
    ((y - X) / H) ^ r) JJ]
  ring

theorem abs_remI_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1/2) (d : ℕ)
    {Q : ℝ} (hQ : 0 < Q) (hd : (JJ:ℝ) + 1 < kapR d) (j0 : ℕ) {f : ℝ → ℝ} (hf : N0OK f)
    {X H y : ℝ} (hX : 0 < X) (hH : 0 < H) (hy1 : X ≤ y) (hy2 : y ≤ X + H) :
    |sInt c ρ 0 ((2:ℝ) ^ j0) (remF d Q f X y)| ≤
      ARJ d Q f * H ^ JJ * X ^ (-varpi - JJ) * cS β K * ((2:ℝ) ^ j0) ^ (1 + 1/100 : ℝ) := by
  have hy0 : 0 < y := hX.trans_le hy1
  have hs : varpi + β < 1 := by have := varpi_lt; linarith
  set P : ℝ := (2:ℝ) ^ j0
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hA := ARJ_nonneg d hQ f
  set k : ℝ := ARJ d Q f * H ^ JJ * X ^ (-varpi - JJ)
  have hk : 0 ≤ k := by positivity
  set G : ℝ → ℝ := fun m => k * m ^ (-varpi)
  have hGc : ContinuousOn G (Set.Ioi 0) := fun m hm =>
    (continuousAt_const.mul (continuousAt_rpow_const m (-varpi) (Or.inl (ne_of_gt hm)))).continuousWithinAt
  have hGb : ∀ m : ℝ, 0 < m → |G m| ≤ k * m ^ (-varpi) := fun m hm => by
    rw [abs_of_nonneg (by positivity)]
  have hi1 := h.intInt varpi_pos.le hs (continuousOn_remF d hQ hd hf hX hy0)
    (fun m hm => abs_remF_le d hQ hd hf hX hy1 hm) (by linarith : (0:ℝ) ≤ P)
  have hi2 := h.absInt varpi_pos.le hs hGc hGb (by linarith : (0:ℝ) ≤ P)
  have hpt : ∀ m, 0 < m → m ≤ P → |remF d Q f X y m| ≤ G m := by
    intro m hm _
    refine (abs_remF_le d hQ hd hf hX hy1 hm).trans ?_
    unfold G k
    have : (y - X) ^ JJ ≤ H ^ JJ := pow_le_pow_left₀ (by linarith) (by linarith) JJ
    gcongr
  have hmain := abs_sInt_le_abs (c := c) (by linarith : (0:ℝ) ≤ P) hi1 hi2 hpt
  have hmass := h.mass0 varpi_pos.le hs hP
  refine hmain.trans ?_
  have e : ∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * G n + ∫ m in (0:ℝ)..P, |ρ m| * G m =
      k * (∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-varpi) +
        ∫ m in (0:ℝ)..P, |ρ m| * m ^ (-varpi)) := by
    rw [mul_add, mul_sum, ← intervalIntegral.integral_const_mul]
    congr 1
    · exact sum_congr rfl fun n _ => by unfold G; ring
    · exact intervalIntegral.integral_congr fun m _ => by unfold G; ring
  rw [e]
  calc k * (∑ n ∈ Finset.Ioc ⌊(0:ℝ)⌋₊ ⌊P⌋₊, |c n| * (n:ℝ) ^ (-varpi) +
        ∫ m in (0:ℝ)..P, |ρ m| * m ^ (-varpi))
      ≤ k * (K * (2 + 1 / (1 - β - varpi)) * P ^ (1 + 1/100 : ℝ)) := by gcongr
    _ = _ := by unfold cS; ring

end Selberg.Positive
