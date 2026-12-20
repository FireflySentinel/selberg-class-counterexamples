module

public import SelbergDefinitions.Positive.K
public import SelbergOrthogonality.Positive.J
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Matrix

namespace Selberg.Positive

theorem sInt_smul (c : ℕ → ℝ) (ρ : ℝ → ℝ) (a b k : ℝ) (φ : ℝ → ℝ) :
    sInt c ρ a b (fun m => k * φ m) = k * sInt c ρ a b φ := by
  unfold sInt
  have e1 : ∀ n : ℕ, c n * (k * φ n) = k * (c n * φ n) := fun n => by ring
  have e2 : ∀ m : ℝ, ρ m * (k * φ m) = k * (ρ m * φ m) := fun m => by ring
  simp only [e1, e2, ← Finset.mul_sum, intervalIntegral.integral_const_mul]
  ring

theorem continuous_Dz (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) : Continuous (Dz L i w) := by
  unfold Dz vv
  fun_prop

theorem rho_Dz_ii {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {L : ℝ} (hL : 1 ≤ L)
    (i : ℕ) (w : Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun m => ρ m * Dz L i w (m * x)) volume (Xs L i / x) (Xs L (i + 1) / x) := by
  have hX0 : 0 < Xs L i := by linarith [one_le_Xs hL i]
  have ha : 0 < Xs L i / x := div_pos hX0 hx
  have hab : Xs L i / x ≤ Xs L (i + 1) / x :=
    div_le_div_of_nonneg_right (Xs_lt_succ hL i).le hx.le
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.mul (h.cont.mono fun m hm => lt_of_lt_of_le ha hm.1) ?_
  exact ((continuous_Dz L i w).comp (continuous_id.mul continuous_const)).continuousOn

theorem SB_DlocIoc_add {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {L : ℝ} (hL : 1 ≤ L)
    (i : ℕ) (w w' : Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) :
    SB c ρ (DlocIoc L i (w + w')) x = SB c ρ (DlocIoc L i w) x + SB c ρ (DlocIoc L i w') x := by
  rw [SB_DlocIoc_eq c ρ hL i _ hx, SB_DlocIoc_eq c ρ hL i _ hx, SB_DlocIoc_eq c ρ hL i _ hx]
  simp only [Dz_add]
  exact sInt_add (rho_Dz_ii h hL i w hx) (rho_Dz_ii h hL i w' hx)

theorem SB_DlocIoc_smul (c : ℕ → ℝ) (ρ : ℝ → ℝ) {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (k : ℝ)
    (w : Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) :
    SB c ρ (DlocIoc L i (k • w)) x = k * SB c ρ (DlocIoc L i w) x := by
  rw [SB_DlocIoc_eq c ρ hL i _ hx, SB_DlocIoc_eq c ρ hL i _ hx]
  simp only [Dz_smul]
  exact sInt_smul c ρ _ _ k _

theorem JH.of_PK {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) : JH cB ρB εB βB KB τ :=
  ⟨P.hB, P.βB0, P.βBτ, P.τϖ, P.εBτ⟩

def CJJ (βB KB εB τ : ℝ) : ℝ := CJ βB KB εB varpi + CJ βB KB εB τ

theorem Jf_int {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) :
    SpOK τ (Jf L cB ρB i w) ∧ ∫ x in Ioi 0, |Jf L cB ρB i w x| * wfun τ x ≤
      CJJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) * (Hs L i * ∑ r, |qv L i w r|) := by
  have hv := varpi_pos
  have hv5 : varpi < 1/5 := by norm_num [varpi]
  have hε0 := P.hB.eps_nn
  have hτ0 : 0 < τ := lt_of_le_of_lt P.βB0 P.βBτ
  obtain ⟨i1, b1⟩ := J_sigma_le P.hB P.βB0 (σ := varpi) (lt_of_lt_of_le P.βBτ P.τϖ) hv5
    (by linarith [P.εBτ, P.τϖ]) hL i w
  obtain ⟨i2, b2⟩ := J_sigma_le P.hB P.βB0 (σ := τ) P.βBτ (lt_of_le_of_lt P.τϖ hv5)
    (by linarith [P.εBτ]) hL i w
  have hm : Measurable (Jf L cB ρB i w) :=
    (measurable_SB cB P.hB.meas (measurable_DlocIoc L i w)).indicator measurableSet_Ioi
  have hpt : ∀ x ∈ Ioi (0:ℝ), |Jf L cB ρB i w x| * wfun τ x ≤
      |SB cB ρB (DlocIoc L i w) x| * x ^ (-varpi) + |SB cB ρB (DlocIoc L i w) x| * x ^ (-τ) := by
    intro x hx
    have hw : 0 ≤ wfun τ x := (wfun_pos τ hx).le
    have : |Jf L cB ρB i w x| ≤ |SB cB ρB (DlocIoc L i w) x| := by
      unfold Jf
      by_cases h : x ∈ Ioi L
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, abs_zero]; exact abs_nonneg _
    calc |Jf L cB ρB i w x| * wfun τ x ≤ |SB cB ρB (DlocIoc L i w) x| * wfun τ x := by gcongr
      _ = _ := by unfold wfun; ring
  have hmw : Measurable (fun x => |Jf L cB ρB i w x| * wfun τ x) := by
    unfold wfun
    exact hm.norm.mul ((measurable_id.pow_const _).add (measurable_id.pow_const _))
  have hint : IntegrableOn (fun x => |Jf L cB ρB i w x| * wfun τ x) (Ioi 0) := by
    refine (i1.add i2).mono' hmw.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (wfun_pos τ hx).le)]
    exact hpt x hx
  refine ⟨⟨hm.aestronglyMeasurable, hint⟩, ?_⟩
  refine (setIntegral_mono_on hint (i1.add i2) measurableSet_Ioi hpt).trans ?_
  refine le_trans (le_of_eq (integral_add i1 i2)) ?_
  have hX1 : 1 ≤ Xs L i := one_le_Xs hL i
  have hX0 : 0 < Xs L i := by linarith
  have hS : 0 ≤ Hs L i * ∑ r, |qv L i w r| :=
    mul_nonneg (by linarith [one_le_Hs hL i]) (Finset.sum_nonneg fun r _ => abs_nonneg _)
  have hXp : Xs L i ^ (-(3 * varpi / 16)) ≤ Xs L i ^ (-(3 * τ / 16)) :=
    rpow_le_rpow_of_exponent_le hX1 (by linarith [P.τϖ])
  have hCJ1 : 0 ≤ CJ βB KB εB varpi := by
    unfold CJ CG
    have := P.hB.K_nonneg
    have : 0 < varpi - βB := by linarith [P.βBτ, P.τϖ]
    have : 0 < varpi + εB := by linarith
    have : 0 < 1/5 - varpi := by linarith
    positivity
  calc _ ≤ CJ βB KB εB varpi * Xs L i ^ (-(3 * varpi / 16)) * (Hs L i * ∑ r, |qv L i w r|) +
        CJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) * (Hs L i * ∑ r, |qv L i w r|) := add_le_add b1 b2
    _ ≤ CJ βB KB εB varpi * Xs L i ^ (-(3 * τ / 16)) * (Hs L i * ∑ r, |qv L i w r|) +
        CJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) * (Hs L i * ∑ r, |qv L i w r|) := by gcongr
    _ = _ := by unfold CJJ; ring

theorem Jvec_ae {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) :
    (Jvec P hL i w : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] Jf L cB ρB i w :=
  by
    unfold Jvec
    have h : ∃ z : Sp τ, (z : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] Jf L cB ρB i w :=
      ⟨_, Sp.mk_ae (Jf_int P hL i w).1⟩
    exact Classical.epsilon_spec h

theorem Jvec_norm {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) :
    ‖Jvec P hL i w‖ ≤ CJJ βB KB εB τ * Xs L i ^ (-(3 * τ / 16)) * (Hs L i * ∑ r, |qv L i w r|) := by
  have he : Jvec P hL i w = Sp.mk _ (Jf_int P hL i w).1 :=
    Sp.ext_ae ((Jvec_ae P hL i w).trans (Sp.mk_ae _).symm)
  rw [he, Sp.norm_mk]
  exact (Jf_int P hL i w).2

theorem Jf_add {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w w' : Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) :
    Jf L cB ρB i (w + w') x = Jf L cB ρB i w x + Jf L cB ρB i w' x := by
  unfold Jf
  by_cases h : x ∈ Ioi L
  · simp only [indicator_of_mem h]
    exact SB_DlocIoc_add P.hB hL i w w' hx
  · simp only [indicator_of_notMem h, add_zero]

theorem Jf_smul {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (k : ℝ)
    (w : Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) :
    Jf L cB ρB i (k • w) x = k * Jf L cB ρB i w x := by
  unfold Jf
  by_cases h : x ∈ Ioi L
  · simp only [indicator_of_mem h]
    exact SB_DlocIoc_smul cB ρB hL i k w hx
  · simp only [indicator_of_notMem h, mul_zero]

theorem Kop_spec {τ : ℝ} (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) (f : Sp τ) :
    Kop U hU f = f + U (Kop U hU f) := by
  have h := (Units.oneSub U (by linarith)).mul_inv
  rw [Units.val_oneSub] at h
  have h2 := congrArg (fun T : Sp τ →L[ℝ] Sp τ => T f) h
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h2
  have h3 : Kop U hU f - U (Kop U hU f) = f := h2
  calc Kop U hU f = (Kop U hU f - U (Kop U hU f)) + U (Kop U hU f) := by abel
    _ = f + U (Kop U hU f) := by rw [h3]

theorem Kop_norm {τ : ℝ} (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) (f : Sp τ) :
    ‖Kop U hU f‖ ≤ 2 * ‖f‖ := by
  have h := Kop_spec U hU f
  have h1 : ‖Kop U hU f‖ ≤ ‖f‖ + ‖U‖ * ‖Kop U hU f‖ := by
    calc ‖Kop U hU f‖ = ‖f + U (Kop U hU f)‖ := by rw [← h]
      _ ≤ ‖f‖ + ‖U (Kop U hU f)‖ := norm_add_le _ _
      _ ≤ ‖f‖ + ‖U‖ * ‖Kop U hU f‖ := by gcongr; exact U.le_opNorm _
  have h2 : ‖U‖ * ‖Kop U hU f‖ ≤ 1/2 * ‖Kop U hU f‖ :=
    mul_le_mul_of_nonneg_right hU (norm_nonneg _)
  linarith

theorem Kop_unique {τ : ℝ} (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) {f g : Sp τ}
    (hg : g = f + U g) : g = Kop U hU f := by
  have h := (Units.oneSub U (by linarith)).inv_mul
  rw [Units.val_oneSub] at h
  have h2 := congrArg (fun T : Sp τ →L[ℝ] Sp τ => T g) h
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h2
  have h3 : g - U g = f := by rw [hg]; abel_nf; rw [← hg]; abel
  have h4 : Kop U hU (g - U g) = g := h2
  rw [← h4, h3]

end Selberg.Positive
