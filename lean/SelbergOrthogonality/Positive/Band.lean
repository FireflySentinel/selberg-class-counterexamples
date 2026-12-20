module

public import SelbergDefinitions.Positive.Band
public import SelbergOrthogonality.Positive.BandStrip
public import SelbergOrthogonality.Recovery.Basic
public import SelbergOrthogonality.Recovery.MainTermReflect
public import SelbergOrthogonality.Recovery.MainTermInstances
public import SelbergOrthogonality.Recovery.MainTermAsymp
public import SelbergOrthogonality.ZeroCount.PrimFinal
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Complex Set Filter Topology

namespace Selberg.Positive

theorem primitive_of_lower_pole {a : Coeff} (hS : SelbergClass a) {A : Archimedean} {m : ℕ}
    {g : ℂ → ℂ} (h : Continuation a A m g) (hd : 3 ≤ A.degree) {β : ℝ}
    (hβ : (A.degree + 1) / 4 < β)
    (hlow : ∀ᶠ T : ℝ in atTop, T ^ β ≤ ∫ t in T..2 * T, ‖value m g (line (1 / 2) t)‖) :
    PrimitiveFunction a := by
  refine ⟨hS, ?_, ?_⟩
  · rintro rfl
    have hg1 : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ m := by
      intro s hs
      have hs1 : (s - 1) ^ m ≠ 0 := by
        refine pow_ne_zero _ (sub_ne_zero.mpr fun h1 => ?_)
        rw [h1] at hs
        simp at hs
      exact (div_eq_one_iff_eq hs1).mp ((h.series s hs).unique (unit_series s))
    have hgan : AnalyticOnNhd ℂ g univ := fun z _ => h.entire.analyticAt z
    have hev : g =ᶠ[𝓝 (2 : ℂ)] fun s => (s - 1) ^ m := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
      exact hg1 s hs
    have hall := hgan.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => ((analyticAt_id.sub analyticAt_const).pow m)) isPreconnected_univ (mem_univ 2) hev
    refine ZeroCount.growth_contra (f := fun T => ∫ t in T..2 * T, ‖value m g (line (1 / 2) t)‖)
      (β := 1) (C := 1) (by linarith) hlow ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have e : (fun t : ℝ => ‖value m g (line (1 / 2) t)‖) = fun _ => 1 := by
      funext t
      have hne : line (1 / 2) t - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp [line] at this
        norm_num at this
      simp only [value]
      rw [hall (mem_univ _)]
      simp only [Pi.pow_apply, Pi.sub_apply, id]
      rw [div_self (pow_ne_zero _ hne), norm_one]
    simp only [e, intervalIntegral.integral_const, smul_eq_mul, mul_one, Real.rpow_one]
    linarith
  · intro b c hb hc hbc
    by_contra hne
    rw [not_or] at hne
    obtain ⟨C, hC⟩ := h.rd_moments_product hb hc hne.1 hne.2 hbc hd
      (ε := (β - (A.degree + 1) / 4) / 2) (by linarith)
    refine ZeroCount.growth_contra (f := fun T => ∫ t in T..2 * T, ‖value m g (line (1 / 2) t)‖)
      (β := (A.degree + 1) / 4 + (β - (A.degree + 1) / 4) / 2) (C := C) (by linarith) hlow ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact hC T hT

theorem bandMain_complete (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (τ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * bandMain d Q τ s =
      (Q : ℂ) ^ ((1 - τ : ℝ) : ℂ) *
        mainH ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ (fun _ => 1) (signB 1) s := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hG : Complex.Gammaℝ s ^ d ≠ 0 := pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)
  have e : (Q : ℂ) ^ s * (Q : ℂ) ^ (((1 - τ : ℝ) : ℂ) - s) = (Q : ℂ) ^ ((1 - τ : ℝ) : ℂ) := by
    rw [← cpow_add _ _ hQ0]
    ring_nf
  unfold bandMain mainM
  rw [div_eq_mul_inv]
  calc (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * ((Q : ℂ) ^ (((1 - τ : ℝ) : ℂ) - s) *
        (mainH ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ (fun _ => 1) (signB 1) s * (Complex.Gammaℝ s ^ d)⁻¹))
      = ((Q : ℂ) ^ s * (Q : ℂ) ^ (((1 - τ : ℝ) : ℂ) - s)) *
          mainH ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ (fun _ => 1) (signB 1) s *
          (Complex.Gammaℝ s ^ d * (Complex.Gammaℝ s ^ d)⁻¹) := by ring
    _ = _ := by rw [e, mul_inv_cancel₀ hG, mul_one]

theorem bandMain_fe (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (τ : ℝ) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * bandMain d Q τ s =
      (Q : ℂ) ^ (1 - s) * Complex.Gammaℝ (1 - s) ^ d * bandMain d Q τ (1 - s) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  rw [bandMain_complete d hQ τ hs, bandMain_complete d hQ τ hs',
    mainH_reflect (Or.inl rfl) (show s ∈ mainStrip from ⟨by linarith, by linarith⟩)]
  simp

theorem norm_bandMain (d : ℕ) {Q : ℝ} (hQ : 0 < Q) (τ σ t : ℝ) :
    ‖bandMain d Q τ (line σ t)‖ = Q ^ (1 - τ - σ) *
      ‖mainM (fun s => Complex.Gammaℝ s ^ d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ (fun _ => 1) (signB 1)
        (line σ t)‖ := by
  unfold bandMain
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  congr 2
  simp [line]

theorem one_sub_line (σ t : ℝ) : 1 - line σ t = line (1 - σ) (-t) := by
  unfold line
  push_cast
  ring

theorem rpow_le_exp_mul {p : ℝ} (hp : 0 ≤ p) (t : ℝ) : (1 + |t|) ^ p ≤ Real.exp (p * |t|) := by
  calc (1 + |t|) ^ p ≤ (Real.exp |t|) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |t|]) hp
    _ = Real.exp (p * |t|) := by rw [← Real.exp_mul]; ring_nf

theorem band_lower {d : ℕ} (hd : 3 ≤ d) {Q τ σ₀ A : ℝ} (hQ : 1 ≤ Q) (hτ : 0 ≤ τ)
    (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ < 1) (hA : 0 ≤ A)
    (hexp : A + d * (σ₀ - 1 / 2) / 2 < d / 4 - 1 / 2 - d * τ / 2)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 1 - σ₀ ≤ s.re ∧ s.re ≤ σ₀})
    (hFE : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * F s =
        (Q : ℂ) ^ (1 - s) * Complex.Gammaℝ (1 - s) ^ d * F (1 - s))
    (hgrow : ∃ C c : ℝ, ∀ s : ℂ, 1 - σ₀ ≤ s.re → s.re ≤ σ₀ → ‖F s‖ ≤ C * Real.exp (c * |s.im|))
    (hR0 : ∃ C : ℝ, ∀ t : ℝ, ‖F (line σ₀ t) - bandMain d Q τ (line σ₀ t)‖ ≤ C * (2 + |t|) ^ A) :
    ∃ c T₁ : ℝ, 0 < c ∧ ∀ t : ℝ, T₁ ≤ |t| →
      c * (1 + |t|) ^ ((d : ℝ) / 4 - 1 / 2 - d * τ / 2) ≤ ‖F (line (1 / 2) t)‖ := by
  have hG := mainTermGamma_realPow hd
  have hQ0 : 0 < Q := by linarith
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set h : ℝ := (d : ℝ) / 2 with hh
  have hh0 : 0 ≤ h := by positivity
  set P := bandMain d Q τ with hP
  set R : ℂ → ℂ := fun s => F s - P s with hR
  set S : Set ℂ := {s | 1 - σ₀ ≤ s.re ∧ s.re ≤ σ₀} with hS
  have hSsub : ∀ s ∈ S, 0 < s.re ∧ s ∈ mainStrip := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.1], by linarith [hs.2]⟩
  have hPd : DifferentiableOn ℂ P S := by
    intro s hs
    refine DifferentiableWithinAt.mul ?_ ?_
    · exact (((differentiableAt_const _).sub differentiableAt_id).const_cpow
        (Or.inl hQc)).differentiableWithinAt
    · exact ((mainM_differentiableOn hG τ 1) s (hSsub s hs)).mono fun z hz => hSsub z hz
  have hRd : DifferentiableOn ℂ R S := hF.sub hPd
  have hRfe : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * R s =
        (Q : ℂ) ^ (1 - s) * Complex.Gammaℝ (1 - s) ^ d * R (1 - s) := by
    intro s hs hs1
    simp only [hR, mul_sub, hFE s hs hs1, hP, bandMain_fe d hQ0 τ hs hs1]
  obtain ⟨c0, C0, hc0, hC0, hGb⟩ := hG.bounds (a := 1 - σ₀) (b := σ₀) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨CM, hCM, hMb⟩ := mainM_bound hG τ 1 (a := 1 - σ₀) (b := σ₀) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨cm, hcm, hml⟩ := mainM_lower hG τ (a := 1 / 2) (b := 1 / 2) (by norm_num) le_rfl
    (by norm_num)
  obtain ⟨CF, cF, hFg⟩ := hgrow
  obtain ⟨CR, hCR⟩ := hR0
  set α : ℝ := A + d * (σ₀ - 1 / 2) with hα
  have hα0 : 0 ≤ α := by
    have : 0 ≤ (d : ℝ) * (σ₀ - 1 / 2) := mul_nonneg hd0 (by linarith)
    linarith
  set KL : ℝ := Q ^ (2 * σ₀ - 1) * (C0 / c0) * |CR| with hKL
  have hKL0 : 0 ≤ KL := by positivity
  have hright : ∀ t : ℝ, ‖R (line σ₀ t)‖ ≤ |CR| * (2 + |t|) ^ A := by
    intro t
    exact (hCR t).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hleft : ∀ t : ℝ, ‖R (line (1 - σ₀) t)‖ ≤ KL * (2 + |t|) ^ α := by
    intro t
    set s := line (1 - σ₀) t with hs
    have hsre : s.re = 1 - σ₀ := by simp [hs, line]
    have h1s : 1 - s = line σ₀ (-t) := by rw [hs, one_sub_line]; ring_nf
    have hfe := hRfe s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    have hn := congrArg norm hfe
    simp only [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hQ0] at hn
    rw [h1s] at hn
    have hre1 : (line σ₀ (-t)).re = σ₀ := by simp [line]
    rw [hsre, hre1] at hn
    have hGs := (hGb (1 - σ₀) ⟨le_rfl, by linarith⟩ t).1
    have hG1 := (hGb σ₀ ⟨by linarith, le_rfl⟩ (-t)).2
    rw [abs_neg] at hG1
    have hRt := hright (-t)
    rw [abs_neg] at hRt
    set X := (1 + |t|) with hX
    have hX1 : 1 ≤ X := by rw [hX]; linarith [abs_nonneg t]
    have hX0 : 0 < X := by linarith
    set E := Real.exp (-(Real.pi * h * |t| / 2)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hGs' : ‖Complex.Gammaℝ s‖ ^ d = ‖(fun s => Complex.Gammaℝ s ^ d) (line (1 - σ₀) t)‖ := by
      simp [hs]
    have hG1' : ‖Complex.Gammaℝ (line σ₀ (-t))‖ ^ d =
        ‖(fun s => Complex.Gammaℝ s ^ d) (line σ₀ (-t))‖ := by simp
    rw [hGs', hG1'] at hn
    have hpos : 0 < Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) := by positivity
    have hlow : Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) * ‖R s‖ ≤
        Q ^ σ₀ * (C0 * (X ^ (h * σ₀ + -h) * E)) * (|CR| * (2 + |t|) ^ A) := by
      calc Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) * ‖R s‖
          ≤ Q ^ (1 - σ₀) * ‖(fun s => Complex.Gammaℝ s ^ d) (line (1 - σ₀) t)‖ * ‖R s‖ := by
            gcongr
        _ = Q ^ σ₀ * ‖(fun s => Complex.Gammaℝ s ^ d) (line σ₀ (-t))‖ * ‖R (line σ₀ (-t))‖ := hn
        _ ≤ _ := by gcongr
    have hsplit : X ^ (h * σ₀ + -h) = X ^ (h * (1 - σ₀) + -h) * X ^ (d * (σ₀ - 1 / 2)) := by
      rw [← Real.rpow_add hX0]
      congr 1
      rw [hh]
      ring
    have hQsplit : Q ^ σ₀ = Q ^ (1 - σ₀) * Q ^ (2 * σ₀ - 1) := by
      rw [← Real.rpow_add hQ0]
      congr 1
      ring
    have hXle : X ^ (d * (σ₀ - 1 / 2)) ≤ (2 + |t|) ^ (d * (σ₀ - 1 / 2)) :=
      Real.rpow_le_rpow hX0.le (by rw [hX]; linarith) (mul_nonneg hd0 (by linarith))
    have hαsplit : (2 + |t|) ^ α = (2 + |t|) ^ A * (2 + |t|) ^ (d * (σ₀ - 1 / 2)) := by
      rw [hα, Real.rpow_add (by positivity)]
    rw [hsplit, hQsplit] at hlow
    have hfinal : Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) * ‖R s‖ ≤
        Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) * (KL * (2 + |t|) ^ α) := by
      have hc0' : c0 ≠ 0 := hc0.ne'
      calc Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) * ‖R s‖ ≤ _ := hlow
        _ = Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) *
              (KL * ((2 + |t|) ^ A * X ^ (d * (σ₀ - 1 / 2)))) := by
            rw [hKL]
            field_simp
        _ ≤ Q ^ (1 - σ₀) * (c0 * (X ^ (h * (1 - σ₀) + -h) * E)) *
              (KL * ((2 + |t|) ^ A * (2 + |t|) ^ (d * (σ₀ - 1 / 2)))) := by gcongr
        _ = _ := by rw [hαsplit]
    exact le_of_mul_le_mul_left hfinal hpos
  have hgrowR : ∀ s : ℂ, 1 - σ₀ ≤ s.re → s.re ≤ σ₀ →
      ‖R s‖ ≤ (|CF| + Q * CM) * Real.exp ((|cF| + h) * |s.im|) := by
    intro s h1 h2
    have hsl : s = line s.re s.im := (Complex.re_add_im s).symm
    have hF1 := hFg s h1 h2
    have hP1 : ‖P s‖ ≤ Q * CM * Real.exp ((|cF| + h) * |s.im|) := by
      rw [hsl, hP, norm_bandMain d hQ0]
      have hm := hMb s.re ⟨h1, h2⟩ s.im
      have hq : Q ^ (1 - τ - s.re) ≤ Q := by
        calc Q ^ (1 - τ - s.re) ≤ Q ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
          _ = Q := Real.rpow_one Q
      have hx : (1 + |s.im|) ^ (h - mainNu h τ - h * s.re) ≤ (1 + |s.im|) ^ h :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by
          unfold mainNu
          have : 0 ≤ h * s.re := mul_nonneg hh0 (by linarith)
          have : 0 ≤ h * τ := mul_nonneg hh0 hτ
          linarith)
      have hy := rpow_le_exp_mul hh0 s.im
      have hz : Real.exp (h * |s.im|) ≤ Real.exp ((|cF| + h) * |s.im|) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg cF, abs_nonneg s.im])
      simp only [line_im] at hm ⊢
      calc Q ^ (1 - τ - s.re) * ‖mainM (fun s => Complex.Gammaℝ s ^ d) h (-h) τ (fun _ => 1)
            (signB 1) (line s.re s.im)‖
          ≤ Q * (CM * (1 + |s.im|) ^ (h - mainNu h τ - h * s.re)) :=
            mul_le_mul hq hm (norm_nonneg _) (by linarith)
        _ ≤ Q * (CM * Real.exp ((|cF| + h) * |s.im|)) := by
            gcongr
            exact hx.trans (hy.trans hz)
        _ = _ := by ring
    have hF2 : ‖F s‖ ≤ |CF| * Real.exp ((|cF| + h) * |s.im|) := by
      refine hF1.trans ?_
      calc CF * Real.exp (cF * |s.im|) ≤ |CF| * Real.exp (cF * |s.im|) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ _ := by
            gcongr
            nlinarith [le_abs_self cF, abs_nonneg s.im]
    calc ‖R s‖ ≤ ‖F s‖ + ‖P s‖ := norm_sub_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add hF2 hP1
  have hCR0 := abs_nonneg CR
  have hCF0 := abs_nonneg CF
  have hQCM : 0 ≤ Q * CM := by positivity
  set Call : ℝ := 1 + |CR| + KL + (|CF| + Q * CM) with hCall
  have hCall1 : 1 ≤ Call := by linarith
  obtain ⟨K, hK, hKb⟩ := strip_interp (f := R) (a := 1 - σ₀) (b := σ₀) (α := α) (β := A)
    (C := Call) (c := |cF| + h) (by linarith) (by linarith) hα0 hA hCall1 (by positivity) hRd
    (fun s h1 h2 => (hgrowR s h1 h2).trans (mul_le_mul_of_nonneg_right
      (by linarith) (Real.exp_pos _).le))
    (fun t => (hleft t).trans (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))
    (fun t => (hright t).trans (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))
  set e : ℝ := (d : ℝ) / 4 - 1 / 2 - d * τ / 2 with he
  set e' : ℝ := A + d * (σ₀ - 1 / 2) / 2 with he'
  have he'0 : 0 ≤ e' := by
    have : 0 ≤ (d : ℝ) * (σ₀ - 1 / 2) := mul_nonneg hd0 (by linarith)
    linarith
  have hee : 0 < e - e' := by linarith
  have hmid : ∀ t : ℝ, ‖R (line (1 / 2) t)‖ ≤ K * (2 + |t|) ^ e' := by
    intro t
    have := hKb (1 / 2) ⟨by linarith, by linarith⟩ t
    have hw : (σ₀ - 1 / 2) / (σ₀ - (1 - σ₀)) * α + (1 / 2 - (1 - σ₀)) / (σ₀ - (1 - σ₀)) * A = e' := by
      have : σ₀ - (1 - σ₀) ≠ 0 := by linarith
      rw [hα, he']
      field_simp
      ring
    rwa [hw] at this
  set c₂ : ℝ := Q ^ (1 / 2 - τ) * cm with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hPl : ∀ t : ℝ, c₂ * (1 + |t|) ^ e ≤ ‖P (line (1 / 2) t)‖ := by
    intro t
    rw [hP, norm_bandMain d hQ0]
    have := hml (1 / 2) ⟨le_rfl, le_rfl⟩ t
    have hee2 : h - mainNu h τ - h * (1 / 2) = e := by
      rw [he, hh]; unfold mainNu; ring
    rw [hee2] at this
    rw [hc₂, show (1 : ℝ) - τ - 1 / 2 = 1 / 2 - τ by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  set B : ℝ := 2 * K * 2 ^ e' / c₂ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨c₂ / 2, B ^ (e - e')⁻¹, by positivity, fun t ht => ?_⟩
  have hX0 : 0 < 1 + |t| := by positivity
  have hpow : B ≤ (1 + |t|) ^ (e - e') := by
    calc B = (B ^ (e - e')⁻¹) ^ (e - e') := (Real.rpow_inv_rpow hB0 hee.ne').symm
      _ ≤ (1 + |t|) ^ (e - e') :=
          Real.rpow_le_rpow (by positivity) (by linarith) hee.le
  have h2t : (2 + |t|) ^ e' ≤ 2 ^ e' * (1 + |t|) ^ e' := by
    rw [← Real.mul_rpow (by norm_num) hX0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) he'0
  have hsplit : (1 + |t|) ^ e = (1 + |t|) ^ e' * (1 + |t|) ^ (e - e') := by
    rw [← Real.rpow_add hX0]; ring_nf
  have hRle : ‖R (line (1 / 2) t)‖ ≤ c₂ / 2 * (1 + |t|) ^ e := by
    calc ‖R (line (1 / 2) t)‖ ≤ K * (2 + |t|) ^ e' := hmid t
      _ ≤ K * (2 ^ e' * (1 + |t|) ^ e') := by gcongr
      _ = c₂ / 2 * (1 + |t|) ^ e' * B := by rw [hB]; field_simp
      _ ≤ c₂ / 2 * (1 + |t|) ^ e' * (1 + |t|) ^ (e - e') := by gcongr
      _ = c₂ / 2 * (1 + |t|) ^ e := by rw [hsplit]; ring
  have hFeq : F (line (1 / 2) t) = P (line (1 / 2) t) + R (line (1 / 2) t) := by
    simp [hR]
  have htri : ‖P (line (1 / 2) t)‖ ≤ ‖F (line (1 / 2) t)‖ + ‖R (line (1 / 2) t)‖ := by
    rw [hFeq]
    calc ‖P (line (1 / 2) t)‖ = ‖(P (line (1 / 2) t) + R (line (1 / 2) t)) - R (line (1 / 2) t)‖ := by
          ring_nf
      _ ≤ _ := norm_sub_le _ _
  have := hPl t
  linarith

theorem value_differentiableOn {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) {σ₀ : ℝ}
    (hσ₁ : σ₀ < 1) : DifferentiableOn ℂ (value m g) {s | 1 - σ₀ ≤ s.re ∧ s.re ≤ σ₀} := by
  intro s hs
  have hs1 : (s - 1) ^ m ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h1 => ?_)
    have := hs.2
    rw [h1] at this
    simp at this
    linarith
  show DifferentiableWithinAt ℂ (fun s => g s / (s - 1) ^ m) _ s
  exact (hg s).differentiableWithinAt.div
    ((differentiableAt_id.sub (differentiableAt_const _)).pow m).differentiableWithinAt hs1

theorem primitive_of_band {a : Coeff} (hS : SelbergClass a) {A : Archimedean} {m : ℕ}
    {g : ℂ → ℂ} (h : Continuation a A m g) {d : ℕ} (hd : 3 ≤ d) (hAd : A.degree = d)
    {Q τ σ₀ B : ℝ} (hQ : 1 ≤ Q) (hτ : 0 ≤ τ) (hτd : d * τ < 1 / 2)
    (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ < 1) (hB : 0 ≤ B)
    (hexp : B + d * (σ₀ - 1 / 2) / 2 < d / 4 - 1 / 2 - d * τ / 2)
    (hFE : NearFE d Q m g)
    (hgrow : ∃ C c : ℝ, ∀ s : ℂ, 1 - σ₀ ≤ s.re → s.re ≤ σ₀ →
      ‖value m g s‖ ≤ C * Real.exp (c * |s.im|))
    (hR0 : ∃ C : ℝ, ∀ t : ℝ,
      ‖value m g (line σ₀ t) - bandMain d Q τ (line σ₀ t)‖ ≤ C * (2 + |t|) ^ B) :
    PrimitiveFunction a := by
  have hdiff := value_differentiableOn (m := m) h.entire hσ₁
  obtain ⟨c, T₁, hc, hlow⟩ := band_lower hd hQ hτ hσ₀ hσ₁ hB hexp hdiff
    (fun s h1 h2 => hFE s h1 h2) hgrow hR0
  set e : ℝ := (d : ℝ) / 4 - 1 / 2 - d * τ / 2 with he
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : 0 ≤ e := by
    have : 0 ≤ (d : ℝ) * (σ₀ - 1 / 2) := mul_nonneg hd0 (by linarith)
    linarith
  set β : ℝ := (e + 1 + ((d : ℝ) + 1) / 4) / 2 with hβ
  have hβ1 : ((d : ℝ) + 1) / 4 < β := by rw [hβ, he]; linarith
  have hβ2 : 0 < e + 1 - β := by rw [hβ, he]; linarith
  have hcont : Continuous fun t : ℝ => ‖value m g (line (1 / 2) t)‖ := by
    refine (hdiff.continuousOn.comp_continuous (continuous_line _) fun t => ?_).norm
    simp only [mem_ofPred_eq, line_re]
    constructor <;> linarith
  refine primitive_of_lower_pole hS h (by rw [hAd]; exact_mod_cast hd) (β := β)
    (by rw [hAd]; exact hβ1) ?_
  filter_upwards [eventually_ge_atTop (max T₁ 1),
    (tendsto_rpow_atTop hβ2).eventually_ge_atTop (1 / c)] with T hT hT2
  have hT1 : 1 ≤ T := le_of_max_le_right hT
  have hT0 : 0 < T := by linarith
  have hpt : ∀ t ∈ Icc T (2 * T), c * T ^ e ≤ ‖value m g (line (1 / 2) t)‖ := by
    intro t ht
    have htT : T ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
    refine le_trans ?_ (hlow t ((le_max_left _ _).trans (hT.trans htT)))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT0.le (by linarith) he0) hc.le
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
    (intervalIntegrable_const (c := c * T ^ e)) (hcont.intervalIntegrable T (2 * T)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  refine le_trans ?_ hint
  have hsplit : T ^ (e + 1) = T ^ (e + 1 - β) * T ^ β := by
    rw [← Real.rpow_add hT0]; ring_nf
  have hTβ : 0 ≤ T ^ β := (Real.rpow_pos_of_pos hT0 β).le
  calc T ^ β = c * (1 / c) * T ^ β := by field_simp
    _ ≤ c * T ^ (e + 1 - β) * T ^ β := by gcongr
    _ = (2 * T - T) * (c * T ^ e) := by
        rw [mul_assoc, ← hsplit, Real.rpow_add hT0, Real.rpow_one]; ring

theorem growth_of_completed {d : ℕ} (hd : 3 ≤ d) {Q σ₀ : ℝ} (hQ : 1 ≤ Q) (hσ₀ : 1 / 2 < σ₀)
    (hσ₁ : σ₀ < 1) {F : ℂ → ℂ}
    (hB : ∃ B : ℝ, ∀ s : ℂ, 1 - σ₀ ≤ s.re → s.re ≤ σ₀ →
      ‖(Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * F s‖ ≤ B) :
    ∃ C c : ℝ, ∀ s : ℂ, 1 - σ₀ ≤ s.re → s.re ≤ σ₀ → ‖F s‖ ≤ C * Real.exp (c * |s.im|) := by
  obtain ⟨B, hB⟩ := hB
  have hG := mainTermGamma_realPow hd
  obtain ⟨c0, C0, hc0, hC0, hGb⟩ := hG.bounds (a := 1 - σ₀) (b := σ₀) (by linarith) (by linarith)
    (by linarith)
  set h : ℝ := (d : ℝ) / 2 with hh
  have hh0 : 0 ≤ h := by positivity
  have hQ0 : 0 < Q := by linarith
  refine ⟨|B| / c0, h + Real.pi * h / 2, fun s h1 h2 => ?_⟩
  have hsl : s = line s.re s.im := (Complex.re_add_im s).symm
  set σ := s.re with hσ
  set t := s.im with ht
  have hGl := (hGb σ ⟨h1, h2⟩ t).1
  rw [← hsl] at hGl
  have hn := hB s h1 h2
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ0, norm_pow] at hn
  have hX0 : 0 < 1 + |t| := by positivity
  set X := 1 + |t| with hX
  set E := Real.exp (-(Real.pi * h * |t| / 2)) with hE
  have hQσ : 1 ≤ Q ^ σ := Real.one_le_rpow hQ (by linarith)
  have hGs : ‖(fun s => Complex.Gammaℝ s ^ d) s‖ = ‖Complex.Gammaℝ s‖ ^ d := by simp
  rw [hGs] at hGl
  have hlow : c0 * (X ^ (h * σ + -h) * E) ≤ Q ^ σ * ‖Complex.Gammaℝ s‖ ^ d := by
    calc c0 * (X ^ (h * σ + -h) * E) ≤ ‖Complex.Gammaℝ s‖ ^ d := hGl
      _ ≤ Q ^ σ * ‖Complex.Gammaℝ s‖ ^ d := le_mul_of_one_le_left (by positivity) hQσ
  have hpos : 0 < c0 * (X ^ (h * σ + -h) * E) := by positivity
  have hXe : X ^ (-(h * σ + -h)) ≤ Real.exp (h * |t|) := by
    calc X ^ (-(h * σ + -h)) ≤ X ^ h :=
          Real.rpow_le_rpow_of_exponent_le (by rw [hX]; linarith [abs_nonneg t])
            (by nlinarith)
      _ ≤ Real.exp (h * |t|) := rpow_le_exp_mul hh0 t
  have hmain : ‖F s‖ * (c0 * (X ^ (h * σ + -h) * E)) ≤ |B| := by
    calc ‖F s‖ * (c0 * (X ^ (h * σ + -h) * E)) ≤ ‖F s‖ * (Q ^ σ * ‖Complex.Gammaℝ s‖ ^ d) :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = Q ^ σ * ‖Complex.Gammaℝ s‖ ^ d * ‖F s‖ := by ring
      _ ≤ B := hn
      _ ≤ |B| := le_abs_self B
  rw [← le_div_iff₀ hpos] at hmain
  refine hmain.trans ?_
  have hinv : (X ^ (h * σ + -h))⁻¹ = X ^ (-(h * σ + -h)) := (Real.rpow_neg hX0.le _).symm
  have hEinv : E⁻¹ = Real.exp (Real.pi * h * |t| / 2) := by rw [hE, ← Real.exp_neg]; ring_nf
  rw [div_eq_mul_inv, mul_inv, mul_inv, hinv, hEinv]
  have hex : Real.exp ((h + Real.pi * h / 2) * |t|) = Real.exp (h * |t|) *
      Real.exp (Real.pi * h * |t| / 2) := by rw [← Real.exp_add]; ring_nf
  rw [hex]
  calc |B| * (c0⁻¹ * (X ^ (-(h * σ + -h)) * Real.exp (Real.pi * h * |t| / 2)))
      = |B| / c0 * (X ^ (-(h * σ + -h)) * Real.exp (Real.pi * h * |t| / 2)) := by ring
    _ ≤ |B| / c0 * (Real.exp (h * |t|) * Real.exp (Real.pi * h * |t| / 2)) := by gcongr

end Selberg.Positive
