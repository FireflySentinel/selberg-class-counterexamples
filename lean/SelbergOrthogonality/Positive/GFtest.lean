module

public import SelbergDefinitions.Positive.GFtest
public import SelbergOrthogonality.Positive.FTest
public import SelbergOrthogonality.Positive.Et
public import SelbergOrthogonality.Positive.SBSA
public import SelbergOrthogonality.Positive.R0Base
public import SelbergOrthogonality.NearOne.StartInverse
public import SelbergOrthogonality.NearOne.StartSM

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory ComplexConjugate
open scoped Topology

namespace Selberg.Positive

theorem measurable_Gammaℝ : Measurable Complex.Gammaℝ := by
  have h : Complex.Gammaℝ = fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹ := funext fun s => (inv_inv _).symm
  rw [h]
  exact Complex.differentiable_Gammaℝ_inv.continuous.measurable.inv

theorem measurable_Phi (d : ℕ) : Measurable (Phi d) := by
  have hs : Measurable (fun p : ℝ × ℝ => ((1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) :=
    measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
  have hm : Measurable (Function.uncurry fun (x y : ℝ) =>
      (x : ℂ) ^ (-(((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        GR d (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine Measurable.mul ?_ ?_
    · exact (Complex.measurable_ofReal.comp measurable_fst).pow hs.neg
    · exact (measurable_Gammaℝ.comp hs).pow_const d
  have hi := (hm.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))).measurable
  show Measurable (fun x => (mellinInv 1 (GR d) x).re)
  unfold mellinInv
  simp only [smul_eq_mul]
  exact Complex.measurable_re.comp (hi.const_mul _)

theorem measurable_ftest (d : ℕ) (Q w : ℝ) : Measurable (ftest d Q w) := by
  unfold ftest
  exact ((measurable_Phi d).comp (measurable_id.mul_const _)).sub
    (measurable_const.mul ((measurable_Phi d).comp (measurable_id.mul_const _)))

theorem struncR_eq (c : ℕ → ℝ) (ρ g : ℝ → ℝ) (x T : ℝ) :
    NearOne.StruncR c ρ g x T = sInt c ρ 0 T (fun m => g (m * x)) := by
  unfold NearOne.StruncR sInt
  rw [Nat.floor_zero, show Finset.Icc 1 ⌊T⌋₊ = Finset.Ioc 0 ⌊T⌋₊ by ext; simp; omega]

theorem gA_props (hRH : _root_.RiemannHypothesis) (d ℓ e k N : ℕ) {δ ε₁ R₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 5) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 100) (hR₀ : 0 ≤ R₀)
    {Z : Finset ℂ} {α : ℕ → Fin d → ℂ} (h : NearOne.AHyp d ℓ k N δ R₀ Z α)
    (hα : ∀ p, NearOne.ConjClosed (α p)) (hZc : ∀ z ∈ Z, conj z ∈ Z)
    (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) :
    (∀ x, 0 < x → Tendsto (fun T => sInt (cAo d ℓ e α) (ρAo d ℓ e k Z α δ ε₁ R₀) 0 T
      (fun m => ftest d Q w (m * x))) atTop (𝓝 (gA d ℓ e k Z α δ ε₁ R₀ (ftest d Q w) x))) ∧
    (∀ x, 0 < x → Tendsto (fun T => sInt (cBo d ℓ e α) (ρBo d ℓ e k Z α δ ε₁ R₀) 0 T
      (fun m => gA d ℓ e k Z α δ ε₁ R₀ (ftest d Q w) (m * x))) atTop (𝓝 (ftest d Q w x))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → |gA d ℓ e k Z α δ ε₁ R₀ (ftest d Q w) x| ≤ C * x ^ (-(1 - δ)) := by
  obtain ⟨C, C', hW, hW'⟩ := ftest_weighted hd hQ hw (γ := 1 / 2) (β := 3 / 2) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  have hinv := fun x (hx : 0 < x) => NearOne.inverse_real hRH d ℓ e k N hδ hδ1 hε₁ hε₁' hR₀ h hα
    hZc hW hW' (by norm_num) (by norm_num) (by linarith) hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := (hinv x hx).1
    simp only [struncR_eq] at this
    exact this
  · have := (hinv x hx).2
    simp only [struncR_eq] at this
    exact this
  · obtain ⟨K, -, hK⟩ := NearOne.signedHyp_AB hRH d ℓ e k N (ε₁ := ε₁) hδ hε₁ hR₀
    obtain ⟨hA, -, -⟩ := hK Z α h
    have hzre : (NearOne.boxL δ (R₀ + 1)).re = 1 - δ := rfl
    obtain ⟨C2, hC2, hb⟩ := NearOne.Sop_bound_pow hA
      (by simp only [NearOne.boxL, NearOne.boxR]; linarith)
      (by simp only [NearOne.boxL, NearOne.boxR]; linarith)
      (by rw [hzre]; linarith) (by simp only [NearOne.boxR]; linarith) hW (p := 1 - δ)
      (by linarith) (by rw [hzre]) (by linarith) (by linarith)
    exact ⟨C2, hC2, fun x hx => (Complex.abs_re_le_norm _).trans (hb x hx)⟩

theorem integrable_rho_ftest {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    (hβ : β < 1 / 2) {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {x : ℝ}
    (hx : 0 < x) : IntegrableOn (fun m => ρ m * ftest d Q w (m * x)) (Ioi 0) := by
  obtain ⟨Cf, hCf, hf2⟩ := ftest_two hd hQ hw
  have hK := h.K_nonneg
  refine integrableOn_Ioi_split (p := -β - 1 / 2) (q := ε - 3 / 2)
    (A := K * (Cf * x ^ (-(1 / 2 : ℝ)))) (B := K * (Cf * x ^ (-(3 / 2 : ℝ))))
    (by linarith) (by linarith [h.eps_le]) ?_ ?_ ?_
  · exact (h.meas.mul ((measurable_ftest d Q w).comp (measurable_id.mul_const x))).aestronglyMeasurable
  · intro m hm hm1
    rw [abs_mul]
    have a1 := h.dens0 m hm hm1
    have a2 := (hf2 (m * x) (mul_pos hm hx)).1
    rw [Real.mul_rpow hm.le hx.le] at a2
    calc |ρ m| * |ftest d Q w (m * x)| ≤ (K * m ^ (-β)) * (Cf * (m ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = K * (Cf * x ^ (-(1 / 2 : ℝ))) * m ^ (-β - 1 / 2) := by
          rw [show -β - 1 / 2 = -β + -(1 / 2 : ℝ) by ring, Real.rpow_add hm]
          ring
  · intro m hm
    have hm0 : 0 < m := by linarith
    rw [abs_mul]
    have a1 := h.dens1 m hm.le
    have a2 := (hf2 (m * x) (mul_pos hm0 hx)).2
    rw [Real.mul_rpow hm0.le hx.le] at a2
    calc |ρ m| * |ftest d Q w (m * x)| ≤ (K * m ^ ε) * (Cf * (m ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)))) :=
          mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = K * (Cf * x ^ (-(3 / 2 : ℝ))) * m ^ (ε - 3 / 2) := by
          rw [show ε - 3 / 2 = ε + -(3 / 2 : ℝ) by ring, Real.rpow_add hm0]
          ring

theorem summable_c_ftest {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K)
    {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => c n * ftest d Q w (n * x)) := by
  obtain ⟨Cf, hCf, hf2⟩ := ftest_two hd hQ hw
  have hK := h.K_nonneg
  have hs : Summable (fun n : ℕ => K * (Cf * x ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (ε - 3 / 2)) :=
    (Real.summable_nat_rpow.mpr (by linarith [h.eps_le])).mul_left _
  refine Summable.of_norm_bounded hs fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [h.zero, zero_mul, norm_zero]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_mul]
  have a1 := h.coef n
  have a2 := (hf2 (n * x) (mul_pos hn0 hx)).2
  rw [Real.mul_rpow hn0.le hx.le] at a2
  calc |c n| * |ftest d Q w (n * x)| ≤ (K * (n : ℝ) ^ ε) *
        (Cf * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    _ = K * (Cf * x ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (ε - 3 / 2) := by
        rw [show ε - 3 / 2 = ε + -(3 / 2 : ℝ) by ring, Real.rpow_add hn0]
        ring

theorem g_eq_SB {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1 / 2)
    {d : ℕ} (hd : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hg : Tendsto (fun T => sInt c ρ 0 T (fun m => ftest d Q w (m * x))) atTop (𝓝 (g x))) :
    g x = SB c ρ (ftest d Q w) x :=
  tendsto_nhds_unique hg (sInt_tendsto_SB h.zero (summable_c_ftest h hd hQ hw hx)
    (integrable_rho_ftest h hβ hd hQ hw hx))

theorem Et_ftest {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (hβ : β < 1 / 2)
    {d : ℕ} (hd3 : 3 ≤ d) {Q w : ℝ} (hQ : 0 < Q) (hw : 0 < w) (hd : (JJ : ℝ) + 1 < kapR d)
    (j : ℕ) {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hg : Tendsto (fun T => sInt c ρ 0 T (fun m => ftest d Q w (m * x))) atTop (𝓝 (g x))) :
    paperEt d Q c ρ j (ftest d Q w) x = g x := by
  have hk : 1 < kapR d := by have : (0 : ℝ) ≤ JJ := Nat.cast_nonneg _; linarith
  obtain ⟨Cf, hCf, hf2⟩ := ftest_two hd3 hQ hw
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ (j + n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).comp
      (show Tendsto (fun n : ℕ => j + n) atTop atTop by simpa only [Nat.add_comm j] using tendsto_add_atTop_nat j)
  have hz : Tendsto (fun n : ℕ => c (2 ^ (j + n)) * ftest d Q w ((2 : ℝ) ^ (j + n) * x))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using
      (summable_c_ftest h hd3 hQ hw hx).tendsto_atTop_zero.comp hpow
  rw [paperEt_eq_of_anti h d hQ hd j (ftest_N0OK hd3 hQ hw) (measurable_ftest d Q w)
    (ftest_continuousOn hd3 hQ hw) (fun y hy => Rop_ftest hd3 hk hQ hw hy) hx hz]
  refine Et_eq_of_tendsto h d hQ hd j (ftest_N0OK hd3 hQ hw) (measurable_ftest d Q w)
    (ftest_continuousOn hd3 hQ hw) (fun y hy => Rop_ftest hd3 hk hQ hw hy) hx (fun T hT => ?_) hg
  refine h.intInt (s := 1 / 2) (C := Cf * x ^ (-(1 / 2 : ℝ))) (by norm_num) (by linarith)
    ((ftest_continuousOn hd3 hQ hw).comp (continuousOn_id.mul continuousOn_const)
      fun m hm => mul_pos hm hx) (fun m hm => ?_) hT
  have a2 := (hf2 (m * x) (mul_pos hm hx)).1
  rw [Real.mul_rpow hm.le hx.le] at a2
  calc |ftest d Q w (m * x)| ≤ Cf * (m ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) := a2
    _ = Cf * x ^ (-(1 / 2 : ℝ)) * m ^ (-(1 / 2 : ℝ)) := by ring

end Selberg.Positive
