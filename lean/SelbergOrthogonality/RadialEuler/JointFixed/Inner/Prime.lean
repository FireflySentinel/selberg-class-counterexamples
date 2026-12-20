module

public import SelbergOrthogonality.RadialEuler.JointFixed.Inner.Basic

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

def DrB {d Q : ℝ} {k : ℕ} {ι : Type*} (σ : Scheme d Q k ι) (ξ cW ϑ C ε : ℝ) : Prop :=
  ∀ (p : ℕ) (g F₁ F₂ : ℝ → ℝ) (e : ℕ → ℝ) (M₁ M₂ m : ℝ),
    (∀ s, 0 ≤ s → g s = F₁ s + F₂ s) → ContinuousOn F₁ (Ici 0) → ContinuousOn F₂ (Ici 0) →
    (∀ t, 0 ≤ t → (1 + t) ^ ξ * |F₁ t| ≤ M₁) → (∀ r, 0 ≤ r → |F₂ r| ≤ M₂) →
    (∀ r, 2 ≤ r → |F₂ r| ≤ M₂ * wDecay cW ϑ (r ^ d) / (1 + Real.log r)) →
    (∀ n, |e n| ≤ m * wMult cW ϑ n) → (∀ n : ℕ, (n : ℝ) ≤ pstar Q → e n = 0) →
    |σ.Dr g e p| ≤ C * (ω₀ d Q * (M₁ + M₂) * Q ^ ε + m) * wDecay cW ϑ p

theorem dr_bound (U : Setup) (hd : 3 < U.d) (hcW : 0 < U.cW) (hϑ0 : 0 < U.ϑ) (hϑ1 : U.ϑ < 1)
    {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q : ℝ in atTop, ∀ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q)
      (hinit : InitAdm U.gp.D (pstar Q)) (hlev : LevelAdm U.gp.D (pstar Q)),
      DrB (jS U.gp (by linarith) hQ h2 hinit hlev) ξ U.cW U.ϑ C ε := by
  have hd0 : 0 < U.d := by linarith
  have hd1 : 1 ≤ U.d := by linarith
  have hk : 0 < U.gp.D.k := by have := U.gp.D.two_le; omega
  obtain ⟨C₁, Q₁, h₁⟩ := primebound_density hcW hϑ0 hϑ1 hd0 hξ hε
  obtain ⟨C₂, Q₂, h₂⟩ := primebound_angular hcW hϑ0 hϑ1 hd0 hε
  obtain ⟨C₃, P₀, h₃⟩ := primebound_atoms hcW hϑ0 hϑ1 (η₁ := 1 - U.gp.D.u U.gp.D.M)
    (by linarith [U.gp.D.last])
  set K₀ : ℝ := 2 * U.gp.D.k / (U.gp.D.c * cMM U.gp.D.k U.d) with hK₀
  refine ⟨(|C₁| + |C₂| + |C₃|) * |K₀|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop Q₁, eventually_ge_atTop Q₂, eventually_ge_atTop 1,
    ev_pstar P₀] with Q hQ₁ hQ₂ hQ1 hP
  obtain ⟨hP₀, hsq⟩ := hP
  intro hQ h2 hinit hlev p g F₁ F₂ e M₁ M₂ m hg hF₁c hF₂c hF₁ hF₂ hF₂' he he0
  set σ := jS U.gp hd1 hQ h2 hinit hlev with hσ
  have hM₁ : 0 ≤ M₁ :=
    (mul_nonneg (rpow_nonneg (by norm_num) _) (abs_nonneg _)).trans (hF₁ 0 le_rfl)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hF₂ 0 le_rfl)
  have hm : 0 ≤ m := by
    have := (abs_nonneg _).trans (he 1)
    simpa [wMult] using this
  have hw := PrimeBound.wDecay_pos U.cW U.ϑ p
  have hω := ω₀_pos hd0 hQ
  have hQε : 0 ≤ Q ^ ε := rpow_nonneg hQ.le _
  have hC0 : 0 ≤ |C₁| + |C₂| + |C₃| := by positivity
  have hY : 0 ≤ ω₀ U.d Q * (M₁ + M₂) * Q ^ ε + m :=
    add_nonneg (mul_nonneg (mul_nonneg hω.le (add_nonneg hM₁ hM₂)) hQε) hm
  have hR : 0 ≤ (|C₁| + |C₂| + |C₃|) * |K₀| * (ω₀ U.d Q * (M₁ + M₂) * Q ^ ε + m) *
      wDecay U.cW U.ϑ p :=
    mul_nonneg (mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) hY) hw.le
  by_cases hex : ∃ o, p ∈ (σ.cell o).S
  swap
  · push Not at hex
    have hz : σ.Dr g e p = 0 := by
      unfold Scheme.Dr
      simp [hex]
    rw [hz, abs_zero]
    exact hR
  obtain ⟨o, hpo⟩ := hex
  have hD : σ.Dr g e p = Dcell U.d Q U.gp.D.k (σ.cell o) g e p := Scheme.Dr_tsum σ _ hpo
  rw [hD]
  obtain ⟨P, hPsP, hcase, hab, hb2, hlen, hS, hwt⟩ := gcell_geom (d := U.d) hd1 hQ hk h2 hinit hlev o
  change |Dcell U.d Q U.gp.D.k (gcell U.gp.D (pstar Q) o.1) g e p| ≤ _
  set c := gcell U.gp.D (pstar Q) o.1 with hc
  have ha : 0 ≤ c.a := (σ.good o).a_nonneg
  have hpa : c.a < p := ((σ.good o).mem p hpo).1
  have hp := hS p hpo
  have hmem : ∀ x : ℝ, rad U.d Q (max c.a (min x c.b)) ∈ Icc (rad U.d Q c.a) (rad U.d Q c.b) :=
    fun x => ⟨Cell.rad_mono hd0 hQ ha (le_max_left _ _),
      Cell.rad_mono hd0 hQ (ha.trans (le_max_left _ _)) (max_le hab.le (min_le_right _ _))⟩
  have hA' : ∀ x : ℝ, |c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min x c.b)))| ≤
      K₀ * Real.log P / (c.b - c.a) := fun x => hwt p hpo _ (hmem x)
  have hA : ∀ x : ℝ, |ω₀ U.d Q * c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min x c.b)))| ≤
      ω₀ U.d Q * K₀ * Real.log P / (c.b - c.a) := by
    intro x
    rw [abs_mul, abs_of_pos hω]
    calc ω₀ U.d Q * |c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min x c.b)))|
        ≤ ω₀ U.d Q * (K₀ * Real.log P / (c.b - c.a)) := mul_le_mul_of_nonneg_left (hA' x) hω.le
      _ = ω₀ U.d Q * K₀ * Real.log P / (c.b - c.a) := by ring
  have hcase' : P ≤ Q ∨ P ≤ c.a := by
    rcases hcase with h | h
    · left
      rw [h.2]
      exact pstar_le hQ1
    · exact Or.inr h
  have hsplit : ∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * g s * (Ωc U.d * s ^ (U.d - 1)) =
      (∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₁ s * (Ωc U.d * s ^ (U.d - 1))) +
        ∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₂ s * (Ωc U.d * s ^ (U.d - 1)) := by
    rw [← integral_add (int_cell hd1 hQ ha p hF₁c) (int_cell hd1 hQ ha p hF₂c)]
    refine setIntegral_congr_fun rI_meas fun s hs => ?_
    simp only [hg s (rI_sub hQ ha hs).le]
    ring
  have hI₁ := h₁ Q hQ₁ P c.a c.b p
    (fun x => ω₀ U.d Q * c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min x c.b))))
    (ω₀ U.d Q * K₀) M₁ F₁ (hsq.trans hPsP) ha hab hb2 hcase' hp.1 hp.2.1 hp.2.2 hA hF₁
  have hI₂ := h₂ Q hQ₂ P c.a c.b p
    (fun x => ω₀ U.d Q * c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min x c.b))))
    (ω₀ U.d Q * K₀) M₂ F₂ (hsq.trans hPsP) ha hab hb2 hcase' hp.1 hp.2.1 hp.2.2 hA hF₂ hF₂'
  rw [← rI_wt_eq hd0 hQ ha hab.le p F₁] at hI₁
  rw [← rI_wt_eq hd0 hQ ha hab.le p F₂] at hI₂
  have key : ∀ a Y : ℝ, 0 ≤ Y → a * K₀ * Y ≤ |a| * |K₀| * Y := fun a Y hY =>
    mul_le_mul_of_nonneg_right (by rw [← abs_mul]; exact le_abs_self _) hY
  have hsum : |∑ n ∈ atoms c, c.wt U.d Q U.gp.D.k p (rad U.d Q n) * e n| ≤
      |C₃| * |K₀| * (m * wDecay U.cW U.ϑ p) := by
    rcases hcase with ⟨ha0, -⟩ | hPa
    · have hb : c.b = pstar Q := gcell_init_b h2 o ha0
      have hz : ∑ n ∈ atoms c, c.wt U.d Q U.gp.D.k p (rad U.d Q n) * e n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          rw [he0 n (by rw [← hb]; exact ((mem_atoms ha (ha.trans hab.le)).mp hn).2), mul_zero]
      rw [hz, abs_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hm hw.le)
    · have h := h₃ P c.a c.b p (fun x => c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min x c.b))))
        K₀ m e (hP₀.trans hPsP) hPa hab hb2 hlen hp.1 (hPa.trans hpa.le) hp.2.2 hA' he
      have heq : ∑ n ∈ atoms c, c.wt U.d Q U.gp.D.k p (rad U.d Q n) * e n =
          ∑ n ∈ Finset.Ioc ⌊c.a⌋₊ ⌊c.b⌋₊,
            c.wt U.d Q U.gp.D.k p (rad U.d Q (max c.a (min (n : ℝ) c.b))) * e n :=
        Finset.sum_congr rfl fun n hn => by
          obtain ⟨h1, h2'⟩ := (mem_atoms ha (ha.trans hab.le)).mp hn
          rw [min_eq_left h2', max_eq_right h1.le]
      rw [heq]
      calc _ ≤ C₃ * K₀ * m * wDecay U.cW U.ϑ p := h
        _ = C₃ * K₀ * (m * wDecay U.cW U.ϑ p) := by ring
        _ ≤ _ := key C₃ _ (mul_nonneg hm hw.le)
  have t1 : |∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₁ s * (Ωc U.d * s ^ (U.d - 1))| ≤
      |C₁| * |K₀| * (ω₀ U.d Q * M₁ * Q ^ ε * wDecay U.cW U.ϑ p) :=
    calc _ ≤ C₁ * (ω₀ U.d Q * K₀) * M₁ * Q ^ ε * wDecay U.cW U.ϑ p := hI₁
      _ = C₁ * K₀ * (ω₀ U.d Q * M₁ * Q ^ ε * wDecay U.cW U.ϑ p) := by ring
      _ ≤ _ := key C₁ _ (mul_nonneg (mul_nonneg (mul_nonneg hω.le hM₁) hQε) hw.le)
  have t2 : |∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₂ s * (Ωc U.d * s ^ (U.d - 1))| ≤
      |C₂| * |K₀| * (ω₀ U.d Q * M₂ * Q ^ ε * wDecay U.cW U.ϑ p) :=
    calc _ ≤ C₂ * (ω₀ U.d Q * K₀) * M₂ * Q ^ ε * wDecay U.cW U.ϑ p := hI₂
      _ = C₂ * K₀ * (ω₀ U.d Q * M₂ * Q ^ ε * wDecay U.cW U.ϑ p) := by ring
      _ ≤ _ := key C₂ _ (mul_nonneg (mul_nonneg (mul_nonneg hω.le hM₂) hQε) hw.le)
  have hE : 0 ≤ |K₀| * wDecay U.cW U.ϑ p * (|C₁| * (ω₀ U.d Q * M₂ * Q ^ ε + m) +
      |C₂| * (ω₀ U.d Q * M₁ * Q ^ ε + m) + |C₃| * (ω₀ U.d Q * (M₁ + M₂) * Q ^ ε)) := by
    have h1 := mul_nonneg (mul_nonneg hω.le hM₁) hQε
    have h2' := mul_nonneg (mul_nonneg hω.le hM₂) hQε
    have h3 := mul_nonneg (mul_nonneg hω.le (add_nonneg hM₁ hM₂)) hQε
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hw.le)
      (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg h2' hm))
        (mul_nonneg (abs_nonneg _) (add_nonneg h1 hm))) (mul_nonneg (abs_nonneg _) h3))
  unfold Dcell
  rw [hsplit]
  calc _ ≤ |(∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₁ s * (Ωc U.d * s ^ (U.d - 1))) +
        ∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₂ s * (Ωc U.d * s ^ (U.d - 1))| +
        |∑ n ∈ atoms c, c.wt U.d Q U.gp.D.k p (rad U.d Q n) * e n| := abs_add_le _ _
    _ ≤ |∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₁ s * (Ωc U.d * s ^ (U.d - 1))| +
        |∫ s in rI U.d Q c, c.wt U.d Q U.gp.D.k p s * F₂ s * (Ωc U.d * s ^ (U.d - 1))| +
        |∑ n ∈ atoms c, c.wt U.d Q U.gp.D.k p (rad U.d Q n) * e n| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ |C₁| * |K₀| * (ω₀ U.d Q * M₁ * Q ^ ε * wDecay U.cW U.ϑ p) +
        |C₂| * |K₀| * (ω₀ U.d Q * M₂ * Q ^ ε * wDecay U.cW U.ϑ p) +
        |C₃| * |K₀| * (m * wDecay U.cW U.ϑ p) := add_le_add (add_le_add t1 t2) hsum
    _ ≤ |C₁| * |K₀| * (ω₀ U.d Q * M₁ * Q ^ ε * wDecay U.cW U.ϑ p) +
        |C₂| * |K₀| * (ω₀ U.d Q * M₂ * Q ^ ε * wDecay U.cW U.ϑ p) +
        |C₃| * |K₀| * (m * wDecay U.cW U.ϑ p) + |K₀| * wDecay U.cW U.ϑ p *
          (|C₁| * (ω₀ U.d Q * M₂ * Q ^ ε + m) + |C₂| * (ω₀ U.d Q * M₁ * Q ^ ε + m) +
            |C₃| * (ω₀ U.d Q * (M₁ + M₂) * Q ^ ε)) := le_add_of_nonneg_right hE
    _ = _ := by ring

end Selberg.RadialEuler
