module

public import SelbergDefinitions.Positive.Phi
public import SelbergOrthogonality.Recovery.MainTermReflect
public import SelbergOrthogonality.Recovery.MainTermInstances

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate Topology

namespace Selberg.Positive

def PhiC (d : ℕ) (x : ℝ) : ℂ := mellinInv 1 (GR d) x

def Phi (d : ℕ) (x : ℝ) : ℝ := (PhiC d x).re

theorem GR_mtg {d : ℕ} (hd : 3 ≤ d) :
    MainTermGamma (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) (2 * π) :=
  mainTermGamma_realPow hd

theorem GR_decay {d : ℕ} (hd : 3 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖GR d (line σ t)‖ ≤ C * (1 + |t|) ^ (-2 : ℝ) := by
  obtain ⟨c0, C0, -, hC0, hG⟩ := (GR_mtg hd).bounds ha hab hb
  obtain ⟨Cd, hCd, hdk⟩ := exp_decay_le (a := π * ((d : ℝ) / 2) / 2)
    (p := (d : ℝ) / 2 * b + -((d : ℝ) / 2)) (by positivity)
  refine ⟨C0 * Cd, by positivity, fun σ hσ t => ?_⟩
  have h1 := (hG σ hσ t).2
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have h2 : (1 + |t|) ^ ((d : ℝ) / 2 * σ + -((d : ℝ) / 2)) ≤
      (1 + |t|) ^ ((d : ℝ) / 2 * b + -((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
      (by nlinarith [hσ.2])
  have h3 := hdk t
  rw [show π * ((d : ℝ) / 2) / 2 * |t| = π * ((d : ℝ) / 2) * |t| / 2 by ring] at h3
  calc ‖GR d (line σ t)‖
      ≤ C0 * ((1 + |t|) ^ ((d : ℝ) / 2 * σ + -((d : ℝ) / 2)) *
          Real.exp (-(π * ((d : ℝ) / 2) * |t| / 2))) := h1
    _ ≤ C0 * ((1 + |t|) ^ ((d : ℝ) / 2 * b + -((d : ℝ) / 2)) *
          Real.exp (-(π * ((d : ℝ) / 2) * |t| / 2))) := by gcongr
    _ ≤ C0 * (Cd * (1 + |t|) ^ (-2 : ℝ)) := by gcongr
    _ = _ := by ring

theorem GR_line_continuous {d : ℕ} (hd : 3 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ => GR d (line σ t) :=
  (GR_mtg hd).diff.continuousOn.comp_continuous (continuous_line σ) fun t => by
    simp only [mem_ofPred_eq, line_re]; exact hσ

theorem GR_line_integrable {d : ℕ} (hd : 3 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) :
    Integrable fun t : ℝ => GR d (line σ t) := by
  obtain ⟨C, -, hC⟩ := GR_decay hd hσ le_rfl hσ'
  exact integrable_of_line_bound (GR_line_continuous hd hσ) (hC σ ⟨le_rfl, le_rfl⟩)

theorem GR_shift {d : ℕ} (hd : 3 ≤ d) {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₁' : σ₁ ≤ 3 / 2) (h₂ : 0 < σ₂)
    (h₂' : σ₂ ≤ 3 / 2) {y : ℝ} (hy : 0 < y) :
    mellinInv σ₁ (GR d) y = mellinInv σ₂ (GR d) y := by
  have key : ∀ a b : ℝ, 0 < a → b ≤ 3 / 2 → a ≤ b →
      mellinInv a (GR d) y = mellinInv b (GR d) y := by
    intro a b ha hb hab
    obtain ⟨C, hC, hdec⟩ := GR_decay hd ha hab hb
    rw [mellinInv_line, mellinInv_line]
    congr 1
    refine shift_of_bound (F := fun s => GR d s * (y : ℂ) ^ (-s))
      (C := C * (y ^ (-b) + y ^ (-a))) hab ?_ ?_
    · intro s hs
      have hs' : 0 < s.re := by linarith [hs.1]
      exact (((GR_mtg hd).diff.differentiableAt (isOpen_lt continuous_const Complex.continuous_re
        |>.mem_nhds hs')).mul
        ((differentiableAt_id.neg).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))).differentiableWithinAt
    · intro σ hσ t
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp only [Complex.neg_re, line_re]
      have h1 := hdec σ hσ t
      have h2 : y ^ (-σ) ≤ y ^ (-b) + y ^ (-a) :=
        rpow_le_add_of_exp_mem hy (by linarith [hσ.2]) (by linarith [hσ.1])
      calc ‖GR d (line σ t)‖ * y ^ (-σ)
          ≤ C * (1 + |t|) ^ (-2 : ℝ) * (y ^ (-b) + y ^ (-a)) := by gcongr
        _ = _ := by ring
  rcases le_total σ₁ σ₂ with h12 | h12
  · exact key σ₁ σ₂ h₁ h₂' h12
  · exact (key σ₂ σ₁ h₂ h₁' h12).symm

theorem GR_conj (d : ℕ) (s : ℂ) : GR d (conj s) = conj (GR d s) := by
  simp only [GR, Complex.Gammaℝ_conj, map_pow]

theorem PhiC_conj (d : ℕ) {x : ℝ} (hx : 0 < x) : conj (PhiC d x) = PhiC d x := by
  set f : ℝ → ℂ := fun t => GR d (line 1 t) * (x : ℂ) ^ (-line 1 t) with hf
  have hneg (t : ℝ) : f (-t) = conj (f t) := by
    have hx' : (x : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]; exact pi_pos.ne
    simp only [hf, map_mul]
    rw [← GR_conj, conj_line]
    congr 1
    rw [show -line 1 (-t) = conj (-line 1 t) by rw [map_neg, conj_line],
      Complex.cpow_conj _ _ hx', Complex.conj_ofReal]
  have hint : (∫ t : ℝ, f t) = conj (∫ t : ℝ, f t) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    simp only [hneg]
  rw [PhiC, mellinInv_line, map_mul, ← hf, ← hint, Complex.conj_ofReal]

theorem Phi_ofReal (d : ℕ) {x : ℝ} (hx : 0 < x) : (Phi d x : ℂ) = PhiC d x :=
  Complex.conj_eq_iff_re.mp (PhiC_conj d hx)

theorem Phi_eq_mellinInv {d : ℕ} (hd : 3 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) {x : ℝ}
    (hx : 0 < x) : (Phi d x : ℂ) = mellinInv σ (GR d) x := by
  rw [Phi_ofReal d hx, PhiC, GR_shift hd one_pos (by norm_num) hσ hσ' hx]

theorem Phi_hasMellin {d : ℕ} (hd : 3 ≤ d) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 3 / 2) :
    HasMellin (fun x => (Phi d x : ℂ)) s (GR d s) := by
  set a := s.re / 2
  set b := (s.re + 3 / 2) / 2
  have ha : 0 < a := by positivity
  have key := hasMellin_mellinInv (F := GR d) (a := a) (b := b) (σ := s.re)
    (by simp only [a]; linarith) (by simp only [b]; linarith)
    (fun σ' hσ' => GR_line_integrable hd (by linarith [hσ'.1]) (by simp only [b] at hσ'; linarith [hσ'.2]))
    (fun σ' hσ' x hx => GR_shift hd (by linarith [hσ'.1]) (by simp only [b] at hσ'; linarith [hσ'.2])
      hs hs'.le hx)
    (GR_line_continuous hd hs) rfl
  have heq : EqOn (fun x => (Phi d x : ℂ)) (mellinInv s.re (GR d)) (Ioi 0) :=
    fun x hx => Phi_eq_mellinInv hd hs hs'.le hx
  refine ⟨?_, ?_⟩
  · refine key.1.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [heq hy]
  · rw [← key.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by simp only [heq hy]

theorem Phi_bound {d : ℕ} (hd : 3 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → |Phi d x| ≤ C * x ^ (-σ) := by
  refine ⟨1 / (2 * π) * ∫ t : ℝ, ‖GR d (line σ t)‖, by positivity, fun x hx => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Phi_eq_mellinInv hd hσ hσ' hx]
  exact mellinInv_norm_le hx _

theorem Phi_continuousOn {d : ℕ} (hd : 3 ≤ d) : ContinuousOn (Phi d) (Ioi 0) := by
  have h := mellinInv_continuousOn (GR_line_integrable hd one_pos (by norm_num) : Integrable
    fun t : ℝ => GR d (line 1 t))
  exact Complex.continuous_re.comp_continuousOn h

theorem mainterm_pairing' {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ : ℝ}
    (hτ : 0 ≤ τ) (ς : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s : ℂ, s.re = 7 / 5 → HasMellin (fun x => (Φ x : ℂ)) s (G s)) {y : ℝ} (hy : 0 < y) :
    ((∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y) : ℝ) : ℂ) =
      mellinInv (7 / 5) (mainH h κ τ (fun _ => 1) (signB ς)) y := by
  have hconv : MellinConvergent (fun x : ℝ => (Φ (x * y) : ℂ)) ((7 / 5 : ℝ) : ℂ) := by
    have h1 := (hΦ ((7 / 5 : ℝ) : ℂ) (by simp only [Complex.ofReal_re])).1
    have h2 := (MellinConvergent.comp_mul_left (f := fun x => (Φ x : ℂ)) (s := ((7 / 5 : ℝ) : ℂ))
      hy).mpr h1
    simpa only [mul_comm y] using h2
  rw [← integral_complex_ofReal]
  calc ∫ x in Ioi (0 : ℝ), ((mainW G h κ τ ς x * Φ (x * y) : ℝ) : ℂ)
      = ∫ x in Ioi (0 : ℝ), (1 / (2 * π) : ℂ) * ((∫ t : ℝ,
          mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) * (x : ℂ) ^ (line (7 / 5) t - 1)) *
            (Φ (x * y) : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [Complex.ofReal_mul, mainW_ofReal hG τ ς hx, mainWc_eq]
        ring
    _ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, mainM G h κ τ (fun _ => 1) (signB ς) (line (7 / 5) t) *
          mellin (fun x : ℝ => (Φ (x * y) : ℂ)) (line (7 / 5) t) := by
        rw [integral_const_mul, vertical_pairing (mainM_integrable hG hτ ς) hconv]
    _ = _ := by
        rw [mellinInv_line]
        congr 1
        · push_cast; ring
        congr 1
        ext t
        have hs : 0 < (line (7 / 5) t).re := by simp only [line_re]; norm_num
        have hm := mellin_comp_mul_right (fun x => (Φ x : ℂ)) (line (7 / 5) t) hy
        rw [hm, (hΦ _ (line_re _ _)).2, smul_eq_mul]
        have hG0 := hG.ne_zero _ hs
        unfold mainM
        field_simp

theorem mainterm_reflect' {G : ℂ → ℂ} {h κ cG : ℝ} (hG : MainTermGamma G h κ cG) {τ ς : ℝ}
    (hτ : 0 ≤ τ) (hς : ς = 1 ∨ ς = -1) {Φ : ℝ → ℝ}
    (hΦ : ∀ s : ℂ, s.re = 7 / 5 → HasMellin (fun x => (Φ x : ℂ)) s (G s)) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y) =
      ς * y⁻¹ * ∫ x in Ioi 0, mainW G h κ τ ς x * Φ (x * y⁻¹) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mainterm_pairing' hG hτ ς hΦ hy,
    mainterm_pairing' hG hτ ς hΦ (inv_pos.mpr hy), mainH_mellinInv_reflect hG.h_pos hς hy]

theorem Phi_reflect {d : ℕ} (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioi 0, mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 x * Phi d (x * y) =
      y⁻¹ * ∫ x in Ioi 0, mainW (GR d) ((d : ℝ) / 2) (-((d : ℝ) / 2)) τ 1 x * Phi d (x * y⁻¹) := by
  have := mainterm_reflect' (GR_mtg hd) hτ (Or.inl rfl) (Φ := Phi d)
    (fun s hs => Phi_hasMellin hd (by rw [hs]; norm_num) (by rw [hs]; norm_num)) hy
  rw [this, one_mul]

end Selberg.Positive
