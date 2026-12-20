module

public import SelbergOrthogonality.NearOne.StartSigned
public import SelbergOrthogonality.NearOne.StartEuler
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

noncomputable section

open Filter Finset Complex
open scoped Topology

namespace Selberg.NearOne

def Xz : ℂ → ℂ := Function.update (fun w => (w - 1) * riemannZeta w) 1 1

theorem Xz_of_ne {w : ℂ} (hw : w ≠ 1) : Xz w = (w - 1) * riemannZeta w :=
  Function.update_of_ne hw _ _

theorem Xz_one : Xz 1 = 1 := Function.update_self _ _ _

theorem differentiableAt_Xz_of_ne {w : ℂ} (hw : w ≠ 1) : DifferentiableAt ℂ Xz w := by
  have he : Xz =ᶠ[𝓝 w] fun w => (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    exact Xz_of_ne hv
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq he

theorem differentiable_Xz : Differentiable ℂ Xz := by
  intro w
  by_cases hw : w = 1
  · subst hw
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact differentiableAt_Xz_of_ne hv
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact differentiableAt_Xz_of_ne hw

theorem Xz_ne_zero (hRH : _root_.RiemannHypothesis) {w : ℂ} (hw : 1 / 2 < w.re) : Xz w ≠ 0 := by
  by_cases h1 : w = 1
  · rw [h1, Xz_one]
    exact one_ne_zero
  · rw [Xz_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (zeta_ne_zero_RH hRH hw h1)

def hZ (k : ℕ) (Z : Finset ℂ) (W : ℂ → ℂ) (s : ℂ) : ℂ :=
  Xz s ^ k * (∏ z ∈ Z, ((s + z - 1) * (Xz (s + z))⁻¹)) * W s

theorem zeros_near_one (hRH : _root_.RiemannHypothesis) {k : ℕ} {Z : Finset ℂ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hZ0 : ∀ z ∈ Z, 0 ≤ z.re) (hZδ : ∀ z ∈ Z, z.re ≤ δ / 2)
    (h0 : 1 ≤ k → (0 : ℂ) ∉ Z) {g W : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hW : DifferentiableOn ℂ W {s | 1 - δ < s.re}) (hW0 : ∀ s : ℂ, 1 - δ < s.re → W s ≠ 0)
    (hgs : ∀ s : ℂ, 1 < s.re →
      g s = (s - 1) ^ k * (riemannZeta s ^ k * (∏ z ∈ Z, riemannZeta (s + z))⁻¹) * W s) :
    (∀ s : ℂ, 1 - δ < s.re → (g s = 0 ↔ ∃ z ∈ Z, s = 1 - z)) ∧
      (∀ z ∈ Z, analyticOrderAt g (1 - z) = 1) ∧ (1 ≤ k → g 1 ≠ 0) := by
  set U : Set ℂ := {s | 1 - δ < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hhalf : ∀ s ∈ U, ∀ z ∈ Z, 1 / 2 < (s + z).re := fun s hs z hz => by
    rw [Complex.add_re]
    have : 1 - δ < s.re := hs
    linarith [hZ0 z hz]
  have hXs : ∀ s ∈ U, Xz s ≠ 0 := fun s hs => Xz_ne_zero hRH (by
    have : 1 - δ < s.re := hs
    linarith)
  have hfac : ∀ s ∈ U, ∀ z ∈ Z,
      DifferentiableAt ℂ (fun s => (s + z - 1) * (Xz (s + z))⁻¹) s := fun s hs z hz =>
    ((differentiableAt_id.add_const z).sub_const 1).mul
      ((differentiable_Xz.differentiableAt.comp s (differentiableAt_id.add_const z)).inv
        (Xz_ne_zero hRH (hhalf s hs z hz)))
  have hhd : DifferentiableOn ℂ (hZ k Z W) U := by
    intro s hs
    have hp : DifferentiableAt ℂ (fun s => ∏ z ∈ Z, ((s + z - 1) * (Xz (s + z))⁻¹)) s :=
      DifferentiableAt.fun_finsetProd fun z hz => hfac s hs z hz
    exact (((differentiable_Xz.differentiableAt.pow k).mul hp).differentiableWithinAt).mul (hW s hs)
  have heq1 : ∀ s : ℂ, 1 < s.re → g s = hZ k Z W s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
    have hprod : (∏ z ∈ Z, riemannZeta (s + z))⁻¹ = ∏ z ∈ Z, ((s + z - 1) * (Xz (s + z))⁻¹) := by
      rw [← prod_inv_distrib]
      refine prod_congr rfl fun z hz => ?_
      have hsz : s + z ≠ 1 := fun h => by
        have := congrArg Complex.re h
        rw [Complex.add_re, Complex.one_re] at this
        linarith [hZ0 z hz]
      rw [Xz_of_ne hsz, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hsz), one_mul]
    rw [hgs s hs, hZ, Xz_of_ne hs1, hprod, mul_pow]
    ring
  have heqU : Set.EqOn g (hZ k Z W) U := by
    refine (hg.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hhd.analyticOnNhd hUo) (convex_halfSpace_re_gt (1 - δ)).isPreconnected (z₀ := 2)
      (by show 1 - δ < (2 : ℂ).re; simp; linarith) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with s hs
    exact heq1 s hs
  have hzero : ∀ s ∈ U, (hZ k Z W s = 0 ↔ ∃ z ∈ Z, s = 1 - z) := by
    intro s hs
    rw [hZ, mul_eq_zero, mul_eq_zero, prod_eq_zero_iff]
    simp only [pow_eq_zero_iff', hXs s hs, false_and, false_or, hW0 s hs, or_false, mul_eq_zero,
      inv_eq_zero]
    constructor
    · rintro ⟨z, hz, h | h⟩
      · exact ⟨z, hz, by linear_combination h⟩
      · exact absurd h (Xz_ne_zero hRH (hhalf s hs z hz))
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, Or.inl (by ring)⟩
  have hmemU : ∀ z ∈ Z, 1 - z ∈ U := fun z hz => by
    show 1 - δ < (1 - z).re
    rw [Complex.sub_re, Complex.one_re]
    have := hZδ z hz
    have := hZ0 z hz
    linarith
  refine ⟨fun s hs => by rw [heqU hs]; exact hzero s hs, fun z₀ hz₀ => ?_, fun hk => ?_⟩
  · set s₀ := 1 - z₀
    set q : ℂ → ℂ := fun s => Xz s ^ k * ((Xz (s + z₀))⁻¹ *
      ∏ z ∈ Z.erase z₀, ((s + z - 1) * (Xz (s + z))⁻¹)) * W s with hq
    have hqd : DifferentiableOn ℂ q U := by
      intro s hs
      have hp : DifferentiableAt ℂ
          (fun s => ∏ z ∈ Z.erase z₀, ((s + z - 1) * (Xz (s + z))⁻¹)) s :=
        DifferentiableAt.fun_finsetProd fun z hz => hfac s hs z (mem_of_mem_erase hz)
      have hi : DifferentiableAt ℂ (fun s => (Xz (s + z₀))⁻¹) s :=
        (differentiable_Xz.differentiableAt.comp s (differentiableAt_id.add_const z₀)).inv
          (Xz_ne_zero hRH (hhalf s hs z₀ hz₀))
      exact (((differentiable_Xz.differentiableAt.pow k).mul (hi.mul hp)).differentiableWithinAt).mul
        (hW s hs)
    have hU0 : U ∈ 𝓝 s₀ := hUo.mem_nhds (hmemU z₀ hz₀)
    have hqa : AnalyticAt ℂ q s₀ := hqd.analyticAt hU0
    have hq0 : q s₀ ≠ 0 := by
      have hs₀ := hmemU z₀ hz₀
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hXs s₀ hs₀)) (mul_ne_zero
        (inv_ne_zero (Xz_ne_zero hRH (hhalf s₀ hs₀ z₀ hz₀))) ?_)) (hW0 s₀ hs₀)
      refine prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_
        (inv_ne_zero (Xz_ne_zero hRH (hhalf s₀ hs₀ z (mem_of_mem_erase hz))))
      have hne := ne_of_mem_erase hz
      intro h
      exact hne (by linear_combination h)
    have hga : AnalyticAt ℂ g s₀ := hg.analyticAt s₀
    refine hga.analyticOrderAt_eq_natCast.mpr ⟨q, hqa, hq0, ?_⟩
    filter_upwards [hU0] with s hs
    rw [heqU hs, hZ, ← mul_prod_erase Z _ hz₀, pow_one, smul_eq_mul, hq]
    simp only [s₀]
    ring
  · have h1U : (1 : ℂ) ∈ U := by
      show 1 - δ < (1 : ℂ).re
      rw [Complex.one_re]
      linarith
    intro h
    obtain ⟨z, hz, hz1⟩ := (hzero 1 h1U).mp (by rw [← heqU h1U]; exact h)
    have hz0 : z = 0 := by linear_combination hz1
    exact h0 hk (hz0 ▸ hz)

theorem zeros_A (hRH : _root_.RiemannHypothesis) {d ℓ e k N : ℕ} {δ R₀ : ℝ} {Z : Finset ℂ}
    {α : ℕ → Fin d → ℂ} (h : AHyp d ℓ k N δ R₀ Z α) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (h0 : 1 ≤ k → (0 : ℂ) ∉ Z) {g E : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hE : DifferentiableOn ℂ E {s | 1 - δ < s.re}) (hE0 : ∀ s : ℂ, 1 - δ < s.re → E s ≠ 0)
    (hgs : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ k * FA k Z (Dcoef d ℓ e k Z α) s * E s) :
    (∀ s : ℂ, 1 - δ < s.re → (g s = 0 ↔ ∃ z ∈ Z, s = 1 - z)) ∧
      (∀ z ∈ Z, analyticOrderAt g (1 - z) = 1) ∧ (1 ≤ k → g 1 ≠ 0) := by
  obtain ⟨M, -, hM⟩ := Dparts d ℓ e k N
  obtain ⟨-, hDd, -, -, hDD⟩ := hM Z α h
  refine zeros_near_one hRH hδ0 (by linarith) h.re0 h.re1 h0 hg
    (W := fun s => LSeries (Dcoef d ℓ e k Z α) s * E s) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => by rw [hgs s hs, FA]; ring)
  · have hs' : 1 - δ < s.re := hs
    exact ((hDd s (by linarith)).differentiableWithinAt).mul (hE s hs)
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one (hDD s (by linarith))) (hE0 s hs)

theorem zeros_F (hRH : _root_.RiemannHypothesis) {d ℓ e k N : ℕ} {δ R₀ : ℝ} {Z : Finset ℂ}
    {α : ℕ → Fin d → ℂ} (h : AHyp d ℓ k N δ R₀ Z α) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (h0 : 1 ≤ k → (0 : ℂ) ∉ Z) {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ}
    (H : Positive.LocFam W rad CW) {L : ℝ} {u : ℕ → Fin Positive.JJ → ℝ} {K θ : ℝ}
    (hK : 0 ≤ K) (hθ : δ < θ)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → |Positive.cu L u p| ≤ rad p ∧
      |Positive.cu L u p| ≤ K * (p : ℝ) ^ (-θ) ∧ |Positive.cu L u p| ≤ 1)
    (hL : ∀ p : ℕ, p.Prime → L ≤ p → 4 * max 1 CW * (p : ℝ) ^ (-(1 - δ)) ≤ 1)
    {A : Archimedean} {g : ℂ → ℂ}
    (hC : Continuation (Acoef d ℓ e α * Positive.Bu W L u) A k g) :
    (∀ s : ℂ, 1 - δ < s.re → (g s = 0 ↔ ∃ z ∈ Z, s = 1 - z)) ∧
      (∀ z ∈ Z, analyticOrderAt g (1 - z) = 1) ∧ (1 ≤ k → g 1 ≠ 0) := by
  obtain ⟨hE, hEd, hE0⟩ := Bu_props H hK (σ := 1 - δ) (by linarith) hc hL
  refine zeros_A (e := e) hRH h hδ0 hδ h0 hC.entire (E := LSeries (Positive.Bu W L u))
    (fun s hs => (hEd s hs).differentiableWithinAt) (fun s hs => hE0 s hs.le) fun s hs => ?_
  have hs1 : s - 1 ≠ 0 := fun h1 => by
    have := congrArg Complex.re h1
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hA : LSeriesSummable (Acoef d ℓ e α) s :=
    summable_of_maj (fun p _ => maj_Aloc (ℓ := ℓ) (e := e) h.unit p) hs
  have e1 := ArithmeticFunction.LSeries_mul' (f := Acoef d ℓ e α) (g := Positive.Bu W L u) hA
    (hE s (by linarith))
  have e2 := (hC.series s hs).LSeries_eq
  rw [e1, LSeries_Acoef h.unit h.re0 h.card hs, eq_div_iff (pow_ne_zero _ hs1)] at e2
  linear_combination -e2

end Selberg.NearOne
