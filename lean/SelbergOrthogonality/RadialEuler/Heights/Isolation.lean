module

public import SelbergOrthogonality.RadialEuler.Heights.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Selberg.RadialEuler

theorem unif_close_le {a L δ : ℝ} (hL : 0 < L) (x : ℝ) :
    unifMeas a L {y | |x - y| < δ} ≤ ENNReal.ofReal (2 * δ / L) := by
  have hsub : {y : ℝ | |x - y| < δ} ⊆ Set.Ioo (x - δ) (x + δ) := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rw [abs_lt] at hy
    exact ⟨by linarith, by linarith⟩
  calc unifMeas a L {y | |x - y| < δ} ≤ ENNReal.ofReal L⁻¹ * volume {y : ℝ | |x - y| < δ} :=
        unifMeas_le hL _
    _ ≤ ENNReal.ofReal L⁻¹ * volume (Set.Ioo (x - δ) (x + δ)) := by gcongr
    _ = ENNReal.ofReal (2 * δ / L) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

theorem pair_close {a L δ : ℝ} (hL : 0 < L) {U : ℕ} {u u' : Fin U} (huu : u ≠ u') :
    (Measure.pi fun _ : Fin U => unifMeas a L) {ω | |ω u - ω u'| < δ} ≤
      ENNReal.ofReal (2 * δ / L) := by
  have := unifMeas_isProb (a := a) hL
  set μ := unifMeas a L
  set ν := Measure.pi fun _ : Fin U => μ
  have hind : iIndepFun (fun i (ω : Fin U → ℝ) => ω i) ν :=
    iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)
  have h2 : IndepFun (fun ω : Fin U → ℝ => ω u) (fun ω => ω u') ν := hind.indepFun huu
  have hmap : ν.map (fun ω => (ω u, ω u')) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply u).aemeasurable
      (measurable_pi_apply u').aemeasurable).mp h2]
    have e1 : ν.map (fun ω : Fin U → ℝ => ω u) = μ := (measurePreserving_eval _ u).map_eq
    have e2 : ν.map (fun ω : Fin U → ℝ => ω u') = μ := (measurePreserving_eval _ u').map_eq
    rw [e1, e2]
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| < δ} :=
    measurableSet_lt (by fun_prop) measurable_const
  calc ν {ω | |ω u - ω u'| < δ} = ν.map (fun ω => (ω u, ω u')) {p | |p.1 - p.2| < δ} := by
        rw [Measure.map_apply (by fun_prop) hS]; rfl
    _ = (μ.prod μ) {p | |p.1 - p.2| < δ} := by rw [hmap]
    _ = ∫⁻ x, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2| < δ}) ∂μ := Measure.prod_apply hS
    _ ≤ ∫⁻ _, ENNReal.ofReal (2 * δ / L) ∂μ := lintegral_mono fun x => unif_close_le hL x
    _ = ENNReal.ofReal (2 * δ / L) := by simp

theorem isolation_block {a L δ ε : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε : 0 < ε) (U : ℕ) :
    (Measure.pi fun _ : Fin U => unifMeas a L).real
      {ω | ε * U < ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < δ).card : ℝ)} ≤
      2 * U * δ / (L * ε) := by
  have := unifMeas_isProb (a := a) hL
  set ν := Measure.pi fun _ : Fin U => unifMeas a L
  rcases Nat.eq_zero_or_pos U with hU | hU
  · subst hU
    have : {ω : Fin 0 → ℝ | ε * (0 : ℕ) < ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧
        |ω u - ω u'| < δ).card : ℝ)} = ∅ := by
      ext ω; simp
    rw [this]; simp
  set f : (Fin U → ℝ) → ENNReal := fun ω => ∑ u, ∑ u' ∈ Finset.univ.erase u,
    Set.indicator {ω : Fin U → ℝ | |ω u - ω u'| < δ} 1 ω with hf
  have hmeas : ∀ u u' : Fin U, MeasurableSet {ω : Fin U → ℝ | |ω u - ω u'| < δ} := fun u u' =>
    measurableSet_lt (by fun_prop) measurable_const
  have hfm : Measurable f := by
    refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun u' _ => ?_
    exact measurable_one.indicator (hmeas u u')
  have hint : ∫⁻ ω, f ω ∂ν ≤ (U : ENNReal) * U * ENNReal.ofReal (2 * δ / L) := by
    rw [hf, lintegral_finsetSum _ fun u _ =>
      Finset.measurable_sum _ fun u' _ => measurable_one.indicator (hmeas u u')]
    calc ∑ u, ∫⁻ ω, ∑ u' ∈ Finset.univ.erase u,
          Set.indicator {ω : Fin U → ℝ | |ω u - ω u'| < δ} 1 ω ∂ν
        ≤ ∑ _u : Fin U, (U : ENNReal) * ENNReal.ofReal (2 * δ / L) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [lintegral_finsetSum _ fun u' _ => measurable_one.indicator (hmeas u u')]
          calc ∑ u' ∈ Finset.univ.erase u,
                ∫⁻ ω, Set.indicator {ω : Fin U → ℝ | |ω u - ω u'| < δ} 1 ω ∂ν
              ≤ ∑ _u' ∈ Finset.univ.erase u, ENNReal.ofReal (2 * δ / L) := by
                refine Finset.sum_le_sum fun u' hu' => ?_
                rw [lintegral_indicator_one (hmeas u u')]
                exact pair_close hL (Finset.ne_of_mem_erase hu').symm
            _ ≤ ∑ _u' : Fin U, ENNReal.ofReal (2 * δ / L) :=
                Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
            _ = (U : ENNReal) * ENNReal.ofReal (2 * δ / L) := by simp
      _ = (U : ENNReal) * U * ENNReal.ofReal (2 * δ / L) := by simp [mul_assoc]
  have hεU : (0 : ℝ) < ε * U := by
    have : (0 : ℝ) < U := by exact_mod_cast hU
    positivity
  have hsub : {ω : Fin U → ℝ | ε * U < ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧
      |ω u - ω u'| < δ).card : ℝ)} ⊆ {ω | ENNReal.ofReal (ε * U) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < δ).card : ENNReal) ≤
        f ω := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, hf]
      simp only [Nat.cast_one]
      calc ∑ u ∈ Finset.univ.filter (fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < δ), (1 : ENNReal)
          ≤ ∑ u ∈ Finset.univ.filter (fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < δ),
              ∑ u' ∈ Finset.univ.erase u, Set.indicator {ω : Fin U → ℝ | |ω u - ω u'| < δ} 1 ω := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            obtain ⟨u', hne, hlt⟩ := hu
            calc (1 : ENNReal) = Set.indicator {ω : Fin U → ℝ | |ω u - ω u'| < δ} 1 ω := by
                  rw [Set.indicator_of_mem (by exact hlt)]; rfl
              _ ≤ _ := Finset.single_le_sum (f := fun u' =>
                    Set.indicator {ω : Fin U → ℝ | |ω u - ω u'| < δ} (1 : (Fin U → ℝ) → ENNReal) ω)
                    (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => zero_le)
    calc ENNReal.ofReal (ε * U) ≤ ENNReal.ofReal
          ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < δ).card : ℝ) :=
          ENNReal.ofReal_le_ofReal hω.le
      _ = ((Finset.univ.filter fun u => ∃ u', u' ≠ u ∧ |ω u - ω u'| < δ).card : ENNReal) := by
          simp
      _ ≤ f ω := hcard
  have hmk : ν {ω | ENNReal.ofReal (ε * U) ≤ f ω} ≤
      ENNReal.ofReal (2 * U * δ / (L * ε)) := by
    refine le_trans (meas_ge_le_lintegral_div hfm.aemeasurable
      (by simpa using hεU) ENNReal.ofReal_ne_top) ?_
    refine le_trans (ENNReal.div_le_div_right hint _) ?_
    have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    rw [show (U : ENNReal) = ENNReal.ofReal U by simp, ← ENNReal.ofReal_mul hU0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hεU]
    apply ENNReal.ofReal_le_ofReal
    have : (0 : ℝ) < U := by exact_mod_cast hU
    rw [div_le_div_iff₀ hεU (by positivity)]
    field_simp
    ring_nf
    rfl
  rw [measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  exact le_trans (measure_mono hsub) hmk

end Selberg.RadialEuler
