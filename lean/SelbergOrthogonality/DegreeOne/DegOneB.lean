module

public import SelbergOrthogonality.DegreeOne.Periodic
public import SelbergOrthogonality.DegreeOne.GammaKern
public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.DegreeOne

def Rb (A : Archimedean) (u : ℂ) : ℂ :=
  (A.Q : ℂ) ^ (1 - 2 * u) * ∏ j, (Complex.Gamma (A.weight j * (1 - u) + conj (A.shift j)) *
    (Complex.Gamma (A.weight j * u + A.shift j))⁻¹)

theorem re_pos_left (A : Archimedean) (j : Fin A.r) {u : ℂ} (hu : 0 < u.re) :
    0 < ((A.weight j : ℂ) * u + A.shift j).re := by
  have hw := A.hw j
  have hs := A.hs j
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  nlinarith

theorem re_pos_right (A : Archimedean) (j : Fin A.r) {u : ℂ} (hu : u.re < 1) :
    0 < ((A.weight j : ℂ) * (1 - u) + conj (A.shift j)).re := by
  have hw := A.hw j
  have hs := A.hs j
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, zero_mul, sub_zero, Complex.conj_re]
  nlinarith

theorem not_pole {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem diffAt_Rb (A : Archimedean) {u : ℂ} (hu : u.re < 1) : DifferentiableAt ℂ (Rb A) u := by
  have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  unfold Rb
  refine DifferentiableAt.mul ?_ ?_
  · exact (differentiableAt_const _).sub (differentiableAt_id.const_mul _) |>.const_cpow (Or.inl hQ)
  · have := DifferentiableAt.finsetProd (u := Finset.univ) (x := u)
      (f := fun j (v : ℂ) => Complex.Gamma ((A.weight j : ℂ) * (1 - v) + conj (A.shift j)) *
        (Complex.Gamma ((A.weight j : ℂ) * v + A.shift j))⁻¹) (fun j _ => by
        refine DifferentiableAt.mul ?_ ?_
        · exact (Complex.differentiableAt_Gamma _ (not_pole (re_pos_right A j hu))).comp u
            (by fun_prop)
        · exact (Complex.differentiable_one_div_Gamma _).comp u (by fun_prop))
    convert this using 1
    funext v
    simp [Finset.prod_apply]

theorem factor_ne_zero (A : Archimedean) {u : ℂ} (hu : 0 < u.re) : A.factor u ≠ 0 := by
  unfold Archimedean.factor
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ =>
    Complex.Gamma_ne_zero_of_re_pos (re_pos_left A j hu))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr A.hQ.ne')]
  exact Complex.exp_ne_zero _

theorem conj_cpow_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    conj ((x : ℂ) ^ s) = (x : ℂ) ^ conj s := by
  have h : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ h, Complex.conj_ofReal]

theorem Rb_mul_factor (A : Archimedean) {u : ℂ} (hu : 0 < u.re) :
    Rb A u * A.factor u = conj (A.factor (1 - conj u)) := by
  have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  unfold Rb Archimedean.factor
  rw [map_mul, conj_cpow_pos A.hQ, map_prod, mul_mul_mul_comm, ← Complex.cpow_add _ _ hQ,
    ← Finset.prod_mul_distrib]
  congr 1
  · congr 1
    simp only [map_sub, map_one, Complex.conj_conj]
    ring
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_assoc, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (re_pos_left A j hu)), mul_one,
      ← Complex.Gamma_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, map_sub, map_one, Complex.conj_conj]

def Lreg (m : ℕ) (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1) ^ m

theorem Kern.mono {W : ℝ → ℂ} {K : ℂ} {β t₀ C : ℝ} (h : Kern W K β t₀ C) {t₁ : ℝ} (ht : t₀ ≤ t₁) :
    Kern W K β t₁ C :=
  ⟨h.cont.mono (Ici_subset_Ici.mpr ht), h.one_le.trans ht, h.C_pos,
    fun t htt => h.main t (ht.trans htt)⟩

theorem sub_one_ne {s : ℂ} (hs : s.im ≠ 0) : s - 1 ≠ 0 := by
  intro h
  apply hs
  have := congrArg Complex.im h
  simpa using this

theorem Lreg_diffAt {g : ℂ → ℂ} (hg : Differentiable ℂ g) (m : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    DifferentiableAt ℂ (Lreg m g) s :=
  (hg s).div ((differentiableAt_id.sub_const 1).pow m) (pow_ne_zero _ (sub_one_ne hs))

theorem fe_upper {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g)
    {u : ℂ} (hu : u.re < 1) (hi : 0 < u.im) :
    Lreg m g u = A.root * Rb A u * conj (Lreg m g (1 - conj u)) := by
  set V : Set ℂ := {u | u.re < 1} ∩ {u | 0 < u.im} with hV
  have hVo : IsOpen V := (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hf : AnalyticOnNhd ℂ (Lreg m g) V := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hVo
    exact (Lreg_diffAt h.entire m hz.2.ne').differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun u => A.root * Rb A u * conj (Lreg m g (1 - conj u))) V := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hVo
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((diffAt_Rb A hz.1).const_mul _).mul ?_
    have hd : DifferentiableAt ℂ (fun w => Lreg m g (1 - w)) (conj z) := by
      have : (1 - conj z).im ≠ 0 := by simpa using hz.2.ne'
      exact (Lreg_diffAt h.entire m this).comp _ (by fun_prop)
    have := hd.conj_conj
    simpa [Function.comp_def] using this
  have hconn : IsPreconnected V :=
    ((convex_halfSpace_re_lt 1).inter (convex_halfSpace_im_gt 0)).isPreconnected
  set u₀ : ℂ := ((1 / 2 : ℝ) : ℂ) + I
  have hmem : u₀ ∈ V := by simp [hV, u₀]; norm_num
  have hev : Lreg m g =ᶠ[𝓝 u₀] fun u => A.root * Rb A u * conj (Lreg m g (1 - conj u)) := by
    have hS : IsOpen {u : ℂ | 0 < u.re ∧ u.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hS.mem_nhds (by simp [u₀]; norm_num : u₀ ∈ {u : ℂ | 0 < u.re ∧ u.re < 1})]
      with u hu
    have he := h.equation u hu.1 hu.2
    have hc : conj (A.factor (1 - conj u) * (g (1 - conj u) / ((1 - conj u) - 1) ^ m)) =
        conj (A.factor (1 - conj u)) * conj (Lreg m g (1 - conj u)) := by
      rw [map_mul]
      rfl
    rw [hc, ← Rb_mul_factor A hu.1] at he
    have hne := factor_ne_zero A hu.1
    apply mul_left_cancel₀ hne
    change A.factor u * (g u / (u - 1) ^ m) = _
    rw [he]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hmem hev ⟨hu, hi⟩

theorem shift_real {A : Archimedean} (hreal : ∀ j, (A.shift j).im = 0) (j : Fin A.r) :
    A.shift j = (((A.shift j).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [hreal j])

theorem cpow_line (Q : ℝ) (hQ : 0 < Q) (δ t : ℝ) :
    (Q : ℂ) ^ (1 - 2 * line (-δ) t) =
      (Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ) * cexp (((-2 * Real.log Q : ℝ) : ℂ) * t * I) := by
  have hQ0 : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  rw [Complex.cpow_def_of_ne_zero hQ0, Complex.cpow_def_of_ne_zero hQ0, ← Complex.exp_add,
    ← Complex.ofReal_log hQ.le]
  congr 1
  simp only [line]
  push_cast
  ring

theorem Wb_eq (A : Archimedean) (hreal : ∀ j, (A.shift j).im = 0) (δ t : ℝ) :
    A.root * Rb A (line (-δ) t) * Complex.Gamma (line (-δ) t) =
      (A.root * (A.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ)) *
        cexp (((-2 * Real.log A.Q : ℝ) : ℂ) * t * I) *
        (∏ k : Fin (A.r + 1), Complex.Gamma
          (((Fin.cons (-δ) (fun j => (A.shift j).re - A.weight j * δ) : Fin (A.r + 1) → ℝ) k : ℂ) +
            ((Fin.cons 1 A.weight : Fin (A.r + 1) → ℝ) k : ℂ) * t * I) ^
          ((Fin.cons 1 (fun _ => -1) : Fin (A.r + 1) → ℤ) k)) *
        ∏ l : Fin A.r, (starRingEnd ℂ) (Complex.Gamma
          (((A.weight l * (1 + δ) + (A.shift l).re : ℝ) : ℂ) + (A.weight l : ℂ) * t * I)) ^
          ((fun _ => (1 : ℤ)) l) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zpow_one, zpow_neg]
  unfold Rb
  rw [cpow_line A.Q A.hQ δ t]
  have hprod : ∏ j, (Complex.Gamma (A.weight j * (1 - line (-δ) t) + conj (A.shift j)) *
      (Complex.Gamma (A.weight j * line (-δ) t + A.shift j))⁻¹) =
      (∏ j : Fin A.r, (Complex.Gamma (((A.shift j).re - A.weight j * δ : ℝ) +
        (A.weight j : ℂ) * t * I))⁻¹) *
      ∏ j : Fin A.r, (starRingEnd ℂ) (Complex.Gamma
        (((A.weight j * (1 + δ) + (A.shift j).re : ℝ) : ℂ) + (A.weight j : ℂ) * t * I)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_comm, ← Complex.Gamma_conj, shift_real hreal j, Complex.ofReal_re]
    congr 2
    · simp only [line]
      push_cast
      ring_nf
    · simp only [line, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
  rw [hprod]
  have hl : (((-δ : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * t * I) = line (-δ) t := by
    simp only [line]
    push_cast
    ring
  rw [hl]
  ring

theorem periodic_of_degree_one {b : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (hb1 : b 1 = 1) (h : Continuation b A m g) (hdeg : A.degree = 1)
    (hreal : ∀ j, (A.shift j).im = 0) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ n : ℕ, 1 ≤ n → b (n + Q) = b n := by
  set δ : ℝ := 1 with hδ
  have hsum : ∑ j, A.weight j = 1 / 2 := by
    unfold Archimedean.degree at hdeg
    linarith
  have hQ0 : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  have hroot : A.root ≠ 0 := by
    intro h0
    have := A.hr
    rw [h0, norm_zero] at this
    norm_num at this
  have hκ : A.root * (A.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ) ≠ 0 :=
    mul_ne_zero hroot (by
      rw [Complex.cpow_def_of_ne_zero hQ0]
      exact Complex.exp_ne_zero _)
  have hWc : ContinuousOn (fun t : ℝ => A.root * Rb A (line (-δ) t) * Complex.Gamma (line (-δ) t))
      (Ici 1) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
    · exact ((diffAt_Rb A (by simp [hδ])).continuousAt).comp (continuous_line _).continuousAt
    · refine ((Complex.differentiableAt_Gamma _ fun k hk => ?_).continuousAt).comp
        (continuous_line _).continuousAt
      have := congrArg Complex.im hk
      simp at this
      linarith
  obtain ⟨K, β, t₀, C, hK, hker⟩ := kern_of_gammas
    (A.root * (A.Q : ℂ) ^ (((1 + 2 * δ : ℝ)) : ℂ)) hκ (-2 * Real.log A.Q)
    (Fin.cons (-δ) (fun j => (A.shift j).re - A.weight j * δ) : Fin (A.r + 1) → ℝ)
    (Fin.cons 1 A.weight : Fin (A.r + 1) → ℝ)
    (Fin.cons 1 (fun _ => -1) : Fin (A.r + 1) → ℤ)
    (fun k => Fin.cases (by simp) (fun j => by simpa using A.hw j) k)
    (fun l => A.weight l * (1 + δ) + (A.shift l).re) A.weight (fun _ => 1) A.hw
    (by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast
      simp only [neg_one_mul, one_mul, Finset.sum_neg_distrib]
      linarith)
    (by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast
      simp only [neg_one_mul, one_mul, Finset.sum_neg_distrib]
      ring)
    (by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast
      have key : ∑ j, -1 * ((A.shift j).re - A.weight j * δ - 1 / 2) +
          ∑ j, 1 * (A.weight j * (1 + δ) + (A.shift j).re - 1 / 2) =
          (1 + 2 * δ) * ∑ j, A.weight j := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum] at key
      linarith)
    (W := fun t : ℝ => A.root * Rb A (line (-δ) t) * Complex.Gamma (line (-δ) t)) (t₁ := 1)
    (fun t _ => Wb_eq A hreal δ t) hWc
  obtain ⟨C', hC', k, hk⟩ := h.regularized_polynomial_on_strip hb1 (-δ) (1 + δ)
  set T := max t₀ 1 with hT
  have hT1 : (1 : ℝ) ≤ T := le_max_right _ _
  refine periodic_of_FE (F := Lreg m g) (Ψ := fun t => A.root * Rb A (line (-δ) t))
    (δ := δ) (t₀ := T) (K := K) (β := β) (C := C)
    { δ_pos := by norm_num [hδ]
      one := hb1
      summ := (h.series (((1 + δ : ℝ)) : ℂ) (by simp [hδ])).LSeriesSummable
      ser := fun t => h.series (line (1 + δ) t) (by simp [hδ])
      hol := fun z hz => by
        rw [mem_reProdIm] at hz
        have : z.im ≠ 0 := by have := hz.2; simp only [mem_Ici] at this; linarith
        exact (Lreg_diffAt h.entire m this).differentiableWithinAt
      grow := ⟨C' * 2 ^ k, k, fun s hs1 hs2 hs3 => by
        have him : 1 ≤ s.im := hT1.trans hs3
        have hn : 1 ≤ ‖s - 1‖ := by
          refine him.trans ((le_abs_self _).trans ?_)
          have := Complex.abs_im_le_norm (s - 1)
          simpa using this
        have hg := hk s hs1 hs2
        rw [abs_of_pos (by linarith)] at hg
        unfold Lreg
        rw [norm_div, norm_pow]
        have hp : 1 ≤ ‖s - 1‖ ^ m := one_le_pow₀ hn
        calc ‖g s‖ / ‖s - 1‖ ^ m ≤ ‖g s‖ := div_le_self (norm_nonneg _) hp
          _ ≤ C' * (1 + s.im) ^ k := hg
          _ ≤ C' * (2 * s.im) ^ k := by gcongr; linarith
          _ = C' * 2 ^ k * s.im ^ k := by rw [mul_pow]; ring⟩
      fe := fun t ht => by
        have := fe_upper h (u := line (-δ) t) (by simp [hδ]) (by simp; linarith)
        rw [line_reflect] at this
        exact this
      kern := hker.mono (le_max_left _ _)
      K_ne := hK }

end Selberg.DegreeOne
