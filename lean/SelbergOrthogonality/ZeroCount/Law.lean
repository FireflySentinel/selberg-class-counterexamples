module

public import SelbergDefinitions.ZeroCount.Law
public import SelbergOrthogonality.ZeroCount.Upper
public import SelbergDefinitions.Statement.Main
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

noncomputable section

open Complex Filter Topology Set Asymptotics Complex.Hadamard
open scoped ComplexConjugate

namespace Selberg.ZeroCount

theorem order_one_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    analyticOrderAt f z = 1 ↔ f z = 0 ∧ deriv f z ≠ 0 := by
  constructor
  · intro h
    have hz : f z = 0 := by
      apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
      rw [analyticOrderNatAt, h]; simp
    refine ⟨hz, fun hd => ?_⟩
    have h1 := (hf.analyticAt z).analyticOrderAt_deriv_add_one
    have hsub : (fun w => f w - f z) = f := by funext w; rw [hz, sub_zero]
    rw [hsub, h] at h1
    have h0 : analyticOrderAt (deriv f) z = 0 := by
      generalize analyticOrderAt (deriv f) z = x at h1
      induction x using ENat.recTopCoe with
      | top => simp at h1
      | coe n =>
        norm_cast at h1 ⊢
        omega
    rw [analyticOrderAt_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact h0 (hf.analyticAt z).deriv
    · exact h0 hd
  · rintro ⟨hz, hd⟩
    have := (hf.analyticAt z).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
    have hsub : (fun w => f w - f z) = f := by funext w; rw [hz, sub_zero]
    rwa [hsub] at this

theorem refl_simple {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ)
    (hrefl : ∀ s, Λ (1 - conj s) = conj (Λ s)) {ρ : ℂ} (h : analyticOrderAt Λ ρ = 1) :
    analyticOrderAt Λ (1 - conj ρ) = 1 := by
  rw [order_one_iff hΛ] at h ⊢
  obtain ⟨hz, hd⟩ := h
  refine ⟨by rw [hrefl, hz, map_zero], ?_⟩
  have hf : HasDerivAt (fun z => Λ (1 - z)) (deriv Λ ρ * (-1)) (1 - ρ) := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1) (1 - ρ) := by
      simpa using (hasDerivAt_id (1 - ρ)).const_sub (1 : ℂ)
    have h2 : HasDerivAt Λ (deriv Λ ρ) (1 - (1 - ρ)) := by
      rw [sub_sub_cancel]; exact (hΛ ρ).hasDerivAt
    exact h2.comp (1 - ρ) h1
  have h2 := hf.conj_conj
  have heq : (conj ∘ (fun z => Λ (1 - z)) ∘ conj) = Λ := by
    funext w
    simp only [Function.comp_apply]
    have := hrefl (1 - conj w)
    rw [map_sub, map_one, conj_conj, sub_sub_cancel] at this
    exact this.symm
  rw [heq, map_sub, map_one] at h2
  rw [h2.deriv, map_mul, map_neg, map_one, mul_neg_one, neg_ne_zero]
  exact (map_ne_zero _).mpr hd

theorem zeros_finite {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0) (B : ℝ) :
    {ρ : ℂ | Λ ρ = 0 ∧ ‖ρ‖ ≤ B}.Finite := by
  have hfin := divisorZeroIndex₀_norm_le_finite (f := Λ) B (subset_univ _)
  refine ((hfin.image divisorZeroIndex₀_val).insert 0).subset ?_
  rintro ρ ⟨hρ, hB⟩
  by_cases h0 : ρ = 0
  · exact Or.inl h0
  · right
    have hcard := divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hΛ h0
    have hpos : 0 < (divisorZeroIndex₀_fiberFinset (f := Λ) ρ).card := by
      rw [hcard]; exact Nat.pos_of_ne_zero (order_ne_zero_of_zero hΛ hnot hρ)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hpv : divisorZeroIndex₀_val p = ρ := (mem_divisorZeroIndex₀_fiberFinset Λ ρ p).mp hp
    refine ⟨p, ?_, hpv⟩
    show ‖divisorZeroIndex₀_val p‖ ≤ B
    rw [hpv]; exact hB

theorem finsum_simple_eq_ncard {Λ : ℂ → ℂ} {S : Set ℂ} (hS : S.Finite)
    (h1 : ∀ ρ ∈ S, analyticOrderAt Λ ρ = 1) :
    ∑ᶠ ρ ∈ S, (analyticOrderNatAt Λ ρ : ℝ) = (S.ncard : ℝ) := by
  rw [finsum_mem_congr rfl (g := fun _ => (1 : ℝ)) (fun ρ hρ => by
    rw [analyticOrderNatAt, h1 ρ hρ]; simp), finsum_mem_eq_finite_toFinset_sum _ hS,
    Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card S hS]

theorem finsum_mem_nonneg' {S : Set ℂ} {f : ℂ → ℝ} (hf : ∀ ρ, 0 ≤ f ρ) :
    0 ≤ ∑ᶠ ρ ∈ S, f ρ :=
  finsum_nonneg fun ρ => finsum_nonneg fun _ => hf ρ

theorem bad_add_le {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1) {d e T : ℝ} (hT : 0 < T)
    (hde : e < 1 / 2 - 1 / d) :
    badZeroCount d Λ e T + ((simpleNear Λ (1 - 1 / d) e T).ncard +
      (simpleNear Λ (1 / d) e T).ncard : ℝ) ≤
    ∑ᶠ (ρ : ℂ) (_ : Λ ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T), (analyticOrderNatAt Λ ρ : ℝ) := by
  set Z := {ρ : ℂ | Λ ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T} with hZdef
  have hZ : Z.Finite := by
    refine (zeros_finite hΛ hnot (1 + 2 * T)).subset ?_
    rintro ρ ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    obtain ⟨h4, h5⟩ := hzr ρ h1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h4, abs_of_nonneg (by linarith)]
    linarith
  set good : ℂ → Prop := fun ρ => analyticOrderAt Λ ρ = 1 ∧
    min |ρ.re - 1 / d| |ρ.re - (1 - 1 / d)| ≤ e with hgood
  set Bad := {ρ : ℂ | ρ ∈ Z ∧ ¬ good ρ} with hBad
  set Good := {ρ : ℂ | ρ ∈ Z ∧ good ρ} with hGood
  set S1 := simpleNear Λ (1 - 1 / d) e T with hS1
  set S2 := simpleNear Λ (1 / d) e T with hS2
  set f : ℂ → ℝ := fun ρ => (analyticOrderNatAt Λ ρ : ℝ) with hf
  have hf0 : ∀ ρ, 0 ≤ f ρ := fun ρ => Nat.cast_nonneg _
  have hGoodF : Good.Finite := hZ.subset fun ρ h => h.1
  have hBadF : Bad.Finite := hZ.subset fun ρ h => h.1
  have hS1sub : S1 ⊆ Good := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h4, h5⟩, h2, (min_le_right _ _).trans h3⟩
  have hS2sub : S2 ⊆ Good := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h4, h5⟩, h2, (min_le_left _ _).trans h3⟩
  have hS1F : S1.Finite := hGoodF.subset hS1sub
  have hS2F : S2.Finite := hGoodF.subset hS2sub
  have hdisj12 : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, _, h3, _, _⟩ ⟨_, _, h3', _, _⟩
    have a := (abs_le.mp h3).1
    have b := (abs_le.mp h3').2
    linarith
  have hdisjBG : Disjoint Bad Good := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, h⟩ ⟨_, h'⟩
    exact h h'
  have hZeq : Z = Bad ∪ Good := by
    ext ρ
    simp only [hBad, hGood, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hGeq : Good = (S1 ∪ S2) ∪ (Good \ (S1 ∪ S2)) :=
    (Set.union_sdiff_cancel (Set.union_subset hS1sub hS2sub)).symm
  have htot : ∑ᶠ (ρ : ℂ) (_ : Λ ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T), f ρ = ∑ᶠ ρ ∈ Z, f ρ := rfl
  have hbad : badZeroCount d Λ e T = ∑ᶠ ρ ∈ Bad, f ρ := by
    unfold badZeroCount
    congr 1
    funext ρ
    rw [show (Λ ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧
        ¬(analyticOrderAt Λ ρ = 1 ∧ min |ρ.re - 1 / d| |ρ.re - (1 - 1 / d)| ≤ e)) =
        (ρ ∈ Bad) from propext (by simp only [hBad, hZdef, hgood, Set.mem_ofPred_eq, and_assoc])]
  have hsum1 : ∑ᶠ ρ ∈ S1, f ρ = (S1.ncard : ℝ) :=
    finsum_simple_eq_ncard hS1F fun ρ h => h.2.1
  have hsum2 : ∑ᶠ ρ ∈ S2, f ρ = (S2.ncard : ℝ) :=
    finsum_simple_eq_ncard hS2F fun ρ h => h.2.1
  rw [htot, hbad, hZeq, finsum_mem_union hdisjBG hBadF hGoodF, hGeq,
    finsum_mem_union Set.disjoint_sdiff_right (hS1F.union hS2F) hGoodF.sdiff,
    finsum_mem_union hdisj12 hS1F hS2F, hsum1, hsum2]
  have := finsum_mem_nonneg' (S := Good \ (S1 ∪ S2)) hf0
  linarith

theorem refl_ncard_le {Λ : ℂ → ℂ} (hΛ : Differentiable ℂ Λ) (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hrefl : ∀ s, Λ (1 - conj s) = conj (Λ s)) (d e T : ℝ) (hT : 0 < T) :
    (simpleNear Λ (1 - 1 / d) e T).ncard ≤ (simpleNear Λ (1 / d) e T).ncard := by
  have hfin : (simpleNear Λ (1 / d) e T).Finite := by
    refine (zeros_finite hΛ hnot (1 + 2 * T)).subset ?_
    rintro ρ ⟨h1, _, _, h4, h5⟩
    refine ⟨h1, ?_⟩
    obtain ⟨h6, h7⟩ := hzr ρ h1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg h6, abs_of_nonneg (by linarith)]
    linarith
  have hinj : Set.InjOn (fun ρ : ℂ => 1 - conj ρ) (simpleNear Λ (1 - 1 / d) e T) := by
    intro x _ y _ hxy
    have := congrArg (fun z => conj (1 - z)) hxy
    simpa using this
  rw [← hinj.ncard_image]
  refine Set.ncard_le_ncard ?_ hfin
  rintro _ ⟨ρ, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  refine ⟨by rw [hrefl, h1, map_zero], refl_simple hΛ hrefl h2, ?_, ?_, ?_⟩
  · simp only [sub_re, one_re, conj_re]
    rw [show 1 - ρ.re - 1 / d = -(ρ.re - (1 - 1 / d)) by ring, abs_neg]
    exact h3
  · simpa using h4
  · simpa using h5

theorem diag {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {e₀ : ℝ} (he₀ : 0 < e₀)
    (hF : ∀ ε > 0, ∀ e, 0 < e → e < e₀ → ∀ᶠ T in atTop, |F e T| ≤ ε * g T)
    (hg : ∀ᶠ T in atTop, 0 ≤ g T) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ (fun T => F (e T) T) =o[atTop] g := by
  classical
  have hseq : ∀ n : ℕ, ∃ N : ℝ, ∀ T ≥ N,
      |F (e₀ / (n + 2)) T| ≤ 1 / (n + 1) * g T ∧ 0 ≤ g T := by
    intro n
    have hpos : 0 < e₀ / (n + 2) := by positivity
    have hlt : e₀ / (n + 2) < e₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    exact eventually_atTop.mp
      ((hF (1 / (n + 1)) (by positivity) _ hpos hlt).and hg)
  choose N hN using hseq
  set M : ℕ → ℝ := fun n => (n : ℝ) + ∑ k ∈ Finset.range (n + 1), |N k| with hM
  have hMN : ∀ n k, k ≤ n → N k ≤ M n := by
    intro n k hk
    have h1 : |N k| ≤ ∑ j ∈ Finset.range (n + 1), |N j| :=
      Finset.single_le_sum (f := fun j => |N j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have h2 := le_abs_self (N k)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [hM]
    linarith
  have hMn : ∀ n : ℕ, (n : ℝ) ≤ M n := by
    intro n
    have : 0 ≤ ∑ k ∈ Finset.range (n + 1), |N k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [hM]
    linarith
  set kk : ℝ → ℕ := fun T => Nat.findGreatest (fun n => M n ≤ T) ⌈T⌉₊ with hkk
  have hle : ∀ (n : ℕ) (T : ℝ), M n ≤ T → n ≤ kk T := by
    intro n T hT
    apply Nat.le_findGreatest _ hT
    have := (hMn n).trans hT
    exact Nat.cast_le.mp (this.trans (Nat.le_ceil T))
  have hspec : ∀ T : ℝ, M 0 ≤ T → M (kk T) ≤ T := by
    intro T hT
    exact Nat.findGreatest_spec (P := fun n => M n ≤ T) (Nat.zero_le _) hT
  refine ⟨fun T => e₀ / (kk T + 2), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro c hc
    obtain ⟨n, hn⟩ := exists_nat_gt (e₀ / c)
    refine ⟨M n, fun T hT => ?_⟩
    have hk := hle n T hT
    have hkr : (n : ℝ) ≤ kk T := Nat.cast_le.mpr hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hc] at hn
    nlinarith
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
    rw [eventually_atTop]
    refine ⟨max (M n) (M 0), fun T hT => ?_⟩
    have hT1 : M n ≤ T := (le_max_left _ _).trans hT
    have hT0 : M 0 ≤ T := (le_max_right _ _).trans hT
    have hk := hle n T hT1
    have hNk : N (kk T) ≤ T := (hMN (kk T) (kk T) le_rfl).trans (hspec T hT0)
    obtain ⟨hb, hg0⟩ := hN (kk T) T hNk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0]
    refine hb.trans ?_
    apply mul_le_mul_of_nonneg_right _ hg0
    have hkr : (n : ℝ) ≤ kk T := Nat.cast_le.mpr hk
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hc] at hn
    nlinarith

theorem zero_law {Λ : ℂ → ℂ} {d A K T₀ : ℝ} (hd : 2 < d) (hΛ : Differentiable ℂ Λ)
    (hnot : ∃ z : ℂ, Λ z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖Λ z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hzr : ∀ ρ, Λ ρ = 0 → 0 ≤ ρ.re ∧ ρ.re ≤ 1)
    (hrefl : ∀ s, Λ (1 - conj s) = conj (Λ s)) (hA : 0 ≤ A)
    (hint : ∀ t₁ t₂ : ℝ, T₀ ≤ t₁ → t₁ ≤ t₂ →
      ∫ t in t₁..t₂, (logDeriv Λ (2 + t * I)).re ≤
        A * (t₂ * Real.log t₂ - t₁ * Real.log t₁) + K * (t₂ - t₁) + K)
    (hloc : ∀ ε > 0, ∀ δ > 0, ∀ᶠ T : ℝ in atTop,
      (1 - ε) * (A / (2 * Real.pi)) * (T * Real.log T) ≤
        ((simpleNear Λ (1 - 1 / d) δ T).ncard : ℝ)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (fun T => badZeroCount d Λ (e T) T) =o[atTop] fun T => T * Real.log T := by
  have hd0 : 0 < d := by linarith
  have he₀ : 0 < 1 / 2 - 1 / d := by
    rw [sub_pos, div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  have hg : ∀ᶠ T : ℝ in atTop, 0 ≤ T * Real.log T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact mul_nonneg (by linarith) (Real.log_nonneg hT)
  refine diag he₀ (fun ε hε e he he' => ?_) hg
  have hπ := Real.pi_pos
  set ε' := min (1 / 2) (Real.pi * ε / (2 * (A + 1))) with hε'
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'A : ε' * (A / Real.pi) ≤ ε / 2 := by
    have h1 : ε' ≤ Real.pi * ε / (2 * (A + 1)) := min_le_right _ _
    have h2 : ε' * (A / Real.pi) ≤ Real.pi * ε / (2 * (A + 1)) * (A / Real.pi) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : Real.pi * ε / (2 * (A + 1)) * (A / Real.pi) = ε / 2 * (A / (A + 1)) := by
      field_simp
    have h4 : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h5 : ε / 2 * (A / (A + 1)) ≤ ε / 2 := mul_le_of_le_one_right (by positivity) h4
    linarith
  filter_upwards [total_count_upper hΛ hnot hgrowth hzr hA hint (ε / 2) (by positivity),
    hloc ε' hε'0 e he, eventually_gt_atTop 0, hg] with T htot hl hT hTL
  have hb := bad_add_le hΛ hnot hzr hT he'
  have hr : ((simpleNear Λ (1 - 1 / d) e T).ncard : ℝ) ≤ (simpleNear Λ (1 / d) e T).ncard :=
    Nat.cast_le.mpr (refl_ncard_le hΛ hnot hzr hrefl d e T hT)
  have hbad0 : 0 ≤ badZeroCount d Λ e T :=
    finsum_nonneg fun ρ => finsum_nonneg fun _ => Nat.cast_nonneg _
  rw [abs_of_nonneg hbad0]
  have e1 : (A / Real.pi + ε / 2) * (T * Real.log T) -
      2 * ((1 - ε') * (A / (2 * Real.pi)) * (T * Real.log T)) =
      (ε / 2 + ε' * (A / Real.pi)) * (T * Real.log T) := by
    field_simp; ring
  have e2 : (ε / 2 + ε' * (A / Real.pi)) * (T * Real.log T) ≤ ε * (T * Real.log T) :=
    mul_le_mul_of_nonneg_right (by linarith) hTL
  linarith

end Selberg.ZeroCount
