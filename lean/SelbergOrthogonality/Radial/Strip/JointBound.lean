module

public import SelbergDefinitions.Radial.Strip.JointBound
public import SelbergOrthogonality.Radial.Strip.Joint
public import SelbergOrthogonality.Radial.GridLemma

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Selberg.Radial

theorem cell_tv {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a) (hab : c.a ≤ c.b)
    {g : ℝ → ℝ} (hgm : Measurable g) {e : ℕ → ℝ} {B M : ℝ}
    (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) (hBM : ω₀ d Q * B ≤ M) (he : ∀ n, |e n| ≤ M) :
    IntegrableOn (ndens d Q g) (Ioc c.a c.b) ∧
      (∫ y in Ioc c.a c.b, |ndens d Q g y|) + ∑ n ∈ atoms c, |e n| ≤
        M * (2 * (c.b - c.a) + 1) := by
  have hB' : ∀ y ∈ Ioc c.a c.b, |g (rad d Q y)| ≤ B := fun y hy => hB y (lt_of_le_of_lt ha hy.1)
  have hn := ndens_int hd hQ hgm hB'
  refine ⟨hn, ?_⟩
  have h1 : ∫ y in Ioc c.a c.b, |ndens d Q g y| ≤ M * (c.b - c.a) := by
    calc ∫ y in Ioc c.a c.b, |ndens d Q g y| ≤ ∫ y in Ioc c.a c.b, M :=
          setIntegral_mono_on hn.abs (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
            fun y hy => (ndens_abs_le hd hQ (hB' y hy)).trans hBM
      _ = M * (c.b - c.a) := by
          rw [setIntegral_const, volume_real_Ioc_of_le hab, smul_eq_mul]; ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  have h2 : ∑ n ∈ atoms c, |e n| ≤ M * (c.b - c.a + 1) := by
    calc ∑ n ∈ atoms c, |e n| ≤ (atoms c).card • M := Finset.sum_le_card_nsmul _ _ _ fun n _ => he n
      _ = (atoms c).card * M := nsmul_eq_mul _ _
      _ ≤ (c.b - c.a + 1) * M := mul_le_mul_of_nonneg_right (atoms_card_le ha hab) hM0
      _ = M * (c.b - c.a + 1) := by ring
  linarith

theorem abs_Dcell_le' {d Q : ℝ} {k : ℕ} (hd : 0 < d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) {g : ℝ → ℝ} (hgm : Measurable g) {e : ℕ → ℝ} {B M : ℝ}
    (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) (hBM : ω₀ d Q * B ≤ M) (he : ∀ n, |e n| ≤ M)
    {p : ℕ} {W : ℝ} (hW : ∀ y ∈ Icc c.a c.b, |c.wt d Q k p (rad d Q y)| ≤ W) :
    |Dcell d Q k c g e p| ≤ W * (M * (2 * (c.b - c.a) + 1)) := by
  obtain ⟨hn, htv⟩ := cell_tv hd hQ ha hab hgm hB hBM he
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW c.a ⟨le_rfl, hab⟩)
  rw [Dcell_cov hd hQ ha (ha.trans hab)]
  have h1 : |∫ y in Ioc c.a c.b, ndens d Q g y * c.wt d Q k p (rad d Q y)| ≤
      ∫ y in Ioc c.a c.b, |ndens d Q g y| * W := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hn.abs.mul_const W)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hW y (Ioc_subset_Icc_self hy)) (abs_nonneg _)
  have h2 : |∑ n ∈ atoms c, c.wt d Q k p (rad d Q n) * e n| ≤ ∑ n ∈ atoms c, |e n| * W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := (mem_atoms ha (ha.trans hab)).mp hn
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hW n ⟨hn'.1.le, hn'.2⟩) (abs_nonneg _)
  rw [integral_mul_const, ← Finset.sum_mul] at *
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = W * ((∫ y in Ioc c.a c.b, |ndens d Q g y|) + ∑ n ∈ atoms c, |e n|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htv hW0

theorem abs_atomC_le {d Q : ℝ} {k : ℕ} (hd : 0 < d) (hQ : 0 < Q) {c : Cell} (ha : 0 ≤ c.a)
    (hab : c.a ≤ c.b) {g : ℝ → ℝ} (hgm : Measurable g) {e : ℕ → ℝ} {B M : ℝ}
    (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) (hBM : ω₀ d Q * B ≤ M) (he : ∀ n, |e n| ≤ M)
    {W : ℝ} (hW : ∀ p ∈ c.S, ∀ y ∈ Icc c.a c.b, |c.wt d Q k p (rad d Q y)| ≤ W) (hW0 : 0 ≤ W)
    (n : ℕ) : |atomC d Q k c g e n| ≤ M + W * (M * (2 * (c.b - c.a) + 1)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  unfold atomC
  refine (abs_sub _ _).trans (add_le_add (he n) ?_)
  split_ifs with hn
  · exact abs_Dcell_le' hd hQ ha hab hgm hB hBM he (hW n hn)
  · rw [abs_zero]
    have : 0 ≤ c.b - c.a := by linarith
    positivity

theorem sum_rpow_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hs : 0 < 1 - σ := by linarith
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.cast_zero, zero_rpow hs.ne']
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hr : -1 < -σ := by linarith
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have hint := integral_rpow (a := (N : ℝ)) (b := (N : ℝ) + 1) (r := -σ) (Or.inl hr)
    have hmono : ∫ _ in (N : ℝ)..((N : ℝ) + 1), ((N : ℝ) + 1) ^ (-σ) ≤
        ∫ y in (N : ℝ)..((N : ℝ) + 1), y ^ (-σ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_rpow' hr) fun y hy =>
          rpow_le_rpow_of_nonpos (by linarith [hy.1]) hy.2.le (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, hint,
      show -σ + 1 = 1 - σ by ring] at hmono
    push_cast
    have e1 : ((N : ℝ) + 1 - N) = 1 := by ring
    rw [e1, one_mul] at hmono
    have e2 : ((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) =
        (N : ℝ) ^ (1 - σ) / (1 - σ) + (((N : ℝ) + 1) ^ (1 - σ) - (N : ℝ) ^ (1 - σ)) / (1 - σ) := by
      field_simp; ring
    rw [e2]
    exact add_le_add ih hmono

theorem norm_sum_single {s : Finset ℕ} {F : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ j ∈ s, ‖F j‖ ≤ C)
    (hu : ∀ j₁ ∈ s, ∀ j₂ ∈ s, F j₁ ≠ 0 → F j₂ ≠ 0 → j₁ = j₂) : ‖∑ j ∈ s, F j‖ ≤ C := by
  by_cases h : ∃ j ∈ s, F j ≠ 0
  · obtain ⟨j, hj, hF0⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj fun b hb hne => by
      by_contra hb0
      exact hne (hu b hb j hj hb0 hF0)]
    exact hF j hj
  · push Not at h
    rw [Finset.sum_eq_zero h, norm_zero]
    exact hC

theorem Cb_le_of {D : Interpolation.Levels} {d M L Z : ℝ} (hk : 0 < D.k) (hd : 0 < d)
    (hM : 0 ≤ M) (hL : Real.log 2 ≤ L) (hZ : Z ≤ 2 * D.k * L / (D.c * cMM D.k d)) :
    M + 3 * M * Z ≤ Cb D d * M * L := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc := (cMM_spec hk hd).1
  have hcc : 0 < D.c * cMM D.k d := mul_pos D.c_pos hc
  have h1 : M ≤ M * L / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL hM
  have h2 : 3 * M * Z ≤ 6 * D.k / (D.c * cMM D.k d) * M * L := by
    calc 3 * M * Z ≤ 3 * M * (2 * D.k * L / (D.c * cMM D.k d)) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = 6 * D.k / (D.c * cMM D.k d) * M * L := by ring
  unfold Cb
  calc M + 3 * M * Z ≤ M * L / Real.log 2 + 6 * D.k / (D.c * cMM D.k d) * M * L := add_le_add h1 h2
    _ = _ := by ring

section Gs

variable {D : Interpolation.Levels} {i₀ : ℕ} {d Q : ℝ} (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < D.k)
  (hPs : 2 ≤ (2 : ℝ) ^ i₀) (hinit : InitAdm D ((2 : ℝ) ^ i₀)) (hlev : LevelAdm D ((2 : ℝ) ^ i₀))

include hd hQ hk hPs hinit hlev

theorem wt_W (o : Idx D ((2 : ℝ) ^ i₀)) :
    ∀ p ∈ (gcell D ((2 : ℝ) ^ i₀) o.1).S, ∀ y ∈ Icc (gcell D ((2 : ℝ) ^ i₀) o.1).a
      (gcell D ((2 : ℝ) ^ i₀) o.1).b,
      |(gcell D ((2 : ℝ) ^ i₀) o.1).wt d Q D.k p (rad d Q y)| ≤
        D.k / (gm D ((2 : ℝ) ^ i₀) o.1 * cMM D.k d) := fun p hp y hy => by
  have hd0 : 0 < d := by linarith
  have hc := gcell_good hd hQ hk hPs hinit hlev o
  exact wt_le hd0 hQ hc ⟨Cell.rad_mono hd0 hQ hc.a_nonneg hy.1,
    Cell.rad_mono hd0 hQ (hc.a_nonneg.trans hy.1) hy.2⟩ hp

theorem lam_some {m l j : ℕ} (h : D.Retained ((2 : ℝ) ^ i₀ * 2 ^ m) l j) :
    1 ≤ (gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))).b - (gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))).a ∧
    D.k / (gm D ((2 : ℝ) ^ i₀) (some (m, l, j)) * cMM D.k d) *
        ((gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))).b - (gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))).a) ≤
      2 * D.k * Real.log ((2 : ℝ) ^ i₀ * 2 ^ m) / (D.c * cMM D.k d) := by
  let _ := hQ
  let _ := hinit
  let _ := hlev
  have hd0 : 0 < d := by linarith
  set P : ℝ := (2 : ℝ) ^ i₀ * 2 ^ m
  set len := D.len P l
  obtain ⟨hP1, -, hY1, -, -, -, hu1, -⟩ := ord_facts (by linarith : (1 : ℝ) ≤ 2 ^ i₀) h
  have hP2 : 2 ≤ P := by
    have := one_le_pow₀ (M₀ := ℝ) (n := m) one_le_two
    simp only [P]; nlinarith
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hlen1 : 1 ≤ len := (one_le_rpow hP1 (by linarith)).trans hY1
  have hba : (gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))).b -
      (gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))).a = len := by
    simp only [gcell, pcell, len, P]; ring
  rw [hba]
  refine ⟨hlen1, ?_⟩
  have hc := (cMM_spec hk hd0).1
  have hcp := D.c_pos
  have hgm : D.c * len / Real.log P ≤ gm D ((2 : ℝ) ^ i₀) (some (m, l, j)) := Nat.le_ceil _
  have hlam : D.c * len / Real.log P * cMM D.k d ≤ gm D ((2 : ℝ) ^ i₀) (some (m, l, j)) * cMM D.k d :=
    mul_le_mul_of_nonneg_right hgm hc.le
  have hpos : 0 < D.c * len / Real.log P * cMM D.k d := by positivity
  have hk0 : (0 : ℝ) ≤ D.k := Nat.cast_nonneg _
  calc D.k / (gm D ((2 : ℝ) ^ i₀) (some (m, l, j)) * cMM D.k d) * len
      ≤ D.k / (D.c * len / Real.log P * cMM D.k d) * len :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hk0 hpos hlam) (by linarith)
    _ = D.k * Real.log P / (D.c * cMM D.k d) := by field_simp
    _ ≤ 2 * D.k * Real.log P / (D.c * cMM D.k d) := by
        gcongr
        linarith

omit hQ hinit hlev in
theorem lam_none :
    (gcell D ((2 : ℝ) ^ i₀) none).b - (gcell D ((2 : ℝ) ^ i₀) none).a = (2 : ℝ) ^ i₀ ∧
    D.k / (gm D ((2 : ℝ) ^ i₀) none * cMM D.k d) *
        ((gcell D ((2 : ℝ) ^ i₀) none).b - (gcell D ((2 : ℝ) ^ i₀) none).a) ≤
      2 * D.k * Real.log ((2 : ℝ) ^ i₀) / (D.c * cMM D.k d) := by
  have hd0 : 0 < d := by linarith
  set P : ℝ := (2 : ℝ) ^ i₀
  have hba : (gcell D P none).b - (gcell D P none).a = P := by
    simp only [gcell, pcell]; ring
  rw [hba]
  refine ⟨rfl, ?_⟩
  have hlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hc := (cMM_spec hk hd0).1
  have hcp := D.c_pos
  have hgm : D.c * (P / 2) / Real.log P ≤ gm D P none := Nat.le_ceil _
  have hlam : D.c * (P / 2) / Real.log P * cMM D.k d ≤ gm D P none * cMM D.k d :=
    mul_le_mul_of_nonneg_right hgm hc.le
  have hP0 : 0 < P := by linarith
  have hpos : 0 < D.c * (P / 2) / Real.log P * cMM D.k d := by positivity
  have hk0 : (0 : ℝ) ≤ D.k := Nat.cast_nonneg _
  calc D.k / (gm D P none * cMM D.k d) * P ≤ D.k / (D.c * (P / 2) / Real.log P * cMM D.k d) * P :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hk0 hpos hlam) hP0.le
    _ = 2 * D.k * Real.log P / (D.c * cMM D.k d) := by field_simp

end Gs

theorem Cb_nonneg {D : Interpolation.Levels} {d : ℝ} (hk : 0 < D.k) (hd : 0 < d) : 0 ≤ Cb D d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc := (cMM_spec hk hd).1
  have := D.c_pos
  unfold Cb
  positivity

theorem pieces_inj {D : Interpolation.Levels} {i₀ : ℕ} (hPs : 2 ≤ (2 : ℝ) ^ i₀) {i l j₁ j₂ : ℕ}
    (h₁ : j₁ ∈ pieces D (jP i₀ i) l) (h₂ : j₂ ∈ pieces D (jP i₀ i) l) {y : ℝ}
    (hy₁ : y ∈ Ioc (jcell D i₀ i l j₁).a (jcell D i₀ i l j₁).b)
    (hy₂ : y ∈ Ioc (jcell D i₀ i l j₂).a (jcell D i₀ i l j₂).b) : j₁ = j₂ := by
  by_contra hne
  have hd := gcell_disj (D := D) hPs
    (i := (⟨some (i - i₀, l, j₁), (Finset.mem_filter.mp h₁).2⟩ : Idx D ((2 : ℝ) ^ i₀)))
    (j := ⟨some (i - i₀, l, j₂), (Finset.mem_filter.mp h₂).2⟩) (fun h => hne (by
      have h' := congrArg Subtype.val h
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      exact h'.2.2))
  exact Set.disjoint_left.mp hd hy₁ hy₂

section Gs2

variable {D : Interpolation.Levels} {i₀ : ℕ} {d Q : ℝ} (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < D.k)
  (hPs : 2 ≤ (2 : ℝ) ^ i₀) (hinit : InitAdm D ((2 : ℝ) ^ i₀)) (hlev : LevelAdm D ((2 : ℝ) ^ i₀))
  {g : ℝ → ℝ} {e : ℕ → ℝ} {B M : ℝ} (hgm : Measurable g)
  (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) (hBM : ω₀ d Q * B ≤ M) (he : ∀ n, |e n| ≤ M)

include hd hQ hk hPs hinit hlev hgm hB hBM he

theorem ba_bound {i : ℕ} (hi : i₀ ≤ i) (l : Fin (D.M + 1)) (n : ℕ) :
    ‖ba D i₀ d Q g e i l n‖ ≤ Cb D d * M * Real.log (2 * 2 ^ i) := by
  have hd0 : 0 < d := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  have hL : Real.log 2 ≤ Real.log (2 * 2 ^ i) :=
    Real.log_le_log two_pos (le_mul_of_one_le_right zero_le_two (one_le_pow₀ one_le_two))
  have hlogi : Real.log ((2 : ℝ) ^ i) ≤ Real.log (2 * 2 ^ i) :=
    Real.log_le_log (by positivity) (by linarith [pow_pos (two_pos : (0 : ℝ) < 2) i])
  have hC : 0 ≤ Cb D d * M * Real.log (2 * 2 ^ i) :=
    mul_nonneg (mul_nonneg (Cb_nonneg hk hd0) hM0) ((Real.log_pos one_lt_two).le.trans hL)
  unfold ba
  refine norm_sum_single hC (fun j hj => ?_) (fun j₁ h₁ j₂ h₂ hF₁ hF₂ => ?_)
  · split_ifs with hn
    · have hr := (Finset.mem_filter.mp hj).2
      obtain ⟨hlen1, hZ⟩ := lam_some hd hQ hk hPs hinit hlev hr
      obtain ⟨ha0, hab, -, -⟩ := jcell_facts D hi hj
      set o : Idx D ((2 : ℝ) ^ i₀) := ⟨some (i - i₀, (l : ℕ), j), hr⟩
      have hW0 : 0 ≤ D.k / (gm D ((2 : ℝ) ^ i₀) o.1 * cMM D.k d) :=
        div_nonneg (Nat.cast_nonneg _) (gcell_good hd hQ hk hPs hinit hlev o).lam_pos.le
      have h1 := abs_atomC_le hd0 hQ ha0 hab hgm hB hBM he (wt_W hd hQ hk hPs hinit hlev o) hW0 n
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine h1.trans ?_
      set W := D.k / (gm D ((2 : ℝ) ^ i₀) o.1 * cMM D.k d)
      set len := (jcell D i₀ i l j).b - (jcell D i₀ i l j).a
      have hlen1' : 1 ≤ len := hlen1
      have h2 : M + W * (M * (2 * len + 1)) ≤ M + 3 * M * (W * len) := by
        have : W * (M * (2 * len + 1)) ≤ W * (M * (3 * len)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hM0) hW0
        linarith
      refine h2.trans (Cb_le_of hk hd0 hM0 hL (hZ.trans ?_))
      rw [jP_eq hi] at *
      have e1 : (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) = 2 ^ i := jP_eq hi
      rw [e1]
      gcongr
      · exact (mul_pos D.c_pos (cMM_spec hk hd0).1).le
    · rw [norm_zero]; exact hC
  · have hn₁ : n ∈ atoms (jcell D i₀ i l j₁) := by by_contra h; exact hF₁ (ite_eq_right h)
    have hn₂ : n ∈ atoms (jcell D i₀ i l j₂) := by by_contra h; exact hF₂ (ite_eq_right h)
    obtain ⟨ha₁, hab₁, -, -⟩ := jcell_facts D hi h₁
    obtain ⟨ha₂, hab₂, -, -⟩ := jcell_facts D hi h₂
    have m₁ := (mem_atoms ha₁ (ha₁.trans hab₁)).mp hn₁
    have m₂ := (mem_atoms ha₂ (ha₂.trans hab₂)).mp hn₂
    exact pieces_inj hPs h₁ h₂ m₁ m₂

theorem bv_bound {i : ℕ} (hi : i₀ ≤ i) (l : Fin (D.M + 1)) (y : ℝ) :
    ‖bv D i₀ d Q g i l y‖ ≤ M := by
  let _ := hk
  let _ := hinit
  let _ := hlev
  let _ := hgm
  have hd0 : 0 < d := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  unfold bv
  refine norm_sum_single hM0 (fun j hj => ?_) (fun j₁ h₁ j₂ h₂ hF₁ hF₂ => ?_)
  · split_ifs with hy
    · obtain ⟨ha0, -, -, -⟩ := jcell_facts D hi hj
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (ndens_abs_le hd0 hQ (hB y (lt_of_le_of_lt ha0 hy.1))).trans hBM
    · rw [norm_zero]; exact hM0
  · have hy₁ : y ∈ Ioc (jcell D i₀ i l j₁).a (jcell D i₀ i l j₁).b := by
      by_contra h; exact hF₁ (ite_eq_right h)
    have hy₂ : y ∈ Ioc (jcell D i₀ i l j₂).a (jcell D i₀ i l j₂).b := by
      by_contra h; exact hF₂ (ite_eq_right h)
    exact pieces_inj hPs h₁ h₂ hy₁ hy₂

theorem a0_bound (n : ℕ) :
    ‖a0 D i₀ d Q g e n‖ ≤ Cb D d * M * Real.log ((2 : ℝ) ^ i₀) := by
  have hd0 : 0 < d := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  have hL : Real.log 2 ≤ Real.log ((2 : ℝ) ^ i₀) := Real.log_le_log two_pos hPs
  have hC : 0 ≤ Cb D d * M * Real.log ((2 : ℝ) ^ i₀) :=
    mul_nonneg (mul_nonneg (Cb_nonneg hk hd0) hM0) ((Real.log_pos one_lt_two).le.trans hL)
  unfold a0
  split_ifs with hn
  · set o : Idx D ((2 : ℝ) ^ i₀) := inone D _
    have hc := gcell_good hd hQ hk hPs hinit hlev o
    obtain ⟨hlen, hZ⟩ := lam_none (d := d) hd hk hPs (D := D)
    have hW0 : 0 ≤ D.k / (gm D ((2 : ℝ) ^ i₀) o.1 * cMM D.k d) :=
      div_nonneg (Nat.cast_nonneg _) hc.lam_pos.le
    have h1 := abs_atomC_le hd0 hQ hc.a_nonneg hc.a_lt.le hgm hB hBM he
      (wt_W hd hQ hk hPs hinit hlev o) hW0 n
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine h1.trans ?_
    set W := D.k / (gm D ((2 : ℝ) ^ i₀) o.1 * cMM D.k d)
    have hlen' : (gcell D ((2 : ℝ) ^ i₀) o.1).b - (gcell D ((2 : ℝ) ^ i₀) o.1).a = (2 : ℝ) ^ i₀ :=
      hlen
    rw [hlen']
    have h2 : M + W * (M * (2 * (2 : ℝ) ^ i₀ + 1)) ≤ M + 3 * M * (W * (2 : ℝ) ^ i₀) := by
      have : W * (M * (2 * (2 : ℝ) ^ i₀ + 1)) ≤ W * (M * (3 * (2 : ℝ) ^ i₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hM0) hW0
      linarith
    refine h2.trans (Cb_le_of hk hd0 hM0 hL ?_)
    have : W * ((gcell D ((2 : ℝ) ^ i₀) none).b - (gcell D ((2 : ℝ) ^ i₀) none).a) ≤ _ := hZ
    rwa [hlen] at this
  · rw [norm_zero]; exact hC

omit hd hQ hk hPs hinit hlev hB hBM he in
theorem bv_meas (i : ℕ) (l : Fin (D.M + 1)) : Measurable (bv D i₀ d Q g i l) := by
  unfold bv
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite measurableSet_Ioc (Complex.measurable_ofReal.comp (ndens_meas hgm))
    measurable_const

omit hd hQ hk hPs hinit hlev hB hBM he in
theorem v0_meas : Measurable (v0 i₀ d Q g) :=
  Measurable.ite measurableSet_Ioc (Complex.measurable_ofReal.comp (ndens_meas hgm))
    measurable_const

omit hk hPs hinit hlev he hgm in
theorem v0_bound (y : ℝ) : ‖v0 i₀ d Q g y‖ ≤ M := by
  have hd0 : 0 < d := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 one_pos)
  have hM0 : 0 ≤ M := (mul_nonneg (ω₀_pos hd0 hQ).le hB0).trans hBM
  unfold v0
  split_ifs with hy
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (ndens_abs_le hd0 hQ (hB y hy.1)).trans hBM
  · rw [norm_zero]; exact hM0

end Gs2

section Sup

variable {D : Interpolation.Levels} {i₀ : ℕ} {ρ : ℕ → ℝ} {Kρ : ℝ}
  (hLB : LenBound D ((2 : ℝ) ^ i₀) ρ Kρ)

include hLB

theorem len_facts {i l j : ℕ} (hi : i₀ ≤ i) (hj : j ∈ pieces D (jP i₀ i) l) :
    (jcell D i₀ i l j).b - (jcell D i₀ i l j).a = D.len (jP i₀ i) l ∧ 1 ≤ D.len (jP i₀ i) l ∧
      ((pieces D (jP i₀ i) l).card : ℝ) * D.len (jP i₀ i) l ≤ Kρ * ((2 : ℝ) ^ i) ^ ρ l := by
  have hr := (Finset.mem_filter.mp hj).2
  obtain ⟨hP1, -, hY1, -, -, -, hu1, hlM⟩ := ord_facts (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)) hr
  refine ⟨by simp only [jcell, gcell, pcell, jP]; ring, (one_le_rpow hP1 (by linarith)).trans hY1, ?_⟩
  have h := hLB (i - i₀) l hlM
  rw [← jP_eq hi]
  exact h

theorem ba_support {d Q : ℝ} (g : ℝ → ℝ) (e : ℕ → ℝ) {i : ℕ} (hi : i₀ ≤ i)
    (l : Fin (D.M + 1)) :
    (((Finset.Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => ba D i₀ d Q g e i l n ≠ 0).card : ℝ) ≤
      2 * Kρ * ((2 : ℝ) ^ i) ^ ρ l := by
  have hsub : ((Finset.Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => ba D i₀ d Q g e i l n ≠ 0) ⊆
      (pieces D (jP i₀ i) l).biUnion fun j => atoms (jcell D i₀ i l j) := fun n hn => by
    have h := (Finset.mem_filter.mp hn).2
    unfold ba at h
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    by_contra hm
    exact hne (ite_eq_right hm)
  have h1 := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  rw [Nat.cast_sum] at h1
  refine h1.trans ?_
  by_cases hne : (pieces D (jP i₀ i) l).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨-, hlen1, hcard⟩ := len_facts hLB hi hj₀
    calc ∑ j ∈ pieces D (jP i₀ i) l, ((atoms (jcell D i₀ i l j)).card : ℝ)
        ≤ ∑ _j ∈ pieces D (jP i₀ i) l, 2 * D.len (jP i₀ i) l := Finset.sum_le_sum fun j hj => by
          obtain ⟨ha0, hab, -, -⟩ := jcell_facts D hi hj
          obtain ⟨hba, -, -⟩ := len_facts hLB hi hj
          have := atoms_card_le ha0 hab
          rw [hba] at this
          exact this.trans (by linarith)
      _ = 2 * (((pieces D (jP i₀ i) l).card : ℝ) * D.len (jP i₀ i) l) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (Kρ * ((2 : ℝ) ^ i) ^ ρ l) := by linarith
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have h0 := hLB (i - i₀) l (Nat.lt_succ_iff.mp l.2)
    have hP : (0 : ℝ) < (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) := by positivity
    have hl : 0 ≤ D.len ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l := (Interpolation.Levels.len_pos (D := D) hP _).le
    have : 0 ≤ Kρ * ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) ^ ρ l :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) hl) h0
    rw [show (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) = 2 ^ i from jP_eq hi] at this
    linarith

theorem bv_support {d Q : ℝ} (g : ℝ → ℝ) {i : ℕ} (hi : i₀ ≤ i) (l : Fin (D.M + 1)) :
    volume.real ({y | bv D i₀ d Q g i l y ≠ 0} ∩ Icc ((2 : ℝ) ^ i) (2 * 2 ^ i)) ≤
      Kρ * ((2 : ℝ) ^ i) ^ ρ l := by
  set U := ⋃ j ∈ pieces D (jP i₀ i) l, Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b
  have hsub : {y | bv D i₀ d Q g i l y ≠ 0} ∩ Icc ((2 : ℝ) ^ i) (2 * 2 ^ i) ⊆ U := fun y hy => by
    have h : bv D i₀ d Q g i l y ≠ 0 := hy.1
    unfold bv at h
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine Set.mem_biUnion hj ?_
    by_contra hm
    exact hne (ite_eq_right hm)
  have hfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun j _ => measure_Ioc_lt_top.ne)
      (measure_biUnion_finset_le _ _)
  refine (measureReal_mono hsub hfin).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  by_cases hne : (pieces D (jP i₀ i) l).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨-, -, hcard⟩ := len_facts hLB hi hj₀
    calc ∑ j ∈ pieces D (jP i₀ i) l, volume.real (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b)
        = ∑ _j ∈ pieces D (jP i₀ i) l, D.len (jP i₀ i) l := Finset.sum_congr rfl fun j hj => by
          obtain ⟨-, hab, -, -⟩ := jcell_facts D hi hj
          obtain ⟨hba, -, -⟩ := len_facts hLB hi hj
          rw [volume_real_Ioc_of_le hab, hba]
      _ = ((pieces D (jP i₀ i) l).card : ℝ) * D.len (jP i₀ i) l := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have h0 := hLB (i - i₀) l (Nat.lt_succ_iff.mp l.2)
    have hP : (0 : ℝ) < (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) := by positivity
    have hl : 0 ≤ D.len ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l :=
      (Interpolation.Levels.len_pos (D := D) hP _).le
    have : 0 ≤ Kρ * ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) ^ ρ l :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) hl) h0
    rwa [show (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) = 2 ^ i from jP_eq hi] at this

end Sup

theorem cell_int {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) {g : ℝ → ℝ} (hgm : Measurable g) {B : ℝ}
    (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {s : ℂ}
    (hs1 : s.re < 1) :
    IntegrableOn (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) (Ioc a b) := by
  have hpi := (int_rpow_Ioc (ha.trans hab) hs1).1
  have hpi' : IntegrableOn (fun y : ℝ => y ^ (-s.re)) (Ioc a b) :=
    hpi.mono_set (Ioc_subset_Ioc_left ha)
  refine (hpi'.const_mul (ω₀ d Q * B)).mono'
    ((Complex.measurable_ofReal.comp (ndens_meas (d := d) (Q := Q) hgm)).mul
      (cpow_meas s)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_)
  have hy0 : 0 < y := lt_of_le_of_lt ha hy.1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
    Complex.neg_re]
  exact mul_le_mul_of_nonneg_right (ndens_abs_le hd hQ (hB y hy0)) (rpow_nonneg hy0.le _)

theorem min_pow_le {C X : ℝ} (hC : 1 ≤ C) (_hX : 0 ≤ X) (k : ℕ) :
    min 1 ((C * X) ^ k) ≤ C ^ k * min 1 (X ^ k) := by
  rw [mul_pow, mul_min_of_nonneg _ _ (pow_nonneg (zero_le_one.trans hC) _), mul_one]
  exact min_le_min (one_le_pow₀ hC) le_rfl

theorem dnorm_le {d : ℝ} (hd : 0 ≤ d) (k : ℕ) {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    d * ‖s‖ + k ≤ (d + k) * (2 + |s.im|) := by
  have h1 : ‖s‖ ≤ 1 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg hs0]; linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ht := abs_nonneg s.im
  nlinarith [mul_le_mul_of_nonneg_left h1 hd]

section Tail

variable {D : Interpolation.Levels} {i₀ : ℕ} {d Q : ℝ} (hd : 2 ≤ d) (hQ : 1 ≤ Q) (hk : 0 < D.k)
  (hPs : 2 ≤ (2 : ℝ) ^ i₀) (hinit : InitAdm D ((2 : ℝ) ^ i₀)) (hlev : LevelAdm D ((2 : ℝ) ^ i₀))
  (hu : 1 / d ≤ D.u 0) {Kw : ℝ}
  (hKw : ∀ o : Idx D ((2 : ℝ) ^ i₀), ∀ t ∈ Icc (rad d Q (gcell D ((2 : ℝ) ^ i₀) o.1).a)
    (rad d Q (gcell D ((2 : ℝ) ^ i₀) o.1).b),
    ∑ p ∈ (gcell D ((2 : ℝ) ^ i₀) o.1).S, |(gcell D ((2 : ℝ) ^ i₀) o.1).wt d Q D.k p t| ≤ Kw)
  {g : ℝ → ℝ} {e : ℕ → ℝ} {B M : ℝ} (hgm : Measurable g)
  (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) (hBM : ω₀ d Q * B ≤ M) (he : ∀ n, |e n| ≤ M)

include hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he

theorem blk_some_le {m l j : ℕ} (h : D.Retained ((2 : ℝ) ^ i₀ * 2 ^ m) l j) {s : ℂ}
    (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))) g e s‖ ≤
      3 * M * D.len ((2 : ℝ) ^ i₀ * 2 ^ m) l *
        ((1 + Kw) * (d + D.k) ^ D.k * ((2 : ℝ) ^ i₀ * 2 ^ m) ^ (-s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i₀ * 2 ^ m) ^ (-D.u l)) ^ D.k)) := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hk1 : 1 ≤ D.k := hk
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  set P : ℝ := (2 : ℝ) ^ i₀ * 2 ^ m
  set Y := D.len P l
  set o : Idx D ((2 : ℝ) ^ i₀) := ⟨some (m, l, j), h⟩
  set c := gcell D ((2 : ℝ) ^ i₀) (some (m, l, j))
  obtain ⟨hP1, hPa, hY1, hY2, hb2, hu0l, hu1, -⟩ := ord_facts (by linarith : (1 : ℝ) ≤ 2 ^ i₀) h
  have hca : c.a = D.left P l j := rfl
  have hcb : c.b = D.left P l j + Y := rfl
  have hc := gcell_good (d := d) (Q := Q) (by linarith) hQ0 hk hPs hinit hlev o
  have ha : 0 < c.a := by rw [hca]; linarith
  have hY1' : 1 ≤ Y := (one_le_rpow hP1 (by linarith)).trans hY1
  have bo := blk_ord hd0 hQ0 hk1 hc ha hgm (fun y hy => hB y (ha.trans hy.1))
    (fun y hy => hKw o (rad d Q y) ⟨Cell.rad_mono hd0 hQ0 ha.le hy.1,
      Cell.rad_mono hd0 hQ0 (ha.le.trans hy.1) hy.2⟩) e hs0
  obtain ⟨hra, hΔ, -, hΔr, -⟩ := geom_ord hd hQ hP1 hPa hY1 hY2 hb2 (hu.trans hu0l) hu1
  have hK0 : 0 ≤ Kw := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (hKw o (rad d Q c.a) ⟨le_rfl, Cell.rad_mono hd0 hQ0 ha.le hc.a_lt.le⟩)
  have hX0 : 0 ≤ (rad d Q c.b - rad d Q c.a) / rad d Q c.a := div_nonneg hΔ.le hra.le
  have hsn : 0 ≤ d * ‖s‖ + D.k := by positivity
  refine bo.trans (mul_le_mul ?_ ?_ ?_ (by positivity))
  · have hab : c.a ≤ c.b := hc.a_lt.le
    have h1 : ∑ n ∈ atoms c, |e n| ≤ M * (c.b - c.a + 1) := by
      calc ∑ n ∈ atoms c, |e n| ≤ (atoms c).card • M :=
            Finset.sum_le_card_nsmul _ _ _ fun n _ => he n
        _ = (atoms c).card * M := nsmul_eq_mul _ _
        _ ≤ (c.b - c.a + 1) * M := mul_le_mul_of_nonneg_right (atoms_card_le ha.le hab) hM0
        _ = M * (c.b - c.a + 1) := by ring
    have hba : c.b - c.a = Y := by rw [hca, hcb]; ring
    rw [hba] at h1 ⊢
    have h2 : ω₀ d Q * B * Y ≤ M * Y := mul_le_mul_of_nonneg_right hBM (by linarith)
    nlinarith
  · have hP0 : 0 < P := by linarith
    have hpow : c.a ^ (-s.re) ≤ P ^ (-s.re) := by
      rw [hca]; exact rpow_le_rpow_of_nonpos hP0 hPa (by linarith)
    have hdn := dnorm_le hd0.le D.k hs0 hs1
    have hk1' : (1 : ℝ) ≤ D.k := by exact_mod_cast hk
    have hdk : 1 ≤ d + D.k := by linarith
    have hX : (d * ‖s‖ + D.k) * ((rad d Q c.b - rad d Q c.a) / rad d Q c.a) ≤
        (d + D.k) * ((2 + |s.im|) * P ^ (-D.u l)) := by
      calc _ ≤ ((d + D.k) * (2 + |s.im|)) * P ^ (-D.u l) :=
            mul_le_mul hdn hΔr hX0 (by positivity)
        _ = _ := by ring
    have hmin : min 1 (((d * ‖s‖ + D.k) * ((rad d Q c.b - rad d Q c.a) / rad d Q c.a)) ^ D.k) ≤
        (d + D.k) ^ D.k * min 1 (((2 + |s.im|) * P ^ (-D.u l)) ^ D.k) :=
      calc _ ≤ min 1 (((d + D.k) * ((2 + |s.im|) * P ^ (-D.u l))) ^ D.k) :=
            min_le_min le_rfl (pow_le_pow_left₀ (by positivity) hX _)
        _ ≤ _ := min_pow_le hdk (by positivity) _
    calc (1 + Kw) * c.a ^ (-s.re) *
          min 1 (((d * ‖s‖ + D.k) * ((rad d Q c.b - rad d Q c.a) / rad d Q c.a)) ^ D.k)
        ≤ (1 + Kw) * P ^ (-s.re) * ((d + D.k) ^ D.k * min 1 (((2 + |s.im|) * P ^ (-D.u l)) ^ D.k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) hmin
            (le_min zero_le_one (by positivity)) (by positivity)
      _ = _ := by ring
  · have : 0 ≤ c.a ^ (-s.re) := rpow_nonneg ha.le _
    exact mul_nonneg (mul_nonneg (by linarith) this) (le_min zero_le_one (by positivity))

theorem etail_le {ρ : ℕ → ℝ} {Kρ : ℝ} (hLB : LenBound D ((2 : ℝ) ^ i₀) ρ Kρ) {i : ℕ}
    (hi : i₀ ≤ i) (l : Fin (D.M + 1)) {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re < 1) :
    ‖RadialEuler.blockE (2 ^ i) (ba D i₀ d Q g e i l) (bv D i₀ d Q g i l) s‖ ≤
      3 * (1 + Kw) * (d + D.k) ^ D.k * Kρ * M * ((2 : ℝ) ^ i) ^ (ρ l - s.re) *
        min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-D.u l)) ^ D.k) := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  have hK0 : 0 ≤ Kw := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (hKw (inone D _) (rad d Q (gcell D ((2 : ℝ) ^ i₀) none).a) ⟨le_rfl,
      Cell.rad_mono hd0 hQ0 (le_refl 0) (show (0 : ℝ) ≤ (2 : ℝ) ^ i₀ by positivity)⟩)
  set σs := gscheme D _ (by linarith : (1 : ℝ) ≤ d) hQ0 hk hPs hinit hlev
  have hS : ∀ j ∈ pieces D (jP i₀ i) l, (jcell D i₀ i l j).S ⊆ atoms (jcell D i₀ i l j) :=
    fun j hj p hp => σs.S_atoms ⟨some (i - i₀, (l : ℕ), j), (Finset.mem_filter.mp hj).2⟩ hp
  have hint : ∀ j ∈ pieces D (jP i₀ i) l, IntegrableOn
      (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s))
      (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b) := fun j hj => by
    obtain ⟨ha0, hab, -, -⟩ := jcell_facts D hi hj
    exact cell_int hd0 hQ0 hgm hB ha0 hab hs1
  have hE := blockE_eq (d := d) (Q := Q) D hi (l : ℕ) g e s hS hint
  rw [show RadialEuler.blockE (2 ^ i) (ba D i₀ d Q g e i l) (bv D i₀ d Q g i l) s = _ from hE]
  have e1 : (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) = 2 ^ i := jP_eq hi
  set P : ℝ := (2 : ℝ) ^ i
  have hP0 : 0 < P := by positivity
  set T := (1 + Kw) * (d + D.k) ^ D.k * P ^ (-s.re) *
    min 1 (((2 + |s.im|) * P ^ (-D.u l)) ^ D.k)
  have hT0 : 0 ≤ T := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hb : ∀ j ∈ pieces D (jP i₀ i) l,
      ‖blk d Q D.k (jcell D i₀ i l j) g e s‖ ≤ 3 * M * D.len P l * T := fun j hj => by
    have h := blk_some_le hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he
      (Finset.mem_filter.mp hj).2 hs0 hs1.le
    rw [e1] at h
    exact h
  have hLB' := hLB (i - i₀) l (Nat.lt_succ_iff.mp l.2)
  rw [e1] at hLB'
  have hcard : ((pieces D (jP i₀ i) l).card : ℝ) * D.len P l ≤ Kρ * P ^ ρ l := by
    have : jP i₀ i = P := e1
    rw [this]
    exact hLB'
  calc ‖∑ j ∈ pieces D (jP i₀ i) l, blk d Q D.k (jcell D i₀ i l j) g e s‖
      ≤ ∑ j ∈ pieces D (jP i₀ i) l, ‖blk d Q D.k (jcell D i₀ i l j) g e s‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ pieces D (jP i₀ i) l, 3 * M * D.len P l * T := Finset.sum_le_sum hb
    _ = (((pieces D (jP i₀ i) l).card : ℝ) * D.len P l) * (3 * M * T) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Kρ * P ^ ρ l) * (3 * M * T) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
        rw [sub_eq_add_neg, rpow_add hP0]
        simp only [T]
        ring

theorem efirst_le {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re < 1) :
    ‖RadialEuler.eZero i₀ (a0 D i₀ d Q g e) (v0 i₀ d Q g) s‖ ≤
      2 * (1 + 2 * Kw) * M / (1 - s.re) * ((2 : ℝ) ^ i₀) ^ (1 - s.re) := by
  let _ := hu
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  have hs : 0 < 1 - s.re := by linarith
  set Ps : ℝ := (2 : ℝ) ^ i₀
  have hPs0 : 0 < Ps := by linarith
  set σs := gscheme D _ (by linarith : (1 : ℝ) ≤ d) hQ0 hk hPs hinit hlev
  set c := gcell D Ps none
  have hK0 : 0 ≤ Kw := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (hKw (inone D _) (rad d Q c.a) ⟨le_rfl,
      Cell.rad_mono hd0 hQ0 (le_refl 0) (show (0 : ℝ) ≤ (2 : ℝ) ^ i₀ by positivity)⟩)
  rw [eZero_eq D i₀ (fun p hp => σs.S_atoms (inone D _) hp)]
  have hca : c.a = 0 := rfl
  have hcb : c.b = Ps := rfl
  have bi := blk_init hd0 hQ0 hca (by rw [hcb]; exact hPs0)
    (fun p hp => by
      obtain ⟨-, -, -, -, h, -⟩ := mem_pcell hk (by positivity : (0 : ℝ) < Ps / 2) hp
      rw [hcb]; exact h)
    hgm (fun y hy => hB y (by rw [hca] at hy; exact hy.1))
    (fun y hy => hKw (inone D _) (rad d Q y) ⟨Cell.rad_mono hd0 hQ0 (le_refl _) hy.1.le,
      Cell.rad_mono hd0 hQ0 (by rw [hca] at hy; exact hy.1.le) hy.2⟩) e hs0 hs1
  refine bi.trans ?_
  have hsum : ∑ n ∈ atoms c, |e n| * (n : ℝ) ^ (-s.re) ≤ M * (Ps ^ (1 - s.re) / (1 - s.re)) := by
    have hat : atoms c = Finset.Icc 1 (2 ^ i₀) := atoms_none D i₀
    rw [hat]
    calc ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ i₀), |e n| * (n : ℝ) ^ (-s.re)
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ i₀), M * (n : ℝ) ^ (-s.re) :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (he n) (rpow_nonneg (by positivity) _)
      _ = M * ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ i₀), (n : ℝ) ^ (-s.re) := by rw [Finset.mul_sum]
      _ ≤ M * (Ps ^ (1 - s.re) / (1 - s.re)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          have := sum_rpow_le hs0 hs1 (2 ^ i₀)
          push_cast at this
          exact this
  have hω : ω₀ d Q * B * (c.b ^ (1 - s.re) / (1 - s.re)) ≤ M * (Ps ^ (1 - s.re) / (1 - s.re)) := by
    rw [hcb]
    exact mul_le_mul_of_nonneg_right hBM (by positivity)
  calc (1 + 2 * Kw) * (∑ n ∈ atoms c, |e n| * (n : ℝ) ^ (-s.re) +
        ω₀ d Q * B * (c.b ^ (1 - s.re) / (1 - s.re)))
      ≤ (1 + 2 * Kw) * (M * (Ps ^ (1 - s.re) / (1 - s.re)) + M * (Ps ^ (1 - s.re) / (1 - s.re))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum hω) (by linarith)
    _ = _ := by ring

theorem blk_summable (hku : 1 ≤ D.u 0 * D.k) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Summable fun o : Idx D ((2 : ℝ) ^ i₀) => ‖blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) o.1) g e s‖ := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  have hK0 : 0 ≤ Kw := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (hKw (inone D _) (rad d Q (gcell D ((2 : ℝ) ^ i₀) none).a) ⟨le_rfl,
      Cell.rad_mono hd0 hQ0 (le_refl 0) (show (0 : ℝ) ≤ (2 : ℝ) ^ i₀ by positivity)⟩)
  set Ps : ℝ := (2 : ℝ) ^ i₀
  have hPs1 : 1 ≤ Ps := by linarith
  set C := 3 * M * ((1 + Kw) * (d + D.k) ^ D.k) * (2 + |s.im|) ^ D.k
  have hC0 : 0 ≤ C := by positivity
  set α := 1 - s.re - D.u 0 * D.k
  have hα : α < 0 := by simp only [α]; linarith
  set W : ℕ → ℕ → ℝ := fun m l => 3 * M * D.len (Ps * 2 ^ m) l *
    ((1 + Kw) * (d + D.k) ^ D.k * (Ps * 2 ^ m) ^ (-s.re) *
      min 1 (((2 + |s.im|) * (Ps * 2 ^ m) ^ (-D.u l)) ^ D.k))
  set Z : ℕ → ℝ := fun m => ((D.M + 1 : ℕ) : ℝ) * C * (Ps * 2 ^ m) ^ α
  have hP : ∀ m : ℕ, 1 ≤ Ps * 2 ^ m := fun m => scale_pos hPs1 m
  have hW : ∀ m l, 0 ≤ W m l := fun m l => by
    have hP0 : 0 < Ps * 2 ^ m := by linarith [hP m]
    have := (Interpolation.Levels.len_pos (D := D) hP0 l).le
    have : 0 ≤ min 1 (((2 + |s.im|) * (Ps * 2 ^ m) ^ (-D.u l)) ^ D.k) :=
      le_min zero_le_one (by positivity)
    simp only [W]
    positivity
  have hsome : ∀ m l j (h : D.Retained (Ps * 2 ^ m) l j),
      ‖blk d Q D.k (gcell D Ps (some (m, l, j))) g e s‖ ≤ W m l := fun m l j h =>
    blk_some_le hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he h hs0.le hs1.le
  have hlev' : ∀ m, ∑ l ∈ Finset.range (D.M + 1),
      (((Finset.range (D.count (Ps * 2 ^ m) l)).filter (D.Retained (Ps * 2 ^ m) l)).card : ℝ) *
        W m l ≤ Z m := fun m => by
    set P := Ps * 2 ^ m
    have hP1 := hP m
    have hP0 : 0 < P := by linarith
    have hl : ∀ l ∈ Finset.range (D.M + 1),
        (((Finset.range (D.count P l)).filter (D.Retained P l)).card : ℝ) * W m l ≤ C * P ^ α := by
      intro l hl
      have htot := total_le_P D hP0 l
      have hul : D.u 0 ≤ D.u l := D.mono.monotone (Nat.zero_le l)
      have hmin : min 1 (((2 + |s.im|) * P ^ (-D.u l)) ^ D.k) ≤
          (2 + |s.im|) ^ D.k * P ^ (-(D.u 0 * D.k)) := by
        refine (min_le_right _ _).trans ?_
        rw [mul_pow, ← rpow_natCast (P ^ (-D.u l)), ← rpow_mul hP0.le]
        refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hP1 ?_) (by positivity)
        have : (0 : ℝ) ≤ D.k := Nat.cast_nonneg _
        nlinarith
      have e1 : (((Finset.range (D.count P l)).filter (D.Retained P l)).card : ℝ) * W m l =
          ((((Finset.range (D.count P l)).filter (D.Retained P l)).card : ℝ) * D.len P l) *
            (3 * M * ((1 + Kw) * (d + D.k) ^ D.k) * P ^ (-s.re) *
              min 1 (((2 + |s.im|) * P ^ (-D.u l)) ^ D.k)) := by
        simp only [W, P]; ring
      rw [e1]
      have hm0 : 0 ≤ min 1 (((2 + |s.im|) * P ^ (-D.u l)) ^ D.k) :=
        le_min zero_le_one (by positivity)
      calc _ ≤ P * (3 * M * ((1 + Kw) * (d + D.k) ^ D.k) * P ^ (-s.re) *
              ((2 + |s.im|) ^ D.k * P ^ (-(D.u 0 * D.k)))) :=
            mul_le_mul htot (mul_le_mul_of_nonneg_left hmin (by positivity)) (by positivity)
              hP0.le
        _ = C * (P * P ^ (-s.re) * P ^ (-(D.u 0 * D.k))) := by simp only [C]; ring
        _ = C * P ^ α := by
            rw [← rpow_one_add' hP0.le (by linarith), ← rpow_add hP0]
            simp only [α]; ring_nf
    calc _ ≤ (Finset.range (D.M + 1)).card • (C * P ^ α) := Finset.sum_le_card_nsmul _ _ _ hl
      _ = Z m := by rw [Finset.card_range, nsmul_eq_mul]; simp only [Z, P]; ring
  have hZ : Summable Z := by
    have hg : Summable fun m : ℕ => ((2 : ℝ) ^ α) ^ m :=
      summable_geometric_of_lt_one (by positivity) (rpow_lt_one_of_one_lt_of_neg one_lt_two hα)
    refine (hg.mul_left (((D.M + 1 : ℕ) : ℝ) * C * Ps ^ α)).congr fun m => ?_
    simp only [Z]
    rw [mul_rpow (by linarith) (by positivity), ← rpow_natCast (2 : ℝ) m, ← rpow_mul zero_le_two,
      mul_comm (m : ℝ) α, rpow_mul zero_le_two, rpow_natCast]
    ring
  have hZ0 : ∀ m, 0 ≤ Z m := fun m => by
    have := hP m
    simp only [Z]
    positivity
  exact summable_of_sum_le (fun o => norm_nonneg _)
    (sum_idx_le (fun o => norm_nonneg _) hW le_rfl hsome hlev' hZ hZ0)

theorem efun_eq (hku : 1 ≤ D.u 0 * D.k) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    1 + ∑' o : Idx D ((2 : ℝ) ^ i₀), blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) o.1) g e s =
      RadialEuler.eFull i₀ (a0 D i₀ d Q g e) (v0 i₀ d Q g) (ba D i₀ d Q g e) (bv D i₀ d Q g) s := by
  have hd0 : 0 < d := by linarith
  have hQ0 : 0 < Q := by linarith
  set σs := gscheme D _ (by linarith : (1 : ℝ) ≤ d) hQ0 hk hPs hinit hlev
  have hsum := (blk_summable hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he hku hs0 hs1).of_norm
  refine (eFull_eq D i₀ g e s (fun o p hp => σs.S_atoms o hp) (fun o => ?_) hsum.hasSum).symm
  have hc := gcell_good (d := d) (Q := Q) (by linarith) hQ0 hk hPs hinit hlev o
  exact cell_int hd0 hQ0 hgm hB hc.a_nonneg hc.a_lt.le hs1

end Tail

end Selberg.Radial
