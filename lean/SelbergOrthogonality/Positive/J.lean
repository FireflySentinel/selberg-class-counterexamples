module

public import SelbergDefinitions.Positive.J
public import SelbergOrthogonality.Positive.PaperOperators

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Matrix

namespace Selberg.Positive

theorem measurable_DlocIoc (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) : Measurable (DlocIoc L i w) :=
  (measurable_Dz L i w).indicator measurableSet_Ioc

def qv (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) : Fin JJ → ℝ := (Gm L i)⁻¹ *ᵥ w

theorem SB_DlocIoc_eq (c : ℕ → ℝ) (ρ : ℝ → ℝ) {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    SB c ρ (DlocIoc L i w) x =
      sInt c ρ (Xs L i / x) (Xs L (i + 1) / x) (fun m => Dz L i w (m * x)) := by
  set a := Xs L i / x
  set b := Xs L (i + 1) / x
  have hX0 : 0 < Xs L i := by linarith [one_le_Xs hL i]
  have ha : 0 < a := div_pos hX0 hx
  have hab : a ≤ b := div_le_div_of_nonneg_right (Xs_lt_succ hL i).le hx.le
  have hmem : ∀ m : ℝ, (m * x ∈ Ioc (Xs L i) (Xs L (i + 1)) ↔ m ∈ Ioc a b) := by
    intro m
    simp only [mem_Ioc, a, b, div_lt_iff₀ hx, le_div_iff₀ hx]
  unfold SB sInt
  congr 1
  · rw [tsum_eq_sum (s := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      have h1 : a < n := (Nat.floor_lt ha.le).mp hn.1
      have h2 : (n:ℝ) ≤ b := (Nat.le_floor_iff (ha.le.trans hab)).mp hn.2
      unfold DlocIoc
      rw [indicator_of_mem ((hmem n).mpr ⟨h1, h2⟩)]
    · intro n hn
      unfold DlocIoc
      rw [indicator_of_notMem, mul_zero]
      rw [hmem]
      rintro ⟨h1, h2⟩
      exact hn (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt ha.le).mpr h1, Nat.le_floor h2⟩)
  · rw [intervalIntegral.integral_of_le hab]
    have e : ∀ m ∈ Ioi (0:ℝ), ρ m * DlocIoc L i w (m * x) =
        (Ioc a b).indicator (fun m => ρ m * Dz L i w (m * x)) m := by
      intro m _
      unfold DlocIoc
      by_cases h : m ∈ Ioc a b
      · rw [indicator_of_mem ((hmem m).mpr h), indicator_of_mem h]
      · rw [indicator_of_notMem (fun h' => h ((hmem m).mp h')), indicator_of_notMem h, mul_zero]
    have hsub : Ioi (0:ℝ) ∩ Ioc a b = Ioc a b :=
      inter_eq_right.mpr (fun m (hm : m ∈ Ioc a b) => show m ∈ Ioi (0:ℝ) from lt_trans ha hm.1)
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioc, hsub]

theorem abs_Dz_le_q {L : ℝ} (i : ℕ) (w : Fin JJ → ℝ) {y : ℝ} (h0 : 0 ≤ vv L i y)
    (h1 : vv L i y ≤ 1) : |Dz L i w y| ≤ ∑ r, |qv L i w r| := by
  unfold Dz
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  calc |((Gm L i)⁻¹ *ᵥ w) r| * vv L i y ^ (r : ℕ) ≤ |((Gm L i)⁻¹ *ᵥ w) r| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (abs_nonneg _)
    _ = |qv L i w r| := by rw [mul_one]; rfl

theorem abs_SB_DlocIoc_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) {L : ℝ}
    (hL : 1 ≤ L) (i : ℕ) (w : Fin JJ → ℝ) {x : ℝ} (hx : 0 < x) (hxX : x ≤ Xs L i) :
    |SB c ρ (DlocIoc L i w) x| ≤
      K * (Xs L (i + 1) / x) ^ (4/5 : ℝ) * ((1 + JJ) * ∑ r, |qv L i w r|) := by
  rw [SB_DlocIoc_eq c ρ hL i w hx]
  set X := Xs L i
  set H := Hs L i
  set a := X / x
  set b := Xs L (i + 1) / x
  have hX0 : 0 < X := by linarith [one_le_Xs hL i]
  have hH0 : 0 < H := by linarith [one_le_Hs hL i]
  have ha : 0 < a := div_pos hX0 hx
  have hXs : Xs L (i + 1) = X + H := Xs_succ L i
  have hab : a ≤ b := div_le_div_of_nonneg_right (Xs_lt_succ hL i).le hx.le
  have hb1 : 1 ≤ b := by
    rw [le_div_iff₀ hx, one_mul]
    linarith [(Xs_lt_succ hL i).le]
  have hK := h.K_nonneg
  set q := qv L i w
  have hvv : ∀ m, vv L i (m * x) = (m * x - X) / H := fun m => rfl
  have hDz : ∀ m, Dz L i w (m * x) = ∑ r, q r * ((m * x - X) / H) ^ (r : ℕ) := fun m => rfl
  set φ' : ℝ → ℝ := fun m => ∑ r : Fin JJ, q r * ((r : ℕ) * ((m * x - X) / H) ^ ((r : ℕ) - 1) *
    (1 * x / H))
  have hφ : ∀ t ∈ Icc a b, HasDerivAt (fun m => Dz L i w (m * x)) (φ' t) t := by
    intro t _
    simp only [hDz, φ']
    refine HasDerivAt.fun_sum fun r _ => ?_
    refine HasDerivAt.const_mul _ ?_
    exact ((((hasDerivAt_id t).mul_const x).sub_const X).div_const H).pow (r : ℕ)
  have hφ'c : ContinuousOn φ' (Icc a b) := by
    simp only [φ']
    fun_prop
  have hvm : ∀ t ∈ Icc a b, 0 ≤ (t * x - X) / H ∧ (t * x - X) / H ≤ 1 := by
    intro t ht
    have h1 : X ≤ t * x := by
      have := ht.1; simp only [a] at this; rwa [div_le_iff₀ hx] at this
    have h2 : t * x ≤ X + H := by
      have := ht.2; simp only [b] at this; rw [le_div_iff₀ hx, hXs] at this; exact this
    exact ⟨div_nonneg (by linarith) hH0.le, (div_le_one hH0).mpr (by linarith)⟩
  have hcum : ∀ t ∈ Icc a b, |cumul c ρ a t| ≤ K * b ^ (4/5 : ℝ) := by
    intro t ht
    refine (h.cum a t ha.le ht.1).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact rpow_le_rpow (by positivity) (max_le hb1 ht.2) (by norm_num)
  refine (abs_sInt_le h.cont ha hab hφ hφ'c hcum).trans ?_
  have hφb : |Dz L i w (b * x)| ≤ ∑ r, |q r| := by
    have hbx : b * x = X + H := by simp only [b]; rw [div_mul_cancel₀ _ hx.ne', hXs]
    refine abs_Dz_le_q i w ?_ ?_
    · show 0 ≤ (b * x - X) / H
      rw [hbx]; exact div_nonneg (by linarith) hH0.le
    · show (b * x - X) / H ≤ 1
      rw [hbx, add_sub_cancel_left, div_self hH0.ne']
  have hφ'b : ∀ t ∈ Set.uIoc a b, ‖φ' t‖ ≤ JJ * (x / H) * ∑ r, |q r| := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    obtain ⟨hv0, hv1⟩ := hvm t ⟨ht.1.le, ht.2⟩
    simp only [φ', Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr : ((r : ℕ) : ℝ) ≤ JJ := by exact_mod_cast r.isLt.le
    have hp : ((t * x - X) / H) ^ ((r : ℕ) - 1) ≤ 1 := pow_le_one₀ hv0 hv1
    have hp0 : 0 ≤ ((t * x - X) / H) ^ ((r : ℕ) - 1) := pow_nonneg hv0 _
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ ((r : ℕ) : ℝ) * ((t * x - X) / H) ^ ((r : ℕ) - 1) *
      (1 * x / H) by positivity)]
    calc |q r| * (((r : ℕ) : ℝ) * ((t * x - X) / H) ^ ((r : ℕ) - 1) * (1 * x / H))
        ≤ |q r| * (JJ * 1 * (1 * x / H)) := by gcongr
      _ = JJ * (x / H) * |q r| := by ring
  have hint : ∫ t in a..b, |φ' t| ≤ JJ * ∑ r, |q r| := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t => |φ' t|) (C := JJ * (x / H) * ∑ r, |q r|) (fun t ht => by
        rw [Real.norm_eq_abs, abs_abs]; exact (Real.norm_eq_abs _).symm ▸ hφ'b t ht)
    have h2 : ∫ t in a..b, |φ' t| ≤ ‖∫ t in a..b, |φ' t|‖ := le_abs_self _
    have hba : |b - a| = H / x := by
      rw [abs_of_nonneg (by linarith)]
      simp only [a, b]
      rw [← sub_div, hXs]; ring_nf
    refine h2.trans (h1.trans (le_of_eq ?_))
    rw [hba]
    field_simp
  have hq0 : 0 ≤ ∑ r, |q r| := Finset.sum_nonneg fun r _ => abs_nonneg _
  calc K * b ^ (4/5 : ℝ) * (|Dz L i w (b * x)| + ∫ t in a..b, |φ' t|)
      ≤ K * b ^ (4/5 : ℝ) * (∑ r, |q r| + JJ * ∑ r, |q r|) := by gcongr
    _ = K * b ^ (4/5 : ℝ) * ((1 + JJ) * ∑ r, |q r|) := by ring

theorem measurable_gS (a σ β ε : ℝ) : Measurable (gS a σ β ε) := by
  unfold gS
  exact ((measurable_id.div_const a).pow_const _).max ((measurable_id.div_const a).pow_const _)

def CJ (β K ε σ : ℝ) : ℝ := 2 * K * (1 + JJ) / (1/5 - σ) + 2 * K * CG σ β ε

theorem J_sigma_le {c : ℕ → ℝ} {ρ : ℝ → ℝ} {ε β K : ℝ} (h : SM c ρ ε β K) (hβ0 : 0 ≤ β) {σ : ℝ}
    (hβσ : β < σ) (hσ5 : σ < 1/5) (hεσ : 12 * ε ≤ σ) {L : ℝ} (hL : 1 ≤ L) (i : ℕ)
    (w : Fin JJ → ℝ) :
    IntegrableOn (fun x => |SB c ρ (DlocIoc L i w) x| * x ^ (-σ)) (Ioi 0) ∧
      ∫ x in Ioi 0, |SB c ρ (DlocIoc L i w) x| * x ^ (-σ) ≤
        CJ β K ε σ * Xs L i ^ (-(3 * σ / 16)) * (Hs L i * ∑ r, |qv L i w r|) := by
  set X := Xs L i
  set H := Hs L i
  set S := ∑ r, |qv L i w r|
  set A := X ^ (1/4 : ℝ)
  have hK := h.K_nonneg
  have hε0 := h.eps_nn
  have hX1 : 1 ≤ X := one_le_Xs hL i
  have hX0 : 0 < X := by linarith
  have hH1 : 1 ≤ H := one_le_Hs hL i
  have hHX : H ≤ X := Hs_le_Xs hL i
  have hXs : Xs L (i + 1) = X + H := Xs_succ L i
  have hA0 : 0 < A := rpow_pos_of_pos hX0 _
  have hA1 : 1 ≤ A := one_le_rpow hX1 (by norm_num)
  have hAX : A ≤ X := rpow_le_self_of_one_le hX1 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => abs_nonneg _
  have hs1 : σ + ε ≤ 1 := by linarith
  have hσ0 : 0 < σ := lt_of_le_of_lt hβ0 hβσ
  have hY : Measurable (DlocIoc L i w) := measurable_DlocIoc L i w
  have hm : Measurable (fun x => |SB c ρ (DlocIoc L i w) x| * x ^ (-σ)) :=
    (measurable_SB c h.meas hY).norm.mul (measurable_id.pow_const _)
  set C1 : ℝ := K * (1 + JJ) * S * (2 * X) ^ (4/5 : ℝ)
  have hC1 : 0 ≤ C1 := by positivity
  have hp1 : ∀ x ∈ Ioc 0 A, |SB c ρ (DlocIoc L i w) x| * x ^ (-σ) ≤ C1 * x ^ (-(4/5 : ℝ) - σ) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hb := abs_SB_DlocIoc_le h hL i w hx0 (hx.2.trans hAX)
    have h2 : (Xs L (i + 1) / x) ^ (4/5 : ℝ) ≤ (2 * X) ^ (4/5 : ℝ) * x ^ (-(4/5 : ℝ)) := by
      rw [rpow_neg hx0.le, ← div_eq_mul_inv, ← div_rpow (by positivity) hx0.le]
      exact rpow_le_rpow (div_nonneg (by rw [hXs]; linarith) hx0.le)
        (div_le_div_of_nonneg_right (by rw [hXs]; linarith) hx0.le) (by norm_num)
    calc |SB c ρ (DlocIoc L i w) x| * x ^ (-σ)
        ≤ (K * (Xs L (i + 1) / x) ^ (4/5 : ℝ) * ((1 + JJ) * S)) * x ^ (-σ) := by gcongr
      _ ≤ (K * ((2 * X) ^ (4/5 : ℝ) * x ^ (-(4/5 : ℝ))) * ((1 + JJ) * S)) * x ^ (-σ) := by gcongr
      _ = C1 * (x ^ (-(4/5 : ℝ)) * x ^ (-σ)) := by simp only [C1]; ring
      _ = C1 * x ^ (-(4/5 : ℝ) - σ) := by rw [← rpow_add hx0]; ring_nf
  have hr1 : -1 < -(4/5 : ℝ) - σ := by linarith
  have hG1 : IntegrableOn (fun x => C1 * x ^ (-(4/5 : ℝ) - σ)) (Ioc 0 A) :=
    (integrableOn_Ioc_rpow hA0.le hr1).const_mul _
  have i1 : IntegrableOn (fun x => |SB c ρ (DlocIoc L i w) x| * x ^ (-σ)) (Ioc 0 A) := by
    refine hG1.mono' hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (rpow_nonneg hx.1.le _))]
    exact hp1 x hx
  have b1 : ∫ x in Ioc 0 A, |SB c ρ (DlocIoc L i w) x| * x ^ (-σ) ≤
      2 * K * (1 + JJ) / (1/5 - σ) * X ^ (-(3 * σ / 16)) * (H * S) := by
    refine (setIntegral_mono_on i1 hG1 measurableSet_Ioc hp1).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_Ioc_rpow hA0.le hr1]
    have e1 : -(4/5 : ℝ) - σ + 1 = 1/5 - σ := by ring
    rw [e1]
    have hpos : 0 < 1/5 - σ := by linarith
    have hA : A ^ (1/5 - σ) = X ^ ((1/5 - σ) / 4) := by
      simp only [A]; rw [← rpow_mul hX0.le]; ring_nf
    have h2X : (2 * X) ^ (4/5 : ℝ) ≤ 2 * X ^ (4/5 : ℝ) := by
      rw [mul_rpow (by norm_num) hX0.le]
      gcongr
      calc (2:ℝ) ^ (4/5 : ℝ) ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have hHe : H = X ^ (22/25 : ℝ) := rfl
    have hexp : X ^ (4/5 : ℝ) * X ^ ((1/5 - σ) / 4) ≤ X ^ (22/25 : ℝ) * X ^ (-(3 * σ / 16)) := by
      rw [← rpow_add hX0, ← rpow_add hX0]
      exact rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXp : 0 ≤ X ^ ((1/5 - σ) / 4) := by positivity
    calc C1 * (A ^ (1/5 - σ) / (1/5 - σ))
        = K * (1 + JJ) * S / (1/5 - σ) * ((2 * X) ^ (4/5 : ℝ) * X ^ ((1/5 - σ) / 4)) := by
          rw [hA]; simp only [C1]; ring
      _ ≤ K * (1 + JJ) * S / (1/5 - σ) * (2 * X ^ (4/5 : ℝ) * X ^ ((1/5 - σ) / 4)) := by gcongr
      _ = 2 * (K * (1 + JJ) * S / (1/5 - σ)) * (X ^ (4/5 : ℝ) * X ^ ((1/5 - σ) / 4)) := by ring
      _ ≤ 2 * (K * (1 + JJ) * S / (1/5 - σ)) * (X ^ (22/25 : ℝ) * X ^ (-(3 * σ / 16))) := by
          gcongr
      _ = _ := by rw [hHe]; ring
  set C0 : ℝ := S * X ^ (-σ) * (2 * X / A) ^ (σ + ε)
  have hC0 : 0 ≤ C0 := by positivity
  have hp2 : ∀ y, |DlocIoc L i w y| * y ^ (-σ) * gS A σ β ε y ≤
      (Ioc X (Xs L (i + 1))).indicator (fun _ => C0) y := by
    intro y
    by_cases hy : y ∈ Ioc X (Xs L (i + 1))
    · rw [indicator_of_mem hy]
      have hy0 : 0 < y := hX0.trans hy.1
      have hv := vv_mem hL hy.1.le hy.2
      have hD : |DlocIoc L i w y| ≤ S := by
        unfold DlocIoc; rw [indicator_of_mem hy]
        exact abs_Dz_le_q i w hv.1 hv.2
      have hy1 : 1 ≤ y / A := by rw [le_div_iff₀ hA0, one_mul]; linarith [hy.1]
      have hy2 : y / A ≤ 2 * X / A := by
        refine div_le_div_of_nonneg_right ?_ hA0.le
        have := hy.2; rw [hXs] at this; linarith
      have hg : gS A σ β ε y ≤ (2 * X / A) ^ (σ + ε) := by
        unfold gS
        refine max_le ?_ ?_
        · calc (y / A) ^ (σ - β) ≤ (y / A) ^ (σ + ε) :=
                rpow_le_rpow_of_exponent_le hy1 (by linarith)
            _ ≤ _ := rpow_le_rpow (by linarith) hy2 (by linarith)
        · exact rpow_le_rpow (by linarith) hy2 (by linarith)
      have hyσ : y ^ (-σ) ≤ X ^ (-σ) := rpow_le_rpow_of_nonpos hX0 hy.1.le (by linarith)
      have hg0 : 0 ≤ gS A σ β ε y := gS_nonneg A σ β ε hy0.le hA0.le
      calc |DlocIoc L i w y| * y ^ (-σ) * gS A σ β ε y ≤ S * X ^ (-σ) * (2 * X / A) ^ (σ + ε) := by
            gcongr
      _ = C0 := rfl
    · rw [indicator_of_notMem hy]
      unfold DlocIoc; rw [indicator_of_notMem hy]; simp
  have hm2 : Measurable (fun y => |DlocIoc L i w y| * y ^ (-σ) * gS A σ β ε y) :=
    (hY.norm.mul (measurable_id.pow_const _)).mul (measurable_gS A σ β ε)
  have hIc : Integrable ((Ioc X (Xs L (i + 1))).indicator (fun _ => C0)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have i2' : IntegrableOn (fun y => |DlocIoc L i w y| * y ^ (-σ) * gS A σ β ε y) (Ioi 0) := by
    refine hIc.integrableOn.mono' hm2.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hp2 y
    · by_cases hy : 0 ≤ y
      · exact mul_nonneg (mul_nonneg (abs_nonneg _) (rpow_nonneg hy _)) (gS_nonneg A σ β ε hy hA0.le)
      · have : y ∉ Ioc X (Xs L (i + 1)) := fun h' => hy (hX0.le.trans h'.1.le)
        unfold DlocIoc; rw [indicator_of_notMem this]; simp
  obtain ⟨i2, b2⟩ := SB_int_le h hβ0 hβσ hs1 hA0 hY i2'
  have hsub : Ioi (0:ℝ) ∩ Ioc X (Xs L (i + 1)) = Ioc X (Xs L (i + 1)) :=
    inter_eq_right.mpr fun y (hy : y ∈ Ioc X (Xs L (i + 1))) => show y ∈ Ioi (0:ℝ) from hX0.trans hy.1
  have b2' : ∫ y in Ioi 0, |DlocIoc L i w y| * y ^ (-σ) * gS A σ β ε y ≤ C0 * H := by
    refine (setIntegral_mono i2' hIc.integrableOn hp2).trans (le_of_eq ?_)
    rw [setIntegral_indicator measurableSet_Ioc, hsub, setIntegral_const, smul_eq_mul,
      volume_real_Ioc_of_le (Xs_lt_succ hL i).le, hXs]
    ring
  have b2'' : K * CG σ β ε * (C0 * H) ≤ 2 * K * CG σ β ε * X ^ (-(3 * σ / 16)) * (H * S) := by
    have hCG : 0 ≤ CG σ β ε := by
      unfold CG
      have : 0 < σ - β := by linarith
      have : 0 < σ + ε := by linarith
      positivity
    have h2A : 2 * X / A = 2 * X ^ (3/4 : ℝ) := by
      simp only [A]
      rw [mul_div_assoc, div_eq_mul_inv, ← rpow_neg_one, ← rpow_mul hX0.le]
      congr 1
      nth_rewrite 1 [← rpow_one X]
      rw [← rpow_add hX0]; norm_num
    have hpow : (2 * X / A) ^ (σ + ε) ≤ 2 * X ^ (3/4 * (σ + ε)) := by
      rw [h2A, mul_rpow (by norm_num) (by positivity), ← rpow_mul hX0.le]
      gcongr
      calc (2:ℝ) ^ (σ + ε) ≤ 2 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 2 := rpow_one 2
    have hexp : X ^ (-σ) * X ^ (3/4 * (σ + ε)) ≤ X ^ (-(3 * σ / 16)) := by
      rw [← rpow_add hX0]
      exact rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc K * CG σ β ε * (C0 * H)
        = K * CG σ β ε * H * S * X ^ (-σ) * (2 * X / A) ^ (σ + ε) := by simp only [C0]; ring
      _ ≤ K * CG σ β ε * H * S * X ^ (-σ) * (2 * X ^ (3/4 * (σ + ε))) := by gcongr
      _ = 2 * K * CG σ β ε * H * S * (X ^ (-σ) * X ^ (3/4 * (σ + ε))) := by ring
      _ ≤ 2 * K * CG σ β ε * H * S * X ^ (-(3 * σ / 16)) := by gcongr
      _ = _ := by ring
  have hsplit : Ioi (0:ℝ) = Ioc 0 A ∪ Ioi A := (Ioc_union_Ioi_eq_Ioi hA0.le).symm
  refine ⟨by rw [hsplit]; exact i1.union i2, ?_⟩
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  have := add_le_add b1 (b2.trans ((mul_le_mul_of_nonneg_left b2' (by
    unfold CG
    have : 0 < σ - β := by linarith
    have : 0 < σ + ε := by linarith
    positivity)).trans b2''))
  refine this.trans (le_of_eq ?_)
  unfold CJ
  ring

end Selberg.Positive
