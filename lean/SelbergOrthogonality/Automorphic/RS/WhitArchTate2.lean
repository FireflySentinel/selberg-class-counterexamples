module

public import SelbergOrthogonality.Automorphic.Arch.RSUnif
public import SelbergOrthogonality.Automorphic.RS.WhitArchTate

@[expose] public section

noncomputable section

open MeasureTheory Finset Matrix Filter Topology
open scoped ENNReal ContDiff

namespace Selberg.Automorphic.Arch

open Selberg.Automorphic.Measure

variable {r : ℕ}

theorem exists_A_of_G {P : Polynomial ℂ} {G Ψ : ℂ → ℂ}
    (hΨ : ∀ s : ℂ, 1 < s.re → G s = P.eval s * Ψ s) :
    ∃ A' : ℂ → ℂ, (∀ s, (P ^ 2).eval s * A' s = P.eval s * G s) ∧
      ∀ s : ℂ, 1 < s.re → A' s = Ψ s := by
  refine ⟨fun s => if 1 < s.re then Ψ s else G s / P.eval s, fun s => ?_, fun s hs => ?_⟩
  · simp only [Polynomial.eval_pow]
    split_ifs with hs
    · rw [hΨ s hs]
      ring
    · by_cases h0 : P.eval s = 0
      · simp [h0]
      · field_simp
  · simp only [hs, ↓reduceIte]

section Nrm

variable {n : ℕ}

theorem abs_le_nrm1 (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) : |X a b| ≤ nrm1 X :=
  (single_le_sum (f := fun b => |X a b|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
    (single_le_sum (f := fun a => ∑ b, |X a b|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ a))

theorem nrm1_add_le (X Y : Matrix (Fin n) (Fin n) ℝ) : nrm1 (X + Y) ≤ nrm1 X + nrm1 Y := by
  simp only [nrm1, ← sum_add_distrib]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => by simpa using abs_add_le (X a b) (Y a b)

theorem nrm1_neg (X : Matrix (Fin n) (Fin n) ℝ) : nrm1 (-X) = nrm1 X := by
  simp [nrm1]

theorem nrm1_sub_le (X Y : Matrix (Fin n) (Fin n) ℝ) : nrm1 (X - Y) ≤ nrm1 X + nrm1 Y := by
  rw [sub_eq_add_neg]
  exact (nrm1_add_le _ _).trans (by rw [nrm1_neg])

theorem nrm1_mul_le (X Y : Matrix (Fin n) (Fin n) ℝ) : nrm1 (X * Y) ≤ nrm1 X * nrm1 Y := by
  calc nrm1 (X * Y) ≤ ∑ a, ∑ b, ∑ c, |X a c| * |Y c b| := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        rw [mul_apply]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ = ∑ a, ∑ c, |X a c| * ∑ b, |Y c b| := by
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ a, ∑ c, |X a c| * nrm1 Y := by
        refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
        exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun c => ∑ b, |Y c b|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ c)) (abs_nonneg _)
    _ = nrm1 X * nrm1 Y := by simp only [nrm1, sum_mul]

theorem nrm1_single_le (a b : Fin n) : nrm1 (single a b (1 : ℝ)) ≤ 1 := by
  calc nrm1 (single a b (1 : ℝ)) = ∑ i, ∑ j, single a b (1 : ℝ) i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [single_apply]
        split_ifs <;> simp
    _ = 1 := by simp [single_apply, ite_and]
    _ ≤ 1 := le_rfl

theorem nrm1_Ad_le (k : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    nrm1 (Ad k X) ≤ nrm1 ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * nrm1 X *
      nrm1 (k : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Ad]
  refine (nrm1_mul_le _ _).trans (mul_le_mul_of_nonneg_right (nrm1_mul_le _ _) (nrm1_nonneg _))

theorem one_le_nrm1_inv_mul (k : GL (Fin n) ℝ) (hn : 0 < n) :
    1 ≤ nrm1 ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      nrm1 (k : Matrix (Fin n) (Fin n) ℝ) := by
  have h := nrm1_mul_le ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    (k : Matrix (Fin n) (Fin n) ℝ)
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at h
  refine le_trans ?_ h
  have := abs_le_nrm1 (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, hn⟩ ⟨0, hn⟩
  simpa using this

theorem abs_prod_sub_prod_le {M δ : ℝ} (hM : 1 ≤ M) :
    ∀ {m : ℕ} (a b : Fin m → ℝ), (∀ q, |a q| ≤ M) → (∀ q, |b q| ≤ M) →
      (∀ q, |a q - b q| ≤ δ) → |∏ q, a q - ∏ q, b q| ≤ m * δ * M ^ m
  | 0, a, b, _, _, _ => by simp
  | m + 1, a, b, ha, hb, hab => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hab 0)
    have ih := abs_prod_sub_prod_le hM (fun q => a q.succ) (fun q => b q.succ)
      (fun q => ha q.succ) (fun q => hb q.succ) (fun q => hab q.succ)
    have hA : |∏ q : Fin m, a q.succ| ≤ M ^ m := by
      rw [Finset.abs_prod]
      calc ∏ q : Fin m, |a q.succ| ≤ ∏ _q : Fin m, M :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun q _ => ha q.succ
        _ = M ^ m := by simp
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpow : M ^ m ≤ M ^ (m + 1) := pow_le_pow_right₀ hM (Nat.le_succ m)
    have e : a 0 * ∏ q : Fin m, a q.succ - b 0 * ∏ q : Fin m, b q.succ =
        (a 0 - b 0) * ∏ q : Fin m, a q.succ + b 0 * (∏ q : Fin m, a q.succ - ∏ q : Fin m, b q.succ) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |a 0 - b 0| * |∏ q : Fin m, a q.succ| ≤ δ * M ^ (m + 1) :=
      mul_le_mul (hab 0) (hA.trans hpow) (abs_nonneg _) hδ
    have h2 : |b 0| * |∏ q : Fin m, a q.succ - ∏ q : Fin m, b q.succ| ≤ M * (m * δ * M ^ m) :=
      mul_le_mul (hb 0) ih (abs_nonneg _) hM0
    have e2 : M * (m * δ * M ^ m) = m * δ * M ^ (m + 1) := by ring
    push_cast
    nlinarith

end Nrm

section UBar

theorem uBarN_add (a b : Fin r → ℝ) : uBarN (a + b) = uBarN a + uBarN b := by
  ext i j
  simp only [uBarN, Matrix.of_apply, Matrix.add_apply]
  split_ifs
  · induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  · simp

theorem uBarN_smul (t : ℝ) (y : Fin r → ℝ) : uBarN (t • y) = t • uBarN y := by
  ext i j
  simp only [uBarN, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  · simp

theorem uBar_mul (a b : Fin r → ℝ) : uBar a * uBar b = uBar (a + b) := by
  apply Units.ext
  show (1 + uBarN a) * (1 + uBarN b) = 1 + uBarN (a + b)
  rw [add_mul, one_mul, mul_add, mul_one, uBarN_mul, uBarN_add]
  abel

theorem coe_uBar (y : Fin r → ℝ) :
    ((uBar y : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = 1 + uBarN y := rfl

theorem expGL_uBarN (t : ℝ) (y : Fin r → ℝ) : expGL (t • uBarN y) = uBar (t • y) := by
  apply Units.ext
  rw [Cusp.expGL_val, KirLie.exp_sq_zero (by rw [smul_mul_smul_comm, uBarN_mul, smul_zero]),
    coe_uBar, uBarN_smul]

theorem hasDerivAt_uBar {G : GL (Fin (r + 1)) ℝ → ℂ} (hG : Smooth G) (x : GL (Fin (r + 1)) ℝ)
    (y : Fin r → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => G (x * uBar (t • y))) (R (uBarN y) G (x * uBar (t₀ • y))) t₀ := by
  have h := hasDerivAt_R hG (uBarN y) (x * uBar (t₀ • y))
  rw [← R_eq hG] at h
  have h0 : HasDerivAt (fun t : ℝ => G (x * uBar (t₀ • y) * expGL (t • uBarN y)))
      (R (uBarN y) G (x * uBar (t₀ • y))) (t₀ - t₀) := by
    rw [sub_self]
    exact h
  refine (HasDerivAt.comp_sub_const t₀ t₀ h0).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  simp only
  rw [expGL_uBarN, mul_assoc, uBar_mul, ← add_smul, add_sub_cancel]

theorem coe_uBar_inv (y : Fin r → ℝ) :
    (((uBar y)⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = 1 - uBarN y := by
  show 1 + uBarN (-y) = 1 - uBarN y
  rw [uBarN_neg, sub_eq_add_neg]

theorem Ad_uBar_sub (y : Fin r → ℝ) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    Ad (uBar y) X - X = X * uBarN y - uBarN y * X - uBarN y * X * uBarN y := by
  rw [Ad, coe_uBar_inv, coe_uBar]
  noncomm_ring

theorem nrm1_uBarN_le (y : Fin r → ℝ) : nrm1 (uBarN y) ≤ (r + 1) ^ 2 * ‖y‖ := by
  have h : ∀ i j, |uBarN y i j| ≤ ‖y‖ := by
    intro i j
    simp only [uBarN, Matrix.of_apply]
    split_ifs
    · induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        rw [Fin.snoc_castSucc, ← Real.norm_eq_abs]
        exact norm_le_pi_norm y j
    · simp
  calc nrm1 (uBarN y) ≤ ∑ _i : Fin (r + 1), ∑ _j : Fin (r + 1), ‖y‖ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = (r + 1) ^ 2 * ‖y‖ := by simp; ring

theorem nrm1_Ad_uBar_sub_le {y : Fin r → ℝ} (hy : ‖y‖ ≤ 1) {X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hX : nrm1 X ≤ 1) :
    nrm1 (Ad (uBar y) X - X) ≤ ((r + 1) ^ 2 * (2 + (r + 1) ^ 2)) * ‖y‖ := by
  set k := nrm1 (uBarN y)
  have hk := nrm1_uBarN_le y
  have hk0 : 0 ≤ k := nrm1_nonneg _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hX0 : 0 ≤ nrm1 X := nrm1_nonneg _
  have hK : k ≤ (r + 1) ^ 2 := hk.trans (by nlinarith)
  rw [Ad_uBar_sub]
  have h1 := nrm1_mul_le X (uBarN y)
  have h2 := nrm1_mul_le (uBarN y) X
  have h3 := nrm1_mul_le (uBarN y * X) (uBarN y)
  have h4 := nrm1_sub_le (X * uBarN y - uBarN y * X) (uBarN y * X * uBarN y)
  have h5 := nrm1_sub_le (X * uBarN y) (uBarN y * X)
  have h6 : nrm1 (X * uBarN y) ≤ k := h1.trans (by nlinarith)
  have h7 : nrm1 (uBarN y * X) ≤ k := h2.trans (by nlinarith)
  have h8 : nrm1 (uBarN y * X * uBarN y) ≤ k * k := h3.trans (by nlinarith [nrm1_nonneg (uBarN y * X)])
  have hr : (0 : ℝ) ≤ (r + 1) ^ 2 := by positivity
  nlinarith

end UBar

section KirW

theorem continuous_blk_iw : Continuous fun p : (Fin r → ℝ) × Ksub r => blkGL r 1 (iwPt p) :=
  (continuous_blkGL r 1).comp (continuous_iwPt r)

theorem kirN_add_le (V V' : GL (Fin (r + 1)) ℝ → ℂ) : kirN (V + V') ≤ kirN V + kirN V' :=
  eLpNorm_add_le (by norm_num)

theorem kirN_sub_le (V V' : GL (Fin (r + 1)) ℝ → ℂ) : kirN (V - V') ≤ kirN V + kirN V' :=
  eLpNorm_sub_le (by norm_num)

theorem kirN_le_of_pt {ι : Type*} (s : Finset ι) {V : GL (Fin (r + 1)) ℝ → ℂ}
    {U : ι → GL (Fin (r + 1)) ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c) (hV : Continuous V)
    (hU : ∀ i, Continuous (U i)) (h : ∀ x, ‖V x‖ ≤ c * ∑ i ∈ s, ‖U i x‖) :
    kirN V ≤ ENNReal.ofReal c * ∑ i ∈ s, kirN (U i) := by
  have h1 : kirN V ≤ eLpNorm (c • ∑ i ∈ s,
      fun p : (Fin r → ℝ) × Ksub r => ‖U i (blkGL r 1 (iwPt p))‖) 2 (muR r) := by
    refine eLpNorm_mono (hV.comp continuous_blk_iw).aestronglyMeasurable fun p => ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (sum_nonneg fun _ _ => norm_nonneg _))]
    exact h _
  refine h1.trans ?_
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  refine mul_le_mul_right ((eLpNorm_sum_le (by norm_num)).trans (sum_le_sum fun i _ => ?_)) _
  exact (eLpNorm_norm (fun p : (Fin r → ℝ) × Ksub r => U i (blkGL r 1 (iwPt p)))
    ((hU i).comp continuous_blk_iw).aestronglyMeasurable).le

theorem Mw_ofFn {m : ℕ} (X : Fin m → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    Mw (List.ofFn X) = ∏ q, nrm1 (X q) := by
  rw [Mw, List.map_ofFn, List.prod_ofFn]
  rfl

theorem norm_Rw_le {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (u : Wl r)
    (x : GL (Fin (r + 1)) ℝ) :
    ‖Rw u V x‖ ≤ Mw u * ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1), ‖Rw (eWord π) V x‖ := by
  have hMw : Mw u = ∏ q : Fin u.length, nrm1 (u.get q) := by
    conv_lhs => rw [← List.ofFn_get u]
    exact Mw_ofFn _
  have e : Rw u V = Rw (List.ofFn u.get) V := by rw [List.ofFn_get]
  rw [e, Rw_expand hV, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun π _ => ?_)
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, hMw]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun q _ => abs_le_nrm1 _ _ _) (norm_nonneg _)

theorem kirN_rTr_Rw_le {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (u : Wl r)
    (g : GL (Fin (r + 1)) ℝ) :
    kirN (rTr g (Rw u V)) ≤ ENNReal.ofReal (Mw u) *
      ∑ π : Fin u.length → Fin (r + 1) × Fin (r + 1), kirN (rTr g (Rw (eWord π) V)) :=
  kirN_le_of_pt _ (Mw_nonneg u) (smooth_rTr (smooth_Rw hV u) g).continuous
    (fun _ => (smooth_rTr (smooth_Rw hV _) g).continuous) fun x => norm_Rw_le hV u (x * g)

def BT (L : ℕ) (F : GL (Fin (r + 1)) ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ g : GL (Fin (r + 1)) ℝ, ∑ w ∈ eW r L, kirN (rTr g (Rw w F))

theorem sum_le_BT (L : ℕ) (F : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin (r + 1)) ℝ) :
    ∑ w ∈ eW r L, kirN (rTr g (Rw w F)) ≤ BT L F :=
  le_iSup (fun g => ∑ w ∈ eW r L, kirN (rTr g (Rw w F))) g

theorem sum_kirN_le_BT (L : ℕ) (F : GL (Fin (r + 1)) ℝ → ℂ) :
    ∑ w ∈ eW r L, kirN (Rw w F) ≤ BT L F := by
  simpa [rTr_one] using sum_le_BT L F 1

theorem eW_mono {L L' : ℕ} (h : L ≤ L') : eW r L ⊆ eW r L' := by
  intro e he
  simp only [eW, Finset.mem_biUnion, Finset.mem_range] at he ⊢
  obtain ⟨n, hn, he⟩ := he
  exact ⟨n, by omega, he⟩

theorem exists_of_mem_eW {L : ℕ} {w : Wl r} (hw : w ∈ eW r L) :
    ∃ n, n ≤ L ∧ ∃ π : Fin n → Fin (r + 1) × Fin (r + 1), eWord π = w := by
  simp only [eW, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and] at hw
  obtain ⟨n, hn, π, rfl⟩ := hw
  exact ⟨n, by omega, π, rfl⟩

theorem BT_mono {L L' : ℕ} (h : L ≤ L') (F : GL (Fin (r + 1)) ℝ → ℂ) : BT L F ≤ BT L' F :=
  iSup_mono fun _ => Finset.sum_le_sum_of_subset (eW_mono h)

theorem kirN_rTr_word_le_BT {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (u : Wl r) {L : ℕ}
    (hu : u.length ≤ L) (g : GL (Fin (r + 1)) ℝ) :
    kirN (rTr g (Rw u V)) ≤ ENNReal.ofReal (Mw u) * BT L V :=
  (kirN_rTr_Rw_le hV u g).trans (mul_le_mul_right
    ((sum_eWord_le (fun e => kirN (rTr g (Rw e V))) hu).trans (sum_le_BT L V g)) _)

theorem BT_ne_top {ε : ℂ} {c : ℕ → ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : KClass ε c F) (L : ℕ) :
    BT L F ≠ ⊤ := by
  choose B hB hle using hF.fin
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun w _ => hB w)
    (iSup_le fun g => sum_le_sum fun w _ => hle w g)

theorem casR_sub {V V' : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (hV' : Smooth V') (k : ℕ) :
    casR k (V - V') = casR k V - casR k V' := by
  simp only [casR, Rw_sub hV hV', Finset.sum_sub_distrib]

theorem smooth_sub' {V V' : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (hV' : Smooth V') :
    Smooth (V - V') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ V']
  exact smooth_add hV (smooth_smul _ hV')

theorem whit_sub' {ε : ℂ} {V V' : GL (Fin (r + 1)) ℝ → ℂ} (h : Whit ε V) (h' : Whit ε V') :
    Whit ε (V - V') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ V']
  exact whit_add h (whit_smul _ h')

theorem KClass.sub {ε : ℂ} {c : ℕ → ℂ} {F F' : GL (Fin (r + 1)) ℝ → ℂ} (h : KClass ε c F)
    (h' : KClass ε c F') : KClass ε c (F - F') where
  smooth := smooth_sub' h.smooth h'.smooth
  whit := whit_sub' h.whit h'.whit
  zeig k h1 h2 := by rw [casR_sub h.smooth h'.smooth, h.zeig k h1 h2, h'.zeig k h1 h2, smul_sub]
  fin w := by
    obtain ⟨B, hB, hle⟩ := h.fin w
    obtain ⟨B', hB', hle'⟩ := h'.fin w
    refine ⟨B + B', ENNReal.add_ne_top.mpr ⟨hB, hB'⟩, fun g => ?_⟩
    rw [Rw_sub h.smooth h'.smooth, rTr_sub]
    exact (kirN_sub_le _ _).trans (add_le_add (hle g) (hle' g))

theorem rTr_mul (g k : GL (Fin (r + 1)) ℝ) (V : GL (Fin (r + 1)) ℝ → ℂ) :
    rTr g (rTr k V) = rTr (g * k) V := by
  funext x
  simp [rTr, mul_assoc]

theorem KClass.tr {ε : ℂ} {c : ℕ → ℂ} {F : GL (Fin (r + 1)) ℝ → ℂ} (h : KClass ε c F)
    (k : GL (Fin (r + 1)) ℝ) : KClass ε c (rTr k F) where
  smooth := smooth_rTr h.smooth k
  whit := whit_rTr h.whit k
  zeig := zeig_rTr h.smooth h.zeig k
  fin w := by
    choose B hB hle using h.fin
    refine ⟨ENNReal.ofReal (Mw (w.map (Ad k))) * ∑ π : Fin (w.map (Ad k)).length →
      Fin (r + 1) × Fin (r + 1), B (eWord π),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun π _ => hB _),
      fun g => ?_⟩
    rw [Rw_rTr, rTr_mul]
    exact (kirN_rTr_Rw_le h.smooth _ _).trans (mul_le_mul_right (sum_le_sum fun π _ => hle _ _) _)

def bet (k : GL (Fin (r + 1)) ℝ) : ℝ :=
  nrm1 ((k⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) *
    nrm1 (k : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)

theorem Mw_map_Ad_le {L : ℕ} {w : Wl r} (hw : w ∈ eW r L) (k : GL (Fin (r + 1)) ℝ) :
    Mw (w.map (Ad k)) ≤ bet k ^ L := by
  obtain ⟨n, hn, π, rfl⟩ := exists_of_mem_eW hw
  have h1 : 1 ≤ bet k := one_le_nrm1_inv_mul k (Nat.succ_pos r)
  rw [eWord, List.map_ofFn, Mw_ofFn]
  calc ∏ q, nrm1 ((Ad k ∘ fun q => single (π q).1 (π q).2 (1 : ℝ)) q) ≤ ∏ _q : Fin n, bet k := by
        refine Finset.prod_le_prod₀ (fun _ _ => nrm1_nonneg _) fun q _ => ?_
        refine (nrm1_Ad_le k _).trans ?_
        have := nrm1_single_le (π q).1 (π q).2
        have h0 := nrm1_nonneg ((k⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
        have h0' := nrm1_nonneg (k : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
        rw [bet]
        nlinarith [mul_nonneg h0 h0']
    _ = bet k ^ n := by simp
    _ ≤ bet k ^ L := pow_le_pow_right₀ h1 hn

theorem BT_rTr_le {V : GL (Fin (r + 1)) ℝ → ℂ} (hV : Smooth V) (L : ℕ)
    (k : GL (Fin (r + 1)) ℝ) :
    BT L (rTr k V) ≤ (eW r L).card * (ENNReal.ofReal (bet k ^ L) * BT L V) := by
  refine iSup_le fun g => ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
  obtain ⟨n, hn, π, rfl⟩ := exists_of_mem_eW hw
  rw [Rw_rTr, rTr_mul]
  refine (kirN_rTr_word_le_BT hV _ (L := L) (by simpa [eWord] using hn) _).trans ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Mw_map_Ad_le hw k)) _

theorem bet_nonneg (k : GL (Fin (r + 1)) ℝ) : 0 ≤ bet k :=
  mul_nonneg (nrm1_nonneg _) (nrm1_nonneg _)

theorem nrm1_one (n : ℕ) : nrm1 (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  simp [nrm1, Matrix.one_apply, apply_ite]

theorem bet_uBar_le (y : Fin r → ℝ) :
    bet (uBar y) ≤ (((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * ‖y‖) ^ 2 := by
  have h0 : nrm1 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ≤ (r : ℝ) + 1 := by
    rw [nrm1_one]
    norm_num
  have h1 : nrm1 ((uBar y : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ≤
      ((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * ‖y‖ := by
    rw [coe_uBar]
    exact (nrm1_add_le _ _).trans (add_le_add h0 (nrm1_uBarN_le y))
  have h2 : nrm1 (((uBar y)⁻¹ : GL (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) ≤
      ((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * ‖y‖ := by
    rw [coe_uBar_inv]
    exact (nrm1_sub_le _ _).trans (add_le_add h0 (nrm1_uBarN_le y))
  rw [bet, sq]
  exact mul_le_mul h2 h1 (nrm1_nonneg _) (by positivity)

theorem bet_uBar_pow_le {y : Fin r → ℝ} {R : ℝ} (hy : ‖y‖ ≤ R) (L : ℕ) :
    bet (uBar y) ^ L ≤ ((((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * R) ^ 2) ^ L := by
  have h0 : (0 : ℝ) ≤ ((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * ‖y‖ := by positivity
  have h2 : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by positivity
  have h1 : ((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * ‖y‖ ≤ ((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * R :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hy h2)
  exact pow_le_pow_left₀ (bet_nonneg _) ((bet_uBar_le y).trans (pow_le_pow_left₀ h0 h1 2)) L

end KirW

section Cont

theorem sq_eLpNorm {Y : Type*} [MeasurableSpace Y] (m : Measure Y) {h : Y → ℂ}
    (hh : AEStronglyMeasurable h m) : eLpNorm h 2 m ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 ∂m := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hh
  simpa [ENNReal.rpow_two] using this

theorem eLpNorm_le_of_ftc {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : X → ℂ} {f : X → ℝ → ℂ} (hFm : AEStronglyMeasurable F μ)
    (hF : ∀ x, F x = ∫ t in (0 : ℝ)..1, f x t) (hf : Measurable (Function.uncurry f))
    {B : ℝ≥0∞} (hB : ∀ t ∈ Set.Ioc (0 : ℝ) 1, eLpNorm (fun x => f x t) 2 μ ≤ B) :
    eLpNorm F 2 μ ≤ B := by
  have hν : (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  have hν0 : volume.restrict (Set.Ioc (0 : ℝ) 1) ≠ 0 := by
    intro h
    rw [h] at hν
    simp at hν
  have hfx : ∀ x, Measurable (f x) := fun x => hf.comp measurable_prodMk_left
  have hpt : ∀ x, ‖F x‖ₑ ≤ eLpNorm (f x) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro x
    rw [hF x, intervalIntegral.integral_of_le zero_le_one]
    calc ‖∫ t in Set.Ioc (0 : ℝ) 1, f x t‖ₑ
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖f x t‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖f x t‖ₑ * ‖(fun _ : ℝ => (1 : ℂ)) t‖ₑ := by simp
      _ ≤ eLpNorm (f x) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) *
            eLpNorm (fun _ : ℝ => (1 : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          lint_mul_le (hfx x).aestronglyMeasurable aestronglyMeasurable_const
      _ = eLpNorm (f x) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          rw [eLpNorm_const _ two_ne_zero hν0, hν]
          simp
  have h2 : eLpNorm F 2 μ ^ 2 ≤ B ^ 2 := by
    rw [sq_eLpNorm μ hFm]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ x, eLpNorm (f x) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) ^ 2 ∂μ :=
          lintegral_mono fun x => pow_le_pow_left₀ zero_le (hpt x) 2
      _ = ∫⁻ x, (∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖f x t‖ₑ ^ 2) ∂μ :=
          lintegral_congr fun x => sq_eLpNorm _ (hfx x).aestronglyMeasurable
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, (∫⁻ x, ‖f x t‖ₑ ^ 2 ∂μ) :=
          lintegral_lintegral_swap ((hf.enorm.pow_const 2).aemeasurable)
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, eLpNorm (fun x => f x t) 2 μ ^ 2 :=
          lintegral_congr fun t =>
            (sq_eLpNorm μ (hf.comp measurable_prodMk_right).aestronglyMeasurable).symm
      _ ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, B ^ 2 :=
          setLIntegral_mono' measurableSet_Ioc fun t ht => pow_le_pow_left₀ zero_le (hB t ht) 2
      _ = B ^ 2 := by rw [lintegral_const, hν, mul_one]
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)
  rwa [ENNReal.pow_rpow_inv_natCast two_ne_zero, ENNReal.pow_rpow_inv_natCast two_ne_zero] at h3

end Cont

section UDiff

def Kc (r : ℕ) : ℝ := ((r : ℝ) + 1) ^ 2 * (2 + ((r : ℝ) + 1) ^ 2)

theorem Kc_nonneg (r : ℕ) : 0 ≤ Kc r := by
  unfold Kc
  positivity

theorem Mw_eWord_le {n : ℕ} (π : Fin n → Fin (r + 1) × Fin (r + 1)) : Mw (eWord π) ≤ 1 := by
  rw [eWord, Mw_ofFn]
  exact Finset.prod_le_one₀ (fun _ _ => nrm1_nonneg _) fun q _ => nrm1_single_le _ _

theorem norm_T1_le {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) {n : ℕ}
    (π : Fin n → Fin (r + 1) × Fin (r + 1)) {y : Fin r → ℝ} (hy : ‖y‖ ≤ 1)
    (x : GL (Fin (r + 1)) ℝ) :
    ‖Rw ((eWord π).map (Ad (uBar y))) F x - Rw (eWord π) F x‖ ≤
      (n * (Kc r * ‖y‖) * (1 + Kc r) ^ n) *
        ∑ p : Fin n → Fin (r + 1) × Fin (r + 1), ‖Rw (eWord p) F x‖ := by
  set E : Fin n → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun q => single (π q).1 (π q).2 1
  have h1 : (eWord π).map (Ad (uBar y)) = List.ofFn fun q => Ad (uBar y) (E q) := by
    rw [eWord, List.map_ofFn]
    rfl
  have h2 : eWord π = List.ofFn E := rfl
  rw [h1, h2, Rw_expand hF, Rw_expand hF, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [Pi.smul_apply, Pi.smul_apply, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hK := Kc_nonneg r
  have hd : ∀ q, nrm1 (Ad (uBar y) (E q) - E q) ≤ Kc r * ‖y‖ := fun q =>
    nrm1_Ad_uBar_sub_le hy (nrm1_single_le _ _)
  apply abs_prod_sub_prod_le (by linarith : (1 : ℝ) ≤ 1 + Kc r)
  · intro q
    have e : E q + (Ad (uBar y) (E q) - E q) = Ad (uBar y) (E q) := by abel
    calc |Ad (uBar y) (E q) (p q).1 (p q).2| ≤ nrm1 (Ad (uBar y) (E q)) := abs_le_nrm1 _ _ _
      _ ≤ nrm1 (E q) + nrm1 (Ad (uBar y) (E q) - E q) := by
          have := nrm1_add_le (E q) (Ad (uBar y) (E q) - E q)
          rwa [e] at this
      _ ≤ 1 + Kc r := add_le_add (nrm1_single_le _ _)
          ((hd q).trans (by nlinarith [norm_nonneg y]))
  · intro q
    exact (abs_le_nrm1 _ _ _).trans ((nrm1_single_le _ _).trans (by linarith))
  · intro q
    rw [← Matrix.sub_apply]
    exact (abs_le_nrm1 _ _ _).trans (hd q)

theorem kirN_T1_le {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) {n L : ℕ} (hn : n ≤ L)
    (π : Fin n → Fin (r + 1) × Fin (r + 1)) {y : Fin r → ℝ} (hy : ‖y‖ ≤ 1) :
    kirN (rTr (uBar y) (Rw ((eWord π).map (Ad (uBar y))) F - Rw (eWord π) F)) ≤
      ENNReal.ofReal (L * Kc r * (1 + Kc r) ^ L * ‖y‖) * BT (L + 1) F := by
  have hK := Kc_nonneg r
  have hc : 0 ≤ (n : ℝ) * (Kc r * ‖y‖) * (1 + Kc r) ^ n := by positivity
  refine (kirN_le_of_pt (U := fun p : Fin n → Fin (r + 1) × Fin (r + 1) =>
    rTr (uBar y) (Rw (eWord p) F)) Finset.univ hc
    (((smooth_Rw hF _).continuous.sub (smooth_Rw hF _).continuous).comp
      (continuous_id.mul continuous_const))
    (fun _ => (smooth_rTr (smooth_Rw hF _) _).continuous)
    fun x => norm_T1_le hF π hy (x * uBar y)).trans ?_
  refine mul_le_mul ?_ ((sum_eWord_le (fun e => kirN (rTr (uBar y) (Rw e F))) hn).trans
    ((sum_le_BT L F _).trans (BT_mono (Nat.le_succ L) F))) (zero_le) (zero_le)
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : (n : ℝ) ≤ L := by exact_mod_cast hn
  have hp : (1 + Kc r) ^ n ≤ (1 + Kc r) ^ L := pow_le_pow_right₀ (by linarith) hn
  have hy0 := norm_nonneg y
  have h1 : (n : ℝ) * (1 + Kc r) ^ n ≤ L * (1 + Kc r) ^ L :=
    mul_le_mul hn' hp (by positivity) (by positivity)
  calc (n : ℝ) * (Kc r * ‖y‖) * (1 + Kc r) ^ n = ((n : ℝ) * (1 + Kc r) ^ n) * (Kc r * ‖y‖) := by
        ring
    _ ≤ (L * (1 + Kc r) ^ L) * (Kc r * ‖y‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = L * Kc r * (1 + Kc r) ^ L * ‖y‖ := by ring

theorem kirN_tr_sub_le {G : GL (Fin (r + 1)) ℝ → ℂ} (hG : Smooth G) (y : Fin r → ℝ)
    {B : ℝ≥0∞} (hB : ∀ t : ℝ, kirN (rTr (uBar (t • y)) (R (uBarN y) G)) ≤ B) :
    kirN (rTr (uBar y) G - G) ≤ B := by
  have hRc : Continuous (R (uBarN y) G) := (smooth_R hG _).continuous
  have hc : Continuous fun q : ((Fin r → ℝ) × Ksub r) × ℝ =>
      R (uBarN y) G (blkGL r 1 (iwPt q.1) * uBar (q.2 • y)) :=
    hRc.comp ((continuous_blk_iw.comp continuous_fst).mul
      (continuous_uBar.comp (continuous_snd.smul continuous_const)))
  unfold kirN
  refine eLpNorm_le_of_ftc (f := fun p t => R (uBarN y) G (blkGL r 1 (iwPt p) * uBar (t • y)))
    (((smooth_rTr hG _).continuous.sub hG.continuous).comp continuous_blk_iw).aestronglyMeasurable
    (fun p => ?_) hc.measurable fun t _ => hB t
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (blkGL r 1 (iwPt p) * uBar (t • y)))
      (R (uBarN y) G (blkGL r 1 (iwPt p) * uBar (t • y))) t := fun t _ => hasDerivAt_uBar hG _ y t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.comp (Continuous.prodMk_right p)).intervalIntegrable 0 1)]
  simp [rTr, uBar_zero]

theorem kirN_T2_le {F : GL (Fin (r + 1)) ℝ → ℂ} (hF : Smooth F) {n L : ℕ} (hn : n ≤ L)
    (π : Fin n → Fin (r + 1) × Fin (r + 1)) (y : Fin r → ℝ) :
    kirN (rTr (uBar y) (Rw (eWord π) F) - Rw (eWord π) F) ≤
      ENNReal.ofReal (((r : ℝ) + 1) ^ 2 * ‖y‖) * BT (L + 1) F := by
  refine kirN_tr_sub_le (smooth_Rw hF _) y fun t => ?_
  have e : R (uBarN y) (Rw (eWord π) F) = Rw (uBarN y :: eWord π) F := rfl
  rw [e]
  refine (kirN_rTr_word_le_BT hF _ (L := L + 1) (by simpa [eWord] using hn) _).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Mw, List.map_cons, List.prod_cons]
  have h1 := Mw_eWord_le π
  have h2 := nrm1_uBarN_le y
  have h3 := nrm1_nonneg (uBarN y)
  have h4 : 0 ≤ ((eWord π).map nrm1).prod := Mw_nonneg _
  calc nrm1 (uBarN y) * ((eWord π).map nrm1).prod ≤ nrm1 (uBarN y) * 1 :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ ((r : ℝ) + 1) ^ 2 * ‖y‖ := by simpa using h2

theorem kirN_uBar_sub (L : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {F : GL (Fin (r + 1)) ℝ → ℂ}, Smooth F → ∀ y : Fin r → ℝ, ‖y‖ ≤ 1 →
      ∑ w ∈ eW r L, kirN (Rw w (rTr (uBar y) F - F)) ≤ C * ENNReal.ofReal ‖y‖ * BT (L + 1) F := by
  set C0 : ℝ := L * Kc r * (1 + Kc r) ^ L + ((r : ℝ) + 1) ^ 2
  have hK := Kc_nonneg r
  have hC0 : 0 ≤ L * Kc r * (1 + Kc r) ^ L := by positivity
  refine ⟨(eW r L).card * ENNReal.ofReal C0,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, fun {F} hF y hy => ?_⟩
  rw [mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
  obtain ⟨n, hn, π, rfl⟩ := exists_of_mem_eW hw
  have e : Rw (eWord π) (rTr (uBar y) F - F) =
      rTr (uBar y) (Rw ((eWord π).map (Ad (uBar y))) F - Rw (eWord π) F) +
        (rTr (uBar y) (Rw (eWord π) F) - Rw (eWord π) F) := by
    rw [Rw_sub (smooth_rTr hF _) hF, Rw_rTr, rTr_sub]
    abel
  rw [e]
  have hy0 := norm_nonneg y
  refine (kirN_add_le _ _).trans ((add_le_add (kirN_T1_le hF hn π hy) (kirN_T2_le hF hn π y)).trans
    (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end UDiff

section Eta

def etaH (H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ)
    (η : (Fin r → ℝ) → ℝ) (s : ℂ) (W W' : GL (Fin (r + 1)) ℝ → ℂ) : ℂ :=
  ∫ y, (η y : ℂ) * H s (rTr (uBar y) W) (rTr (uBar y) W')

structure HGood (ε : ℂ) (c c' : ℕ → ℂ) (A : ℝ) (P : Polynomial ℂ)
    (H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ) : Prop where
  hol : ∀ W W', KClass ε c W → KClass ε c' W' →
    DifferentiableOn ℂ (fun s => H s W W') {s | A < s.re}
  eq : ∀ W W', KClass ε c W → KClass ε c' W' → ∀ s, 1 < s.re → H s W W' = P.eval s * rsF s W W' 1
  subR : ∀ s W W₁ W₂, KClass ε c W → KClass ε c' W₁ → KClass ε c' W₂ →
    H s W (W₁ - W₂) = H s W W₁ - H s W W₂
  subL : ∀ s W₁ W₂ W', KClass ε c W₁ → KClass ε c W₂ → KClass ε c' W' →
    H s (W₁ - W₂) W' = H s W₁ W' - H s W₂ W'
  bd : ∀ Cs : Set ℂ, IsCompact Cs → Cs ⊆ {s | A < s.re} → ∃ L : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ W W', KClass ε c W → KClass ε c' W' → ∀ s ∈ Cs,
      ‖H s W W'‖ₑ ≤ C * (∑ w ∈ eW r L, kirN (Rw w W)) * (∑ w ∈ eW r L, kirN (Rw w W'))

theorem exists_HGood {ε : ℂ} (hε0 : ε ≠ 0) (c c' : ℕ → ℂ) (A : ℝ) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∃ H, HGood (r := r) ε c c' A P H := by
  obtain ⟨P, hP, H, h1, h2, h3, h4⟩ := rsF_cont_unif (r := r) hε0 c c' A
  exact ⟨P, hP, H, ⟨fun W W' hW hW' => (h1 W W' hW hW').1, fun W W' hW hW' => (h1 W W' hW hW').2,
    h2, h3, h4⟩⟩

theorem norm_le_toReal_of_enorm_le {a : ℂ} {X : ℝ≥0∞} (hX : X ≠ ⊤) (h : ‖a‖ₑ ≤ X) :
    ‖a‖ ≤ X.toReal := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hX).mp h

theorem rTr_uBar_shift (y y₀ : Fin r → ℝ) (V : GL (Fin (r + 1)) ℝ → ℂ) :
    rTr (uBar y) V = rTr (uBar (y - y₀)) (rTr (uBar y₀) V) := by
  rw [rTr_mul, uBar_mul, sub_add_cancel]

theorem rsF_tr (s : ℂ) (W W' : GL (Fin (r + 1)) ℝ → ℂ) (g : GL (Fin (r + 1)) ℝ) :
    rsF s (rTr g W) (rTr g W') 1 = rsF s W W' g := by
  simp only [rsF, rTr, mul_one]

variable {ε : ℂ} {c c' : ℕ → ℂ} {A : ℝ} {P : Polynomial ℂ}
  {H : ℂ → (GL (Fin (r + 1)) ℝ → ℂ) → (GL (Fin (r + 1)) ℝ → ℂ) → ℂ}

theorem HGood.bdT (hH : HGood ε c c' A P H) {Cs : Set ℂ} (hC : IsCompact Cs)
    (hCs : Cs ⊆ {s | A < s.re}) :
    ∃ L : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ W W', KClass ε c W → KClass ε c' W' → ∀ s ∈ Cs,
      ‖H s W W'‖ₑ ≤ C * BT L W * BT L W' := by
  obtain ⟨L, C, hC0, h⟩ := hH.bd Cs hC hCs
  exact ⟨L, C, hC0, fun W W' hW hW' s hs => (h W W' hW hW' s hs).trans
    (mul_le_mul' (mul_le_mul' le_rfl (sum_kirN_le_BT L W)) (sum_kirN_le_BT L W'))⟩

theorem HGood.tr_sub (hH : HGood ε c c' A P H) {Cs : Set ℂ} (hC : IsCompact Cs)
    (hCs : Cs ⊆ {s | A < s.re}) :
    ∃ L : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ W W', KClass ε c W → KClass ε c' W' →
      ∀ y : Fin r → ℝ, ‖y‖ ≤ 1 → ∀ s ∈ Cs,
        ‖H s (rTr (uBar y) W) (rTr (uBar y) W') - H s W W'‖ₑ ≤
          C * ENNReal.ofReal ‖y‖ * BT L W * BT L W' := by
  obtain ⟨L, C, hC0, h⟩ := hH.bd Cs hC hCs
  obtain ⟨C3, hC3, h3⟩ := kirN_uBar_sub (r := r) L
  set b1 : ℝ≥0∞ := (eW r L).card *
    ENNReal.ofReal (((((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * 1) ^ 2) ^ L)
  have hb1 : b1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine ⟨L + 1, C * C3 * b1 + C * C3, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top hC0 hC3) hb1, ENNReal.mul_ne_top hC0 hC3⟩,
    fun W W' hW hW' y hy s hs => ?_⟩
  have hWy := hW.tr (uBar y)
  have hW'y := hW'.tr (uBar y)
  have e : H s (rTr (uBar y) W) (rTr (uBar y) W') - H s W W' =
      H s (rTr (uBar y) W - W) (rTr (uBar y) W') + H s W (rTr (uBar y) W' - W') := by
    rw [hH.subL s _ _ _ hWy hW hW'y, hH.subR s _ _ _ hW hW'y hW']
    ring
  have hBTy : BT L (rTr (uBar y) W') ≤ b1 * BT (L + 1) W' :=
    calc BT L (rTr (uBar y) W') ≤ (eW r L).card * (ENNReal.ofReal (bet (uBar y) ^ L) * BT L W') :=
          BT_rTr_le hW'.smooth L _
      _ ≤ (eW r L).card * (ENNReal.ofReal (((((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * 1) ^ 2) ^ L) *
            BT (L + 1) W') :=
          mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (bet_uBar_pow_le hy L))
            (BT_mono (Nat.le_succ L) W')) _
      _ = b1 * BT (L + 1) W' := by rw [mul_assoc]
  have t1 : ‖H s (rTr (uBar y) W - W) (rTr (uBar y) W')‖ₑ ≤
      C * (C3 * ENNReal.ofReal ‖y‖ * BT (L + 1) W) * (b1 * BT (L + 1) W') :=
    (h _ _ (hWy.sub hW) hW'y s hs).trans
      (mul_le_mul' (mul_le_mul' le_rfl (h3 hW.smooth y hy)) ((sum_kirN_le_BT L _).trans hBTy))
  have t2 : ‖H s W (rTr (uBar y) W' - W')‖ₑ ≤
      C * BT (L + 1) W * (C3 * ENNReal.ofReal ‖y‖ * BT (L + 1) W') :=
    (h _ _ hW (hW'y.sub hW') s hs).trans
      (mul_le_mul' (mul_le_mul' le_rfl ((sum_kirN_le_BT L W).trans (BT_mono (Nat.le_succ L) W)))
        (h3 hW'.smooth y hy))
  rw [e]
  refine (enorm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

theorem HGood.contY (hH : HGood ε c c' A P H) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hW : KClass ε c W) (hW' : KClass ε c' W') {s : ℂ} (hs : A < s.re) :
    Continuous fun y : Fin r → ℝ => H s (rTr (uBar y) W) (rTr (uBar y) W') := by
  obtain ⟨L, C, hC0, h⟩ := hH.tr_sub (isCompact_singleton (x := s))
    (Set.singleton_subset_iff.mpr hs)
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  have hB1 := BT_ne_top (hW.tr (uBar y₀)) L
  have hB2 := BT_ne_top (hW'.tr (uBar y₀)) L
  have hb : ∀ y : Fin r → ℝ, ‖y - y₀‖ ≤ 1 →
      ‖H s (rTr (uBar y) W) (rTr (uBar y) W') - H s (rTr (uBar y₀) W) (rTr (uBar y₀) W')‖ ≤
        (C * BT L (rTr (uBar y₀) W) * BT L (rTr (uBar y₀) W')).toReal * ‖y - y₀‖ := by
    intro y hy
    rw [rTr_uBar_shift y y₀ W, rTr_uBar_shift y y₀ W']
    have := h (rTr (uBar y₀) W) (rTr (uBar y₀) W') (hW.tr _) (hW'.tr _) (y - y₀) hy s
      (Set.mem_singleton s)
    refine (norm_le_toReal_of_enorm_le (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hC0 ENNReal.ofReal_ne_top) hB1) hB2) this).trans (le_of_eq ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    ring
  have hlim : Tendsto (fun y : Fin r → ℝ =>
      (C * BT L (rTr (uBar y₀) W) * BT L (rTr (uBar y₀) W')).toReal * ‖y - y₀‖) (𝓝 y₀) (𝓝 0) := by
    have hc : Continuous fun y : Fin r → ℝ =>
        (C * BT L (rTr (uBar y₀) W) * BT L (rTr (uBar y₀) W')).toReal * ‖y - y₀‖ :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa using hc.tendsto y₀
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
  rw [norm_norm]
  exact hb y (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy)

theorem HGood.etaH_eq (hH : HGood ε c c' A P H) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hW : KClass ε c W) (hW' : KClass ε c' W') (η : (Fin r → ℝ) → ℝ) {s : ℂ} (hs : 1 < s.re) :
    etaH H η s W W' = P.eval s * etaInt s W W' η := by
  rw [etaH, etaInt, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hH.eq _ _ (hW.tr _) (hW'.tr _) s hs, rsF_tr]
  ring

theorem HGood.tate_etaH (hH : HGood ε c c' A P H) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hW : KClass ε c W) (hW' : KClass ε c' W') (χ : ℝ → ℂ) (φ₀ : ℝ → ℝ) (η : (Fin r → ℝ) → ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    tate (r + 1) χ φ₀ s * etaH H η s W W' = P.eval s * rsTate χ φ₀ η W W' s := by
  rw [hH.etaH_eq hW hW' η hs, rsTate]
  ring

theorem HGood.etaH_diff (hH : HGood ε c c' A P H) {W W' : GL (Fin (r + 1)) ℝ → ℂ}
    (hW : KClass ε c W) (hW' : KClass ε c' W') {η : (Fin r → ℝ) → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) :
    DifferentiableOn ℂ (fun s => etaH H η s W W') {s | A < s.re} := by
  intro s₀ hs₀
  have hU : IsOpen {s : ℂ | A < s.re} := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  set R := ρ / 3 with hRdef
  have hR : 0 < R := by positivity
  have hCs : Metric.closedBall s₀ (2 * R) ⊆ {s : ℂ | A < s.re} :=
    (Metric.closedBall_subset_ball (by linarith [hRdef])).trans hball
  obtain ⟨L, C, hC0, hb⟩ := hH.bdT (isCompact_closedBall s₀ (2 * R)) hCs
  obtain ⟨Ry, hRy⟩ := hηc.isCompact.isBounded.exists_norm_le
  set B0 : ℝ := ((((r : ℝ) + 1) + ((r : ℝ) + 1) ^ 2 * Ry) ^ 2) ^ L
  set M : ℝ≥0∞ := C * ((eW r L).card * (ENNReal.ofReal B0 * BT L W)) *
    ((eW r L).card * (ENNReal.ofReal B0 * BT L W'))
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC0
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (BT_ne_top hW L)))) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (BT_ne_top hW' L)))
  have hHb : ∀ y ∈ tsupport η, ∀ z ∈ Metric.closedBall s₀ (2 * R),
      ‖H z (rTr (uBar y) W) (rTr (uBar y) W')‖ ≤ M.toReal := by
    intro y hy z hz
    refine norm_le_toReal_of_enorm_le hM ((hb _ _ (hW.tr _) (hW'.tr _) z hz).trans ?_)
    have hbet : ENNReal.ofReal (bet (uBar y) ^ L) ≤ ENNReal.ofReal B0 :=
      ENNReal.ofReal_le_ofReal (bet_uBar_pow_le (hRy y hy) L)
    exact mul_le_mul' (mul_le_mul' le_rfl ((BT_rTr_le hW.smooth L _).trans
      (mul_le_mul_right (mul_le_mul_left hbet _) _))) ((BT_rTr_le hW'.smooth L _).trans
        (mul_le_mul_right (mul_le_mul_left hbet _) _))
  have hηC : Continuous fun y => (η y : ℂ) := Complex.continuous_ofReal.comp hη
  have hηcC : HasCompactSupport fun y => (η y : ℂ) := hηc.comp_left Complex.ofReal_zero
  have hd : ∀ y : Fin r → ℝ, ∀ z ∈ Metric.ball s₀ ρ,
      HasDerivAt (fun z => H z (rTr (uBar y) W) (rTr (uBar y) W'))
        (deriv (fun z => H z (rTr (uBar y) W) (rTr (uBar y) W')) z) z := fun y z hz =>
    ((hH.hol _ _ (hW.tr _) (hW'.tr _)).differentiableAt (hU.mem_nhds (hball hz))).hasDerivAt
  have hcont : ∀ s ∈ {s : ℂ | A < s.re},
      Continuous fun y => (η y : ℂ) * H s (rTr (uBar y) W) (rTr (uBar y) W') :=
    fun s hs => hηC.mul (hH.contY hW hW' hs)
  have hseq : Tendsto (fun n : ℕ => ((R / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
      rw [Complex.ofReal_zero] at h3
      exact h3
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      positivity
  have hδ : ∀ n : ℕ, s₀ + ((R / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ {s : ℂ | A < s.re} := by
    intro n
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : R / ((n : ℝ) + 2) ≤ R := div_le_self hR.le (by linarith [n.cast_nonneg (α := ℝ)])
    linarith [hRdef]
  have hq : ∀ n : ℕ, Continuous fun y : Fin r → ℝ => (((R / ((n : ℝ) + 2) : ℝ) : ℂ))⁻¹ •
      (H (s₀ + ((R / ((n : ℝ) + 2) : ℝ) : ℂ)) (rTr (uBar y) W) (rTr (uBar y) W') -
        H s₀ (rTr (uBar y) W) (rTr (uBar y) W')) := by
    intro n
    have h1 := hH.contY hW hW' (hδ n)
    have h2 := hH.contY hW hW' hs₀
    exact (h1.sub h2).const_smul (((R / ((n : ℝ) + 2) : ℝ) : ℂ))⁻¹
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => (η y : ℂ) * H s (rTr (uBar y) W) (rTr (uBar y) W'))
    (F' := fun s y => (η y : ℂ) * deriv (fun z => H z (rTr (uBar y) W) (rTr (uBar y) W')) s)
    (x₀ := s₀) (bound := fun y => ‖(η y : ℂ)‖ * (M.toReal / R)) (Metric.ball_mem_nhds s₀ hR)
    (Filter.mem_of_superset (hU.mem_nhds hs₀) fun s hs => (hcont s hs).aestronglyMeasurable)
    ((hcont s₀ hs₀).integrable_of_hasCompactSupport (hηcC.mul_right
      (f' := fun y => H s₀ (rTr (uBar y) W) (rTr (uBar y) W'))))
    (hηC.aestronglyMeasurable.mul (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (y : Fin r → ℝ) => (((R / ((n : ℝ) + 2) : ℝ) : ℂ))⁻¹ •
        (H (s₀ + ((R / ((n : ℝ) + 2) : ℝ) : ℂ)) (rTr (uBar y) W) (rTr (uBar y) W') -
          H s₀ (rTr (uBar y) W) (rTr (uBar y) W')))
      (fun n => (hq n).aestronglyMeasurable)
      (Eventually.of_forall fun y =>
        ((hd y s₀ (Metric.mem_ball_self hρ)).tendsto_slope_zero).comp hseq)))
    (Eventually.of_forall fun y z hz => ?_)
    ((hηC.integrable_of_hasCompactSupport hηcC).norm.mul_const _)
    (Eventually.of_forall fun y z hz =>
      (hd y z (Metric.ball_subset_ball (by linarith [hRdef]) hz)).const_mul _)
  · exact key.2.differentiableAt.differentiableWithinAt
  · simp only [norm_mul]
    by_cases hy : y ∈ tsupport η
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Metric.mem_ball] at hz
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR ?_ fun w hw => hHb y hy w ?_
      · refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball z hR.ne']
        refine (hH.hol _ _ (hW.tr _) (hW'.tr _)).mono fun w hw => hCs ?_
        rw [Metric.mem_closedBall] at hw ⊢
        linarith [dist_triangle w z s₀]
      · rw [mem_sphere_iff_norm, ← dist_eq_norm] at hw
        rw [Metric.mem_closedBall]
        linarith [dist_triangle w z s₀]
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp

theorem HGood.etaH_approx (hH : HGood ε c c' A P H) {Cs : Set ℂ} (hC : IsCompact Cs)
    (hCs : Cs ⊆ {s | A < s.re}) :
    ∃ L : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ W W', KClass ε c W → KClass ε c' W' →
      ∀ η : (Fin r → ℝ) → ℝ, Continuous η → ∀ δ : ℝ, δ ≤ 1 →
        tsupport η ⊆ Metric.closedBall 0 δ → ∀ s ∈ Cs,
          ‖etaH H η s W W' - (∫ y, (η y : ℂ)) * H s W W'‖ₑ ≤
            C * ENNReal.ofReal δ * (∫⁻ y, ‖η y‖ₑ) * BT L W * BT L W' := by
  obtain ⟨L, C, hC0, h⟩ := hH.tr_sub hC hCs
  refine ⟨L, C, hC0, fun W W' hW hW' η hη δ hδ hsupp s hs => ?_⟩
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport η) hsupp
  have hηC : Continuous fun y => (η y : ℂ) := Complex.continuous_ofReal.comp hη
  have hηcC : HasCompactSupport fun y => (η y : ℂ) := hηc.comp_left Complex.ofReal_zero
  have hI1 : Integrable fun y => (η y : ℂ) * H s (rTr (uBar y) W) (rTr (uBar y) W') :=
    (hηC.mul (hH.contY hW hW' (hCs hs))).integrable_of_hasCompactSupport (hηcC.mul_right
      (f' := fun y => H s (rTr (uBar y) W) (rTr (uBar y) W')))
  have hI2 : Integrable fun y => (η y : ℂ) * H s W W' :=
    (hηC.integrable_of_hasCompactSupport hηcC).mul_const _
  have e : etaH H η s W W' - (∫ y, (η y : ℂ)) * H s W W' =
      ∫ y, (η y : ℂ) * (H s (rTr (uBar y) W) (rTr (uBar y) W') - H s W W') := by
    rw [etaH, ← integral_mul_const, ← integral_sub hI1 hI2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [e]
  calc ‖∫ y, (η y : ℂ) * (H s (rTr (uBar y) W) (rTr (uBar y) W') - H s W W')‖ₑ
      ≤ ∫⁻ y, ‖(η y : ℂ) * (H s (rTr (uBar y) W) (rTr (uBar y) W') - H s W W')‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖η y‖ₑ * (C * ENNReal.ofReal δ * BT L W * BT L W') := by
        refine lintegral_mono fun y => ?_
        have hn : ‖(η y : ℂ)‖ₑ = ‖η y‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
        rw [enorm_mul, hn]
        by_cases hy : y ∈ tsupport η
        · have hyδ : ‖y‖ ≤ δ := mem_closedBall_zero_iff.mp (hsupp hy)
          refine mul_le_mul' le_rfl ((h W W' hW hW' y (hyδ.trans hδ) s hs).trans ?_)
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hyδ))
            le_rfl) le_rfl
        · rw [image_eq_zero_of_notMem_tsupport hy]
          simp
    _ = C * ENNReal.ofReal δ * (∫⁻ y, ‖η y‖ₑ) * BT L W * BT L W' := by
        rw [lintegral_mul_const _ hη.measurable.enorm]
        ring

end Eta

end Selberg.Automorphic.Arch
