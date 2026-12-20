module

public import SelbergDefinitions.Positive.Interp
public import SelbergOrthogonality.Positive.Bump
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

noncomputable section
open Real Set Finset Filter Topology
open scoped Matrix

namespace Selberg.Positive

theorem matrix_inv_bound {J : ℕ} (H0 : Matrix (Fin J) (Fin J) ℝ) (hdet : H0.det ≠ 0) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Matrix (Fin J) (Fin J) ℝ, (∀ i j, |M i j - H0 i j| < ε) →
      M.det ≠ 0 ∧ ∀ i j, |M⁻¹ i j| ≤ C := by
  let F : (Fin J → Fin J → ℝ) → ℝ × (Fin J → Fin J → ℝ) := fun A =>
    ((Matrix.of A).det, fun i j => (Matrix.of A).adjugate i j)
  have hF : Continuous F := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_id (X := Matrix (Fin J) (Fin J) ℝ)).matrix_det
    · exact (continuous_id (X := Matrix (Fin J) (Fin J) ℝ)).matrix_adjugate
  set d0 := H0.det
  have hd0 : 0 < |d0| := abs_pos.mpr hdet
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.mp hF (fun i j => H0 i j) (min (|d0|/2) 1)
    (by positivity)
  set A0 : Fin J → Fin J → ℝ := fun i j => H0.adjugate i j
  set CA := (∑ i, ∑ j, |A0 i j|) + 1
  refine ⟨δ, hδ, 2 / |d0| * CA, by positivity, fun M hM => ?_⟩
  have hdist : dist (fun i j => M i j) (fun i j => H0 i j) < δ := by
    have hpos : ∀ i, dist (fun j => M i j) (fun j => H0 i j) < δ := by
      intro i
      refine (dist_pi_lt_iff hδ).mpr fun j => ?_
      rw [Real.dist_eq]
      exact hM i j
    exact (dist_pi_lt_iff hδ).mpr hpos
  have h := hδF _ hdist
  rw [Prod.dist_eq, max_lt_iff] at h
  obtain ⟨hdet', hadj⟩ := h
  have hdM : |d0| / 2 ≤ |M.det| := by
    have : dist M.det d0 < |d0| / 2 := lt_of_lt_of_le hdet' (min_le_left _ _)
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub d0 M.det
    rw [abs_sub_comm] at this
    linarith
  have hMdet : M.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdM
    linarith
  refine ⟨hMdet, fun i j => ?_⟩
  have hadj' : dist (fun i j => M.adjugate i j) A0 < 1 := lt_of_lt_of_le hadj (min_le_right _ _)
  have hij : |M.adjugate i j - A0 i j| < 1 := by
    have h1 := (dist_pi_lt_iff one_pos).mp hadj' i
    have h2 := (dist_pi_lt_iff one_pos).mp h1 j
    rwa [Real.dist_eq] at h2
  have hA0 : |A0 i j| ≤ ∑ i, ∑ j, |A0 i j| :=
    (single_le_sum (f := fun j => |A0 i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |A0 i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i))
  have hadjb : |M.adjugate i j| ≤ CA := by
    have := abs_sub_abs_le_abs_sub (M.adjugate i j) (A0 i j)
    linarith
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
  calc |M.det|⁻¹ * |M.adjugate i j| ≤ (|d0| / 2)⁻¹ * CA := by
        gcongr
    _ = 2 / |d0| * CA := by rw [inv_div]

theorem Xs_succ (L : ℝ) (i : ℕ) : Xs L (i + 1) = Xs L i + Hs L i := rfl

theorem Xs_ge {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : L + i ≤ Xs L i := by
  induction i with
  | zero => simp [Xs]
  | succ i ih =>
    rw [Xs_succ, Hs]
    have h1 : 1 ≤ Xs L i := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have : 1 ≤ Xs L i ^ ex88 := one_le_rpow h1 (by norm_num [ex88])
    push_cast
    linarith

theorem one_le_Xs {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : 1 ≤ Xs L i := by
  linarith [Xs_ge hL i, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

theorem L_le_Xs {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : L ≤ Xs L i := by
  linarith [Xs_ge hL i, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

theorem one_le_Hs {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : 1 ≤ Hs L i :=
  one_le_rpow (one_le_Xs hL i) (by norm_num [ex88])

theorem Hs_le_Xs {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : Hs L i ≤ Xs L i :=
  rpow_le_self_of_one_le (one_le_Xs hL i) (by norm_num [ex88])

theorem Xs_lt_succ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : Xs L i < Xs L (i + 1) := by
  rw [Xs_succ]; linarith [one_le_Hs hL i]

theorem Xs_succ_le {L : ℝ} (hL : 1 ≤ L) (i : ℕ) : Xs L (i + 1) ≤ 2 * Xs L i := by
  rw [Xs_succ]; linarith [Hs_le_Xs hL i]

theorem Xs_strictMono {L : ℝ} (hL : 1 ≤ L) : StrictMono (Xs L) :=
  strictMono_nat_of_lt_succ (Xs_lt_succ hL)

theorem exists_Xs_gt (L : ℝ) (hL : 1 ≤ L) (x : ℝ) :
    ∃ i, x < Xs L (i + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  have hg := Xs_ge hL (n + 1)
  push_cast at hg
  exact ⟨n, by linarith⟩

theorem idx_spec {L : ℝ} (hL : 1 ≤ L) {x : ℝ} (hx : L ≤ x) :
    Xs L (idx L x) ≤ x ∧ x < Xs L (idx L x + 1) := by
  classical
  rw [idx, ite_eq_left hL, Nat.sInf_def (show {i : ℕ | x < Xs L (i + 1)}.Nonempty from exists_Xs_gt L hL x)]
  refine ⟨?_, Nat.find_spec (exists_Xs_gt L hL x)⟩
  rcases Nat.eq_zero_or_pos (Nat.find (exists_Xs_gt L hL x)) with h | h
  · rwa [h]
  · have hmin := Nat.find_min (exists_Xs_gt L hL x) (Nat.sub_lt h one_pos)
    rwa [show Nat.find (exists_Xs_gt L hL x) - 1 + 1 =
      Nat.find (exists_Xs_gt L hL x) by omega, not_lt] at hmin

theorem idx_eq {L x : ℝ} {i : ℕ} (hL : 1 ≤ L)
    (h1 : Xs L i ≤ x) (h2 : x < Xs L (i + 1)) :
    idx L x = i := by
  obtain ⟨hx1, hx2⟩ := idx_spec hL ((L_le_Xs hL i).trans h1)
  rcases lt_trichotomy (idx L x) i with h | h | h
  · have := (Xs_strictMono hL).monotone (show idx L x + 1 ≤ i by omega)
    linarith
  · exact h
  · have := (Xs_strictMono hL).monotone (show i + 1 ≤ idx L x by omega)
    linarith

theorem mem_primesIn {L : ℝ} {i p : ℕ} :
    p ∈ primesIn L i ↔ p.Prime ∧ Xs L i ≤ (p : ℝ) ∧ (p : ℝ) < Xs L (i + 1) := by
  simp only [primesIn, Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

theorem vv_mem {L x : ℝ} {i : ℕ} (hL : 1 ≤ L)
    (hx1 : Xs L i ≤ x) (hx2 : x ≤ Xs L (i + 1)) :
    0 ≤ vv L i x ∧ vv L i x ≤ 1 := by
  have hH : 0 < Hs L i := by linarith [one_le_Hs hL i]
  rw [Xs_succ] at hx2
  exact ⟨div_nonneg (sub_nonneg.mpr hx1) hH.le, (div_le_one hH).mpr (by linarith)⟩

theorem Hil_det : Hil.det ≠ 0 :=
  momentMatrix_det_ne_zero _ continuousOn_const (fun _ _ => one_pos) JJ

theorem epsH_pos : 0 < epsH := (Classical.epsilon_spec (matrix_inv_bound Hil Hil_det)).1

theorem CH_nonneg : 0 ≤ CH := (Classical.epsilon_spec (Classical.epsilon_spec (matrix_inv_bound Hil Hil_det)).2).1

theorem hil_inv {M : Matrix (Fin JJ) (Fin JJ) ℝ} (hM : ∀ i j, |M i j - Hil i j| < epsH) :
    M.det ≠ 0 ∧ ∀ i j, |M⁻¹ i j| ≤ CH :=
  (Classical.epsilon_spec (Classical.epsilon_spec (matrix_inv_bound Hil Hil_det)).2).2 M hM

theorem good_gram {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) :
    (Gm L i).det ≠ 0 ∧ ∀ r r', |(Gm L i)⁻¹ r r'| ≤ Real.log (Xs L i) / Hs L i * CH := by
  set c := Real.log (Xs L i) / Hs L i
  have hX : 1 < Xs L i := lt_of_lt_of_le hL (L_le_Xs hL.le i)
  have hc : 0 < c := div_pos (Real.log_pos hX) (by linarith [one_le_Hs hL.le i])
  obtain ⟨hd, hb⟩ := hil_inv (M := c • Gm L i) (fun r r' => by simpa using hg r r')
  have hd' : (Gm L i).det ≠ 0 := by
    rw [Matrix.det_smul] at hd
    exact right_ne_zero_of_mul hd
  refine ⟨hd', fun r r' => ?_⟩
  have hinv : (c • Gm L i)⁻¹ = c⁻¹ • (Gm L i)⁻¹ := by
    have := Matrix.inv_smul' (A := Gm L i) (Units.mk0 c hc.ne') (isUnit_iff_ne_zero.mpr hd')
    simpa [Units.smul_def] using this
  have := hb r r'
  rw [hinv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc] at this
  rw [inv_mul_le_iff₀ hc] at this
  exact this

theorem card_primesIn_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) :
    ((primesIn L i).card : ℝ) ≤ Hs L i / Real.log (Xs L i) * (1 + epsH) := by
  have hX : 1 < Xs L i := lt_of_lt_of_le hL (L_le_Xs hL.le i)
  have hlog := Real.log_pos hX
  have hH : 0 < Hs L i := by linarith [one_le_Hs hL.le i]
  have h := hg ⟨0, by norm_num [JJ]⟩ ⟨0, by norm_num [JJ]⟩
  have hG : Gm L i ⟨0, by norm_num [JJ]⟩ ⟨0, by norm_num [JJ]⟩ = (primesIn L i).card := by
    simp [Gm]
  have hH0 : Hil ⟨0, by norm_num [JJ]⟩ ⟨0, by norm_num [JJ]⟩ = 1 := by
    simp [Hil, momentMatrix]
  rw [hG, hH0] at h
  have h' : Real.log (Xs L i) / Hs L i * (primesIn L i).card ≤ 1 + epsH := by
    have := (abs_lt.mp h).2
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hH] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  linarith

theorem zm_poly {L : ℝ} (i : ℕ) (b : Fin JJ → ℝ) :
    zm L i (fun x => ∑ r', b r' * vv L i x ^ (r' : ℕ)) = Gm L i *ᵥ b := by
  funext r
  simp only [zm, Matrix.mulVec, dotProduct, Gm, Matrix.of_apply, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r' _ => sum_congr rfl fun p _ => ?_
  rw [pow_add]
  ring

theorem Dz_poly {L : ℝ} {i : ℕ} (hd : (Gm L i).det ≠ 0) (b : Fin JJ → ℝ) (x : ℝ) :
    Dz L i (zm L i (fun x => ∑ r', b r' * vv L i x ^ (r' : ℕ))) x = ∑ r', b r' * vv L i x ^ (r' : ℕ) := by
  rw [Dz, zm_poly, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

theorem zm_add (L : ℝ) (i : ℕ) (f g : ℝ → ℝ) : zm L i (f + g) = zm L i f + zm L i g := by
  funext r; simp [zm, mul_add, sum_add_distrib]

theorem Dz_add (L : ℝ) (i : ℕ) (z w : Fin JJ → ℝ) (x : ℝ) :
    Dz L i (z + w) x = Dz L i z x + Dz L i w x := by
  simp [Dz, Matrix.mulVec_add, add_mul, sum_add_distrib]

theorem Dz_smul (L : ℝ) (i : ℕ) (c : ℝ) (z : Fin JJ → ℝ) (x : ℝ) :
    Dz L i (c • z) x = c * Dz L i z x := by
  simp [Dz, Matrix.mulVec_smul, mul_sum]; refine sum_congr rfl fun p _ => by ring

theorem abs_Dz_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) (z : Fin JJ → ℝ) {x : ℝ}
    (hx1 : Xs L i ≤ x) (hx2 : x ≤ Xs L (i + 1)) :
    |Dz L i z x| ≤ JJ * (Real.log (Xs L i) / Hs L i * CH) * ∑ r, |z r| := by
  have hv := vv_mem hL.le hx1 hx2
  obtain ⟨_, hb⟩ := good_gram hL hg
  unfold Dz
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hrow : ∀ r : Fin JJ, |((Gm L i)⁻¹ *ᵥ z) r| ≤ (Real.log (Xs L i) / Hs L i * CH) * ∑ r, |z r| := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun r' _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb r r') (abs_nonneg _)
  calc ∑ r : Fin JJ, |((Gm L i)⁻¹ *ᵥ z) r * vv L i x ^ (r : ℕ)|
      ≤ ∑ r : Fin JJ, (Real.log (Xs L i) / Hs L i * CH) * ∑ r, |z r| := by
        refine sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg hv.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hv.1 hv.2)).trans (hrow r)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem sum_abs_zm_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) {g : ℝ → ℝ} {S : ℝ}
    (hS0 : 0 ≤ S) (hS : ∀ p ∈ primesIn L i, |g p| ≤ S) :
    ∑ r, |zm L i g r| ≤ JJ * (Hs L i / Real.log (Xs L i) * (1 + epsH)) * S := by
  have hr : ∀ r : Fin JJ, |zm L i g r| ≤ (primesIn L i).card * S := by
    intro r
    unfold zm
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hv := vv_mem hL.le (mem_primesIn.mp hp).2.1 (mem_primesIn.mp hp).2.2.le
    rw [abs_mul, abs_pow, abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hv.1 hv.2)).trans (hS p hp)
  have hcard := card_primesIn_le hL hg
  calc ∑ r, |zm L i g r| ≤ ∑ r : Fin JJ, ((primesIn L i).card * S) := sum_le_sum fun r _ => hr r
    _ = JJ * ((primesIn L i).card * S) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ JJ * (Hs L i / Real.log (Xs L i) * (1 + epsH) * S) := by
        gcongr
    _ = _ := by ring

theorem zm_congr {L : ℝ} {i : ℕ} {g g' : ℝ → ℝ} (h : ∀ p ∈ primesIn L i, g p = g' p) :
    zm L i g = zm L i g' := by
  funext r
  exact sum_congr rfl fun p hp => by rw [h p hp]

theorem cD_pos : 1 ≤ cD := by
  unfold cD
  have := CH_nonneg
  have := epsH_pos
  have : 0 ≤ (JJ:ℝ) ^ 2 * CH * (1 + epsH) := by positivity
  linarith

theorem abs_sub_Dz_le {L : ℝ} (hL : 1 < L) {i : ℕ} (hg : Good L i) {g : ℝ → ℝ} {S : ℝ}
    (hS0 : 0 ≤ S) (hS : ∀ p ∈ primesIn L i, |g p| ≤ S) {x : ℝ} (hx1 : Xs L i ≤ x)
    (hx2 : x ≤ Xs L (i + 1)) (hgx : |g x| ≤ S) :
    |g x - Dz L i (zm L i g) x| ≤ cD * S := by
  have hX : 1 < Xs L i := lt_of_lt_of_le hL (L_le_Xs hL.le i)
  have hlog := Real.log_pos hX
  have hH : 0 < Hs L i := by linarith [one_le_Hs hL.le i]
  have h1 := abs_Dz_le hL hg (zm L i g) hx1 hx2
  have h2 := sum_abs_zm_le hL hg hS0 hS
  have hc : 0 ≤ (JJ:ℝ) * (Real.log (Xs L i) / Hs L i * CH) := by
    have := CH_nonneg; positivity
  have h3 : |Dz L i (zm L i g) x| ≤ (JJ:ℝ) ^ 2 * CH * (1 + epsH) * S := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hc).trans (le_of_eq ?_))
    field_simp
  calc |g x - Dz L i (zm L i g) x| ≤ |g x| + |Dz L i (zm L i g) x| := abs_sub _ _
    _ ≤ S + (JJ:ℝ) ^ 2 * CH * (1 + epsH) * S := add_le_add hgx h3
    _ = cD * S := by unfold cD; ring

end Selberg.Positive
