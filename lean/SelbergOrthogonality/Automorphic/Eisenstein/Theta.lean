module

public import SelbergOrthogonality.Automorphic.Eisenstein.Poisson
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set Asymptotics

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

def IsRapid (F : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C, ∀ x, ‖F x‖ ≤ C * ((1 + ‖x‖) ^ k)⁻¹

def theta (F : (Fin n → ℝ) → ℂ) (c : (Fin n → ℤ) → ℂ) (b : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑' m, c m * F (t • (intVec m + b))

def thetaConst (F : (Fin n → ℝ) → ℂ) (c : (Fin n → ℤ) → ℂ) (b : Fin n → ℝ) : ℂ :=
  ∑' m, if intVec m + b = 0 then c m * F 0 else 0

lemma weight1_le_of {u v M : ℝ} (h : 1 + |u| ≤ M * (1 + |v|)) :
    weight1 v ≤ M ^ 2 * weight1 u := by
  unfold weight1
  have hu : 0 < 1 + |u| := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (1 + |u|) ^ 2 ≤ (M * (1 + |v|)) ^ 2 := pow_le_pow_left₀ hu.le h 2
    _ = M ^ 2 * (1 + |v|) ^ 2 := by ring

lemma weight_le_of {u v : Fin n → ℝ} {M : ℝ} (h : ∀ j, 1 + |u j| ≤ M * (1 + |v j|)) :
    weight v ≤ (M ^ 2) ^ n * weight u := by
  unfold weight
  calc ∏ j, weight1 (v j) ≤ ∏ j, (M ^ 2 * weight1 (u j)) :=
        Finset.prod_le_prod₀ (fun j _ => (weight1_pos _).le) fun j _ => weight1_le_of (h j)
    _ = (M ^ 2) ^ n * ∏ j, weight1 (u j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma inv_pow_le_weight (x : Fin n → ℝ) : ((1 + ‖x‖) ^ (2 * n))⁻¹ ≤ weight x := by
  unfold weight
  calc ((1 + ‖x‖) ^ (2 * n))⁻¹ = ∏ _j : Fin n, ((1 + ‖x‖) ^ 2)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, pow_mul]
    _ ≤ ∏ j, weight1 (x j) := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
        unfold weight1
        have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma IsRapid.weight_bound {F : (Fin n → ℝ) → ℂ} (h : IsRapid F) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C * weight x := by
  obtain ⟨C, hC⟩ := h (2 * n)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  exact ⟨C, hC0, fun x => (hC x).trans (mul_le_mul_of_nonneg_left (inv_pow_le_weight x) hC0)⟩

lemma one_add_abs_le_scale {s : ℝ} (hs : 0 < s) (t : ℝ) :
    1 + |t| ≤ max 1 s⁻¹ * (1 + |s * t|) := by
  have h1 : 1 ≤ max 1 s⁻¹ := le_max_left _ _
  have h2 : s⁻¹ ≤ max 1 s⁻¹ := le_max_right _ _
  rw [abs_mul, abs_of_pos hs]
  have h3 : s⁻¹ * (s * |t|) = |t| := by field_simp
  have h4 : s⁻¹ * (s * |t|) ≤ max 1 s⁻¹ * (s * |t|) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  nlinarith

lemma one_add_abs_le_shift (k β R : ℝ) (hβ : |β| ≤ R) :
    1 + |k| ≤ (1 + R) * (1 + |k + β|) := by
  have hR : 0 ≤ R := (abs_nonneg β).trans hβ
  have : |k| ≤ |k + β| + |β| := by
    calc |k| = |k + β - β| := by ring_nf
      _ ≤ |k + β| + |β| := abs_sub _ _
  nlinarith [abs_nonneg (k + β), abs_nonneg k]

lemma weight_smul_shift_le (b : Fin n → ℝ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (m : Fin n → ℤ) : weight (t • (intVec m + b)) ≤
      (((1 + ‖b‖) * max 1 a⁻¹) ^ 2) ^ n * weight (intVec m) := by
  have ht : 0 < t := ha.trans_le hat
  apply weight_le_of
  intro j
  have hb : |b j| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b j
  have e1 := one_add_abs_le_shift (intVec m j) (b j) ‖b‖ hb
  have e2 := one_add_abs_le_scale ht (intVec m j + b j)
  have e3 : max 1 t⁻¹ ≤ max 1 a⁻¹ := max_le_max le_rfl (inv_anti₀ ha hat)
  have e4 : 0 ≤ 1 + |t * (intVec m j + b j)| := by positivity
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc 1 + |intVec m j| ≤ (1 + ‖b‖) * (1 + |intVec m j + b j|) := e1
    _ ≤ (1 + ‖b‖) * (max 1 t⁻¹ * (1 + |t * (intVec m j + b j)|)) :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ (1 + ‖b‖) * (max 1 a⁻¹ * (1 + |t * (intVec m j + b j)|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 e4) (by positivity)
    _ = (1 + ‖b‖) * max 1 a⁻¹ * (1 + |t * (intVec m j + b j)|) := by ring

lemma term_bound {F : (Fin n → ℝ) → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖F x‖ ≤ C * weight x) {c : (Fin n → ℤ) → ℂ} (hc : ∀ m, ‖c m‖ ≤ 1)
    (b : Fin n → ℝ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (m : Fin n → ℤ) :
    ‖c m * F (t • (intVec m + b))‖ ≤
      C * ((((1 + ‖b‖) * max 1 a⁻¹) ^ 2) ^ n * weight (intVec m)) := by
  calc ‖c m * F (t • (intVec m + b))‖ = ‖c m‖ * ‖F (t • (intVec m + b))‖ := norm_mul _ _
    _ ≤ 1 * (C * weight (t • (intVec m + b))) :=
        mul_le_mul (hc m) (hC _) (norm_nonneg _) zero_le_one
    _ ≤ C * ((((1 + ‖b‖) * max 1 a⁻¹) ^ 2) ^ n * weight (intVec m)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (weight_smul_shift_le b ha hat m) hC0

lemma summable_theta_term {F : (Fin n → ℝ) → ℂ} (hF : IsRapid F) {c : (Fin n → ℤ) → ℂ}
    (hc : ∀ m, ‖c m‖ ≤ 1) (b : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun m => c m * F (t • (intVec m + b)) := by
  obtain ⟨C, hC0, hC⟩ := hF.weight_bound
  exact Summable.of_norm_bounded (((summable_weight_int (n := n)).mul_left _).mul_left C)
    (term_bound hC0 hC hc b ht le_rfl)

lemma continuousOn_theta {F : (Fin n → ℝ) → ℂ} (hFc : Continuous F) (hF : IsRapid F)
    {c : (Fin n → ℤ) → ℂ} (hc : ∀ m, ‖c m‖ ≤ 1) (b : Fin n → ℝ) :
    ContinuousOn (theta F c b) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := hF.weight_bound
  refine continuousOn_of_forall_continuousAt fun t₀ ht₀ => ?_
  have ht₀' : (0 : ℝ) < t₀ / 2 := by have : (0 : ℝ) < t₀ := ht₀; linarith
  have hcont : ContinuousOn (theta F c b) (Ici (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun m => C * ((((1 + ‖b‖) * max 1 (t₀ / 2)⁻¹) ^ 2) ^ n *
      weight (intVec m))) (fun m => ?_) ?_ ?_
    · exact (continuous_const.mul (hFc.comp (continuous_id.smul continuous_const))).continuousOn
    · exact ((summable_weight_int (n := n)).mul_left _).mul_left C
    · intro m t ht
      exact term_bound hC0 hC hc b ht₀' ht m
  refine hcont.continuousAt (Ici_mem_nhds ?_)
  have : (0 : ℝ) < t₀ := ht₀
  linarith

lemma exists_sep_one (β : ℝ) : ∃ δ > 0, ∀ k : ℤ, (k : ℝ) + β ≠ 0 → δ ≤ |(k : ℝ) + β| := by
  by_cases hu : Int.fract β = 0
  · refine ⟨1, one_pos, fun k hk => ?_⟩
    have hβ : β = (⌊β⌋ : ℝ) := by
      have := Int.floor_add_fract β
      rw [hu, add_zero] at this
      exact this.symm
    rw [hβ] at hk ⊢
    have hk' : k + ⌊β⌋ ≠ 0 := by exact_mod_cast hk
    have : (1 : ℝ) ≤ |((k + ⌊β⌋ : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk'
    simpa using this
  · have h0 : 0 < Int.fract β := lt_of_le_of_ne (Int.fract_nonneg β) (Ne.symm hu)
    have h1 : Int.fract β < 1 := Int.fract_lt_one β
    refine ⟨min (Int.fract β) (1 - Int.fract β), lt_min h0 (by linarith), fun k _ => ?_⟩
    have hβ : (k : ℝ) + β = ((k + ⌊β⌋ : ℤ) : ℝ) + Int.fract β := by
      push_cast
      have := Int.floor_add_fract β
      linarith
    rw [hβ]
    rcases le_or_gt 0 (k + ⌊β⌋) with hN | hN
    · have hN' : (0 : ℝ) ≤ ((k + ⌊β⌋ : ℤ) : ℝ) := by exact_mod_cast hN
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hN' : ((k + ⌊β⌋ : ℤ) : ℝ) ≤ -1 := by
        have : k + ⌊β⌋ ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_neg (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

lemma exists_sep (b : Fin n → ℝ) :
    ∃ δ > 0, ∀ m : Fin n → ℤ, intVec m + b ≠ 0 → δ ≤ ‖intVec m + b‖ := by
  choose δ hδ hsep using fun j => exists_sep_one (b j)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun m hm => absurd (Subsingleton.elim _ _) hm⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun j _ => hδ j, fun m hm => ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
    have hj' : (m j : ℝ) + b j ≠ 0 := by simpa [intVec] using hj
    calc Finset.univ.inf' hne δ ≤ δ j := Finset.inf'_le _ (Finset.mem_univ j)
      _ ≤ |(m j : ℝ) + b j| := hsep j (m j) hj'
      _ ≤ ‖intVec m + b‖ := by
          have := norm_le_pi_norm (intVec m + b) j
          simpa [intVec, Real.norm_eq_abs] using this

lemma intVec_injective : Function.Injective (intVec (n := n)) := by
  intro m m' h
  funext j
  have := congrFun h j
  simpa [intVec] using this

lemma theta_sub_const {F : (Fin n → ℝ) → ℂ} (hF : IsRapid F) {c : (Fin n → ℤ) → ℂ}
    (hc : ∀ m, ‖c m‖ ≤ 1) (b : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    theta F c b t - thetaConst F c b =
      ∑' m, if intVec m + b = 0 then 0 else c m * F (t • (intVec m + b)) := by
  have hS := summable_theta_term hF hc b ht
  have hfin : Summable fun m : Fin n → ℤ => if intVec m + b = 0 then c m * F 0 else (0 : ℂ) := by
    have hsub : (Function.support fun m : Fin n → ℤ =>
        if intVec m + b = 0 then c m * F 0 else (0 : ℂ)).Finite := by
      refine Set.Subsingleton.finite fun m hm m' hm' => ?_
      have h1 : intVec m + b = 0 := by by_contra h; simp [h] at hm
      have h2 : intVec m' + b = 0 := by by_contra h; simp [h] at hm'
      exact intVec_injective (add_right_cancel (h1.trans h2.symm))
    exact summable_of_ne_finset_zero (s := hsub.toFinset)
      fun m hm => Function.notMem_support.1 fun h => hm (hsub.mem_toFinset.2 h)
  unfold theta thetaConst
  rw [← hS.tsum_sub hfin]
  congr 1 with m
  split_ifs with h
  · simp [h]
  · simp

lemma theta_decay {F : (Fin n → ℝ) → ℂ} (hF : IsRapid F) {c : (Fin n → ℤ) → ℂ}
    (hc : ∀ m, ‖c m‖ ≤ 1) (b : Fin n → ℝ) (r : ℝ) :
    (fun t => theta F c b t - thetaConst F c b) =O[atTop] (· ^ r) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_sep b
  set K : ℕ := ⌈-r⌉₊
  obtain ⟨C, hC⟩ := hF (K + 2 * n)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    simpa using this
  set W := ∑' m : Fin n → ℤ, weight (intVec m)
  set A := C * (δ ^ K)⁻¹ * (((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n * W
  refine IsBigO.of_bound A ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := one_pos.trans_le ht
  rw [theta_sub_const hF hc b ht0]
  have hterm : ∀ m : Fin n → ℤ,
      ‖if intVec m + b = 0 then (0 : ℂ) else c m * F (t • (intVec m + b))‖ ≤
        (t ^ K)⁻¹ * (C * (δ ^ K)⁻¹ * (((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n *
          weight (intVec m)) := by
    intro m
    split_ifs with hm
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity))
        (by positivity)) (weight_pos _).le)
    · set v := intVec m + b
      have hv : δ ≤ ‖v‖ := hsep m hm
      have hnv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 : ((1 + ‖t • v‖) ^ (K + 2 * n))⁻¹ ≤
          ((t * δ) ^ K)⁻¹ * ((1 + ‖t • v‖) ^ (2 * n))⁻¹ := by
        rw [pow_add, mul_inv]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply inv_anti₀ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        rw [hnv]
        nlinarith [mul_le_mul_of_nonneg_left hv ht0.le]
      have h2 : ((1 + ‖t • v‖) ^ (2 * n))⁻¹ ≤
          (((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n * weight (intVec m) := by
        exact (inv_pow_le_weight _).trans (weight_smul_shift_le b one_pos ht m)
      calc ‖c m * F (t • v)‖ = ‖c m‖ * ‖F (t • v)‖ := norm_mul _ _
        _ ≤ 1 * (C * ((1 + ‖t • v‖) ^ (K + 2 * n))⁻¹) :=
            mul_le_mul (hc m) (hC _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (C * (((t * δ) ^ K)⁻¹ * ((((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n *
              weight (intVec m)))) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (t ^ K)⁻¹ * (C * (δ ^ K)⁻¹ * (((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n *
              weight (intVec m)) := by
            rw [mul_pow, mul_inv]; ring
  have hsum : HasSum (fun m : Fin n → ℤ => (t ^ K)⁻¹ * (C * (δ ^ K)⁻¹ *
      (((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n * weight (intVec m))) ((t ^ K)⁻¹ * A) := by
    have := ((summable_weight_int (n := n)).hasSum.mul_left
      (C * (δ ^ K)⁻¹ * (((1 + ‖b‖) * max 1 (1 : ℝ)⁻¹) ^ 2) ^ n)).mul_left (t ^ K)⁻¹
    simpa [A, W, mul_assoc] using this
  refine (tsum_of_norm_bounded hsum hterm).trans ?_
  have hA : 0 ≤ A := by
    have hW : 0 ≤ W := tsum_nonneg fun m => (weight_pos _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) (by positivity)) hW
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 r), ← Real.rpow_natCast,
    ← Real.rpow_neg ht0.le]
  apply Real.rpow_le_rpow_of_exponent_le ht
  have := Nat.le_ceil (-r)
  linarith

end Selberg.Automorphic.Eisenstein
