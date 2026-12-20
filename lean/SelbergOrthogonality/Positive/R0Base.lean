module

public import SelbergDefinitions.Positive.R0Base
public import SelbergOrthogonality.Positive.R0Cut
public import SelbergOrthogonality.NearOne.InverseMellin

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace Selberg.Positive

def WeakBound (c : ℕ → ℝ) (ρ : ℝ → ℝ) (L₀ C κ : ℝ) : Prop :=
  ∀ Z N : ℝ, L₀ ≤ Z → ∀ f f' : ℝ → ℝ, TestFn Z N f f' → |muInt c ρ f| ≤ C * N * Z ^ (1 - κ)

structure R0Data (c : ℕ → ℝ) (ρ : ℝ → ℝ) (Φ Φ' : ℝ → ℝ) (σ₀ a₁ a₂ β ε K CΦ : ℝ) : Prop where
  σ0 : 0 < σ₀
  σ1 : σ₀ < 1
  a1 : 0 < a₁
  a1σ : a₁ < σ₀
  a2 : 1 + ε < a₂
  ε0 : 0 ≤ ε
  β0 : 0 ≤ β
  βσ : β + σ₀ < 1
  K0 : 0 ≤ K
  CΦ0 : 0 ≤ CΦ
  c0 : c 0 = 0
  cb : ∀ n : ℕ, |c n| ≤ K * (n : ℝ) ^ ε
  ρc : ContinuousOn ρ (Ioi 0)
  ρb : ∀ x : ℝ, 0 < x → |ρ x| ≤ K * (x ^ (-β) + x ^ ε)
  Φd : ∀ x : ℝ, 0 < x → HasDerivAt Φ (Φ' x) x
  Φ'c : ContinuousOn Φ' (Ioi 0)
  Φb1 : ∀ x : ℝ, 0 < x → |Φ x| + |x * Φ' x| ≤ CΦ * x ^ (-a₁)
  Φb2 : ∀ x : ℝ, 0 < x → |Φ x| + |x * Φ' x| ≤ CΦ * x ^ (-a₂)
  Φ2 : ContDiffOn ℝ 2 Φ (Ioi 0)

theorem integrableOn_Ioi_split {f : ℝ → ℝ} {A B p q : ℝ} (hp : -1 < p) (hq : q < -1)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h1 : ∀ x, 0 < x → x ≤ 1 → |f x| ≤ A * x ^ p) (h2 : ∀ x, 1 < x → |f x| ≤ B * x ^ q) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun x : ℝ => A * x ^ p) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hp)).const_mul A
    refine hi.mono' (hf.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact h1 x hx.1 hx.2
  · have hi : IntegrableOn (fun x : ℝ => B * x ^ q) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hq one_pos).const_mul B
    refine hi.mono' (hf.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact h2 x hx

theorem scale_rpow {x y Q a : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hQ : 0 < Q) :
    (x * y / Q) ^ a = x ^ a * (y / Q) ^ a := by
  rw [mul_div_assoc, Real.mul_rpow hx (by positivity)]

namespace R0Data

variable {c : ℕ → ℝ} {ρ : ℝ → ℝ} {Φ Φ' : ℝ → ℝ} {σ₀ a₁ a₂ β ε K CΦ : ℝ}

theorem Φc (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) : ContinuousOn Φ (Ioi 0) :=
  fun x hx => (D.Φd x hx).continuousAt.continuousWithinAt

theorem absΦ1 (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {x : ℝ} (hx : 0 < x) :
    |Φ x| ≤ CΦ * x ^ (-a₁) := by
  have := D.Φb1 x hx; linarith [abs_nonneg (x * Φ' x)]

theorem absΦ2 (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {x : ℝ} (hx : 0 < x) :
    |Φ x| ≤ CΦ * x ^ (-a₂) := by
  have := D.Φb2 x hx; linarith [abs_nonneg (x * Φ' x)]

theorem summable_cΦ (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {y Q : ℝ} (hy : 0 < y) (hQ : 0 < Q) :
    Summable fun n : ℕ => |c n * Φ (n * y / Q)| := by
  have hs : Summable fun n : ℕ => K * CΦ * (y / Q) ^ (-a₂) * (n : ℝ) ^ (ε - a₂) :=
    (Real.summable_nat_rpow.mpr (by linarith [D.a2])).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [D.c0, zero_mul, abs_zero]
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by linarith [D.a2]), mul_zero]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_mul]
    have h1 := D.cb n
    have h2 := D.absΦ2 (x := n * y / Q) (by positivity)
    rw [scale_rpow hn'.le hy hQ] at h2
    calc |c n| * |Φ (n * y / Q)| ≤ (K * (n : ℝ) ^ ε) * (CΦ * ((n : ℝ) ^ (-a₂) * (y / Q) ^ (-a₂))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by have := D.K0; positivity)
      _ = K * CΦ * (y / Q) ^ (-a₂) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-a₂)) := by ring
      _ = _ := by rw [← Real.rpow_add hn', sub_eq_add_neg]

theorem integrable_ρΦ (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {y Q : ℝ} (hy : 0 < y) (hQ : 0 < Q) :
    IntegrableOn (fun x => ρ x * Φ (x * y / Q)) (Ioi 0) := by
  have hK := D.K0
  have hC := D.CΦ0
  refine integrableOn_Ioi_split (A := 2 * K * CΦ * (y / Q) ^ (-a₁))
    (B := 2 * K * CΦ * (y / Q) ^ (-a₂)) (p := -β - a₁) (q := ε - a₂)
    (by linarith [D.βσ, D.a1σ]) (by linarith [D.a2]) ?_ (fun x hx hx1 => ?_) (fun x hx => ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact D.ρc.mul (D.Φc.comp (by fun_prop) fun x hx => by
      simp only [mem_Ioi] at hx ⊢; positivity)
  · rw [abs_mul]
    have h1 := D.ρb x hx
    have h2 := D.absΦ1 (x := x * y / Q) (by positivity)
    rw [scale_rpow hx.le hy hQ] at h2
    have h3 : x ^ ε ≤ x ^ (-β) := by
      have := Real.rpow_le_one hx.le hx1 D.ε0
      have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith [D.β0] : -β ≤ 0)
      linarith
    calc |ρ x| * |Φ (x * y / Q)| ≤ (K * (2 * x ^ (-β))) * (CΦ * (x ^ (-a₁) * (y / Q) ^ (-a₁))) := by
          refine mul_le_mul (h1.trans ?_) h2 (abs_nonneg _) (by positivity)
          gcongr; linarith
      _ = 2 * K * CΦ * (y / Q) ^ (-a₁) * (x ^ (-β) * x ^ (-a₁)) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; ring_nf
  · have hx0 : 0 < x := by linarith
    rw [abs_mul]
    have h1 := D.ρb x hx0
    have h2 := D.absΦ2 (x := x * y / Q) (by positivity)
    rw [scale_rpow hx0.le hy hQ] at h2
    have h3 : x ^ (-β) ≤ x ^ ε := by
      have := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith [D.β0] : -β ≤ 0)
      have := Real.one_le_rpow hx.le D.ε0
      linarith
    calc |ρ x| * |Φ (x * y / Q)| ≤ (K * (2 * x ^ ε)) * (CΦ * (x ^ (-a₂) * (y / Q) ^ (-a₂))) := by
          refine mul_le_mul (h1.trans ?_) h2 (abs_nonneg _) (by positivity)
          gcongr; linarith
      _ = 2 * K * CΦ * (y / Q) ^ (-a₂) * (x ^ ε * x ^ (-a₂)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0, sub_eq_add_neg]

end R0Data

end Selberg.Positive
