module

public import SelbergOrthogonality.Positive.R0Base

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Complex

namespace Selberg.Positive

def muIntC (c : ℕ → ℝ) (ρ : ℝ → ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, (c n : ℂ) * f n - ∫ x in Ioi 0, (ρ x : ℂ) * f x

def thetaW (c : ℕ → ℝ) (ρ Φ : ℝ → ℝ) (Q : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  muInt c ρ (fun x => w x * Φ (x * y / Q))

structure Weight (X : ℝ) (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  le : ∀ x, 0 < x → |w x| ≤ 1
  supp : ∀ x, X < x → w x = 0

theorem tsum_eq_range {M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ℕ → M} {X : ℝ}
    (h : ∀ n : ℕ, X < n → f n = 0) :
    ∑' n, f n = ∑ n ∈ Finset.range (⌊X⌋₊ + 1), f n := by
  refine tsum_eq_sum fun n hn => h n ?_
  simp only [Finset.mem_range, not_lt] at hn
  have h1 := Nat.lt_floor_add_one X
  have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h2
  linarith

theorem inv_cpow_neg {Q : ℝ} (hQ : 0 < Q) (s : ℂ) : ((Q⁻¹ : ℝ) : ℂ) ^ (-s) = (Q : ℂ) ^ s := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hQ.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]

theorem mellin_congr' {f g : ℝ → ℂ} {s : ℂ} (h : EqOn f g (Ioi 0)) :
    (MellinConvergent f s ↔ MellinConvergent g s) ∧ mellin f s = mellin g s := by
  have h' : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t)
      (Ioi 0) := fun t ht => by simp only [h ht]
  exact ⟨integrableOn_congr_fun h' measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi h'⟩

theorem mellin_sub' {f g : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hg : MellinConvergent g s) :
    MellinConvergent (fun t => f t - g t) s ∧ mellin (fun t => f t - g t) s = mellin f s - mellin g s := by
  refine ⟨?_, ?_⟩
  · refine (hf.sub hg).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, smul_sub]
  · simp only [mellin, smul_sub]
    exact integral_sub hf hg

theorem mellin_sum' {T : ℕ → ℝ → ℂ} {s : ℂ} (S : Finset ℕ)
    (h : ∀ n ∈ S, MellinConvergent (T n) s) :
    MellinConvergent (fun t => ∑ n ∈ S, T n t) s ∧
      mellin (fun t => ∑ n ∈ S, T n t) s = ∑ n ∈ S, mellin (T n) s := by
  refine ⟨?_, ?_⟩
  · simp only [MellinConvergent, Finset.smul_sum]
    exact integrable_finsetSum S h
  · simp only [mellin, Finset.smul_sum]
    exact integral_finsetSum S h

theorem mellin_scaled {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s) (a : ℂ) {n : ℝ}
    (hn : 0 < n) :
    MellinConvergent (fun y => a * f (n * y)) s ∧
      mellin (fun y => a * f (n * y)) s = a * ((n : ℂ) ^ (-s) * mellin f s) := by
  refine ⟨((MellinConvergent.comp_mul_left hn).2 hf).const_smul a, ?_⟩
  rw [show (fun y => a * f (n * y)) = fun y => a • f (n * y) from rfl, mellin_const_smul,
    mellin_comp_mul_left _ _ hn]
  simp only [smul_eq_mul]

namespace R0Data

variable {c : ℕ → ℝ} {ρ : ℝ → ℝ} {Φ Φ' : ℝ → ℝ} {σ₀ a₁ a₂ β ε K CΦ : ℝ}

theorem mellinConvergent_Φ (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {s : ℂ} (hs : s.re = σ₀) :
    MellinConvergent (fun x => (Φ x : ℂ)) s := by
  refine NearOne.integrableOn_Ioi_of_bound (C := CΦ) (a := σ₀ - 1 - a₁) (b := σ₀ - 1 - a₂)
    (by linarith [D.a1σ]) (by linarith [D.a2, D.σ1, D.ε0]) ?_ fun x hx => ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (NearOne.cpow_continuousOn (s - 1)).smul (continuous_ofReal.comp_continuousOn D.Φc)
  · rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs, sub_re,
      one_re, hs, mul_min_of_nonneg _ _ D.CΦ0]
    have hx0 : 0 ≤ x ^ (σ₀ - 1) := by positivity
    refine le_min ?_ ?_
    · calc x ^ (σ₀ - 1) * |Φ x| ≤ x ^ (σ₀ - 1) * (CΦ * x ^ (-a₁)) :=
            mul_le_mul_of_nonneg_left (D.absΦ1 hx) hx0
        _ = CΦ * x ^ (σ₀ - 1 - a₁) := by
            rw [sub_eq_add_neg (σ₀ - 1), Real.rpow_add hx]; ring
    · calc x ^ (σ₀ - 1) * |Φ x| ≤ x ^ (σ₀ - 1) * (CΦ * x ^ (-a₂)) :=
            mul_le_mul_of_nonneg_left (D.absΦ2 hx) hx0
        _ = CΦ * x ^ (σ₀ - 1 - a₂) := by
            rw [sub_eq_add_neg (σ₀ - 1), Real.rpow_add hx]; ring

theorem integrableOn_weight (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {X : ℝ} {w : ℝ → ℝ}
    (hw : Weight X w) {s : ℂ} (hs : s.re = σ₀) :
    IntegrableOn (fun x => (ρ x : ℂ) * ((w x : ℂ) * (x : ℂ) ^ (-s))) (Ioi 0) := by
  have hX : IntegrableOn (fun x => (ρ x : ℂ) * ((w x : ℂ) * (x : ℂ) ^ (-s)))
      (Ioc 0 (max X 0)) := by
    refine NearOne.integrableOn_Ioc_of_le_rpow (C := K) (a := -β - σ₀) (b := ε - σ₀)
      (le_max_right _ _) (by linarith [D.βσ]) (by linarith [D.σ1, D.ε0]) ?_ fun x hx => ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact ((continuous_ofReal.comp_continuousOn D.ρc).mul
        ((continuous_ofReal.comp hw.cont).continuousOn.mul (NearOne.cpow_continuousOn _))).mono
          Ioc_subset_Ioi_self
    · have hx0 := hx.1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hx0, neg_re, hs]
      have h1 := D.ρb x hx0
      have h2 := hw.le x hx0
      have hK := D.K0
      calc |ρ x| * (|w x| * x ^ (-σ₀)) ≤ (K * (x ^ (-β) + x ^ ε)) * (1 * x ^ (-σ₀)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
              (by positivity)
        _ = K * (x ^ (-β - σ₀) + x ^ (ε - σ₀)) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_add hx0]; ring
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_right X 0)]
  refine hX.union ?_
  refine (integrableOn_zero).congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [hw.supp x (lt_of_le_of_lt (le_max_left _ _) hx)]

theorem mellin_thetaW (D : R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {X : ℝ} {w : ℝ → ℝ}
    (hw : Weight X w) {Q : ℝ} (hQ : 0 < Q) {s : ℂ} (hs : s.re = σ₀) :
    MellinConvergent (fun y => ((thetaW c ρ Φ Q w y : ℝ) : ℂ)) s ∧
      mellin (fun y => ((thetaW c ρ Φ Q w y : ℝ) : ℂ)) s =
        (Q : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s *
          muIntC c ρ (fun x => (w x : ℂ) * (x : ℂ) ^ (-s)) := by
  set hΦ : ℝ → ℂ := fun u => (Φ (u / Q) : ℂ) with hhΦ
  have hΦ' : hΦ = fun u => (Φ (Q⁻¹ * u) : ℂ) := by
    funext u; simp only [hhΦ, div_eq_inv_mul]
  have hΦc : MellinConvergent hΦ s := by
    rw [hΦ']; exact (MellinConvergent.comp_mul_left (inv_pos.2 hQ)).2 (D.mellinConvergent_Φ hs)
  have hΦm : mellin hΦ s = (Q : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s := by
    rw [hΦ']
    exact (mellin_comp_mul_left (fun x => (Φ x : ℂ)) s (inv_pos.2 hQ)).trans
      (by rw [inv_cpow_neg hQ, smul_eq_mul])
  set N := ⌊X⌋₊ + 1 with hN
  set k : ℝ → ℂ := fun m => ((ρ m * w m : ℝ) : ℂ) with hk
  have hkc : ContinuousOn k (Ioi 0) :=
    continuous_ofReal.comp_continuousOn (D.ρc.mul hw.cont.continuousOn)
  have hkI : IntegrableOn (fun m : ℝ => k m * (m : ℂ) ^ (-s)) (Ioi 0) := by
    refine (D.integrableOn_weight hw hs).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [hk]; push_cast; ring
  have hhc : ContinuousOn hΦ (Ioi 0) := by
    refine continuous_ofReal.comp_continuousOn (D.Φc.comp (by fun_prop) fun u hu => ?_)
    simp only [mem_Ioi] at hu ⊢; positivity
  set T : ℕ → ℝ → ℂ := fun n y => ((c n * w n : ℝ) : ℂ) * hΦ (n * y) with hT
  have hTn : ∀ n, MellinConvergent (T n) s ∧
      mellin (T n) s = ((c n * w n : ℝ) : ℂ) * ((n : ℂ) ^ (-s) * mellin hΦ s) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : T 0 = fun _ => 0 := by funext y; simp [hT, D.c0]
      rw [h0]
      refine ⟨?_, ?_⟩
      · simp only [MellinConvergent, smul_zero]; exact integrableOn_zero
      · simp [mellin, D.c0]
    · have := mellin_scaled hΦc ((c n * w n : ℝ) : ℂ) (n := (n : ℝ)) (by exact_mod_cast hn)
      exact ⟨this.1, by rw [this.2, ofReal_natCast]⟩
  have hA := mellin_sum' (Finset.range N) (fun n _ => (hTn n).1)
  have hB := NearOne.conv_mellinConvergent (hkc.aestronglyMeasurable measurableSet_Ioi) hkI hhc hΦc
  have hBm := NearOne.mellin_conv (hkc.aestronglyMeasurable measurableSet_Ioi) hkI hhc hΦc
  have hS := mellin_sub' hA.1 hB
  have heq : EqOn (fun y => ((thetaW c ρ Φ Q w y : ℝ) : ℂ))
      (fun y => ∑ n ∈ Finset.range N, T n y - ∫ m in Ioi 0, k m * hΦ (m * y)) (Ioi 0) := by
    intro y _
    simp only [thetaW, muInt]
    rw [tsum_eq_range (X := X) (fun n hn => by simp [hw.supp n hn]), ← hN]
    push_cast
    rw [← integral_complex_ofReal]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hT, hhΦ]; push_cast; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [hk, hhΦ]; push_cast; ring
  have hc := mellin_congr' (s := s) heq
  refine ⟨hc.1.2 hS.1, ?_⟩
  rw [hc.2, hS.2, hA.2, hBm, hΦm, muIntC,
    tsum_eq_range (X := X) (fun n hn => by simp [hw.supp n hn]), ← hN]
  have hI : ∫ m in Ioi 0, k m * (m : ℂ) ^ (-s) =
      ∫ x in Ioi 0, (ρ x : ℂ) * ((w x : ℂ) * (x : ℂ) ^ (-s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hk]; push_cast; ring
  rw [hI, mul_sub, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [(hTn n).2, hΦm]; push_cast; ring
  · ring

end R0Data

end Selberg.Positive
