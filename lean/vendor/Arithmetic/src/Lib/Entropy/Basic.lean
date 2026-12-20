module

public import Lib.Analysis.SumBounds
public import Lib.Entropy.Uniform
public import Lib.Probability.Independent

@[expose] public section

open Function Filter Real Finset
open scoped BigOperators

namespace Discrete

variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]

theorem IsBalanced.expect_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (φ : Δ → ℝ) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  obtain ⟨γ, r, bijective⟩ := hf
  have : Nonempty Δ := .map f ‹_›
  have : Nonempty γ := .map r ‹_›
  have := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  have := Fintype.ofFinite γ
  calc 𝔼 x, φ (f x) = 𝔼 p : Δ × γ, φ p.1 := Fintype.expect_bijective _ bijective _ _ fun _ ↦ rfl
    _ = 𝔼 y, φ y := by simp [← univ_product_univ, expect_product]

theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    univ.prob (p <| f ·) = univ.prob p := by
  classical simpa only [prob_eq_expect] using hf.expect_comp (if p · then 1 else 0)

theorem IsBalanced.entropy_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (κ : Δ → α) :
    univ.entropy (κ ∘ f) = univ.entropy κ := by
  simp only [Finset.entropy, surprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply]

theorem IsBalanced.entropy_eq [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) :
    univ.entropy f = log (Fintype.card Δ) := by
  have := Nonempty.map f ‹_›
  refine (hf.entropy_comp id).trans ?_
  classical simp [Finset.entropy, surprisal, prob_eq_expect, expect_eq_sum_div_card]

theorem entropy_prodMap (f : Γ → α) (g : Δ → β) : univ.entropy (Prod.map f g) =
    univ.entropy (fun p : Γ × Δ => f p.1) + univ.entropy (fun p : Γ × Δ => g p.2) := by
  refine (expect_congr rfl fun x mem ↦ ?_).trans (expect_add_distrib ..)
  have independent : univ.prob (Prod.map f g · = Prod.map f g x) =
      univ.prob (fun p : Γ × Δ ↦ f p.1 = f x.1) * univ.prob fun p : Γ × Δ ↦ g p.2 = g x.2 := by
    simpa [Prod.ext_iff] using prob_product_and (s := univ) (t := univ) (f · = f x.1) (g · = g x.2)
  simp only [surprisal, independent]
  rw [log_mul (prob_pos mem (by rfl)).ne' (prob_pos mem (by rfl)).ne', neg_add]

theorem entropy_le_of_expect_abs_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) :
    univ.entropy κ ≤ Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  classical
  let ℓ (z : ℤ) := s * |(z : ℝ)|
  let t := insert 0 (univ.image (uncurry κ))
  have total : ∑ z ∈ t, exp (-ℓ z) ≤ 1 + 2 / s := by
    simpa [ℓ, ← exp_nat_mul, mul_comm] using sum_exp_neg_pow_natAbs_le pos t
  calc univ.entropy κ ≤ 𝔼 x, ∑ i, ℓ (κ x i) + log (∏ _ : Δ, ∑ z ∈ t, exp (-ℓ z)) := by
        grw [gibbs_inequality univ_nonempty (t := Fintype.piFinset fun _ => t)
          (by simp [t]) fun a => ∑ i, ℓ (a i)]
        simp only [← sum_neg_distrib, exp_sum, prod_univ_sum, le_rfl]
    _ = ∑ i, (log (∑ z ∈ t, exp (-ℓ z)) + s * 𝔼 x, |(κ x i : ℝ)|) := by
        simp [ℓ, expect_sum_comm, mul_expect, sum_add_distrib, add_comm]
    _ ≤ _ := by grw [le, total, sum_const, card_univ, nsmul_eq_mul]

theorem entropy_le_of_expect_sq_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {v : ℝ} (hv : 1 ≤ v)
    (le : ∀ i, 𝔼 x, (κ x i : ℝ) ^ 2 ≤ v) :
    univ.entropy κ ≤ Fintype.card Δ * (log v / 2 + 4) := by
  have mean (i) : 𝔼 x, |(κ x i : ℝ)| ≤ √v := by
    grw [← le i, ← le_sqrt_of_sq_le]
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun x => |(κ x i : ℝ)|) fun _ => 1
  have le_three_mul : 1 + 2 / (√v)⁻¹ ≤ 3 * √v := by
    rw [div_inv_eq_mul]
    linarith [one_le_sqrt.2 hv]
  grw [entropy_le_of_expect_abs_le (s := (√v)⁻¹) (by positivity) mean, le_three_mul,
    log_mul three_ne_zero (by positivity), log_le_self (x := 3) zero_le_three,
    log_sqrt (by positivity)]
  exact le_of_eq (by field)

noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)

variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}

theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) : entropy (κ ∘ T) = univ.entropy κ := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [← hf.entropy_comp κ, comp_def, ofPattern, pattern_updateFinset]

theorem entropy_const (a : α) : entropy (fun _ => a) = 0 :=
  ((uniform_pattern ∅).entropy_comp fun _ => a).trans (by simp [Finset.entropy])

theorem entropy_le_of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    entropy Y ≤ entropy X := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and (hX.of_factorsThrough h)
  simp only [(uniform_pattern I).entropy_comp]
  exact Finset.entropy_le_of_factorsThrough ((pattern_surjective I).forall₂.2 h)

theorem entropy_pair_le (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  calc _ = univ.entropy fun w => (f w, g w) := (uniform_pattern I).entropy_comp fun w => (f w, g w)
    _ ≤ univ.entropy f + univ.entropy g := by grw [entropy_prod_eq, condEntropy_le_entropy]
    _ = _ := by simp only [(uniform_pattern I).entropy_comp]

attribute [irreducible] entropy

end Discrete
