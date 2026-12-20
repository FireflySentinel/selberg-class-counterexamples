module

public import SelbergOrthogonality.RadialEuler.Tychonoff

@[expose] public section

noncomputable section

open Set Finset

namespace Selberg.RadialEuler

def jointK (good : ℕ → Prop) (bnd : ℕ → ℝ) (rng : ℕ → Finset ℤ) (cap : ℕ → ℝ) :
    Set (ℕ ⊕ ℤ → ℝ) :=
  {x | (∀ n, ¬ good n → x (.inl n) = 0) ∧ (∀ n, |x (.inl n)| ≤ bnd n) ∧
    (∀ j, x (.inr (-j)) = x (.inr j)) ∧ (∀ j, 0 ≤ x (.inr j)) ∧
    ∀ i, ∑ j ∈ rng i, x (.inr j) ≤ cap i}

theorem jointK_isClosed (good : ℕ → Prop) (bnd : ℕ → ℝ) (rng : ℕ → Finset ℤ) (cap : ℕ → ℝ) :
    IsClosed (jointK good bnd rng cap) := by
  have h1 : IsClosed {x : ℕ ⊕ ℤ → ℝ | ∀ n, ¬ good n → x (.inl n) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have h2 : IsClosed {x : ℕ ⊕ ℤ → ℝ | ∀ n, |x (.inl n)| ≤ bnd n} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le (continuous_apply _).abs continuous_const
  have h3 : IsClosed {x : ℕ ⊕ ℤ → ℝ | ∀ j, x (.inr (-j)) = x (.inr j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_apply _) (continuous_apply _)
  have h4 : IsClosed {x : ℕ ⊕ ℤ → ℝ | ∀ j, 0 ≤ x (.inr j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply _)
  have h5 : IsClosed {x : ℕ ⊕ ℤ → ℝ | ∀ i, ∑ j ∈ rng i, x (.inr j) ≤ cap i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply _) continuous_const
  have : jointK good bnd rng cap = {x : ℕ ⊕ ℤ → ℝ | ∀ n, ¬ good n → x (.inl n) = 0} ∩
      ({x | ∀ n, |x (.inl n)| ≤ bnd n} ∩ ({x | ∀ j, x (.inr (-j)) = x (.inr j)} ∩
        ({x | ∀ j, 0 ≤ x (.inr j)} ∩ {x | ∀ i, ∑ j ∈ rng i, x (.inr j) ≤ cap i}))) := by
    ext x; simp [jointK]
  rw [this]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem jointK_convex (good : ℕ → Prop) (bnd : ℕ → ℝ) (rng : ℕ → Finset ℤ) (cap : ℕ → ℝ) :
    Convex ℝ (jointK good bnd rng cap) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hy
  refine ⟨fun n hn => ?_, fun n => ?_, fun j => ?_, fun j => ?_, fun i => ?_⟩
  · simp [hx1 n hn, hy1 n hn]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x (.inl n) + b * y (.inl n)| ≤ |a * x (.inl n)| + |b * y (.inl n)| :=
          abs_add_le _ _
      _ = a * |x (.inl n)| + b * |y (.inl n)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * bnd n + b * bnd n := by
          gcongr
          · exact hx2 n
          · exact hy2 n
      _ = bnd n := by rw [← add_mul, hab, one_mul]
  · simp [hx3 j, hy3 j]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx4 j; have := hy4 j; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc a * ∑ j ∈ rng i, x (.inr j) + b * ∑ j ∈ rng i, y (.inr j) ≤ a * cap i + b * cap i := by
          gcongr
          · exact hx5 i
          · exact hy5 i
      _ = cap i := by rw [← add_mul, hab, one_mul]

theorem jointK_fixed {good : ℕ → Prop} {bnd : ℕ → ℝ} {rng : ℕ → Finset ℤ} {cap : ℕ → ℝ}
    (hbnd : ∀ n, 0 ≤ bnd n) (hcap : ∀ i, 0 ≤ cap i) (hcover : ∀ j, ∃ i, j ∈ rng i)
    (Φ : jointK good bnd rng cap → jointK good bnd rng cap) (hΦ : Continuous Φ) :
    ∃ x, Φ x = x := by
  classical
  have hne : (jointK good bnd rng cap).Nonempty :=
    ⟨0, fun _ _ => rfl, fun n => by simpa using hbnd n, fun _ => rfl, fun _ => le_rfl,
      fun i => by simpa using hcap i⟩
  let lo : ℕ ⊕ ℤ → ℝ := fun k => Sum.elim (fun n => -bnd n) (fun _ => 0) k
  let hi : ℕ ⊕ ℤ → ℝ := fun k => Sum.elim (fun n => bnd n)
    (fun j => cap (Classical.choose (hcover j))) k
  have hsub : jointK good bnd rng cap ⊆ Set.pi univ fun k => Icc (lo k) (hi k) := by
    intro x hx k _
    obtain ⟨_, hx2, _, hx4, hx5⟩ := hx
    rcases k with n | j
    · exact abs_le.mp (hx2 n)
    · refine ⟨hx4 j, ?_⟩
      have hj := Classical.choose_spec (hcover j)
      calc x (.inr j) ≤ ∑ j' ∈ rng (Classical.choose (hcover j)), x (.inr j') :=
            Finset.single_le_sum (fun j' _ => hx4 j') hj
        _ ≤ _ := hx5 _
  have hK : IsCompact (jointK good bnd rng cap) :=
    (isCompact_univ_pi fun k => isCompact_Icc).of_isClosed_subset
      (jointK_isClosed good bnd rng cap) hsub
  exact compact_convex_fixedPoint hK (jointK_convex good bnd rng cap) hne Φ hΦ

end Selberg.RadialEuler
