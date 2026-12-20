module

public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section

noncomputable section

open Complex Set

namespace Selberg.NearOne

theorem mem_rect_iff {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') {z : ℂ} :
    z ∈ Rectangle (x + y * I) (x' + y' * I) ↔ x ≤ z.re ∧ z.re ≤ x' ∧ y ≤ z.im ∧ z.im ≤ y' := by
  simp [Rectangle, mem_reProdIm, uIcc_of_le hx, uIcc_of_le hy, and_assoc]

theorem rect_vanish {f : ℂ → ℂ} {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (hf : ∀ z : ℂ, x ≤ z.re → z.re ≤ x' → y ≤ z.im → z.im ≤ y' → DifferentiableAt ℂ f z) :
    RectangleIntegral f (x + y * I) (x' + y' * I) = 0 := by
  refine HolomorphicOn.vanishesOnRectangle (U := Rectangle (x + y * I) (x' + y' * I))
    (fun z hz => ?_) subset_rfl
  rw [mem_rect_iff hx hy] at hz
  exact (hf z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).differentiableWithinAt

theorem rect_border_integrable {f : ℂ → ℂ} {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (hf : ∀ z : ℂ, x ≤ z.re → z.re ≤ x' → y ≤ z.im → z.im ≤ y' →
      (z.re = x ∨ z.re = x' ∨ z.im = y ∨ z.im = y') → ContinuousAt f z) :
    RectangleBorderIntegrable f (x + y * I) (x' + y' * I) := by
  refine ContinuousOn.rectangleBorder_integrable fun z hz => (hf z ?_ ?_ ?_ ?_ ?_).continuousWithinAt
  all_goals
    simp only [RectangleBorder, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add, uIcc_of_le hx, uIcc_of_le hy,
      mem_union, mem_reProdIm, mem_Icc, mem_singleton_iff] at hz
  all_goals
    rcases hz with ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, ⟨h2, h3⟩⟩
  all_goals first
    | linarith
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; left; linarith)
    | (right; right; right; linarith)

theorem rect_pull {f : ℂ → ℂ} {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂)
    (h23 : x₂ ≤ x₃) (k01 : y₀ ≤ y₁) (k12 : y₁ ≤ y₂) (k23 : y₂ ≤ y₃)
    (hf : ∀ z : ℂ, x₀ ≤ z.re → z.re ≤ x₃ → y₀ ≤ z.im → z.im ≤ y₃ →
      (z.re ≤ x₁ ∨ x₂ ≤ z.re ∨ z.im ≤ y₁ ∨ y₂ ≤ z.im) → DifferentiableAt ℂ f z) :
    RectangleIntegral f (x₀ + y₀ * I) (x₃ + y₃ * I) =
      RectangleIntegral f (x₁ + y₁ * I) (x₂ + y₂ * I) := by
  have hb1 : RectangleBorderIntegrable f (x₀ + y₀ * I) (x₃ + y₃ * I) :=
    rect_border_integrable (by linarith) (by linarith) fun z a b c d e => (hf z a b c d (by
      rcases e with e | e | e | e
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
      · right; right; right; linarith)).continuousAt
  have hb2 : RectangleBorderIntegrable f (x₀ + y₁ * I) (x₃ + y₃ * I) :=
    rect_border_integrable (by linarith) (by linarith) fun z a b c d e => (hf z a b (by linarith) d
      (by
        rcases e with e | e | e | e
        · left; linarith
        · right; left; linarith
        · right; right; left; linarith
        · right; right; right; linarith)).continuousAt
  have hb3 : RectangleBorderIntegrable f (x₀ + y₁ * I) (x₃ + y₂ * I) :=
    rect_border_integrable (by linarith) (by linarith) fun z a b c d e => (hf z a b (by linarith)
      (by linarith) (by
        rcases e with e | e | e | e
        · left; linarith
        · right; left; linarith
        · right; right; left; linarith
        · right; right; right; linarith)).continuousAt
  have hb4 : RectangleBorderIntegrable f (x₁ + y₁ * I) (x₃ + y₂ * I) :=
    rect_border_integrable (by linarith) (by linarith) fun z a b c d e => (hf z (by linarith) b
      (by linarith) (by linarith) (by
        rcases e with e | e | e | e
        · left; linarith
        · right; left; linarith
        · right; right; left; linarith
        · right; right; right; linarith)).continuousAt
  have e1 := RectangleIntegralVSplit' (b := y₁) (by rw [uIcc_of_le (by linarith)]; exact ⟨k01, by linarith⟩) hb1
  have e2 := RectangleIntegralVSplit' (b := y₂) (by rw [uIcc_of_le (by linarith)]; exact ⟨k12, k23⟩) hb2
  have e3 := RectangleIntegralHSplit' (a := x₁) (by rw [uIcc_of_le (by linarith)]; exact ⟨h01, by linarith⟩) hb3
  have e4 := RectangleIntegralHSplit' (a := x₂) (by rw [uIcc_of_le (by linarith)]; exact ⟨h12, h23⟩) hb4
  have z1 : RectangleIntegral f (x₀ + y₀ * I) (x₃ + y₁ * I) = 0 :=
    rect_vanish (by linarith) k01 fun z a b c d => hf z a b c (by linarith) (Or.inr (Or.inr (Or.inl d)))
  have z2 : RectangleIntegral f (x₀ + y₂ * I) (x₃ + y₃ * I) = 0 :=
    rect_vanish (by linarith) k23 fun z a b c d => hf z a b (by linarith) d (Or.inr (Or.inr (Or.inr c)))
  have z3 : RectangleIntegral f (x₀ + y₁ * I) (x₁ + y₂ * I) = 0 :=
    rect_vanish h01 k12 fun z a b c d => hf z a (by linarith) (by linarith) (by linarith) (Or.inl b)
  have z4 : RectangleIntegral f (x₂ + y₁ * I) (x₃ + y₂ * I) = 0 :=
    rect_vanish h23 k12 fun z a b c d => hf z (by linarith) b (by linarith) (by linarith) (Or.inr (Or.inl a))
  rw [e1, e2, e3, e4, z1, z2, z3, z4]
  ring

end Selberg.NearOne
