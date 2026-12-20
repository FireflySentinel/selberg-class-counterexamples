module

public import SelbergOrthogonality.Radial.GridLemma
public import SelbergOrthogonality.Radial.TransformFree.Bad

@[expose] public section

noncomputable section
open Real Set
namespace Selberg.Radial
open Selberg.Interpolation

theorem ulevels_gen (D : Levels) : ∃ KU P₁ : ℝ, 0 ≤ KU ∧ ULevels D KU P₁ := by
  obtain ⟨Ct, hCt0, P₀, hP₀3, hbad⟩ := badCard_gen D
  have hk : (0 : ℝ) < D.k := by
    have := D.two_le
    exact_mod_cast (show 0 < D.k by omega)
  refine ⟨288 * (D.k : ℝ) ^ 2 * Ct, P₀, by positivity, fun P hP i hi => ?_⟩
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  exact (mul_le_mul (Nat.cast_le (α := ℝ).mpr (retainedCard_gen D (P := P) hi)) (len_le hP1 i)
    (D.len_pos hP0 i).le (Nat.cast_nonneg _)).trans
    (ulevels_arith hP0 hk (Nat.cast_nonneg _) (len_ge hP1 (i + 1)) (hbad P hP (i + 1) hi))

theorem grid_lemma_free {d b : ℝ} (gp : GridParams d b) :
    ∃ P₀ Kρ : ℝ, 4 ≤ P₀ ∧ 1 ≤ Kρ ∧ ∀ Ps : ℝ, P₀ ≤ Ps →
      InitAdm gp.D Ps ∧ LevelAdm gp.D Ps ∧
        LenBound gp.D Ps (fun i => min 1 (gp.c1 * gp.D.u i)) Kρ := by
  obtain ⟨B, hB0, hθ⟩ := Selberg.ShortPrimes.theta_bound
  obtain ⟨KU, P₁, hKU, hU⟩ := ulevels_gen gp.D
  exact grid_lemma gp hB0 hθ hKU hU

theorem transform_free {d b : ℝ} (hd : 3 < d) (gp : GridParams d b) :
    ∃ β : ℝ, 0 < β ∧ ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ η : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ → 0 ≤ η → η ≤ ξ₀ →
      ∃ A Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∃ (hQ : 0 < Q) (h2 : 2 ≤ pstar Q)
        (hinit : InitAdm gp.D (pstar Q)) (hlev : LevelAdm gp.D (pstar Q)),
        ∀ {g : ℝ → ℝ} {e : ℕ → ℝ} {G E : ℝ}, 0 ≤ G → 0 ≤ E → Measurable g →
          (∀ s, 0 < s → |g s| ≤ gam d Q G η s) → (∀ n : ℕ, |e n| ≤ E * (n:ℝ) ^ η) →
          (∀ n : ℕ, (n:ℝ) ≤ pstar Q → e n = 0) →
          ∃ N : Idx gp.D (pstar Q) → ℝ → ℝ,
            (gscheme (d := d) (Q := Q) gp.D (pstar Q) (by linarith) hQ
              (by have := gp.D.two_le; omega) h2 hinit hlev).Dom ξ N (gam d Q G η) g e ∧
            ∀ t : ℝ, (1 + |t|) ^ ξ * |(gscheme (d := d) (Q := Q) gp.D (pstar Q) (by linarith) hQ
              (by have := gp.D.two_le; omega) h2 hinit hlev).T g e t| ≤
              A * (Q ^ (-(1 / 10 : ℝ)) * G + Q ^ (1 - 1 / 10 : ℝ) * E) := by
  obtain ⟨B, hB0, hθ⟩ := Selberg.ShortPrimes.theta_bound
  obtain ⟨KU, P₁, hKU, hU⟩ := ulevels_gen gp.D
  exact transform_lemma hd gp hB0 hθ hKU hU

end Selberg.Radial
