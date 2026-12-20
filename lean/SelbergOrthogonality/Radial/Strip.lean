module

public import SelbergOrthogonality.Radial.Strip.JointBound

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Selberg.Radial

structure StripOut (D : Interpolation.Levels) (i₀ : ℕ) (d Q : ℝ) (g : ℝ → ℝ) (e : ℕ → ℝ)
    (Dr : ℕ → ℝ) (ρ : ℕ → ℝ) (Kρ Kw M : ℝ) : Prop where
  efun : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    1 + ∑' o : Idx D ((2 : ℝ) ^ i₀), blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) o.1) g e s =
      RadialEuler.eFull i₀ (a0 D i₀ d Q g e) (v0 i₀ d Q g) (ba D i₀ d Q g e) (bv D i₀ d Q g) s
  atoms_initial : ∀ n ∈ Finset.Icc 1 (2 ^ i₀), a0 D i₀ d Q g e n = ((e n - Dr n : ℝ) : ℂ)
  atoms_blocks : ∀ i : ℕ, i₀ ≤ i → ∀ n ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1)),
    ∑ l : Fin (D.M + 1), ba D i₀ d Q g e i l n = ((e n - Dr n : ℝ) : ℂ)
  initial_bound : (∀ n, ‖a0 D i₀ d Q g e n‖ ≤ Cb D d * M * Real.log ((2 : ℝ) ^ i₀)) ∧
    (∀ y, ‖v0 i₀ d Q g y‖ ≤ M) ∧ Measurable (v0 i₀ d Q g)
  block_support : ∀ (i : ℕ) (l : Fin (D.M + 1)), i₀ ≤ i →
    (((Finset.Ioc (2 ^ i) (2 * 2 ^ i)).filter fun n => ba D i₀ d Q g e i l n ≠ 0).card : ℝ) ≤
        2 * Kρ * ((2 : ℝ) ^ i) ^ ρ l ∧
      volume.real ({y | bv D i₀ d Q g i l y ≠ 0} ∩ Icc ((2 : ℝ) ^ i) (2 * 2 ^ i)) ≤
        Kρ * ((2 : ℝ) ^ i) ^ ρ l
  block_bound : ∀ (i : ℕ) (l : Fin (D.M + 1)), i₀ ≤ i →
    (∀ n, ‖ba D i₀ d Q g e i l n‖ ≤ Cb D d * M * Real.log (2 * 2 ^ i)) ∧
      (∀ y, ‖bv D i₀ d Q g i l y‖ ≤ M) ∧ Measurable (bv D i₀ d Q g i l)
  efirst : ∀ σ₁ : ℝ, 0 < σ₁ → ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 - σ₁ →
    ‖RadialEuler.eZero i₀ (a0 D i₀ d Q g e) (v0 i₀ d Q g) s‖ ≤
      2 * (1 + 2 * Kw) * M / σ₁ * ((2 : ℝ) ^ i₀) ^ (1 - s.re)
  etail : ∀ σ₁ : ℝ, 0 < σ₁ → ∀ (i : ℕ) (l : Fin (D.M + 1)), i₀ ≤ i →
    ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 - σ₁ →
      ‖RadialEuler.blockE (2 ^ i) (ba D i₀ d Q g e i l) (bv D i₀ d Q g i l) s‖ ≤
        3 * (1 + Kw) * (d + D.k) ^ D.k * Kρ * M * ((2 : ℝ) ^ i) ^ (ρ l - s.re) *
          min 1 (((2 + |s.im|) * ((2 : ℝ) ^ i) ^ (-D.u l)) ^ D.k)

theorem strip_out {D : Interpolation.Levels} {i₀ : ℕ} {d Q : ℝ} (hd : 2 ≤ d) (hQ : 1 ≤ Q)
    (hk : 0 < D.k) (hPs : 2 ≤ (2 : ℝ) ^ i₀) (hinit : InitAdm D ((2 : ℝ) ^ i₀))
    (hlev : LevelAdm D ((2 : ℝ) ^ i₀)) (hu : 1 / d ≤ D.u 0) (hku : 1 ≤ D.u 0 * D.k)
    {ρ : ℕ → ℝ} {Kρ : ℝ} (hLB : LenBound D ((2 : ℝ) ^ i₀) ρ Kρ) {Kw : ℝ}
    (hKw : ∀ o : Idx D ((2 : ℝ) ^ i₀), ∀ t ∈ Icc (rad d Q (gcell D ((2 : ℝ) ^ i₀) o.1).a)
      (rad d Q (gcell D ((2 : ℝ) ^ i₀) o.1).b),
      ∑ p ∈ (gcell D ((2 : ℝ) ^ i₀) o.1).S, |(gcell D ((2 : ℝ) ^ i₀) o.1).wt d Q D.k p t| ≤ Kw)
    {g : ℝ → ℝ} {e : ℕ → ℝ} {B M : ℝ} (hgm : Measurable g)
    (hB : ∀ y, 0 < y → |g (rad d Q y)| ≤ B) (hBM : ω₀ d Q * B ≤ M) (he : ∀ n, |e n| ≤ M) :
    StripOut D i₀ d Q g e
      ((gscheme D ((2 : ℝ) ^ i₀) (by linarith : (1 : ℝ) ≤ d) (by linarith : (0 : ℝ) < Q) hk hPs hinit
        hlev).Dr g e) ρ Kρ Kw M := by
  have hd1 : 1 ≤ d := by linarith
  have hQ0 : 0 < Q := by linarith
  have hK0 : 0 ≤ Kw := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (hKw (inone D _) (rad d Q (gcell D ((2 : ℝ) ^ i₀) none).a) ⟨le_rfl,
      Cell.rad_mono (by linarith) hQ0 (le_refl 0) (show (0 : ℝ) ≤ (2 : ℝ) ^ i₀ by positivity)⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (he 0)
  refine ⟨fun s hs0 hs1 => efun_eq hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he hku hs0 hs1,
    fun n hn => a0_eq hd1 hQ0 hk hPs hinit hlev g e hn,
    fun i hi n hn => ba_sum_eq hd1 hQ0 hk hPs hinit hlev g e hi hn,
    ⟨a0_bound hd1 hQ0 hk hPs hinit hlev hgm hB hBM he, v0_bound hd1 hQ0 hB hBM, v0_meas hgm⟩,
    fun i l hi => ⟨ba_support hLB g e hi l, bv_support hLB g hi l⟩,
    fun i l hi => ⟨ba_bound hd1 hQ0 hk hPs hinit hlev hgm hB hBM he hi l,
      bv_bound hd1 hQ0 hk hPs hinit hlev hgm hB hBM he hi l, bv_meas hgm i l⟩,
    fun σ₁ hσ₁ s hs0 hs1 => ?_, fun σ₁ hσ₁ i l hi s hs0 hs1 =>
      etail_le hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he hLB hi l (by linarith) (by linarith)⟩
  refine (efirst_le hd hQ hk hPs hinit hlev hu hKw hgm hB hBM he (by linarith)
    (by linarith)).trans ?_
  have h1 : σ₁ ≤ 1 - s.re := by linarith
  gcongr

end Selberg.Radial
