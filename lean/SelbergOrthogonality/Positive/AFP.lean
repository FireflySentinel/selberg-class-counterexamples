module

public import SelbergDefinitions.Positive.AFP
public import SelbergOrthogonality.FixedPoint.Contraction
public import SelbergOrthogonality.Positive.Interp

@[expose] public section

noncomputable section
open Real Set Filter

namespace Selberg.Positive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_tsum_le' {f : ℕ → ℝ} (hf : Summable fun n => |f n|) :
    |∑' n, f n| ≤ ∑' n, |f n| := by
  have h := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)
  simpa only [Real.norm_eq_abs] using h

theorem inBall_iff {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (u : ℕ → Fin JJ → ℝ) :
    InBall ρ u ↔ FixedPoint.InCorrectionBall ρ u := by
  unfold InBall FixedPoint.InCorrectionBall
  refine forall_congr' fun i => ?_
  rw [pi_norm_le_iff_of_nonneg (hρ i)]
  simp only [Real.norm_eq_abs]

theorem afp (V : E →L[ℝ] ℝ) (k : ℕ → Fin JJ → E) (Λ : ℕ → ℕ → Fin JJ → ℝ)
    (R : (ℕ → Fin JJ → ℝ) → ℕ → ℝ) (ρ m : ℕ → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hR : ∀ u, InBall ρ u → ∀ n, |R u n| ≤ m n)
    (hRL : ∀ u u', InBall ρ u → InBall ρ u' → ∀ D : ℝ, 0 ≤ D →
      (∀ i r, |u i r - u' i r| ≤ D * ρ i) → ∀ n, |R u n - R u' n| ≤ D * m n)
    (hs : ∀ i r, Summable fun n => m n * |Λ n i r|)
    (hrow : ∀ i r, ∑' n, m n * |Λ n i r| ≤ ρ i / 2)
    (hseed : ∀ i r, |V (k i r)| ≤ ρ i / 2) :
    ∃ u, InBall ρ u ∧ Tmap V k Λ R u = u := by
  have hterm : ∀ u, InBall ρ u → ∀ i r n, |R u n * Λ n i r| ≤ m n * |Λ n i r| := by
    intro u hu i r n
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hR u hu n) (abs_nonneg _)
  have hsum : ∀ u, InBall ρ u → ∀ i r, Summable fun n => R u n * Λ n i r := fun u hu i r =>
    Summable.of_norm_bounded (hs i r) fun n => by rw [Real.norm_eq_abs]; exact hterm u hu i r n
  have hball : ∀ u, InBall ρ u → InBall ρ (Tmap V k Λ R u) := by
    intro u hu i r
    unfold Tmap
    have h1 : |∑' n, R u n * Λ n i r| ≤ ρ i / 2 := by
      have hn : Summable fun n => |R u n * Λ n i r| := (hsum u hu i r).abs
      refine (abs_tsum_le' hn).trans ?_
      exact (hn.tsum_le_tsum (hterm u hu i r) (hs i r)).trans (hrow i r)
    calc |V (k i r) - ∑' n, R u n * Λ n i r| ≤ |V (k i r)| + |∑' n, R u n * Λ n i r| :=
          abs_sub _ _
      _ ≤ ρ i / 2 + ρ i / 2 := add_le_add (hseed i r) h1
      _ = ρ i := by ring
  have hcon : ∀ u u', InBall ρ u → InBall ρ u' → ∀ D : ℝ, 0 ≤ D →
      (∀ i r, |u i r - u' i r| ≤ D * ρ i) →
      ∀ i r, |Tmap V k Λ R u i r - Tmap V k Λ R u' i r| ≤ D / 2 * ρ i := by
    intro u u' hu hu' D hD hd i r
    unfold Tmap
    have hdiff : ∀ n, |(R u' n * Λ n i r) - (R u n * Λ n i r)| ≤ D * (m n * |Λ n i r|) := by
      intro n
      rw [← sub_mul, abs_mul, abs_sub_comm]
      calc |R u n - R u' n| * |Λ n i r| ≤ (D * m n) * |Λ n i r| :=
            mul_le_mul_of_nonneg_right (hRL u u' hu hu' D hD hd n) (abs_nonneg _)
        _ = D * (m n * |Λ n i r|) := by ring
    have e : V (k i r) - ∑' n, R u n * Λ n i r - (V (k i r) - ∑' n, R u' n * Λ n i r) =
        ∑' n, ((R u' n * Λ n i r) - (R u n * Λ n i r)) := by
      rw [(hsum u' hu' i r).tsum_sub (hsum u hu i r)]
      ring
    rw [e]
    have hn : Summable fun n => |(R u' n * Λ n i r) - (R u n * Λ n i r)| :=
      ((hsum u' hu' i r).sub (hsum u hu i r)).abs
    refine (abs_tsum_le' hn).trans ?_
    refine (hn.tsum_le_tsum hdiff ((hs i r).mul_left D)).trans ?_
    rw [tsum_mul_left]
    calc D * ∑' n, m n * |Λ n i r| ≤ D * (ρ i / 2) := mul_le_mul_of_nonneg_left (hrow i r) hD
      _ = D / 2 * ρ i := by ring
  obtain ⟨u, hu, hfix, -, -⟩ := FixedPoint.correction_fixed_point (E := fun _ : ℕ => Fin JJ → ℝ)
    hρ (Tmap V k Λ R)
    (fun u hu => (inBall_iff hρ _).mp (hball u ((inBall_iff hρ u).mpr hu)))
    (fun u u' hu hu' D hD hd i => by
      have hu1 := (inBall_iff hρ u).mpr hu
      have hu2 := (inBall_iff hρ u').mpr hu'
      have hd' : ∀ i r, |u i r - u' i r| ≤ D * ρ i := by
        intro i r
        have := hd i
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hD (hρ i))] at this
        simpa [Real.norm_eq_abs] using this r
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (hρ i))]
      intro r
      simpa [Real.norm_eq_abs] using hcon u u' hu1 hu2 D hD hd' i r)
    (fun _ => univ) (fun _ => isClosed_univ) (fun _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
  exact ⟨u, (inBall_iff hρ u).mpr hu, hfix⟩

theorem amaster (V : E →L[ℝ] ℝ) (k : ℕ → Fin JJ → E) (Ev : ℕ → E →L[ℝ] ℝ)
    (dv : ℕ → ℕ → Fin JJ → ℝ) (R : ℕ → ℝ) (u z : ℕ → Fin JJ → ℝ) (f : E)
    (hu : ∀ i r, u i r = V (k i r) - ∑' n, R n * (Ev n (k i r) + dv n i r))
    (hf : HasSum (fun p : ℕ × Fin JJ => z p.1 p.2 • k p.1 p.2) f)
    (hG : Summable (fun q : ℕ × (ℕ × Fin JJ) =>
      z q.2.1 q.2.2 * (R q.1 * (Ev q.1 (k q.2.1 q.2.2) + dv q.1 q.2.1 q.2.2))))
    (hdv : ∀ n, Summable (fun p : ℕ × Fin JJ => z p.1 p.2 * dv n p.1 p.2)) :
    ∑' p : ℕ × Fin JJ, z p.1 p.2 * u p.1 p.2 =
      V f - ∑' n, R n * (Ev n f + ∑' p : ℕ × Fin JJ, z p.1 p.2 * dv n p.1 p.2) := by
  have hV : HasSum (fun p : ℕ × Fin JJ => z p.1 p.2 * V (k p.1 p.2)) (V f) := by
    have := hf.mapL V
    simpa [map_smul, smul_eq_mul] using this
  have hEv : ∀ n, HasSum (fun p : ℕ × Fin JJ => z p.1 p.2 * Ev n (k p.1 p.2)) (Ev n f) := by
    intro n
    have := hf.mapL (Ev n)
    simpa [map_smul, smul_eq_mul] using this
  set F : ℕ → ℕ × Fin JJ → ℝ := fun n p => z p.1 p.2 * (R n * (Ev n (k p.1 p.2) + dv n p.1 p.2))
  have hF : Summable (Function.uncurry F) := hG
  have hS2 : Summable (fun p : ℕ × Fin JJ => ∑' n, F n p) := hF.prod_symm.prod
  have e1 : ∀ p : ℕ × Fin JJ, z p.1 p.2 * u p.1 p.2 =
      z p.1 p.2 * V (k p.1 p.2) - ∑' n, F n p := by
    intro p
    rw [hu, mul_sub, ← tsum_mul_left]
  have hsplit : ∑' p : ℕ × Fin JJ, z p.1 p.2 * u p.1 p.2 =
      V f - ∑' p : ℕ × Fin JJ, ∑' n, F n p := by
    rw [tsum_congr e1, hV.summable.tsum_sub hS2, hV.tsum_eq]
  rw [hsplit, hF.tsum_comm]
  congr 1
  refine tsum_congr fun n => ?_
  have h1 := (hEv n).summable
  have h2 := hdv n
  simp only [F]
  have e2 : ∀ p : ℕ × Fin JJ, z p.1 p.2 * (R n * (Ev n (k p.1 p.2) + dv n p.1 p.2)) =
      R n * (z p.1 p.2 * Ev n (k p.1 p.2) + z p.1 p.2 * dv n p.1 p.2) := fun p => by ring
  rw [tsum_congr e2, tsum_mul_left, h1.tsum_add h2, (hEv n).tsum_eq]

end Selberg.Positive
