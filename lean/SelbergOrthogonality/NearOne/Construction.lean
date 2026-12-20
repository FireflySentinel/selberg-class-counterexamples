module

public import Mathlib
public import SelbergOrthogonality.NearOne.Additional
public import SelbergOrthogonality.OffLine.Primitive
public import SelbergOrthogonality.Positive.WeakFix
public import SelbergOrthogonality.Factorization.Basic

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set Topology Asymptotics
open scoped ComplexConjugate

namespace Selberg

private lemma weakBound_sharp {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : Positive.PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Positive.Good (Q ^ (7 / 20 : ℝ)) i)
    (U : Positive.Sp τ →L[ℝ] Positive.Sp τ) (hU : ‖U‖ ≤ 1 / 2)
    (hUf : ∀ h : Positive.Sp τ, (U h : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
      Positive.paperU d Q cA ρA cB ρB h)
    (V : Positive.Sp τ →L[ℝ] ℝ) {CV : ℝ} (hV : ‖V‖ ≤ CV) {W : ℕ → ℝ → PowerSeries ℂ}
    {rad : ℕ → ℝ} {CW : ℝ} (Hf : Positive.LocFam W rad CW) {u : ℕ → Fin Positive.JJ → ℝ}
    {m : ℕ → ℝ} {C θ : ℝ} (hC : 0 ≤ C)
    (hu : Positive.InBall (Positive.rhoB C θ (Q ^ (7 / 20 : ℝ))) u)
    (hβθ : βA < θ) (hβτ : βA < 3 * τ / 16) (hβ1 : βA ≤ 1 / 100) (hεB : εB < 1 / 25)
    (hfix : Positive.Tmap V (Positive.kv (Positive.JH.of_PK P) (Positive.L_gt hQ).le U hU)
        (fun n i r => Positive.Ev P hQ hg n
            (Positive.kv (Positive.JH.of_PK P) (Positive.L_gt hQ).le U hU i r) +
          Positive.Dloc (Q ^ (7 / 20 : ℝ)) i (Positive.ev1 r) n)
        (Positive.Ru W (Q ^ (7 / 20 : ℝ))) u = u)
    (hR : ∀ n, |Positive.Ru W (Q ^ (7 / 20 : ℝ)) u n| ≤ m n) (hm : ∀ n, 0 ≤ m n)
    (hrow : ∀ i r, Summable fun n => m n *
        |Positive.Ev P hQ hg n (Positive.kv (Positive.JH.of_PK P) (Positive.L_gt hQ).le U hU i r) +
          Positive.Dloc (Q ^ (7 / 20 : ℝ)) i (Positive.ev1 r) n|)
    (hrowle : ∀ i r, ∑' n, m n *
        |Positive.Ev P hQ hg n (Positive.kv (Positive.JH.of_PK P) (Positive.L_gt hQ).le U hU i r) +
          Positive.Dloc (Q ^ (7 / 20 : ℝ)) i (Positive.ev1 r) n| ≤
          Positive.rhoB C θ (Q ^ (7 / 20 : ℝ)) i / 2)
    (hrad : ∀ p : ℕ, Q ^ (7 / 20 : ℝ) ≤ p → |Positive.cu (Q ^ (7 / 20 : ℝ)) u p| ≤ rad p)
    (hM1 : Summable fun n => m n * Positive.evw (Q ^ (7 / 20 : ℝ)) n)
    (hM1le : ∑' n, m n * Positive.evw (Q ^ (7 / 20 : ℝ)) n ≤ Positive.M1c)
    {c : ℕ → ℝ} {ρ0 : ℝ → ℝ}
    (hconv : ∀ Z N : ℝ, Q ^ (7 / 20 : ℝ) ≤ Z → ∀ f f' : ℝ → ℝ, Positive.TestFn Z N f f' →
      ∀ hfS : Positive.SpOK τ f,
      Positive.muInt c ρ0 f =
        ∑' n, (Positive.Bu W (Q ^ (7 / 20 : ℝ)) u n).re * Positive.SB cA ρA f n -
          V (Positive.Sp.mk f hfS))
    (hRs : ∀ Z N : ℝ, Q ^ (7 / 20 : ℝ) ≤ Z → ∀ f f' : ℝ → ℝ, Positive.TestFn Z N f f' →
      Summable (fun n : ℕ => Positive.Ru W (Q ^ (7 / 20 : ℝ)) u n *
        (if n = 1 ∨ Q ^ (7 / 20 : ℝ) ≤ n then Positive.SB cA ρA f n else 0)))
    (hSBSA : ∀ Z N : ℝ, Q ^ (7 / 20 : ℝ) ≤ Z → ∀ f f' : ℝ → ℝ, Positive.TestFn Z N f f' →
      ∀ x, Q ^ (7 / 20 : ℝ) < x →
        Tendsto (fun T => Positive.sInt cB ρB 0 T (fun m => Positive.SB cA ρA f (m * x)))
          atTop (𝓝 (f x))) :
    Positive.WeakBound c ρ0 (Q ^ (7 / 20 : ℝ))
      (((5 * KA * 5 ^ (4 / 5 : ℝ) + Positive.CW1 KA βA) * Positive.M1c +
        (CV + Positive.kEE d βA KA * Positive.M1c) *
          (2 * (KB * (Positive.CG Positive.varpi βB εB + Positive.CG τ βB εB) *
            (5 * KA * 5 ^ (4 / 5 : ℝ) / (1 / 5 - βB) + Positive.CW1 KA βA / (1 / 25 - εB)) +
            3 * Positive.paperUConst d βA KA εB βB KB τ)) +
        3 * (Positive.kEE d βA KA * Positive.M1c)) * (Q ^ (7 / 20 : ℝ)) ^ Positive.varpi)
      Positive.varpi := by
  intro Z N hZ f f' hf
  set L := Q ^ (7 / 20 : ℝ) with hLdef
  have hL1 : 1 < L := Positive.L_gt hQ
  have hL0 : 0 < L := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hτ0 : 0 ≤ τ := le_of_lt (lt_of_le_of_lt P.βB0 P.βBτ)
  have hfS : Positive.SpOK τ f := Positive.SpOK_test hf hZ0 hτ0
  have hN := hf.N_nonneg
  obtain ⟨hs1, hs2, hs3, hs4⟩ := Positive.test_summables P hf hZ0 hL1 hg hC hβθ hβτ hu
  have hb1 := Positive.weak_sum P.hA P.βA0 hβ1 hf hZ1 hL1 hg hR hM1
  have hb2 := Positive.weak_tail P.hA P.βA0 hβ1 hf hZ1 hL1 hg hεB
  have hcore := Positive.weak_core P hQ hg U hU hUf V hV Hf hfix hR hm hrow hrowle hrad hM1 hf hZ
    hfS hs1 hs2 hs3 hs4 (hRs Z N hZ f f' hf) (hSBSA Z N hZ f f' hf) hb1 hb2
  rw [hconv Z N hZ f f' hf hfS]
  refine hcore.trans ?_
  have hv : Positive.varpi = 1 / 500 := rfl
  have hLv : 1 ≤ L ^ Positive.varpi := Real.one_le_rpow hL1.le Positive.varpi_pos.le
  have hQneg : Q ^ (-(1 / 50 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ.le (by norm_num)
  have hQ0 : 0 ≤ Q ^ (-(1 / 50 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hZL : 1 ≤ Z / L := (one_le_div hL0).mpr hZ
  have hkey : Z ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ) ≤ L ^ Positive.varpi * Z ^ (1 - Positive.varpi) := by
    have h1 : (Z / L) ^ (4 / 5 : ℝ) ≤ (Z / L) ^ (1 - Positive.varpi) :=
      Real.rpow_le_rpow_of_exponent_le hZL (by rw [hv]; norm_num)
    have h2 : L * (Z / L) ^ (4 / 5 : ℝ) = Z ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ) := by
      have hLpow : L / L ^ (4 / 5 : ℝ) = L ^ (1 / 5 : ℝ) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hL0 _).ne', ← Real.rpow_add hL0]
        norm_num
      rw [Real.div_rpow hZ0.le hL0.le]
      calc L * (Z ^ (4 / 5 : ℝ) / L ^ (4 / 5 : ℝ)) = Z ^ (4 / 5 : ℝ) * (L / L ^ (4 / 5 : ℝ)) := by ring
        _ = Z ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ) := by rw [hLpow]
    have h3 : L * (Z / L) ^ (1 - Positive.varpi) = L ^ Positive.varpi * Z ^ (1 - Positive.varpi) := by
      have hLpow : L / L ^ (1 - Positive.varpi) = L ^ Positive.varpi := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hL0 _).ne', ← Real.rpow_add hL0]
        ring_nf; exact (Real.rpow_one L).symm
      rw [Real.div_rpow hZ0.le hL0.le]
      calc L * (Z ^ (1 - Positive.varpi) / L ^ (1 - Positive.varpi)) =
            (L / L ^ (1 - Positive.varpi)) * Z ^ (1 - Positive.varpi) := by ring
        _ = L ^ Positive.varpi * Z ^ (1 - Positive.varpi) := by rw [hLpow]
    rw [← h2, ← h3]
    exact mul_le_mul_of_nonneg_left h1 hL0.le
  have hw2 : Z ^ (99 / 100 : ℝ) ≤ L ^ Positive.varpi * Z ^ (1 - Positive.varpi) := by
    have h1 : Z ^ (99 / 100 : ℝ) ≤ Z ^ (1 - Positive.varpi) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 (by rw [hv]; norm_num)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hLv)
  have hw3 : Z ^ (1 - Positive.varpi) ≤ L ^ Positive.varpi * Z ^ (1 - Positive.varpi) :=
    le_mul_of_one_le_left (by positivity) hLv
  have hKB := P.hB.K_nonneg
  have hKA := P.hA.K_nonneg
  have hβϖ : βB < Positive.varpi := lt_of_lt_of_le P.βBτ P.τϖ
  have hβ5 : 0 < 1 / 5 - βB := by linarith [Positive.varpi_lt, show Positive.varpi = 1 / 500 from rfl]
  have hC1' := Positive.CG_nonneg (ε := εB) hβϖ (by linarith [Positive.varpi_pos, P.hB.eps_nn])
  have hC2' := Positive.CG_nonneg (ε := εB) P.βBτ (by linarith [lt_of_le_of_lt P.βB0 P.βBτ, P.hB.eps_nn])
  have hM0 : 0 ≤ ∑' n, m n * Positive.evw L n :=
    tsum_nonneg fun n => mul_nonneg (hm n) (Positive.evw_nonneg _ n)
  have hkEE := Positive.kEE_nonneg P
  have hkU := Positive.paperUConst_nonneg P
  have hCV : 0 ≤ CV := (norm_nonneg _).trans hV
  have hW1 := Positive.CW1_nonneg hKA (by linarith : βA < 1)
  have hM1c0 : 0 ≤ Positive.M1c := hM0.trans hM1le
  have hQM : Positive.kEE d βA KA * Q ^ (-(1 / 50 : ℝ)) * ∑' n, m n * Positive.evw L n ≤
      Positive.kEE d βA KA * Positive.M1c := by
    calc Positive.kEE d βA KA * Q ^ (-(1 / 50 : ℝ)) * ∑' n, m n * Positive.evw L n
        ≤ Positive.kEE d βA KA * 1 * Positive.M1c := by gcongr
      _ = Positive.kEE d βA KA * Positive.M1c := by ring
  have hQU : Positive.paperUConst d βA KA εB βB KB τ * Q ^ (-(1 / 50 : ℝ)) ≤
      Positive.paperUConst d βA KA εB βB KB τ := mul_le_of_le_one_right hkU hQneg
  set WZ := L ^ Positive.varpi * Z ^ (1 - Positive.varpi) with hWZ
  have hWZ0 : 0 ≤ WZ := by positivity
  calc (5 * KA * 5 ^ (4 / 5 : ℝ) + Positive.CW1 KA βA) * N * Z ^ (99 / 100 : ℝ) *
          ∑' n, m n * Positive.evw L n +
        (CV + Positive.kEE d βA KA * Q ^ (-(1 / 50 : ℝ)) * ∑' n, m n * Positive.evw L n) *
          (2 * (KB * (Positive.CG Positive.varpi βB εB + Positive.CG τ βB εB) *
            (5 * KA * 5 ^ (4 / 5 : ℝ) / (1 / 5 - βB) * (N * Z ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ)) +
              Positive.CW1 KA βA / (1 / 25 - εB) * N * Z ^ (99 / 100 : ℝ)) +
            Positive.paperUConst d βA KA εB βB KB τ * Q ^ (-(1 / 50 : ℝ)) * (3 * N * Z ^ (1 - Positive.varpi)))) +
        Positive.kEE d βA KA * Q ^ (-(1 / 50 : ℝ)) * (∑' n, m n * Positive.evw L n) *
          (3 * N * Z ^ (1 - Positive.varpi))
      ≤ (5 * KA * 5 ^ (4 / 5 : ℝ) + Positive.CW1 KA βA) * N * WZ * Positive.M1c +
        (CV + Positive.kEE d βA KA * Positive.M1c) *
          (2 * (KB * (Positive.CG Positive.varpi βB εB + Positive.CG τ βB εB) *
            (5 * KA * 5 ^ (4 / 5 : ℝ) / (1 / 5 - βB) * (N * WZ) +
              Positive.CW1 KA βA / (1 / 25 - εB) * N * WZ) +
            Positive.paperUConst d βA KA εB βB KB τ * (3 * N * WZ))) +
        Positive.kEE d βA KA * Positive.M1c * (3 * N * WZ) := by
        have h1 : N * Z ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ) ≤ N * WZ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkey hN
        have h2 : Positive.CW1 KA βA / (1 / 25 - εB) * N * Z ^ (99 / 100 : ℝ) ≤
            Positive.CW1 KA βA / (1 / 25 - εB) * N * WZ := by
          have : 0 ≤ Positive.CW1 KA βA / (1 / 25 - εB) := div_nonneg hW1 (by linarith)
          gcongr
        have h3 : Positive.paperUConst d βA KA εB βB KB τ * Q ^ (-(1 / 50 : ℝ)) * (3 * N * Z ^ (1 - Positive.varpi)) ≤
            Positive.paperUConst d βA KA εB βB KB τ * (3 * N * WZ) := by
          calc Positive.paperUConst d βA KA εB βB KB τ * Q ^ (-(1 / 50 : ℝ)) * (3 * N * Z ^ (1 - Positive.varpi))
              ≤ Positive.paperUConst d βA KA εB βB KB τ * (3 * N * Z ^ (1 - Positive.varpi)) :=
                mul_le_mul_of_nonneg_right hQU (by positivity)
            _ ≤ Positive.paperUConst d βA KA εB βB KB τ * (3 * N * WZ) := by gcongr
        have h4 : Positive.kEE d βA KA * Q ^ (-(1 / 50 : ℝ)) * (∑' n, m n * Positive.evw L n) *
            (3 * N * Z ^ (1 - Positive.varpi)) ≤ Positive.kEE d βA KA * Positive.M1c * (3 * N * WZ) := by
          calc _ ≤ Positive.kEE d βA KA * Positive.M1c * (3 * N * Z ^ (1 - Positive.varpi)) :=
                mul_le_mul_of_nonneg_right hQM (by positivity)
            _ ≤ _ := by gcongr
        have h5 : (5 * KA * 5 ^ (4 / 5 : ℝ) + Positive.CW1 KA βA) * N * Z ^ (99 / 100 : ℝ) *
            ∑' n, m n * Positive.evw L n ≤
            (5 * KA * 5 ^ (4 / 5 : ℝ) + Positive.CW1 KA βA) * N * WZ * Positive.M1c := by
          have : 0 ≤ 5 * KA * 5 ^ (4 / 5 : ℝ) + Positive.CW1 KA βA := by positivity
          gcongr
        have h6 : (CV + Positive.kEE d βA KA * Q ^ (-(1 / 50 : ℝ)) * ∑' n, m n * Positive.evw L n) *
            (2 * (KB * (Positive.CG Positive.varpi βB εB + Positive.CG τ βB εB) *
              (5 * KA * 5 ^ (4 / 5 : ℝ) / (1 / 5 - βB) * (N * Z ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ)) +
                Positive.CW1 KA βA / (1 / 25 - εB) * N * Z ^ (99 / 100 : ℝ)) +
              Positive.paperUConst d βA KA εB βB KB τ * Q ^ (-(1 / 50 : ℝ)) * (3 * N * Z ^ (1 - Positive.varpi)))) ≤
            (CV + Positive.kEE d βA KA * Positive.M1c) *
            (2 * (KB * (Positive.CG Positive.varpi βB εB + Positive.CG τ βB εB) *
              (5 * KA * 5 ^ (4 / 5 : ℝ) / (1 / 5 - βB) * (N * WZ) +
                Positive.CW1 KA βA / (1 / 25 - εB) * N * WZ) +
              Positive.paperUConst d βA KA εB βB KB τ * (3 * N * WZ))) := by
          have hnn1 : 0 ≤ 5 * KA * 5 ^ (4 / 5 : ℝ) / (1 / 5 - βB) := by positivity
          have hnn2 : 0 ≤ KB * (Positive.CG Positive.varpi βB εB + Positive.CG τ βB εB) :=
            mul_nonneg hKB (add_nonneg hC1' hC2')
          have hnn3 : 0 ≤ Positive.CW1 KA βA / (1 / 25 - εB) := div_nonneg hW1 (by linarith)
          gcongr
        linarith
    _ = _ := by rw [hWZ]; ring

private lemma R0_line_explicit {c : ℕ → ℝ} {ρ Φ Φ' : ℝ → ℝ} {σ₀ a₁ a₂ β ε K CΦ : ℝ}
    (D : Positive.R0Data c ρ Φ Φ' σ₀ a₁ a₂ β ε K CΦ) {L₀ CW κ Q : ℝ}
    (hW : Positive.WeakBound c ρ L₀ CW κ) (hCW : 0 ≤ CW) (hL₀ : 0 < L₀) (hκ : 1 - σ₀ < κ)
    (hQ : 0 < Q) {R : ℂ → ℂ}
    (hR : ∀ s : ℂ, s.re = σ₀ →
      mellin (fun y => ((Positive.muInt c ρ (fun x => Φ (x * y / Q)) : ℝ) : ℂ)) s =
        (Q : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s * R s)
    (hG : ∀ s : ℂ, s.re = σ₀ → mellin (fun x => (Φ x : ℂ)) s ≠ 0) (t : ℝ) :
    ‖R (line σ₀ t)‖ ≤
      ((∑ n ∈ Finset.range (⌊2 * L₀⌋₊ + 1), |c n| * (n : ℝ) ^ (-σ₀) +
          ∫ x in Set.Ioi 0, |ρ x| * (|Positive.piece0 L₀ x| * x ^ (-σ₀))) +
        2 * CW * (1 + 2 * Positive.cutoffM) *
          (L₀ ^ (1 - κ - σ₀) * (1 - (2 : ℝ) ^ (1 - κ - σ₀))⁻¹)) * (2 + |t|) := by
  have hM : 0 ≤ Positive.cutoffM := Positive.cutoffM_nonneg
  have he : 1 - κ - σ₀ < 0 := by linarith
  have hGgeom := Positive.geom_rpow hL₀ he
  set G := L₀ ^ (1 - κ - σ₀) * (1 - (2 : ℝ) ^ (1 - κ - σ₀))⁻¹ with hGdef
  have h2e : (2 : ℝ) ^ (1 - κ - σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hG0 : 0 ≤ G := mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
  set C0 := ∑ n ∈ Finset.range (⌊2 * L₀⌋₊ + 1), |c n| * (n : ℝ) ^ (-σ₀) +
    ∫ x in Set.Ioi 0, |ρ x| * (|Positive.piece0 L₀ x| * x ^ (-σ₀)) with hC0
  have hC0n : 0 ≤ C0 := add_nonneg (Finset.sum_nonneg fun n _ => by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt hx) _)))
  set K1 := 2 * CW * (1 + 2 * Positive.cutoffM) * G with hK1
  have hK1n : 0 ≤ K1 := by positivity
  set s := line σ₀ t with hsdef
  have hs : s.re = σ₀ := by simp [hsdef, line]
  have him : s.im = t := by simp [hsdef, line]
  have hsn : ‖s‖ ≤ 1 + |t| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [hs, him, abs_of_pos D.σ0] at this
    linarith [D.σ1]
  set T : ℕ → ℂ := fun j => Positive.muIntC c ρ (fun x => (Positive.piece L₀ j x : ℂ) * (x : ℂ) ^ (-s)) with hT
  set T0 := Positive.muIntC c ρ (fun x => (Positive.piece0 L₀ x : ℂ) * (x : ℂ) ^ (-s)) with hT0
  have hTb : ∀ j, ‖T j‖ ≤ 2 * CW * (1 + 2 * Positive.cutoffM) * (1 + ‖s‖) * (L₀ * 2 ^ j) ^ (1 - κ - σ₀) := by
    intro j
    have h := D.block_s_bound hW hL₀ j hs
    have hZ : 0 < L₀ * 2 ^ j := by positivity
    have e : (L₀ * 2 ^ j) ^ (-σ₀) * (L₀ * 2 ^ j) ^ (1 - κ) = (L₀ * 2 ^ j) ^ (1 - κ - σ₀) := by
      rw [← Real.rpow_add hZ]; congr 1; ring
    refine h.trans (le_of_eq ?_)
    rw [← e]; ring
  have hTs : Summable fun j => ‖T j‖ :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hTb (hGgeom.summable.mul_left _)
  have hS1 : mellin (fun y => ((Positive.muInt c ρ (fun x => Φ (x * y / Q)) : ℝ) : ℂ)) s =
      (Q : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s * (T0 + ∑' j, T j) := by
    have hθ : ∀ j, MellinConvergent (fun y => ((Positive.thetaW c ρ Φ Q (Positive.piece L₀ j) y : ℝ) : ℂ)) s ∧
        mellin (fun y => ((Positive.thetaW c ρ Φ Q (Positive.piece L₀ j) y : ℝ) : ℂ)) s =
          (Q : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s * T j :=
      fun j => D.mellin_thetaW (Positive.weight_piece hL₀ j) hQ hs
    have hθ0 := D.mellin_thetaW (Positive.weight_piece0 hL₀) hQ hs
    set F : ℕ → ℝ → ℂ := fun j y =>
      (y : ℂ) ^ (s - 1) • ((Positive.thetaW c ρ Φ Q (Positive.piece L₀ j) y : ℝ) : ℂ) with hF
    have hFi : ∀ j, Integrable (F j) (volume.restrict (Set.Ioi 0)) := fun j => (hθ j).1
    have hFs : Summable fun j => ∫ y in Set.Ioi 0, ‖F j y‖ :=
      Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _)
        (fun j => D.integral_block hW hCW hL₀ j hQ hs) (hGgeom.summable.mul_left _)
    have hHas := hasSum_integral_of_summable_integral_norm hFi hFs
    have hpt : EqOn (fun y => ∑' j, F j y) (fun y => (y : ℂ) ^ (s - 1) •
        (((Positive.muInt c ρ (fun x => Φ (x * y / Q)) -
            Positive.thetaW c ρ Φ Q (Positive.piece0 L₀) y : ℝ)) : ℂ)) (Set.Ioi 0) := by
      intro y hy
      have h1 := Complex.ofRealCLM.hasSum (D.hasSum_thetaW hW hCW hL₀ hκ hQ hy)
      simp only [Complex.ofRealCLM_apply] at h1
      exact (h1.mul_left ((y : ℂ) ^ (s - 1))).tsum_eq
    have hI : IntegrableOn (fun y => ∑' j, F j y) (Set.Ioi 0) :=
      Positive.integrable_tsum_of_summable hFi hFs
    have hint := hI.congr_fun hpt measurableSet_Ioi
    have hdec : (fun y => ((Positive.muInt c ρ (fun x => Φ (x * y / Q)) : ℝ) : ℂ)) = fun y =>
        (((Positive.muInt c ρ (fun x => Φ (x * y / Q)) -
            Positive.thetaW c ρ Φ Q (Positive.piece0 L₀) y : ℝ)) : ℂ) +
          ((Positive.thetaW c ρ Φ Q (Positive.piece0 L₀) y : ℝ) : ℂ) := by
      funext y; push_cast; ring
    have hm : mellin (fun y => (((Positive.muInt c ρ (fun x => Φ (x * y / Q)) -
        Positive.thetaW c ρ Φ Q (Positive.piece0 L₀) y : ℝ)) : ℂ)) s =
          ∑' j, (Q : ℂ) ^ s * mellin (fun x => (Φ x : ℂ)) s * T j :=
      calc _ = ∫ y in Set.Ioi 0, ∑' j, F j y := (setIntegral_congr_fun measurableSet_Ioi hpt).symm
        _ = ∑' j, ∫ y in Set.Ioi 0, F j y := hHas.tsum_eq.symm
        _ = _ := tsum_congr fun j => (hθ j).2
    rw [hdec, Positive.mellin_add' hint hθ0.1, hθ0.2, hm, tsum_mul_left]
    ring
  have hQs : (Q : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; rw [hs, Complex.zero_re] at this; linarith [D.σ0])).2
      (Complex.ofReal_ne_zero.2 hQ.ne')
  have hRS : R s = T0 + ∑' j, T j :=
    mul_left_cancel₀ (mul_ne_zero hQs (hG s hs)) ((hR s hs).symm.trans hS1)
  rw [hRS]
  calc ‖T0 + ∑' j, T j‖ ≤ C0 + K1 * (1 + ‖s‖) := by
        refine (norm_add_le _ _).trans (add_le_add (D.block0_bound hL₀ hs) ?_)
        refine (norm_tsum_le_tsum_norm hTs).trans ?_
        refine (hTs.tsum_le_tsum hTb (hGgeom.summable.mul_left _)).trans (le_of_eq ?_)
        rw [tsum_mul_left, hGgeom.tsum_eq, hK1]
        ring
    _ ≤ (C0 + K1) * (2 + |t|) := by
        have h1 : K1 * (1 + ‖s‖) ≤ K1 * (2 + |t|) :=
          mul_le_mul_of_nonneg_left (by linarith) hK1n
        have h2 : C0 ≤ C0 * (2 + |t|) :=
          le_mul_of_one_le_right hC0n (by linarith [abs_nonneg t])
        rw [add_mul]
        linarith

private lemma sum_rpow_neg_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-σ) ≤ (1 + 1 / (1 - σ)) * ((N : ℝ) + 1) ^ (1 - σ) := by
  have h1 : ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-σ) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine continuousOn_id.rpow_const fun x hx => Or.inl ?_
      rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
      simp only [id_eq]
      linarith [hx.1]
    have hmono : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ x ^ (-σ) := fun x hx =>
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk0 hx.1) hx.2 (by linarith)
    have hint := intervalIntegral.integral_mono_on (μ := volume) (by push_cast; linarith)
      intervalIntegrable_const hcont.intervalIntegrable hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    simpa [Nat.cast_add, Nat.cast_one] using hint
  have hmain : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.range (M + 1), (n : ℝ) ^ (-σ) ≤
      1 + ((M : ℝ) ^ (1 - σ)) / (1 - σ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, Real.zero_rpow (show -σ ≠ 0 by linarith), zero_add, Nat.cast_one,
        Real.one_rpow, one_div]
      have : 0 ≤ (1 - σ)⁻¹ := by positivity
      linarith
    | succ k hk ih =>
      rw [Finset.sum_range_succ]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hi := integral_rpow (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (r := -σ) (Or.inl (by linarith))
      have he : -σ + 1 = 1 - σ := by ring
      rw [he] at hi
      have hstep := (h1 k hk).trans_eq hi
      rw [sub_div] at hstep
      linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, Real.zero_rpow (show -σ ≠ 0 by linarith), zero_add, Real.one_rpow, mul_one]
    have : 0 ≤ 1 / (1 - σ) := by positivity
    linarith
  · refine (hmain N hN).trans ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hpow1 : 1 ≤ ((N : ℝ) + 1) ^ (1 - σ) := Real.one_le_rpow hN1 (by linarith)
    have hpow2 : (N : ℝ) ^ (1 - σ) ≤ ((N : ℝ) + 1) ^ (1 - σ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by linarith)
    have hinv : 0 ≤ 1 / (1 - σ) := by positivity
    rw [add_mul, one_mul, one_div_mul_eq_div]
    have : (N : ℝ) ^ (1 - σ) / (1 - σ) ≤ ((N : ℝ) + 1) ^ (1 - σ) / (1 - σ) :=
      div_le_div_of_nonneg_right hpow2 (by linarith)
    linarith

private lemma Bu_tsum_bound {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ}
    (H : Positive.LocFam W rad CW) {L : ℝ} {u : ℕ → Fin Positive.JJ → ℝ} {K θ σ : ℝ}
    (hK : 0 ≤ K) (hκ : 1 < θ + σ)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → |Positive.cu L u p| ≤ rad p ∧
      |Positive.cu L u p| ≤ K * (p : ℝ) ^ (-θ) ∧ |Positive.cu L u p| ≤ 1)
    (hL : ∀ p : ℕ, p.Prime → L ≤ p → 4 * max 1 CW * (p : ℝ) ^ (-σ) ≤ 1) :
    Summable (fun n : ℕ => ‖Positive.Bu W L u n‖ * (n : ℝ) ^ (-σ)) ∧
      ∑' n : ℕ, ‖Positive.Bu W L u n‖ * (n : ℝ) ^ (-σ) ≤
        Real.exp (2 * K * max 1 CW * ∑' n : ℕ, (n : ℝ) ^ (-(1 + (θ + σ - 1)))) := by
  set R : ℝ := max 1 CW with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  set a : ℕ → ℝ := fun p => if (p : ℝ) < L then 0 else |Positive.cu L u p| with hadef
  have ha0 : ∀ p, 0 ≤ a p := fun p => by simp only [hadef]; split_ifs <;> positivity
  have haK : ∀ p : ℕ, p.Prime → a p ≤ K * (p : ℝ) ^ (-θ) := fun p hp => by
    simp only [hadef]
    split_ifs with h
    · positivity
    · exact (hc p hp (not_lt.mp h)).2.1
  have hc0 : ∀ p : ℕ, PowerSeries.constantCoeff (Positive.Bfac W L u p) = 1 := fun p => by
    unfold Positive.Bfac
    split_ifs
    · exact map_one _
    · exact H.c0 p _
  have hPb : ∀ p : ℕ, p.Prime → ∀ k, 1 ≤ k →
      ‖PowerSeries.coeff k (Positive.Bfac W L u p)‖ ≤ a p * R ^ k := by
    intro p hp k hk
    unfold Positive.Bfac
    split_ifs with hpL
    · rw [PowerSeries.coeff_one]
      simp only [show k ≠ 0 by omega, ↓reduceIte, norm_zero]
      exact mul_nonneg (ha0 p) (by positivity)
    · have hLp : L ≤ p := not_lt.mp hpL
      have hap : a p = |Positive.cu L u p| := by simp only [hadef, hpL, ↓reduceIte]
      rw [hap]
      obtain ⟨hcr, -, -⟩ := hc p hp hLp
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [H.c1 p _ hcr, Complex.norm_real, Real.norm_eq_abs, pow_one]
        exact le_mul_of_one_le_right (abs_nonneg _) hR1
      · have h := H.lip p (Positive.cu L u p) 0 k hcr (by rw [abs_zero]; exact H.rad0 p) hk2
        rw [H.zero p k hk2, sub_zero, sub_zero] at h
        refine h.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.cw (le_max_right _ _) k)
          (abs_nonneg _)
  set g : ℕ → ℝ := fun n => ‖Positive.Bu W L u n‖ * (n : ℝ) ^ (-σ) with hgdef
  have hgp : ∀ p : ℕ, p.Prime → ∀ j : ℕ, g (p ^ j) =
      ‖PowerSeries.coeff j (Positive.Bfac W L u p)‖ * ((p : ℝ) ^ (-σ)) ^ j := by
    intro p hp j
    simp only [g, Positive.Bu]
    rw [Boundary.eulerCoeff_prime_pow _ hp (hc0 p) j, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm (j : ℝ)]
  have hgle : ∀ p : ℕ, p.Prime → ∀ j, 1 ≤ j → g (p ^ j) ≤ a p * (R * (p : ℝ) ^ (-σ)) ^ j := by
    intro p hp j hj
    rw [hgp p hp j, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hPb p hp j hj) (by positivity)
  have hm : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := by
    intro m n hmn
    simp only [g, Positive.Bu]
    rw [(Boundary.eulerCoeff_isMultiplicative _).map_mul_of_coprime hmn, norm_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hloc : ∀ p : ℕ, p.Prime → Summable (fun j => g (p ^ (j + 1))) ∧
      ∑' j, g (p ^ (j + 1)) ≤ 2 * K * R * (p : ℝ) ^ (-(1 + (θ + σ - 1))) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    by_cases hap : a p = 0
    · have hz' : ∀ j, g (p ^ (j + 1)) = 0 := fun j =>
        le_antisymm (by simpa [hap] using hgle p hp (j + 1) (by omega)) (by positivity)
      simp only [hz', tsum_zero]
      exact ⟨summable_zero, by positivity⟩
    · have hLp : L ≤ p := by
        by_contra h'
        exact hap (by simp only [hadef, not_le.mp h', ↓reduceIte])
      set q := R * (p : ℝ) ^ (-σ) with hqdef
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 / 2 := by
        have := hL p hp hLp
        linarith
      have hgeo : Summable (fun j : ℕ => a p * q ^ (j + 1)) :=
        ((summable_geometric_of_lt_one hq0 (by linarith)).mul_left (a p * q)).congr
          fun j => by ring
      have hs1 : Summable (fun j => g (p ^ (j + 1))) :=
        Summable.of_nonneg_of_le (fun j => by positivity) (fun j => hgle p hp (j + 1) (by omega)) hgeo
      have h2 : (1 - q)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      refine ⟨hs1, ?_⟩
      calc ∑' j, g (p ^ (j + 1)) ≤ ∑' j, a p * q ^ (j + 1) :=
            hs1.tsum_le_tsum (fun j => hgle p hp (j + 1) (by omega)) hgeo
        _ = a p * q * (1 - q)⁻¹ := by
            rw [show (fun j : ℕ => a p * q ^ (j + 1)) = fun j => a p * q * q ^ j from
              funext fun j => by ring, tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
        _ ≤ a p * q * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (ha0 p) hq0)
        _ ≤ K * (p : ℝ) ^ (-θ) * q * 2 := by
            have := haK p hp
            gcongr
        _ = 2 * K * R * (p : ℝ) ^ (-(1 + (θ + σ - 1))) := by
            rw [hqdef, show -(1 + (θ + σ - 1)) = -θ + -σ by ring, Real.rpow_add hp0]
            ring
  have hs : ∀ p : ℕ, p.Prime → Summable (fun j => g (p ^ j)) := fun p hp =>
    (summable_nat_add_iff 1).1 (hloc p hp).1
  exact NearOne.tsum_mult_le (fun _ => by positivity) (by simp [g])
    (by simp [g, Positive.Bu, Boundary.eulerCoeff_one_apply]) hm hs (by positivity) (by linarith)
    fun p hp => (hloc p hp).2

private lemma rhoF_uniform_bound {Rp : Polynomial ℝ} {ρA : ℝ → ℝ} {ε₁ δ KA : ℝ}
    (hρ : ∀ t : ℝ, 0 < t → ρA t = Rp.eval (Real.log t))
    (hSM : ∀ m : ℝ, 0 < m → |ρA m| ≤ KA * (m ^ (-δ) + m ^ ε₁)) (hKA : 0 ≤ KA)
    {B : ArithmeticFunction ℂ} {σ MB : ℝ} (hσ1 : σ ≤ 1 - δ) (hσ2 : σ ≤ 1 + ε₁)
    (hBs : Summable (fun n : ℕ => ‖B n‖ * (n : ℝ) ^ (-σ)))
    (hBsum : ∑' n : ℕ, ‖B n‖ * (n : ℝ) ^ (-σ) ≤ MB) {x : ℝ} (hx : 0 < x) :
    |Positive.rhoF Rp B x| ≤ KA * MB * (x ^ (-δ) + x ^ ε₁) := by
  have hterm : ∀ n : ℕ, ‖(B n).re / (n : ℝ) * Rp.eval (Real.log x - Real.log n)‖ ≤
      KA * (x ^ (-δ) + x ^ ε₁) * (‖B n‖ * (n : ℝ) ^ (-σ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ArithmeticFunction.map_zero, zero_re, Nat.cast_zero, div_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hKA (by positivity)) (by positivity)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, ← Real.log_div hx.ne' hn0.ne',
      ← hρ (x / n) (div_pos hx hn0)]
    have h1 := hSM (x / n) (div_pos hx hn0)
    rw [Real.div_rpow hx.le hn0.le, Real.div_rpow hx.le hn0.le] at h1
    have hd1 : (n : ℝ) ^ (-δ) = ((n : ℝ) ^ δ)⁻¹ := Real.rpow_neg hn0.le δ
    have h2 : (n : ℝ)⁻¹ * (x ^ (-δ) / (n : ℝ) ^ (-δ)) ≤ x ^ (-δ) * (n : ℝ) ^ (-σ) := by
      rw [div_eq_mul_inv, hd1, inv_inv]
      have : (n : ℝ)⁻¹ * (n : ℝ) ^ δ = (n : ℝ) ^ (-(1 - δ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      calc (n : ℝ)⁻¹ * (x ^ (-δ) * (n : ℝ) ^ δ) = x ^ (-δ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ δ) := by ring
        _ = x ^ (-δ) * (n : ℝ) ^ (-(1 - δ)) := by rw [this]
        _ ≤ x ^ (-δ) * (n : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
              (by positivity)
    have h3 : (n : ℝ)⁻¹ * (x ^ ε₁ / (n : ℝ) ^ ε₁) ≤ x ^ ε₁ * (n : ℝ) ^ (-σ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]
      have : (n : ℝ)⁻¹ * (n : ℝ) ^ (-ε₁) = (n : ℝ) ^ (-(1 + ε₁)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      calc (n : ℝ)⁻¹ * (x ^ ε₁ * (n : ℝ) ^ (-ε₁)) = x ^ ε₁ * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-ε₁)) := by
            ring
        _ = x ^ ε₁ * (n : ℝ) ^ (-(1 + ε₁)) := by rw [this]
        _ ≤ x ^ ε₁ * (n : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
              (by positivity)
    have h4 : |(B n).re| / (n : ℝ) ≤ ‖B n‖ * (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
    calc |(B n).re| / (n : ℝ) * |ρA (x / n)|
        ≤ ‖B n‖ * (n : ℝ)⁻¹ * (KA * (x ^ (-δ) / (n : ℝ) ^ (-δ) + x ^ ε₁ / (n : ℝ) ^ ε₁)) :=
          mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
      _ = KA * ‖B n‖ * ((n : ℝ)⁻¹ * (x ^ (-δ) / (n : ℝ) ^ (-δ)) +
            (n : ℝ)⁻¹ * (x ^ ε₁ / (n : ℝ) ^ ε₁)) := by ring
      _ ≤ KA * ‖B n‖ * (x ^ (-δ) * (n : ℝ) ^ (-σ) + x ^ ε₁ * (n : ℝ) ^ (-σ)) := by gcongr
      _ = KA * (x ^ (-δ) + x ^ ε₁) * (‖B n‖ * (n : ℝ) ^ (-σ)) := by ring
  have hS := (hBs.mul_left (KA * (x ^ (-δ) + x ^ ε₁))).hasSum
  have hbd := tsum_of_norm_bounded hS hterm
  rw [Real.norm_eq_abs, tsum_mul_left] at hbd
  refine hbd.trans ?_
  calc KA * (x ^ (-δ) + x ^ ε₁) * ∑' n : ℕ, ‖B n‖ * (n : ℝ) ^ (-σ)
      ≤ KA * (x ^ (-δ) + x ^ ε₁) * MB := mul_le_mul_of_nonneg_left hBsum (by positivity)
    _ = KA * MB * (x ^ (-δ) + x ^ ε₁) := by ring

private lemma additional_R0_bound {d k : ℕ} (hd3 : 3 ≤ d) (hkd : k < d)
    {δ ε₁ τ b₀ σ₀ Q L KsmM MB CV Kc_ε CWu Cσ0 : ℝ}
    (hδ0 : 0 < δ) (hε₁0 : 0 < ε₁) (hε₁100 : ε₁ ≤ 1 / 100) (hτ0 : 0 < τ) (hδτ : δ < τ)
    (hτd : τ ≤ 1 / (2 * d)) (hb₀def : b₀ = Positive.varpi / 2) (hσ₀def : σ₀ = 1 - b₀)
    (hτb₀ : τ < b₀) (hQ0 : 0 < Q) (hL2 : 2 ≤ L) (hKsmM0 : 0 ≤ KsmM) (hMB0 : 0 ≤ MB)
    (hCV0 : 0 ≤ CV) (hKc_ε0 : 0 ≤ Kc_ε) (hCWu0 : 0 ≤ CWu)
    (hCσ0_le : Kc_ε * 2 ^ ε₁ * (1 + 1 / b₀) * 3 ^ b₀ +
      (KsmM * MB * (2 ^ (b₀ - δ) / (b₀ - δ) + 2 ^ (b₀ + ε₁) / (b₀ + ε₁)) +
        CV * (2 ^ (b₀ - τ) / (b₀ - τ))) +
      2 * CWu * (1 + 2 * Positive.cutoffM) * (1 - (2 : ℝ) ^ (-b₀))⁻¹ ≤ Cσ0)
    {c : ℕ → ℝ} {ϱ : ℝ → ℝ} {F : Coeff} {A : Archimedean} {g : ℂ → ℂ}
    (hFR : Ramanujan F) (hFreal : RealCoeff F) (hcont : Continuation F A k g)
    (hϱc : ContinuousOn ϱ (Set.Ioi 0))
    (hϱint : ∀ y > 0, ∫ x in Set.Ioi 0, ϱ x * Positive.Phi d (x * y / Q) =
      y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j)
    (hsym : ∀ y > 0, twistTheta F (Positive.Phi d) Q y -
        ((y⁻¹ * ∑ j ∈ Finset.range k, c j * Real.log y ^ j : ℝ) : ℂ) =
      ((y⁻¹ : ℝ) : ℂ) * (twistTheta F (Positive.Phi d) Q y⁻¹ -
        ((y * ∑ j ∈ Finset.range k, c j * Real.log y⁻¹ ^ j : ℝ) : ℂ)))
    (hgs : ∀ s : ℂ, 1 < s.re → g s = (s - 1) ^ k * LSeries F s)
    (hF_ε : ∀ m : ℕ, ‖F m‖ ≤ Kc_ε * (m : ℝ) ^ ε₁)
    (hϱ_bd : ∀ x : ℝ, 0 < x → |ϱ x| ≤ KsmM * MB * (x ^ (-δ) + x ^ ε₁))
    (hVb : ∀ x : ℝ, 0 < x → |Positive.Vfun d Q τ x| ≤ CV * x ^ (-τ))
    (hW_e : Positive.WeakBound (fun m => (F m).re) (fun x => ϱ x + Positive.Vfun d Q τ x)
      L (CWu * L ^ Positive.varpi) Positive.varpi) :
    ∀ t : ℝ, ‖value k g (line σ₀ t) - Positive.bandMain d Q τ (line σ₀ t)‖ ≤
      Cσ0 * L ^ (b₀ + ε₁) * (2 + |t|) := by
  have hb₀eq : b₀ = 1 / 1000 := by rw [hb₀def, Positive.varpi]; norm_num
  have hL0pos : 0 < L := by linarith only [hL2]
  have hσ₀pos : 0 < σ₀ := by linarith only [hσ₀def, hb₀eq]
  have hσ₀lt1 : σ₀ < 1 := by linarith only [hσ₀def, hb₀eq]
  have hτσ0 : τ + σ₀ < 1 := by linarith only [hσ₀def, hτb₀]
  set K' := 2 * (KsmM * MB) + CV + Kc_ε with hK'def
  have hK'0 : 0 ≤ K' := by positivity
  have hcb' : ∀ m : ℕ, |(F m).re| ≤ K' * (m : ℝ) ^ ε₁ := fun m =>
    ((Complex.abs_re_le_norm _).trans (hF_ε m)).trans
      (mul_le_mul_of_nonneg_right (by rw [hK'def]; linarith only [mul_nonneg hKsmM0 hMB0, hCV0])
        (by positivity))
  have hρc : ContinuousOn (fun x => ϱ x + Positive.Vfun d Q τ x) (Set.Ioi 0) :=
    hϱc.add (Positive.Vfun_continuousOn hd3 hQ0 hτ0.le)
  have hρb' : ∀ x : ℝ, 0 < x → |ϱ x + Positive.Vfun d Q τ x| ≤ K' * (x ^ (-τ) + x ^ ε₁) :=
    fun x hx => by
      have h1 := hϱ_bd x hx
      have h2 := hVb x hx
      have h3 : x ^ (-δ) ≤ x ^ (-τ) + x ^ ε₁ := by
        rcases le_or_gt x 1 with h | h
        · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith only [hδτ])).trans
            (le_add_of_nonneg_right (by positivity))
        · exact (Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith only [hδ0])).trans
            ((Real.one_le_rpow h.le hε₁0.le).trans (le_add_of_nonneg_left (by positivity)))
      have habs := abs_add_le (ϱ x) (Positive.Vfun d Q τ x)
      have hMBnn := mul_nonneg hKsmM0 hMB0
      have hx1 := Real.rpow_nonneg hx.le (-τ)
      have hx2 := Real.rpow_nonneg hx.le ε₁
      rw [hK'def]
      nlinarith only [h1, h2, h3, habs, hMBnn, hx1, hx2, hCV0, hKc_ε0]
  have hρF_b' : ∀ x : ℝ, 0 < x → |ϱ x| ≤ K' * (x ^ (-τ) + x ^ ε₁) := fun x hx => by
    have h1 := hϱ_bd x hx
    have h3 : x ^ (-δ) ≤ x ^ (-τ) + x ^ ε₁ := by
      rcases le_or_gt x 1 with h | h
      · exact (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith only [hδτ])).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith only [hδ0])).trans
          ((Real.one_le_rpow h.le hε₁0.le).trans (le_add_of_nonneg_left (by positivity)))
    have hMBnn := mul_nonneg hKsmM0 hMB0
    have hx1 := Real.rpow_nonneg hx.le (-τ)
    have hx2 := Real.rpow_nonneg hx.le ε₁
    rw [hK'def]
    nlinarith only [h1, h3, hMBnn, hx1, hx2, hCV0, hKc_ε0]
  obtain ⟨_, D⟩ := Positive.r0data_phi hd3 (c := fun m => (F m).re)
    (ρ := fun x => ϱ x + Positive.Vfun d Q τ x) (σ₀ := σ₀) (β := τ) (ε := ε₁) (K := K')
    hσ₀pos hσ₀lt1 hε₁0.le (by linarith only [hε₁100]) hτ0.le hτσ0 hK'0 (by simp) hcb' hρc hρb'
  obtain ⟨_, D'⟩ := Positive.r0data_phi hd3 (c := fun m => (F m).re) (ρ := ϱ)
    (σ₀ := σ₀) (β := τ) (ε := ε₁) (K := K')
    hσ₀pos hσ₀lt1 hε₁0.le (by linarith only [hε₁100]) hτ0.le hτσ0 hK'0 (by simp) hcb' hϱc hρF_b'
  intro t
  have hR0 := R0_line_explicit D hW_e (by positivity) hL0pos
    (by linarith only [hσ₀def, hb₀def, Positive.varpi_pos]) hQ0
    (R := fun s => value k g s - Positive.bandMain d Q τ s)
    (fun s hs => Positive.H3 hFR hFreal hd3 hkd hQ0 hsym hτ0.le hτd
      (fun y hy => D'.integrable_ρΦ hy hQ0) hϱint hcont.entire hgs
      (by rw [hs]; exact hσ₀pos) (by rw [hs]; exact hσ₀lt1))
    (fun s hs => by
      rw [(Positive.Phi_hasMellin_all hd3 (by rw [hs]; exact hσ₀pos)).2]
      exact pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs]; exact hσ₀pos))) t
  refine hR0.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hsum_bd : ∑ m ∈ Finset.range (⌊2 * L⌋₊ + 1), |(F m).re| * (m : ℝ) ^ (-σ₀) ≤
      Kc_ε * 2 ^ ε₁ * (1 + 1 / b₀) * 3 ^ b₀ * L ^ (b₀ + ε₁) := by
    have hterm : ∀ m ∈ Finset.range (⌊2 * L⌋₊ + 1),
        |(F m).re| * (m : ℝ) ^ (-σ₀) ≤ Kc_ε * (2 * L) ^ ε₁ * (m : ℝ) ^ (-σ₀) := by
      intro m hm
      have hmle : (m : ℝ) ≤ 2 * L :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
          (Nat.floor_le (by linarith only [hL2]))
      calc |(F m).re| * (m : ℝ) ^ (-σ₀) ≤ (Kc_ε * (m : ℝ) ^ ε₁) * (m : ℝ) ^ (-σ₀) :=
            mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hF_ε m)) (by positivity)
        _ ≤ (Kc_ε * (2 * L) ^ ε₁) * (m : ℝ) ^ (-σ₀) := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hs := sum_rpow_neg_le hσ₀pos hσ₀lt1 ⌊2 * L⌋₊
    have he1 : 1 - σ₀ = b₀ := by rw [hσ₀def]; ring
    rw [he1] at hs
    have hfl : (⌊2 * L⌋₊ : ℝ) + 1 ≤ 3 * L := by
      have hfl0 := Nat.floor_le (show (0 : ℝ) ≤ 2 * L by linarith only [hL2])
      linarith only [hfl0, hL2]
    have hb₀pos : 0 < b₀ := by linarith only [hb₀eq]
    calc Kc_ε * (2 * L) ^ ε₁ * ∑ m ∈ Finset.range (⌊2 * L⌋₊ + 1), (m : ℝ) ^ (-σ₀)
        ≤ Kc_ε * (2 * L) ^ ε₁ * ((1 + 1 / b₀) * ((⌊2 * L⌋₊ : ℝ) + 1) ^ b₀) := by gcongr
      _ ≤ Kc_ε * (2 * L) ^ ε₁ * ((1 + 1 / b₀) * (3 * L) ^ b₀) := by gcongr
      _ = Kc_ε * (2 ^ ε₁ * L ^ ε₁) * ((1 + 1 / b₀) * (3 ^ b₀ * L ^ b₀)) := by
          rw [Real.mul_rpow (by norm_num) hL0pos.le, Real.mul_rpow (by norm_num) hL0pos.le]
      _ = Kc_ε * 2 ^ ε₁ * (1 + 1 / b₀) * 3 ^ b₀ * (L ^ b₀ * L ^ ε₁) := by ring
      _ = _ := by rw [← Real.rpow_add hL0pos]
  have hint_bd : ∫ x in Set.Ioi 0,
      |ϱ x + Positive.Vfun d Q τ x| * (|Positive.piece0 L x| * x ^ (-σ₀)) ≤
      (KsmM * MB * (2 ^ (b₀ - δ) / (b₀ - δ) + 2 ^ (b₀ + ε₁) / (b₀ + ε₁)) +
        CV * (2 ^ (b₀ - τ) / (b₀ - τ))) * L ^ (b₀ + ε₁) := by
    have hsub : Set.Ioc 0 (2 * L) ⊆ Set.Ioi 0 := fun _ hx => hx.1
    have hdiff : ∀ x ∈ Set.Ioi 0 \ Set.Ioc 0 (2 * L),
        |ϱ x + Positive.Vfun d Q τ x| * (|Positive.piece0 L x| * x ^ (-σ₀)) = 0 := by
      intro x hx
      have hgt : 2 * L < x := by
        by_contra hle; exact hx.2 ⟨hx.1, not_lt.mp hle⟩
      rw [Positive.piece0_eq_zero hL0pos hgt.le, abs_zero, zero_mul, mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hdiff]
    have hbδ : 0 < b₀ - δ := by linarith only [hδτ, hτb₀]
    have hbτ : 0 < b₀ - τ := by linarith only [hτb₀]
    have h2Lpos : 0 < 2 * L := by linarith only [hL2]
    have hi1 : -1 < -δ - σ₀ := by linarith only [hσ₀def, hbδ]
    have hi2 : -1 < ε₁ - σ₀ := by linarith only [hσ₀def, hb₀eq, hε₁0]
    have hi3 : -1 < -τ - σ₀ := by linarith only [hσ₀def, hbτ]
    have h1a' : IntegrableOn (fun x : ℝ => KsmM * MB * x ^ (-δ - σ₀)) (Set.Ioc 0 (2 * L)) :=
      (Positive.integrableOn_Ioc_rpow h2Lpos.le hi1).const_mul _
    have h1b' : IntegrableOn (fun x : ℝ => KsmM * MB * x ^ (ε₁ - σ₀)) (Set.Ioc 0 (2 * L)) :=
      (Positive.integrableOn_Ioc_rpow h2Lpos.le hi2).const_mul _
    have h1c' : IntegrableOn (fun x : ℝ => CV * x ^ (-τ - σ₀)) (Set.Ioc 0 (2 * L)) :=
      (Positive.integrableOn_Ioc_rpow h2Lpos.le hi3).const_mul _
    have h1 : IntegrableOn (fun x : ℝ =>
        KsmM * MB * x ^ (-δ - σ₀) + KsmM * MB * x ^ (ε₁ - σ₀) + CV * x ^ (-τ - σ₀))
        (Set.Ioc 0 (2 * L)) := (h1a'.add h1b').add h1c'
    have hpt_le : ∀ x ∈ Set.Ioc 0 (2 * L),
        |ϱ x + Positive.Vfun d Q τ x| * (|Positive.piece0 L x| * x ^ (-σ₀)) ≤
        KsmM * MB * x ^ (-δ - σ₀) + KsmM * MB * x ^ (ε₁ - σ₀) + CV * x ^ (-τ - σ₀) := by
      intro x hx
      have hp0 : |Positive.piece0 L x| ≤ 1 := (Positive.weight_piece0 hL0pos).le x hx.1
      have h1a := hϱ_bd x hx.1
      have h1b := hVb x hx.1
      have h1c := abs_add_le (ϱ x) (Positive.Vfun d Q τ x)
      have he1 : x ^ (-δ) * x ^ (-σ₀) = x ^ (-δ - σ₀) := by rw [← Real.rpow_add hx.1]; ring_nf
      have he2 : x ^ ε₁ * x ^ (-σ₀) = x ^ (ε₁ - σ₀) := by rw [← Real.rpow_add hx.1]; ring_nf
      have he3 : x ^ (-τ) * x ^ (-σ₀) = x ^ (-τ - σ₀) := by rw [← Real.rpow_add hx.1]; ring_nf
      calc _ ≤ (KsmM * MB * (x ^ (-δ) + x ^ ε₁) + CV * x ^ (-τ)) * (1 * x ^ (-σ₀)) :=
            mul_le_mul (by linarith only [h1a, h1b, h1c])
              (mul_le_mul_of_nonneg_right hp0 (Real.rpow_nonneg hx.1.le _))
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx.1.le _))
              (add_nonneg
                (mul_nonneg (mul_nonneg hKsmM0 hMB0)
                  (add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.1.le _)))
                (mul_nonneg hCV0 (Real.rpow_nonneg hx.1.le _)))
        _ = KsmM * MB * (x ^ (-δ) * x ^ (-σ₀)) + KsmM * MB * (x ^ ε₁ * x ^ (-σ₀)) +
              CV * (x ^ (-τ) * x ^ (-σ₀)) := by ring
        _ = _ := by rw [he1, he2, he3]
    have h0 : IntegrableOn (fun x : ℝ =>
        |ϱ x + Positive.Vfun d Q τ x| * (|Positive.piece0 L x| * x ^ (-σ₀)))
        (Set.Ioc 0 (2 * L)) := by
      refine h1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
      · exact ((hρc.mono hsub).abs.mul (((Positive.weight_piece0 hL0pos).cont.continuousOn).abs.mul
          (continuousOn_id.rpow_const fun x hx => Or.inl hx.1.ne'))).aestronglyMeasurable
          measurableSet_Ioc
      · rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx.1.le _)))]
        exact hpt_le x hx
    have h1ab' : IntegrableOn (fun x : ℝ =>
        KsmM * MB * x ^ (-δ - σ₀) + KsmM * MB * x ^ (ε₁ - σ₀)) (Set.Ioc 0 (2 * L)) :=
      h1a'.add h1b'
    refine (setIntegral_mono_on h0 h1 measurableSet_Ioc hpt_le).trans ?_
    rw [integral_add h1ab' h1c', integral_add h1a' h1b',
      integral_const_mul, integral_const_mul, integral_const_mul,
      Positive.integral_Ioc_rpow h2Lpos.le hi1, Positive.integral_Ioc_rpow h2Lpos.le hi2,
      Positive.integral_Ioc_rpow h2Lpos.le hi3]
    have e1 : -δ - σ₀ + 1 = b₀ - δ := by rw [hσ₀def]; ring
    have e2 : ε₁ - σ₀ + 1 = b₀ + ε₁ := by rw [hσ₀def]; ring
    have e3 : -τ - σ₀ + 1 = b₀ - τ := by rw [hσ₀def]; ring
    rw [e1, e2, e3, Real.mul_rpow (by norm_num) hL0pos.le,
      Real.mul_rpow (by norm_num) hL0pos.le, Real.mul_rpow (by norm_num) hL0pos.le]
    have hL1' : L ^ (b₀ - δ) ≤ L ^ (b₀ + ε₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2]) (by linarith only [hδ0, hε₁0])
    have hL2' : L ^ (b₀ - τ) ≤ L ^ (b₀ + ε₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2]) (by linarith only [hτ0, hε₁0])
    have hM0 : 0 ≤ KsmM * MB := mul_nonneg hKsmM0 hMB0
    calc KsmM * MB * (2 ^ (b₀ - δ) * L ^ (b₀ - δ) / (b₀ - δ)) +
          KsmM * MB * (2 ^ (b₀ + ε₁) * L ^ (b₀ + ε₁) / (b₀ + ε₁)) +
          CV * (2 ^ (b₀ - τ) * L ^ (b₀ - τ) / (b₀ - τ))
        ≤ KsmM * MB * (2 ^ (b₀ - δ) * L ^ (b₀ + ε₁) / (b₀ - δ)) +
          KsmM * MB * (2 ^ (b₀ + ε₁) * L ^ (b₀ + ε₁) / (b₀ + ε₁)) +
          CV * (2 ^ (b₀ - τ) * L ^ (b₀ + ε₁) / (b₀ - τ)) := by gcongr
      _ = _ := by ring
  have hK1_bd : 2 * (CWu * L ^ Positive.varpi) * (1 + 2 * Positive.cutoffM) *
      (L ^ (1 - Positive.varpi - σ₀) * (1 - (2 : ℝ) ^ (1 - Positive.varpi - σ₀))⁻¹) ≤
      2 * CWu * (1 + 2 * Positive.cutoffM) * (1 - (2 : ℝ) ^ (-b₀))⁻¹ * L ^ (b₀ + ε₁) := by
    have e1 : 1 - Positive.varpi - σ₀ = -b₀ := by rw [hσ₀def, hb₀def]; ring
    rw [e1]
    have e2 : L ^ Positive.varpi * L ^ (-b₀) = L ^ b₀ := by
      rw [← Real.rpow_add hL0pos, hb₀def]; congr 1; ring
    have hL3 : L ^ b₀ ≤ L ^ (b₀ + ε₁) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2]) (by linarith only [hε₁0])
    have h2b : 0 < 1 - (2 : ℝ) ^ (-b₀) := by
      have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (by linarith only [hb₀eq] : -b₀ < 0)
      linarith only [hlt]
    have hM := Positive.cutoffM_nonneg
    calc 2 * (CWu * L ^ Positive.varpi) * (1 + 2 * Positive.cutoffM) *
          (L ^ (-b₀) * (1 - (2 : ℝ) ^ (-b₀))⁻¹)
        = 2 * CWu * (1 + 2 * Positive.cutoffM) * (1 - (2 : ℝ) ^ (-b₀))⁻¹ *
            (L ^ Positive.varpi * L ^ (-b₀)) := by ring
      _ = 2 * CWu * (1 + 2 * Positive.cutoffM) * (1 - (2 : ℝ) ^ (-b₀))⁻¹ * L ^ b₀ := by rw [e2]
      _ ≤ _ := by gcongr
  have hLpos : 0 ≤ L ^ (b₀ + ε₁) := Real.rpow_nonneg hL0pos.le _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hCσ0_le hLpos)
  linarith only [hsum_bd, hint_bd, hK1_bd]

theorem near_additional : NearOne.Additional := by
  intro η hη0 hη1 k N R₀ hR₀
  obtain ⟨dg, hdg⟩ := NearOne.exists_traceFam_gen ((k : ℝ) + N + 1)
  obtain ⟨dp, hdp⟩ := NearOne.exists_traceFam_pos ((k : ℝ) + N + 1)
  refine ⟨max (max dg dp) (k + 4000), fun d hd ℓ hℓ => ?_⟩
  have hddg : dg ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hddp : dp ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hdk : k + 4000 ≤ d := (le_max_right _ _).trans hd
  have hd4000 : 4000 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hkd : k < d := by omega
  have hdR : (4000 : ℝ) ≤ d := by exact_mod_cast hd4000
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨CWg, hCWg, hg⟩ := hdg d hddg
  obtain ⟨CWp, hCWp, hp⟩ := hdp d hddp
  set CW := max CWg CWp with hCWdef
  have hCW1 : 1 ≤ CW := hCWg.trans (le_max_left _ _)
  set δ : ℝ := η / (1000 * d) with hδdef
  set ε₁ : ℝ := η / (48 * d) with hε₁def
  set θ : ℝ := η / (32 * d) with hθdef
  set τ : ℝ := η / (4 * d) with hτdef
  set b₀ : ℝ := Positive.varpi / 2 with hb₀def
  set σ₀ : ℝ := 1 - b₀ with hσ₀def
  have hb₀eq : b₀ = 1 / 1000 := by rw [hb₀def, Positive.varpi]; norm_num
  have hδ0 : 0 < δ := by positivity
  have hδtiny : δ ≤ 1 / 1000 := by
    rw [hδdef, div_le_iff₀ (by positivity)]; linarith only [hη1, hdR]
  have hδ4 : δ ≤ 1 / 4 := by linarith only [hδtiny]
  have hδ2 : δ < 1 / 2 := by linarith only [hδtiny]
  have hδ5 : δ < 1 / 5 := by linarith only [hδtiny]
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁100 : ε₁ ≤ 1 / 100 := by
    rw [hε₁def, div_le_iff₀ (by positivity)]; linarith only [hη1, hdR]
  have hτ0 : 0 < τ := by positivity
  have hτd : τ ≤ 1 / (2 * d) := by
    rw [hτdef, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hη1, hd0]
  have hτϖ : τ ≤ Positive.varpi := by
    rw [hτdef, Positive.varpi, div_le_iff₀ (by positivity)]; linarith
  have hδτ : δ < τ := div_lt_div_of_pos_left hη0 (by positivity) (by linarith)
  have hετ : ε₁ ≤ τ / 12 := le_of_eq (by rw [hε₁def, hτdef]; field_simp; ring)
  have hθ0 : 0 < θ := by positivity
  have hθτ : θ = τ / 8 := by rw [hθdef, hτdef]; field_simp; ring
  have hθ1500 : θ < 1 / 1500 := by rw [hθdef, div_lt_iff₀ (by positivity)]; linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hβθ : 27 / 7 * δ < θ := by
    rw [hδdef, hθdef, show η / (1000 * d) = (η / d) / 1000 by field_simp,
      show η / (32 * d) = (η / d) / 32 by field_simp]
    have : 0 < η / d := by positivity
    linarith
  have hδθ : δ < θ := by linarith only [hβθ, hδ0]
  have hδθ2 : δ < θ / 2 := by
    rw [hδdef, hθdef, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hη0, hd0]
  have hδτ16 : δ < 3 * τ / 16 := by
    rw [hδdef, hτdef, mul_div_assoc', div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hη0, hd0]
  have hτ_half : τ < 1 / 2 := by
    rw [hτdef, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hη1, hdR]
  have hkap : (Positive.JJ : ℝ) + 1 < Positive.kapR d := by
    unfold Positive.kapR Positive.varpi Positive.JJ; push_cast; linarith
  have hSM_all : ∀ e : ℕ, ∃ K : ℝ, ∀ (Z : Finset ℂ) (α : ℕ → Fin d → ℂ),
      NearOne.AHyp d ℓ k N δ R₀ Z α →
      Positive.SM (NearOne.cRe (NearOne.Acoef d ℓ e α))
        (NearOne.ρRe (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z α))
          (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) ε₁ δ K ∧
      Positive.SM (NearOne.cRe (NearOne.Bcoef d ℓ e α))
        (NearOne.ρRe (NearOne.FB k Z (NearOne.Dinv d ℓ e k Z α))
          (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) ε₁ δ K :=
    fun e => NearOne.SM_AB Theorems.riemannHypothesis d ℓ e k N hδ0 hδ4 hε₁0 hε₁100 (by linarith)
  choose Ksm hKsm using hSM_all
  obtain ⟨CV, hCV0, hVb⟩ := Positive.Vfun_bound hd3 hτ0.le hτd
  obtain ⟨Lmass, hLmass⟩ := Positive.mass_ev hCW1 hθ0.le (show θ < 1 / 2000 by
    rw [hθdef, div_lt_iff₀ (by positivity)]; linarith) (by norm_num)
  obtain ⟨P1, hP1_3, hP1⟩ := Positive.exists_large (θ := θ) (β := 27 / 7 * δ) (C := CW)
    (M := max 1 CW) hβθ (by linarith)
  obtain ⟨P2, -, hP2⟩ := Positive.exists_large (θ := 1) (β := 0) (C := 0) (M := max 1 CW)
    one_pos le_rfl
  obtain ⟨m1, hm1⟩ := pow_unbounded_of_one_lt (max P1 (max P2 (Lmass : ℝ)))
    (by norm_num : (1 : ℝ) < 2)
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
  have hfix_ev : ∀ᶠ n : ℕ in atTop, ∀ e ∈ ({k, d} : Finset ℕ),
      ∀ (cA : ℕ → ℝ) (ρA : ℝ → ℝ) (cB : ℕ → ℝ) (ρB : ℝ → ℝ)
        (P : Positive.PK d cA ρA ε₁ δ (Ksm e) cB ρB ε₁ δ (Ksm e) τ)
        (W : ℕ → ℝ → PowerSeries ℂ) (rad : ℕ → ℝ) (CW' : ℝ),
        Positive.LocH W rad CW' CW θ (((ℓ : ℝ) ^ n) ^ (7 / 20 : ℝ)) →
          Positive.FixOut P CW θ ((ℓ : ℝ) ^ n) W :=
    (eventually_all_finset _).mpr fun e _ =>
      (tendsto_pow_atTop_atTop_of_one_lt hℓ1).eventually
        (Positive.fix_ev hd3 hτ0 hτd hθτ hθ1500 hCW1)
  obtain ⟨nfix, hnfix⟩ := eventually_atTop.mp hfix_ev
  obtain ⟨Kc_ε, hKc_ε0, hKc_ε⟩ := NearOne.coef_bound_of_maj (2 * d) hε₁0
  set MB : ℝ := Real.exp (2 * CW * max 1 CW *
    ∑' n : ℕ, (n : ℝ) ^ (-(1 + (θ + (1 - θ / 2) - 1)))) with hMBdef
  have hMB0 : 0 ≤ MB := (Real.exp_pos _).le
  set KsmM : ℝ := max 0 (max (Ksm k) (Ksm d)) with hKsmMdef
  have hKsmM0 : 0 ≤ KsmM := le_max_left _ _
  have hKsm_le : ∀ e : ℕ, (e = k ∨ e = d) → Ksm e ≤ KsmM := by
    rintro e (rfl | rfl)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let CW_of : ℕ → ℝ := fun e =>
    (5 * Ksm e * 5 ^ (4 / 5 : ℝ) + Positive.CW1 (Ksm e) δ) * Positive.M1c +
    (CV + Positive.kEE d δ (Ksm e) * Positive.M1c) *
      (2 * (Ksm e * (Positive.CG Positive.varpi δ ε₁ + Positive.CG τ δ ε₁) *
        (5 * Ksm e * 5 ^ (4 / 5 : ℝ) / (1 / 5 - δ) + Positive.CW1 (Ksm e) δ / (1 / 25 - ε₁)) +
        3 * Positive.paperUConst d δ (Ksm e) ε₁ δ (Ksm e) τ)) +
    3 * (Positive.kEE d δ (Ksm e) * Positive.M1c)
  set CWu : ℝ := max 0 (max (CW_of k) (CW_of d)) with hCWudef
  have hCWu0 : 0 ≤ CWu := le_max_left _ _
  have hCW_le_of : ∀ e : ℕ, (e = k ∨ e = d) → CW_of e ≤ CWu := by
    rintro e (rfl | rfl)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  set Cσ0 : ℝ := max 1 (Kc_ε * 2 ^ ε₁ * (1 + 1 / b₀) * 3 ^ b₀ +
    (KsmM * MB * (2 ^ (b₀ - δ) / (b₀ - δ) + 2 ^ (b₀ + ε₁) / (b₀ + ε₁)) +
      CV * (2 ^ (b₀ - τ) / (b₀ - τ))) +
    2 * CWu * (1 + 2 * Positive.cutoffM) * (1 - (2 : ℝ) ^ (-b₀))⁻¹) with hCσ0def
  refine ⟨max nfix (max 3 (3 * m1)), fun n hn e he Z hZ => ?_⟩
  have hnfix' : nfix ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnm1 : 3 * m1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hℓL, hm1L⟩ := Positive.L_bounds hℓ.two_le hn3 hnm1
  set Q : ℝ := (ℓ : ℝ) ^ n with hQdef
  set L : ℝ := Q ^ (7 / 20 : ℝ) with hLdef
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)
  have hQ0 : 0 < Q := by linarith only [hQ1]
  have hL2s : 2 < L := lt_of_le_of_lt (by exact_mod_cast hℓ.two_le) hℓL
  have hL2 := hL2s.le
  have hP1L : P1 < L := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hm1 hm1L)
  have hP2L : P2 < L := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_of_lt_of_le hm1 hm1L)
  have hLmL : (Lmass : ℝ) < L := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_of_lt_of_le hm1 hm1L)
  have hQδ1 : Q ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith only [hδ0])
  have hQδ0 : 0 < Q ^ (-δ) := Real.rpow_pos_of_pos hQ0 _
  set cb : ℕ → ℝ := fun p => (p : ℝ) ^ (-θ) * (CW * Real.log p ^ (-(3 : ℝ))) with hcb
  have hbig : ∀ p : ℕ, L ≤ p → cb p ≤ CW * (p : ℝ) ^ (-θ) ∧
      16 * (1 + Real.log p) ^ 6 * cb p ≤ Q ^ (-δ) * (p : ℝ) ^ (-δ) ∧
      cb p ≤ Q ^ (-δ) / 16 ∧ 4 * max 1 CW * (p : ℝ) ^ (-(1 - δ)) ≤ 1 := fun p hp =>
    Positive.cb_bounds hδ0 hδ4 hQ1 hP1_3 (by linarith only [hCW1]) (hP1 p ((le_of_lt hP1L).trans hp))
      ((le_of_lt hP1L).trans hp) hp
  set T : ℕ → ℝ := fun p => if p.Prime ∧ p ≠ ℓ then (NearOne.trace k Z p).re else 1 with hTdef
  have hTp : ∀ p : ℕ, p.Prime → p ≠ ℓ → T p = (NearOne.trace k Z p).re := fun p hp hpl => by
    simp only [hTdef, hp, ne_eq, hpl, not_false_eq_true, and_self, ↓reduceIte]
  have hTabs : ∀ p, |T p| ≤ (k : ℝ) + N + 1 := by
    intro p
    by_cases h : p.Prime ∧ p ≠ ℓ
    · rw [hTp p h.1 h.2]
      have htr := (Complex.abs_re_le_norm _).trans
        (Positive.norm_trace_le (k := k) hZ.1 (fun z hz => (hZ.2.2.1 z hz).1) h.1)
      linarith only [htr]
    · simp only [hTdef, h, ↓reduceIte, abs_one]
      have hkn : (0 : ℝ) ≤ k + N := by positivity
      linarith only [hkn]
  have hTlow : (1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ≠ ℓ → Q ^ (-δ) / 4 ≤ (NearOne.trace k Z p).re) →
      ∀ p, Q ^ (-δ) / 4 ≤ T p := by
    intro hpos p
    by_cases h : p.Prime ∧ p ≠ ℓ
    · rw [hTp p h.1 h.2]
      exact hpos.2 p h.1 h.2
    · simp only [hTdef, h, ↓reduceIte]
      linarith only [hQδ1]
  obtain ⟨v, rad, hfam, hrad0, hradL, hpp⟩ :=
    Positive.exists_fam (d := d) (L := L) (cb := cb) (by linarith only [hCWg, hCWdef])
      (by linarith only [hCWp, hCWdef]) hTabs hg hp hQδ0 hQδ1 hTlow fun p hp => (hbig p hp).2.2.1
  have hA : NearOne.AHyp d ℓ k N δ R₀ Z (fun p => v p 0) :=
    { card := hZ.1
      re0 := fun z hz => (hZ.2.2.1 z hz).1
      re1 := fun z hz => (hZ.2.2.1 z hz).2.1
      norm := fun z hz => (hZ.2.2.1 z hz).2.2
      unit := fun p i => ((hfam p).norm 0 i).le
      trace := fun p hp hpl => by
        rw [(hfam p).tr 0 (by rw [abs_zero]; exact hrad0 p), hTp p hp hpl]
        have hre : (((NearOne.trace k Z p).re : ℝ) : ℂ) = NearOne.trace k Z p :=
          Complex.ext (by simp) (by simp [Positive.trace_im hZ.2.1 p])
        rw [Complex.ofReal_zero, add_zero, hre]
        rfl }
  have hLoc : Positive.LocH (fun p b => NearOne.Wv (v p) b) rad CW CW θ L :=
    { fam := NearOne.locFam_of_traceFam (by linarith only [hCW1]) hrad0 hfam
      cw := le_rfl
      c1 := hCW1
      θ0 := hθ0.le
      θ1 := hθ1
      L2 := hL2s
      rad := fun p hp => hradL p hp
      one := fun p hp => by
        have h16 := (hbig p hp).2.2.1
        linarith only [h16, hQδ1] }
  obtain ⟨hSM_A, hSM_B⟩ := hKsm e Z (fun p => v p 0) hA
  let P : Positive.PK d (NearOne.cRe (NearOne.Acoef d ℓ e (fun p => v p 0)))
      (NearOne.ρRe (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z (fun p => v p 0)))
        (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1)))
      ε₁ δ (Ksm e) (NearOne.cRe (NearOne.Bcoef d ℓ e (fun p => v p 0)))
      (NearOne.ρRe (NearOne.FB k Z (NearOne.Dinv d ℓ e k Z (fun p => v p 0)))
        (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1)))
      ε₁ δ (Ksm e) τ :=
    ⟨hSM_A, hSM_B, hδ0.le, hδ2, hδ0.le, hδτ, hτϖ, hετ, hkap⟩
  have hemem : e ∈ ({k, d} : Finset ℕ) := by rcases he with rfl | rfl <;> simp
  obtain ⟨hQgt, hgG, Uop, hUop, hUf, Vop, hVop, u, hu, hfix, hrow, hrowle, hcb_u⟩ :=
    hnfix n hnfix' e hemem _ _ _ _ P (fun p b => NearOne.Wv (v p) b) rad CW hLoc
  obtain ⟨cpoly, hcpoly⟩ := Positive.rhoA_poly Theorems.riemannHypothesis (e := e) (δ := δ)
    (ε₁ := ε₁) hδ0 hδ5 hε₁0 (by linarith only [hR₀]) hA
  set Rp : Polynomial ℝ := ∑ j ∈ Finset.range k, Polynomial.C ((cpoly j).re) * Polynomial.X ^ j
    with hRpdef
  have hRp : Rp.degree < k := Positive.degree_monoSum_lt k _
  have hρ : ∀ t : ℝ, 0 < t →
      NearOne.ρRe (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z (fun p => v p 0)))
        (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1)) t = Rp.eval (Real.log t) := by
    intro t ht
    rw [Positive.eval_monoSum, NearOne.ρRe, Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
      hcpoly t ht, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have hcu : ∀ p : ℕ, |Positive.cu L u p| ≤ rad p := by
    intro p
    by_cases hp : L ≤ p
    · exact (hcb_u p hp).trans (hradL p hp)
    · have : Positive.cu L u p = 0 := by simp only [Positive.cu, hp, ↓reduceIte]
      rw [this, abs_zero]
      exact hrad0 p
  set U : ℕ → Matrix (Fin d) (Fin d) ℂ := fun p => Matrix.diagonal (v p (Positive.cu L u p)) with hUdef
  set F : Coeff := eulerCoeff (NearOne.localFactor d ℓ e U) with hFdef
  have hFeq : F = NearOne.Acoef d ℓ e (fun p => v p 0) *
      Positive.Bu (fun p b => NearOne.Wv (v p) b) L u := NearOne.localFactor_eq hℓL v u
  have hnorm : ∀ p : ℕ, p.Prime → ∀ i, ‖v p (Positive.cu L u p) i‖ ≤ 1 :=
    fun p _ i => ((hfam p).norm _ i).le
  have hRG : Ramanujan F ∧ GlobalEuler F := NearOne.ramanujan_globalEuler_localFactor hnorm
  have hreal : RealCoeff F :=
    NearOne.realCoeff_localFactor (w := fun p => v p (Positive.cu L u p))
      (fun p _ _ => (hfam p).real _)
  have hc_sub : ∀ p : ℕ, p.Prime → L ≤ p → |Positive.cu L u p| ≤ rad p ∧
      |Positive.cu L u p| ≤ CW * (p : ℝ) ^ (-θ) ∧ |Positive.cu L u p| ≤ 1 := by
    intro p _ hp
    obtain ⟨h1, -, h2, -⟩ := hbig p hp
    exact ⟨hcu p, (hcb_u p hp).trans h1, by linarith only [hcb_u p hp, h2, hQδ1]⟩
  have hLs_θ : ∀ p : ℕ, p.Prime → L ≤ p → 4 * max 1 CW * (p : ℝ) ^ (-(1 - θ / 2)) ≤ 1 := by
    intro p _ hp
    have hPp : P2 ≤ p := by linarith only [hP2L, hp]
    have hp1 : (1 : ℝ) ≤ p := by linarith only [hL2, hp]
    have h4 := (hP2 p hPp).2
    have hle : (p : ℝ) ^ (-(1 - θ / 2)) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hθ1])
    calc 4 * max 1 CW * (p : ℝ) ^ (-(1 - θ / 2)) ≤ 4 * max 1 CW * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ ≤ 1 := h4
  have hBu := NearOne.Bu_props hLoc.fam (K := CW) (σ := 1 - θ / 2)
    (by linarith only [hCW1]) (by linarith only [hθ0]) hc_sub hLs_θ
  have hBu_sum := Bu_tsum_bound hLoc.fam (K := CW) (θ := θ) (σ := 1 - θ / 2)
    (by linarith only [hCW1]) (by linarith only [hθ0]) hc_sub hLs_θ
  have hS2 := Positive.hS2_of_summable (B := Positive.Bu (fun p b => NearOne.Wv (v p) b) L u)
    (σ := 1 - θ / 2) (by linarith only [hθ0]) (hBu.1 _ (by simp))
  have hAR : Ramanujan (NearOne.Acoef d ℓ e (fun p => v p 0)) := by
    rw [Positive.Acoef_eq_localFactor]
    exact (NearOne.ramanujan_globalEuler_localFactor (w := fun p => v p 0)
      fun p _ i => ((hfam p).norm 0 i).le).1
  have hAre : RealCoeff (NearOne.Acoef d ℓ e (fun p => v p 0)) := by
    rw [Positive.Acoef_eq_localFactor]
    exact NearOne.realCoeff_localFactor (w := fun p => v p 0) fun p _ _ => (hfam p).real 0
  have hS1 := Positive.hS1_of (Positive.summable_rpow_of_ramanujan hAR)
    (Positive.summable_rpow_of_LSeries (B := Positive.Bu (fun p b => NearOne.Wv (v p) b) L u)
      (σ := 1 - θ / 2) (by linarith only [hθ0]) (hBu.1 _ (by simp)))
  have hBim := Positive.Bu_im hLoc.fam L u
  have hsym := Positive.symPart_core Theorems.riemannHypothesis hd3 hδ0 hδ5 hε₁0 hε₁100
    (zero_le_one.trans hR₀) hδθ2 hδτ16 hτ_half hτd hτ0.le hθ0.le hθ1
    hZ.2.1 hfam hA hLoc hRp hu P hQgt hgG Uop hUop hUf Vop hVop hfix hrow hrowle hρ hS1 hS2 hAre
    hBim hLs_θ
  obtain ⟨A, hAd, -, g, hcont, hNFE, hgs, hstrip, -⟩ :=
    Positive.fePhi hRG.1 hreal hd3 hkd hQ0 _ (by rw [hFeq]; exact hsym)
  have hS : SelbergClass F := ⟨Boundary.eulerCoeff_one_apply _, hRG.1, hRG.2, A, k, g, hcont⟩
  have hM1 := hLmass L hL2 (by
    unfold Positive.Lnat
    exact_mod_cast hLmL.le.trans (Nat.le_ceil L))
  have hVn := Positive.V_bound hd3 hQ0 hτ0.le (hVb Q hQ0) hCV0 Vop hVop
  have hconj : ∀ p, NearOne.ConjClosed (v p 0) := fun p =>
    NearOne.conjClosed_of_real ((hfam p).real 0)
  have hL0pos : (0 : ℝ) < L := by linarith only [hL2]
  have hconv := Positive.hconv_of hAre hBim hRp hS2 hρ hd3 hQ0 hτ0.le Vop hVop hL0pos
  have hSBSA := Positive.hSBSA_of Theorems.riemannHypothesis d ℓ e k N hδ0 hδ5 hε₁0 hε₁100
    (zero_le_one.trans hR₀) hA hconj hZ.2.1 hρ hL0pos hL0pos.le
  have hBs := Positive.summable_norm_rpow (σ := 1 - θ / 2) (hBu.1 _ (by simp))
  have hRs : ∀ Zt Nt : ℝ, L ≤ Zt → ∀ f f' : ℝ → ℝ, Positive.TestFn Zt Nt f f' →
      Summable (fun m : ℕ => Positive.Ru (fun p b => NearOne.Wv (v p) b) L u m *
        (if m = 1 ∨ L ≤ m then
          Positive.SB (NearOne.cRe (NearOne.Acoef d ℓ e (fun p => v p 0)))
            (NearOne.ρRe (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z (fun p => v p 0)))
              (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1))) f m
          else 0)) := by
    intro Zt Nt hZt f f' hf
    have hKA := P.hA.K_nonneg
    have hN := hf.N_nonneg
    have h1δ : 0 < 1 - δ := by linarith only [hδtiny]
    exact Positive.summable_Rs (by linarith only [hL2] : 1 ≤ L) (by positivity) (by linarith only [hδθ2])
      (fun y hy => Positive.SB_test_decay P.hA P.βA0 (by linarith only [hδtiny]) hf (by linarith only [hZt, hL0pos]) hy) hBs
  have hW_sharp := weakBound_sharp P hQgt hgG Uop hUop hUf Vop hVn hLoc.fam (by linarith only [hCW1]) hu hδθ
    hδτ16 (by linarith only [hδtiny])
    (by linarith only [hε₁100]) hfix (Positive.abs_Ru_le hLoc hu) (Positive.mB_nonneg (by linarith only [hCW1])) hrow hrowle
    (fun p hp => (hcb_u p hp).trans (hradL p hp)) hM1.1 hM1.2 hconv hRs hSBSA
  have hF_maj : ∀ p : ℕ, p.Prime →
      NearOne.Maj (NearOne.Aloc d ℓ e (fun p => v p (Positive.cu L u p)) p) (2 * d) := fun p _ =>
    (NearOne.maj_Aloc (fun p i => ((hfam p).norm _ i).le) p).mono (by omega)
  have hF_eq_A : F = NearOne.Acoef d ℓ e (fun p => v p (Positive.cu L u p)) :=
    (Positive.Acoef_eq_localFactor _).symm
  have hF_ε : ∀ m : ℕ, ‖F m‖ ≤ Kc_ε * (m : ℝ) ^ ε₁ := fun m => by
    rw [hF_eq_A]; exact hKc_ε _ hF_maj m
  have hρA_bd : ∀ m : ℝ, 0 < m →
      |NearOne.ρRe (NearOne.FA k Z (NearOne.Dcoef d ℓ e k Z (fun p => v p 0)))
        (NearOne.boxL δ (R₀ + 1)) (NearOne.boxR ε₁ (R₀ + 1)) m| ≤
        KsmM * (m ^ (-δ) + m ^ ε₁) := by
    intro m hm
    have hK := hKsm_le e he
    rcases le_or_gt m 1 with h1 | h1
    · calc _ ≤ Ksm e * m ^ (-δ) := hSM_A.dens0 m hm h1
        _ ≤ KsmM * m ^ (-δ) := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hm.le _)
        _ ≤ KsmM * (m ^ (-δ) + m ^ ε₁) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hm.le _)) hKsmM0
    · calc _ ≤ Ksm e * m ^ ε₁ := hSM_A.dens1 m h1.le
        _ ≤ KsmM * m ^ ε₁ := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hm.le _)
        _ ≤ KsmM * (m ^ (-δ) + m ^ ε₁) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hm.le _)) hKsmM0
  have hρF_bd : ∀ x : ℝ, 0 < x →
      |Positive.rhoF Rp (Positive.Bu (fun p b => NearOne.Wv (v p) b) L u) x| ≤
        KsmM * MB * (x ^ (-δ) + x ^ ε₁) := fun x hx =>
    rhoF_uniform_bound hρ hρA_bd hKsmM0 (by linarith only [hδθ2]) (by linarith only [hθ0, hε₁0])
      hBu_sum.1 hBu_sum.2 hx
  have hW_e : Positive.WeakBound (fun m => (F m).re)
      (fun x => Positive.rhoF Rp (Positive.Bu (fun p b => NearOne.Wv (v p) b) L u) x +
        Positive.Vfun d Q τ x) L (CWu * L ^ Positive.varpi) Positive.varpi := by
    rw [hFeq]
    intro Zt Nt hZt f f' hf
    refine (hW_sharp Zt Nt hZt f f' hf).trans ?_
    have hCWle : CW_of e ≤ CWu := hCW_le_of e he
    have hNt := hf.N_nonneg
    have hZt0 : 0 ≤ Zt := by linarith only [hZt, hL0pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCWle (Real.rpow_nonneg hL0pos.le _)) hNt)
      (Real.rpow_nonneg hZt0 _)
  have hτb₀ : τ < b₀ := by
    rw [hτdef, hb₀eq, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hη1, hdR]
  have hRσ0 : ∀ t : ℝ, ‖value k g (line σ₀ t) - Positive.bandMain d Q τ (line σ₀ t)‖ ≤
      Cσ0 * L ^ (b₀ + ε₁) * (2 + |t|) :=
    additional_R0_bound hd3 hkd hδ0 hε₁0 hε₁100 hτ0 hδτ hτd hb₀def hσ₀def hτb₀ hQ0 hL2 hKsmM0
      hMB0 hCV0 hKc_ε0 hCWu0 (le_max_right _ _) hRG.1 hreal hcont
      (Positive.rhoF_continuousOn hRp hS2) (fun y hy => Positive.int_rhoF hd3 hRp hS2 hQ0 hy)
      (by rw [hFeq]; exact hsym) hgs hF_ε hρF_bd (hVb Q hQ0) hW_e
  have hprim : PrimitiveFunction F := by
    have hσ0' : (1 : ℝ) / 2 < 1 - Positive.varpi / 2 := by unfold Positive.varpi; norm_num
    have hσ1' : 1 - Positive.varpi / 2 < 1 := by unfold Positive.varpi; norm_num
    have hdτ : (d : ℝ) * τ = η / 4 := by rw [hτdef]; field_simp
    have hτd' : (d : ℝ) * τ < 1 / 2 := by rw [hdτ]; linarith only [hη1]
    have hexp : (1 : ℝ) + d * ((1 - Positive.varpi / 2) - 1 / 2) / 2 <
        d / 4 - 1 / 2 - d * τ / 2 := by
      rw [hdτ]; unfold Positive.varpi; linarith only [hdR, hη1]
    exact Positive.primitive_of_band hS hcont hd3 hAd hQ1 hτ0.le hτd' hσ0' hσ1' zero_le_one hexp
      hNFE (Positive.growth_of_completed hd3 hQ1 hσ0' hσ1'
        (by obtain ⟨B, hB⟩ := hstrip (1 - (1 - Positive.varpi / 2)) (1 - Positive.varpi / 2)
              (by linarith only [hσ1']) hσ1'
            exact ⟨B, fun s hs1 hs2 => hB s hs1 hs2⟩))
      ⟨Cσ0 * L ^ (b₀ + ε₁), fun t => by rw [Real.rpow_one]; exact hRσ0 t⟩
  have hC' : Continuation (NearOne.Acoef d ℓ e (fun p => v p 0) *
      Positive.Bu (fun p b => NearOne.Wv (v p) b) L u) A k g := by
    rw [← hFeq]; exact hcont
  have hL4 : ∀ p : ℕ, p.Prime → L ≤ p → 4 * max 1 CW * (p : ℝ) ^ (-(1 - δ)) ≤ 1 :=
    fun p _ hp => (hbig p hp).2.2.2
  have hz := NearOne.zeros_F (e := e) (L := L) (u := u) (K := CW) (θ := θ)
    Theorems.riemannHypothesis hA hδ0 hδ4 hZ.2.2.2.2 hLoc.fam (by linarith only [hCW1]) hδθ hc_sub
    hL4 hC'
  obtain ⟨z1, z2, z3⟩ := hz
  refine ⟨F, g, U, hprim, hreal, ⟨A, hcont⟩, hNFE, ?_, rfl, ?_, z1, z2, z3, ?_⟩
  · exact fun p _ _ => NearOne.diagonal_mem_SU ((hfam p).norm _) ((hfam p).det _)
  · intro p hp hpl
    rw [hFdef, NearOne.localFactor_prime _ hp hpl, (hfam p).tr _ (hcu p), hTp p hp hpl]
    have hre : (((NearOne.trace k Z p).re : ℝ) : ℂ) = NearOne.trace k Z p :=
      Complex.ext (by simp) (by simp [Positive.trace_im hZ.2.1 p])
    rw [hre, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    have hLf : NearOne.Lfun p = 1 + Real.log p := by
      unfold NearOne.Lfun
      rw [max_eq_left (by exact_mod_cast hp.one_lt.le)]
    have hl0 : 0 < 1 + Real.log p := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
      linarith only [hlog]
    have hL6 : NearOne.Lfun p ^ (-6 : ℝ) = ((1 + Real.log p) ^ 6)⁻¹ := by
      rw [hLf, show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hl0.le,
        Real.rpow_natCast]
    rw [hL6]
    by_cases hpL : L ≤ p
    · have h1 := (hbig p hpL).2.1
      refine (hcb_u p hpL).trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hcb0 : 0 ≤ cb p := by
        simp only [hcb]
        have := Real.rpow_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ p by
          exact_mod_cast hp.one_lt.le)) (-(3 : ℝ))
        positivity
      have hlog0 : 0 ≤ (1 + Real.log p) ^ 6 := by positivity
      nlinarith only [h1, hcb0, hlog0]
    · have : Positive.cu L u p = 0 := by simp only [Positive.cu, hpL, ↓reduceIte]
      rw [this, abs_zero]
      positivity
  · intro hk hTlow
    have he1 : 1 ≤ e := by
      rcases he with rfl | rfl
      · exact hk
      · omega
    refine NearOne.positivity_localFactor he1 (fun p hp hpl => ⟨v p (Positive.cu L u p),
      NearOne.charpolyRev_diagonal _, fun j hj => ?_⟩) hS
    obtain ⟨r, hr, hsum⟩ := hpp ⟨hk, hTlow⟩ p (Positive.cu L u p) (hcu p) j hj
    exact ⟨by rw [hsum, Complex.ofReal_im], by rw [hsum, Complex.ofReal_re]; exact hr⟩

end Selberg
