module

public import SelbergDefinitions.Radial.GridLemma
public import SelbergOrthogonality.Radial.Sum
public import SelbergOrthogonality.Radial.Params

@[expose] public section

noncomputable section
open Real Set
namespace Selberg.Radial
open Selberg.Interpolation

open Classical in
def ULevels (D : Levels) (KU P₁ : ℝ) : Prop :=
  ∀ P : ℝ, P₁ ≤ P → ∀ i < D.M,
    (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ) * D.len P i ≤
      KU * P ^ (2 * D.u (i + 1) - D.u i) * Real.log P ^ 4

open Classical in
theorem total_le_P (D : Levels) {P : ℝ} (hP : 0 < P) (i : ℕ) :
    (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ) * D.len P i ≤ P := by
  have h1 : (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ) ≤ D.count P i := by
    have := Finset.card_filter_le (Finset.range (D.count P i)) (D.Retained P i)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 := D.count_mul_len (P := P) i
  have h3 := D.len_pos hP i
  nlinarith

theorem log_pow_le {P γ : ℝ} (hP : 1 ≤ P) (hγ : 0 < γ) :
    Real.log P ^ 4 ≤ (4 / γ) ^ 4 * P ^ γ := by
  have hP0 : 0 < P := by linarith
  have h0 : 0 ≤ Real.log P := Real.log_nonneg hP
  have h := Real.log_le_rpow_div hP0.le (show 0 < γ / 4 by positivity)
  have h' : Real.log P ≤ (4 / γ) * P ^ (γ / 4) := by
    calc Real.log P ≤ P ^ (γ / 4) / (γ / 4) := h
      _ = (4 / γ) * P ^ (γ / 4) := by field_simp
  calc Real.log P ^ 4 ≤ ((4 / γ) * P ^ (γ / 4)) ^ 4 := pow_le_pow_left₀ h0 h' 4
    _ = (4 / γ) ^ 4 * P ^ γ := by
      rw [mul_pow, ← rpow_natCast (P ^ (γ / 4)), ← rpow_mul hP0.le]; norm_num

theorem lenbound_of_ulevels {d b KU P₁ : ℝ} (gp : GridParams d b) (hKU : 0 ≤ KU)
    (hU : ULevels gp.D KU P₁) :
    ∃ Kρ : ℝ, 1 ≤ Kρ ∧ ∀ Ps : ℝ, max P₁ 1 ≤ Ps →
      LenBound gp.D Ps (fun i => min 1 (gp.c1 * gp.D.u i)) Kρ := by
  classical
  set D := gp.D
  set γ : ℕ → ℝ := fun i => gp.c1 * D.u i - (2 * D.u (i + 1) - D.u i)
  have hγ : ∀ i < D.M, 0 < γ i := fun i hi => by have := gp.step i hi; simp only [γ]; linarith
  set Kρ : ℝ := 1 + ∑ i ∈ Finset.range D.M, KU * (4 / γ i) ^ 4
  have hterm : ∀ i < D.M, KU * (4 / γ i) ^ 4 ≤ Kρ - 1 := fun i hi => by
    simp only [Kρ, add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun i => KU * (4 / γ i) ^ 4)
      (fun j _ => by positivity) (Finset.mem_range.mpr hi)
  have hK0 : 0 ≤ Kρ - 1 := by
    simp only [Kρ, add_sub_cancel_left]
    exact Finset.sum_nonneg fun j _ => by positivity
  refine ⟨Kρ, by linarith, fun Ps hPs m i hi => ?_⟩
  have hPs1 : 1 ≤ Ps := (le_max_right _ _).trans hPs
  have hP := scale_pos hPs1 m
  have hP0 : 0 < Ps * 2 ^ m := by linarith
  have hPP1 : P₁ ≤ Ps * 2 ^ m :=
    ((le_max_left _ _).trans hPs).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
  set P := Ps * 2 ^ m
  have hT := total_le_P D hP0 i
  set T := (((Finset.range (D.count P i)).filter (D.Retained P i)).card : ℝ) * D.len P i
  show T ≤ Kρ * P ^ min 1 (gp.c1 * D.u i)
  rcases lt_or_eq_of_le hi with hlt | heq
  · have hU' := hU P hPP1 i hlt
    have hlog := log_pow_le hP (hγ i hlt)
    have h1 : T ≤ KU * (4 / γ i) ^ 4 * P ^ (gp.c1 * D.u i) := by
      calc T ≤ KU * P ^ (2 * D.u (i + 1) - D.u i) * Real.log P ^ 4 := hU'
        _ ≤ KU * P ^ (2 * D.u (i + 1) - D.u i) * ((4 / γ i) ^ 4 * P ^ γ i) := by gcongr
        _ = KU * (4 / γ i) ^ 4 * (P ^ (2 * D.u (i + 1) - D.u i) * P ^ γ i) := by ring
        _ = KU * (4 / γ i) ^ 4 * P ^ (gp.c1 * D.u i) := by
            rw [← rpow_add hP0]; simp only [γ]; ring_nf
    have h2 : T ≤ Kρ * P ^ (gp.c1 * D.u i) := by
      have := hterm i hlt
      have hp : 0 ≤ P ^ (gp.c1 * D.u i) := rpow_nonneg hP0.le _
      nlinarith
    have h3 : T ≤ Kρ * P := by
      have : P ≤ Kρ * P := le_mul_of_one_le_left hP0.le (by linarith)
      linarith
    rcases le_total 1 (gp.c1 * D.u i) with h | h
    · rw [min_eq_left h, rpow_one]; exact h3
    · rw [min_eq_right h]; exact h2
  · have htop := gp.top
    rw [heq, min_eq_left htop.le, rpow_one]
    have : P ≤ Kρ * P := le_mul_of_one_le_left hP0.le (by linarith)
    linarith

theorem pstar_bounds {Q : ℝ} (hQ : 1 ≤ Q) : Q ^ (4 / 5 : ℝ) / 2 ≤ pstar Q ∧ pstar Q ≤ Q ^ (4 / 5 : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hl : 0 ≤ (4 / 5) * Real.logb 2 Q := mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two hQ)
  have e : Q ^ (4 / 5 : ℝ) = (2:ℝ) ^ ((4 / 5) * Real.logb 2 Q) := by
    rw [mul_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_logb two_pos (by norm_num) hQ0]
  unfold pstar
  rw [e, ← rpow_natCast]
  constructor
  · rw [div_le_iff₀ two_pos]
    calc (2:ℝ) ^ ((4 / 5) * Real.logb 2 Q) ≤ (2:ℝ) ^ ((⌊(4 / 5) * Real.logb 2 Q⌋₊ : ℝ) + 1) :=
          rpow_le_rpow_of_exponent_le one_le_two (Nat.lt_floor_add_one _).le
      _ = (2:ℝ) ^ (⌊(4 / 5) * Real.logb 2 Q⌋₊ : ℝ) * 2 := by rw [rpow_add two_pos, rpow_one]
  · exact rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hl)

theorem pstar_le {Q : ℝ} (hQ : 1 ≤ Q) : pstar Q ≤ Q :=
  (pstar_bounds hQ).2.trans (rpow_le_self_of_one_le hQ (by norm_num))

theorem grid_lemma {d b B KU P₁ : ℝ} (gp : GridParams d b) (hB0 : 0 ≤ B)
    (hθ : ∀ t : ℝ, 0 ≤ t → |Chebyshev.theta t - t| ≤ B * sl t) (hKU : 0 ≤ KU)
    (hU : ULevels gp.D KU P₁) :
    ∃ P₀ Kρ : ℝ, 4 ≤ P₀ ∧ 1 ≤ Kρ ∧ ∀ Ps : ℝ, P₀ ≤ Ps →
      InitAdm gp.D Ps ∧ LevelAdm gp.D Ps ∧
        LenBound gp.D Ps (fun i => min 1 (gp.c1 * gp.D.u i)) Kρ := by
  obtain ⟨P₂, hP₂, hadm⟩ := adm_of_theta gp.D hB0 hθ
  obtain ⟨Kρ, hKρ, hlen⟩ := lenbound_of_ulevels gp hKU hU
  refine ⟨max 4 (max P₂ (max P₁ 1)), Kρ, le_max_left _ _, hKρ, fun Ps hPs => ?_⟩
  have h1 : P₂ ≤ Ps := (le_max_left _ _).trans ((le_max_right _ _).trans hPs)
  have h2 : max P₁ 1 ≤ Ps := (le_max_right _ _).trans ((le_max_right _ _).trans hPs)
  exact ⟨(hadm Ps h1).1, (hadm Ps h1).2, hlen Ps h2⟩

theorem transform_lemma {d b B KU P₁ : ℝ} (hd : 3 < d) (gp : GridParams d b) (hB0 : 0 ≤ B)
    (hθ : ∀ t : ℝ, 0 ≤ t → |Chebyshev.theta t - t| ≤ B * sl t) (hKU : 0 ≤ KU)
    (hU : ULevels gp.D KU P₁) :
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
  obtain ⟨P₀, Kρ, hP₀, hKρ, hgrid⟩ := grid_lemma gp hB0 hθ hKU hU
  have hd0 : 0 < d := by linarith
  have hα : 0 < (d - 1) / 2 - gp.c1 := by linarith [gp.c1_lt]
  have hu0p : 0 < gp.D.u 0 := lt_of_lt_of_le (by norm_num) gp.u0_ge
  set ξ₀ := min (1 / 20) (((d - 1) / 2 - gp.c1) * gp.D.u 0 / 4)
  have hξ₀ : 0 < ξ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨1 / 10, by norm_num, ξ₀, hξ₀, fun ξ η hξ hξ0 hη hη0 => ?_⟩
  set ς := ((d - 1) / 2 - gp.c1) * gp.D.u 0 / 2
  have hς : 0 < ς := by positivity
  have hξ1 : ξ ≤ 1 / 20 := hξ0.trans (min_le_left _ _)
  have hη1 : η ≤ 1 / 20 := hη0.trans (min_le_left _ _)
  have hξη : ξ + η ≤ ς := by
    have h1 := hξ0.trans (min_le_right _ _)
    have h2 := hη0.trans (min_le_right _ _)
    simp only [ς]; linarith
  have hexp : ∀ i ≤ gp.D.M, ξ + η - (d - 1) / 2 * gp.D.u i + min 1 (gp.c1 * gp.D.u i) ≤ -ς := by
    intro i hi
    have hu : gp.D.u 0 ≤ gp.D.u i := gp.D.mono.monotone (Nat.zero_le i)
    have hm : min 1 (gp.c1 * gp.D.u i) ≤ gp.c1 * gp.D.u i := min_le_right _ _
    have : ((d - 1) / 2 - gp.c1) * gp.D.u 0 ≤ ((d - 1) / 2 - gp.c1) * gp.D.u i :=
      mul_le_mul_of_nonneg_left hu hα.le
    simp only [ς] at hξη ⊢
    nlinarith
  obtain ⟨A, P₃, hA, hT⟩ := transform_bound gp.D (d := d) (ξ := ξ) (η := η) (Kρ := Kρ) (ς := ς)
    (ρ := fun i => min 1 (gp.c1 * gp.D.u i)) hd.le hξ (by linarith) (by linarith [gp.k_gt])
    (by
      have := gp.u0_inv
      linarith) hη hς (by linarith) hexp
  set Pm := max (max 4 P₃) (max P₀ 1)
  refine ⟨A * (2 ^ η + 2), max 1 ((2 * Pm) ^ (5 / 4 : ℝ)), fun Q hQ => ?_⟩
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ
  have hQ0 : 0 < Q := by linarith
  have hPm1 : 1 ≤ Pm := (le_max_right _ _).trans (le_max_right _ _)
  have hPsb := pstar_bounds hQ1
  have hQPm : 2 * Pm ≤ Q ^ (4 / 5 : ℝ) := by
    have h := (le_max_right _ _).trans hQ
    calc 2 * Pm = ((2 * Pm) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by
          rw [← rpow_mul (by linarith)]; norm_num
      _ ≤ Q ^ (4 / 5 : ℝ) := by gcongr
  have hPs : Pm ≤ pstar Q := by linarith [hPsb.1]
  have hPs4 : max 4 P₃ ≤ pstar Q := (le_max_left _ _).trans hPs
  have hPs0 : P₀ ≤ pstar Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hPs
  have hPQ := pstar_le hQ1
  obtain ⟨hinit, hlev, hlen⟩ := hgrid (pstar Q) hPs0
  have h2 : 2 ≤ pstar Q := by linarith [le_max_left 4 P₃]
  refine ⟨hQ0, h2, hinit, hlev, fun {g e G E} hG hE hgm hg he he0 => ?_⟩
  obtain ⟨N, hdom, hbd⟩ := hT hQ1 hPs4 hPQ hinit hlev hlen hG hE hgm hg he he0
  refine ⟨N, hdom, fun t => (hbd t).trans ?_⟩
  set Ps := pstar Q
  have hPs1 : 1 ≤ Ps := by linarith
  have hb1 : (1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d) ≤ 2 ^ η * Q ^ (-(1 / 10 : ℝ)) := by
    have e1 : (1 + Ps) ^ η ≤ 2 ^ η * Q ^ ((4 / 5 : ℝ) * η) := by
      calc (1 + Ps) ^ η ≤ (2 * Q ^ (4 / 5 : ℝ)) ^ η := by gcongr; linarith
        _ = 2 ^ η * Q ^ ((4 / 5 : ℝ) * η) := by
            rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hQ0.le]
    have e2 : (Ps / Q) ^ ((d - ξ) / d) ≤ Q ^ (-(1 / 5 : ℝ) * ((d - ξ) / d)) := by
      have hr : Ps / Q ≤ Q ^ (-(1 / 5 : ℝ)) := by
        rw [div_le_iff₀ hQ0, ← rpow_add_one hQ0.ne']
        norm_num
        exact hPsb.2
      calc (Ps / Q) ^ ((d - ξ) / d) ≤ (Q ^ (-(1 / 5 : ℝ))) ^ ((d - ξ) / d) := by
            apply rpow_le_rpow (by positivity) hr (div_nonneg (by linarith) hd0.le)
        _ = Q ^ (-(1 / 5 : ℝ) * ((d - ξ) / d)) := by rw [← rpow_mul hQ0.le]
    have e3 : (4 / 5 : ℝ) * η + -(1 / 5 : ℝ) * ((d - ξ) / d) ≤ -(1 / 10 : ℝ) := by
      have : ξ / d ≤ 1 / 20 / 3 := by
        rw [div_le_iff₀ hd0]; nlinarith
      have e : -(1 / 5 : ℝ) * ((d - ξ) / d) = -(1 / 5) + (1 / 5) * (ξ / d) := by field_simp; ring
      rw [e]; nlinarith
    calc (1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d) ≤
        (2 ^ η * Q ^ ((4 / 5 : ℝ) * η)) * Q ^ (-(1 / 5 : ℝ) * ((d - ξ) / d)) := by
          gcongr
      _ = 2 ^ η * Q ^ ((4 / 5 : ℝ) * η + -(1 / 5 : ℝ) * ((d - ξ) / d)) := by
          rw [rpow_add hQ0]; ring
      _ ≤ 2 ^ η * Q ^ (-(1 / 10 : ℝ)) := by gcongr
  have hb2 : Q ^ (ξ / d) / Q ≤ Q ^ (-(1 / 10 : ℝ)) := by
    rw [div_eq_mul_inv, ← rpow_neg_one, ← rpow_add hQ0]
    apply rpow_le_rpow_of_exponent_le hQ1
    have : ξ / d ≤ 1 / 20 := by rw [div_le_iff₀ hd0]; nlinarith
    linarith
  have hb3 : Q ^ (ξ / d) ≤ Q ^ (1 - 1 / 10 : ℝ) := by
    apply rpow_le_rpow_of_exponent_le hQ1
    have : ξ / d ≤ 1 / 20 := by rw [div_le_iff₀ hd0]; nlinarith
    linarith
  have hq : 0 ≤ Q ^ (-(1 / 10 : ℝ)) := by positivity
  have hq2 : 0 ≤ Q ^ (1 - 1 / 10 : ℝ) := by positivity
  have h2η : 1 ≤ (2:ℝ) ^ η := one_le_rpow one_le_two hη
  calc A * (G * (1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d) + Q ^ (ξ / d) * (G / Q + E))
      = A * (G * ((1 + Ps) ^ η * (Ps / Q) ^ ((d - ξ) / d)) + (Q ^ (ξ / d) / Q) * G +
          Q ^ (ξ / d) * E) := by ring
    _ ≤ A * (G * (2 ^ η * Q ^ (-(1 / 10 : ℝ))) + Q ^ (-(1 / 10 : ℝ)) * G +
          Q ^ (1 - 1 / 10 : ℝ) * E) := by gcongr
    _ ≤ A * (2 ^ η + 2) * (Q ^ (-(1 / 10 : ℝ)) * G + Q ^ (1 - 1 / 10 : ℝ) * E) := by
        have : 0 ≤ Q ^ (-(1 / 10 : ℝ)) * G := by positivity
        have : 0 ≤ Q ^ (1 - 1 / 10 : ℝ) * E := by positivity
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hA
        nlinarith

end Selberg.Radial
