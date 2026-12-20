module

public import Mathlib
public import Lib.Compat.Alias

@[expose] public section

open Filter Topology

theorem AnalyticAt.dslope {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {z : 𝕜} (hf : AnalyticAt 𝕜 f z) (a : 𝕜) :
    AnalyticAt 𝕜 (dslope f a) z := by
  rcases eq_or_ne z a with rfl | hz
  · obtain ⟨p, hp⟩ := hf
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have h1 : AnalyticAt 𝕜 (fun w => (w - a)⁻¹) z :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hz)
    have h2 : AnalyticAt 𝕜 (fun w => f w - f a) z := hf.sub analyticAt_const
    have h3 : AnalyticAt 𝕜 (slope f a) z :=
      (h1.smul h2).congr (.of_forall fun b => (slope_def_module f a b).symm)
    exact h3.congr (dslope_eventuallyEq_slope_of_ne f hz).symm

theorem Ideal.absNorm_eq_natCard {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S]
    (I : Ideal S) :
    Ideal.absNorm I = Nat.card (S ⧸ I) := by
  rw [Ideal.absNorm_apply, ← Submodule.cardQuot_apply]

theorem Polynomial.natDegree_X_pow_sub_X {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : 1 < n) :
    (Polynomial.X ^ n - Polynomial.X : Polynomial R).natDegree = n := by
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa

theorem Nat.pow_sub_one_dvd_pow_sub_one_iff {a b c : ℕ} (ha : 1 < a) :
    a ^ b - 1 ∣ a ^ c - 1 ↔ b ∣ c := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le,
    ← pow_zero a, Nat.pow_le_pow_iff_right ha, Nat.le_zero, Nat.dvd_iff_mod_eq_zero]

theorem Int.floor_add_eq_or {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (a b : R) : ⌊a + b⌋ = ⌊a⌋ + ⌊b⌋ ∨ ⌊a + b⌋ = ⌊a⌋ + ⌊b⌋ + 1 := by
  have e : ⌊a + b⌋ = ⌊a⌋ + ⌊b⌋ + ⌊Int.fract a + Int.fract b⌋ := by
    conv_lhs => rw [← Int.floor_add_fract a, ← Int.floor_add_fract b]
    rw [add_add_add_comm, ← Int.cast_add, Int.floor_intCast_add]
  have h0 : 0 ≤ ⌊Int.fract a + Int.fract b⌋ :=
    Int.floor_nonneg.2 (add_nonneg (Int.fract_nonneg a) (Int.fract_nonneg b))
  have h1 : ⌊Int.fract a + Int.fract b⌋ < 2 := Int.floor_lt.2 (by
    rw [Int.cast_ofNat, ← one_add_one_eq_two]
    exact add_lt_add (Int.fract_lt_one a) (Int.fract_lt_one b))
  omega

theorem riemannZeta_eq_zero_iff_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ riemannZeta_neg_two_mul_nat_add_one n⟩
  have s0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at h
  set w := 1 - s with hw
  have wre : 1 ≤ w.re := by
    simp only [w, Complex.sub_re, Complex.one_re]
    linarith
  have w1 : w ≠ 1 := fun e ↦ s0 (by simpa [w] using e)
  have wn : ∀ n : ℕ, w ≠ -n := by
    intro n e
    have := congrArg Complex.re e
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have key := riemannZeta_one_sub wn w1
  rw [show 1 - w = s by simp [w], h] at key
  have z1 : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re wre
  have z2 : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero wn
  have z3 : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [Real.pi_ne_zero]
  have hc : Complex.cos (Real.pi * w / 2) = 0 := by
    rcases mul_eq_zero.1 key.symm with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · rcases mul_eq_zero.1 h3 with h4 | h4
          · norm_num at h4
          · exact absurd h4 z3
        · exact absurd h3 z2
      · exact h2
    · exact absurd h1 z1
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hc
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hw' : w = 2 * k + 1 :=
    mul_left_cancel₀ hπ (by linear_combination 2 * hk)
  have hs' : s = -2 * (k : ℂ) := by linear_combination hw - hw'
  have hre : (-2 * (k : ℂ)).re = -2 * (k : ℝ) := by simp
  have hk0 : (0 : ℝ) ≤ k := by
    rw [hs', hre] at hs
    linarith
  have hk0' : 0 ≤ k := by exact_mod_cast hk0
  have hk1 : k ≠ 0 := by
    rintro rfl
    exact s0 (by simp [hs'])
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
  exact ⟨n, by rw [hs']; push_cast; ring⟩
