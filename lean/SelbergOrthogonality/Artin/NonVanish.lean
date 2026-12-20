module

public import SelbergOrthogonality.Artin.ArtinPrime
public import SelbergOrthogonality.Artin.LatticeSum
public import SelbergOrthogonality.Artin.LSeriesLip

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Artin

lemma artinL_eq_bA : artinL = bA := by
  rw [bA_eq]
  rfl

lemma artinL_partial (n : ℕ) : ‖∑ k ∈ Icc 1 n, artinL k‖ ≤ 160 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have e : ∑ k ∈ Icc 1 n, artinL k = ∑ k ∈ Icc 1 n, bcoef k := by
    refine sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by
      have := (mem_Icc.mp hk).1
      omega
    rw [artinL_eq_bA]
    simp [bA, hk0]
  rw [e]
  exact bcoef_partial_rpow n

lemma artinL_summable {σ : ℝ} (hσ : 1 < σ) : LSeriesSummable artinL σ := by
  have h := (Automorphic.hasProd_twist (D := 2) (fun p _ => artinSatake_card p)
    (fun p _ => artinSatake_norm p) PrimChar.one (s := (σ : ℂ)) (by simpa using hσ)).1
  rw [twist_trivial] at h
  exact h

lemma artinL_lip :
    ∃ L₁ : ℂ, ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → ‖LSeries artinL σ - L₁‖ ≤ K * (σ - 1) :=
  lseries_lipschitz (f := fun n => artinL n) (by norm_num) (by norm_num) artinL_partial
    (fun σ hσ => artinL_summable hσ)

def locW (σ : ℝ) (p : ℕ) : ℂ := (p : ℂ) ^ (-(σ : ℂ))

def locB (σ : ℝ) (p : ℕ) : ℂ := ((artinSatake p).map fun a => 1 - a * locW σ p).prod

def locP (σ : ℝ) (p : ℕ) : ℂ := (1 - locW σ p) * (1 - chi3 p * locW σ p) * (locB σ p * locB σ p)

lemma locP_bound {σ : ℝ} (hσ : 1 < σ) {p : ℕ} (hp : p.Prime) :
    0 < ‖locP σ p‖ ∧ ‖locP σ p‖ ≤ 1 := by
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hw : locW σ p = (x : ℂ) := by
    rw [locW, hx, Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast,
      Complex.ofReal_neg]
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hx1 : x < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hchi : chi3 p = ((c3 (p : ZMod 3) : ℤ) : ℂ) := chi3_apply _
  rw [c3_natCast] at hchi
  suffices h : ∃ Q : ℝ, 0 < Q ∧ Q ≤ 1 ∧ locP σ p = Q by
    obtain ⟨Q, hQ0, hQ1, hQ⟩ := h
    rw [hQ, Complex.norm_real, Real.norm_of_nonneg hQ0.le]
    exact ⟨hQ0, hQ1⟩
  by_cases h1 : p % 3 = 1
  · set z := ψ (piOf p) with hzdef
    have hz3 := ψ_cube (not_lam_dvd_piOf hp h1)
    have hzn : ‖z‖ = 1 := norm_ψ_of_not_dvd (not_lam_dvd_piOf hp h1)
    have hr := cube_re hz3
    have hchi1 : chi3 p = 1 := by
      simp only [h1, ↓reduceIte, Int.cast_one] at hchi
      exact hchi
    have e1 : z + conj z = 2 * (z.re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    have e2 : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]
      norm_num
    have hB : locB σ p = ((1 - 2 * z.re * x + x ^ 2 : ℝ) : ℂ) := by
      simp only [locB, artinSatake, h1, ↓reduceIte, hw, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
      rw [← hzdef]
      push_cast
      linear_combination (-(x : ℂ)) * e1 + (x : ℂ) ^ 2 * e2
    have hr' : (2 * z.re - 2) * (2 * z.re + 1) = 0 := by linear_combination hr
    rcases mul_eq_zero.mp hr' with h | h
    · have hre : z.re = 1 := by linarith
      refine ⟨(1 - x) ^ 6, pow_pos (by linarith) 6, pow_le_one₀ (by linarith) (by linarith), ?_⟩
      rw [locP, hB, hchi1, hw, hre]
      push_cast
      ring
    · have hre : z.re = -1 / 2 := by linarith
      have hx3 : 0 < x ^ 3 := pow_pos hx0 3
      have hx3' : x ^ 3 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
      refine ⟨(1 - x ^ 3) ^ 2, pow_pos (by linarith) 2, pow_le_one₀ (by linarith) (by linarith), ?_⟩
      rw [locP, hB, hchi1, hw, hre]
      push_cast
      ring
  · by_cases h2 : p % 3 = 2
    · have hchi2 : chi3 p = -1 := by
        simp only [h1, ↓reduceIte] at hchi
        simp only [h2, ↓reduceIte, Int.cast_neg, Int.cast_one] at hchi
        exact hchi
      have hB : locB σ p = (((1 - x) * (1 + x) : ℝ) : ℂ) := by
        simp only [locB, artinSatake, h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, hw, Multiset.insert_eq_cons,
          Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
        push_cast
        ring
      have hx2 : 0 < x ^ 2 := pow_pos hx0 2
      have hx2' : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
      refine ⟨(1 - x ^ 2) ^ 3, pow_pos (by linarith) 3, pow_le_one₀ (by linarith) (by linarith), ?_⟩
      rw [locP, hB, hchi2, hw]
      push_cast
      ring
    · have hchi0 : chi3 p = 0 := by
        simp only [h1, h2, ↓reduceIte, Int.cast_zero] at hchi
        exact hchi
      have hB : locB σ p = 1 := by
        simp only [locB, artinSatake, h1, h2, ↓reduceIte, Multiset.map_zero, Multiset.prod_zero]
      refine ⟨1 - x, by linarith, by linarith, ?_⟩
      rw [locP, hB, hchi0, hw]
      push_cast
      ring

lemma euler_lower {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ ‖riemannZeta σ‖ * ‖LSeries (fun n => chi3 n) σ‖ * ‖LSeries artinL σ‖ ^ 2 := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hZ := ((riemannZeta_eulerProduct_hasProd hs).mul (chi3_hasProd hσ)).mul
    ((artinL_hasProd hσ).mul (artinL_hasProd hσ))
  have hN := hZ.map (normHom : ℂ →*₀ ℝ) continuous_norm
  have hF : ∀ p : Nat.Primes, 1 ≤ ((normHom : ℂ →*₀ ℝ) ∘ fun p : Nat.Primes =>
      (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ *
        (({chi3 p} : Multiset ℂ).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod *
        (((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod *
          ((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod)) p := by
    intro p
    obtain ⟨h0, h1⟩ := locP_bound hσ p.prop
    have e : (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ *
        (({chi3 p} : Multiset ℂ).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod *
        (((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod *
          ((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod) =
        (locP σ p)⁻¹ := by
      rw [locP, locB, locW, Multiset.map_singleton, Multiset.prod_singleton, Multiset.prod_map_inv,
        mul_inv, mul_inv, mul_inv]
    simp only [Function.comp_apply, normHom_apply]
    rw [e, norm_inv]
    exact (one_le_inv₀ h0).mpr h1
  have hT : Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, ((normHom : ℂ →*₀ ℝ) ∘ fun p : Nat.Primes =>
      (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ *
        (({chi3 p} : Multiset ℂ).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod *
        (((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod *
          ((artinSatake p).map fun a => (1 - a * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).prod)) p) atTop
      (𝓝 ((normHom : ℂ →*₀ ℝ) (riemannZeta σ * LSeries (fun n => chi3 n) σ *
        (LSeries artinL σ * LSeries artinL σ)))) := hN
  have hge := ge_of_tendsto hT (Eventually.of_forall fun s => by
    calc (1 : ℝ) = ∏ _p ∈ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => hF p))
  simp only [normHom_apply, norm_mul] at hge
  nlinarith [hge]

theorem artinL_hH :
    ∃ L₁ : ℂ, L₁ ≠ 0 ∧ Tendsto (fun σ : ℝ => LSeries artinL σ) (𝓝[>] 1) (𝓝 L₁) := by
  obtain ⟨L₁, K, hK⟩ := artinL_lip
  have hlin : ∀ c : ℝ, Tendsto (fun σ : ℝ => c * (σ - 1)) (𝓝[>] 1) (𝓝 0) := by
    intro c
    have h : Tendsto (fun σ : ℝ => c * (σ - 1)) (𝓝 1) (𝓝 (c * (1 - 1))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).tendsto 1
    rw [sub_self, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun σ : ℝ => LSeries artinL σ) (𝓝[>] 1) (𝓝 L₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun σ => norm_nonneg _) ?_ (hlin K)
    filter_upwards [self_mem_nhdsWithin] with σ hσ using hK σ hσ
  refine ⟨L₁, fun h0 => ?_, hT⟩
  subst h0
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      rwa [Complex.ofReal_one] at h
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h
      have := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at this
      exact (ne_of_gt hσ) this
  have hζ := ((riemannZeta_residue_one.comp hof).norm).eventually
    (Iio_mem_nhds (show ‖(1 : ℂ)‖ < 2 by simp))
  set M : ℝ := ‖DirichletCharacter.LFunction chi3 1‖ + 1 with hM
  have hχ := (chi3_tendsto.norm).eventually (Iio_mem_nhds (show
    ‖DirichletCharacter.LFunction chi3 1‖ < M by rw [hM]; linarith))
  have hsmall := (hlin (2 * M * K ^ 2)).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨σ, ⟨hσ, h1⟩, h2, h3⟩ := (((eventually_mem_nhdsWithin (s := Set.Ioi (1 : ℝ))
    (a := 1)).and hζ).and (hχ.and hsmall)).exists
  simp only [Set.mem_Ioi] at hσ
  simp only [Function.comp_apply] at h1 h2 h3
  have hδ : 0 < σ - 1 := by linarith
  have hlow := euler_lower hσ
  have hL := hK σ hσ
  rw [sub_zero] at hL
  have hζ' : (σ - 1) * ‖riemannZeta σ‖ < 2 := by
    have e : ‖((σ : ℂ) - 1) * riemannZeta σ‖ = (σ - 1) * ‖riemannZeta σ‖ := by
      rw [norm_mul, show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hδ.le]
    rw [← e]
    exact h1
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hc2 : ‖LSeries artinL σ‖ ^ 2 ≤ (K * (σ - 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hL 2
  have hb := norm_nonneg (LSeries (fun n => chi3 n) σ)
  have ha := norm_nonneg (riemannZeta σ)
  have hc := sq_nonneg ‖LSeries artinL σ‖
  have k1 : σ - 1 ≤ (σ - 1) * ‖riemannZeta σ‖ * ‖LSeries (fun n => chi3 n) σ‖ *
      ‖LSeries artinL σ‖ ^ 2 := by nlinarith
  have k2 : (σ - 1) * ‖riemannZeta σ‖ * ‖LSeries (fun n => chi3 n) σ‖ * ‖LSeries artinL σ‖ ^ 2 ≤
      2 * M * (K * (σ - 1)) ^ 2 := by
    have q1 : (σ - 1) * ‖riemannZeta σ‖ * (‖LSeries (fun n => chi3 n) σ‖ *
        ‖LSeries artinL σ‖ ^ 2) ≤ 2 * (‖LSeries (fun n => chi3 n) σ‖ * ‖LSeries artinL σ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hζ'.le (mul_nonneg hb hc)
    have q2 : ‖LSeries (fun n => chi3 n) σ‖ * ‖LSeries artinL σ‖ ^ 2 ≤ M * (K * (σ - 1)) ^ 2 :=
      mul_le_mul h2.le hc2 hc hM0
    nlinarith
  nlinarith [mul_lt_mul_of_pos_right h3 hδ]

end Selberg.Artin
