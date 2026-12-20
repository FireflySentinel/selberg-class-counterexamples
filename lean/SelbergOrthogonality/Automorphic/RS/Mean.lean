module

public import SelbergOrthogonality.Automorphic.RS.ExpFourier
public import SelbergOrthogonality.Automorphic.Cusp.CtInv

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Eisenstein (toTorus intVec dotR)

namespace Selberg.Automorphic.RS

variable {k : ℕ}

def PerN (N : ℕ) (H : (Fin k → ℝ) → ℂ) : Prop := ZPeriodic fun x => H ((N : ℝ) • x)

theorem PerN.mul {N : ℕ} {H : (Fin k → ℝ) → ℂ} (h : PerN N H) (m : ℕ) : PerN (N * m) H := by
  intro l x
  have e1 : ((N * m : ℕ) : ℝ) • (x + fun i => (l i : ℝ)) =
      (N : ℝ) • ((m : ℝ) • x + fun i => ((m * l i : ℤ) : ℝ)) := by
    funext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
  have e2 : ((N * m : ℕ) : ℝ) • x = (N : ℝ) • ((m : ℝ) • x) := by
    rw [smul_smul]; push_cast; ring_nf
  show H _ = H _
  rw [e1, e2]
  exact h (fun i => (m : ℤ) * l i) ((m : ℝ) • x)

theorem PerN.add {N : ℕ} (hN : 0 < N) {H : (Fin k → ℝ) → ℂ} (h : PerN N H) (l : Fin k → ℤ)
    (z : Fin k → ℝ) : H (z + (N : ℝ) • fun i => (l i : ℝ)) = H z := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : z = (N : ℝ) • ((N : ℝ)⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hN', one_smul]
  have h1 := h l ((N : ℝ)⁻¹ • z)
  simp only [smul_add] at h1
  rw [← e1] at h1
  exact h1

open Classical in
def mean (H : (Fin k → ℝ) → ℂ) : ℂ :=
  if h : ∃ N : ℕ, 0 < N ∧ PerN N H then torusAvg fun x => H (((Classical.choose h : ℕ) : ℝ) • x)
  else 0

theorem mean_eq {H : (Fin k → ℝ) → ℂ} (hc : Continuous H) {N : ℕ} (hN : 0 < N)
    (hp : PerN N H) : mean H = torusAvg fun x => H ((N : ℝ) • x) := by
  have h : ∃ N : ℕ, 0 < N ∧ PerN N H := ⟨N, hN, hp⟩
  rw [mean, dite_eq_left h]
  obtain ⟨h0, hp0⟩ := Classical.choose_spec h
  have e1 := ZPeriodic.torusAvg_smul hp0
    ((hc.comp (continuous_const_smul _)).measurable) N hN
  have e2 := ZPeriodic.torusAvg_smul hp
    ((hc.comp (continuous_const_smul _)).measurable) _ h0
  rw [← e1, ← e2]
  congr 1
  funext x
  rw [smul_smul, smul_smul, mul_comm]

def eR (ξ : Fin k → ℝ) (x : Fin k → ℝ) : ℂ := exp (2 * Real.pi * I * (dotR ξ x : ℂ))

theorem continuous_eR (ξ : Fin k → ℝ) : Continuous (eR ξ) := by
  unfold eR dotR
  fun_prop

theorem eR_add (ξ x y : Fin k → ℝ) : eR ξ (x + y) = eR ξ x * eR ξ y := by
  rw [eR, eR, eR, ← Complex.exp_add]
  congr 1
  simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem eR_smul_left (t : ℝ) (ξ x : Fin k → ℝ) : eR (t • ξ) x = eR ξ (t • x) := by
  simp only [eR, dotR, Pi.smul_apply, smul_eq_mul]
  congr 3
  refine Finset.sum_congr rfl fun i _ => by ring

theorem eR_int (l : Fin k → ℤ) : eR (fun i => (l i : ℝ)) = ex l := by
  funext x
  rw [ex_eq, eR]
  rfl

theorem eR_eq_one {ξ : Fin k → ℝ} {x : Fin k → ℝ} (h : ∃ z : ℤ, dotR ξ x = z) : eR ξ x = 1 := by
  obtain ⟨z, hz⟩ := h
  rw [eR, hz, Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩

def ratV (ξ : Fin k → ℚ) : Fin k → ℝ := fun i => (ξ i : ℝ)

theorem perN_mul_eR {N : ℕ} {H : (Fin k → ℝ) → ℂ} (hp : PerN N H) {ξ : Fin k → ℚ} {D : ℕ}
    (hD : ∀ i, ∃ z : ℤ, (D : ℚ) * ξ i = z) : PerN (N * D) fun x => H x * eR (ratV ξ) x := by
  have hH := hp.mul D
  intro l x
  show H _ * eR _ _ = H _ * eR _ _
  have h1 := hH l x
  simp only at h1
  rw [h1]
  congr 1
  rw [smul_add, eR_add, eR_eq_one (x := ((N * D : ℕ) : ℝ) • fun i => (l i : ℝ)), mul_one]
  choose z hz using hD
  refine ⟨∑ i, (N : ℤ) * z i * l i, ?_⟩
  simp only [dotR, ratV, Pi.smul_apply, smul_eq_mul]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hz i
  have h2 : ((D : ℝ) * (ξ i : ℝ)) = (z i : ℝ) := by exact_mod_cast this
  rw [← h2]
  ring

theorem mean_comp {H : (Fin k → ℝ) → ℂ} (hc : Continuous H) {N : ℕ} (hN : 0 < N)
    (hp : PerN N H) (A : Matrix (Fin k) (Fin k) ℚ) (hA : A.det ≠ 0) :
    mean (fun x => H ((A.map (Rat.cast : ℚ → ℝ)).mulVec x)) = mean H := by
  obtain ⟨D, hD, hDz⟩ := exists_common_den (fun p : Fin k × Fin k => A p.1 p.2)
  choose B hB using hDz
  set Bm : Matrix (Fin k) (Fin k) ℤ := fun i j => B (i, j) with hBm
  have hBA : (Bm.map (Int.cast : ℤ → ℝ)) = (D : ℝ) • A.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hBm]
    have := hB (i, j)
    simp only at this
    have h2 : ((D : ℝ) * (A i j : ℝ)) = (B (i, j) : ℝ) := by exact_mod_cast this
    rw [h2]
    rfl
  have hkey : ∀ x : Fin k → ℝ, (A.map (Rat.cast : ℚ → ℝ)).mulVec (((N * D : ℕ) : ℝ) • x) =
      (N : ℝ) • (Bm.map (Int.cast : ℤ → ℝ)).mulVec x := by
    intro x
    rw [hBA, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
    push_cast
    ring_nf
  have hcA : Continuous fun x => H ((A.map (Rat.cast : ℚ → ℝ)).mulVec x) :=
    hc.comp (Continuous.matrix_mulVec continuous_const continuous_id)
  have hpA : PerN (N * D) fun x => H ((A.map (Rat.cast : ℚ → ℝ)).mulVec x) := by
    intro l x
    show H _ = H _
    rw [hkey, hkey, Matrix.mulVec_add]
    have e : (Bm.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (l i : ℝ)) =
        fun i => ((Bm.mulVec l) i : ℝ) := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    rw [e]
    exact hp _ _
  have hsurj : Function.Surjective fun x : Fin k → ℝ => (Bm.map (Int.cast : ℤ → ℝ)).mulVec x := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hBA, Matrix.det_smul,
      isUnit_iff_ne_zero]
    have hdet : (A.map (Rat.cast : ℚ → ℝ)).det = ((A.det : ℚ) : ℝ) := by
      rw [show (A.map (Rat.cast : ℚ → ℝ)) = (Rat.castHom ℝ).mapMatrix A from rfl,
        ← RingHom.map_det]
      rfl
    rw [hdet]
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    exact mul_ne_zero (pow_ne_zero _ hD') (by exact_mod_cast hA)
  rw [mean_eq hcA (Nat.mul_pos hN hD) hpA, mean_eq hc hN hp]
  simp_rw [hkey]
  exact ZPeriodic.torusAvg_comp_int (G := fun x => H ((N : ℝ) • x)) hp
    (hc.comp (continuous_const_smul _)).measurable Bm hsurj

theorem mean_char_eq_zero {H : (Fin k → ℝ) → ℂ} (hc : Continuous H) {N : ℕ} (hN : 0 < N)
    (hp : PerN N H) {ξ : Fin k → ℚ} (i : Fin k) (hξ : ¬ ∃ z : ℤ, (N : ℚ) * ξ i = z) :
    mean (fun x => H x * eR (ratV ξ) x) = 0 := by
  obtain ⟨D, hD, hDz⟩ := exists_common_den ξ
  have hpp := perN_mul_eR hp hDz
  have hcc : Continuous fun x => H x * eR (ratV ξ) x := hc.mul (continuous_eR _)
  rw [mean_eq hcc (Nat.mul_pos hN hD) hpp]
  set G : (Fin k → ℝ) → ℂ := fun x => H (((N * D : ℕ) : ℝ) • x) *
    eR (ratV ξ) (((N * D : ℕ) : ℝ) • x) with hG
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  set y : Fin k → ℝ := (D : ℝ)⁻¹ • Pi.single i 1 with hy
  have hshift : ∀ x, G (x + y) = eR (ratV ξ) ((N : ℝ) • Pi.single i 1) * G x := by
    intro x
    have e1 : ((N * D : ℕ) : ℝ) • (x + y) =
        ((N * D : ℕ) : ℝ) • x + (N : ℝ) • fun j => (((Pi.single i (1 : ℤ) : Fin k → ℤ) j : ℤ) : ℝ) := by
      rw [smul_add, hy, smul_smul]
      congr 1
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      have hc : ∀ c : ℝ, (N : ℝ) * D * (D : ℝ)⁻¹ * c = N * c := fun c => by field_simp
      rw [hc]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    simp only [hG]
    rw [e1, hp.add hN, eR_add]
    have e2 : ((N : ℝ) • fun j => (((Pi.single i (1 : ℤ) : Fin k → ℤ) j : ℤ) : ℝ)) =
        (N : ℝ) • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
      congr 1
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [e2]
    ring
  have hper : ZPeriodic G := hpp
  have h1 := hper.torusAvg_add y
  simp_rw [hshift] at h1
  rw [torusAvg_const_mul] at h1
  have hne : eR (ratV ξ) ((N : ℝ) • Pi.single i 1) ≠ 1 := by
    intro h
    rw [eR, Complex.exp_eq_one_iff] at h
    obtain ⟨z, hz⟩ := h
    apply hξ
    refine ⟨z, ?_⟩
    have e3 : dotR (ratV ξ) ((N : ℝ) • Pi.single i 1) = (N : ℝ) * (ξ i : ℝ) := by
      simp only [dotR, ratV, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
    rw [e3] at hz
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h4 : Complex.ofReal ((N : ℝ) * (ξ i : ℝ)) = Complex.ofReal (z : ℝ) := by
      apply mul_left_cancel₀ hpi
      rw [hz]; push_cast; ring
    have h5 : (N : ℝ) * (ξ i : ℝ) = z := Complex.ofReal_injective h4
    exact_mod_cast h5
  have h6 : (1 - eR (ratV ξ) ((N : ℝ) • Pi.single i 1)) * torusAvg G = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact absurd (sub_eq_zero.mp h7).symm hne
  · exact h7

end Selberg.Automorphic.RS
