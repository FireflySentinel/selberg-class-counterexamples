module

public import SelbergOrthogonality.Automorphic.RS.Mean
public import SelbergOrthogonality.Automorphic.RS.WhitGlobal
public import SelbergOrthogonality.Automorphic.Measure.Adelic

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Selberg.Automorphic.Cusp
open Selberg.Automorphic.Measure (smul_def)
open scoped Matrix

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def mstage (f : GL (Fin n) ℝ → ℂ) : ℕ → GL (Fin n) ℝ → ℂ
  | 0 => f
  | d + 1 => fun y => mean fun z => mstage f d (colGL (n - 1 - d) z * y) * chi (n - 1 - d) z

theorem continuous_kern {F : GL (Fin n) ℝ → ℂ} (hF : Continuous F) (j : ℕ) (y : GL (Fin n) ℝ) :
    Continuous fun z : Fin n → ℝ => F (colGL j z * y) * chi j z :=
  (hF.comp ((continuous_colGL j).mul continuous_const)).mul (continuous_chi j)

theorem mstage_eq {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) : ∀ d, d ≤ n → mstage f d = stage M f d
  | 0, _ => rfl
  | d + 1, hd => by
    funext y
    have ih := mstage_eq hM hf hc d (by omega)
    have hI := inv_stage hM hf hc d (by omega)
    show mean (fun z => mstage f d (colGL (n - 1 - d) z * y) * chi (n - 1 - d) z) =
      colAvg M (n - 1 - d) (stage M f d) y
    rw [ih, mean_eq (continuous_kern hI.cont _ y) hM
      (integrand_periodic (hI.per (n - 1 - d) (by omega)) y)]
    rfl

theorem mstage_kern {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) {d : ℕ} (hd : d < n) (y : GL (Fin n) ℝ) :
    Continuous (fun z => mstage f d (colGL (n - 1 - d) z * y) * chi (n - 1 - d) z) ∧
      PerN M (fun z => mstage f d (colGL (n - 1 - d) z * y) * chi (n - 1 - d) z) := by
  have hI := inv_stage hM hf hc d (by omega)
  rw [mstage_eq hM hf hc d (by omega)]
  exact ⟨continuous_kern hI.cont _ y, integrand_periodic (hI.per (n - 1 - d) (by omega)) y⟩

theorem mstage_conj {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) (a : GL (Fin n) ℝ) (j₀ : ℕ) (L : ℕ → Matrix (Fin n) (Fin n) ℚ)
    (hL : ∀ c, j₀ < c → (L c).det ≠ 0)
    (hconj : ∀ c, j₀ < c → ∀ z, colGL c z * a = a * colGL c ((L c).map (Rat.cast : ℚ → ℝ) *ᵥ z))
    (hchi : ∀ c, j₀ < c → ∀ z, chi c ((L c).map (Rat.cast : ℚ → ℝ) *ᵥ z) = chi c z) :
    ∀ d, d + j₀ + 1 ≤ n → ∀ y, mstage (fun y => f (a⁻¹ * y)) d (a * y) = mstage f d y
  | 0, _, y => by
    show f (a⁻¹ * (a * y)) = f y
    rw [inv_mul_cancel_left]
  | d + 1, hd, y => by
    have ih := mstage_conj hM hf hc a j₀ L hL hconj hchi d (by omega)
    have hc0 : j₀ < n - 1 - d := by omega
    show mean (fun z => mstage (fun y => f (a⁻¹ * y)) d (colGL (n - 1 - d) z * (a * y)) *
      chi (n - 1 - d) z) = mean (fun z => mstage f d (colGL (n - 1 - d) z * y) * chi (n - 1 - d) z)
    have e : ∀ z, mstage (fun y => f (a⁻¹ * y)) d (colGL (n - 1 - d) z * (a * y)) *
        chi (n - 1 - d) z =
        (fun w => mstage f d (colGL (n - 1 - d) w * y) * chi (n - 1 - d) w)
          ((L (n - 1 - d)).map (Rat.cast : ℚ → ℝ) *ᵥ z) := by
      intro z
      rw [← mul_assoc, hconj _ hc0, mul_assoc, ih]
      show _ = _ * chi (n - 1 - d) _
      rw [hchi _ hc0]
    simp_rw [e]
    obtain ⟨hK, hP⟩ := mstage_kern hM hf hc (d := d) (by omega) y
    exact mean_comp hK hM hP _ (hL _ hc0)

def sA (φ : AdelicGL n → ℂ) (d : ℕ) (g : AdelicGL n) : ℂ := mstage (fun y => φ (y, g.2)) d g.1

theorem rat_apply {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (γ : GL (Fin n) ℚ) (y : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) :
    φ (y, (rationalPoint γ).2 * h) = φ ((rationalPoint γ).1⁻¹ * y, h) := by
  have e : ((y, (rationalPoint γ).2 * h) : AdelicGL n) =
      rationalPoint γ * ((rationalPoint γ).1⁻¹ * y, h) := by
    rw [Prod.mk_mul_mk, mul_inv_cancel_left]
  rw [e, hφ.rat]

theorem sA_conj {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (γ : GL (Fin n) ℚ) (j₀ : ℕ)
    (L : ℕ → Matrix (Fin n) (Fin n) ℚ) (hL : ∀ c, j₀ < c → (L c).det ≠ 0)
    (hconj : ∀ c, j₀ < c → ∀ z, colGL c z * (rationalPoint γ).1 =
      (rationalPoint γ).1 * colGL c ((L c).map (Rat.cast : ℚ → ℝ) *ᵥ z))
    (hchi : ∀ c, j₀ < c → ∀ z, chi c ((L c).map (Rat.cast : ℚ → ℝ) *ᵥ z) = chi c z)
    {d : ℕ} (hd : d + j₀ + 1 ≤ n) (g : AdelicGL n) : sA φ d (γ • g) = sA φ d g := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  unfold sA
  rw [smul_def]
  simp only [Prod.fst_mul, Prod.snd_mul]
  simp_rw [rat_apply hφ]
  exact mstage_conj hM hP (hφ.cont _) _ j₀ L hL hconj hchi d hd g.1

theorem sA_colGL {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (c : ℕ) (q : Fin n → ℚ) {d : ℕ}
    (hd : d ≤ n) (g : AdelicGL n) : sA φ d (colGL c q • g) = sA φ d g := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  obtain ⟨M', hM', hP'⟩ := perR_of hφ (colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2)
  unfold sA
  rw [smul_def, rationalPoint_colGL, Prod.fst_mul, Prod.snd_mul]
  have hfun : (fun y => φ (y, colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2)) =
      fun y => φ (colGL c (fun r => -(q r : ℝ)) * y, g.2) := by
    funext y
    exact rat_colGL hφ c q y g.2
  have hN : 0 < M * M' := Nat.mul_pos hM hM'
  have hPN : PerR (M * M') fun y => φ (y, g.2) := hP.mul M'
  have hPN' : PerR (M * M')
      (fun y => φ (y, colGL c (fun r => algebraMap ℚ FiniteAdeles (q r)) * g.2)) := by
    rw [mul_comm]; exact hP'.mul M
  rw [mstage_eq hN hPN' (hφ.cont _) d hd, mstage_eq hN hPN (hφ.cont _) d hd, hfun,
    stage_comm hN hPN (hφ.cont _) c _ d hd]
  simp only
  rw [← mul_assoc, colGL_mul]
  have e : ((fun r => -(q r : ℝ)) + fun r => (q r : ℝ)) = 0 := by funext r; simp
  rw [e, colGL_zero, one_mul]

theorem whit_eq_sA {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (g : AdelicGL n) :
    whit φ g = sA φ n g := by
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  rw [whit_eq (hφ.cont _) hM hP, sA, mstage_eq hM hP (hφ.cont _) n le_rfl]
  rfl

end Selberg.Automorphic.RS
