module

public import SelbergOrthogonality.TwistPrimitive.Window

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Topology ContDiff

namespace Selberg.Explicit

def hc0 (W Y : ℝ) (ξ : ℝ) : ℂ := kfun W ξ * cexp (-(Y : ℂ) * ξ * I)

lemma hc0_zero {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) (Y : ℝ) {ξ : ℝ}
    (hξ : ρ / W < |ξ|) : hc0 W Y ξ = 0 := by
  rw [hc0, kfun_zero hρ hW hξ, zero_mul]

lemma hc0_bump {W : ℝ} (hW : 0 < W) (Y : ℝ) : Bump (hc0 W Y) := by
  have hk := kfun_bump hW
  obtain ⟨ρ, hρ0, hρ⟩ := auto_support
  have hexp : ContDiff ℝ ∞ (fun x : ℝ => cexp (-(Y : ℂ) * x * I)) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  refine ⟨hk.smooth.mul hexp, ?_⟩
  refine HasCompactSupport.intro (isCompact_Icc (a := -(ρ / W)) (b := ρ / W)) fun ξ hξ => ?_
  apply hc0_zero hρ hW
  rw [mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

lemma lap_h0 {W : ℝ} (hW : 0 < W) (Y : ℝ) (s : ℂ) :
    lap (hc0 W Y) s = lap auto (1 / 2 + (s - Y * I - 1 / 2) / W) := by
  show lap (fun ξ => kfun W ξ * cexp (-(Y : ℂ) * ξ * I)) s = _
  rw [lap_mod, lap_kfun hW]

lemma hc0_line {W : ℝ} (hW : 0 < W) (Y t : ℝ) :
    lap (hc0 W Y) ((1 / 2 : ℝ) + t * I) = ((qline ((t - Y) / W) : ℝ) : ℂ) := by
  rw [lap_h0 hW]
  have e1 : (1 / 2 + (((1 / 2 : ℝ) : ℂ) + t * I - Y * I - 1 / 2) / W : ℂ) =
      ((1 / 2 : ℝ) : ℂ) + (((t - Y) / W : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e1, lap_auto_line]
  rfl

lemma hc0_at_zero (W Y : ℝ) : hc0 W Y 0 = (W : ℂ) * auto 0 := by
  simp [hc0, kfun]

lemma auto_zero : auto 0 = (((∫ u, qline u) / (2 * Real.pi) : ℝ) : ℂ) := by
  have h := auto_bump.line_fourier (1 / 2) 0
  have e : ∀ t : ℝ, lap auto (((1 / 2 : ℝ) : ℂ) + t * I) * cexp (-((((1 / 2 : ℝ) : ℂ) + t * I) *
      ((0 : ℝ) : ℂ))) = ((qline t : ℝ) : ℂ) := by
    intro t
    rw [lap_auto_line]
    simp [qline]
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  push_cast
  rw [h]
  field_simp

lemma lap_shift (h : ℝ → ℂ) (x : ℝ) (s : ℂ) :
    lap (fun ξ => h (ξ - x)) s = cexp ((s - 1 / 2) * x) * lap h s := by
  rw [lap, lap]
  have e : (fun ξ : ℝ => h (ξ - x) * cexp ((s - 1 / 2) * ξ)) =
      fun ξ => (fun u : ℝ => cexp ((s - 1 / 2) * x) * (h u * cexp ((s - 1 / 2) * u))) (ξ - x) := by
    funext ξ
    simp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, integral_sub_right_eq_self
    (fun u : ℝ => cexp ((s - 1 / 2) * x) * (h u * cexp ((s - 1 / 2) * u))) x, integral_const_mul]

lemma Bump.shift {h : ℝ → ℂ} (hb : Bump h) (x : ℝ) : Bump (fun ξ => h (ξ - x)) :=
  ⟨hb.smooth.comp (contDiff_id.sub contDiff_const), hb.supp.comp_homeomorph (Homeomorph.subRight x)⟩

def sgn3 : Finset ℤ := {-1, 0, 1}

def sgns (S : Finset Nat.Primes) : Finset (S → ℤ) := Fintype.piFinset fun _ => sgn3

def lom (k : ℕ) (p : Nat.Primes) : ℝ := k * Real.log (p : ℕ)

def shf (k : ℕ) {S : Finset Nat.Primes} (ε : S → ℤ) : ℝ := ∑ p, (ε p : ℝ) * lom k p.1

def cf (β : ℝ) (e : ℤ) : ℂ := if e = 0 then 1 else cexp ((e : ℂ) * β * I) / 2

def cfs {S : Finset Nat.Primes} (β : Nat.Primes → ℝ) (ε : S → ℤ) : ℂ := ∏ p, cf (β p.1) (ε p)

def hS (W Y : ℝ) (S : Finset Nat.Primes) (k : ℕ) (β : Nat.Primes → ℝ) (ξ : ℝ) : ℂ :=
  ∑ ε ∈ sgns S, cfs β ε * hc0 W Y (ξ - shf k ε)

def fac (β L : ℝ) (s : ℂ) : ℂ := ∑ e ∈ sgn3, cf β e * cexp ((s - 1 / 2) * (((e : ℝ) * L : ℝ) : ℂ))

lemma lom_nonneg (k : ℕ) (p : Nat.Primes) : 0 ≤ lom k p := by
  unfold lom
  have : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt.le
  have := Real.log_nonneg this
  positivity

lemma mem_sgn3 {e : ℤ} (h : e ∈ sgn3) : e = -1 ∨ e = 0 ∨ e = 1 := by
  simpa [sgn3] using h

lemma abs_le_one_of_sgn3 {e : ℤ} (h : e ∈ sgn3) : |(e : ℝ)| ≤ 1 := by
  rcases mem_sgn3 h with rfl | rfl | rfl <;> norm_num

lemma mem_sgns {S : Finset Nat.Primes} {ε : S → ℤ} : ε ∈ sgns S ↔ ∀ p, ε p ∈ sgn3 := by
  simp [sgns, Fintype.mem_piFinset]

lemma abs_shf_le {S : Finset Nat.Primes} (k : ℕ) {ε : S → ℤ} (hε : ε ∈ sgns S) :
    |shf k ε| ≤ ∑ p : S, lom k p.1 := by
  unfold shf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_of_nonneg (lom_nonneg k p.1)]
  have := abs_le_one_of_sgn3 (mem_sgns.1 hε p)
  have := lom_nonneg k p.1
  nlinarith

lemma hS_zero {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) (Y : ℝ)
    (S : Finset Nat.Primes) (k : ℕ) (β : Nat.Primes → ℝ) {ξ : ℝ}
    (hξ : ρ / W + ∑ p : S, lom k p.1 < |ξ|) : hS W Y S k β ξ = 0 := by
  unfold hS
  refine Finset.sum_eq_zero fun ε hε => ?_
  rw [hc0_zero hρ hW Y, mul_zero]
  have h1 := abs_shf_le k hε
  have h2 := abs_sub_abs_le_abs_sub ξ (shf k ε)
  linarith

lemma hS_bump {W : ℝ} (hW : 0 < W) (Y : ℝ) (S : Finset Nat.Primes) (k : ℕ)
    (β : Nat.Primes → ℝ) : Bump (hS W Y S k β) := by
  obtain ⟨ρ, hρ0, hρ⟩ := auto_support
  have hb := hc0_bump hW Y
  refine ⟨ContDiff.sum fun ε _ => contDiff_const.mul (hb.shift (shf k ε)).smooth, ?_⟩
  set R := ρ / W + ∑ p : S, lom k p.1
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun ξ hξ => ?_
  apply hS_zero hρ hW
  rw [mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl h)

lemma lap_finset_sum {ι : Type*} (T : Finset ι) (c : ι → ℂ) (f : ι → ℝ → ℂ)
    (hf : ∀ i, Bump (f i)) (s : ℂ) :
    lap (fun ξ => ∑ i ∈ T, c i * f i ξ) s = ∑ i ∈ T, c i * lap (f i) s := by
  unfold lap
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => ((hf i).integrable_mul s).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma fac_eq (β L : ℝ) (s : ℂ) : fac β L s = 1 + (cexp (β * I) * cexp ((s - 1 / 2) * L) +
    cexp (-(β * I)) * cexp (-((s - 1 / 2) * L))) / 2 := by
  simp [fac, sgn3, cf]
  ring_nf

lemma fac_line (β L t : ℝ) :
    fac β L ((1 / 2 : ℝ) + t * I) = ((1 + Real.cos (t * L + β) : ℝ) : ℂ) := by
  rw [fac_eq]
  push_cast
  rw [Complex.cos, ← Complex.exp_add, ← Complex.exp_add]
  ring_nf

lemma lap_hS {W : ℝ} (hW : 0 < W) (Y : ℝ) (S : Finset Nat.Primes) (k : ℕ)
    (β : Nat.Primes → ℝ) (s : ℂ) :
    lap (hS W Y S k β) s = lap (hc0 W Y) s * ∏ p : S, fac (β p.1) (lom k p.1) s := by
  have hb := hc0_bump hW Y
  have e1 : hS W Y S k β = fun ξ => ∑ ε ∈ sgns S, cfs β ε * (fun ξ => hc0 W Y (ξ - shf k ε)) ξ :=
    rfl
  rw [e1, lap_finset_sum _ _ _ (fun ε => hb.shift (shf k ε))]
  simp_rw [lap_shift]
  rw [mul_comm (lap (hc0 W Y) s)]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  unfold fac sgns
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  unfold cfs shf
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]

lemma hS_line {W : ℝ} (hW : 0 < W) (Y : ℝ) (S : Finset Nat.Primes) (k : ℕ)
    (β : Nat.Primes → ℝ) (t : ℝ) :
    lap (hS W Y S k β) ((1 / 2 : ℝ) + t * I) =
      ((qline ((t - Y) / W) * ∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1)) : ℝ) : ℂ) := by
  rw [lap_hS hW, hc0_line hW]
  simp_rw [fac_line]
  push_cast
  rfl

end Selberg.Explicit
