module

public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

noncomputable section

open Matrix

namespace Selberg.RadialEuler.MatrixChernoff

def gseq (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, l => m l
  | j + 1, l => gseq m j (l + 1) + gseq m j 0 * m l

theorem gseq_bound {q : ℝ} (hq : 0 < q) (m : ℕ → ℝ) (h0 : ∀ a, 0 ≤ m a)
    (h1 : ∀ a, q * m a ≤ m (a + 1)) (h2 : ∀ a b, m a * m b ≤ m (a + b)) :
    ∀ j l, 0 ≤ gseq m j l ∧ gseq m j l ≤ (1 + 1 / q) ^ j * m (l + j) := by
  intro j
  induction j with
  | zero => intro l; simp [gseq, h0]
  | succ j ih =>
    intro l
    obtain ⟨a0, a1⟩ := ih (l + 1)
    obtain ⟨b0, b1⟩ := ih 0
    have hr : 0 ≤ (1 + 1 / q) ^ j := by positivity
    rw [show l + 1 + j = l + (j + 1) by omega] at a1
    rw [zero_add] at b1
    have hmul : gseq m j 0 * m l ≤ (1 + 1 / q) ^ j * m (l + j) := by
      calc gseq m j 0 * m l ≤ (1 + 1 / q) ^ j * m j * m l :=
            mul_le_mul_of_nonneg_right b1 (h0 l)
        _ = (1 + 1 / q) ^ j * (m j * m l) := by ring
        _ ≤ (1 + 1 / q) ^ j * m (j + l) := mul_le_mul_of_nonneg_left (h2 j l) hr
        _ = (1 + 1 / q) ^ j * m (l + j) := by rw [add_comm j l]
    have hq' : m (l + j) ≤ m (l + (j + 1)) / q := by
      rw [le_div_iff₀ hq, mul_comm]
      exact h1 (l + j)
    refine ⟨?_, ?_⟩
    · simp only [gseq]
      exact add_nonneg a0 (mul_nonneg b0 (h0 l))
    · simp only [gseq]
      calc gseq m j (l + 1) + gseq m j 0 * m l
          ≤ (1 + 1 / q) ^ j * m (l + (j + 1)) + (1 + 1 / q) ^ j * (m (l + (j + 1)) / q) :=
            add_le_add a1 (hmul.trans (mul_le_mul_of_nonneg_left hq' hr))
        _ = (1 + 1 / q) ^ (j + 1) * m (l + (j + 1)) := by ring

variable {ι : Type*} [Fintype ι]

theorem trace_vecMulVec_mul (v w : ι → ℂ) (X : Matrix ι ι ℂ) :
    trace (vecMulVec v w * X) = w ⬝ᵥ (X *ᵥ v) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem vecMulVec_mulVec_eq (v w x : ι → ℂ) : vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

theorem star_dotProduct_self (x : ι → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

theorem chebyshev_weighted (p x y : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hmono : ∀ i j, 0 ≤ (x i - x j) * (y i - y j)) :
    (∑ i, p i * x i) * (∑ i, p i * y i) ≤ ∑ i, p i * (x i * y i) := by
  have key : 0 ≤ ∑ i, ∑ j, p i * p j * ((x i - x j) * (y i - y j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hp j)) (hmono i j)
  have expand : ∑ i, ∑ j, p i * p j * ((x i - x j) * (y i - y j)) =
      (∑ i, p i * (x i * y i)) * (∑ j, p j) + (∑ i, p i) * (∑ j, p j * (x j * y j)) -
        (∑ i, p i * x i) * (∑ j, p j * y j) - (∑ i, p i * y i) * (∑ j, p j * x j) := by
    simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [expand, hs] at key
  nlinarith [key]

variable [DecidableEq ι]

theorem trace_pow_add_rankOne_le (B : Matrix ι ι ℂ) (v : ι → ℂ) {q : ℝ} (hq : 0 < q)
    (m : ℕ → ℝ) (hm : ∀ a, star v ⬝ᵥ (B ^ a *ᵥ v) = (m a : ℂ)) (h0 : ∀ a, 0 ≤ m a)
    (h1 : ∀ a, q * m a ≤ m (a + 1)) (h2 : ∀ a b, m a * m b ≤ m (a + b)) (n : ℕ) :
    (trace ((B + vecMulVec v (star v)) ^ n)).re ≤
      (trace (B ^ n)).re + ((1 + 1 / q) ^ n - 1) * m n := by
  set P := vecMulVec v (star v) with hP
  have hg : ∀ j l, star v ⬝ᵥ (((B + P) ^ j * B ^ l) *ᵥ v) = (gseq m j l : ℂ) := by
    intro j
    induction j with
    | zero => intro l; simp [gseq, hm]
    | succ j ih =>
      intro l
      have e2 : ((B + P) ^ j * P * B ^ l) *ᵥ v = (star v ⬝ᵥ (B ^ l *ᵥ v)) • ((B + P) ^ j *ᵥ v) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hP, vecMulVec_mulVec_eq, mulVec_smul]
      have e : ((B + P) ^ (j + 1) * B ^ l) *ᵥ v =
          ((B + P) ^ j * B ^ (l + 1)) *ᵥ v + (star v ⬝ᵥ (B ^ l *ᵥ v)) • (((B + P) ^ j * B ^ 0) *ᵥ v) := by
        rw [pow_succ, mul_add, add_mul, add_mulVec, mul_assoc ((B + P) ^ j) B, ← pow_succ', e2,
          pow_zero, mul_one]
      rw [e, dotProduct_add, dotProduct_smul, ih, ih, hm, smul_eq_mul]
      simp only [gseq]
      push_cast
      ring
  have ht : ∀ j a, (trace ((B + P) ^ j * B ^ a)).re ≤
      (trace (B ^ (a + j))).re + ((1 + 1 / q) ^ j - 1) * m (a + j) := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      intro a
      have e : trace ((B + P) ^ (j + 1) * B ^ a) =
          trace ((B + P) ^ j * B ^ (a + 1)) + (gseq m j a : ℂ) := by
        rw [pow_succ', add_mul, add_mul, trace_add, mul_assoc B, trace_mul_comm B, mul_assoc,
          ← pow_succ, mul_assoc P, hP, trace_vecMulVec_mul, ← hP, hg]
      rw [e, Complex.add_re, Complex.ofReal_re]
      have hi := ih (a + 1)
      rw [show a + 1 + j = a + (j + 1) by omega] at hi
      obtain ⟨_, hb⟩ := gseq_bound hq m h0 h1 h2 j a
      have hr : 0 ≤ (1 + 1 / q) ^ j := by positivity
      have hq' : m (a + j) ≤ m (a + (j + 1)) / q := by
        rw [le_div_iff₀ hq, mul_comm]
        exact h1 (a + j)
      have hb' := hb.trans (mul_le_mul_of_nonneg_left hq' hr)
      calc (trace ((B + P) ^ j * B ^ (a + 1))).re + gseq m j a
          ≤ (trace (B ^ (a + (j + 1)))).re + ((1 + 1 / q) ^ j - 1) * m (a + (j + 1)) +
              (1 + 1 / q) ^ j * (m (a + (j + 1)) / q) := add_le_add hi hb'
        _ = (trace (B ^ (a + (j + 1)))).re + ((1 + 1 / q) ^ (j + 1) - 1) * m (a + (j + 1)) := by
          ring
  simpa using ht n 0

variable {B : Matrix ι ι ℂ} (hB : B.IsHermitian)

theorem pow_eq_spectral (a : ℕ) :
    B ^ a = (hB.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => (hB.eigenvalues i : ℂ) ^ a) * star (hB.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hB.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, diagonal_pow]
  rfl

theorem quad_spectral (a : ℕ) (x : ι → ℂ) :
    star x ⬝ᵥ (B ^ a *ᵥ x) = ((∑ i, hB.eigenvalues i ^ a *
      ‖(star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix ι ι ℂ := ↑hB.eigenvectorUnitary
  have hU : star x ᵥ* U = star (star U *ᵥ x) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [pow_eq_spectral hB a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hU]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul', Complex.star_def]
  ring

theorem trace_pow_spectral (a : ℕ) : trace (B ^ a) = ((∑ i, hB.eigenvalues i ^ a : ℝ) : ℂ) := by
  rw [pow_eq_spectral hB a, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal]
  push_cast
  rfl

theorem norm_sq_star_unitary (x : ι → ℂ) :
    ∑ i, ‖(star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h := quad_spectral hB 0 x
  rw [pow_zero, one_mulVec, star_dotProduct_self] at h
  simpa using (Complex.ofReal_injective h).symm

theorem unitary_col_norm (i : ι) :
    ∑ j, ‖(hB.eigenvectorUnitary : Matrix ι ι ℂ) j i‖ ^ 2 = 1 := by
  have h := norm_sq_star_unitary hB ((hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec] at h
  rw [mulVec_single_one] at h
  simpa [Pi.single_apply, apply_ite] using h.symm

theorem eigenvalues_ge {q : ℝ}
    (hBq : ∀ x : ι → ℂ, q * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (B *ᵥ x)).re) (i : ι) :
    q ≤ hB.eigenvalues i := by
  set U : Matrix ι ι ℂ := ↑hB.eigenvectorUnitary
  have hx : star U *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]
  have h := hBq (U *ᵥ Pi.single i 1)
  have e1 := quad_spectral hB 1 (U *ᵥ Pi.single i 1)
  rw [pow_one] at e1
  rw [e1, Complex.ofReal_re, ← norm_sq_star_unitary hB, hx] at h
  simpa [Pi.single_apply, apply_ite] using h

theorem trace_rankOne_step {q : ℝ} (hq : 0 < q)
    (hBq : ∀ x : ι → ℂ, q * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (B *ᵥ x)).re)
    (v : ι → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (n : ℕ) :
    (trace ((B + vecMulVec v (star v)) ^ n)).re ≤ (trace (B ^ n)).re + ((1 + 1 / q) ^ n - 1) *
      ∑ i, hB.eigenvalues i ^ n *
        ‖(star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2 := by
  set p : ι → ℝ := fun i => ‖(star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ v) i‖ ^ 2
  have hp : ∀ i, 0 ≤ p i := fun i => by positivity
  have hs : ∑ i, p i = 1 := (norm_sq_star_unitary hB v).trans hv
  have hl : ∀ i, q ≤ hB.eigenvalues i := eigenvalues_ge hB hBq
  have hl0 : ∀ i, 0 ≤ hB.eigenvalues i := fun i => hq.le.trans (hl i)
  refine trace_pow_add_rankOne_le B v hq (fun a => ∑ i, hB.eigenvalues i ^ a * p i)
    (fun a => quad_spectral hB a v) (fun a => Finset.sum_nonneg fun i _ => by
      have := hl0 i; positivity) (fun a => ?_) (fun a b => ?_) n
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ]
    have := hl0 i
    have := hp i
    have : q * hB.eigenvalues i ^ a ≤ hB.eigenvalues i ^ a * hB.eigenvalues i := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hl i) (by positivity)
    nlinarith
  · have h := chebyshev_weighted p (fun i => hB.eigenvalues i ^ a) (fun i => hB.eigenvalues i ^ b)
      hp hs (fun i j => ?_)
    · simp only [pow_add]
      calc (∑ i, hB.eigenvalues i ^ a * p i) * ∑ i, hB.eigenvalues i ^ b * p i
          = (∑ i, p i * hB.eigenvalues i ^ a) * ∑ i, p i * hB.eigenvalues i ^ b := by
            simp only [mul_comm]
        _ ≤ ∑ i, p i * (hB.eigenvalues i ^ a * hB.eigenvalues i ^ b) := h
        _ = ∑ i, hB.eigenvalues i ^ a * hB.eigenvalues i ^ b * p i := by
            simp only [mul_comm]
    · rcases le_total (hB.eigenvalues i) (hB.eigenvalues j) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.2 (pow_le_pow_left₀ (hl0 i) h a))
          (sub_nonpos.2 (pow_le_pow_left₀ (hl0 i) h b))
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (hl0 j) h a))
          (sub_nonneg.2 (pow_le_pow_left₀ (hl0 j) h b))

theorem pow_le_trace_pow {t : ℝ} (ht : 0 ≤ t) (hl : ∀ i, 0 ≤ hB.eigenvalues i) (x : ι → ℂ)
    (hx : t * ∑ i, ‖x i‖ ^ 2 < (star x ⬝ᵥ (B *ᵥ x)).re) (n : ℕ) :
    t ^ n ≤ (trace (B ^ n)).re := by
  have e1 := quad_spectral hB 1 x
  rw [pow_one] at e1
  rw [e1, Complex.ofReal_re, ← norm_sq_star_unitary hB x, Finset.mul_sum] at hx
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hx
  have hti : t < hB.eigenvalues i := by
    by_contra h
    push Not at h
    have : hB.eigenvalues i ^ 1 *
        ‖(star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 ≤
        t * ‖(star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    linarith
  rw [trace_pow_spectral hB n, Complex.ofReal_re]
  calc t ^ n ≤ hB.eigenvalues i ^ n := pow_le_pow_left₀ ht hti.le n
    _ ≤ ∑ j, hB.eigenvalues j ^ n :=
      Finset.single_le_sum (f := fun j => hB.eigenvalues j ^ n) (fun j _ => pow_nonneg (hl j) n)
        (Finset.mem_univ i)

end Selberg.RadialEuler.MatrixChernoff
