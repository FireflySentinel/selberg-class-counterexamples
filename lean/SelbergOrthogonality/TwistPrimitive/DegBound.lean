module

public import SelbergOrthogonality.TwistPrimitive.DegCore
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section

noncomputable section

open Complex Complex.Hadamard Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

lemma re_mul_exp_neg_arg (Δ : ℂ) : (Δ * cexp (((-Complex.arg Δ : ℝ) : ℂ) * I)).re = ‖Δ‖ := by
  have h := Complex.norm_mul_exp_arg_mul_I Δ
  have : Δ * cexp (((-Complex.arg Δ : ℝ) : ℂ) * I) = (‖Δ‖ : ℂ) := by
    conv_lhs => rw [← h]
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    simp
  rw [this, Complex.ofReal_re]

theorem fiber_bound {aM b : Coeff} {AM Ab : Archimedean} {mM mb : ℕ} {gM gb : ℂ → ℂ}
    {bM bb : ℕ → ℕ → ℂ}
    (hM : Continuation aM AM mM gM) (hME : GlobalEuler aM)
    (hrM : ∀ s : ℂ, 1 < s.re → Summable (logTerm bM s) ∧
      LSeries aM s = cexp (∑' i, logTerm bM s i))
    (hMl : ∀ s, xi AM mM gM s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hb : Continuation b Ab mb gb) (hbE : GlobalEuler b)
    (hrb : ∀ s : ℂ, 1 < s.re → Summable (logTerm bb s) ∧
      LSeries b s = cexp (∑' i, logTerm bb s i))
    (hbl : ∀ s, xi Ab mb gb s = 0 → s ≠ 0 → s ≠ 1 → s.re = 1 / 2)
    (hbs : Summable fun ρ : {ρ : ℂ // xi Ab mb gb ρ = 0} =>
      (analyticOrderNatAt (xi Ab mb gb) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2)
    (hd : Ab.degree = AM.degree)
    (hw : ∀ W₀ : ℝ, ∃ W, W₀ ≤ W ∧ ∀ t : ℝ, |t - W ^ 4| ≤ W ^ 2 / 4 →
      analyticOrderNatAt (xi Ab mb gb) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≤
        analyticOrderNatAt (xi AM mM gM) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :
    ∃ B : ℝ, ∀ (S : Finset Nat.Primes) (k : ℕ), 1 ≤ k →
      ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) *
        ‖coef bM (p, k - 1) - coef bb (p, k - 1)‖ ≤ B := by
  obtain ⟨CM, TM, hTM, hLM⟩ := Lr_log AM
  obtain ⟨Cb, Tb, hTb, hLb⟩ := Lr_log Ab
  have hwt : ∑ j, Ab.weight j = ∑ j, AM.weight j := by
    have := hd
    simp only [Archimedean.degree] at this
    linarith
  refine ⟨2 * CM + 2 * Cb, fun S k hk => ?_⟩
  obtain ⟨W₀, C, hcore⟩ := core hM hME hrM hMl hb hbE hrb hbl hbs S hk
    (fun p => -Complex.arg (coef bM (p, k - 1) - coef bb (p, k - 1)))
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨W, hW, hdom⟩ := hw (max (max W₀ 1) (max (|C| / η) (max TM Tb)))
  have hW0 : W₀ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW
  have hW1 : 1 ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW
  have hWC : |C| / η ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hWT : max TM Tb ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hW4 : W ≤ W ^ 4 := le_self_pow₀ hW1 (by norm_num)
  have h := hcore W hW0 hdom
  beta_reduce at h
  simp only [re_mul_exp_neg_arg] at h
  have t1 := abs_le.1 (hLM (W ^ 4) (by linarith [le_max_left TM Tb]))
  have t2 := abs_le.1 (hLb (W ^ 4) (by linarith [le_max_right TM Tb]))
  have hWpos : 0 < W := by linarith
  have hCW : C / W ≤ η := by
    rw [div_le_iff₀ hWpos]
    have := (div_le_iff₀ hη).1 hWC
    linarith [le_abs_self C]
  rw [hwt] at t2
  linarith [t1.2, t2.1]

theorem summable_diff {b1 b2 : ℕ → ℕ → ℂ} {θ1 θ2 C1 C2 B : ℝ} (hθ1 : θ1 < 1 / 2)
    (hθ2 : θ2 < 1 / 2)
    (h1 : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b1 p j‖ ≤ C1 * (p : ℝ) ^ ((j : ℝ) * θ1))
    (h2 : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b2 p j‖ ≤ C2 * (p : ℝ) ^ ((j : ℝ) * θ2))
    (hB : ∀ (S : Finset Nat.Primes) (k : ℕ), 1 ≤ k →
      ∑ p ∈ S, Real.exp (-(freq (p, k - 1) / 2)) *
        ‖coef b1 (p, k - 1) - coef b2 (p, k - 1)‖ ≤ B) :
    Summable fun i : Nat.Primes × ℕ => Real.exp (-(freq i / 2)) * ‖coef b1 i - coef b2 i‖ := by
  set f := fun i : Nat.Primes × ℕ => Real.exp (-(freq i / 2)) * ‖coef b1 i - coef b2 i‖ with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  set θ := max θ1 θ2 with hθdef
  have hθ : θ < 1 / 2 := max_lt hθ1 hθ2
  set η := 1 / 2 - θ with hηdef
  have hη : 0 < η := by linarith
  set C := |C1| + |C2| with hCdef
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 3 / η ≤ J := ⟨⌈3 / η⌉₊, Nat.le_ceil _⟩
  set r := Real.exp (-(η * Real.log 2)) with hr
  set G := fun i : Nat.Primes × ℕ =>
    16 * C * (((i.1 : ℕ) : ℝ) ^ (-2 : ℝ) * (((i.2 + 1 : ℕ) : ℝ) * r ^ (i.2 + 1))) with hGdef
  have hG0 : ∀ i, 0 ≤ G i := fun i => by positivity
  have htail : ∀ i : Nat.Primes × ℕ, J ≤ i.2 → f i ≤ G i := by
    rintro ⟨p, j⟩ hi
    simp only at hi
    set L := Real.log (p : ℕ) with hLdef
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hp2
    have hL0 : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
    set n : ℝ := ((j + 1 : ℕ) : ℝ) with hndef
    have hn0 : 0 < n := by positivity
    have hfreq : freq (p, j) = n * L := rfl
    have hnorm : ∀ b : ℕ → ℕ → ℂ, ‖coef b (p, j)‖ = ‖b p (j + 1)‖ * (n * L) := by
      intro b
      simp only [coef]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (freq_nonneg _), hfreq]
    have hb : ∀ (b : ℕ → ℕ → ℂ) (Ci θi : ℝ), θi ≤ θ → |Ci| ≤ C →
        (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b p j‖ ≤ Ci * (p : ℝ) ^ ((j : ℝ) * θi)) →
        ‖b p (j + 1)‖ ≤ C * Real.exp (L * (n * θ)) := by
      intro b Ci θi hθi hCi hbi
      have hc0 := hbi p p.2 (j + 1) (Nat.succ_pos j)
      have hx : ((p : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ) * θi) ≤ ((p : ℕ) : ℝ) ^ (n * θ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left hθi hn0.le)
      have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ) * θi) := by positivity
      have hx2 : ((p : ℕ) : ℝ) ^ (n * θ) = Real.exp (L * (n * θ)) := Real.rpow_def_of_pos hp0 _
      calc ‖b p (j + 1)‖ ≤ Ci * ((p : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ) * θi) := hc0
        _ ≤ |Ci| * ((p : ℕ) : ℝ) ^ (((j + 1 : ℕ) : ℝ) * θi) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hx0
        _ ≤ C * ((p : ℕ) : ℝ) ^ (n * θ) := mul_le_mul hCi hx hx0 hC0
        _ = C * Real.exp (L * (n * θ)) := by rw [hx2]
    have h1' := hb b1 C1 θ1 (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _)) h1
    have h2' := hb b2 C2 θ2 (le_max_right _ _) (le_add_of_nonneg_left (abs_nonneg _)) h2
    have hnL : 0 ≤ n * L := by positivity
    have hstep1 : f (p, j) ≤
        Real.exp (-(n * L / 2)) * (2 * C * Real.exp (L * (n * θ)) * (n * L)) := by
      simp only [hf]
      rw [hfreq]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      calc ‖coef b1 (p, j) - coef b2 (p, j)‖ ≤ ‖coef b1 (p, j)‖ + ‖coef b2 (p, j)‖ :=
            norm_sub_le _ _
        _ = ‖b1 p (j + 1)‖ * (n * L) + ‖b2 p (j + 1)‖ * (n * L) := by rw [hnorm, hnorm]
        _ ≤ C * Real.exp (L * (n * θ)) * (n * L) + C * Real.exp (L * (n * θ)) * (n * L) := by
            gcongr
        _ = 2 * C * Real.exp (L * (n * θ)) * (n * L) := by ring
    have hstep2 : Real.exp (-(n * L / 2)) * (2 * C * Real.exp (L * (n * θ)) * (n * L)) =
        2 * C * n * (L * Real.exp (-(n * η * L))) := by
      have : Real.exp (-(n * L / 2)) * Real.exp (L * (n * θ)) = Real.exp (-(n * η * L)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hηdef]
        ring
      calc Real.exp (-(n * L / 2)) * (2 * C * Real.exp (L * (n * θ)) * (n * L)) =
          2 * C * n * (L * (Real.exp (-(n * L / 2)) * Real.exp (L * (n * θ)))) := by ring
        _ = 2 * C * n * (L * Real.exp (-(n * η * L))) := by rw [this]
    have hn3 : 3 ≤ n * η := by
      have hJn : (J : ℝ) ≤ n := by
        rw [hndef]
        push_cast
        have : (J : ℝ) ≤ j := by exact_mod_cast hi
        linarith
      have := (div_le_iff₀ hη).1 hJ
      nlinarith
    have hstep3 : L * Real.exp (-(n * η * L)) ≤
        Real.exp (-(2 * L)) * (8 * Real.exp (-(n * η) * Real.log 2)) := by
      have e1 : Real.exp (-(n * η * L)) =
          Real.exp (-(3 * L)) * Real.exp (-((n * η - 3) * L)) := by
        rw [← Real.exp_add]
        ring_nf
      have e2 : Real.exp (-((n * η - 3) * L)) ≤ Real.exp (-((n * η - 3) * Real.log 2)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e3 : L * Real.exp (-(3 * L)) ≤ Real.exp (-(2 * L)) := by
        have := Real.add_one_le_exp L
        calc L * Real.exp (-(3 * L)) ≤ Real.exp L * Real.exp (-(3 * L)) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = Real.exp (-(2 * L)) := by
              rw [← Real.exp_add]
              ring_nf
      have e4 : Real.exp (-((n * η - 3) * Real.log 2)) = 8 * Real.exp (-(n * η) * Real.log 2) := by
        have h8 : Real.exp (3 * Real.log 2) = 8 := by
          rw [show (3 : ℝ) * Real.log 2 = ((3 : ℕ) : ℝ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
          norm_num
        rw [show -((n * η - 3) * Real.log 2) = 3 * Real.log 2 + (-(n * η) * Real.log 2) by ring,
          Real.exp_add, h8]
      calc L * Real.exp (-(n * η * L)) =
          (L * Real.exp (-(3 * L))) * Real.exp (-((n * η - 3) * L)) := by rw [e1]; ring
        _ ≤ Real.exp (-(2 * L)) * Real.exp (-((n * η - 3) * Real.log 2)) :=
          mul_le_mul e3 e2 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(2 * L)) * (8 * Real.exp (-(n * η) * Real.log 2)) := by rw [e4]
    have hG : G (p, j) =
        16 * C * (Real.exp (-(2 * L)) * (n * Real.exp (-(n * η) * Real.log 2))) := by
      simp only [hGdef]
      have hp : ((p : ℕ) : ℝ) ^ (-2 : ℝ) = Real.exp (-(2 * L)) := by
        rw [Real.rpow_def_of_pos hp0]
        congr 1
        ring
      have hrn : r ^ (j + 1) = Real.exp (-(n * η) * Real.log 2) := by
        rw [hr, ← Real.exp_nat_mul]
        congr 1
        rw [hndef]
        ring
      rw [hp, hrn]
    calc f (p, j) ≤ _ := hstep1
      _ = 2 * C * n * (L * Real.exp (-(n * η * L))) := hstep2
      _ ≤ 2 * C * n * (Real.exp (-(2 * L)) * (8 * Real.exp (-(n * η) * Real.log 2))) := by
          gcongr
      _ = G (p, j) := by rw [hG]; ring
  have hGs : Summable G := by
    have hP : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      Nat.Primes.summable_rpow.2 (by norm_num)
    have hr1 : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    have hQ : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) * r ^ (j + 1))) := by
      have hc0 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one 1 hr1
      have h1 := (summable_nat_add_iff 1).2 hc0
      refine h1.congr fun j => ?_
      simp only [pow_one]
    exact (hP.mul_of_nonneg hQ (fun _ => by positivity) (fun _ => by positivity)).mul_left (16 * C)
  have hfib : ∀ j : ℕ, Summable (fun p : Nat.Primes => f (p, j)) := fun j =>
    summable_of_sum_le (fun p => hf0 _) (fun u => by
      have := hB u (j + 1) (by omega)
      simpa using this)
  have hfib' : ∀ j : ℕ, Summable (fun i : Nat.Primes × ℕ => if i.2 = j then f i else 0) := by
    intro j
    have hinj : Function.Injective (fun p : Nat.Primes => (p, j)) := fun a b h =>
      (Prod.mk.inj h).1
    rw [← hinj.summable_iff]
    · refine (hfib j).congr fun p => ?_
      simp
    · intro x hx
      have : x.2 ≠ j := fun h => hx ⟨x.1, by ext <;> simp [h]⟩
      simp [this]
  have hhead : Summable (fun i : Nat.Primes × ℕ =>
      ∑ j ∈ Finset.range J, if i.2 = j then f i else 0) :=
    summable_sum fun j _ => hfib' j
  have htl : Summable (fun i : Nat.Primes × ℕ => if i.2 < J then 0 else f i) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hGs
    · split_ifs
      exacts [le_rfl, hf0 i]
    · split_ifs with h
      exacts [hG0 i, htail i (not_lt.1 h)]
  refine (hhead.add htl).congr fun i => ?_
  by_cases h : i.2 < J <;> simp [h, Finset.sum_ite_eq, Finset.mem_range]

end Selberg.Explicit
