module

public import SelbergOrthogonality.Reflection.CharsP
public import SelbergOrthogonality.Reflection.Kernel
public import SelbergOrthogonality.TwistLogDerivative
public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section

open Complex Filter Set Topology Metric LSeries ArithmeticFunction DirichletCharacter
open scoped ComplexConjugate LSeries.notation

namespace Selberg.Reflection

lemma Ldir_ne_zero {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) : LFunction ψ s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h | h
  · intro hz
    exact hs.ne' (Theorems.generalizedRiemannHypothesis ψ hz (by linarith) h)
  · exact LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) h

lemma Ldir_mid {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (hψ : ψ ≠ 1) {s : ℂ} (hs₀ : σ₁ ≤ s.re) (hs₁ : s.re ≤ 2) :
    ‖deriv (LFunction ψ) s / LFunction ψ s‖ ≤
      (4 * (2 - σ₁ + (σ₁ - 1 / 2) / 3) / (3 / 2 - (2 - σ₁ + (σ₁ - 1 / 2) / 3)) /
        ((σ₁ - 1 / 2) / 3)) * (Real.log (48 * N * (2 + |s.im|)) + 1) := by
  set ρ := (σ₁ - 1 / 2) / 3 with hρdef
  set r := 2 - σ₁ + ρ with hrdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hrR : r < 3 / 2 := by rw [hrdef, hρdef]; linarith
  set M : ℝ := Real.log (48 * (N : ℝ) * (2 + |s.im|)) + 1 with hMdef
  let c : ℂ := 2 + (s.im : ℂ) * Complex.I
  let g (w : ℂ) := LFunction ψ (c + w)
  have hc : c.re = 2 := by simp [c, Complex.mul_re]
  have hci : c.im = s.im := by simp [c, Complex.mul_im]
  have hQ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hM : 0 < M := by
    rw [hMdef]
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg (by nlinarith [abs_nonneg s.im])) zero_lt_one
  have hD : Differentiable ℂ g :=
    (differentiable_LFunction hψ).comp (Differentiable.add (differentiable_const c) differentiable_id)
  have hR (w : ℂ) (hw : w ∈ ball (0 : ℂ) (3 / 2)) : 1 / 2 < (c + w).re := by
    have hnorm := (abs_le.mp (Complex.abs_re_le_norm w)).1
    have h := mem_ball_zero_iff.mp hw
    rw [Complex.add_re, hc]
    linarith
  have hZ : ∀ w ∈ ball (0 : ℂ) (3 / 2), g w ≠ 0 :=
    fun w hw => Ldir_ne_zero ψ hψ (hR w hw)
  have hB : ∀ w ∈ ball (0 : ℂ) (3 / 2), Real.log ‖g w‖ - Real.log ‖g 0‖ ≤ M := by
    intro w hw
    have hnorm : ‖c + w‖ ≤ 4 + |s.im| := by
      have h := (norm_add_le c w).trans (add_le_add le_rfl (mem_ball_zero_iff.mp hw).le)
      have hh := norm_add_le (2 : ℂ) ((s.im : ℂ) * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat] at hh
      change ‖c‖ ≤ 2 + |s.im| at hh
      linarith
    have hpos : 0 < (c + w).re := (by norm_num : (0 : ℝ) < 1 / 2).trans (hR w hw)
    have hInv : 1 + 1 / (c + w).re ≤ 3 := by
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hR w hw).le
      linarith
    have hg : ‖g w‖ ≤ 12 * (N : ℝ) * (2 + |s.im|) := by
      refine (twistDirichletL_norm_le ψ hψ hpos).trans ?_
      calc
        _ ≤ (N : ℝ) * (4 + |s.im|) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)) hInv
            (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by positivity) (abs_nonneg s.im)]
    have hg0 : 1 / 4 ≤ ‖g 0‖ := twistDirichletL_center_lower ψ (by simpa only [add_zero] using hc)
    have hlg := Real.log_le_log (norm_pos_iff.mpr (hZ w hw)) hg
    have hlg0 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hg0
    have he : Real.log (12 * (N : ℝ) * (2 + |s.im|)) - Real.log (1 / 4) =
        Real.log (48 * (N : ℝ) * (2 + |s.im|)) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      congr 1
      ring
    rw [hMdef]
    linarith
  let z := s - c
  have hz : ‖z‖ + ρ ≤ r := by
    have him : z.im = 0 := by simp [z, hci]
    have hre : z.re = s.re - 2 := by simp [z, hc]
    have he : z = ((s.re - 2 : ℝ) : ℂ) := Complex.ext (by simp [hre]) (by simp [him])
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs₁), hrdef]
    linarith
  have h := twist_logDerivative_bound (R := 3 / 2) (r := r) (ρ := ρ)
    (by norm_num) hrR hρ hM hD.differentiableOn hZ hB hz
  have hsz : c + z = s := by unfold z; ring
  have hG : deriv g z = deriv (LFunction ψ) s := by
    have hd := ((differentiable_LFunction hψ (c + z)).hasDerivAt.comp z
      (((hasDerivAt_id z).const_add c)))
    simpa only [g, hsz, mul_one, Function.comp_def] using hd.deriv
  erw [hG, show g z = LFunction ψ s by rw [show g z = LFunction ψ (c + z) from rfl, hsz]] at h
  refine h.trans (le_of_eq ?_)
  ring

lemma Ldir_bound {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N), ψ ≠ 1 → ∀ w : ℂ, σ₁ ≤ w.re →
      ‖deriv (LFunction ψ) w / LFunction ψ w‖ ≤ A * Real.log (N * (2 + |w.im|)) + B := by
  set σ := min σ₁ 1 with hσdef
  have hσ : 1 / 2 < σ := lt_min hσ₁ (by norm_num)
  have hσ1 : σ ≤ 1 := min_le_right _ _
  have hσσ : σ ≤ σ₁ := min_le_left _ _
  set A := 4 * (2 - σ + (σ - 1 / 2) / 3) / (3 / 2 - (2 - σ + (σ - 1 / 2) / 3)) /
    ((σ - 1 / 2) / 3) with hAdef
  have hA : 0 ≤ A := by
    rw [hAdef]
    have h1 : 0 < 2 - σ + (σ - 1 / 2) / 3 := by linarith
    have h2 : 0 < 3 / 2 - (2 - σ + (σ - 1 / 2) / 3) := by linarith
    have h3 : 0 < (σ - 1 / 2) / 3 := by linarith
    positivity
  set c2 := ∑' n, ‖term (fun n => (Λ n : ℂ)) 2 n‖ with hc2def
  have hc2 : 0 ≤ c2 := tsum_nonneg fun _ => norm_nonneg _
  have hl48 : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
  refine ⟨A, A * (Real.log 48 + 1) + c2, hA, by positivity, fun N _ ψ hψ w hw => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpos : 0 < (N : ℝ) * (2 + |w.im|) := by positivity
  have hLn : 0 ≤ Real.log (N * (2 + |w.im|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg w.im])
  have hAL : 0 ≤ A * Real.log (N * (2 + |w.im|)) := mul_nonneg hA hLn
  by_cases h2 : 2 ≤ w.re
  · have hw1 : 1 < w.re := by linarith
    have e := LSeries_twist_vonMangoldt_eq ψ hw1
    rw [← LFunction_eq_LSeries ψ hw1, ← deriv_LFunction_eq_deriv_LSeries ψ hw1, neg_div] at e
    rw [← norm_neg, ← e]
    have := LS_le_two (a := fun n => ψ n) (fun n => ψ.norm_le_one _) h2
    have hA1 : 0 ≤ A * (Real.log 48 + 1) := by positivity
    exact this.trans (by linarith)
  · push Not at h2
    have h := Ldir_mid hσ ψ hψ (hσσ.trans hw) h2.le
    rw [← hAdef] at h
    have e : Real.log (48 * N * (2 + |w.im|)) = Real.log 48 + Real.log (N * (2 + |w.im|)) := by
      rw [mul_assoc, Real.log_mul (by norm_num) hpos.ne']
    rw [e] at h
    refine h.trans ?_
    linarith

def Hoff (i j : PrimChar) (u : ℂ) : ℂ :=
  -(deriv (LFunction (psiC i j)) u / LFunction (psiC i j) u) - PpG (fun n => psiC i j n) u

lemma Hoff_eq {i j : PrimChar} {u : ℂ} (hu : 1 < u.re) :
    Hoff i j u = ∑' p : Nat.Primes, charsP.val i p * conj (charsP.val j p) *
      (Real.log p : ℂ) * (p : ℂ) ^ (-u) := by
  have h1 := LSeries_twist_vonMangoldt_eq (psiC i j) hu
  have h2 := split_gen (a := fun n => psiC i j n) (fun p k => by simp only [Nat.cast_pow, map_pow])
    (fun p => psiC_norm i j p) hu
  rw [Hoff, LFunction_eq_LSeries _ hu, deriv_LFunction_eq_deriv_LSeries _ hu, ← neg_div, ← h1]
  erw [h2, add_sub_cancel_right]
  refine tsum_congr fun p => ?_
  rw [psiC_apply]
  rfl

lemma Hoff_diff {i j : PrimChar} (h : i ≠ j) : DifferentiableOn ℂ (Hoff i j) {u | 1 / 2 < u.re} := by
  intro u hu
  have hψ := psiC_ne_one h
  have hA : AnalyticAt ℂ (LFunction (psiC i j)) u := (differentiable_LFunction hψ).analyticAt u
  have hne := Ldir_ne_zero (psiC i j) hψ (s := u) hu
  exact ((hA.deriv.differentiableAt.div hA.differentiableAt hne).neg).differentiableWithinAt.sub
    (PpG_diff (fun p => psiC_norm i j p) u hu)

def Dq (q : ℕ) : ℂ → ℂ := ∑ p ∈ q.primeFactors, fun u : ℂ => (Real.log p : ℂ) * (p : ℂ) ^ (-u)

lemma Dq_apply (q : ℕ) (u : ℂ) :
    Dq q u = ∑ p ∈ q.primeFactors, (Real.log p : ℂ) * (p : ℂ) ^ (-u) := by
  rw [Dq, Finset.sum_apply]

lemma Dq_diff (q : ℕ) : Differentiable ℂ (Dq q) := by
  refine Differentiable.sum fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hp0))

lemma Dq_norm {q : ℕ} (hq : q ≠ 0) {u : ℂ} (hu : 0 ≤ u.re) : ‖Dq q u‖ ≤ Real.log q := by
  rw [Dq_apply]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ p ∈ q.primeFactors, ‖(Real.log p : ℂ) * (p : ℂ) ^ (-u)‖ ≤ Real.log p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1),
      norm_natCast_cpow_of_pos hpp.pos]
    refine mul_le_of_le_one_right (Real.log_nonneg hp1) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by simp; linarith)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Real.log_le_log ?_ ?_
  · exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

lemma Dq_tsum {q : ℕ} (hq : q ≠ 0) (u : ℂ) :
    ∑' p : Nat.Primes, (if (p : ℕ) ∣ q then (Real.log p : ℂ) * (p : ℂ) ^ (-u) else 0) = Dq q u := by
  let S : Finset Nat.Primes := q.primeFactors.subtype Nat.Prime
  have hS : ∀ p : Nat.Primes, p ∈ S ↔ (p : ℕ) ∈ q.primeFactors := fun p => Finset.mem_subtype
  rw [tsum_eq_sum (s := S) (fun p hp => ?_)]
  · rw [Dq_apply]
    refine (Finset.sum_subtype_of_mem
      (fun n : ℕ => if n ∣ q then (Real.log n : ℂ) * (n : ℂ) ^ (-u) else 0)
      (fun x hx => Nat.prime_of_mem_primeFactors hx)).trans
      (Finset.sum_congr rfl fun p hp => ?_)
    simp [Nat.dvd_of_mem_primeFactors hp]
  · have hd : ¬ (p : ℕ) ∣ q := fun hd => hp ((hS p).2 (Nat.mem_primeFactors.2 ⟨p.prop, hd, hq⟩))
    simp [hd]

lemma val_mul_conj (i : PrimChar) (p : Nat.Primes) :
    charsP.val i p * conj (charsP.val i p) = if (p : ℕ) ∣ i.q then 0 else 1 := by
  have : NeZero i.q := ⟨i.pos.ne'⟩
  show i.χ p * conj (i.χ p) = _
  by_cases hd : (p : ℕ) ∣ i.q
  · rw [char_zero_of_not_coprime _ (by rwa [Nat.Prime.coprime_iff_not_dvd p.prop, not_not])]
    simp [hd]
  · have hu : IsUnit ((p : ℕ) : ZMod i.q) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((Nat.Prime.coprime_iff_not_dvd p.prop).2 hd)
    have h1 : ‖i.χ p‖ = 1 := by
      have := i.χ.unit_norm_eq_one hu.unit
      rwa [IsUnit.unit_spec] at this
    rw [Complex.mul_conj', h1]
    simp [hd]

lemma diag_sum (i : PrimChar) {u : ℂ} (hu : 1 < u.re) :
    ∑' p : Nat.Primes, charsP.val i p * conj (charsP.val i p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u) =
      (∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-u)) - Dq i.q u := by
  have hs : Summable fun p : Nat.Primes => (Real.log p : ℂ) * (p : ℂ) ^ (-u) := by
    refine ((LSeriesSummable_vonMangoldt hu).comp_injective Subtype.val_injective).congr
      fun p => ?_
    simp only [Function.comp_apply]
    rw [term_of_ne_zero p.prop.ne_zero, vonMangoldt_apply_prime p.prop, cpow_neg, div_eq_mul_inv]
  have hs' : Summable fun p : Nat.Primes =>
      if (p : ℕ) ∣ i.q then (Real.log p : ℂ) * (p : ℂ) ^ (-u) else 0 :=
    Summable.of_norm_bounded hs.norm fun p => by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
  rw [← Dq_tsum i.pos.ne' u, ← hs.tsum_sub hs']
  refine tsum_congr fun p => ?_
  rw [val_mul_conj]
  split_ifs <;> ring

def Hdir [DecidableEq PrimChar] (i j : PrimChar) (u : ℂ) : ℂ :=
  if i = j then Hz u - Dq i.q u else Hoff i j u

theorem kernel_dir [DecidableEq PrimChar] {σ₀ : ℝ} (hσ : 1 / 2 < σ₀) :
    ∃ CH, 0 ≤ CH ∧ Nonempty (Kernel charsP σ₀ CH) := by
  set ρ := (σ₀ - 1 / 2) / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hσ₁ : 1 / 2 < σ₀ - ρ := by rw [hρdef]; linarith
  obtain ⟨Az, hAz, hz⟩ := Hz_norm hσ₁
  obtain ⟨Ad, Bd, hAd, hBd, hd⟩ := Ldir_bound hσ₁
  set P1 := ∑' x, ppB 2 (σ₀ - ρ) x with hP1def
  have hP1 : 0 ≤ P1 := tsum_nonneg (ppB_nonneg 2 _)
  have hsum : ∀ i j u, 1 < u.re → Hdir i j u =
      (∑' p : Nat.Primes, charsP.val i p * conj (charsP.val j p) * (Real.log p : ℂ) *
        (p : ℂ) ^ (-u)) - if i = j then 1 / (u - 1) else 0 := by
    intro i j u hu
    by_cases h : i = j
    · subst h
      simp only [Hdir, ite_true]
      rw [Hz_eq hu, diag_sum i hu]
      ring
    · simp only [Hdir, h, ite_false, sub_zero]
      exact Hoff_eq hu
  have hholo : ∀ i j, DifferentiableOn ℂ (Hdir i j) {u | 1 / 2 < u.re} := by
    intro i j
    by_cases h : i = j
    · have e : Hdir i j = fun u => Hz u - Dq i.q u := funext fun u => by simp [Hdir, h]
      rw [e]
      exact Hz_diff.sub (Dq_diff _).differentiableOn
    · have e : Hdir i j = Hoff i j := funext fun u => by simp [Hdir, h]
      rw [e]
      exact Hoff_diff h
  have hbound : ∀ i j (w : ℂ), σ₀ - ρ ≤ w.re → ‖Hdir i j w‖ ≤
      (Az + 1 + Ad) * Real.log (charsP.q i * charsP.q j * (2 + |w.im|)) + (Bd + P1) := by
    intro i j w hw
    have hqi : (1 : ℝ) ≤ charsP.q i := charsP.q_ge i
    have hqj : (1 : ℝ) ≤ charsP.q j := charsP.q_ge j
    have hqq : (1 : ℝ) ≤ charsP.q i * charsP.q j := one_le_mul_of_one_le_of_one_le hqi hqj
    have hpos : 0 < charsP.q i * charsP.q j * (2 + |w.im|) := by
      have := abs_nonneg w.im
      exact mul_pos (by linarith) (by linarith)
    set Lw := Real.log (charsP.q i * charsP.q j * (2 + |w.im|)) with hLw
    have hLw0 : 0 ≤ Lw := Real.log_nonneg (by nlinarith [abs_nonneg w.im])
    have hAdL : 0 ≤ Ad * Lw := mul_nonneg hAd hLw0
    by_cases h : i = j
    · subst h
      simp only [Hdir, ite_true]
      have h1 := hz w hw
      have h2 := Dq_norm i.pos.ne' (u := w) (by linarith)
      have h3 : Real.log (2 + |w.im|) ≤ Lw :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg w.im])
      have h4 : Real.log i.q ≤ Lw := by
        refine Real.log_le_log (by exact_mod_cast i.pos) ?_
        show (i.q : ℝ) ≤ (i.q : ℝ) * i.q * (2 + |w.im|)
        have hq1 : (1 : ℝ) ≤ i.q := hqi
        calc (i.q : ℝ) = i.q * 1 * 1 := by ring
          _ ≤ i.q * i.q * (2 + |w.im|) := by gcongr; linarith [abs_nonneg w.im]
      have h5 := mul_le_mul_of_nonneg_left h3 hAz
      calc ‖Hz w - Dq i.q w‖ ≤ ‖Hz w‖ + ‖Dq i.q w‖ := norm_sub_le _ _
        _ ≤ (Az + 1 + Ad) * Lw + (Bd + P1) := by nlinarith
    · simp only [Hdir, h, ite_false]
      have h1 := hd (i.q * j.q) (psiC i j) (psiC_ne_one h) w hw
      have h2 := PpG_norm (a := fun n => psiC i j n) (fun p => psiC_norm i j p) hσ₁ hw
      rw [Nat.cast_mul] at h1
      have h3 : Ad * Real.log (i.q * j.q * (2 + |w.im|)) = Ad * Lw := rfl
      rw [Hoff]
      calc ‖-(deriv (LFunction (psiC i j)) w / LFunction (psiC i j) w) -
            PpG (fun n => psiC i j n) w‖
          ≤ ‖deriv (LFunction (psiC i j)) w / LFunction (psiC i j) w‖ +
            ‖PpG (fun n => psiC i j n) w‖ := by rw [← norm_neg (deriv _ w / _)]; exact norm_sub_le _ _
        _ ≤ (Az + 1 + Ad) * Lw + (Bd + P1) := by
            have : 0 ≤ (Az + 1) * Lw := mul_nonneg (by linarith) hLw0
            nlinarith
  have hA : 0 ≤ Az + 1 + Ad := by linarith
  have hB : 0 ≤ Bd + P1 := by linarith
  refine ⟨_, cl_nonneg hρ hA hB, ⟨{
    H := Hdir
    sum_eq := hsum
    holo := hholo
    H_bar := fun i j u hu => H_bar_of charsP Hdir hsum hholo i j hu
    bound := fun i j u hu => cauchy_log hρ hσ₁ (hholo i j) hA hB
      (one_le_mul_of_one_le_of_one_le (charsP.q_ge i) (charsP.q_ge j)) (hbound i j)
      (by linarith) }⟩⟩

end Selberg.Reflection
