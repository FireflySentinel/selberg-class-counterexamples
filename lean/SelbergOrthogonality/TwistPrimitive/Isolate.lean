module

public import SelbergOrthogonality.TwistPrimitive.CosMod

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

lemma sep_one (x : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, Real.log m ≠ x → δ ≤ |Real.log m - x| := by
  classical
  set N := ⌈Real.exp (x + 1)⌉₊
  set T : Finset ℝ := ((Finset.range (N + 1)).filter fun m : ℕ => Real.log m ≠ x).image
    fun m : ℕ => |Real.log m - x|
  refine ⟨(insert 1 T).min' (Finset.insert_nonempty _ _), ?_, fun m hm => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hy
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hm).2)
  · by_cases hmN : m ≤ N
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hmN), hm⟩, rfl⟩))
    · push Not at hmN
      refine (Finset.min'_le _ _ (Finset.mem_insert_self 1 T)).trans ?_
      have h1 : Real.exp (x + 1) < m := by
        have := Nat.le_ceil (Real.exp (x + 1))
        have h2 : (N : ℝ) < m := by exact_mod_cast hmN
        linarith
      have hm0 : (0 : ℝ) < m := lt_trans (Real.exp_pos _) h1
      have h3 : x + 1 < Real.log m := by
        rw [Real.lt_log_iff_exp_lt hm0]
        exact h1
      rw [abs_of_pos (by linarith)]
      linarith

lemma sep {α : Type*} (T : Finset α) (x : α → ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ T, ∀ m : ℕ, Real.log m ≠ x a → δ ≤ |Real.log m - x a| := by
  classical
  choose δf hδf0 hδf using fun a => sep_one (x a)
  refine ⟨(insert 1 (T.image δf)).min' (Finset.insert_nonempty _ _), ?_, fun a ha m hm => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      exact hδf0 a
  · exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δf ha))).trans
      (hδf a m hm)

lemma shf_split {S : Finset Nat.Primes} (k : ℕ) {ε : S → ℤ} (hε : ε ∈ sgns S) :
    shf k ε = (∑ q ∈ Finset.univ.filter (fun q => ε q = 1), lom k q.1) -
      ∑ q ∈ Finset.univ.filter (fun q => ε q = -1), lom k q.1 := by
  classical
  unfold shf
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases mem_sgn3 (mem_sgns.1 hε q) with h | h | h <;> simp [h]

lemma log_prod_pow {S : Finset Nat.Primes} (k : ℕ) (T : Finset S) :
    Real.log ((∏ q ∈ T, ((q.1 : ℕ) ^ k : ℕ) : ℕ) : ℝ) = ∑ q ∈ T, lom k q.1 := by
  push_cast
  rw [Real.log_prod (fun q _ => pow_ne_zero _ (by exact_mod_cast q.1.2.ne_zero))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Real.log_pow, lom]

lemma nt {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) {ε : S → ℤ} (hε : ε ∈ sgns S) {m : ℕ}
    (hm : 0 < m) (h : Real.log m = shf k ε) :
    (∀ q, ε q ≠ -1) ∧ ∀ q : S, (ε q = 1 ↔ (q.1 : ℕ) ∣ m) := by
  classical
  set Pp := ∏ q ∈ Finset.univ.filter (fun q => ε q = 1), ((q.1 : ℕ) ^ k : ℕ) with hPpdef
  set Pn := ∏ q ∈ Finset.univ.filter (fun q => ε q = -1), ((q.1 : ℕ) ^ k : ℕ) with hPndef
  have hPp : 0 < Pp := Finset.prod_pos fun q _ => pow_pos q.1.2.pos _
  have hPn : 0 < Pn := Finset.prod_pos fun q _ => pow_pos q.1.2.pos _
  have heq : m * Pn = Pp := by
    have hl : Real.log ((m * Pn : ℕ) : ℝ) = Real.log (Pp : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hPn.ne'), h,
        shf_split k hε, hPndef, hPpdef, log_prod_pow, log_prod_pow]
      ring
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast Nat.mul_pos hm hPn))
      (Set.mem_Ioi.2 (by exact_mod_cast hPp)) hl
    exact_mod_cast this
  have hk0 : k ≠ 0 := by omega
  have hdvd : ∀ r : S, ((r.1 : ℕ) ∣ Pp ↔ ε r = 1) := by
    intro r
    constructor
    · intro hr
      obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff r.1.2.prime _).1 hr
      have h1 := Nat.Prime.dvd_of_dvd_pow r.1.2 hrq
      have h2 : (r.1 : ℕ) = q.1 := (Nat.prime_dvd_prime_iff_eq r.1.2 q.1.2).1 h1
      have h3 : r = q := Subtype.ext (Subtype.ext h2)
      rw [h3]
      exact (Finset.mem_filter.1 hq).2
    · intro hr
      exact (dvd_pow_self _ hk0).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩))
  have hneg : ∀ q, ε q ≠ -1 := by
    intro q hq
    have hc0 : (q.1 : ℕ) ∣ Pn := (dvd_pow_self _ hk0).trans
      (Finset.dvd_prod_of_mem (fun q : S => ((q.1 : ℕ) ^ k : ℕ))
        (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩))
    have h1 : (q.1 : ℕ) ∣ Pp := by
      rw [← heq]
      exact Dvd.dvd.mul_left hc0 m
    rw [(hdvd q).1 h1] at hq
    norm_num at hq
  have hPn1 : Pn = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    exact absurd (Finset.mem_filter.1 hq).2 (hneg q)
  rw [hPn1, mul_one] at heq
  refine ⟨hneg, fun q => ?_⟩
  rw [heq]
  exact (hdvd q).symm

lemma freq_eq_log (i : Nat.Primes × ℕ) :
    freq i = Real.log (((i.1 : ℕ) ^ (i.2 + 1) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow, freq]

def ep {S : Finset Nat.Primes} (p : S) : S → ℤ := fun q => if q = p then 1 else 0

lemma ep_mem {S : Finset Nat.Primes} (p : S) : ep p ∈ sgns S :=
  mem_sgns.2 fun q => by unfold ep; split_ifs <;> simp [sgn3]

lemma shf_ep {S : Finset Nat.Primes} (k : ℕ) (p : S) : shf k (ep p) = lom k p.1 := by
  unfold shf ep
  rw [Fintype.sum_eq_single p (fun q hq => by simp [hq])]
  simp

lemma cfs_smul_ep {S : Finset Nat.Primes} (β : Nat.Primes → ℝ) (p : S) (σ : ℤ) :
    cfs β (fun q => σ * ep p q) = cf (β p.1) σ := by
  unfold cfs
  rw [Fintype.prod_eq_single p (fun q hq => by simp [ep, hq, cf])]
  simp [ep]

lemma smul_mem_sgns {S : Finset Nat.Primes} {ε : S → ℤ} (hε : ε ∈ sgns S) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : (fun q => σ * ε q) ∈ sgns S := by
  refine mem_sgns.2 fun q => ?_
  rcases hσ with rfl | rfl <;> rcases mem_sgn3 (mem_sgns.1 hε q) with h | h | h <;>
    simp [h, sgn3]

lemma shf_smul {S : Finset Nat.Primes} (k : ℕ) (ε : S → ℤ) (σ : ℤ) :
    shf k (fun q => σ * ε q) = σ * shf k ε := by
  unfold shf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  push_cast
  ring

lemma freq_match {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) {ε : S → ℤ} (hε : ε ∈ sgns S)
    {i : Nat.Primes × ℕ} (h : freq i = shf k ε) :
    ∃ hp : i.1 ∈ S, ε = ep ⟨i.1, hp⟩ ∧ i.2 + 1 = k := by
  have hm : 0 < (i.1 : ℕ) ^ (i.2 + 1) := pow_pos i.1.2.pos _
  have h' := h
  rw [freq_eq_log] at h'
  obtain ⟨hneg, hpos⟩ := nt hk hε hm h'
  have hval : ∀ q : S, ε q = if q.1 = i.1 then 1 else 0 := by
    intro q
    have h1 := hpos q
    have h2 : (q.1 : ℕ) ∣ (i.1 : ℕ) ^ (i.2 + 1) ↔ q.1 = i.1 := by
      constructor
      · intro hd
        exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.1.2 i.1.2).1 (q.1.2.dvd_of_dvd_pow hd))
      · intro he
        rw [he]
        exact dvd_pow_self _ (Nat.succ_ne_zero _)
    rw [h2] at h1
    split_ifs with hq
    · exact h1.2 hq
    · rcases mem_sgn3 (mem_sgns.1 hε q) with h3 | h3 | h3
      · exact absurd h3 (hneg q)
      · exact h3
      · exact absurd (h1.1 h3) hq
  by_cases hp : i.1 ∈ S
  · have he : ε = ep ⟨i.1, hp⟩ := by
      funext q
      rw [hval q, ep]
      by_cases hq : q.1 = i.1
      · have hq' : q = ⟨i.1, hp⟩ := Subtype.ext hq
        simp [hq']
      · have hq' : q ≠ ⟨i.1, hp⟩ := fun h => hq (congrArg Subtype.val h)
        simp [hq, hq']
    refine ⟨hp, he, ?_⟩
    rw [he, shf_ep] at h
    unfold freq lom at h
    have hl : 0 < Real.log (i.1 : ℕ) := Real.log_pos (by exact_mod_cast i.1.2.one_lt)
    have : ((i.2 + 1 : ℕ) : ℝ) = (k : ℝ) := mul_right_cancel₀ hl.ne' h
    exact_mod_cast this
  · exfalso
    have hz : ε = 0 := by
      funext q
      rw [hval q]
      have : q.1 ≠ i.1 := fun h => hp (h ▸ q.2)
      simp [this]
    have hs : shf k ε = 0 := by rw [hz]; simp [shf]
    rw [hs] at h
    have := log_two_le_freq i
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith

lemma freq_match_smul {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) {ε : S → ℤ}
    (hε : ε ∈ sgns S) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {i : Nat.Primes × ℕ}
    (h : (σ : ℝ) * freq i = shf k ε) :
    ∃ hp : i.1 ∈ S, ε = (fun q => σ * ep ⟨i.1, hp⟩ q) ∧ i.2 + 1 = k := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2r : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
  have h1 : freq i = shf k (fun q => σ * ε q) := by
    rw [shf_smul, ← h, ← mul_assoc, hσ2r, one_mul]
  obtain ⟨hp, he, hj⟩ := freq_match hk (smul_mem_sgns hε hσ) h1
  refine ⟨hp, ?_, hj⟩
  funext q
  have := congrFun he q
  calc ε q = σ * (σ * ε q) := by rw [← mul_assoc, hσ2, one_mul]
    _ = σ * ep ⟨i.1, hp⟩ q := by rw [this]

lemma zero_match {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) {ε : S → ℤ} (hε : ε ∈ sgns S)
    (h : (0 : ℝ) = shf k ε) : ε = 0 := by
  have h' : Real.log ((1 : ℕ) : ℝ) = shf k ε := by rw [Nat.cast_one, Real.log_one]; exact h
  obtain ⟨hneg, hpos⟩ := nt hk hε one_pos h'
  funext q
  rcases mem_sgn3 (mem_sgns.1 hε q) with h3 | h3 | h3
  · exact absurd h3 (hneg q)
  · exact h3
  · exact absurd ((hpos q).1 h3) (Nat.Prime.not_dvd_one q.1.2)

lemma term_zero {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) (Y : ℝ)
    {S : Finset Nat.Primes} {k : ℕ}
    (hδ : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ / W < |Real.log m - shf k ε|)
    {ε : S → ℤ} (hε : ε ∈ sgns S) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {i : Nat.Primes × ℕ}
    (hne : (σ : ℝ) * freq i ≠ shf k ε) : hc0 W Y ((σ : ℝ) * freq i - shf k ε) = 0 := by
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : Real.log (((i.1 : ℕ) ^ (i.2 + 1) : ℕ) : ℝ) ≠ shf k (fun q => σ * ε q) := by
    rw [← freq_eq_log, shf_smul]
    intro h
    apply hne
    rw [h, ← mul_assoc, hσ2, one_mul]
  have h2 := hδ _ (smul_mem_sgns hε hσ) _ h1
  rw [← freq_eq_log, shf_smul] at h2
  apply hc0_zero hρ hW Y
  have e : (σ : ℝ) * freq i - shf k ε = σ * (freq i - σ * shf k ε) := by
    rw [mul_sub, ← mul_assoc, hσ2, one_mul]
  rw [e, abs_mul]
  have : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [this, one_mul]
  exact h2

lemma hS_at_zero {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) (Y : ℝ)
    {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) (β : Nat.Primes → ℝ)
    (hδ : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ / W < |Real.log m - shf k ε|) :
    hS W Y S k β 0 = (W : ℂ) * auto 0 := by
  unfold hS
  rw [Finset.sum_eq_single (0 : S → ℤ)]
  · simp [cfs, cf, shf, hc0_at_zero]
  · intro ε hε hne
    have h1 : Real.log ((1 : ℕ) : ℝ) ≠ shf k ε := by
      intro h
      rw [Nat.cast_one, Real.log_one] at h
      exact hne (zero_match hk hε h)
    have h2 := hδ ε hε 1 h1
    rw [hc0_zero hρ hW Y, mul_zero]
    rw [Nat.cast_one, Real.log_one, zero_sub, abs_neg] at h2
    rwa [zero_sub, abs_neg]
  · intro h
    exact absurd (mem_sgns.2 fun q => by simp [sgn3]) h

lemma hS_freq {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) (Y : ℝ)
    {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) (β : Nat.Primes → ℝ)
    (hδ : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ / W < |Real.log m - shf k ε|)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (i : Nat.Primes × ℕ) :
    hS W Y S k β ((σ : ℝ) * freq i) =
      if i.1 ∈ S ∧ i.2 + 1 = k then cf (β i.1) σ * ((W : ℂ) * auto 0) else 0 := by
  unfold hS
  split_ifs with h
  · obtain ⟨hp, hj⟩ := h
    rw [Finset.sum_eq_single (fun q => σ * ep ⟨i.1, hp⟩ q)]
    · have e : (σ : ℝ) * freq i - shf k (fun q => σ * ep ⟨i.1, hp⟩ q) = 0 := by
        rw [shf_smul, shf_ep]
        unfold freq lom
        rw [hj]
        ring
      rw [e, hc0_at_zero, cfs_smul_ep]
    · intro ε hε hne
      rw [term_zero hρ hW Y hδ hε hσ, mul_zero]
      intro heq
      obtain ⟨hp', he, -⟩ := freq_match_smul hk hε hσ heq
      exact hne he
    · intro hn
      exact absurd (smul_mem_sgns (ep_mem _) hσ) hn
  · refine Finset.sum_eq_zero fun ε hε => ?_
    rw [term_zero hρ hW Y hδ hε hσ, mul_zero]
    intro heq
    obtain ⟨hp', -, hj⟩ := freq_match_smul hk hε hσ heq
    exact h ⟨hp', hj⟩

lemma cf_pair (c : ℂ) (β : ℝ) :
    c * cf β 1 + conj c * cf β (-1) = (((c * cexp (β * I)).re : ℝ) : ℂ) := by
  have e1 : cf β 1 = cexp (β * I) / 2 := by simp [cf]
  have e2 : cf β (-1) = cexp (-(β * I)) / 2 := by
    simp only [cf]
    norm_num
  have h : conj (c * cexp (β * I)) = conj c * cexp (-(β * I)) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h2 : c * cexp (β * I) + conj c * cexp (-(β * I)) = 2 * (((c * cexp (β * I)).re : ℝ) : ℂ) := by
    rw [← h, Complex.add_conj]
    push_cast
    ring
  rw [e1, e2]
  linear_combination h2 / 2

lemma prime_hS {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W) (Y : ℝ)
    {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) (β : Nat.Primes → ℝ)
    (hδ : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ / W < |Real.log m - shf k ε|)
    (b : ℕ → ℕ → ℂ) :
    ∑' i, cexp (-(freq i / 2 : ℂ)) * (coef b i * hS W Y S k β (freq i) +
      conj (coef b i) * hS W Y S k β (-freq i)) =
    ((W : ℂ) * auto 0) * ∑ p ∈ S, ((Real.exp (-(freq (p, k - 1) / 2)) *
      (coef b (p, k - 1) * cexp (β p * I)).re : ℝ) : ℂ) := by
  classical
  have hp1 : ∀ i : Nat.Primes × ℕ, hS W Y S k β (freq i) =
      if i.1 ∈ S ∧ i.2 + 1 = k then cf (β i.1) 1 * ((W : ℂ) * auto 0) else 0 := by
    intro i
    have := hS_freq hρ hW Y hk β hδ (σ := 1) (Or.inl rfl) i
    simpa using this
  have hm1 : ∀ i : Nat.Primes × ℕ, hS W Y S k β (-freq i) =
      if i.1 ∈ S ∧ i.2 + 1 = k then cf (β i.1) (-1) * ((W : ℂ) * auto 0) else 0 := by
    intro i
    have := hS_freq hρ hW Y hk β hδ (σ := -1) (Or.inr rfl) i
    simpa using this
  simp_rw [hp1, hm1]
  set T := S.image fun p => (p, k - 1) with hT
  rw [tsum_eq_sum (s := T)]
  · rw [Finset.sum_image (fun p _ q _ h => (Prod.ext_iff.1 h).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hk' : k - 1 + 1 = k := by omega
    simp only [hp, hk', and_self, ite_true]
    rw [show coef b (p, k - 1) * (cf (β p) 1 * ((W : ℂ) * auto 0)) +
        conj (coef b (p, k - 1)) * (cf (β p) (-1) * ((W : ℂ) * auto 0)) =
        (coef b (p, k - 1) * cf (β p) 1 + conj (coef b (p, k - 1)) * cf (β p) (-1)) *
          ((W : ℂ) * auto 0) by ring, cf_pair]
    push_cast
    ring
  · intro i hi
    have : ¬ (i.1 ∈ S ∧ i.2 + 1 = k) := by
      rintro ⟨h1, h2⟩
      apply hi
      rw [hT, Finset.mem_image]
      exact ⟨i.1, h1, Prod.ext rfl (by simp; omega)⟩
    simp [this]

lemma integral_hS_line {ρ : ℝ} (hρ : ∀ ξ : ℝ, ρ < |ξ| → auto ξ = 0) {W : ℝ} (hW : 0 < W)
    (Y : ℝ) {S : Finset Nat.Primes} {k : ℕ} (hk : 1 ≤ k) (β : Nat.Primes → ℝ)
    (hδ : ∀ ε ∈ sgns S, ∀ m : ℕ, Real.log m ≠ shf k ε → ρ / W < |Real.log m - shf k ε|) :
    ∫ t : ℝ, lap (hS W Y S k β) ((1 / 2 : ℝ) + t * I) = ((W * ∫ u, qline u : ℝ) : ℂ) := by
  have h := (hS_bump hW Y S k β).line_fourier (1 / 2) 0
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, one_mul] at h
  rw [h, hS_at_zero hρ hW Y hk β hδ, auto_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

lemma norm_fac_le (β L : ℝ) (hL : 0 ≤ L) {s : ℂ} (hsr : |s.re - 1 / 2| ≤ 1 / 2) :
    ‖fac β L s‖ ≤ 1 + Real.exp (L / 2) := by
  rw [fac_eq]
  have hr := abs_le.1 hsr
  have h1 : ‖cexp ((s - 1 / 2) * L)‖ ≤ Real.exp (L / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : ((s - 1 / 2) * (L : ℂ)).re = (s.re - 1 / 2) * L := by simp [Complex.mul_re]
    rw [this]
    nlinarith
  have h2 : ‖cexp (-((s - 1 / 2) * L))‖ ≤ Real.exp (L / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-((s - 1 / 2) * (L : ℂ))).re = -((s.re - 1 / 2) * L) := by simp [Complex.mul_re]
    rw [this]
    nlinarith
  have h3 : ‖cexp (β * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I β
  have h4 : ‖cexp (-(β * I))‖ = 1 := by
    rw [← neg_mul, ← ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have h5 : ‖(cexp (β * I) * cexp ((s - 1 / 2) * L) + cexp (-(β * I)) *
      cexp (-((s - 1 / 2) * L))) / 2‖ ≤ Real.exp (L / 2) := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, h3, h4, one_mul, one_mul]
    linarith
  calc _ ≤ ‖(1 : ℂ)‖ + _ := norm_add_le _ _
    _ ≤ 1 + Real.exp (L / 2) := by rw [norm_one]; linarith

lemma norm_lap_hS_le {C₄ : ℝ}
    (hC₄ : ∀ z : ℂ, |z.re - 1 / 2| ≤ 1 / 2 → ‖lap auto z‖ * (1 + ‖z‖) ^ 4 ≤ C₄)
    {W : ℝ} (hW : 1 ≤ W) (Y : ℝ) (S : Finset Nat.Primes) (k : ℕ) (β : Nat.Primes → ℝ)
    {s : ℂ} (hsr : |s.re - 1 / 2| ≤ 1 / 2) :
    ‖lap (hS W Y S k β) s‖ ≤ C₄ * ∏ p : S, (1 + Real.exp (lom k p.1 / 2)) := by
  have hW0 : 0 < W := by linarith
  rw [lap_hS hW0, lap_h0 hW0, norm_mul, norm_prod]
  set z : ℂ := 1 / 2 + (s - Y * I - 1 / 2) / W with hz
  have hzre : z.re - 1 / 2 = (s.re - 1 / 2) / W := by
    simp only [hz, Complex.add_re, Complex.div_ofReal_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  have hzr : |z.re - 1 / 2| ≤ 1 / 2 := by
    rw [hzre, abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
    nlinarith [abs_nonneg (s.re - 1 / 2)]
  have ha : ‖lap auto z‖ ≤ C₄ := by
    have := hC₄ z hzr
    have h1 : 1 ≤ (1 + ‖z‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg z])
    nlinarith [norm_nonneg (lap auto z)]
  apply mul_le_mul ha (Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
    (fun p _ => norm_fac_le _ _ (lom_nonneg k p.1) hsr)) (Finset.prod_nonneg fun p _ => norm_nonneg _)
  exact (norm_nonneg _).trans ha

lemma hS_line_bound (W Y : ℝ) (S : Finset Nat.Primes) (k : ℕ)
    (β : Nat.Primes → ℝ) (t : ℝ) :
    0 ≤ qline ((t - Y) / W) * ∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1)) ∧
      qline ((t - Y) / W) * ∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1)) ≤
        2 ^ S.card * qline ((t - Y) / W) := by
  have hc0 : ∀ p : S, 0 ≤ 1 + Real.cos (t * lom k p.1 + β p.1) := fun p => by
    linarith [Real.neg_one_le_cos (t * lom k p.1 + β p.1)]
  have hq := qline_nonneg ((t - Y) / W)
  refine ⟨mul_nonneg hq (Finset.prod_nonneg fun p _ => hc0 p), ?_⟩
  have hP : ∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1)) ≤ 2 ^ S.card := by
    calc ∏ p : S, (1 + Real.cos (t * lom k p.1 + β p.1)) ≤ ∏ _p : S, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun p _ => hc0 p)
            (fun p _ => by linarith [Real.cos_le_one (t * lom k p.1 + β p.1)])
      _ = 2 ^ S.card := by simp
  nlinarith

end Selberg.Explicit
