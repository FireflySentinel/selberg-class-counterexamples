module

public import New.ModP.DigitProfile.Basic

@[expose] public section

open MeasureTheory Set NNReal
open scoped Finset

noncomputable section

namespace ModP.DigitProfile

section Defs

variable (a : DigitProfile)

def window (j : ℕ) (lo hi : ℝ) : DigitProfile :=
  onLowDigits j (.indicator 1 (Ioc lo hi))

def IsSupportedIn (θ : DigitProfile) : Prop := ∀ ⦃i μ⦄, a i μ ≠ 0 → θ i μ = 1

inductive IsCompactlySupported {κ : Type*} (a : κ → DigitProfile) : Prop
  | mk {n lo hi} (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn (window n lo hi))

def ofCount (f : ℝ → ℕ) (hf : Measurable f) : DigitProfile :=
  ⟨fun i => .indicator 1 {μ | i < f μ},
    fun _ _ h μ => indicator_le_indicator_of_subset (fun _ hμ => h.trans_lt hμ)
      (fun _ => zero_le) μ⟩

end Defs

variable {a b θ θ' : DigitProfile} {m n j : ℕ} {lo hi lo' hi' : ℝ}

theorem window_apply (j i : ℕ) (lo hi μ : ℝ) :
    window j lo hi i μ = if i < j ∧ μ ∈ Ioc lo hi then 1 else 0 := by
  by_cases hij : i < j <;> simp [window, hij, Set.indicator_apply]

theorem isSupportedIn_window_iff :
    a.IsSupportedIn (window n lo hi) ↔ ∀ ⦃i μ⦄, a i μ ≠ 0 → i < n ∧ μ ∈ Ioc lo hi := by
  simp [IsSupportedIn, window_apply, -mem_Ioc]

alias ⟨IsSupportedIn.mem_box, _⟩ := isSupportedIn_window_iff

theorem IsSupportedIn.trans (h : a.IsSupportedIn θ) (h' : θ.IsSupportedIn θ') :
    a.IsSupportedIn θ' :=
  fun _ _ ne => h' ((h ne).trans_ne one_ne_zero)

theorem IsSupportedIn.le_smul {s : ℝ≥0} (h : a.IsSupportedIn θ) (le : a ≤ s • 1) : a ≤ s • θ :=
  le_of_forall_ne_zero fun j μ ne => by simpa [h ne] using le j μ

theorem IsSupportedIn.le_one (h : θ.IsSupportedIn θ) : θ ≤ 1 :=
  le_of_forall_ne_zero fun _ _ ne => (h ne).le

theorem IsSupportedIn.exists_interlaced (h : a.IsSupportedIn (window (n + 1) lo hi)) :
    ∃ c, Interlaced a c ∧ c.IsSupportedIn (window n lo hi) := by
  let c : DigitProfile := ⟨fun i => a (i + 1), fun _ _ le => a.antitone (Nat.succ_le_succ le)⟩
  refine ⟨c, ⟨fun i => a.antitone i.le_succ, fun _ _ => le_rfl⟩, ?_⟩
  exact isSupportedIn_window_iff.2 fun _ _ ne => (h.mem_box ne).imp_left Nat.lt_of_succ_lt_succ

theorem IsSupportedIn.apply_eq_zero_of_le (h : a.IsSupportedIn (window n lo hi)) {i : ℕ}
    (le : n ≤ i) (μ : ℝ) : a i μ = 0 :=
  by_contra fun ne => (h.mem_box ne).1.not_ge le

theorem IsSupportedIn.mono (h : a.IsSupportedIn (window m lo hi)) (hn : m ≤ n) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') :
    a.IsSupportedIn (window n lo' hi') :=
  isSupportedIn_window_iff.2 fun _ _ ne =>
    (h.mem_box ne).imp (·.trans_le hn) (Ioc_subset_Ioc hlo hhi ·)

theorem IsSupportedIn.of_le (h : b.IsSupportedIn θ) (le : a ≤ b) : a.IsSupportedIn θ :=
  fun i μ ne => h (ne_bot_of_le_ne_bot ne (le i μ))

theorem IsSupportedIn.add (ha : a.IsSupportedIn θ) (hb : b.IsSupportedIn θ) :
    (a + b).IsSupportedIn θ :=
  fun _ _ ne => (not_and_or.1 (add_eq_zero.not.1 ne)).elim (ha ·) (hb ·)

theorem IsSupportedIn.smul (ha : a.IsSupportedIn θ) (t : ℝ≥0) : (t • a).IsSupportedIn θ :=
  fun _ _ ne => ha (right_ne_zero_of_mul ne)

namespace IsCompactlySupported

variable {κ κ' : Type*} {a b : κ → DigitProfile}

theorem of_forall [Finite κ] (h : ∀ k, ∃ n, ∃ lo > 0, ∃ hi, (a k).IsSupportedIn (window n lo hi)) :
    IsCompactlySupported a := by
  choose n lo pos hi inside using h
  obtain ⟨N, n_le⟩ := Finite.exists_le n
  obtain ⟨H, hi_le⟩ := Finite.exists_le hi
  obtain ⟨L, L_pos, lt_lo⟩ := Pi.exists_forall_pos_add_lt pos
  exact ⟨L_pos, fun k => (inside k).mono (n_le k) (by simpa using (lt_lo k).le) (hi_le k)⟩

variable (ha : IsCompactlySupported a)
include ha

theorem of_le (le : b ≤ a) : IsCompactlySupported b :=
  let ⟨pos, inside⟩ := ha
  ⟨pos, fun k => (inside k).of_le (le k)⟩

theorem smul (t : ℝ≥0) : IsCompactlySupported (t • a) :=
  let ⟨pos, inside⟩ := ha
  ⟨pos, fun k => (inside k).smul t⟩

theorem comp (e : κ' → κ) : IsCompactlySupported (a ∘ e) :=
  let ⟨pos, inside⟩ := ha
  ⟨pos, fun k => inside (e k)⟩

theorem sumElim [Finite κ] [Finite κ'] {c : κ' → DigitProfile} (hc : IsCompactlySupported c) :
    IsCompactlySupported (Sum.elim a c) :=
  let ⟨pos, left⟩ := ha
  let ⟨pos', right⟩ := hc
  of_forall (Sum.rec (⟨_, _, pos, _, left ·⟩) (⟨_, _, pos', _, right ·⟩))

end IsCompactlySupported

theorem window_mono (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    window n lo hi ≤ window n lo' hi' := le_def.2 fun j μ => by
  simp only [window_apply]
  grind [zero_le]

theorem window_add_window {t hi' : ℝ} (below : t ≤ lo) (le : lo ≤ hi) (above : hi ≤ hi') :
    window n t hi' + window n lo hi = window n t hi + window n lo hi' := by
  ext i μ : 2
  simp [window_apply]
  grind

theorem window_eq_add_inf {t hi' : ℝ} (below : t ≤ lo) (above : hi ≤ hi') :
    window n t hi' = (window n t hi' + window n lo hi) ⊓ (1 : ℝ≥0) • 1 := by
  ext i μ : 2
  by_cases small : i < n ∧ μ ∈ Ioc lo hi
  · simp [window_apply, small, Ioc_subset_Ioc below above small.2, -mem_Ioc]
  · simp [window_apply, small, ite_le_one, -mem_Ioc]

theorem isSupportedIn_window (j : ℕ) (lo hi : ℝ) :
    (window j lo hi).IsSupportedIn (window j lo hi) := by
  grind [IsSupportedIn, window_apply]

theorem window_le_one (j : ℕ) (lo hi : ℝ) : window j lo hi ≤ 1 :=
  (isSupportedIn_window j lo hi).le_one

theorem isSupportedIn_smul_window (le : j ≤ n) (γ : Profile) :
    (γ • window j lo hi).IsSupportedIn (window n lo hi) :=
  fun _ _ ne => (isSupportedIn_window j lo hi).mono le le_rfl le_rfl (right_ne_zero_of_mul ne)

theorem ofCount_apply {f : ℝ → ℕ} (hf : Measurable f) (i : ℕ) (μ : ℝ) :
    ofCount f hf i μ = if i < f μ then 1 else 0 :=
  Set.indicator_apply {μ | i < f μ} 1 μ

theorem ofCount_ne_zero {f : ℝ → ℕ} {hf i μ} : ofCount f hf i μ ≠ 0 ↔ i < f μ := by
  simp [ofCount_apply]

theorem isSupportedIn_ofCount_self {f : ℝ → ℕ} {hf} :
    (ofCount f hf).IsSupportedIn (ofCount f hf) := by
  grind [IsSupportedIn, ofCount_apply]

theorem interlaced_ofCount {f g : ℝ → ℕ} {hf hg} (near : ∀ μ, g μ ∈ Icc (f μ) (f μ + 1)) :
    Interlaced (ofCount g hg) (ofCount f hf) := by
  refine ⟨le_def.2 fun i μ => ?_, fun i μ => ?_⟩ <;>
    grind [ofCount_apply, near μ, zero_le]

theorem isSupportedIn_ofCount {f : ℝ → ℕ} (hf : Measurable f) (le : ∀ μ, f μ ≤ n)
    (subset : f.support ⊆ Ioc lo hi) : (ofCount f hf).IsSupportedIn (window n lo hi) :=
  isSupportedIn_window_iff.2 fun _ μ ne =>
    have lt := ofCount_ne_zero.1 ne
    ⟨lt.trans_le (le μ), subset lt.ne_zero⟩

theorem IsSupportedIn.count_le {f : ℝ → ℕ} {hf}
    (h : (ofCount f hf).IsSupportedIn (window n lo hi)) (μ) :
    f μ ≤ n :=
  le_of_not_gt fun lt => (h.mem_box (ofCount_ne_zero.2 lt)).1.false

theorem IsSupportedIn.support_subset {f : ℝ → ℕ} {hf}
    (h : (ofCount f hf).IsSupportedIn (window n lo hi)) :
    f.support ⊆ Ioc lo hi :=
  fun _ ne => (h.mem_box (ofCount_ne_zero.2 (Nat.pos_of_ne_zero ne))).2

theorem window_eq_ofCount : window j lo hi = ofCount (j • (Ioc lo hi).indicator 1)
    ((measurable_one.indicator measurableSet_Ioc).const_smul j) := by
  ext i μ : 2
  by_cases mem : μ ∈ Ioc lo hi <;> simp [window_apply, ofCount_apply, mem, -mem_Ioc]

end ModP.DigitProfile

namespace FiltrationCone

open ModP DigitProfile

variable {κ : Type} {a b : κ → DigitProfile} {n : ℕ}

theorem isSupportedIn_zero {θ} (k) : ((0 : κ → DigitProfile) k).IsSupportedIn θ :=
  fun _ _ ne => absurd rfl ne

theorem isSupportedIn_sum {ι θ} {I : Finset ι} {p : ι → κ → DigitProfile}
    (inside : ∀ i ∈ I, ∀ k, (p i k).IsSupportedIn θ) (k) : ((∑ i ∈ I, p i) k).IsSupportedIn θ :=
  Finset.sum_apply k I p ▸
    Finset.sum_induction _ (IsSupportedIn · θ) (fun _ _ => .add) nofun (inside · · k)

theorem exists_le_smul_of_isSupportedIn [Fintype κ] {θ} (inside : ∀ k, (a k).IsSupportedIn θ) :
    ∃ s : ℝ≥0, a ≤ s • fun _ => θ :=
  (exists_le_smul_one a).imp fun _ le k => (inside k).le_smul (le k)

theorem exists_smul_le [Fintype κ] (compact : IsCompactlySupported a) :
    ∃ r > (0 : ℝ≥0), ∀ k j, ∀ μ > (0 : ℝ), ((r • a) k j μ : ℝ) ≤ μ := by
  obtain @⟨n, l, l', pos, inside⟩ := compact
  obtain ⟨M, le⟩ := exists_le_smul_one a
  obtain ⟨r, r_pos, lt⟩ := exists_pos_mul_lt pos M
  lift r to ℝ≥0 using r_pos.le
  refine ⟨r, r_pos, fun k j μ pos => ?_⟩
  obtain zero | ne := eq_or_ne (a k j μ) 0
  · simp [zero, pos.le]
  calc (r * a k j μ : ℝ) ≤ r * M := by grw [show (a k j μ : ℝ) ≤ M by simpa using le k j μ]
    _ ≤ l := by grw [mul_comm, lt]
    _ ≤ μ := ((inside k).mem_box ne).2.1.le

inductive IsPeriodSum (p : ℕ) : ℕ → DigitProfile → Prop
  | mk {ι : Type} (s : Finset ι) {t : ι → ℝ} (prime : p.Prime) (pos : ∀ i, 0 < t i) :
      IsPeriodSum p #s (ofCount (∑ i ∈ s, (Ioc (t i) (p * t i)).indicator 1) (by measurability))

variable {p r : ℕ} {θ : DigitProfile}

theorem isPeriodSum_window (hp : p.Prime) {lo : ℝ} (pos : 0 < lo) (n w) :
    IsPeriodSum p (n * w) (window n lo (p ^ w * lo)) := by
  let t (j : ℕ) := p ^ j * lo
  let period (j) := Ioc (t j) (p * t j)
  have mono : Monotone t := (pow_right_mono₀ (mod_cast hp.one_le)).mul_const pos.le
  have union : ⋃ j ∈ Finset.range w, period j = Ioc lo (t w) := by
    simpa [period, t, pow_succ', mul_assoc] using mono.biUnion_Ico_Ioc_map_succ 0 w
  have disjoint : Pairwise (Function.onFun Disjoint period) := by
    simpa [period, t, pow_succ', mul_assoc] using mono.pairwise_disjoint_on_Ioc_succ
  have tiles : ∑ j ∈ .range w, (period j).indicator (1 : ℝ → ℕ) = (Ioc lo (t w)).indicator 1 := by
    rw [← union, Finset.indicator_biUnion _ _ (disjoint.set_pairwise _), Finset.sum_fn]
  simpa [window_eq_ofCount, tiles, Finset.sum_product, period] using
    IsPeriodSum.mk (.range n ×ˢ .range w) (t := (t ·.2)) hp fun _ => by positivity [hp.pos]

theorem isPeriodSum_period (hp : p.Prime) {t : ℝ} (pos : 0 < t) (n) :
    IsPeriodSum p n (window n t (p * t)) := by
  simpa using isPeriodSum_window hp pos n 1

namespace IsPeriodSum

variable (h : IsPeriodSum p r θ)
include h

theorem prime : p.Prime := h.rec fun _ _ prime _ => prime

theorem eq_one : θ.IsSupportedIn θ := by
  cases h
  exact isSupportedIn_ofCount_self

theorem le_one : θ ≤ 1 := h.eq_one.le_one

theorem exists_isSupportedIn : ∃ lo > 0, ∃ hi, θ.IsSupportedIn (window r lo hi) := by
  obtain @⟨_, s, t, -, pos⟩ := h
  let lo := s.fold min 1 t
  let hi := s.fold max 0 (p * t ·)
  have bounds : ∀ i ∈ s, lo ≤ t i ∧ p * t i ≤ hi := by
    grind [Finset.fold_min_le, Finset.le_fold_max]
  refine ⟨lo, by simp [lo, Finset.lt_fold_min, pos], hi, isSupportedIn_ofCount _ ?_ fun μ ne => ?_⟩
  ·
    simp [indicator_apply, Finset.card_filter_le]
  ·
    obtain ⟨i, mem, inside⟩ : ∃ i ∈ s, μ ∈ Ioc (t i) (p * t i) := by simpa using ne
    grind

theorem isCompactlySupported_of_isSupportedIn (ha : ∀ k, (a k).IsSupportedIn θ) :
    IsCompactlySupported a :=
  let ⟨_, pos, _, inside⟩ := h.exists_isSupportedIn
  ⟨pos, fun k => (ha k).trans inside⟩

theorem isSupportedIn_of_le {s : ℝ≥0} (le : a ≤ s • fun _ => θ) (k) : (a k).IsSupportedIn θ :=
  (h.eq_one.smul s).of_le (le k)

end IsPeriodSum

theorem isCompactlySupported_of_isPeriodSum [Finite κ] {e : κ → ℕ}
    (h : ∀ k, IsPeriodSum p (e k) (a k)) : IsCompactlySupported a :=
  .of_forall fun k => ⟨_, (h k).exists_isSupportedIn⟩

end FiltrationCone
