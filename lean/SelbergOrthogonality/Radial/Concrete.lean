module

public import SelbergDefinitions.Radial.Concrete
public import SelbergOrthogonality.Radial.Prime
public import SelbergOrthogonality.Radial.Grid

@[expose] public section

noncomputable section
open Real Set
namespace Selberg.Radial
open Selberg.Interpolation

theorem cMM_spec {k : ℕ} {d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    0 < cMM k d ∧ ∀ {Q a b a' Y : ℝ} {m : ℕ}, 0 < Q → 0 ≤ a → a ≤ a' → 0 < Y →
      a' + Y ≤ b → 1 ≤ m → (∀ r < k, m ≤ (Jset k a' Y r).card) →
      (∀ x y : ℝ, a' ≤ x → x ≤ y → y ≤ a' + Y → Y / (3 * k) ≤ y - x →
        1 / (6 * k * d) * (rad d Q b - rad d Q a) ≤ rad d Q y - rad d Q x) →
      (pcell k a b a' Y).Good d Q k (m * cMM k d) := by
  have h : 0 < k ∧ 0 < 1 / (6 * k * d) := ⟨hk, by positivity⟩
  have hs := Classical.epsilon_spec (pcell_good k h.1 h.2)
  unfold cMM
  exact ⟨hs.1, fun hQ ha haa hY hb hm hcard hsep => hs.2 hd hQ ha haa hY hb hm hcard hsep⟩

variable {D : Levels} {Ps : ℝ}

theorem scale_pos (hPs : 1 ≤ Ps) (m : ℕ) : 1 ≤ Ps * 2 ^ m :=
  one_le_mul_of_one_le_of_one_le hPs (one_le_pow₀ one_le_two)

theorem retained_lt {P : ℝ} {i j : ℕ} (h : D.Retained P i j) : j < D.count P i := by
  obtain ⟨-, hr, -⟩ := h
  cases i with
  | zero => exact hr
  | succ i => exact hr.1

theorem rpiece_sub {P : ℝ} (hP : 0 < P) {i j : ℕ} (h : D.Retained P i j) :
    rpiece D P i j ⊆ Ioc P (2 * P) := fun _ hx =>
  ⟨lt_of_le_of_lt (D.left_ge hP i j) hx.1, hx.2.trans (D.right_le hP (retained_lt h))⟩

theorem dyadic_unique {x : ℝ} (hPs : 0 < Ps) {m m' : ℕ} (h : x ∈ Ioc (Ps * 2 ^ m) (2 * (Ps * 2 ^ m)))
    (h' : x ∈ Ioc (Ps * 2 ^ m') (2 * (Ps * 2 ^ m'))) : m = m' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : Ps * 2 ^ (m+1) ≤ Ps * 2 ^ m' :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hl) hPs.le
    rw [pow_succ] at this
    linarith [h.2, h'.1]
  · have : Ps * 2 ^ (m'+1) ≤ Ps * 2 ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hl) hPs.le
    rw [pow_succ] at this
    linarith [h'.2, h.1]

theorem dyadic_exists {x : ℝ} (hPs : 0 < Ps) (hx : Ps < x) :
    ∃ m : ℕ, x ∈ Ioc (Ps * 2 ^ m) (2 * (Ps * 2 ^ m)) := by
  classical
  have hex : ∃ m : ℕ, x ≤ Ps * 2 ^ (m+1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / Ps) one_lt_two
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hPs] at hn
    have : (2:ℝ) ^ n ≤ 2 ^ (n+1) := pow_le_pow_right₀ one_le_two (Nat.le_succ n)
    nlinarith
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simpa using hx
    · have := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at this
      have e : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
      rw [e] at this
      exact this
  · have := Nat.find_spec hex
    rw [pow_succ] at this
    linarith

variable {d Q : ℝ}

theorem gcell_good (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < D.k) (hPs : 2 ≤ Ps)
    (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps) (o : Idx D Ps) :
    (gcell D Ps o.1).Good d Q D.k (gm D Ps o.1 * cMM D.k d) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨o, ho⟩ := o
  match o, ho with
  | none, _ =>
    have hl : 0 < Real.log Ps := Real.log_pos (by linarith)
    refine (cMM_spec (d := d) hk hd0).2 hQ le_rfl (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := D.c_pos; positivity)).ne'
    · exact fun r hr => Nat.ceil_le.mpr (hinit r hr)
    · exact sep_init hd hQ hk (by linarith)
  | some (m, i, j), ho =>
    have hP := scale_pos (by linarith : (1:ℝ) ≤ Ps) m
    have hP0 : 0 < Ps * 2 ^ m := by linarith
    have hl : 0 < Real.log (Ps * 2 ^ m) := Real.log_pos (by
      have : Ps ≤ Ps * 2 ^ m := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
      linarith)
    have hlen := D.len_pos hP0 i
    have hleft := D.left_ge hP0 i j
    have hadm := Levels.admissible_of_reached hP (hlev m) i j ho.2.1
    have hlenP : D.len (Ps * 2 ^ m) i ≤ D.left (Ps * 2 ^ m) i j := by
      refine le_trans ?_ hleft
      unfold Levels.len
      exact div_le_self hP0.le (one_le_pow₀ one_le_two)
    refine (cMM_spec (d := d) hk hd0).2 hQ (by linarith) le_rfl hlen le_rfl ?_ ?_ ?_
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := D.c_pos; positivity)).ne'
    · exact fun r hr => Nat.ceil_le.mpr (hadm r hr)
    · exact sep_ord hd hQ hk (by linarith) hlen hlenP

theorem gcell_disj (hPs : 2 ≤ Ps) :
    Pairwise fun o o' : Idx D Ps => Disjoint (Ioc (gcell D Ps o.1).a (gcell D Ps o.1).b)
      (Ioc (gcell D Ps o'.1).a (gcell D Ps o'.1).b) := by
  have hPs0 : 0 < Ps := by linarith
  rintro ⟨o, ho⟩ ⟨o', ho'⟩ hne
  rw [Set.disjoint_left]
  intro x hx hx'
  match o, ho, o', ho', hne, hx, hx' with
  | none, _, none, _, hne, _, _ => exact hne rfl
  | none, _, some (m, i, j), ho', _, hx, hx' =>
    have h := rpiece_sub (by have := scale_pos (by linarith : (1:ℝ) ≤ Ps) m; linarith) ho' hx'
    have : Ps ≤ Ps * 2 ^ m := le_mul_of_one_le_right hPs0.le (one_le_pow₀ one_le_two)
    exact absurd hx.2 (by simp only [gcell, pcell]; linarith [h.1])
  | some (m, i, j), ho, none, _, _, hx, hx' =>
    have h := rpiece_sub (by have := scale_pos (by linarith : (1:ℝ) ≤ Ps) m; linarith) ho hx
    have : Ps ≤ Ps * 2 ^ m := le_mul_of_one_le_right hPs0.le (one_le_pow₀ one_le_two)
    exact absurd hx'.2 (by simp only [gcell, pcell]; linarith [h.1])
  | some (m, i, j), ho, some (m', i', j'), ho', hne, hx, hx' =>
    have hP := scale_pos (by linarith : (1:ℝ) ≤ Ps) m
    have hP' := scale_pos (by linarith : (1:ℝ) ≤ Ps) m'
    have h := rpiece_sub (by linarith) ho hx
    have h' := rpiece_sub (by linarith) ho' hx'
    have hm := dyadic_unique hPs0 h h'
    subst hm
    obtain ⟨_, _, hu⟩ := exists_unique_rretained (D := D) hP h
    have e1 := hu (i, j) ⟨ho, hx⟩
    have e2 := hu (i', j') ⟨ho', hx'⟩
    have : (i, j) = (i', j') := e1.trans e2.symm
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact hne rfl

theorem gcell_cover (hPs : 2 ≤ Ps) (x : ℝ) (hx : 0 < x) :
    ∃ o : Idx D Ps, x ∈ Ioc (gcell D Ps o.1).a (gcell D Ps o.1).b := by
  have hPs0 : 0 < Ps := by linarith
  by_cases h : x ≤ Ps
  · exact ⟨⟨none, trivial⟩, hx, h⟩
  · push Not at h
    obtain ⟨m, hm⟩ := dyadic_exists hPs0 h
    obtain ⟨⟨i, j⟩, ⟨hr, hmem⟩, -⟩ :=
      exists_unique_rretained (D := D) (scale_pos (by linarith : (1:ℝ) ≤ Ps) m) hm
    exact ⟨⟨some (m, i, j), hr⟩, hmem⟩

def gscheme (D : Levels) (Ps : ℝ) (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < D.k) (hPs : 2 ≤ Ps)
    (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps) : Scheme d Q D.k (Idx D Ps) where
  cell o := gcell D Ps o.1
  lam o := gm D Ps o.1 * cMM D.k d
  good o := gcell_good hd hQ hk hPs hinit hlev o
  disj := gcell_disj hPs
  cover := gcell_cover hPs

end Selberg.Radial
