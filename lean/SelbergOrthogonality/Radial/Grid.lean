module

public import SelbergDefinitions.Radial.Grid
public import SelbergOrthogonality.Interpolation.Pieces

@[expose] public section

noncomputable section
open Real Set
namespace Selberg.Radial
open Selberg.Interpolation

def ridx (D : Levels) (P : ℝ) (i : ℕ) (x : ℝ) : ℕ := ⌈(x - P) / D.len P i⌉₊ - 1

variable {D : Levels} {P : ℝ}

theorem mem_rpiece_iff (hP : 0 < P) {x : ℝ} (hx : P < x) (i j : ℕ) :
    x ∈ rpiece D P i j ↔ ridx D P i x = j := by
  have hl := D.len_pos hP i
  have hy : 0 < (x - P) / D.len P i := div_pos (by linarith) hl
  unfold rpiece ridx Levels.left
  have hc : ⌈(x - P) / D.len P i⌉₊ ≠ 0 := (Nat.ceil_pos.mpr hy).ne'
  rw [mem_Ioc, show ⌈(x - P) / D.len P i⌉₊ - 1 = j ↔ ⌈(x - P) / D.len P i⌉₊ = j + 1 by omega,
    Nat.ceil_eq_iff (Nat.succ_ne_zero j), Nat.succ_sub_one, lt_div_iff₀ hl, div_le_iff₀ hl]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

theorem ridx_lt_count (hP : 0 < P) {x : ℝ} (_hx0 : P < x) (hx : x ≤ 2 * P) (i : ℕ) :
    ridx D P i x < D.count P i := by
  have hl := D.len_pos hP i
  have hc := D.count_mul_len (P := P) i
  have hcount : 0 < D.count P i := by unfold Levels.count; positivity
  have h1 : (x - P) / D.len P i ≤ D.count P i := by
    rw [div_le_iff₀ hl]; linarith
  have h2 : ⌈(x - P) / D.len P i⌉₊ ≤ D.count P i := Nat.ceil_le.mpr h1
  unfold ridx
  omega

theorem ceil_mul_div {g : ℕ} (hg : 0 < g) {y : ℝ} (hy : 0 < y) :
    (⌈(g:ℝ) * y⌉₊ - 1) / g = ⌈y⌉₊ - 1 := by
  obtain ⟨n, hn⟩ : ∃ n, ⌈y⌉₊ = n + 1 := ⟨⌈y⌉₊ - 1, by have := Nat.ceil_pos.mpr hy; omega⟩
  have h1 : (n : ℝ) < y := by
    have := Nat.ceil_lt_add_one hy.le
    rw [hn] at this
    push_cast at this
    by_contra h
    push Not at h
    have : ⌈y⌉₊ ≤ n := Nat.ceil_le.mpr h
    omega
  have h2 : y ≤ (n:ℝ) + 1 := by
    have := Nat.le_ceil y
    rw [hn] at this
    push_cast at this
    exact this
  have hm1 : g * n < ⌈(g:ℝ) * y⌉₊ := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    calc (g:ℝ) * n < g * y := mul_lt_mul_of_pos_left h1 (by exact_mod_cast hg)
      _ ≤ ⌈(g:ℝ) * y⌉₊ := Nat.le_ceil _
  have hm2 : ⌈(g:ℝ) * y⌉₊ ≤ g * n + g := by
    rw [Nat.ceil_le]
    push_cast
    nlinarith [(Nat.cast_pos.mpr hg : (0:ℝ) < g)]
  rw [hn, Nat.add_sub_cancel]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [show n * g = g * n by ring]; omega
  · rw [show (n + 1) * g = g * n + g by ring]; omega

theorem ridx_succ_div (hP : 1 ≤ P) (i : ℕ) {x : ℝ} (hx : P < x) :
    ridx D P (i+1) x / 2 ^ D.gap P i = ridx D P i x := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hl' := D.len_pos hP0 i
  have hy : 0 < (x - P) / D.len P i := div_pos (by linarith) hl'
  have hy' : (x - P) / D.len P (i+1) = ((2 ^ D.gap P i : ℕ) : ℝ) * ((x - P) / D.len P i) := by
    rw [D.len_eq_mul hP i]
    push_cast
    field_simp
  unfold ridx
  rw [hy']
  exact ceil_mul_div (by positivity) hy

theorem rreached_ancestors (hP : 1 ≤ P) {x : ℝ} (hx : P < x) :
    ∀ i, D.Reached P i (ridx D P i x) → ∀ i' < i, D.Splits P i' (ridx D P i' x)
  | 0, _, i', h => absurd h (Nat.not_lt_zero _)
  | i+1, h, i', hi' => by
    obtain ⟨_, h2, h3⟩ := h
    rw [ridx_succ_div hP i hx] at h2 h3
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h' | rfl
    · exact rreached_ancestors hP hx i h2 i' h'
    · exact h3

theorem exists_unique_rretained (hP : 1 ≤ P) {x : ℝ} (hx : x ∈ Ioc P (2 * P)) :
    ∃! ij : ℕ × ℕ, D.Retained P ij.1 ij.2 ∧ x ∈ rpiece D P ij.1 ij.2 := by
  classical
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  let R : ℕ → Prop := fun i => i = D.M ∨ ¬ D.Splits P i (ridx D P i x)
  have hR : ∃ i, R i := ⟨D.M, Or.inl rfl⟩
  let i₀ := Nat.find hR
  have hi₀ : R i₀ := Nat.find_spec hR
  have hmin : ∀ i < i₀, ¬ R i := fun i h => Nat.find_min hR h
  have hle : i₀ ≤ D.M := Nat.find_min' hR (Or.inl rfl)
  have hreach : ∀ i ≤ i₀, D.Reached P i (ridx D P i x) := by
    intro i
    induction i with
    | zero => intro _; exact ridx_lt_count hP0 hx.1 hx.2 0
    | succ i ih =>
      intro hi
      refine ⟨ridx_lt_count hP0 hx.1 hx.2 _, ?_, ?_⟩
      · rw [ridx_succ_div hP i hx.1]; exact ih (Nat.le_of_succ_le hi)
      · rw [ridx_succ_div hP i hx.1]
        have := hmin i hi
        simp only [R, not_or, not_not] at this
        exact this.2
  refine ⟨(i₀, ridx D P i₀ x), ⟨⟨hle, hreach i₀ le_rfl, fun h => ?_⟩, ?_⟩, ?_⟩
  · rcases hi₀ with h' | h'
    · exact absurd h' (Nat.ne_of_lt h)
    · exact h'
  · exact (mem_rpiece_iff hP0 hx.1 _ _).mpr rfl
  · rintro ⟨i, j⟩ ⟨⟨hiM, hr, hns⟩, hmem⟩
    have hj : ridx D P i x = j := (mem_rpiece_iff hP0 hx.1 _ _).mp hmem
    subst hj
    rcases lt_trichotomy i i₀ with h | h | h
    · have := hmin i h
      simp only [R, not_or, not_not] at this
      exact absurd this.2 (hns (lt_of_lt_of_le h hle))
    · simp [h]
    · have hs := rreached_ancestors hP hx.1 i hr i₀ h
      rcases hi₀ with h' | h'
      · omega
      · exact absurd hs h'

end Selberg.Radial
