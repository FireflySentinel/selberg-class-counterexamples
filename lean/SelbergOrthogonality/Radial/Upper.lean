module

public import SelbergOrthogonality.Radial.Counts
public import PrimeNumberTheoremAnd.BrunTitchmarsh

@[expose] public section

noncomputable section
open Real Set
namespace Selberg.Radial

theorem bt_eps {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → X ^ ε ≤ H →
      (((Finset.Ico ⌈X⌉₊ ⌈X + H⌉₊).filter Nat.Prime).card : ℝ) ≤ (8 / ε + 1) * H / Real.log X := by
  have hε16 : 0 < ε / 16 := by positivity
  set K : ℝ := 48 * (16 / ε) ^ 4
  have hK : 0 < K := by positivity
  refine ⟨max 3 (K ^ (2 / ε)), le_max_left _ _, fun X H hX hH => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hlog0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hH0 : 0 < H := (rpow_pos_of_pos hX0 _).trans_le hH
  set z := X ^ (ε / 4) with hz
  have hz1 : 1 < z := one_lt_rpow (by linarith) (by positivity)
  have hlogz : Real.log z = ε / 4 * Real.log X := by rw [hz, Real.log_rpow hX0]
  have hbt := BrunTitchmarsh.primesBetween_le X H z hX0 hH0 hz1
  have hc : ((Finset.Ico ⌈X⌉₊ ⌈X + H⌉₊).filter Nat.Prime).card ≤
      BrunTitchmarsh.primesBetween X (X + H) := by
    unfold BrunTitchmarsh.primesBetween
    refine Finset.card_le_card fun n hn => ?_
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, Nat.le_floor (Nat.lt_ceil.mp hn.1.2).le⟩, hn.2⟩
  have hc' : (((Finset.Ico ⌈X⌉₊ ⌈X + H⌉₊).filter Nat.Prime).card : ℝ) ≤
      BrunTitchmarsh.primesBetween X (X + H) := by exact_mod_cast hc
  rw [hlogz] at hbt
  have h1 : 2 * H / (ε / 4 * Real.log X) = 8 / ε * H / Real.log X := by field_simp; ring
  rw [h1] at hbt
  have hlc : Real.log X ≤ (16 / ε) * X ^ (ε / 16) := by
    have := Real.log_le_rpow_div hX0.le hε16
    calc Real.log X ≤ X ^ (ε / 16) / (ε / 16) := this
      _ = (16 / ε) * X ^ (ε / 16) := by field_simp
  have h2 : 6 * z * (1 + ε / 4 * Real.log X) ^ 3 ≤ H / Real.log X := by
    rw [le_div_iff₀ hlog0]
    have hA : 1 + ε / 4 * Real.log X ≤ 2 * Real.log X := by nlinarith
    have hB : (1 + ε / 4 * Real.log X) ^ 3 ≤ (2 * Real.log X) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hA 3
    have hL4 : Real.log X ^ 4 ≤ (16 / ε) ^ 4 * X ^ (ε / 4) := by
      have := pow_le_pow_left₀ hlog0.le hlc 4
      have e : (X ^ (ε / 16)) ^ 4 = X ^ (ε / 4) := by
        rw [← rpow_natCast (X ^ (ε / 16)) 4, ← rpow_mul hX0.le]; norm_num; ring_nf
      rw [mul_pow, e] at this
      exact this
    have hzz : z * X ^ (ε / 4) = X ^ (ε / 2) := by
      rw [hz, ← rpow_add hX0]; ring_nf
    have hbig : K ≤ X ^ (ε / 2) := by
      have hxK : K ^ (2 / ε) ≤ X := (le_max_right _ _).trans hX
      calc K = (K ^ (2 / ε)) ^ (ε / 2) := by
            rw [← rpow_mul hK.le]; field_simp; simp
        _ ≤ X ^ (ε / 2) := by gcongr
    have hfin : X ^ (ε / 2) * X ^ (ε / 2) = X ^ ε := by rw [← rpow_add hX0]; ring_nf
    calc 6 * z * (1 + ε / 4 * Real.log X) ^ 3 * Real.log X ≤
        6 * z * (2 * Real.log X) ^ 3 * Real.log X := by gcongr
      _ = 48 * z * Real.log X ^ 4 := by ring
      _ ≤ 48 * z * ((16 / ε) ^ 4 * X ^ (ε / 4)) := by gcongr
      _ = K * (z * X ^ (ε / 4)) := by simp only [K]; ring
      _ ≤ X ^ (ε / 2) * X ^ (ε / 2) := by rw [hzz]; gcongr
      _ ≤ H := by rw [hfin]; exact hH
  calc (((Finset.Ico ⌈X⌉₊ ⌈X + H⌉₊).filter Nat.Prime).card : ℝ) ≤
      8 / ε * H / Real.log X + 6 * z * (1 + ε / 4 * Real.log X) ^ 3 := hc'.trans hbt
    _ ≤ 8 / ε * H / Real.log X + H / Real.log X := by linarith
    _ = (8 / ε + 1) * H / Real.log X := by ring

theorem S_sub {k : ℕ} (hk : 0 < k) {a b a' Y : ℝ} (hY : 0 < Y) :
    (pcell k a b a' Y).S ⊆ (Finset.Ico ⌈a'⌉₊ ⌈a' + Y⌉₊).filter Nat.Prime := fun p hp => by
  obtain ⟨-, -, -, hpr, h1, h2⟩ := mem_pcell hk hY hp
  rw [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  exact ⟨⟨h1.le, h2⟩, hpr⟩

open Selberg.Interpolation

theorem u_le_last (D : Levels) {i : ℕ} (hi : i ≤ D.M) : D.u i ≤ D.u D.M := D.mono.monotone hi

theorem wsum_uniform (D : Levels) {d : ℝ} (hd : 1 ≤ d) :
    ∃ K P₀ : ℝ, 0 ≤ K ∧ 4 ≤ P₀ ∧ ∀ {Q Ps : ℝ}, 0 < Q → P₀ ≤ Ps →
      ∀ (_hinit : InitAdm D Ps) (_hlev : LevelAdm D Ps) (o : Idx D Ps),
      ∀ s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b),
        ∑ p ∈ (gcell D Ps o.1).S, |(gcell D Ps o.1).wt d Q D.k p s| ≤ K := by
  have hk : 0 < D.k := by have := D.two_le; omega
  have hk1 : (1:ℝ) ≤ D.k := by exact_mod_cast hk
  have hd0 : 0 < d := by linarith
  set ε := (1 - D.u D.M) / 2
  have hε : 0 < ε := by have := D.last; simp only [ε]; linarith
  have hε1 : ε ≤ 1 := by
    have : 0 ≤ D.u D.M := D.nonneg.trans (D.mono.monotone (Nat.zero_le _))
    simp only [ε]; linarith
  obtain ⟨X₀, hX₀, hbt⟩ := bt_eps hε hε1
  obtain ⟨hcm, -⟩ := cMM_spec (d := d) hk hd0
  have hc := D.c_pos
  set K2 : ℝ := 2 * (8 / ε + 1) * D.k / (D.c * cMM D.k d)
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨√K2, max 4 (2 * X₀), Real.sqrt_nonneg _, le_max_left _ _,
    fun {Q Ps} hQ hPs hinit hlev o s hs => ?_⟩
  have hP4 : 4 ≤ Ps := (le_max_left _ _).trans hPs
  have hPX : 2 * X₀ ≤ Ps := (le_max_right _ _).trans hPs
  have hgood := gcell_good (d := d) hd hQ hk (by linarith) hinit hlev o
  refine wsum_le hd0 hQ hgood ?_ (Real.sqrt_nonneg _) hs
  rw [Real.sq_sqrt hK2]
  obtain ⟨o, ho⟩ := o
  match o, ho, hgood with
  | none, _, _ =>
    have hl : 0 < Real.log Ps := Real.log_pos (by linarith)
    have hl2 : 0 < Real.log (Ps / 2) := Real.log_pos (by linarith)
    have hll : Real.log Ps ≤ 2 * Real.log (Ps / 2) := by
      have e : 2 * Real.log (Ps / 2) = Real.log ((Ps / 2) * (Ps / 2)) := by
        rw [Real.log_mul (by positivity) (by positivity)]; ring
      rw [e]; exact Real.log_le_log (by linarith) (by nlinarith)
    have hcard := Finset.card_le_card (S_sub (a := 0) (b := Ps) (a' := Ps / 2) hk
      (show 0 < Ps / 2 by linarith))
    have hb := hbt (Ps / 2) (Ps / 2) (by linarith) (by
      calc (Ps / 2) ^ ε ≤ (Ps / 2) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) hε1
        _ = Ps / 2 := rpow_one _)
    have hS : ((gcell D Ps none).S.card : ℝ) ≤ (8 / ε + 1) * (Ps / 2) / Real.log (Ps / 2) :=
      (by exact_mod_cast hcard : ((gcell D Ps none).S.card : ℝ) ≤ _).trans hb
    have hm : D.c * (Ps / 2) / Real.log Ps ≤ (gm D Ps none : ℝ) := Nat.le_ceil _
    have hmpos : 0 < D.c * (Ps / 2) / Real.log Ps := by positivity
    simp only []
    calc ((gcell D Ps none).S.card : ℝ) * (D.k / (gm D Ps none * cMM D.k d))
        ≤ (8 / ε + 1) * (Ps / 2) / Real.log (Ps / 2) *
            (D.k / (D.c * (Ps / 2) / Real.log Ps * cMM D.k d)) := by
          gcongr
      _ = (8 / ε + 1) * D.k / (D.c * cMM D.k d) * (Real.log Ps / Real.log (Ps / 2)) := by
          field_simp
      _ ≤ (8 / ε + 1) * D.k / (D.c * cMM D.k d) * 2 := by
          gcongr
          rw [div_le_iff₀ hl2]; linarith
      _ = K2 := by simp only [K2]; ring
  | some (m, i, j), ho, _ =>
    set P := Ps * 2 ^ m
    have hPP : Ps ≤ P := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    have hP0 : 0 < P := by linarith
    have hl : 0 < Real.log P := Real.log_pos (by linarith)
    have hlen := D.len_pos hP0 i
    have hleft := D.left_ge hP0 i j
    have hright := D.right_le hP0 (retained_lt ho)
    have hcard := Finset.card_le_card (S_sub (a := D.left P i j) (b := D.left P i j + D.len P i)
      (a' := D.left P i j) hk hlen)
    have hlenge := len_ge (D := D) (show 1 ≤ P by linarith) i
    have hui := u_le_last D ho.1
    have hX : X₀ ≤ D.left P i j := by linarith
    have hpow : D.left P i j ^ ε ≤ D.len P i := by
      calc D.left P i j ^ ε ≤ (2 * P) ^ ε := by gcongr <;> linarith
        _ = 2 ^ ε * P ^ ε := mul_rpow (by norm_num) hP0.le
        _ ≤ P ^ ε * P ^ ε := by gcongr; linarith
        _ = P ^ (1 - D.u D.M) := by rw [← rpow_add hP0]; simp only [ε]; ring_nf
        _ ≤ P ^ (1 - D.u i) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ D.len P i := hlenge
    have hb := hbt (D.left P i j) (D.len P i) hX hpow
    have hlogl : Real.log P ≤ Real.log (D.left P i j) := Real.log_le_log hP0 hleft
    have hS : ((gcell D Ps (some (m, i, j))).S.card : ℝ) ≤ (8 / ε + 1) * D.len P i / Real.log P := by
      refine (by exact_mod_cast hcard : ((gcell D Ps (some (m, i, j))).S.card : ℝ) ≤ _).trans
        (hb.trans ?_)
      gcongr
    have hm : D.c * D.len P i / Real.log P ≤ (gm D Ps (some (m, i, j)) : ℝ) := Nat.le_ceil _
    have hmpos : 0 < D.c * D.len P i / Real.log P := by positivity
    calc ((gcell D Ps (some (m, i, j))).S.card : ℝ) *
          (D.k / (gm D Ps (some (m, i, j)) * cMM D.k d))
        ≤ (8 / ε + 1) * D.len P i / Real.log P *
            (D.k / (D.c * D.len P i / Real.log P * cMM D.k d)) := by
          gcongr
      _ = (8 / ε + 1) * D.k / (D.c * cMM D.k d) := by field_simp
      _ ≤ K2 := by
          have e : K2 = 2 * ((8 / ε + 1) * D.k / (D.c * cMM D.k d)) := by simp only [K2]; ring
          have : 0 ≤ (8 / ε + 1) * D.k / (D.c * cMM D.k d) := by positivity
          rw [e]; linarith

end Selberg.Radial
