module

public import SelbergOrthogonality.Radial.Concrete

@[expose] public section

noncomputable section
open Real Set
namespace Selberg.Radial
open Selberg.Interpolation

theorem gcell_geom {D : Levels} {d Q Ps : ℝ} (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < D.k)
    (hPs : 2 ≤ Ps) (hinit : InitAdm D Ps) (hlev : LevelAdm D Ps) (o : Idx D Ps) :
    ∃ P : ℝ, Ps ≤ P ∧
      ((gcell D Ps o.1).a = 0 ∧ P = Ps ∨ P ≤ (gcell D Ps o.1).a) ∧
      (gcell D Ps o.1).a < (gcell D Ps o.1).b ∧ (gcell D Ps o.1).b ≤ 2 * P ∧
      P ^ (1 - D.u D.M) ≤ (gcell D Ps o.1).b - (gcell D Ps o.1).a ∧
      (∀ p ∈ (gcell D Ps o.1).S, p.Prime ∧ P / 2 ≤ p ∧ (p : ℝ) ≤ 2 * P) ∧
      ∀ p ∈ (gcell D Ps o.1).S,
        ∀ s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b),
          |(gcell D Ps o.1).wt d Q D.k p s| ≤
            2 * D.k / (D.c * cMM D.k d) * Real.log P / ((gcell D Ps o.1).b - (gcell D Ps o.1).a) := by
  have hd0 : 0 < d := by linarith
  have hC := (cMM_spec (d := d) hk hd0).1
  have hc := D.c_pos
  have hkR : (0:ℝ) ≤ D.k := Nat.cast_nonneg _
  have hw := fun p (hp : p ∈ (gcell D Ps o.1).S) s
      (hs : s ∈ Icc (rad d Q (gcell D Ps o.1).a) (rad d Q (gcell D Ps o.1).b)) =>
    wt_le hd0 hQ (gcell_good hd hQ hk hPs hinit hlev o) hs hp
  have hceil : ∀ x : ℝ, 0 < x → (D.k:ℝ) / (⌈x⌉₊ * cMM D.k d) ≤ D.k / (x * cMM D.k d) :=
    fun x hx => div_le_div_of_nonneg_left hkR (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.le_ceil x) hC.le)
  have hu0 : ∀ i, 0 ≤ D.u i := fun i => D.nonneg.trans (D.mono.monotone (Nat.zero_le i))
  rcases o with ⟨_ | ⟨m, i, j⟩, ho⟩
  · have hP0 : 0 < Ps := by linarith
    have hl : 0 < Real.log Ps := Real.log_pos (by linarith)
    refine ⟨Ps, le_rfl, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show (0:ℝ) < Ps
      exact hP0
    · show Ps ≤ 2 * Ps
      linarith
    · show Ps ^ (1 - D.u D.M) ≤ Ps - 0
      rw [sub_zero]
      calc Ps ^ (1 - D.u D.M) ≤ Ps ^ (1:ℝ) :=
            rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu0 D.M])
        _ = Ps := rpow_one Ps
    · intro p hp
      have hp' : p ∈ (pcell D.k 0 Ps (Ps / 2) (Ps / 2)).S := hp
      obtain ⟨r, -, -, hpr, h1, h2⟩ := mem_pcell hk (by positivity : (0:ℝ) < Ps / 2) hp'
      exact ⟨hpr, h1.le, by linarith⟩
    · intro p hp s hs
      refine (hw p hp s hs).trans ?_
      show (D.k:ℝ) / (⌈D.c * (Ps / 2) / Real.log Ps⌉₊ * cMM D.k d) ≤
        2 * D.k / (D.c * cMM D.k d) * Real.log Ps / (Ps - 0)
      refine (hceil _ (by positivity)).trans (le_of_eq ?_)
      have := hc.ne'
      have := hC.ne'
      have := hl.ne'
      have := hP0.ne'
      field_simp
      ring
  · set P := Ps * 2 ^ m with hPdef
    have hP : 1 ≤ P := scale_pos (by linarith : (1:ℝ) ≤ Ps) m
    have hP0 : 0 < P := by linarith
    have hPs' : Ps ≤ P := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    have hl : 0 < Real.log P := Real.log_pos (by linarith)
    have hlen := D.len_pos hP0 i
    have hleft := D.left_ge hP0 i j
    have hright := D.right_le hP0 (retained_lt ho)
    refine ⟨P, hPs', Or.inr hleft, ?_, hright, ?_, ?_, ?_⟩
    · show D.left P i j < D.left P i j + D.len P i
      linarith
    · show P ^ (1 - D.u D.M) ≤ D.left P i j + D.len P i - D.left P i j
      rw [add_sub_cancel_left]
      have hui : D.u i ≤ D.u D.M := D.mono.monotone ho.1
      calc P ^ (1 - D.u D.M) ≤ P ^ (1 - D.u i) :=
            rpow_le_rpow_of_exponent_le hP (by linarith)
        _ = P / P ^ D.u i := by rw [rpow_sub hP0, rpow_one]
        _ ≤ P / 2 ^ D.expo P i :=
            div_le_div_of_nonneg_left hP0.le (by positivity) (D.rpow_expo_le hP i)
        _ = D.len P i := rfl
    · intro p hp
      have hp' : p ∈ (pcell D.k (D.left P i j) (D.left P i j + D.len P i) (D.left P i j)
          (D.len P i)).S := hp
      obtain ⟨r, -, -, hpr, h1, h2⟩ := mem_pcell hk hlen hp'
      exact ⟨hpr, by linarith, by linarith⟩
    · intro p hp s hs
      refine (hw p hp s hs).trans ?_
      show (D.k:ℝ) / (⌈D.c * D.len P i / Real.log P⌉₊ * cMM D.k d) ≤
        2 * D.k / (D.c * cMM D.k d) * Real.log P / (D.left P i j + D.len P i - D.left P i j)
      rw [add_sub_cancel_left]
      refine (hceil _ (by positivity)).trans ?_
      have := hc.ne'
      have := hC.ne'
      have := hl.ne'
      have := hlen.ne'
      have e : (D.k:ℝ) / (D.c * D.len P i / Real.log P * cMM D.k d) =
          D.k / (D.c * cMM D.k d) * Real.log P / D.len P i := by
        field_simp
      have h0 : 0 ≤ (D.k:ℝ) / (D.c * cMM D.k d) * Real.log P / D.len P i := by positivity
      rw [e, show 2 * (D.k:ℝ) / (D.c * cMM D.k d) * Real.log P / D.len P i =
        2 * (D.k / (D.c * cMM D.k d) * Real.log P / D.len P i) by ring]
      linarith

end Selberg.Radial
