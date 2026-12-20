module

public import New.Zeta.HeightLowerBound.Main
public import New.Zeta.HeightUpperBound.Main

@[expose] public section

open Function Filter Set Discrete NumberField ModP FiltrationCone HeightUpperBound
  DigitProfile Real
open scoped CatZeroCone

noncomputable section

namespace ExplicitFormula

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Fact (IsSquare (-1 : L))]

theorem exists_castelnuovoSeveri :
    ∃ q ≥ (2 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧ ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (T : Ladder Gal(L/ℚ) N q) (h : Fin N → ℝ), (∀ i, 0 < h i) →
        primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoids h) ≤
          T.degreeProduct h + C * T.errorTerm h := by
  obtain ⟨X⟩ := (AdelicModel.nonempty L).map FiltrationCone.mk
  obtain ⟨𝔮, lt_p⟩ := PadicIntPoint.exists_lt_p L 2
  obtain ⟨C, hC, upper⟩ := exists_nearHeightLEOn_windowStack X (q := 𝔮.p) (mod_cast lt_p)
  obtain ⟨y₀, upper⟩ := eventually_atTop.1 upper
  obtain ⟨Q₀, lower⟩ := eventually_atTop.1 (Ladder.primeSide_le_of_nearHeightLEOn X 𝔮)
  obtain ⟨Q, le_Q, prime⟩ := Nat.exists_infinite_primes (max Q₀ ((2 * 𝔮.p) ^ 2))
  obtain ⟨Q₀_le, le_Q⟩ := max_le_iff.1 le_Q
  obtain ⟨c₀, c₀_pos, C', hC', lower⟩ := lower Q Q₀_le prime
  obtain ⟨c, c₀_le, y₀_le⟩ := exists_ge_ge c₀ y₀
  have c_pos := c₀_pos.trans_le c₀_le
  set d := Fintype.card Gal(L/ℚ)
  refine ⟨𝔮.p, mod_cast lt_p.le, Q, mod_cast le_Q, d * (C * (c + 2) + C'), by positivity,
    fun N T h => ?_⟩
  refine T.primeSide_le_of_nat (c * (N * T.step)) fun n le_n => ?_
  set z := c * (N * T.step) * ∑ j, (n j : ℝ)
  have step_pos := one_pos.trans_le T.one_le_step
  have n_pos (i) : (0 : ℝ) < n i := (exp_pos _).trans_le (le_n i)
  have le_ratio (i) : c ≤ z / n i := by
    have one_le : 1 ≤ N * T.step := one_le_mul_of_one_le_of_one_le (mod_cast i.pos) T.one_le_step
    have n_le := Finset.single_le_sum (fun j _ => (n_pos j).le) (Finset.mem_univ i)
    rw [le_div_iff₀ (n_pos i)]
    calc c * n i = c * 1 * n i := by ring
      _ ≤ c * (N * T.step) * ∑ j, (n j : ℝ) := by gcongr
  choose m m_pos heights using fun i =>
    upper (z / n i) (y₀_le.trans (le_ratio i)) (n i) (le_n i) _ (T.scale_pos i)
  have : NeZero (∏ i, m i) := .of_pos (Finset.prod_pos fun i _ => m_pos i)
  replace heights (i) := heights i (Fin (∏ i, m i)) (by simp [Finset.dvd_prod_of_mem])
  simp only [div_mul_cancel₀ z (n_pos _).ne'] at heights
  let mainTerm := T.degreeProduct (n ·)
  let size (i) := T.scale i * n i ^ 2
  have small : ∑ i, size i * log (z / n i) ≤ (c + 2) * T.errorTerm (n ·) :=
    T.sum_mul_log_le_errorTerm n_pos c_pos
  have sizes : ∑ i, size i ≤ T.errorTerm (n ·) := T.sum_le_errorTerm _
  calc primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.sheetWindowCount n · ·)
    _ ≤ mainTerm + d * ∑ i, (C * (size i * log (z / n i)) + C' * size i) :=
        lower T (mod_cast n_pos) (by grw [c₀_le]) heights
    _ ≤ mainTerm + d * (C * ((c + 2) * T.errorTerm (n ·)) + C' * T.errorTerm (n ·)) := by
        grw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, small, sizes]
    _ = mainTerm + d * (C * (c + 2) + C') * T.errorTerm (n ·) := by ring

end ExplicitFormula
