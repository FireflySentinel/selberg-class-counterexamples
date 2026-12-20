module

public import New.Zeta.HeightUpperBound.ChoiceOfParameters
public import New.Zeta.HeightUpperBound.Integers

@[expose] public section

open Filter NumberField ModP DigitProfile FiltrationCone Set Real

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (X : FiltrationCone L)

variable [Fact (IsSquare (-1 : L))]

theorem exists_nearHeightLEOn_windowStack {q : ℝ} (hq : 3 ≤ q) : ∃ C ≥ (0 : ℝ), ∀ᶠ y : ℝ in atTop,
    ∀ n : ℕ, exp y ≤ n → ∀ a > (0 : ℝ), ∃ m > 0, ∀ (γ : Type) [Fintype γ], m ∣ Fintype.card γ →
      letI w := windowStack q a n
      NearHeightLEOn X (√(Fintype.card γ * (y * n)) / y ^ 2 / exp (y / 64))
        (houseBall (exp (y * n))) (fun _ : γ => w)
        (Fintype.card γ * (y * n * lebesgueWeight w + C * (a * n ^ 2 * log y))) := by
  obtain ⟨C, on_integers⟩ := exists_heightLEMainTerm_windowStack X hq
  refine ⟨C * (2 * q * (16 ^ 2 * 2)), by positivity, ?_⟩
  filter_upwards [on_integers, eventually_exists_heightBoundParameters L,
    eventually_ge_atTop (C : ℝ), eventually_ge_atTop 16] with y on_integers scales C_le le_y
  intro n le_n a ha
  have y_pos : 0 < y := by linarith
  obtain ⟨S, ϖ_eq : S.ϖ = 2 * q * a, n_eq : S.n = 16 * n, le_Q : y ≤ S.Q,
      log_le : log S.Q ≤ 2 * log y, price_le : S.R * log S.Q ≤ y * n,
      size_le : exp (y * n) ≤ S.cubeSide 2, errors : y ^ 3 * exp (y / 64) ≤ √(S.Q ^ S.w)⟩ :=
    scales n le_n (2 * q * a) (by positivity)
  obtain ⟨m, m_pos, on_stacks⟩ := on_integers S le_Q
  refine ⟨m, m_pos, fun γ _ dvd => ?_⟩
  set w := windowStack q a n
  have bound : S.HeightLEMainTerm X C (fun _ : γ => w) (houseBall (S.cubeSide 2)) :=
    on_stacks (by omega) ϖ_eq dvd
  set N := Fintype.card γ
  have n_le : (S.n : ℝ) ≤ y * n := by grw [← le_y, n_eq, Nat.cast_mul, Nat.cast_ofNat]
  have distance := calc C * S.errorUnit γ
    _ = C * (√(N * S.n) / √(S.Q ^ S.w)) := congrArg _ (sqrt_div (by positivity) _)
    _ ≤ y * (√(N * (y * n)) / (y ^ 3 * exp (y / 64))) := by gcongr
    _ = √(N * (y * n)) / y ^ 2 / exp (y / 64) := by field
  have nonneg : 0 ≤ lebesgueWeight w := by unfold lebesgueWeight; positivity
  have height := calc S.heightMainTerm (fun _ : γ => w) + C * S.heightErrorTerm γ
    _ ≤ S.R * log S.Q * (N * lebesgueWeight w) +
        C * (2 * q * a * (N * ((16 * n) ^ 2 * log S.Q))) := by
        grw [HeightBoundParameters.heightMainTerm_eq bound.le_support,
          HeightBoundParameters.heightErrorTerm, ϖ_eq]
        simp [n_eq, N]
    _ ≤ y * n * (N * lebesgueWeight w) +
        C * (2 * q * a * (N * ((16 * n) ^ 2 * (2 * log y)))) := by gcongr
    _ = N * (y * n * lebesgueWeight w + C * (2 * q * (16 ^ 2 * 2)) * (a * n ^ 2 * log y)) := by ring
  exact bound.nearHeightLEOn.mono distance (houseBall_subset size_le) height

end HeightUpperBound
