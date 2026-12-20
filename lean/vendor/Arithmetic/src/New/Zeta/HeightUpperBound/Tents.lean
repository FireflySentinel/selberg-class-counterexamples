module

public import New.Zeta.PrimeSide.WindowStack
public import New.Zeta.HeightUpperBound.Cut
public import New.Zeta.HeightUpperBound.Rigidity

@[expose] public section

open Function Set NumberField Mellin ModP FiltrationCone ModP.DigitProfile
open scoped NNReal

noncomputable section

namespace HeightUpperBound

structure TentPair (q : ℝ) where
  r : ℝ
  r' : ℝ
  c : ℝ
  c' : ℝ
  I : Set ℝ
  bounds : r ≤ q ∧ r' ∈ Icc 0 r ∧ 0 ≤ c ∧ 0 ≤ c' ∧ c + c' ≤ 2 ∧ ∀ u ∈ I, r * u ≤ 3 / 2
  compare u : 0 < u → r * u ≤ 5 / 2 → letI y := c * tent (r * u) + c' * tent (r' * u)
    y ≤ trapezoid q u⁻¹ ∧ (u ∈ I → y = trapezoid q u⁻¹)

theorem exists_tentPair {q : ℝ} (hq : 3 ≤ q) : ∃ (N : ℕ) (P : ℕ → TentPair q),
    ∀ u ∈ Ioc 0 1, ∃ i < N, u ∈ (P i).I := by
  have sides (u : ℝ) : trapezoid q u⁻¹ = max (min 2 (2 * (q * u)) - max 1 (2 * u)) 0 := by
    simp [trapezoid, mul_max_of_nonneg, mul_min_of_nonneg, mul_sub]
  have wide {u : ℝ} (pos : 0 < u) : 3 * u ≤ q * u := by gcongr
  let rise : TentPair q := ⟨3 / 2, 0, 2 / 3, 0, Icc (2 / 3) 1, by grind, fun u pos le => by
    rw [coe_tent_of_mem (by grind), sides]
    grind [wide pos]⟩
  let shoulder : TentPair q :=
    ⟨2, 3 / 2, 4 / 5, 2 / 5, Icc (1 / 2) (2 / 3), by grind, fun u pos le => by
    rw [coe_tent_of_mem (by grind), coe_tent_of_mem (by grind), sides]
    grind [wide pos]⟩
  let fall : TentPair q := ⟨q, 0, 1, 0, {u | q * u ≤ 1}, by grind, fun u pos le => by
    rw [coe_tent_of_mem (by grind [wide pos]), sides]
    grind [wide pos]⟩
  let r (i : ℕ) : ℝ := min (i + 3) q
  have r_mem (i) : r i ∈ Icc 3 q := ⟨le_min (by simp) hq, min_le_right ..⟩
  let flat (i) : TentPair q :=
    ⟨r i, 2 / 3 * r i, 2 / 3, 1, {u | r i * u ∈ Icc 1 (3 / 2)}, by grind, fun u pos le => by
    have lower : 3 * u ≤ r i * u := by grw [(r_mem i).1]
    have upper : r i * u ≤ q * u := by grw [(r_mem i).2]
    rw [coe_tent_of_mem (by grind), coe_tent_of_mem (by grind), sides]
    grind⟩
  refine ⟨⌈q⌉₊ + 3, fun | 0 => rise | 1 => shoulder | 2 => fall | i + 3 => flat i,
    fun u ⟨pos, upper⟩ => ?_⟩
  obtain h₀ | h₀ := le_total (2 / 3) u
  · exact ⟨0, by omega, h₀, upper⟩
  obtain h₁ | h₁ := le_total (1 / 2) u
  · exact ⟨1, by omega, h₁, h₀⟩
  obtain h₂ | h₂ := le_total (q * u) 1
  · exact ⟨2, by omega, h₂⟩
  let i := ⌊1 / u - 2⌋₊
  have low : (i + 2) * u ≤ 1 := by
    rw [← le_div_iff₀ pos, ← le_sub_iff_add_le]
    exact Nat.floor_le (sub_nonneg.2 ((le_div_iff₀ pos).2 (by linarith)))
  have high : 1 < (i + 3) * u :=
    (div_lt_iff₀ pos).1 (by linarith [Nat.lt_floor_add_one (1 / u - 2)])
  have lt : (i : ℝ) < ⌈q⌉₊ := by nlinarith [Nat.le_ceil q]
  have mem : r i * u ∈ Icc 1 (3 / 2) := by
    rw [min_mul_of_nonneg _ _ pos.le]
    exact ⟨le_min high.le h₂, min_le_of_left_le (by linarith)⟩
  exact ⟨i + 3, by simpa using lt, mem⟩

theorem TentPair.exists_level_near {q : ℝ} {h n : ℕ} (P : TentPair q) (q_pos : 0 < q)
    (hn : 4 * h ≤ n) : ∃ r : ℕ → ℝ≥0, Monotone r ∧ (∀ s, (r s : ℝ) ≤ 2⁻¹) ∧
      ∀ u, |level r n (2 * q * u) - h * (P.c * tent (P.r * u) + P.c' * tent (P.r' * u))| ≤ 1 := by
  obtain ⟨r_le : P.r ≤ q, ⟨nonneg, le⟩, hc, hc', add_le : P.c + P.c' ≤ 2, -⟩ := P.bounds
  let k (c : ℝ) := ⌊2 * h * c⌋₊
  have k_le {c} (hc : 0 ≤ c) : k c ≤ 2 * h * c := Nat.floor_le (by positivity)
  have fits : k P.c' + k P.c ≤ n := by
    rify at hn ⊢
    linarith [k_le hc, k_le hc', mul_le_mul_of_nonneg_left add_le h.cast_nonneg]
  obtain ⟨i, rfl⟩ := le_iff_exists_add'.1 fits
  let unit (r : ℝ) := (r / (2 * q)).toNNReal
  have unit_le : unit P.r' ≤ unit P.r := Real.toNNReal_mono (by grw [le])
  have half : unit P.r ≤ 2⁻¹ := by
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by positivity)]
    simpa using r_le
  let r (s : ℕ) := if s < i then 0 else if s < i + k P.c' then unit P.r' else unit P.r
  have mono : Monotone r := fun _ _ _ => by grind [zero_le]
  have r_le (s) : r s ≤ unit P.r := by grind [zero_le]
  refine ⟨r, mono, fun s => mod_cast (r_le s).trans half, fun u => ?_⟩
  have arg {r : ℝ} (nonneg : 0 ≤ r) : unit r * (2 * q * u) = r * u := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field
  have idle : (tent 0 : ℝ) = 0 := by simpa using coe_tent_of_mem (x := 0) (by norm_num)
  set H := level r _ _
  have blocks : H = (k P.c * tent (P.r * u) + k P.c' * tent (P.r' * u)) / 2 := by
    simp only [H, level, Finset.sum_range_add]
    simp [Finset.sum_range, r, idle, arg nonneg, arg (nonneg.trans le)]
    ring
  have loss {c} (hc : 0 ≤ c) (x) : |(k c - 2 * h * c) * tent x| ≤ 1 := by
    grw [abs_mul, Nat.abs_floor_sub_le (by positivity), NNReal.abs_eq, tent_le_one]
    simp
  calc _ = |((k P.c - 2 * h * P.c) * tent (P.r * u) +
          (k P.c' - 2 * h * P.c') * tent (P.r' * u)) / 2| := by
        rw [blocks]
        congr 1
        ring
    _ ≤ (1 + 1) / 2 := by grw [abs_div, abs_two, abs_add_le, loss hc, loss hc']
    _ = 1 := by norm_num

namespace HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {S : HeightBoundParameters L} {q a : ℝ} {h : ℕ}

theorem HeightLEMainTerm.exists_cut_slope {ι : Type} [Fintype ι] {f hf C}
    (h : S.HeightLEMainTerm X C (fun _ : ι => S.slope • ofCount f hf) (houseBall (S.cubeSide 8) ⊥))
    (c θ : ℝ≥0) : ∃ b : DigitProfile,
      S.HeightLEMainTerm X (5 * (c * C)) (fun _ : ι => b) (houseBall (S.cubeSide 7) ⊥) ∧
      (∀ j μ, b j μ ≠ 0 → j < f μ ∧ θ < c * (μ / S.ϖ)) ∧
      ∀ j, ∀ μ ∈ Ioc (S.lowerEnd S.w) S.ϖ, j < f μ → θ + 1 ≤ c * (μ / S.ϖ) → 1 ≤ b j μ := by
  let b := (c • S.slope • ofCount f hf).excessOver (θ • 1)
  have value (j μ) : (b j μ : ℝ) =
      if j < f μ ∧ μ ∈ Ioc (S.lowerEnd S.w) S.ϖ then max (c * (μ / S.ϖ) - θ) 0 else 0 := by
    by_cases digit : j < f μ <;> by_cases mem : μ ∈ Ioc (S.lowerEnd S.w) S.ϖ <;>
      simp [b, ofCount_apply, NNReal.coe_sub_def, slope_apply, digit, mem, -mem_Ioc]
  refine ⟨b, ?_, fun j μ ne => ?_, fun j μ mem lt le => ?_⟩
  ·
    simpa using! (((h.smul c).mono le_rfl (image_id _).le).cut θ (by norm_num) (T := 1)).2
  ·
    rw [← NNReal.coe_ne_zero, value, ite_ne_right_iff] at ne
    exact ⟨ne.1.1, by simpa using ne.2⟩
  · rw [← NNReal.one_le_coe, value, ite_eq_left ⟨lt, mem⟩]
    exact le_max_of_le_left (by linarith)

variable (X) in

theorem exists_heightLEMainTerm_tentPair {q : ℝ≥0} (P : TentPair q) (hq : (2 : ℝ) ≤ q)
    (le_Q : 2 * (q : ℝ) ≤ S.Q) (ha : S.ϖ = 2 * q * a) (hn : 4 * h ≤ S.n) {ι : Type} [Fintype ι]
    (dvd : 2 ^ S.n ∣ Fintype.card ι) : let g (μ) := windowCount q h (μ / a)
    ∃ b : DigitProfile, S.HeightLEMainTerm X (5 * (5 * q * 10 ^ 4)) (fun _ : ι => b)
        (houseBall (S.cubeSide 7) ⊥) ∧
      (∀ j μ, g μ ≤ j → b j μ = 0) ∧ ∀ j μ, j < g μ → a / μ ∈ P.I → 1 ≤ b j μ := by
  intro g
  obtain ⟨-, ⟨nonneg, le_r⟩, hc, hc', -, under_tent⟩ := P.bounds
  have pos : 0 < a := pos_of_mul_pos_right (ha ▸ NNReal.coe_pos.2 S.ϖ_pos) (by positivity)
  let y (μ) := P.c * tent (P.r * (a / μ)) + P.c' * tent (P.r' * (a / μ))
  let f (μ) := if μ / a ≤ 2 then ⌈h * y μ⌉₊ else ⌊h * y μ⌋₊
  have hf : Measurable f :=
    .ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  have compare {μ} (μ_pos : 0 < μ) (top : P.r * (a / μ) ≤ 5 / 2) :
      f μ ≤ g μ ∧ (a / μ ∈ P.I → f μ = g μ) := by
    obtain ⟨below, equal⟩ :
        y μ ≤ trapezoid q (μ / a) ∧ (a / μ ∈ P.I → y μ = trapezoid q (μ / a)) := by
      simpa only [inv_div] using P.compare (a / μ) (by positivity) top
    simp only [f, g, windowCount_eq hq]
    exact ⟨by split_ifs <;> gcongr, fun reaches => by rw [equal reaches]⟩
  obtain ⟨r, mono, hr, outline⟩ := P.exists_level_near (by positivity) hn
  have close (μ) : |level r S.n (S.ϖ / μ) - f μ| ≤ 2 := by
    have level_near : |level r S.n (S.ϖ / μ) - h * y μ| ≤ 1 := by
      simpa only [ha, mul_div_assoc] using outline (a / μ)
    have rounded : |h * y μ - f μ| ≤ 1 := by
      unfold f
      split_ifs
      · exact Nat.abs_sub_ceil_le (by positivity)
      · exact Nat.abs_sub_floor_le (by positivity)
    grw [abs_sub_le _ (h * y μ), level_near, rounded, one_add_one_eq_two]
  have tree := heightLEMainTerm_slope_smul_ofCount X mono hr hf close dvd
  have weight (μ) : (5 * q :) * (μ / S.ϖ) = 5 / 2 * (μ / a) := by
    push_cast [ha]
    field
  obtain ⟨b, bound, support, large⟩ := tree.exists_cut_slope (5 * q) ⟨P.r, nonneg.trans le_r⟩
  simp only [weight] at support large
  refine ⟨b, bound, fun j μ le => by_contra fun ne => ?_, fun j μ lt reaches => ?_⟩
  ·
    obtain ⟨lt, high : P.r < 5 / 2 * (μ / a)⟩ := support j μ ne
    have μ_pos : 0 < μ := (div_pos_iff_of_pos_right pos).1 (by linarith)
    have top : P.r * (a / μ) ≤ 5 / 2 := by
      rw [← inv_div, mul_inv_le_iff₀ (by positivity)]
      exact high.le
    have under : f μ ≤ g μ := (compare μ_pos top).1
    omega
  obtain ⟨lower : a < μ, upper : μ ≤ S.ϖ⟩ := ha ▸ support_windowCount hq pos lt.ne_zero
  have μ_pos := pos.trans lower
  have far : P.r * (a / μ) ≤ 3 / 2 := under_tent _ reaches
  have same : f μ = g μ := (compare μ_pos (by linarith)).2 reaches
  have room : P.r + 1 ≤ 5 / 2 * (μ / a) := by
    rw [← inv_div, mul_inv_le_iff₀ (by positivity)] at far
    linarith [(one_lt_div pos).2 lower]
  have low_end : S.ϖ / S.Q ^ S.w ≤ a := by
    grw [← le_self_pow₀ (mod_cast S.Q.pos) (by linarith [S.three_le_w]), ← le_Q, ha,
      mul_div_cancel_left₀ _ (by positivity)]
  exact large j μ ⟨low_end.trans_lt lower, upper⟩ (lt.trans_eq same.symm) room

variable (X) in

theorem exists_heightLEMainTerm_windowStack_int (hq : 3 ≤ q) : ∃ C : ℝ≥0,
    ∀ {S : HeightBoundParameters L} {a : ℝ} {h : ℕ} {ι : Type} [Fintype ι], 2 * q ≤ S.Q →
      S.ϖ = 2 * q * a → 4 * h ≤ S.n → 2 ^ S.n ∣ Fintype.card ι →
      S.HeightLEMainTerm X C (fun _ : ι => windowStack q a h) (houseBall (S.cubeSide 6) ⊥) := by
  obtain ⟨N, P, reach⟩ := exists_tentPair hq
  have two_le : 2 ≤ q := by linarith
  lift q to ℝ≥0 using by linarith
  refine ⟨5 * (N * (5 * (5 * q * 10 ^ 4))), ?_⟩
  intro S a h ι _ le_Q ha hn dvd
  choose b priced off large using
    fun i => exists_heightLEMainTerm_tentPair X (P i) two_le le_Q ha hn dvd
  refine heightLEMainTerm_of_cover (by norm_num) (fun i _ => priced i)
    (indicator := fun _ _ _ => by grind [ofCount_apply])
    (inside := fun i _ _ j μ zero => off i j μ (by simpa [ofCount_apply] using zero))
    (cover := fun _ j μ one => ?_)
  have lt : j < windowCount q h (μ / a) := by simpa [ofCount_apply] using one
  have pos : 0 < a := pos_of_mul_pos_right (ha ▸ NNReal.coe_pos.2 S.ϖ_pos) (by positivity)
  have lower : a < μ := (support_windowCount two_le pos lt.ne_zero).1
  have μ_pos := pos.trans lower
  obtain ⟨i, i_lt, reaches⟩ := reach (a / μ) ⟨by positivity, (div_le_one μ_pos).2 lower.le⟩
  exact ⟨i, i_lt, large i j μ lt reaches⟩

theorem exists_stairs_windowStack {ι : Type} [Fintype ι] {C B} (hq : 2 ≤ q) (hn : h ≤ S.n)
    (priced : ∀ t < h, S.HeightLEMainTerm X C (fun _ : ι => windowStack q a t) B) :
    letI w := windowStack q a h
    ∃ Γ, Interlaced (w + Γ) Γ ∧ Γ ≤ (S.n : ℝ≥0) • w ∧
      S.HeightLEMainTerm X (S.n * C) (fun _ : ι => Γ) B := by
  let Γ := ∑ t ∈ .range h, windowStack q a t
  have zero : windowStack q a 0 = 0 := by
    ext
    simp [ofCount_apply, windowCount]
  obtain ⟨stairs, le : Γ ≤ (h : ℝ≥0) • windowStack q a h⟩ :=
    interlaced_add_sum_range zero (interlaced_windowStack hq) h
  have sum : S.HeightLEMainTerm X (h * C) (fun _ : ι => Γ) B := by
    simpa [Γ, Finset.sum_fn] using
      HeightLEMainTerm.sum fun t mem => priced t (Finset.mem_range.1 mem)
  exact ⟨Γ, stairs, le.trans (smul_le_smul_of_nonneg_right (mod_cast hn) zero_le),
    sum.mono (by gcongr)⟩

end HeightBoundParameters

end HeightUpperBound
