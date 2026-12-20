module

public import SelbergDefinitions.Radial.Params
public import SelbergOrthogonality.Interpolation.Pieces

@[expose] public section

noncomputable section
open Real Set Filter Topology
namespace Selberg.Radial

theorem ev_lt {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h : f 0 < g 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < g t :=
  (tendsto_nhdsWithin_of_tendsto_nhds hf.tendsto).eventually_lt
    (tendsto_nhdsWithin_of_tendsto_nhds hg.tendsto) h

theorem base_params {d b : ℝ} (hd : 3 < d) (hb1 : 1 / d < b) (hb2 : 1 / (2 * (d - 2)) < b)
    (hb : b < 1 / 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 20 ∧ 1 + t < (d - 1) / 2 ∧ (1 + t) + 1 / (1 / 2 - t) < d ∧
      1 / 2 < (d - 2 * (1 + t)) * b ∧ 1 / d < 1 / 2 - t ∧
      (1 + t) * (1 + t) / d < 1 / 2 ∧
      -d / 2 + (1 + t) * (1 / (2 * (1 / 2 - t)) + (1 + t) / 2) < 0 ∧
      -d / 2 + 1 / 2 + (1 + t) * ((1 - 2 / d) / (2 * (1 / 2 - t)) + (1 + t) / 2) < 0 ∧
      t * ((1 + t) + 2 / (1 / 2 - t) + 2 * b * (1 + t)) < ((d - 2 * (1 + t)) * b - 1 / 2) / 2 := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb1
  have e1 := ev_lt (f := fun t => t) (g := fun _ => 1 / 20) (by fun_prop) (by fun_prop) (by norm_num)
  have e2 := ev_lt (f := fun t => 1 + t) (g := fun _ => (d - 1) / 2) (by fun_prop) (by fun_prop)
    (by norm_num; linarith)
  have e3 := ev_lt (f := fun t => (1 + t) + 1 / (1 / 2 - t)) (g := fun _ => d)
    (by fun_prop (disch := norm_num)) (by fun_prop) (by norm_num; linarith)
  have e4 := ev_lt (f := fun _ => 1 / 2) (g := fun t => (d - 2 * (1 + t)) * b)
    (by fun_prop) (by fun_prop) (by
      have h : 1 / (2 * (d - 2)) * (2 * (d - 2)) < b * (2 * (d - 2)) :=
        mul_lt_mul_of_pos_right hb2 (by linarith)
      rw [one_div_mul_cancel (by linarith)] at h
      norm_num; nlinarith)
  have e5 := ev_lt (f := fun _ => 1 / d) (g := fun t => 1 / 2 - t) (by fun_prop) (by fun_prop)
    (by
      norm_num
      rw [inv_lt_comm₀ hd0 (by norm_num)]; norm_num; linarith)
  have e6 := ev_lt (f := fun t => (1 + t) * (1 + t) / d) (g := fun _ => 1 / 2) (by fun_prop)
    (by fun_prop) (by
      norm_num
      rw [inv_lt_comm₀ hd0 (by norm_num)]; norm_num; linarith)
  have e7 := ev_lt (f := fun t => -d / 2 + (1 + t) * (1 / (2 * (1 / 2 - t)) + (1 + t) / 2))
    (g := fun _ => 0) (by fun_prop (disch := norm_num)) (by fun_prop) (by norm_num; linarith)
  have e8 := ev_lt
    (f := fun t => -d / 2 + 1 / 2 + (1 + t) * ((1 - 2 / d) / (2 * (1 / 2 - t)) + (1 + t) / 2))
    (g := fun _ => 0) (by fun_prop (disch := norm_num)) (by fun_prop) (by
      norm_num
      have : -d / 2 + 1 / 2 + (1 - 2 / d + 1 / 2) = -(d - 2) ^ 2 / (2 * d) := by
        field_simp; ring
      rw [this]
      have : 0 < (d - 2) ^ 2 / (2 * d) := by
        have : 0 < (d - 2) ^ 2 := by nlinarith
        positivity
      rw [neg_div]
      linarith)
  have e9 := ev_lt (f := fun t => t * ((1 + t) + 2 / (1 / 2 - t) + 2 * b * (1 + t)))
    (g := fun t => ((d - 2 * (1 + t)) * b - 1 / 2) / 2) (by fun_prop (disch := norm_num))
    (by fun_prop) (by
      norm_num
      have h : 1 / (2 * (d - 2)) * (2 * (d - 2)) < b * (2 * (d - 2)) :=
        mul_lt_mul_of_pos_right hb2 (by linarith)
      rw [one_div_mul_cancel (by linarith)] at h
      nlinarith)
  obtain ⟨t, ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    (((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi (0:ℝ)).and (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and
      (e8.and e9)))))))))).exists
  exact ⟨t, ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

open Selberg.Interpolation

theorem grid_point {d b c1 η0 u0 u δ : ℝ} (hd : 0 < d) (hb0 : 0 < b) (hb : b < 1 / 2)
    (hc1 : 1 < c1) (hη : 0 < η0) (hu0 : 0 < u0) (hu : u0 ≤ u) (_hu1 : u ≤ 1)
    (hcd : c1 + 1 / u0 < d) (hm : 0 < (d - 2 * c1) * b - 1 / 2)
    (hη9 : η0 * (c1 + 2 / u0 + 2 * b * c1) < ((d - 2 * c1) * b - 1 / 2) / 2)
    (hδ : δ = ((d - 2 * c1) * b - 1 / 2) / (4 * (d + 2 * (1 + η0) / u0))) {x : ℝ}
    (hx : x ∈ Icc (b - δ) (1 - b + δ)) :
    1 - d * (1 - x) + (1 + η0) * ((1 + min 1 (c1 * u) - 2 * x) / u) < 1 / 2 := by
  set m := (d - 2 * c1) * b - 1 / 2 with hmdef
  have hupos : 0 < u := lt_of_lt_of_le hu0 hu
  have hden : 0 < d + 2 * (1 + η0) / u0 := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδd : δ * (d + 2 * (1 + η0) / u0) = m / 4 := by rw [hδ]; field_simp
  set f : ℝ → ℝ := fun x => 1 - d * (1 - x) + (1 + η0) * ((1 + min 1 (c1 * u) - 2 * x) / u)
  have hρ1 : min 1 (c1 * u) ≤ 1 := min_le_left _ _
  have hρc : min 1 (c1 * u) ≤ c1 * u := min_le_right _ _
  have hF1 : (min 1 (c1 * u) - 1 + 2 * b) / u ≤ 2 * b * c1 := by
    rw [div_le_iff₀ hupos]
    rcases le_total 1 (c1 * u) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hx1 : f (1 - b + δ) < 1 / 2 := by
    simp only [f]
    have e : (1 + min 1 (c1 * u) - 2 * (1 - b + δ)) / u =
        (min 1 (c1 * u) - 1 + 2 * b) / u - 2 * δ / u := by field_simp; ring
    rw [e]
    have h2 : 0 ≤ 2 * δ / u := by positivity
    have h3 : (1 + η0) * ((min 1 (c1 * u) - 1 + 2 * b) / u - 2 * δ / u) ≤ (1 + η0) * (2 * b * c1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    have h4 : d * δ ≤ m / 4 := by
      have : d * δ ≤ δ * (d + 2 * (1 + η0) / u0) := by
        have : 0 ≤ δ * (2 * (1 + η0) / u0) := by positivity
        nlinarith
      linarith
    have h5 : η0 * (2 * b * c1) ≤ η0 * (c1 + 2 / u0 + 2 * b * c1) := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      have : 0 ≤ c1 + 2 / u0 := by positivity
      linarith
    nlinarith
  have hx0 : f (b - δ) < 1 / 2 := by
    simp only [f]
    have e1 : (1 + min 1 (c1 * u) - 2 * (b - δ)) / u ≤ c1 + (1 - 2 * b + 2 * δ) / u0 := by
      have : (1 + min 1 (c1 * u) - 2 * (b - δ)) / u = min 1 (c1 * u) / u + (1 - 2 * b + 2 * δ) / u := by
        field_simp; ring
      rw [this]
      have h1 : min 1 (c1 * u) / u ≤ c1 := by rw [div_le_iff₀ hupos]; linarith
      have h2 : (1 - 2 * b + 2 * δ) / u ≤ (1 - 2 * b + 2 * δ) / u0 :=
        div_le_div_of_nonneg_left (by linarith) hu0 hu
      linarith
    have e2 : (1 + η0) * ((1 + min 1 (c1 * u) - 2 * (b - δ)) / u) ≤
        (1 + η0) * (c1 + (1 - 2 * b + 2 * δ) / u0) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have e3 : (1 + η0) * (c1 + (1 - 2 * b + 2 * δ) / u0) =
        (c1 + (1 - 2 * b) / u0) + η0 * (c1 + (1 - 2 * b) / u0) + δ * (2 * (1 + η0) / u0) := by
      field_simp; ring
    have e4 : 1 - d * (1 - (b - δ)) + (c1 + (1 - 2 * b) / u0) =
        1 / 2 - m + (1 - 2 * b) * (c1 + 1 / u0 - d) - d * δ := by
      simp only [m]; field_simp; ring
    have e5 : (1 - 2 * b) * (c1 + 1 / u0 - d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have e6 : η0 * (c1 + (1 - 2 * b) / u0) ≤ η0 * (c1 + 2 / u0 + 2 * b * c1) := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      have : (1 - 2 * b) / u0 ≤ 2 / u0 := div_le_div_of_nonneg_right (by linarith) hu0.le
      have : 0 ≤ 2 * b * c1 := by positivity
      linarith
    have e7 : δ * (2 * (1 + η0) / u0) ≤ m / 4 := by
      have : 0 ≤ d * δ := by positivity
      nlinarith
    have hdδ : 0 ≤ d * δ := by positivity
    linarith
  have hslope : ∀ y, f y - f (1 - b + δ) = (y - (1 - b + δ)) * (d - 2 * (1 + η0) / u) := by
    intro y; simp only [f]; field_simp; ring
  rcases le_total 0 (d - 2 * (1 + η0) / u) with hs | hs
  · have := hslope x
    have : (x - (1 - b + δ)) * (d - 2 * (1 + η0) / u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hs
    show f x < 1 / 2
    linarith
  · have h1 := hslope x
    have h2 := hslope (b - δ)
    have : (x - (b - δ)) * (d - 2 * (1 + η0) / u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) hs
    show f x < 1 / 2
    nlinarith

theorem exists_grid {d b : ℝ} (hd : 3 < d) (hb1 : 1 / d < b) (hb2 : 1 / (2 * (d - 2)) < b)
    (hb : b < 1 / 2) : Nonempty (GridParams d b) := by
  classical
  obtain ⟨t, ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := base_params hd hb1 hb2 hb
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := lt_trans (by positivity) hb1
  set c1 := 1 + t
  set u0 := 1 / 2 - t
  have hu0 : 0 < u0 := by simp only [u0]; linarith
  set r := (3 + c1) / 4
  have hr1 : 1 < r := by simp only [r, c1]; linarith
  have hr2 : r < (1 + c1) / 2 := by simp only [r, c1]; linarith
  have hrc : r < c1 := by simp only [r, c1]; linarith
  have hex : ∃ i : ℕ, 1 < c1 * (u0 * r ^ i) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (c1 * u0)) hr1
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  set M := Nat.find hex
  set η0 := t
  set kR : ℝ := max ((d - 1) / 2) (((1 + η0) / u0 + 3) / η0)
  set k : ℕ := ⌈kR⌉₊ + 2
  have hkR : kR + 1 < (k : ℝ) := by
    simp only [k]; push_cast
    have := Nat.le_ceil kR
    linarith
  have hk2 : 2 ≤ k := by simp only [k]; omega
  have hkpos : (0:ℝ) < k := by positivity
  have hmono : StrictMono (fun i : ℕ => u0 * r ^ i) := fun i j hij =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr1 hij) hu0
  let D : Levels :=
    { k := k
      two_le := hk2
      c := 1 / (24 * k)
      c_pos := by positivity
      c_lt := by
        apply one_div_lt_one_div_of_lt (by positivity)
        linarith
      M := M
      u := fun i => u0 * r ^ i
      mono := hmono
      nonneg := by simp only [pow_zero, mul_one]; linarith
      first := by simp only [pow_zero, mul_one, u0]; linarith
      last := by
        show u0 * r ^ M < 1
        rcases Nat.eq_zero_or_pos M with h0 | hpos
        · rw [h0, pow_zero, mul_one]; simp only [u0]; linarith
        · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
          push Not at hmin
          have e : M - 1 + 1 = M := Nat.sub_add_cancel hpos
          have : u0 * r ^ M = u0 * r ^ (M - 1) * r := by
            rw [← e, pow_succ]; simp only [e]; ring
          rw [this]
          have hc0 : 0 < c1 := by simp only [c1]; linarith
          have : u0 * r ^ (M - 1) ≤ 1 / c1 := by
            rw [le_div_iff₀ hc0]; linarith
          calc u0 * r ^ (M - 1) * r ≤ 1 / c1 * r := by gcongr
            _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one hc0]; exact hrc }
  have hu0D : D.u 0 = u0 := by simp [D]
  have hcd : c1 + 1 / u0 < d := h3
  have hm : 0 < (d - 2 * c1) * b - 1 / 2 := by linarith
  set δ := ((d - 2 * c1) * b - 1 / 2) / (4 * (d + 2 * (1 + η0) / u0))
  refine ⟨{
    D := D
    c1 := c1
    η0 := η0
    δ := δ
    c1_gt := (by simp only [c1]; linarith)
    c1_lt := h2
    u0_ge := (by rw [hu0D]; simp only [u0]; linarith)
    u0_inv := (by rw [hu0D]; exact h5)
    step := fun i _ => (by
      show 2 * (u0 * r ^ (i + 1)) - u0 * r ^ i < c1 * (u0 * r ^ i)
      have hp : 0 < u0 * r ^ i := by positivity
      rw [pow_succ]
      nlinarith)
    top := Nat.find_spec hex
    η0_pos := ht
    δ_pos := (by positivity)
    k_gt := (by
      have := le_max_left ((d - 1) / 2) (((1 + η0) / u0 + 3) / η0)
      simp only [D]; linarith)
    k_eta := (by
      rw [hu0D]
      have := le_max_right ((d - 1) / 2) (((1 + η0) / u0 + 3) / η0)
      have h' : ((1 + η0) / u0 + 3) / η0 < (k : ℝ) := by linarith
      rw [div_lt_iff₀ ht] at h'
      simpa [D] using h')
    grid := fun i hi x hx => (by
      have hu : u0 ≤ D.u i := by
        rw [← hu0D]; exact D.mono.monotone (Nat.zero_le i)
      have hu1 : D.u i ≤ 1 := by
        have : D.u i ≤ D.u D.M := D.mono.monotone hi
        linarith [D.last]
      exact grid_point hd0 hb0 hb (by simp only [c1]; linarith) ht hu0 hu hu1 hcd hm
        (by simpa [c1, u0] using h9) rfl hx)
    margin1 := (by simpa [c1, η0] using h6)
    margin2 := fun v hv => (by
      rw [hu0D]
      have e : -d / 2 + v / 2 + (1 + η0) * ((1 - 2 * v / d) / (2 * u0) + c1 / 2) =
          (1 - v) * (-d / 2 + (1 + t) * (1 / (2 * (1 / 2 - t)) + (1 + t) / 2)) +
          v * (-d / 2 + 1 / 2 + (1 + t) * ((1 - 2 / d) / (2 * (1 / 2 - t)) +
            (1 + t) / 2)) := by
        simp only [η0, c1, u0]
        field_simp
        ring
      rw [e]
      set E0 := -d / 2 + (1 + t) * (1 / (2 * (1 / 2 - t)) + (1 + t) / 2)
      set E1 := -d / 2 + 1 / 2 + (1 + t) * ((1 - 2 / d) / (2 * (1 / 2 - t)) + (1 + t) / 2)
      have e2 : (1 - v) * E0 + v * E1 = E0 + v * (E1 - E0) := by ring
      rw [e2]
      rcases le_total E0 E1 with h | h
      · have : v * (E1 - E0) ≤ 1 * (E1 - E0) := mul_le_mul_of_nonneg_right hv.2 (by linarith)
        linarith
      · have : v * (E1 - E0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.1 (by linarith)
        linarith) }⟩

end Selberg.Radial
