module

public import SelbergDefinitions.Radial.Prime
public import SelbergOrthogonality.Radial.Transform

@[expose] public section

noncomputable section
open Real Set Matrix
namespace Selberg.Radial

theorem rpow_mvt {θ x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Ioo x y, y ^ θ - x ^ θ = θ * c ^ (θ - 1) * (y - x) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ θ) (fun t => θ * t ^ (θ - 1)) hxy
    (fun t ht => (continuousAt_rpow_const _ _ (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt)
    (fun t ht => hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne'))
  refine ⟨c, hc, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hxy).ne']

theorem rpow_sub_ge {θ x y : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    θ * y ^ (θ - 1) * (y - x) ≤ y ^ θ - x ^ θ := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, h⟩ := rpow_mvt (θ := θ) hx hlt
  rw [h]
  have : y ^ (θ - 1) ≤ c ^ (θ - 1) :=
    rpow_le_rpow_of_nonpos (hx.trans hc.1) hc.2.le (by linarith)
  have hyx : 0 ≤ y - x := by linarith
  gcongr

theorem rpow_sub_le {θ x y : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    y ^ θ - x ^ θ ≤ θ * x ^ (θ - 1) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, h⟩ := rpow_mvt (θ := θ) hx hlt
  rw [h]
  have : c ^ (θ - 1) ≤ x ^ (θ - 1) := rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)
  have hyx : 0 ≤ y - x := by linarith
  gcongr

theorem rad_sub {d Q x y : ℝ} (hQ : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rad d Q y - rad d Q x = (y ^ (1/d) - x ^ (1/d)) / Q ^ (1/d) := by
  unfold rad
  rw [div_rpow hy hQ.le, div_rpow hx hQ.le, sub_div]

theorem mem_Jset {k : ℕ} {a Y : ℝ} {r p : ℕ} :
    p ∈ Jset k a Y r ↔ p.Prime ∧ third' k a Y r ≤ p ∧ (p:ℝ) < third' k a Y r + Y / (3 * k) := by
  unfold Jset
  rw [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

theorem Jset_bounds {k : ℕ} (hk : 0 < k) {a Y : ℝ} (hY : 0 < Y) {r p : ℕ} (hr : r < k)
    (hp : p ∈ Jset k a Y r) : a < p ∧ (p:ℝ) < a + Y := by
  obtain ⟨-, h1, h2⟩ := mem_Jset.mp hp
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr' : (r:ℝ) + 1 ≤ k := by exact_mod_cast hr
  unfold third' at h1 h2
  constructor
  · have : 0 < Y / (3 * k) := by positivity
    have : 0 ≤ r * Y / k := by positivity
    linarith
  · have e : (r:ℝ) * Y / k + Y / (3 * k) + Y / (3 * k) < Y := by
      rw [show (r:ℝ) * Y / k + Y / (3 * k) + Y / (3 * k) = (3 * r + 2) * Y / (3 * k) by
        field_simp; ring, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

theorem Jset_sep {k : ℕ} (hk : 0 < k) {a Y : ℝ} (hY : 0 < Y) {r r' p p' : ℕ} (hrr : r ≠ r')
    (hp : p ∈ Jset k a Y r) (hp' : p' ∈ Jset k a Y r') : Y / (3 * k) ≤ |(p:ℝ) - p'| := by
  obtain ⟨-, h1, h2⟩ := mem_Jset.mp hp
  obtain ⟨-, h1', h2'⟩ := mem_Jset.mp hp'
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold third' at h1 h2 h1' h2'
  rcases Nat.lt_or_gt_of_ne hrr with h | h
  · have : (r:ℝ) + 1 ≤ r' := by exact_mod_cast h
    have e : Y / k ≤ r' * Y / k - r * Y / k := by
      rw [← sub_div, div_le_div_iff_of_pos_right hk']; nlinarith
    rw [abs_sub_comm, abs_of_nonneg (by
      have : Y / (3 * k) ≤ Y / k := div_le_div_of_nonneg_left hY.le hk' (by linarith)
      linarith)]
    have : Y / (3 * k) + Y / (3 * k) + Y / (3 * k) = Y / k := by field_simp; ring
    linarith
  · have : (r':ℝ) + 1 ≤ r := by exact_mod_cast h
    have e : Y / k ≤ r * Y / k - r' * Y / k := by
      rw [← sub_div, div_le_div_iff_of_pos_right hk']; nlinarith
    rw [abs_of_nonneg (by
      have : Y / (3 * k) ≤ Y / k := div_le_div_of_nonneg_left hY.le hk' (by linarith)
      linarith)]
    have : Y / (3 * k) + Y / (3 * k) + Y / (3 * k) = Y / k := by field_simp; ring
    linarith

theorem mem_pcell {k : ℕ} (hk : 0 < k) {a b a' Y : ℝ} (hY : 0 < Y) {p : ℕ}
    (hp : p ∈ (pcell k a b a' Y).S) : ∃ r < k, p ∈ Jset k a' Y r ∧ p.Prime ∧
      a' < p ∧ (p:ℝ) < a' + Y := by
  obtain ⟨r, hr, hp⟩ := Finset.mem_biUnion.mp hp
  have hr' := Finset.mem_range.mp hr
  exact ⟨r, hr', hp, (mem_Jset.mp hp).1, Jset_bounds hk hY hr' hp⟩

theorem pcell_good (k : ℕ) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ {d Q a b a' Y : ℝ} {m : ℕ}, 0 < d → 0 < Q → 0 ≤ a → a ≤ a' → 0 < Y →
      a' + Y ≤ b → 1 ≤ m → (∀ r < k, m ≤ (Jset k a' Y r).card) →
      (∀ x y : ℝ, a' ≤ x → x ≤ y → y ≤ a' + Y → Y / (3 * k) ≤ y - x →
        δ * (rad d Q b - rad d Q a) ≤ rad d Q y - rad d Q x) →
      (pcell k a b a' Y).Good d Q k (m * c) := by
  obtain ⟨c, hc, hML⟩ := MM_lower k hδ
  refine ⟨c, hc, fun {d Q a b a' Y m} hd hQ ha haa hY hb hm1 hm hsep => ?_⟩
  have hab : a < b := by linarith
  have hmem : ∀ p ∈ (pcell k a b a' Y).S, a < p ∧ (p:ℝ) ≤ b := fun p hp => by
    obtain ⟨-, -, -, -, h1, h2⟩ := mem_pcell hk hY hp
    exact ⟨by linarith, by linarith⟩
  have hrab := Cell.rad_strict hd hQ ha hab
  refine ⟨ha, hab, hmem, by positivity, fun y => ?_⟩
  refine hML m (fun q => (pcell k a b a' Y).tr d Q (rad d Q q)) (pcell k a b a' Y).S
    (fun r => Jset k a' Y r) (fun r p hp => Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr r.2, hp⟩)
    (fun r => hm r r.2) (fun p hp => ?_) (fun r r' hrr p hp p' hp' => ?_) y
  · have h := hmem p hp
    have h1 := Cell.rad_mono hd hQ ha h.1.le
    have h2 := Cell.rad_mono hd hQ (ha.trans h.1.le) h.2
    unfold Cell.tr
    constructor
    · exact div_nonneg (by simp only [pcell]; linarith) (by simp only [pcell]; linarith)
    · rw [div_le_one (by simp only [pcell]; linarith)]; simp only [pcell] at h1 h2 ⊢; linarith
  · have hΔ : 0 < rad d Q b - rad d Q a := by linarith
    have e : (pcell k a b a' Y).tr d Q (rad d Q p) - (pcell k a b a' Y).tr d Q (rad d Q p') =
        (rad d Q p - rad d Q p') / (rad d Q b - rad d Q a) := by
      unfold Cell.tr; simp only [pcell]; field_simp; ring
    rw [e, abs_div, abs_of_pos hΔ, le_div_iff₀ hΔ]
    have hsp := Jset_sep hk hY (fun h => hrr (Fin.ext h)) hp hp'
    have hb1 := Jset_bounds hk hY r.2 hp
    have hb2 := Jset_bounds hk hY r'.2 hp'
    rcases le_total (p:ℝ) p' with h | h
    · rw [abs_of_nonpos (by linarith), neg_sub] at hsp
      have := hsep p p' hb1.1.le h hb2.2.le hsp
      rw [abs_of_nonpos (by linarith [Cell.rad_mono hd hQ (Nat.cast_nonneg p) h]), neg_sub]
      exact this
    · rw [abs_of_nonneg (by linarith)] at hsp
      have := hsep p' p hb2.1.le h hb1.2.le hsp
      rw [abs_of_nonneg (by linarith [Cell.rad_mono hd hQ (Nat.cast_nonneg p') h])]
      exact this

theorem sep_ord {d Q a Y : ℝ} {k : ℕ} (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < k) (ha : 0 < a)
    (hY : 0 < Y) (hYa : Y ≤ a) :
    ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ a + Y → Y / (3 * k) ≤ y - x →
      1 / (6 * k * d) * (rad d Q (a + Y) - rad d Q a) ≤ rad d Q y - rad d Q x := by
  intro x y hx hxy hy hsep
  have hd0 : 0 < d := by linarith
  set θ := 1 / d
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one hd0]; exact hd
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := ha.trans_le hx
  rw [rad_sub hQ ha.le (by linarith), rad_sub hQ hx0.le (by linarith)]
  have hq : 0 < Q ^ θ := rpow_pos_of_pos hQ _
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hq]
  have h1 := rpow_sub_ge hθ0 hθ1 hx0 hxy
  have h2 := rpow_sub_le hθ0 hθ1 ha (show a ≤ a + Y by linarith)
  have h3 : y ^ (θ - 1) ≥ (a + Y) ^ (θ - 1) := rpow_le_rpow_of_nonpos (by linarith) hy (by linarith)
  have h4 : (a + Y) ^ (θ - 1) ≥ (2 * a) ^ (θ - 1) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have h5 : (2 * a) ^ (θ - 1) ≥ a ^ (θ - 1) / 2 := by
    rw [mul_rpow (by norm_num) ha.le]
    have : (2:ℝ) ^ (θ - 1) ≥ 1 / 2 := by
      rw [show (1:ℝ)/2 = 2 ^ (-1:ℝ) by norm_num]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hap : 0 ≤ a ^ (θ - 1) := rpow_nonneg ha.le _
    nlinarith
  have hpa : 0 ≤ a ^ (θ - 1) := rpow_nonneg ha.le _
  have hd6 : 1 / (6 * k * d) ≤ 1 / (6 * k) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  calc 1 / (6 * k * d) * ((a + Y) ^ θ - a ^ θ)
      ≤ 1 / (6 * k) * (θ * a ^ (θ - 1) * (a + Y - a)) := by
        gcongr
        · have : 0 ≤ (a + Y) ^ θ - a ^ θ := by
            have := rpow_le_rpow ha.le (show a ≤ a + Y by linarith) hθ0
            linarith
          exact this
    _ = θ * (a ^ (θ - 1) / 2) * (Y / (3 * k)) := by field_simp; ring
    _ ≤ θ * y ^ (θ - 1) * (y - x) := by
        have : 0 ≤ θ * y ^ (θ - 1) := mul_nonneg hθ0 (rpow_nonneg (by linarith) _)
        gcongr
        linarith
    _ ≤ y ^ θ - x ^ θ := h1

theorem sep_init {d Q B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < k) (hB : 0 < B) :
    ∀ x y : ℝ, B / 2 ≤ x → x ≤ y → y ≤ B / 2 + B / 2 → B / 2 / (3 * k) ≤ y - x →
      1 / (6 * k * d) * (rad d Q B - rad d Q 0) ≤ rad d Q y - rad d Q x := by
  intro x y hx hxy hy hsep
  have hd0 : 0 < d := by linarith
  set θ := 1 / d
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one hd0]; exact hd
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  rw [rad_sub hQ le_rfl hB.le, rad_sub hQ hx0.le (by linarith)]
  have hq : 0 < Q ^ θ := rpow_pos_of_pos hQ _
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hq, zero_rpow (by positivity), sub_zero]
  have h1 := rpow_sub_ge hθ0 hθ1 hx0 hxy
  have h3 : y ^ (θ - 1) ≥ B ^ (θ - 1) := rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    (by linarith)
  have hBθ : B ^ θ = B ^ (θ - 1) * B := by
    rw [← rpow_add_one hB.ne']; ring_nf
  have hpB : 0 ≤ B ^ (θ - 1) := rpow_nonneg hB.le _
  calc 1 / (6 * k * d) * B ^ θ = θ * B ^ (θ - 1) * (B / 2 / (3 * k)) := by
        rw [hBθ]; simp only [θ]; field_simp; ring
    _ ≤ θ * y ^ (θ - 1) * (y - x) := by
        have : 0 ≤ θ * y ^ (θ - 1) := mul_nonneg hθ0 (rpow_nonneg (by linarith) _)
        gcongr
    _ ≤ y ^ θ - x ^ θ := h1

theorem wsum_sq {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hc : c.Good d Q k lam) {s : ℝ} (hs : s ∈ Icc (rad d Q c.a) (rad d Q c.b)) :
    (∑ p ∈ c.S, |c.wt d Q k p s|) ^ 2 ≤ c.S.card * (k / lam) := by
  have ht := Cell.tr_mem hd hQ hc hs
  exact AA_abs_sum hc.lam_pos hc.quad (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)

theorem wt_le {d Q : ℝ} {k : ℕ} {c : Cell} {lam : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hc : c.Good d Q k lam) {s : ℝ} (hs : s ∈ Icc (rad d Q c.a) (rad d Q c.b)) {p : ℕ}
    (hp : p ∈ c.S) : |c.wt d Q k p s| ≤ k / lam := by
  have ht := Cell.tr_mem hd hQ hc hs
  have hm := hc.mem p hp
  have hp' := Cell.tr_mem hd hQ hc ⟨Cell.rad_mono hd hQ hc.a_nonneg hm.1.le,
    Cell.rad_mono hd hQ (hc.a_nonneg.trans hm.1.le) hm.2⟩
  exact (AA_bounds hc.lam_pos hc.quad (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).2 p
    (abs_le.mpr ⟨by linarith [hp'.1], hp'.2⟩)

theorem wsum_le {d Q : ℝ} {k : ℕ} {c : Cell} {lam K : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hc : c.Good d Q k lam) (hK : c.S.card * (k / lam) ≤ K ^ 2) (hK0 : 0 ≤ K) {s : ℝ}
    (hs : s ∈ Icc (rad d Q c.a) (rad d Q c.b)) : ∑ p ∈ c.S, |c.wt d Q k p s| ≤ K := by
  have h := (wsum_sq hd hQ hc hs).trans hK
  have h0 : 0 ≤ ∑ p ∈ c.S, |c.wt d Q k p s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

theorem ker_ord {d : ℝ} {k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hξα : ξ ≤ (d-1)/2) (hαk : (d-1)/2 ≤ k) :
    ∃ C > 0, ∀ {Q : ℝ}, 0 < Q → ∀ {c : Cell} {lam K : ℝ}, c.Good d Q k lam →
      0 < rad d Q c.a → rad d Q c.b - rad d Q c.a ≤ 1 →
      (∀ s ∈ Icc (rad d Q c.a) (rad d Q c.b), ∑ p ∈ c.S, |c.wt d Q k p s| ≤ K) →
      ∀ s ∈ Icc (rad d Q c.a) (rad d Q c.b), ∀ t : ℝ,
        (1 + |t|) ^ ξ * |c.ker d Q k s t| ≤ (1 + K) * C * (2 ^ ξ *
          (rad d Q c.b - rad d Q c.a) ^ (-ξ) *
          ((rad d Q c.b - rad d Q c.a) / rad d Q c.a) ^ ((d-1)/2)) := by
  obtain ⟨C, hC, hb⟩ := Cell.ker_bound hd hk
  refine ⟨C, hC, fun {Q} hQ {c} {lam} {K} hc hra hΔ1 hK s hs t => ?_⟩
  have hd0 : 0 < d := by linarith
  have hΔ : 0 < rad d Q c.b - rad d Q c.a :=
    sub_pos.mpr (Cell.rad_strict hd0 hQ hc.a_nonneg hc.a_lt)
  have h1 := hb hQ hc hs t
  have h2 := Cell.sup_bound hk hξ hξα hαk hra hΔ hΔ1 (abs_nonneg t)
  have hW : 0 ≤ 1 + ∑ p ∈ c.S, |c.wt d Q k p s| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hX : 0 ≤ (1 + |t|) ^ ξ := by positivity
  calc (1 + |t|) ^ ξ * |c.ker d Q k s t|
      ≤ (1 + |t|) ^ ξ * ((1 + ∑ p ∈ c.S, |c.wt d Q k p s|) * C *
          ((1 + rad d Q c.a * |t|) ^ (-((d-1)/2)) *
            min 1 (((rad d Q c.b - rad d Q c.a) * |t|) ^ k))) := by gcongr
    _ = (1 + ∑ p ∈ c.S, |c.wt d Q k p s|) * C * ((1 + |t|) ^ ξ *
          ((1 + rad d Q c.a * |t|) ^ (-((d-1)/2)) *
            min 1 (((rad d Q c.b - rad d Q c.a) * |t|) ^ k))) := by ring
    _ ≤ (1 + K) * C * (2 ^ ξ * (rad d Q c.b - rad d Q c.a) ^ (-ξ) *
          ((rad d Q c.b - rad d Q c.a) / rad d Q c.a) ^ ((d-1)/2)) := by
        have hR : 0 ≤ 2 ^ ξ * (rad d Q c.b - rad d Q c.a) ^ (-ξ) *
            ((rad d Q c.b - rad d Q c.a) / rad d Q c.a) ^ ((d-1)/2) :=
          mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg hΔ.le _))
            (rpow_nonneg (div_nonneg hΔ.le hra.le) _)
        have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hK s hs)
        have hN : 0 ≤ (1 + |t|) ^ ξ * ((1 + rad d Q c.a * |t|) ^ (-((d-1)/2)) *
            min 1 (((rad d Q c.b - rad d Q c.a) * |t|) ^ k)) :=
          mul_nonneg hX (mul_nonneg (rpow_nonneg (by nlinarith [abs_nonneg t]) _)
            (le_min zero_le_one (pow_nonneg (mul_nonneg hΔ.le (abs_nonneg t)) _)))
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hK s hs]) hC.le) h2 hN
          (by positivity)

theorem weight_decay {r ξ α t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hξ : 0 ≤ ξ) (hξα : ξ ≤ α)
    (ht : 0 ≤ t) : (1 + t) ^ ξ * (1 + r * t) ^ (-α) ≤ r ^ (-ξ) := by
  have h1 : 1 + t ≤ (1 + r * t) / r := by
    rw [le_div_iff₀ hr]; nlinarith
  have hrt : 1 ≤ 1 + r * t := by nlinarith
  calc (1 + t) ^ ξ * (1 + r * t) ^ (-α) ≤ ((1 + r * t) / r) ^ ξ * (1 + r * t) ^ (-α) := by
        gcongr
    _ = r ^ (-ξ) * (1 + r * t) ^ (ξ - α) := by
        rw [div_rpow (by linarith) hr.le, rpow_neg hr.le, sub_eq_add_neg,
          rpow_add (by linarith)]
        field_simp
    _ ≤ r ^ (-ξ) * 1 := by
        gcongr
        exact rpow_le_one_of_one_le_of_nonpos hrt (by linarith)
    _ = r ^ (-ξ) := mul_one _

theorem ker_init {d : ℝ} {k : ℕ} (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) (hξα : ξ ≤ (d-1)/2) :
    ∃ C > 0, ∀ {Q : ℝ} {c : Cell} {K : ℝ}, 0 ≤ K →
      ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ p ∈ c.S, s / 2 ≤ rad d Q p ∧ rad d Q p ≤ 1) →
        ∑ p ∈ c.S, |c.wt d Q k p s| ≤ K → ∀ t : ℝ,
          (1 + |t|) ^ ξ * |c.ker d Q k s t| ≤ C * (1 + K) * s ^ (-ξ) := by
  obtain ⟨C0, hC0, h0⟩ := jker_deriv_bound hd 0
  refine ⟨C0 * 2 ^ ξ, by positivity, fun {Q} {c} {K} hK s hs hs1 hp hW t => ?_⟩
  have hα : 0 ≤ (d-1)/2 := hξ.trans hξα
  have hj : ∀ r, 0 < r → r ≤ 1 → (1 + |t|) ^ ξ * |jker d (r * t)| ≤ C0 * r ^ (-ξ) := by
    intro r hr hr1
    have := h0 (r * t)
    rw [iteratedDeriv_zero, abs_mul, abs_of_pos hr] at this
    calc (1 + |t|) ^ ξ * |jker d (r * t)| ≤ (1 + |t|) ^ ξ * (C0 * (1 + r * |t|) ^ (-((d-1)/2))) := by
          gcongr
      _ = C0 * ((1 + |t|) ^ ξ * (1 + r * |t|) ^ (-((d-1)/2))) := by ring
      _ ≤ C0 * r ^ (-ξ) := by gcongr; exact weight_decay hr hr1 hξ hξα (abs_nonneg t)
  have hsξ : 0 < s ^ (-ξ) := rpow_pos_of_pos hs _
  have hpb : ∀ p ∈ c.S, C0 * rad d Q p ^ (-ξ) ≤ C0 * 2 ^ ξ * s ^ (-ξ) := fun p hp' => by
    have h1 := hp p hp'
    calc C0 * rad d Q p ^ (-ξ) ≤ C0 * (s / 2) ^ (-ξ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith : (0:ℝ) < s / 2) h1.1
            (neg_nonpos.mpr hξ)) hC0.le
      _ = C0 * 2 ^ ξ * s ^ (-ξ) := by
          rw [div_rpow hs.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
          ring
  have hX : 0 ≤ (1 + |t|) ^ ξ := by positivity
  have hr : ∀ p ∈ c.S, 0 < rad d Q p := fun p hp' =>
    lt_of_lt_of_le (by linarith : (0:ℝ) < s / 2) (hp p hp').1
  have e1 : |jker d (s * t) - ∑ p ∈ c.S, c.wt d Q k p s * jker d (rad d Q p * t)| ≤
      |jker d (s * t)| + ∑ p ∈ c.S, |c.wt d Q k p s| * |jker d (rad d Q p * t)| :=
    (abs_sub _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun p _ => by rw [abs_mul]))) _)
  have e2 : ∑ p ∈ c.S, |c.wt d Q k p s| * ((1 + |t|) ^ ξ * |jker d (rad d Q p * t)|) ≤
      ∑ p ∈ c.S, |c.wt d Q k p s| * (C0 * 2 ^ ξ * s ^ (-ξ)) :=
    Finset.sum_le_sum fun p hp' => mul_le_mul_of_nonneg_left
      ((hj _ (hr p hp') (hp p hp').2).trans (hpb p hp')) (abs_nonneg _)
  have e3 : C0 * s ^ (-ξ) ≤ C0 * 2 ^ ξ * s ^ (-ξ) := by
    have : (1:ℝ) ≤ 2 ^ ξ := one_le_rpow (by norm_num) hξ
    calc C0 * s ^ (-ξ) = C0 * 1 * s ^ (-ξ) := by ring
      _ ≤ C0 * 2 ^ ξ * s ^ (-ξ) := by gcongr
  unfold Cell.ker
  calc (1 + |t|) ^ ξ * |jker d (s * t) - ∑ p ∈ c.S, c.wt d Q k p s * jker d (rad d Q p * t)|
      ≤ (1 + |t|) ^ ξ * (|jker d (s * t)| +
          ∑ p ∈ c.S, |c.wt d Q k p s| * |jker d (rad d Q p * t)|) :=
        mul_le_mul_of_nonneg_left e1 hX
    _ = (1 + |t|) ^ ξ * |jker d (s * t)| +
          ∑ p ∈ c.S, |c.wt d Q k p s| * ((1 + |t|) ^ ξ * |jker d (rad d Q p * t)|) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ C0 * 2 ^ ξ * s ^ (-ξ) + ∑ p ∈ c.S, |c.wt d Q k p s| * (C0 * 2 ^ ξ * s ^ (-ξ)) :=
        add_le_add ((hj s hs hs1).trans e3) e2
    _ ≤ C0 * 2 ^ ξ * s ^ (-ξ) + K * (C0 * 2 ^ ξ * s ^ (-ξ)) := by
        rw [← Finset.sum_mul]
        gcongr
    _ = C0 * 2 ^ ξ * (1 + K) * s ^ (-ξ) := by ring

end Selberg.Radial
