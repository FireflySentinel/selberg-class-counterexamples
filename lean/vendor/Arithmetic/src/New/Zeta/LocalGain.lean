module

public import New.Lift.Height.DigitPoints

@[expose] public section

open Function Discrete CatZeroCone NumberField IsDedekindDomain ModP
open scoped NNReal RealInnerProductSpace

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {α : Type}

def NearHeightLE (r : ℝ) (x : X) (D : ℝ) : Prop := ∀ Λ, lipschitzHeight Λ x ≤ D + Λ * r

abbrev HeightLE (x : X) (D : ℝ) : Prop := NearHeightLE 0 x D

theorem heightLE_zero : HeightLE (0 : X) 0 := fun _ => lipschitzHeight_zero.trans_le (by simp)

theorem heightLE_info_zero (Z : SampleSpace → α) : HeightLE (info X Z) 0 :=
  fun _ => by simp [lipschitzHeight_info]

theorem heightLE_oppositeInfo_zero (Z : SampleSpace → α) : HeightLE (oppositeInfo X Z) 0 :=
  fun _ => by simp [lipschitzHeight_oppositeInfo]

namespace NearHeightLE

variable {x x' : X} {D D' r r' : ℝ} (h : NearHeightLE r x D)
include h

theorem mono (hr : r ≤ r') (hD : D ≤ D') : NearHeightLE r' x D' := fun Λ => by grw [h Λ, hr, hD]

theorem of_dist_le (near : dist x x' ≤ r') : NearHeightLE (r + r') x' D := fun Λ => by
  grw [lipschitzHeight_le_add_dist (y := x), h Λ, dist_comm, near, mul_add, add_assoc]

theorem smul (c : ℝ≥0) : NearHeightLE (c * r) (c • x) (c * D) := fun Λ => by
  grw [lipschitzHeight_smul, h Λ, mul_add, mul_left_comm]

theorem coneAdd (h' : NearHeightLE r' x' D') : NearHeightLE (r + r') (x ∔ x') (D + D') :=
  fun Λ => by grw [lipschitzHeight_coneAdd_le, h Λ, h' Λ, mul_add, add_add_add_comm]

theorem coneAdd_smul {o : X} (free : HeightLE o 0) (c : ℝ≥0) : NearHeightLE r (x ∔ c • o) D := by
  simpa using h.coneAdd (free.smul c)

theorem condProj (Z : SampleSpace → α) : NearHeightLE r (condProj Z x) D :=
  fun Λ => (lipschitzHeight_condProj_le x).trans (h Λ)

end NearHeightLE

variable {ι : Type} [Fintype ι] {S : Finset (HeightOneSpectrum (𝓞 L))} {Λ₀ R : ℝ}

theorem nearHeightLE_coneSum_sub_gain {z : ι → X} {D r : ι → ℝ}
    (hz : ∀ i, NearHeightLE (r i) (z i) (D i))
    {o : X} (free : HeightLE o 0) {gain : HeightOneSpectrum (𝓞 L) → ℝ}
    (hΛ₀ : (∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm) * R ≤ Λ₀) (test : ∀ 𝔭 ∈ S, ∃ u, ‖u‖ ≤ R ∧
      gain 𝔭 + 𝔭.pairing.pair (coneSum .univ z ∔ o) u ≤
        ∑ i, 𝔭.pairing.pair (z i) u + 𝔭.pairing.pair o u) :
    NearHeightLE (∑ i, r i) (coneSum .univ z ∔ o)
      (∑ i, (D i + 2 * (Λ₀ * r i)) - ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭) := by
  choose! x norm_le gain_le using test
  let b (u) := ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * 𝔭.pairing.pair u (x 𝔭)
  have nonneg (𝔭 : HeightOneSpectrum (𝓞 L)) := 𝔭.normalizedLogNorm_pos.le
  have norm_b : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ Λ₀ := by
    grw [← hΛ₀, Finset.sum_mul]
    exact Finset.sum_le_sum fun 𝔭 h𝔭 => mul_le_mul_of_nonneg_left (norm_le 𝔭 h𝔭) (nonneg 𝔭)
  lift Λ₀ to ℝ≥0 using norm_b.trans' <| Finset.sum_nonneg fun 𝔭 _ =>
    mul_nonneg (nonneg 𝔭) (CatZeroCone.norm_nonneg _)
  have moved : IsLocalSum Λ₀ b := ⟨S, x, norm_b, rfl⟩
  set w := coneSum .univ z ∔ o
  have gains : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭 + b w ≤ ∑ i, b (z i) + b o := by
    simp only [b, Finset.sum_comm (s := .univ (α := ι)), ← Finset.mul_sum,
      ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun 𝔭 h𝔭 => mul_le_mul_of_nonneg_left (gain_le 𝔭 h𝔭) (nonneg 𝔭)
  intro Λ
  have subadditive := calc lipschitzHeight Λ w - b w
    _ ≤ lipschitzHeight (Λ + Λ₀) w b := moved.sub_le_lipschitzHeight
    _ ≤ ∑ i, lipschitzHeight (Λ + Λ₀) (z i) b + lipschitzHeight (Λ + Λ₀) o b := by
        grw [lipschitzHeight_coneAdd_le, lipschitzHeight_coneSum_le]
    _ ≤ ∑ i, (D i + (Λ + 2 * Λ₀) * r i - b (z i)) - b o := by
        grw [moved.lipschitzHeight_le_sub, moved.lipschitzHeight_le_sub, (hz · _), free _]
        simp [sub_eq_add_neg]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at subadditive ⊢
  linarith

theorem NearHeightLE.sub_gain_of_condProj {y u q : X} {r D W c : ℝ} (h : NearHeightLE r y D)
    (free : HeightLE u 0) (hW : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm = W)
    (le : ∀ 𝔭 ∈ S, c ≤ 𝔭.pairing.pair y u) {Z : SampleSpace → α}
    (projected : ∀ s : ℝ≥0, ModP.condProj Z (s • y ∔ u) = s • q) :
    NearHeightLE r q (D + 2 * (W * ‖u‖ * r) - W * (c - ⟪y, u⟫)) := by
  intro Λ
  let g (s : ℝ) := c - ⟪y, u⟫ - s * ‖y‖ ^ 2 / 2
  suffices ∀ s > 0, lipschitzHeight Λ q ≤ D + 2 * (W * ‖u‖ * r) - W * g s + Λ * r by
    simpa [g] using le_apply_zero this
  intro s pos
  lift s to ℝ≥0 using pos.le
  let β (𝔭 : HeightOneSpectrum (𝓞 L)) := (𝔭.pairing (X := X)).pair
  have gain (𝔭) (h𝔭 : 𝔭 ∈ S) : s * g s + β 𝔭 (s • y ∔ u) u ≤ β 𝔭 (s • y) u + β 𝔭 u u := by
    have parallel : β 𝔭 (s • y ∔ u) u ≤ β 𝔭 u u + (s * ⟪y, u⟫ + (s * ‖y‖) ^ 2 / 2) := by
      simpa only [one_mul, CatZeroCone.norm_smul, CatZeroCone.inner_smul_left] using
        𝔭.pairing.pair_coneAdd_le (s • y) u
    have homogeneous : β 𝔭 (s • y) u = s * β 𝔭 y u := 𝔭.pairing.smul_left ..
    linear_combination parallel - homogeneous + (s : ℝ) * le 𝔭 h𝔭
  have bound := nearHeightLE_coneSum_sub_gain (ι := Unit) (fun _ => h.smul s) free le_rfl
    fun 𝔭 h𝔭 => ⟨u, le_rfl, by simpa using gain 𝔭 h𝔭⟩
  have scaled : s * lipschitzHeight Λ q ≤
      s * D + 2 * (W * ‖u‖ * (s * r)) - W * (s * g s) + Λ * (s * r) := by
    simpa [projected, lipschitzHeight_smul, ← Finset.sum_mul, hW] using bound.condProj Z Λ
  exact le_of_mul_le_mul_left (by linear_combination scaled) pos

def houseBall (q : ℝ) (R : Subring (𝓞 L) := ⊤) : Set (ι → 𝓞 L) :=
  {x | ∀ i, house (x i : L) ≤ q ∧ x i ∈ R}

variable {R : Subring (𝓞 L)}

omit [Fintype ι] in
@[gcongr] theorem houseBall_subset {q q' : ℝ} (le : q ≤ q') :
    (houseBall q R : Set (ι → 𝓞 L)) ⊆ houseBall q' R :=
  fun _ small i => (small i).imp_left (·.trans le)

omit [Fintype ι] in
theorem intCast_mem_houseBall {q : ℝ} {A : ι → ℤ} (le : ∀ k, |(A k : ℝ)| ≤ q) :
    Int.cast ∘ A ∈ houseBall (L := L) q R :=
  fun k => ⟨by simpa using le k, intCast_mem R _⟩

variable (X) in

def NearHeightLEOn (r : ℝ) (B : Set (ι → 𝓞 L)) (a : ι → DigitProfile) (D : ℝ) : Prop :=
  ∀ V : SampleSpace → ι → 𝓞 L, (∀ o, V o ∈ B) → HasFullNorm X a V →
    NearHeightLE r (X.digitPoint a V) D

variable {a : ι → DigitProfile} {D r : ℝ}

theorem NearHeightLEOn.mono {B B' D' r'} (h : NearHeightLEOn X r B a D)
    (hr : r ≤ r') (hB : B' ⊆ B) (hD : D ≤ D') : NearHeightLEOn X r' B' a D' :=
  fun V mem detached => (h V (hB <| mem ·) detached).mono hr hD

theorem NearHeightLEOn.of_comp {ι' : Type} [Fintype ι'] {q b}
    (h : NearHeightLEOn X r (houseBall q R) b D) (e : ι' ↪ ι) (eq : ∀ k, b k = a (e k))
    (off : ∀ k ∉ Set.range e, a k = 0) : NearHeightLEOn X r (houseBall q R) a D := by
  obtain rfl := funext eq
  intro V mem detached
  rw [← X.digitPoint_comp e detached.dependsOnFinite off]
  exact h _ (fun o _ => mem o _) (detached.comp_of_le e.injective le_rfl)

end FiltrationCone
