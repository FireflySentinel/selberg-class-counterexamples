module

public import SelbergOrthogonality.Automorphic.Reduce.SiegelBound
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.Reduce

variable {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

def zR (v : Fin n → ℤ) : Fin n → ℝ := fun i => (v i : ℝ)

theorem dot_orth {k : Matrix (Fin n) (Fin n) ℝ} (hk : k * kᵀ = 1) (x : Fin n → ℝ) :
    vecMul x k ⬝ᵥ vecMul x k = x ⬝ᵥ x := by
  rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hk, one_mulVec]

theorem dot_orth' {k : Matrix (Fin n) (Fin n) ℝ} (hk : k * kᵀ = 1) (x : Fin n → ℝ) :
    (kᵀ *ᵥ x) ⬝ᵥ (kᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [mulVec_transpose, dot_orth hk]

theorem one_le_sq_of_int {a : ℤ} (ha : a ≠ 0) : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ a ^ 2 := by
    have := sq_pos_of_ne_zero ha
    omega
  exact_mod_cast this

end Selberg.Automorphic.JPSS

namespace Selberg.Automorphic.Reduce.IwData

open Selberg.Automorphic.JPSS

variable {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

theorem Uinv_diag (h : IwData g U d k) (i : Fin n) : U⁻¹ i i = 1 := by
  have e := congrFun (congrFun (nonsing_inv_mul U h.isUnit_detU) i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at e
  · rw [h.diag, mul_one] at e
    simpa using e
  · intro p _ hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · rw [h.Uinv_lower i p hlt, zero_mul]
    · rw [h.lower p i hgt, mul_zero]
  · simp

theorem dot_vecMul (h : IwData g U d k) (x : Fin n → ℝ) :
    vecMul x g ⬝ᵥ vecMul x g = ∑ j, (vecMul x U j) ^ 2 * d j := by
  rw [h.eq, ← vecMul_vecMul, dot_orth h.orth, ← vecMul_vecMul]
  simp only [dotProduct, vecMul_diagonal]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (h.pos j).le, sq]

theorem dot_inv_mulVec (h : IwData g U d k) (x : Fin n → ℝ) :
    (g⁻¹ *ᵥ x) ⬝ᵥ (g⁻¹ *ᵥ x) = ∑ j, ((U⁻¹ *ᵥ x) j) ^ 2 / d j := by
  rw [h.inv_eq, ← mulVec_mulVec, ← mulVec_mulVec, dot_orth' h.orth]
  simp only [dotProduct, mulVec_diagonal]
  refine sum_congr rfl fun j _ => ?_
  have hs := (Real.sqrt_pos.mpr (h.pos j)).ne'
  conv_rhs => rw [← Real.mul_self_sqrt (h.pos j).le]
  field_simp

theorem d_last_le (h : IwData g U d k) (hn : 0 < n) {v : Fin n → ℤ} (hv : v ≠ 0) :
    d ⟨n - 1, by omega⟩ ≤ 4 ^ n * (vecMul (zR v) g ⬝ᵥ vecMul (zR v) g) := by
  classical
  have hne : (univ.filter fun i => v i ≠ 0).Nonempty := by
    by_contra hc
    apply hv
    funext i
    by_contra hi
    exact hc ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  set i₀ := (univ.filter fun i => v i ≠ 0).min' hne
  have hi₀ : v i₀ ≠ 0 := (mem_filter.mp ((univ.filter fun i => v i ≠ 0).min'_mem hne)).2
  have hbelow : ∀ i, i < i₀ → v i = 0 := by
    intro i hi
    by_contra hc
    exact absurd ((univ.filter fun i => v i ≠ 0).min'_le i (mem_filter.mpr ⟨mem_univ _, hc⟩))
      (not_le.mpr hi)
  have hcoord : vecMul (zR v) U i₀ = (v i₀ : ℝ) := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_eq_single i₀]
    · rw [h.diag, mul_one]; rfl
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · simp [zR, hbelow i hlt]
      · rw [h.lower i i₀ hgt, mul_zero]
    · simp
  rw [h.dot_vecMul]
  have h1 : (vecMul (zR v) U i₀) ^ 2 * d i₀ ≤ ∑ j, (vecMul (zR v) U j) ^ 2 * d j :=
    Finset.single_le_sum (f := fun j => (vecMul (zR v) U j) ^ 2 * d j)
      (fun j _ => mul_nonneg (sq_nonneg _) (h.pos j).le) (mem_univ _)
  have h2 : d ⟨n - 1, by omega⟩ ≤ 4 ^ n * d i₀ :=
    h.d_le (by rw [Fin.le_def]; dsimp only; omega)
  rw [hcoord] at h1
  have h3 := one_le_sq_of_int hi₀
  have h4 := h.pos i₀
  have h5 : d i₀ ≤ ∑ j, (vecMul (zR v) U j) ^ 2 * d j := (le_mul_of_one_le_left h4.le h3).trans h1
  calc d ⟨n - 1, by omega⟩ ≤ 4 ^ n * d i₀ := h2
    _ ≤ 4 ^ n * ∑ j, (vecMul (zR v) U j) ^ 2 * d j :=
        mul_le_mul_of_nonneg_left h5 (by positivity)

theorem inv_d_first_le (h : IwData g U d k) (hn : 0 < n) {w : Fin n → ℤ} (hw : w ≠ 0) :
    1 / d ⟨0, hn⟩ ≤ 4 ^ n * ((g⁻¹ *ᵥ zR w) ⬝ᵥ (g⁻¹ *ᵥ zR w)) := by
  classical
  have hne : (univ.filter fun i => w i ≠ 0).Nonempty := by
    by_contra hc
    apply hw
    funext i
    by_contra hi
    exact hc ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  set i₁ := (univ.filter fun i => w i ≠ 0).max' hne
  have hi₁ : w i₁ ≠ 0 := (mem_filter.mp ((univ.filter fun i => w i ≠ 0).max'_mem hne)).2
  have habove : ∀ i, i₁ < i → w i = 0 := by
    intro i hi
    by_contra hc
    exact absurd ((univ.filter fun i => w i ≠ 0).le_max' i (mem_filter.mpr ⟨mem_univ _, hc⟩))
      (not_le.mpr hi)
  have hcoord : (U⁻¹ *ᵥ zR w) i₁ = (w i₁ : ℝ) := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i₁]
    · rw [h.Uinv_diag, one_mul]; rfl
    · intro p _ hp
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · rw [h.Uinv_lower i₁ p hlt, zero_mul]
      · simp [zR, habove p hgt]
    · simp
  rw [h.dot_inv_mulVec]
  have h1 : ((U⁻¹ *ᵥ zR w) i₁) ^ 2 / d i₁ ≤ ∑ j, ((U⁻¹ *ᵥ zR w) j) ^ 2 / d j :=
    Finset.single_le_sum (f := fun j => ((U⁻¹ *ᵥ zR w) j) ^ 2 / d j)
      (fun j _ => div_nonneg (sq_nonneg _) (h.pos j).le) (mem_univ _)
  have h2 : d i₁ ≤ 4 ^ n * d ⟨0, hn⟩ := h.d_le (by rw [Fin.le_def]; dsimp only; omega)
  rw [hcoord] at h1
  have h3 := one_le_sq_of_int hi₁
  have h4 := h.pos i₁
  have h5 := h.pos ⟨0, hn⟩
  have h5 : 1 / d i₁ ≤ ∑ j, ((U⁻¹ *ᵥ zR w) j) ^ 2 / d j :=
    (div_le_div_of_nonneg_right h3 h4.le).trans h1
  have h7 : 1 / (4 ^ n * d ⟨0, hn⟩) ≤ 1 / d i₁ := one_div_le_one_div_of_le h4 h2
  have h9 : (0 : ℝ) < 4 ^ n := by positivity
  calc 1 / d ⟨0, hn⟩ = 4 ^ n * (1 / (4 ^ n * d ⟨0, hn⟩)) := by field_simp
    _ ≤ 4 ^ n * ∑ j, ((U⁻¹ *ᵥ zR w) j) ^ 2 / d j :=
        mul_le_mul_of_nonneg_left (h7.trans h5) h9.le

end Selberg.Automorphic.Reduce.IwData

namespace Selberg.Automorphic.JPSS

variable {n : ℕ}

theorem exists_short (hn : 0 < n) (g : GL (Fin n) ℝ) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      (vecMul (zR v) (g : Matrix (Fin n) (Fin n) ℝ) ⬝ᵥ vecMul (zR v) (g : Matrix (Fin n) (Fin n) ℝ)) ^ n
        ≤ (n : ℝ) ^ n * (g : Matrix (Fin n) (Fin n) ℝ).det ^ 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set G : Matrix (Fin n) (Fin n) ℝ := (g : Matrix (Fin n) (Fin n) ℝ)
  have hdet : G.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det G).mp (Units.isUnit g) |>.ne_zero
  have hinv : Invertible Gᵀ := (Matrix.invertibleOfIsUnitDet _ (by
    rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hdet))
  set e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := Matrix.toLinearEquiv' Gᵀ hinv
  have he : ∀ x, e x = vecMul x G := fun x => by
    show Matrix.toLin' Gᵀ x = _
    rw [Matrix.toLin'_apply, mulVec_transpose]
  set b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map e
  have hb : ∀ i, b i = G i := fun i => by
    simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, he]
    ext j
    simp [vecMul, dotProduct, Pi.single_apply]
  have hbG : Matrix.of b = G := by
    ext i j
    simp [hb]
  set r : ℝ := |G.det| ^ ((n : ℝ)⁻¹)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) _
  have hrn : r ^ n = |G.det| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (by exact_mod_cast hn.ne'),
      Real.rpow_one]
  have hcount : (Submodule.span ℤ (Set.range b) : Set (Fin n → ℝ)).Countable := by
    refine (Set.countable_range (fun c : Fin n → ℤ => ∑ i, c i • b i)).mono ?_
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    exact ⟨c, hc⟩
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := hcount.to_subtype
  have fund := ZSpan.isAddFundamentalDomain' b (volume : Measure (Fin n → ℝ))
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (μ := (volume : Measure (Fin n → ℝ))) fund (s := Metric.closedBall 0 r)
    (fun y hy => by simpa using hy) (convex_closedBall _ _) (isCompact_closedBall _ _) (by
      rw [ZSpan.volume_fundamentalDomain, hbG, Real.volume_pi_closedBall _ hr0, Module.finrank_pi,
        Fintype.card_fin, mul_pow, hrn, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      exact (mul_comm _ _).le)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.2
  have hxv : (x : Fin n → ℝ) = vecMul (zR c) G := by
    rw [← hc]
    ext j
    simp only [Finset.sum_apply, zsmul_eq_mul, hb, vecMul, dotProduct, zR, Pi.mul_apply,
      Pi.intCast_apply]
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    apply hx0
    ext1
    rw [← hc]
    simp
  · rw [← hxv]
    have hbd : ∀ j, |(x : Fin n → ℝ) j| ≤ r := fun j => by
      have := (mem_closedBall_zero_iff.mp hxs)
      exact (norm_le_pi_norm (x : Fin n → ℝ) j).trans this |>.trans_eq' (Real.norm_eq_abs _).symm
    have hsum : (x : Fin n → ℝ) ⬝ᵥ (x : Fin n → ℝ) ≤ n * r ^ 2 := by
      simp only [dotProduct]
      calc ∑ j, (x : Fin n → ℝ) j * (x : Fin n → ℝ) j ≤ ∑ _j : Fin n, r ^ 2 := by
            refine sum_le_sum fun j _ => ?_
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd j) 2
        _ = n * r ^ 2 := by simp
    have hpos : 0 ≤ (x : Fin n → ℝ) ⬝ᵥ (x : Fin n → ℝ) := by
      simp only [dotProduct]
      exact sum_nonneg fun j _ => mul_self_nonneg _
    calc ((x : Fin n → ℝ) ⬝ᵥ (x : Fin n → ℝ)) ^ n ≤ (n * r ^ 2) ^ n :=
          pow_le_pow_left₀ hpos hsum n
      _ = (n : ℝ) ^ n * G.det ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, hrn, sq_abs]

end Selberg.Automorphic.JPSS
