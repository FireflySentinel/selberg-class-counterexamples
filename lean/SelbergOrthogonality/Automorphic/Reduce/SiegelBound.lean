module

public import SelbergOrthogonality.Automorphic.Reduce.Siegel

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

variable {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

namespace IwData

theorem abs_k_le (h : IwData g U d k) (i j : Fin n) : |k i j| ≤ 1 := by
  have h1 := congrFun (congrFun h.orth i) i
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h1
  have h2 : k i j * k i j ≤ ∑ l, k i l * k i l :=
    Finset.single_le_sum (f := fun l => k i l * k i l) (fun l _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [h1] at h2
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_U_le (h : IwData g U d k) (i j : Fin n) : |U i j| ≤ 1 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (h.bound i j hij).trans (by norm_num)
  · rw [h.diag]; simp
  · rw [h.lower i j hij]; simp

theorem d_succ_le (h : IwData g U d k) (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    d j ≤ 4 / 3 * d i := by
  have := h.ratio i j hij
  linarith

theorem d_le_pow (h : IwData g U d k) : ∀ (m : ℕ) (i j : Fin n), (j : ℕ) = i + m →
    d j ≤ (4 / 3) ^ m * d i
  | 0, i, j, hij => by
    have : j = i := Fin.ext (by simpa using hij)
    subst this
    simp
  | m + 1, i, j, hij => by
    have hlt : (i : ℕ) + m < n := by have := j.isLt; omega
    set l : Fin n := ⟨i + m, hlt⟩
    have h1 := d_le_pow h m i l rfl
    have h2 := h.d_succ_le l j (by simp [l]; omega)
    calc d j ≤ 4 / 3 * d l := h2
      _ ≤ 4 / 3 * ((4 / 3) ^ m * d i) := by gcongr
      _ = (4 / 3) ^ (m + 1) * d i := by ring

theorem d_le (h : IwData g U d k) {i j : Fin n} (hij : i ≤ j) : d j ≤ 4 ^ n * d i := by
  have h1 := h.d_le_pow ((j : ℕ) - i) i j (by have : (i : ℕ) ≤ j := hij; omega)
  have h2 : (4 / 3 : ℝ) ^ ((j : ℕ) - i) ≤ 4 ^ n := by
    calc (4 / 3 : ℝ) ^ ((j : ℕ) - i) ≤ 4 ^ ((j : ℕ) - i) := by
          gcongr; norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (by have := j.isLt; omega)
  calc d j ≤ (4 / 3) ^ ((j : ℕ) - i) * d i := h1
    _ ≤ 4 ^ n * d i := by gcongr; exact (h.pos i).le

theorem sqrt_d_le (h : IwData g U d k) {i j : Fin n} (hij : i ≤ j) : √(d j) ≤ 2 ^ n * √(d i) := by
  have e : (2 : ℝ) ^ n = √(4 ^ n) := by
    rw [show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [e, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (h.d_le hij)

theorem detU (h : IwData g U d k) : U.det = 1 := by
  rw [det_of_isUpperTriangular (fun i j hij => h.lower i j hij)]
  simp [h.diag]

theorem isUnit_detU (h : IwData g U d k) : IsUnit U.det := by
  rw [h.detU]; exact isUnit_one

theorem Uinv_lower (h : IwData g U d k) (i j : Fin n) (hij : j < i) : U⁻¹ i j = 0 := by
  let _ := invertibleOfIsUnitDet U h.isUnit_detU
  have hT : BlockTriangular U id := fun i j hij => h.lower i j hij
  exact blockTriangular_inv_of_blockTriangular hT hij

theorem abs_Uinv_le_aux (h : IwData g U d k) : ∀ (m : ℕ) (j p : Fin n), n ≤ (j : ℕ) + 1 + m →
    |U⁻¹ j p| ≤ (n + 1 : ℝ) ^ m
  | m, j, p, hm => by
    have hUV := congrFun (congrFun (mul_nonsing_inv U h.isUnit_detU) j) p
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), h.diag, one_mul] at hUV
    have hV : U⁻¹ j p = (1 : Matrix (Fin n) (Fin n) ℝ) j p -
        ∑ i ∈ Finset.univ.erase j, U j i * U⁻¹ i p := by linarith
    have hB : ∀ i ∈ Finset.univ.erase j, |U j i * U⁻¹ i p| ≤ (1 / 2) * (n + 1 : ℝ) ^ (m - 1) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [h.lower j i hlt, zero_mul, abs_zero]; positivity
      · rw [abs_mul]
        have hm1 : 1 ≤ m := by
          by_contra hc
          have := i.isLt
          have : (j : ℕ) < i := hgt
          omega
        have ih := abs_Uinv_le_aux h (m - 1) i p (by have : (j : ℕ) < i := hgt; omega)
        exact mul_le_mul (h.bound j i hgt) ih (abs_nonneg _) (by norm_num)
    have hsum : |∑ i ∈ Finset.univ.erase j, U j i * U⁻¹ i p| ≤
        n * ((1 / 2) * (n + 1 : ℝ) ^ (m - 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hB).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      have : (Finset.univ.erase j).card ≤ n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      exact_mod_cast this
    have h1 : |(1 : Matrix (Fin n) (Fin n) ℝ) j p| ≤ 1 := by
      by_cases hjp : j = p
      · subst hjp; simp
      · simp [one_apply_ne hjp]
    rw [hV]
    refine (abs_sub _ _).trans ?_
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have hs : ∑ i ∈ Finset.univ.erase j, U j i * U⁻¹ i p = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [h.lower j i hlt, zero_mul]
        · exfalso
          have := i.isLt
          have : (j : ℕ) < i := hgt
          omega
      rw [hs, abs_zero, add_zero, pow_zero]
      exact h1
    · calc |(1 : Matrix (Fin n) (Fin n) ℝ) j p| + |∑ i ∈ Finset.univ.erase j, U j i * U⁻¹ i p|
          ≤ 1 + n * ((1 / 2) * (n + 1 : ℝ) ^ (m - 1)) := add_le_add h1 hsum
        _ ≤ (n + 1 : ℝ) ^ m := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]
          have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ m' := one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
          nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem abs_Uinv_le (h : IwData g U d k) (j p : Fin n) : |U⁻¹ j p| ≤ (n + 1 : ℝ) ^ n :=
  h.abs_Uinv_le_aux n j p (by omega)

theorem g_apply (h : IwData g U d k) (q s : Fin n) :
    g q s = ∑ j, U q j * √(d j) * k j s := by
  rw [h.eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal]

theorem abs_g_le (h : IwData g U d k) (q s : Fin n) : |g q s| ≤ n * 2 ^ n * √(d q) := by
  rw [h.g_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ j, |U q j * √(d j) * k j s| ≤ 2 ^ n * √(d q) := by
    intro j
    rcases lt_or_ge j q with hjq | hjq
    · rw [h.lower q j hjq]; simp
    · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |U q j| * √(d j) * |k j s| ≤ 1 * (2 ^ n * √(d q)) * 1 := by
            gcongr
            · exact h.abs_U_le q j
            · exact h.sqrt_d_le hjq
            · exact h.abs_k_le j s
        _ = 2 ^ n * √(d q) := by ring
  refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem inv_eq (h : IwData g U d k) :
    g⁻¹ = kᵀ * diagonal (fun i => 1 / √(d i)) * U⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [h.eq]
  have hD : diagonal (fun i => √(d i)) * diagonal (fun i => 1 / √(d i)) = 1 := by
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    have := (Real.sqrt_pos.mpr (h.pos i)).ne'
    field_simp
  calc U * diagonal (fun i => √(d i)) * k * (kᵀ * diagonal (fun i => 1 / √(d i)) * U⁻¹)
      = U * (diagonal (fun i => √(d i)) * (k * kᵀ) * diagonal (fun i => 1 / √(d i))) * U⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h.orth, Matrix.mul_one, hD, Matrix.mul_one, mul_nonsing_inv _ h.isUnit_detU]

theorem abs_inv_le (h : IwData g U d k) (r p : Fin n) :
    |g⁻¹ r p| ≤ n * (n + 1 : ℝ) ^ n * 2 ^ n / √(d p) := by
  rw [h.inv_eq, Matrix.mul_apply]
  have hp := Real.sqrt_pos.mpr (h.pos p)
  have hb : ∀ j, |(kᵀ * diagonal (fun i => 1 / √(d i))) r j * U⁻¹ j p| ≤
      (n + 1 : ℝ) ^ n * 2 ^ n / √(d p) := by
    intro j
    rw [mul_diagonal, transpose_apply]
    rcases lt_or_ge p j with hpj | hpj
    · rw [h.Uinv_lower j p hpj]; simp; positivity
    · have hj := Real.sqrt_pos.mpr (h.pos j)
      have hs : √(d p) ≤ 2 ^ n * √(d j) := h.sqrt_d_le hpj
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / √(d j))]
      have hinv : 1 / √(d j) ≤ 2 ^ n / √(d p) := by
        rw [div_le_div_iff₀ hj hp]
        linarith
      calc |k j r| * (1 / √(d j)) * |U⁻¹ j p| ≤ 1 * (2 ^ n / √(d p)) * (n + 1 : ℝ) ^ n := by
            gcongr
            · exact h.abs_k_le j r
            · exact h.abs_Uinv_le j p
        _ = (n + 1 : ℝ) ^ n * 2 ^ n / √(d p) := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  rfl

theorem abs_conj_le (h : IwData g U d k) (p q r s : Fin n) :
    |(g⁻¹ * single p q (1 : ℝ) * g) r s| ≤
      (n * (n + 1 : ℝ) ^ n * 2 ^ n) * (n * 2 ^ n) * (√(d q) / √(d p)) := by
  have e : (g⁻¹ * single p q (1 : ℝ) * g) r s = g⁻¹ r p * g q s := by
    rw [Matrix.mul_apply]
    simp [Matrix.mul_apply, single_apply]
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      have : (∑ j, if p = j ∧ q = b then g⁻¹ r j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Ne.symm hb]
      simp [this]
    · simp
  rw [e, abs_mul]
  have hp := Real.sqrt_pos.mpr (h.pos p)
  calc |g⁻¹ r p| * |g q s| ≤ (n * (n + 1 : ℝ) ^ n * 2 ^ n / √(d p)) * (n * 2 ^ n * √(d q)) :=
        mul_le_mul (h.abs_inv_le r p) (h.abs_g_le q s) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end IwData

end Selberg.Automorphic.Reduce
