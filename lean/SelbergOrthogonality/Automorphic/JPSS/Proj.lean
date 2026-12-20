module

public import SelbergOrthogonality.Automorphic.JPSS.Decay
public import SelbergOrthogonality.Automorphic.RS.Conv
public import SelbergOrthogonality.Automorphic.RSGlobal.Cusp

@[expose] public section

noncomputable section

open Matrix Finset Set MeasureTheory

namespace Selberg.Automorphic.JPSS

open Selberg Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp Selberg.Automorphic.RS
open Selberg.Automorphic.RSGlobal

section blk

variable (R : Type*) [CommRing R] (m k : ℕ)

def blkM : Matrix (Fin m) (Fin m) R →* Matrix (Fin (m + k)) (Fin (m + k)) R where
  toFun A := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 1)
  map_one' := by simp
  map_mul' A B := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

def blk : GL (Fin m) R →* GL (Fin (m + k)) R := Units.map (blkM R m k)

variable {R m k}

theorem blkM_cc (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    blkM R m k A (Fin.castAdd k i) (Fin.castAdd k j) = A i j := by
  simp [blkM]

theorem blkM_cn (A : Matrix (Fin m) (Fin m) R) (i : Fin m) (j : Fin k) :
    blkM R m k A (Fin.castAdd k i) (Fin.natAdd m j) = 0 := by
  simp [blkM]

theorem blkM_nc (A : Matrix (Fin m) (Fin m) R) (i : Fin k) (j : Fin m) :
    blkM R m k A (Fin.natAdd m i) (Fin.castAdd k j) = 0 := by
  simp [blkM]

theorem blkM_nn (A : Matrix (Fin m) (Fin m) R) (i j : Fin k) :
    blkM R m k A (Fin.natAdd m i) (Fin.natAdd m j) = (1 : Matrix (Fin k) (Fin k) R) i j := by
  simp [blkM]

theorem det_blkM (A : Matrix (Fin m) (Fin m) R) : (blkM R m k A).det = A.det := by
  simp [blkM]

theorem coe_blk (g : GL (Fin m) R) :
    ((blk R m k g : GL (Fin (m + k)) R) : Matrix (Fin (m + k)) (Fin (m + k)) R) =
      blkM R m k (g : Matrix (Fin m) (Fin m) R) := rfl

theorem continuous_blkM [TopologicalSpace R] [IsTopologicalRing R] : Continuous (blkM R m k) := by
  change Continuous fun A : Matrix (Fin m) (Fin m) R =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 1)
  exact (continuous_id.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_reindex _ _

theorem continuous_blk [TopologicalSpace R] [IsTopologicalRing R] : Continuous (blk R m k) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_blkM.comp Units.continuous_val
  · have : (fun g : GL (Fin m) R => ((blk R m k g)⁻¹ : GL (Fin (m + k)) R).val) =
        fun g => blkM R m k ((g⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := by
      funext g
      rw [← map_inv]
      rfl
    rw [this]
    exact continuous_blkM.comp (Units.continuous_val.comp continuous_inv)

end blk

def iota (m k : ℕ) : AdelicGL m →* AdelicGL (m + k) :=
  MonoidHom.prodMap (blk ℝ m k) (blk FiniteAdeles m k)

theorem continuous_iota (m k : ℕ) : Continuous (iota m k) := by
  change Continuous fun h : AdelicGL m => (blk ℝ m k h.1, blk FiniteAdeles m k h.2)
  exact (continuous_blk.comp continuous_fst).prodMk (continuous_blk.comp continuous_snd)

section col

variable {n : ℕ} {R : Type*} [CommRing R]

theorem colM_upper (j : ℕ) (z : Fin n → R) : (colM j z).IsUpperTriangular := by
  intro r c h
  have h' : c < r := h
  have hn : ¬((c : ℕ) = j ∧ (r : ℕ) < j) := fun h2 => by
    have := Fin.lt_def.mp h'
    omega
  simp [colM, colN, one_apply_ne (ne_of_gt h'), hn]

theorem det_colM (j : ℕ) (z : Fin n → R) : (colM j z).det = 1 := by
  rw [det_of_isUpperTriangular (colM_upper j z)]
  refine prod_eq_one fun i _ => ?_
  have hn : ¬((i : ℕ) = j ∧ (i : ℕ) < j) := fun h => by omega
  simp [colM, colN, hn]

theorem colGL_neg (j : ℕ) (z : Fin n → R) : (colGL j z)⁻¹ = colGL j (-z) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [colGL_mul, add_neg_cancel, colGL_zero]

theorem colM_mulVec_single {j : ℕ} (z : Fin n → R) (p : Fin n) (hp : (p : ℕ) ≠ j) :
    colM j z *ᵥ Pi.single p 1 = Pi.single p 1 := by
  ext r
  rw [mulVec_single_one, col_apply]
  simp [colM, colN, hp, Pi.single_apply, one_apply]

theorem single_vecMul_colM {j : ℕ} (z : Fin n → R) (p : Fin n) (hp : n ≤ (p : ℕ) + 1) :
    Pi.single p 1 ᵥ* colM j z = Pi.single p 1 := by
  ext c
  rw [single_one_vecMul, row_apply]
  have hn : ¬((c : ℕ) = j ∧ (p : ℕ) < j) := fun h => by
    have := c.2
    omega
  simp only [colM, colN, Matrix.add_apply, of_apply]
  rw [ite_eq_right hn, add_zero, one_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

end col

section stage

variable {n : ℕ}

theorem norm_chi (j : ℕ) (a : Fin n → ℝ) : ‖chi j a‖ = 1 := by
  rw [chi, show (2 * Real.pi * Complex.I * (lin j a : ℂ)) = ((2 * Real.pi * lin j a : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem stage_le {M c : ℕ} {f : GL (Fin n) ℝ → ℂ} {P : GL (Fin n) ℝ → Prop} {b : ℝ}
    (hP : ∀ j, c ≤ j → ∀ (a : Fin n → ℝ) g, P g → P (colGL j a * g))
    (hf : ∀ g, P g → ‖f g‖ ≤ b) :
    ∀ d, c + d ≤ n → ∀ g, P g →
      ‖stage M f d g‖ ≤ b * (volume : Measure (UnitAddTorus (Fin n))).real Set.univ ^ d
  | 0, _, g, hg => by
    change ‖f g‖ ≤ _
    simpa using hf g hg
  | d + 1, hd, g, hg => by
    change ‖colAvg M (n - 1 - d) (stage M f d) g‖ ≤ _
    rw [colAvg_eq, pow_succ, ← mul_assoc]
    refine torusAvg_norm_le fun a _ => ?_
    rw [norm_mul, norm_chi, mul_one]
    exact stage_le hP hf d (by omega) _ (hP _ (by omega) _ _ hg)

end stage

section good

variable {m k : ℕ}

structure Good (y : GL (Fin m) ℝ) (g : GL (Fin (m + k)) ℝ) : Prop where
  det : (g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det = (y : Matrix (Fin m) (Fin m) ℝ).det
  last : ∀ p : Fin (m + k), m + k ≤ (p : ℕ) + 1 →
    Pi.single p 1 ᵥ* (g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) = Pi.single p 1
  mid : ∀ p : Fin (m + k), (p : ℕ) = m →
    ((g⁻¹ : GL (Fin (m + k)) ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) *ᵥ Pi.single p 1 =
      Pi.single p 1
  first : ∀ i : Fin m,
    ((g⁻¹ : GL (Fin (m + k)) ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) *ᵥ
        Pi.single (Fin.castAdd k i) 1 =
      blkM ℝ m k ((y⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ Pi.single (Fin.castAdd k i) 1

theorem Good.colMul {y : GL (Fin m) ℝ} {g : GL (Fin (m + k)) ℝ} (h : Good y g) (j : ℕ)
    (hj : m + 1 ≤ j) (a : Fin (m + k) → ℝ) : Good y (colGL j a * g) := by
  have hinv : (((colGL j a * g)⁻¹ : GL (Fin (m + k)) ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) =
      ((g⁻¹ : GL (Fin (m + k)) ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) * colM j (-a) := by
    rw [_root_.mul_inv_rev, colGL_neg, Units.val_mul, coe_colGL]
  refine ⟨?_, fun p hp => ?_, fun p hp => ?_, fun i => ?_⟩
  · rw [Units.val_mul, det_mul, coe_colGL, det_colM, one_mul, h.det]
  · rw [Units.val_mul, coe_colGL, ← vecMul_vecMul, single_vecMul_colM _ _ hp, h.last p hp]
  · rw [hinv, ← mulVec_mulVec, colM_mulVec_single _ _ (by omega), h.mid p hp]
  · rw [hinv, ← mulVec_mulVec, colM_mulVec_single _ _ (by simp; omega), h.first i]

theorem good_blk (hk : 0 < k) (y : GL (Fin m) ℝ) : Good (k := k) y (blk ℝ m k y) := by
  have hinv : (((blk ℝ m k y)⁻¹ : GL (Fin (m + k)) ℝ) : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) =
      blkM ℝ m k ((y⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← map_inv]; rfl
  refine ⟨by rw [coe_blk, det_blkM], fun p hp => ?_, fun p hp => ?_, fun i => by rw [hinv]⟩
  · rw [single_one_vecMul, coe_blk]
    obtain ⟨p', rfl⟩ : ∃ p' : Fin k, p = Fin.natAdd m p' :=
      ⟨⟨p - m, by omega⟩, Fin.ext (by simp; omega)⟩
    ext c
    rw [row_apply]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [blkM_nc, Pi.single_apply, ite_eq_right]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [blkM_nn, one_apply, Pi.single_apply]
      by_cases h : p' = c
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right]
        intro h'
        exact h (Fin.ext (by have := congrArg Fin.val h'; simp at this; omega))
  · rw [hinv, mulVec_single_one]
    obtain ⟨p', rfl⟩ : ∃ p' : Fin k, p = Fin.natAdd m p' :=
      ⟨⟨p - m, by omega⟩, Fin.ext (by simp; omega)⟩
    ext c
    rw [col_apply]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [blkM_cn, Pi.single_apply, ite_eq_right]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · rw [blkM_nn, one_apply, Pi.single_apply]
      by_cases h : c = p'
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right]
        intro h'
        exact h (Fin.ext (by have := congrArg Fin.val h'; simp at this; omega))

end good

section alg

theorem alg_pow_le {μ D : ℝ} {n : ℕ} (hμ : 0 ≤ μ) (hD : 0 < D)
    (h2 : μ ^ n ≤ (n : ℝ) ^ n * D) (h3 : μ ^ n ≤ (n : ℝ) ^ n * D⁻¹) : μ ^ n ≤ (n : ℝ) ^ n := by
  have h : μ ^ n * μ ^ n ≤ (n : ℝ) ^ n * (n : ℝ) ^ n := by
    calc μ ^ n * μ ^ n ≤ ((n : ℝ) ^ n * D) * ((n : ℝ) ^ n * D⁻¹) :=
          mul_le_mul h2 h3 (pow_nonneg hμ n) (by positivity)
      _ = (n : ℝ) ^ n * (n : ℝ) ^ n := by field_simp
  exact (mul_self_le_mul_self_iff (pow_nonneg hμ n) (by positivity)).mpr h

theorem alg_dfac {μ D : ℝ} {n : ℕ} (hμ : 0 ≤ μ) (hD : 0 < D)
    (h2 : μ ^ n ≤ (n : ℝ) ^ n * D) (h3 : μ ^ n ≤ (n : ℝ) ^ n * D⁻¹) :
    (1 + D + D⁻¹) * μ ^ n ≤ 3 * (n : ℝ) ^ n := by
  have h0 := alg_pow_le hμ hD h2 h3
  have e1 : D * μ ^ n ≤ (n : ℝ) ^ n := by
    calc D * μ ^ n ≤ D * ((n : ℝ) ^ n * D⁻¹) := mul_le_mul_of_nonneg_left h3 hD.le
      _ = (n : ℝ) ^ n := by field_simp
  have e2 : D⁻¹ * μ ^ n ≤ (n : ℝ) ^ n := by
    calc D⁻¹ * μ ^ n ≤ D⁻¹ * ((n : ℝ) ^ n * D) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hD.le)
      _ = (n : ℝ) ^ n := by field_simp
  calc (1 + D + D⁻¹) * μ ^ n = μ ^ n + D * μ ^ n + D⁻¹ * μ ^ n := by ring
    _ ≤ 3 * (n : ℝ) ^ n := by linarith

theorem alg_height {μ A B D H K0 c3 : ℝ} {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hμ : 0 ≤ μ)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hc3 : 0 ≤ c3)
    (h1 : μ ≤ 1 / A) (h2 : μ ^ n ≤ (n : ℝ) ^ n * D) (h3 : μ ^ n ≤ (n : ℝ) ^ n * D⁻¹)
    (hDle : D ≤ c3 * A ^ (m - 1) * B) (hH0 : 0 ≤ H) (hH : H ≤ K0 * (1 + √A + 1 / √B)) :
    μ ^ (n + m - 1) * H ^ 2 ≤
      3 * K0 ^ 2 * ((n : ℝ) ^ (n + m - 1) + (n : ℝ) ^ (n + m - 2) + (n : ℝ) ^ n * c3) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hμn : μ ≤ n := by
    have := alg_pow_le hμ hD h2 h3
    exact (pow_le_pow_iff_left₀ hμ (Nat.cast_nonneg n) (by omega)).mp this
  have hμA : μ * A ≤ 1 := by
    rw [le_div_iff₀ hA] at h1
    exact h1
  have hsA := Real.sq_sqrt hA.le
  have hsB : (1 / √B) ^ 2 = 1 / B := by rw [div_pow, Real.sq_sqrt hB.le, one_pow]
  have hH2 : H ^ 2 ≤ 3 * K0 ^ 2 * (1 + A + 1 / B) := by
    have h := pow_le_pow_left₀ hH0 hH 2
    have key : ∀ a b : ℝ, (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := fun a b => by
      nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
    have h' : (1 + √A + 1 / √B) ^ 2 ≤ 3 * (1 + A + 1 / B) :=
      (key √A (1 / √B)).trans_eq (by rw [hsA, hsB])
    calc H ^ 2 ≤ (K0 * (1 + √A + 1 / √B)) ^ 2 := h
      _ = K0 ^ 2 * (1 + √A + 1 / √B) ^ 2 := by ring
      _ ≤ K0 ^ 2 * (3 * (1 + A + 1 / B)) := mul_le_mul_of_nonneg_left h' (sq_nonneg _)
      _ = 3 * K0 ^ 2 * (1 + A + 1 / B) := by ring
  have hL : n + m - 1 = (n + m - 2) + 1 := by omega
  have hL' : n + m - 1 = n + (m - 1) := by omega
  have t1 : μ ^ (n + m - 1) ≤ (n : ℝ) ^ (n + m - 1) := pow_le_pow_left₀ hμ hμn _
  have t2 : μ ^ (n + m - 1) * A ≤ (n : ℝ) ^ (n + m - 2) := by
    rw [hL, pow_succ, mul_assoc]
    calc μ ^ (n + m - 2) * (μ * A) ≤ (n : ℝ) ^ (n + m - 2) * 1 :=
          mul_le_mul (pow_le_pow_left₀ hμ hμn _) hμA (by positivity) (by positivity)
      _ = _ := mul_one _
  have t3 : μ ^ (n + m - 1) * (1 / B) ≤ (n : ℝ) ^ n * c3 := by
    rw [hL', pow_add]
    have hm1 : μ ^ (m - 1) ≤ (1 / A) ^ (m - 1) := pow_le_pow_left₀ hμ h1 _
    calc μ ^ n * μ ^ (m - 1) * (1 / B) ≤ ((n : ℝ) ^ n * (c3 * A ^ (m - 1) * B)) * (1 / A) ^ (m - 1) *
          (1 / B) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hDle
            (by positivity))) hm1 (by positivity) (by positivity)) (by positivity)
      _ = (n : ℝ) ^ n * c3 := by
          rw [_root_.one_div_pow]
          field_simp
  calc μ ^ (n + m - 1) * H ^ 2 ≤ μ ^ (n + m - 1) * (3 * K0 ^ 2 * (1 + A + 1 / B)) :=
        mul_le_mul_of_nonneg_left hH2 (by positivity)
    _ = 3 * K0 ^ 2 * (μ ^ (n + m - 1) + μ ^ (n + m - 1) * A + μ ^ (n + m - 1) * (1 / B)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

end alg

section prodle

variable {m : ℕ} {g U k : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}

theorem IwData.prod_le43 (h : IwData g U d k) (hm : 0 < m) :
    ∏ i, d i ≤ ((4 / 3 : ℝ) ^ m) ^ (m - 1) * d ⟨0, hm⟩ ^ (m - 1) * d ⟨m - 1, by omega⟩ := by
  set l : Fin m := ⟨m - 1, by omega⟩
  rw [← mul_prod_erase univ d (mem_univ l), mul_comm (d l), ← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (h.pos l).le
  calc ∏ i ∈ univ.erase l, d i ≤ ∏ _i ∈ univ.erase l, (4 / 3 : ℝ) ^ m * d ⟨0, hm⟩ :=
        prod_le_prod₀ (fun i _ => (h.pos i).le) fun i _ => by
          refine (h.d_le_pow (i : ℕ) ⟨0, hm⟩ i (by simp)).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.2.le)
            (h.pos _).le
    _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]

end prodle

section bound

variable {m k : ℕ}

theorem zR_single {n : ℕ} (p : Fin n) : zR (Pi.single p (1 : ℤ)) = Pi.single p (1 : ℝ) := by
  funext i
  simp only [zR, Pi.single_apply]
  split_ifs <;> simp

theorem single_dot_single {n : ℕ} (p : Fin n) : Pi.single p (1 : ℝ) ⬝ᵥ Pi.single p 1 = 1 := by
  rw [single_dotProduct, Pi.single_eq_same, one_mul]

theorem blk_dot (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    (blkM ℝ m k B *ᵥ Pi.single (Fin.castAdd k i) 1) ⬝ᵥ (blkM ℝ m k B *ᵥ Pi.single (Fin.castAdd k i) 1) =
      (B *ᵥ Pi.single i 1) ⬝ᵥ (B *ᵥ Pi.single i 1) := by
  simp only [dotProduct, Fin.sum_univ_add, mulVec_single_one, col_apply, blkM_cc, blkM_nc,
    mul_zero, sum_const_zero, add_zero]

theorem IwData.Uinv_single0 {n : ℕ} {g U k : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (h : IwData g U d k) (hn : 0 < n) :
    U⁻¹ *ᵥ Pi.single ⟨0, hn⟩ 1 = Pi.single ⟨0, hn⟩ 1 := by
  ext r
  rw [mulVec_single_one, col_apply, Pi.single_apply]
  split_ifs with hr
  · subst hr
    exact h.Uinv_diag _
  · exact h.Uinv_lower r ⟨0, hn⟩ (Fin.lt_def.mpr (by
      have : (r : ℕ) ≠ 0 := fun h0 => hr (Fin.ext h0)
      simp only
      omega))

theorem good_qw_first (hm : 0 < m) {y : GL (Fin m) ℝ} (hy : y ∈ siegel m) {g : GL (Fin (m + k)) ℝ}
    (hg : Good y g) : qw (Pi.single (Fin.castAdd k ⟨0, hm⟩) 1) g = 1 / sdiag y ⟨0, hm⟩ := by
  obtain ⟨U, kk, hI⟩ := siegel_iwasawa hy
  unfold qw
  rw [zR_single, hg.first, blk_dot, Matrix.coe_units_inv, hI.dot_inv_mulVec, IwData.Uinv_single0 hI hm,
    sum_eq_single ⟨0, hm⟩ (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem qv_single {n : ℕ} (p : Fin n) (g : GL (Fin n) ℝ)
    (h : Pi.single p 1 ᵥ* (g : Matrix (Fin n) (Fin n) ℝ) = Pi.single p 1) :
    qv (Pi.single p 1) g = 1 := by
  unfold qv
  rw [zR_single, h, single_dot_single]

theorem qw_single {n : ℕ} (p : Fin n) (g : GL (Fin n) ℝ)
    (h : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single p 1 = Pi.single p 1) :
    qw (Pi.single p 1) g = 1 := by
  unfold qw
  rw [zR_single, h, single_dot_single]

def trInv {n : ℕ} (g : GL (Fin n) ℝ) : GL (Fin n) ℝ where
  val := ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ
  inv := (g : Matrix (Fin n) (Fin n) ℝ)ᵀ
  val_inv := by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
  inv_val := by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]

theorem exists_short_dual {n : ℕ} (hn : 0 < n) (g : GL (Fin n) ℝ) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧ qw w g ^ n ≤ (n : ℝ) ^ n * ((g : Matrix (Fin n) (Fin n) ℝ).det ^ 2)⁻¹ := by
  obtain ⟨w, hw, hb⟩ := exists_short hn (trInv g)
  refine ⟨w, hw, ?_⟩
  have e1 : vecMul (zR w) ((trInv g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ zR w := vecMul_transpose _ _
  have e2 : ((trInv g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det ^ 2 =
      ((g : Matrix (Fin n) (Fin n) ℝ).det ^ 2)⁻¹ := by
    have h1 : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det *
        (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    change (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ).det ^ 2 = _
    rw [det_transpose, eq_inv_of_mul_eq_one_left h1, inv_pow]
  rw [e1, e2] at hb
  exact hb

theorem good_bound_of (hm : 0 < m) (hk : 0 < k) {φ : Fn (m + k)} (hA : IsSmoothAuto φ)
    (hdec : CuspRapid φ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ siegel m, ∀ κ ∈ Kf (m + k), ∀ g : GL (Fin (m + k)) ℝ, Good y g →
      ‖φ (g, κ)‖ ≤ C * (realHeight y ^ K)⁻¹ := by
  have hn : 2 ≤ m + k := by omega
  have hn0 : 0 < m + k := by omega
  obtain ⟨N, hN⟩ := cusp_bound_of hn hA.rational hA.locallyConstant hdec
  set L := m + k + m - 1 with hL
  set M := (m + k) * N + L * ((m + k) * K) with hM
  obtain ⟨C, hC0, hC⟩ := hN M
  set K0 : ℝ := (m : ℝ) ^ 3 * (m + 1 : ℝ) ^ m * 4 ^ m with hK0
  set c3 : ℝ := ((4 / 3 : ℝ) ^ m) ^ (m - 1) with hc3
  set c1 : ℝ := 3 * ((m + k : ℕ) : ℝ) ^ (m + k) with hc1
  set c2 : ℝ := 3 * K0 ^ 2 * (((m + k : ℕ) : ℝ) ^ L + ((m + k : ℕ) : ℝ) ^ (m + k + m - 2) + ((m + k : ℕ) : ℝ) ^ (m + k) * c3) with hc2
  set Cf : ℝ := max 1 (C * c1 ^ N * c2 ^ ((m + k) * K)) with hCf
  have hCf1 : 1 ≤ Cf := le_max_left _ _
  refine ⟨Cf, zero_le_one.trans hCf1, fun y hy κ hκ g hg => ?_⟩
  obtain ⟨U, kk, hI⟩ := siegel_iwasawa hy
  set A := sdiag y ⟨0, hm⟩ with hA
  set B := sdiag y ⟨m - 1, by omega⟩ with hB
  set D := (g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det ^ 2 with hD
  have hA0 : 0 < A := hI.pos _
  have hB0 : 0 < B := hI.pos _
  have hDy : D = ∏ i, sdiag y i := by rw [hD, hg.det]; exact hI.sq_det
  have hD0 : 0 < D := by rw [hDy]; exact prod_pos fun i _ => hI.pos i
  have hDle : D ≤ c3 * A ^ (m - 1) * B := by rw [hDy]; exact IwData.prod_le43 hI hm
  set H := realHeight y with hHdef
  have hH : H ≤ K0 * (1 + √A + 1 / √B) := by
    have := hI.height_le' hm
    rw [← Matrix.coe_units_inv] at this
    show realHeight y ≤ _
    rw [realHeight_eq]
    exact this
  have hH1 : 1 ≤ H := one_le_realHeight y
  have hH0 : 0 < H := by linarith
  set pl : Fin (m + k) := ⟨m + k - 1, by omega⟩
  set p0 : Fin (m + k) := Fin.castAdd k ⟨0, hm⟩
  set pm : Fin (m + k) := ⟨m, by omega⟩
  have hql : qv (Pi.single pl 1) g = 1 :=
    qv_single pl g (hg.last pl (by simp only [pl]; omega))
  have hqm : qw (Pi.single pm 1) g = 1 := qw_single pm g (hg.mid pm rfl)
  have hq0 : qw (Pi.single p0 1) g = 1 / A := good_qw_first hm hy hg
  obtain ⟨v, hv, hvb⟩ := exists_short hn0 g
  obtain ⟨w, hw, hwb⟩ := exists_short_dual hn0 g
  have hsl : (Pi.single pl (1 : ℤ) : Fin (m + k) → ℤ) ≠ 0 := by simp
  have hsm : (Pi.single pm (1 : ℤ) : Fin (m + k) → ℤ) ≠ 0 := by simp
  have hs0 : (Pi.single p0 (1 : ℤ) : Fin (m + k) → ℤ) ≠ 0 := by simp
  set P1 := qv (Pi.single pl 1) g * qw (Pi.single p0 1) g with hP1
  set P2 := qv v g * qw (Pi.single pm 1) g with hP2
  set P3 := qv (Pi.single pl 1) g * qw w g with hP3
  have hP1e : P1 = 1 / A := by rw [hP1, hql, hq0, one_mul]
  have hP2e : P2 = qv v g := by rw [hP2, hqm, mul_one]
  have hP3e : P3 = qw w g := by rw [hP3, hql, one_mul]
  set μ := min (min P1 P2) P3 with hμ
  have hμ0 : 0 ≤ μ := le_min (le_min (by rw [hP1e]; positivity) (by rw [hP2e]; exact qv_nonneg _ _))
    (by rw [hP3e]; exact qw_nonneg _ _)
  have hφμ : ‖φ (g, κ)‖ ^ (2 * (m + k)) ≤ C * dfac (g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det ^ N * μ ^ M := by
    rcases min_choice (min P1 P2) P3 with h | h <;> rw [hμ, h]
    · rcases min_choice P1 P2 with h' | h' <;> rw [h']
      · exact hC g κ hκ _ _ hsl hs0
      · exact hC g κ hκ _ _ hv hsm
    · exact hC g κ hκ _ _ hsl hw
  have h1 : μ ≤ 1 / A := by rw [← hP1e]; exact (min_le_left _ _).trans (min_le_left _ _)
  have h2 : μ ^ (m + k) ≤ ((m + k : ℕ) : ℝ) ^ (m + k) * D :=
    (pow_le_pow_left₀ hμ0 ((min_le_left _ _).trans (min_le_right _ _)) (m + k)).trans
      (by rw [hP2e]; exact hvb)
  have h3 : μ ^ (m + k) ≤ ((m + k : ℕ) : ℝ) ^ (m + k) * D⁻¹ :=
    (pow_le_pow_left₀ hμ0 (min_le_right _ _) (m + k)).trans (by rw [hP3e]; exact hwb)
  have ha := alg_dfac hμ0 hD0 h2 h3
  have hb := alg_height hn (by omega : 1 ≤ m) hμ0 hA0 hB0 hD0 (by positivity) h1 h2 h3 hDle hH0.le hH
  have hdf : dfac (g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det = 1 + D + D⁻¹ := rfl
  have hμL : μ ^ L ≤ c2 * (H ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity)]
    exact hb
  have hbig : ‖φ (g, κ)‖ ^ (2 * (m + k)) ≤ (Cf * (H ^ K)⁻¹) ^ (2 * (m + k)) := by
    calc ‖φ (g, κ)‖ ^ (2 * (m + k)) ≤ C * dfac (g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det ^ N * μ ^ M := hφμ
      _ = C * ((1 + D + D⁻¹) * μ ^ (m + k)) ^ N * (μ ^ L) ^ ((m + k) * K) := by
          rw [hdf, hM, pow_add, pow_mul, pow_mul, mul_pow]
          ring
      _ ≤ C * c1 ^ N * (c2 * (H ^ 2)⁻¹) ^ ((m + k) * K) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha N) hC0)
            (pow_le_pow_left₀ (pow_nonneg hμ0 _) hμL _) (by positivity) (by positivity)
      _ = C * c1 ^ N * c2 ^ ((m + k) * K) * ((H ^ K)⁻¹) ^ (2 * (m + k)) := by
          have e : ((H ^ 2)⁻¹) ^ ((m + k) * K) = ((H ^ K)⁻¹) ^ (2 * (m + k)) := by
            rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, show 2 * ((m + k) * K) = K * (2 * (m + k)) by
              ring]
          rw [mul_pow c2, e]
          ring
      _ ≤ Cf ^ (2 * (m + k)) * ((H ^ K)⁻¹) ^ (2 * (m + k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right _ _).trans (le_self_pow₀ hCf1 (by omega))
      _ = (Cf * (H ^ K)⁻¹) ^ (2 * (m + k)) := (mul_pow _ _ _).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by omega)).mp hbig

end bound

section proj

variable {m k : ℕ}

theorem blkM_mem {R : Type*} [CommRing R] (S : Subring R) {A : Matrix (Fin m) (Fin m) R}
    (hA : ∀ i j, A i j ∈ S) (i j : Fin (m + k)) : blkM R m k A i j ∈ S := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [blkM_cc]; exact hA i j
  · rw [blkM_cn]; exact S.zero_mem
  · rw [blkM_nc]; exact S.zero_mem
  · rw [blkM_nn, one_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem

theorem blk_mem_Kf {κ : GL (Fin m) FiniteAdeles} (hκ : κ ∈ Kf m) :
    blk FiniteAdeles m k κ ∈ Kf (m + k) := by
  rw [mem_Kf_iff] at hκ ⊢
  intro i j
  refine ⟨blkM_mem intAdeles (fun a b => (hκ a b).1) i j, ?_⟩
  rw [← map_inv]
  exact blkM_mem intAdeles (fun a b => (hκ a b).2) i j

open Classical in
def projR {n : ℕ} (k : ℕ) (f : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ :=
  if h : ∃ M, 0 < M ∧ PerR M f then stage (Classical.choose h) f (k - 1) else 0

def jproj {n : ℕ} (k : ℕ) (φ : AdelicGL n → ℂ) (g : AdelicGL n) : ℂ :=
  projR k (fun y => φ (y, g.2)) g.1

theorem norm_jproj_le {n : ℕ} {φ : AdelicGL n → ℂ} {g : AdelicGL n} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ M, ‖stage M (fun y => φ (y, g.2)) (k - 1) g.1‖ ≤ b) : ‖jproj k φ g‖ ≤ b := by
  unfold jproj projR
  split_ifs
  · exact h _
  · simpa using hb

theorem continuous_projR {n : ℕ} {f : GL (Fin n) ℝ → ℂ} (hf : Continuous f) :
    Continuous (projR k f) := by
  unfold projR
  split_ifs
  · exact continuous_stage hf _ _
  · exact continuous_const

theorem continuous_jproj_of {n : ℕ} {φ : AdelicGL n → ℂ} (hφ : IsSmoothAuto φ) :
    Continuous (jproj k φ) := by
  have hc := continuous_of_isSmoothAuto hφ
  obtain ⟨U, hUo, hU⟩ := hφ.locallyConstant
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  have hnhds : {x : AdelicGL n | x₀.2⁻¹ * x.2 ∈ U} ∈ nhds x₀ := by
    refine (hUo.preimage (by fun_prop : Continuous fun x : AdelicGL n => x₀.2⁻¹ * x.2)).mem_nhds ?_
    show x₀.2⁻¹ * x₀.2 ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  have heq : (fun x : AdelicGL n => projR k (fun y => φ (y, x₀.2)) x.1) =ᶠ[nhds x₀] jproj k φ := by
    filter_upwards [hnhds] with x hx
    have e : (fun y => φ (y, x.2)) = fun y => φ (y, x₀.2) := by
      funext y
      have := congrFun (hU _ hx) (y, x₀.2)
      simp only [rightFinite, mul_inv_cancel_left] at this
      exact this
    show _ = projR k (fun y => φ (y, x.2)) x.1
    rw [e]
  exact ((continuous_projR (hc.comp (continuous_id.prodMk continuous_const))).comp
    continuous_fst).continuousAt.congr heq

theorem jproj_bound_of (hm : 0 < m) (hk : 0 < k) {φ : Fn (m + k)} (hA : IsSmoothAuto φ)
    (hdec : CuspRapid φ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ siegel m, ∀ κ ∈ Kf m,
      ‖jproj k φ (iota m k (y, κ))‖ ≤ C * (realHeight y ^ K)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := good_bound_of hm hk hA hdec K
  set V0 := (volume : Measure (UnitAddTorus (Fin (m + k)))).real Set.univ
  have hV0 : 0 ≤ V0 := measureReal_nonneg
  refine ⟨C * V0 ^ (k - 1), mul_nonneg hC0 (pow_nonneg hV0 _), fun y hy κ hκ => ?_⟩
  have hH := one_le_realHeight y
  have hb : 0 ≤ C * (realHeight y ^ K)⁻¹ := mul_nonneg hC0 (by positivity)
  refine norm_jproj_le (mul_nonneg (mul_nonneg hC0 (pow_nonneg hV0 _)) (by positivity))
    fun M => ?_
  have := stage_le (M := M) (c := m + 1) (P := Good y) (b := C * (realHeight y ^ K)⁻¹)
    (f := fun z => φ (z, blk FiniteAdeles m k κ))
    (fun j hj a g hg => hg.colMul j hj a) (fun g hg => hC y hy _ (blk_mem_Kf hκ) g hg)
    (k - 1) (by omega) _ (good_blk hk y)
  calc ‖stage M (fun z => φ (z, blk FiniteAdeles m k κ)) (k - 1) (blk ℝ m k y)‖
      ≤ C * (realHeight y ^ K)⁻¹ * V0 ^ (k - 1) := this
    _ = C * V0 ^ (k - 1) * (realHeight y ^ K)⁻¹ := by ring

end proj

end Selberg.Automorphic.JPSS
