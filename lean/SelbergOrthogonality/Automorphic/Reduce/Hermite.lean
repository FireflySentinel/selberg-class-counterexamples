module

public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Pi.Interval

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

variable {n : ℕ}

def toR (γ : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  (Int.castRingHom ℝ).mapMatrix γ

theorem toR_mul (γ δ : Matrix (Fin n) (Fin n) ℤ) : toR (γ * δ) = toR γ * toR δ :=
  map_mul _ _ _

theorem toR_one : toR (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := map_one _

def act (γ : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  toR γ * S * (toR γ)ᵀ

theorem act_mul (γ δ : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) ℝ) :
    act (γ * δ) S = act γ (act δ S) := by
  simp only [act, toR_mul, transpose_mul, Matrix.mul_assoc]

theorem act_one (S : Matrix (Fin n) (Fin n) ℝ) : act 1 S = S := by
  simp [act, toR_one]

theorem conj_apply {m : ℕ} (X S : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) :
    (X * S * Xᵀ) a b = ∑ k, ∑ l, X a k * S k l * X b l := by
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

def quad (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (S *ᵥ x)

theorem act_apply_self (γ : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    act γ S i i = quad S (fun k => (γ i k : ℝ)) := by
  rw [act, conj_apply]
  simp only [quad, dotProduct, mulVec, Finset.mul_sum, toR, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

def PD (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Sᵀ = S ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quad S x

theorem quad_conj (G S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (G * S * Gᵀ) x = quad S (Gᵀ *ᵥ x) := by
  simp only [quad]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem PD.symm_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : PD S) (i j : Fin n) :
    S j i = S i j := by
  have := congrFun (congrFun hS.1 i) j
  simpa [transpose_apply] using this

theorem quad_single (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quad S (Pi.single i 1) = S i i := by
  simp [quad, dotProduct, mulVec, Pi.single_apply]

theorem PD.diag_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : PD S) (i : Fin n) :
    0 < S i i := by
  rw [← quad_single S i]
  exact hS.2 _ (by simp)

theorem PD.conj {S G H : Matrix (Fin n) (Fin n) ℝ} (hS : PD S) (hGH : G * H = 1) :
    PD (G * S * Gᵀ) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [transpose_mul, transpose_transpose, hS.1, Matrix.mul_assoc]
  · rw [quad_conj]
    refine hS.2 _ fun h0 => hx ?_
    have : x = Hᵀ *ᵥ (Gᵀ *ᵥ x) := by
      rw [mulVec_mulVec, ← transpose_mul, hGH, transpose_one, one_mulVec]
    rw [this, h0, mulVec_zero]

theorem PD.act {S : Matrix (Fin n) (Fin n) ℝ} (hS : PD S) (γ : GL (Fin n) ℤ) :
    PD (act (γ : Matrix (Fin n) (Fin n) ℤ) S) := by
  refine hS.conj (H := toR ((γ⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) ?_
  rw [← toR_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, toR_one]

theorem PD.exists_lower {S : Matrix (Fin n) (Fin n) ℝ} (hS : PD S) :
    ∃ c > 0, ∀ x : Fin n → ℝ, c * ‖x‖ ^ 2 ≤ quad S x := by
  have hcont : Continuous (quad S) := by
    unfold quad
    fun_prop
  rcases (Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, quad]
    · exfalso
      have : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, hx]
      rw [he] at this
      exact this
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne
      hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at hu
    refine ⟨quad S u, hS.2 u hu0, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, quad]
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, hx]
      have h1 := hmin hy
      have hq : quad S x = ‖x‖ ^ 2 * quad S (‖x‖⁻¹ • x) := by
        simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp
      rw [hq]
      have h2 : quad S u ≤ quad S (‖x‖⁻¹ • x) := h1
      nlinarith [sq_nonneg ‖x‖]

theorem PD.finite_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : PD S) (M : ℝ) :
    {v : Fin n → ℤ | quad S (fun i => (v i : ℝ)) ≤ M}.Finite := by
  obtain ⟨c, hc, hlow⟩ := hS.exists_lower
  obtain ⟨B, hB⟩ : ∃ B : ℕ, M / c ≤ (B : ℝ) ^ 2 := by
    obtain ⟨B, hB⟩ := exists_nat_ge (M / c)
    refine ⟨B, hB.trans ?_⟩
    rcases Nat.eq_zero_or_pos B with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ B := by exact_mod_cast h
      nlinarith
  refine (Set.finite_Icc (fun _ : Fin n => -(B : ℤ)) (fun _ => (B : ℤ))).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  have hn : ‖(fun i => (v i : ℝ))‖ ^ 2 ≤ (B : ℝ) ^ 2 := by
    have := hlow (fun i => (v i : ℝ))
    rw [div_le_iff₀ hc] at hB
    nlinarith
  have hn' : ‖(fun i => (v i : ℝ))‖ ≤ B := by
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg B) two_ne_zero).mp hn
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (norm_le_pi_norm (fun i => (v i : ℝ)) i).trans hn'
    rw [Real.norm_eq_abs] at this
    have h3 : (-(B : ℝ)) ≤ v i := (abs_le.mp this).1
    exact_mod_cast h3
  · have := (norm_le_pi_norm (fun i => (v i : ℝ)) i).trans hn'
    rw [Real.norm_eq_abs] at this
    have h3 : (v i : ℝ) ≤ B := (abs_le.mp this).2
    exact_mod_cast h3

section Blk

variable {R : Type*} [CommRing R]

def blk (P : Matrix (Fin n) (Fin n) R) (m : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases (m i') (fun j' => P i' j') j) i

@[simp] theorem blk_cs_cs (P : Matrix (Fin n) (Fin n) R) (m : Fin n → R) (i j : Fin n) :
    blk P m i.castSucc j.castSucc = P i j := by
  simp [blk]

@[simp] theorem blk_cs_last (P : Matrix (Fin n) (Fin n) R) (m : Fin n → R) (i : Fin n) :
    blk P m i.castSucc (Fin.last n) = m i := by
  simp [blk]

@[simp] theorem blk_last_cs (P : Matrix (Fin n) (Fin n) R) (m : Fin n → R) (j : Fin n) :
    blk P m (Fin.last n) j.castSucc = 0 := by
  simp [blk]

@[simp] theorem blk_last_last (P : Matrix (Fin n) (Fin n) R) (m : Fin n → R) :
    blk P m (Fin.last n) (Fin.last n) = 1 := by
  simp [blk]

theorem blk_mul (P P' : Matrix (Fin n) (Fin n) R) (m m' : Fin n → R) :
    blk P m * blk P' m' = blk (P * P') (P *ᵥ m' + m) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
    | cast j => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct]
    | cast j => simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem blk_one : blk (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [one_apply, (Fin.castSucc_ne_last j).symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [one_apply, Fin.castSucc_ne_last]
    | cast j => simp [one_apply]

def blkGL (δ : GL (Fin n) R) (m : Fin n → R) : GL (Fin (n + 1)) R where
  val := blk δ m
  inv := blk (δ⁻¹ : GL (Fin n) R) (-((δ⁻¹ : GL (Fin n) R) *ᵥ m))
  val_inv := by
    rw [blk_mul, mulVec_neg, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mulVec, neg_add_cancel, blk_one]
  inv_val := by
    rw [blk_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, add_neg_cancel, blk_one]

end Blk

theorem toR_blk (P : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℤ) :
    toR (blk P m) = blk (toR P) (fun i => (m i : ℝ)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [toR, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    | cast j => simp [toR, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [toR, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    | cast j => simp [toR, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]

def schur (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => S i.castSucc j.castSucc -
    S i.castSucc (Fin.last n) * S (Fin.last n) j.castSucc / S (Fin.last n) (Fin.last n)

def IsReduced : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Prop
  | 0, _ => True
  | n + 1, S => (∀ i : Fin n, |S i.castSucc (Fin.last n) / S (Fin.last n) (Fin.last n)| ≤ 1 / 2) ∧
      (∀ i : Fin n, (i : ℕ) + 1 = n → 3 / 4 * S (Fin.last n) (Fin.last n) ≤ schur S i i) ∧
      IsReduced n (schur S)

section Conj

variable (P : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

theorem conj_blk_last_last :
    (blk P m * S * (blk P m)ᵀ) (Fin.last n) (Fin.last n) = S (Fin.last n) (Fin.last n) := by
  rw [conj_apply]
  simp [Fin.sum_univ_castSucc]

theorem conj_blk_cs_last (i : Fin n) :
    (blk P m * S * (blk P m)ᵀ) i.castSucc (Fin.last n) =
      ∑ k, P i k * S k.castSucc (Fin.last n) + m i * S (Fin.last n) (Fin.last n) := by
  rw [conj_apply]
  simp [Fin.sum_univ_castSucc]

theorem conj_blk_last_cs (j : Fin n) :
    (blk P m * S * (blk P m)ᵀ) (Fin.last n) j.castSucc =
      ∑ l, S (Fin.last n) l.castSucc * P j l + S (Fin.last n) (Fin.last n) * m j := by
  rw [conj_apply]
  simp [Fin.sum_univ_castSucc]

theorem conj_blk_cs_cs (i j : Fin n) :
    (blk P m * S * (blk P m)ᵀ) i.castSucc j.castSucc =
      ∑ k, ∑ l, P i k * S k.castSucc l.castSucc * P j l +
        (∑ k, P i k * S k.castSucc (Fin.last n)) * m j +
        m i * (∑ l, S (Fin.last n) l.castSucc * P j l) +
        m i * S (Fin.last n) (Fin.last n) * m j := by
  rw [conj_apply]
  simp only [Fin.sum_univ_castSucc, blk_cs_cs, blk_cs_last, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  ring_nf
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem schur_conj_blk (hc : S (Fin.last n) (Fin.last n) ≠ 0) :
    schur (blk P m * S * (blk P m)ᵀ) = P * schur S * Pᵀ := by
  ext i j
  rw [conj_apply]
  simp only [schur]
  rw [conj_blk_cs_cs, conj_blk_cs_last, conj_blk_last_cs, conj_blk_last_last]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have e : ∑ k, ∑ l, P i k * (S k.castSucc (Fin.last n) * S (Fin.last n) l.castSucc /
      S (Fin.last n) (Fin.last n)) * P j l =
      (∑ k, P i k * S k.castSucc (Fin.last n)) * (∑ l, S (Fin.last n) l.castSucc * P j l) /
      S (Fin.last n) (Fin.last n) := by
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  field_simp
  ring

end Conj

theorem PD.schur {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : PD S) : PD (schur S) := by
  have h0 := hS.diag_pos (Fin.last n)
  refine ⟨?_, fun x hx => ?_⟩
  · funext i j
    simp only [transpose_apply, Reduce.schur]
    rw [hS.symm_apply i.castSucc j.castSucc, hS.symm_apply (Fin.last n) j.castSucc,
      hS.symm_apply i.castSucc (Fin.last n)]
    ring
  · let m : Fin n → ℝ := fun i => -(S i.castSucc (Fin.last n) / S (Fin.last n) (Fin.last n))
    have hXY : blk (1 : Matrix (Fin n) (Fin n) ℝ) m * blk 1 (-m) = 1 := by
      rw [blk_mul, one_mulVec, neg_add_cancel, Matrix.mul_one, blk_one]
    have hT := hS.conj hXY
    have hsch := schur_conj_blk 1 m S h0.ne'
    rw [Matrix.one_mul, transpose_one, Matrix.mul_one] at hsch
    have hcol : ∀ i : Fin n, (blk 1 m * S * (blk 1 m)ᵀ) i.castSucc (Fin.last n) = 0 := by
      intro i
      rw [conj_blk_cs_last]
      simp only [one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, m]
      field_simp
      ring
    rw [← hsch]
    have e : quad (Reduce.schur (blk 1 m * S * (blk 1 m)ᵀ)) x =
        quad (blk 1 m * S * (blk 1 m)ᵀ) (fun k => Fin.lastCases (motive := fun _ => ℝ) 0 x k) := by
      simp [quad, dotProduct, mulVec, Fin.sum_univ_castSucc, Reduce.schur, hcol]
    rw [e]
    refine hT.2 _ fun h => hx ?_
    funext i
    have := congrFun h i.castSucc
    simpa using this

theorem PD.exists_min {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : PD S) :
    ∃ γ : GL (Fin (n + 1)) ℤ, ∀ δ : GL (Fin (n + 1)) ℤ,
      Reduce.act (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S (Fin.last n) (Fin.last n) ≤
        Reduce.act (δ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S (Fin.last n) (Fin.last n) := by
  classical
  let row : GL (Fin (n + 1)) ℤ → (Fin (n + 1) → ℤ) :=
    fun γ k => (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (Fin.last n) k
  let q : (Fin (n + 1) → ℤ) → ℝ := fun v => quad S (fun k => (v k : ℝ))
  have hq : ∀ γ : GL (Fin (n + 1)) ℤ,
      Reduce.act (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S (Fin.last n) (Fin.last n) = q (row γ) :=
    fun γ => act_apply_self _ _ _
  let s := {v | q v ≤ S (Fin.last n) (Fin.last n) ∧ ∃ γ : GL (Fin (n + 1)) ℤ, row γ = v}
  have hs : s.Finite := (hS.finite_le (S (Fin.last n) (Fin.last n))).subset fun v hv => hv.1
  have hne : s.Nonempty := ⟨row 1, by rw [← hq, Units.val_one, act_one], 1, rfl⟩
  obtain ⟨v, ⟨hv, γ, rfl⟩, hmin⟩ := Set.exists_min_image s q hs hne
  refine ⟨γ, fun δ => ?_⟩
  rw [hq, hq]
  by_cases h : q (row δ) ≤ S (Fin.last n) (Fin.last n)
  · exact hmin _ ⟨h, δ, rfl⟩
  · exact hv.trans (le_of_not_ge h)

theorem act_swap_last {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) :
    act ((GeneralLinearGroup.swap ℤ a b : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) T b b =
      T a a := by
  have e : ((GeneralLinearGroup.swap ℤ a b : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.swap ℤ a b := rfl
  rw [act, toR, RingHom.mapMatrix_apply, e, map_swap, transpose_swap,
    mul_swap_apply_right, swap_mul_apply_right]

theorem exists_reduced : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ), PD S →
    ∃ γ : GL (Fin n) ℤ, IsReduced n (act (γ : Matrix (Fin n) (Fin n) ℤ) S)
  | 0, _, _ => ⟨1, trivial⟩
  | n + 1, S, hS => by
    obtain ⟨γ₀, hmin⟩ := hS.exists_min
    set S₁ := act (γ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S with hS₁def
    have hS₁ : PD S₁ := hS.act γ₀
    obtain ⟨δ, hδ⟩ := exists_reduced n (schur S₁) hS₁.schur
    set c := S₁ (Fin.last n) (Fin.last n) with hc
    have hc0 : 0 < c := hS₁.diag_pos _
    let b : Fin n → ℝ := fun i =>
      ∑ k, ((δ : Matrix (Fin n) (Fin n) ℤ) i k : ℝ) * S₁ k.castSucc (Fin.last n)
    let m : Fin n → ℤ := fun i => -round (b i / c)
    let X : GL (Fin (n + 1)) ℤ := blkGL δ m
    have hX : act (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S₁ =
        blk (toR (δ : Matrix (Fin n) (Fin n) ℤ)) (fun i => (m i : ℝ)) * S₁ *
          (blk (toR (δ : Matrix (Fin n) (Fin n) ℤ)) (fun i => (m i : ℝ)))ᵀ := by
      change toR (blk (δ : Matrix (Fin n) (Fin n) ℤ) m) * S₁ * (toR (blk (δ : Matrix (Fin n) (Fin n) ℤ) m))ᵀ = _
      rw [toR_blk]
    set S₃ := act (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S₁ with hS₃def
    have hS₃ : PD S₃ := hS₁.act X
    have h3ll : S₃ (Fin.last n) (Fin.last n) = c := by rw [hX, conj_blk_last_last]
    have h3cl : ∀ i, S₃ i.castSucc (Fin.last n) = b i + (m i : ℝ) * c := by
      intro i
      rw [hX, conj_blk_cs_last]
      rfl
    have h3schur : schur S₃ = act (δ : Matrix (Fin n) (Fin n) ℤ) (schur S₁) := by
      rw [hX, schur_conj_blk _ _ _ hc0.ne']
      rfl
    have hmin3 : ∀ ε : GL (Fin (n + 1)) ℤ,
        c ≤ act (ε : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) S₃ (Fin.last n) (Fin.last n) := by
      intro ε
      have := hmin (ε * X * γ₀)
      rwa [Units.val_mul, Units.val_mul, act_mul, act_mul] at this
    have hred1 : ∀ i : Fin n, |S₃ i.castSucc (Fin.last n) / S₃ (Fin.last n) (Fin.last n)| ≤ 1 / 2 := by
      intro i
      rw [h3cl, h3ll]
      have : (b i + (m i : ℝ) * c) / c = b i / c - round (b i / c) := by
        simp only [m, Int.cast_neg]
        field_simp
        ring
      rw [this]
      exact abs_sub_round _
    refine ⟨X * γ₀, ?_⟩
    rw [Units.val_mul, act_mul]
    show IsReduced (n + 1) S₃
    refine ⟨hred1, fun i _ => ?_, ?_⟩
    · have hsw := hmin3 (GeneralLinearGroup.swap ℤ i.castSucc (Fin.last n))
      rw [act_swap_last] at hsw
      have hr := hred1 i
      rw [h3ll] at hr ⊢
      simp only [schur]
      rw [hS₃.symm_apply i.castSucc (Fin.last n), h3ll]
      set r := S₃ i.castSucc (Fin.last n)
      have ht := abs_le.mp hr
      have e : r * r / c = (r / c) * (r / c) * c := by
        field_simp
      rw [e]
      have htt : r / c * (r / c) ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      nlinarith [mul_le_mul_of_nonneg_right htt hc0.le]
    · rw [h3schur]
      exact hδ

theorem udu_last_last (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin (n + 1) → ℝ)
    (h1 : U (Fin.last n) (Fin.last n) = 1) (hl : ∀ j : Fin (n + 1), j < Fin.last n → U (Fin.last n) j = 0) :
    (U * diagonal d * Uᵀ) (Fin.last n) (Fin.last n) = d (Fin.last n) := by
  rw [conj_apply]
  simp only [Fin.sum_univ_castSucc, diagonal_apply, h1]
  simp [hl _ (Fin.castSucc_lt_last _)]

def diagOf : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ
  | 0, _ => fun i => i.elim0
  | n + 1, S => fun k => Fin.lastCases (motive := fun _ => ℝ) (S (Fin.last n) (Fin.last n))
      (diagOf n (schur S)) k

theorem IsReduced.exists_udu : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ), PD S → IsReduced n S →
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), (∀ i, U i i = 1) ∧
      (∀ i j, j < i → U i j = 0) ∧ (∀ i j, i < j → |U i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
      (∀ i j : Fin n, (j : ℕ) = i + 1 → 3 / 4 * d j ≤ d i) ∧ S = U * diagonal d * Uᵀ ∧
      d = diagOf n S
  | 0, S, _, _ => ⟨1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, by ext i; exact i.elim0, by funext i; exact i.elim0⟩
  | n + 1, S, hS, hR => by
    obtain ⟨hr1, hr2, hr3⟩ := hR
    obtain ⟨U', d', hU1, hU0, hUb, hd0, hdr, hSeq, hdd⟩ := exists_udu n (schur S) hS.schur hr3
    set c := S (Fin.last n) (Fin.last n) with hc
    have hc0 : 0 < c := hS.diag_pos _
    let col : Fin n → ℝ := fun i => S i.castSucc (Fin.last n) / c
    let d : Fin (n + 1) → ℝ := fun k => Fin.lastCases (motive := fun _ => ℝ) c d' k
    refine ⟨blk U' col, d, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i => ?_,
      fun i j hij => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [hU1]
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j => simp
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last i).le)
        | cast j => simpa using hU0 i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    · induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa [col] using hr1 i
        | cast j => simpa using hUb i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    · induction i using Fin.lastCases with
      | last => simpa [d] using hc0
      | cast i => simpa [d] using hd0 i
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => simp at hij
        | cast i =>
          have hi : (i : ℕ) + 1 = n := by simpa using hij.symm
          have key : schur S i i = d' i := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            have hil : i = Fin.last m := Fin.ext (by simp; omega)
            subst hil
            rw [hSeq]
            refine udu_last_last U' d' (hU1 _) fun j hj => hU0 _ _ hj
          simpa [d, key] using hr2 i hi
      | cast j =>
        induction i using Fin.lastCases with
        | last =>
          exfalso
          have := j.isLt
          simp at hij
          omega
        | cast i => simpa [d] using hdr i j (by simpa using hij)
    · have e2 : ∀ k : Fin n, diagonal d k.castSucc (Fin.last n) = 0 := fun k => by
        simp [Fin.castSucc_ne_last]
      have e3 : ∀ l : Fin n, diagonal d (Fin.last n) l.castSucc = 0 := fun l => by
        simp [(Fin.castSucc_ne_last l).symm]
      have e4 : diagonal d (Fin.last n) (Fin.last n) = c := by simp [d]
      ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rw [conj_blk_last_last, e4]
        | cast j =>
          rw [conj_blk_last_cs]
          simp only [e3, zero_mul, Finset.sum_const_zero, zero_add, e4, col]
          rw [hS.symm_apply j.castSucc (Fin.last n)]
          field_simp
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [conj_blk_cs_last]
          simp only [e2, mul_zero, Finset.sum_const_zero, zero_add, e4, col]
          field_simp
        | cast j =>
          rw [conj_blk_cs_cs]
          have e1 : ∑ k, ∑ l, U' i k * diagonal d k.castSucc l.castSucc * U' j l =
              schur S i j := by
            rw [hSeq, conj_apply]
            simp [d, diagonal_apply]
          simp only [e2, e3, e4, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, e1]
          simp only [schur, col]
          rw [← hc, hS.symm_apply j.castSucc (Fin.last n)]
          field_simp
          ring
    · funext k
      induction k using Fin.lastCases with
      | last => simpa [d, diagOf] using hc
      | cast k => simp [d, diagOf, hdd]

end Selberg.Automorphic.Reduce
