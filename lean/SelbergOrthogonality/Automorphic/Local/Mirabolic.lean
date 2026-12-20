module

public import SelbergOrthogonality.Automorphic.Local.Block

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem norm_eq_one_of_near {x : ℚ_[p]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖(1 : ℚ_[p])‖ = 1 := norm_one
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
    (by rw [h1]; exact h.ne)
  rw [sub_add_cancel, h1] at this
  rw [this]
  exact max_eq_right h.le

def rowM (r : Fin (n + 1) → ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] :=
  blk 1 0 (fun j => r j.castSucc) (r (Fin.last n))

def rowMinv (r : Fin (n + 1) → ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] :=
  blk 1 0 (fun j => -(r (Fin.last n))⁻¹ * r j.castSucc) (r (Fin.last n))⁻¹

theorem rowM_mul_rowMinv {r : Fin (n + 1) → ℚ_[p]} (hr : r (Fin.last n) ≠ 0) :
    rowM r * rowMinv r = 1 := by
  rw [rowM, rowMinv, blk_mul, ← blk_one]
  congr 1
  · simp
  · simp
  · funext j; simp only [Matrix.vecMul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp; ring
  · simp [hr]

theorem rowMinv_mul_rowM {r : Fin (n + 1) → ℚ_[p]} (hr : r (Fin.last n) ≠ 0) :
    rowMinv r * rowM r = 1 := by
  rw [rowM, rowMinv, blk_mul, ← blk_one]
  congr 1
  · simp
  · simp
  · funext j; simp only [Matrix.vecMul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp; ring
  · simp [hr]

open scoped Classical in
def rowU (r : Fin (n + 1) → ℚ_[p]) : GL (Fin (n + 1)) ℚ_[p] :=
  if hr : r (Fin.last n) = 0 then 1 else
    ⟨rowM r, rowMinv r, rowM_mul_rowMinv hr, rowMinv_mul_rowM hr⟩

theorem coe_rowU {r : Fin (n + 1) → ℚ_[p]} (hr : r (Fin.last n) ≠ 0) :
    ((rowU r : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = rowM r := by
  simp [rowU, hr]

theorem coe_rowU_inv {r : Fin (n + 1) → ℚ_[p]} (hr : r (Fin.last n) ≠ 0) :
    (((rowU r)⁻¹ : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) =
      rowMinv r := by
  simp [rowU, hr]

theorem lastRow_rowM (r : Fin (n + 1) → ℚ_[p]) : lastRow (rowM r) = r := by
  rw [rowM, lastRow_blk]
  funext i
  induction i using Fin.lastCases <;> simp

theorem last_ne_zero_of_loc {r : Fin (n + 1) → ℚ_[p]} {j : ℕ} (hj : 1 ≤ j)
    (hr : ∀ i, ‖r i - eLast (n + 1) i‖ ≤ (p : ℝ) ^ (-(j : ℤ))) : ‖r (Fin.last n)‖ = 1 := by
  have h := hr (Fin.last n)
  rw [eLast_succ_last] at h
  refine norm_eq_one_of_near (lt_of_le_of_lt h ?_)
  exact zpow_lt_one_of_neg₀ one_lt_p (by omega)

theorem rowU_mem_congr {r : Fin (n + 1) → ℚ_[p]} {j : ℕ} (hj : 1 ≤ j)
    (hr : ∀ i, ‖r i - eLast (n + 1) i‖ ≤ (p : ℝ) ^ (-(j : ℤ))) : rowU r ∈ congr (n + 1) j := by
  have h1 := last_ne_zero_of_loc hj hr
  have hne : r (Fin.last n) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hc : ∀ i : Fin n, ‖r i.castSucc‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := fun i => by
    have := hr i.castSucc; rwa [eLast_succ_castSucc, sub_zero] at this
  have hd : ‖r (Fin.last n) - 1‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
    have := hr (Fin.last n); rwa [eLast_succ_last] at this
  have hnear1 : Near j (1 : Matrix (Fin n) (Fin n) ℚ_[p]) := fun i k => by
    rw [sub_self, norm_zero]; exact (bnd_pos _).le
  refine ⟨?_, ?_⟩
  · rw [coe_rowU hne]
    exact near_blk hnear1 (fun _ => by rw [Pi.zero_apply, norm_zero]; exact (bnd_pos _).le) hc hd
  · rw [coe_rowU_inv hne]
    refine near_blk hnear1 (fun _ => by rw [Pi.zero_apply, norm_zero]; exact (bnd_pos _).le)
      (fun i => ?_) ?_
    · rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]; exact hc i
    · have e : (r (Fin.last n))⁻¹ - 1 = -((r (Fin.last n) - 1) * (r (Fin.last n))⁻¹) := by
        field_simp; ring
      rw [e, norm_neg, norm_mul, norm_inv, h1, inv_one, mul_one]; exact hd

theorem lastRow_rowU {r : Fin (n + 1) → ℚ_[p]} (hr : r (Fin.last n) ≠ 0) :
    lastRow ((rowU r : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = r := by
  rw [coe_rowU hr, lastRow_rowM]

def topM (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p] :=
  fun i j => M i.castSucc j.castSucc

theorem eq_blk_of_lastRow {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]}
    (h : lastRow M = eLast (n + 1)) : M = blk (topM M) (fun i => M i.castSucc (Fin.last n)) 0 1 := by
  have hc : ∀ j : Fin n, M (Fin.last n) j.castSucc = 0 := fun j => by
    have := lastRow_succ M j.castSucc
    rw [h, eLast_succ_castSucc] at this
    exact this.symm
  have hd : M (Fin.last n) (Fin.last n) = 1 := by
    have := lastRow_succ M (Fin.last n)
    rw [h, eLast_succ_last] at this
    exact this.symm
  refine blk_ext (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_
  · simp [topM]
  · simp
  · simp [hc]
  · simp [hd]

theorem lastRow_inv {Q : GL (Fin (n + 1)) ℚ_[p]}
    (h : lastRow (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1)) :
    lastRow ((Q⁻¹ : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) =
      eLast (n + 1) := by
  have e : lastRow ((Q * Q⁻¹ : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
      = eLast (n + 1) := by
    rw [mul_inv_cancel, Units.val_one, lastRow_one]
  rw [Units.val_mul, lastRow_mul, h] at e
  exact e

theorem topM_mul_of_lastRow {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]}
    (hM : lastRow M = eLast (n + 1)) (hN : lastRow N = eLast (n + 1)) :
    topM (M * N) = topM M * topM N := by
  conv_lhs => rw [eq_blk_of_lastRow hM, eq_blk_of_lastRow hN, blk_mul]
  funext i j
  simp [topM, vecMulVec]

theorem topM_one : topM (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = 1 := by
  funext i j; simp [topM, Matrix.one_apply, Fin.castSucc_inj]

open scoped Classical in
def topGL (Q : GL (Fin (n + 1)) ℚ_[p]) : GL (Fin n) ℚ_[p] :=
  if h : lastRow (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1) then
    ⟨topM (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]),
      topM ((Q⁻¹ : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]),
      by rw [← topM_mul_of_lastRow h (lastRow_inv h), ← Units.val_mul, mul_inv_cancel,
          Units.val_one, topM_one],
      by rw [← topM_mul_of_lastRow (lastRow_inv h) h, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, topM_one]⟩
  else 1

theorem coe_topGL {Q : GL (Fin (n + 1)) ℚ_[p]}
    (h : lastRow (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1)) :
    ((topGL Q : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) =
      topM (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) := by
  simp [topGL, h]

theorem coe_topGL_inv {Q : GL (Fin (n + 1)) ℚ_[p]}
    (h : lastRow (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1)) :
    (((topGL Q)⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) =
      topM ((Q⁻¹ : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) := by
  simp [topGL, h]

def topCol (Q : GL (Fin (n + 1)) ℚ_[p]) : Fin n → ℚ_[p] :=
  fun i => (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) i.castSucc (Fin.last n)

theorem eq_colU_emb {Q : GL (Fin (n + 1)) ℚ_[p]}
    (h : lastRow (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1)) :
    Q = colU (topCol Q) * emb (topGL Q) := by
  ext1
  rw [Units.val_mul, coe_colU, coe_emb, coe_topGL h, colM, embM, blk_mul]
  conv_lhs => rw [eq_blk_of_lastRow h]
  congr 1
  · simp
  · funext i; simp [topCol]
  · simp
  · simp

theorem topCol_small {Q : GL (Fin (n + 1)) ℚ_[p]} {J : ℕ} (hQ : Q ∈ congr (n + 1) J) (i : Fin n) :
    ‖topCol Q i‖ ≤ (p : ℝ) ^ (-(J : ℤ)) := by
  have := hQ.1 i.castSucc (Fin.last n)
  rwa [Matrix.one_apply_ne (Fin.castSucc_ne_last i), sub_zero] at this

theorem topGL_mem_congr {Q : GL (Fin (n + 1)) ℚ_[p]} {J : ℕ}
    (h : lastRow (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1))
    (hQ : Q ∈ congr (n + 1) J) : topGL Q ∈ congr n J := by
  have e : ∀ i j : Fin n, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) i.castSucc j.castSucc =
      (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j := fun i j => by
    simp [Matrix.one_apply, Fin.castSucc_inj]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [coe_topGL h, topM, ← e]; exact hQ.1 _ _
  · rw [coe_topGL_inv h, topM, ← e]; exact hQ.2 _ _

theorem vecMul_lastRow_inv {m : ℕ} (R : GL (Fin m) ℚ_[p]) :
    vecMul (lastRow (R : Matrix (Fin m) (Fin m) ℚ_[p])) ((R⁻¹ : GL (Fin m) ℚ_[p]) :
      Matrix (Fin m) (Fin m) ℚ_[p]) = eLast m := by
  rw [lastRow, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.vecMul_one]

theorem lastRow_mul_rowU_inv {h : GL (Fin (n + 1)) ℚ_[p]}
    (hr : lastRow (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) (Fin.last n) ≠ 0) :
    lastRow ((h * (rowU (lastRow (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])))⁻¹ :
      GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = eLast (n + 1) := by
  set r := lastRow (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
  have hR := lastRow_rowU hr
  rw [Units.val_mul, lastRow_mul]
  have := vecMul_lastRow_inv (rowU r)
  rwa [hR] at this

theorem lastRow_emb_mul (A : GL (Fin n) ℚ_[p]) (g : GL (Fin (n + 1)) ℚ_[p]) :
    lastRow ((emb A * g : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) =
      lastRow (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) := by
  rw [Units.val_mul, lastRow_mul, coe_emb, lastRow_embM, lastRow]

end Selberg.Automorphic.Local
