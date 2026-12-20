module

public import SelbergDefinitions.Automorphic.Local.Basic
public import Mathlib

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_le' {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {C : ℝ} (h0 : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 h

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem bnd_pos (m : ℤ) : (0 : ℝ) < (p : ℝ) ^ m := zpow_pos (by linarith [one_lt_p (p := p)]) m

theorem bnd_le_one (m : ℕ) : (p : ℝ) ^ (-(m : ℤ)) ≤ 1 :=
  zpow_le_one_of_nonpos₀ (one_lt_p (p := p)).le (by omega)

theorem bnd_anti {m m' : ℕ} (h : m ≤ m') : (p : ℝ) ^ (-(m' : ℤ)) ≤ (p : ℝ) ^ (-(m : ℤ)) :=
  zpow_le_zpow_right₀ (one_lt_p (p := p)).le (by omega)

theorem norm_one_apply_le {n : ℕ} (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem Near.integral {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ_[p]} (h : Near m A) :
    Integral A := by
  intro i j
  calc ‖A i j‖ = ‖(A i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j) +
        (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ := by rw [sub_add_cancel]
    _ ≤ max ‖A i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖
        ‖(1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ := Padic.nonarchimedean _ _
    _ ≤ 1 := max_le ((h i j).trans (bnd_le_one m)) (norm_one_apply_le i j)

theorem Near.mono {n m m' : ℕ} {A : Matrix (Fin n) (Fin n) ℚ_[p]} (h : Near m' A) (hm : m ≤ m') :
    Near m A := fun i j => (h i j).trans (bnd_anti hm)

theorem Integral.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : Integral A)
    (hB : Integral B) : Integral (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_le' _ _ zero_le_one fun l _ => ?_
  rw [norm_mul]
  calc ‖A i l‖ * ‖B l j‖ ≤ 1 * 1 := mul_le_mul (hA i l) (hB l j) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem congr_anti {n m m' : ℕ} (h : m ≤ m') : congr (p := p) n m' ≤ congr n m :=
  fun _ hk => ⟨hk.1.mono h, hk.2.mono h⟩

def StdChar (ψ : AddChar ℚ_[p] ℂ) : Prop := ∀ x, ψ x = 1 ↔ ‖x‖ ≤ 1

def Unip {n : ℕ} (u : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop :=
  (∀ i, u i i = 1) ∧ ∀ i j, j < i → u i j = 0

def psiN (ψ : AddChar ℚ_[p] ℂ) {n : ℕ} (u : Matrix (Fin n) (Fin n) ℚ_[p]) : ℂ := ψ (superSum u)

def eLast (n : ℕ) : Fin n → ℚ_[p] := fun i => if n = (i : ℕ) + 1 then 1 else 0

def lastRow {n : ℕ} (h : Matrix (Fin n) (Fin n) ℚ_[p]) : Fin n → ℚ_[p] := vecMul (eLast n) h

def lastEntry {n : ℕ} (x : Fin n → ℚ_[p]) : ℚ_[p] :=
  ∑ i : Fin n, if n = (i : ℕ) + 1 then x i else 0

def InLoc {n : ℕ} (j : ℕ) (h : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop :=
  ∀ i, ‖lastRow h i - eLast n i‖ ≤ (p : ℝ) ^ (-(j : ℤ))

theorem lastRow_mul {n : ℕ} (h k : Matrix (Fin n) (Fin n) ℚ_[p]) :
    lastRow (h * k) = vecMul (lastRow h) k := by
  simp [lastRow, Matrix.vecMul_vecMul]

theorem lastRow_one (n : ℕ) : lastRow (1 : Matrix (Fin n) (Fin n) ℚ_[p]) = eLast n := by
  simp [lastRow]

theorem lastEntry_eq_dot {n : ℕ} (x : Fin n → ℚ_[p]) : lastEntry x = eLast n ⬝ᵥ x := by
  simp [lastEntry, eLast, dotProduct]

theorem lastEntry_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b : Fin n → ℚ_[p]) :
    lastEntry (A *ᵥ b) = lastRow A ⬝ᵥ b := by
  rw [lastEntry_eq_dot, lastRow, Matrix.dotProduct_mulVec]

theorem eLast_unip {n : ℕ} {u : Matrix (Fin n) (Fin n) ℚ_[p]} (hu : Unip u) :
    lastRow u = eLast n := by
  funext j
  have hj := j.isLt
  have key : lastRow u j = u ⟨n - 1, by omega⟩ j := by
    simp only [lastRow, vecMul, dotProduct, eLast, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · split_ifs with h
      · rfl
      · exact absurd (by simp; omega) h
    · intro b _ hb
      split_ifs with h
      · exact absurd (Fin.ext (by simp; omega)) hb
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [key]
  unfold eLast
  split_ifs with h
  · have : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
    rw [this, hu.1]
  · exact hu.2 _ _ (Fin.lt_def.mpr (by simp; omega))

theorem lastRow_unip_mul {n : ℕ} {u : Matrix (Fin n) (Fin n) ℚ_[p]} (hu : Unip u)
    (h : Matrix (Fin n) (Fin n) ℚ_[p]) : lastRow (u * h) = lastRow h := by
  rw [lastRow_mul, eLast_unip hu, lastRow]

theorem norm_eLast_le {n : ℕ} (i : Fin n) : ‖eLast (p := p) n i‖ ≤ 1 := by
  unfold eLast; split_ifs <;> simp

theorem norm_dot_le {n : ℕ} (x y : Fin n → ℚ_[p]) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, ‖x i‖ ≤ a) (hy : ∀ i, ‖y i‖ ≤ b) : ‖x ⬝ᵥ y‖ ≤ a * b :=
  norm_sum_le' _ _ (mul_nonneg ha hb) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (hx i) (hy i) (norm_nonneg _) ha

theorem norm_vecMul_le {n : ℕ} (x : Fin n → ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) {a : ℝ}
    (ha : 0 ≤ a) (hx : ∀ i, ‖x i‖ ≤ a) (hA : Integral A) (j : Fin n) : ‖vecMul x A j‖ ≤ a := by
  have := norm_dot_le x (fun i => A i j) ha zero_le_one hx fun i => hA i j
  rw [mul_one] at this
  exact this

theorem InLoc.mul_near {n j : ℕ} {h k : Matrix (Fin n) (Fin n) ℚ_[p]} (hh : InLoc j h)
    (hk : Near j k) : InLoc j (h * k) := by
  intro i
  have e : lastRow (h * k) i - eLast n i =
      vecMul (lastRow h - eLast n) k i + (vecMul (eLast n) (k - 1) i) := by
    rw [lastRow_mul, Matrix.sub_vecMul, Matrix.vecMul_sub, Matrix.vecMul_one]
    simp only [Pi.sub_apply]; ring
  rw [e]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · exact norm_vecMul_le _ _ (bnd_pos _).le (fun l => by rw [Pi.sub_apply]; exact hh l)
      hk.integral i
  · have := norm_dot_le (eLast (p := p) n) (fun l => (k - 1) l i) zero_le_one (bnd_pos _).le
      norm_eLast_le (fun l => by rw [Matrix.sub_apply]; exact hk l i)
    rw [one_mul] at this
    exact this

theorem InLoc.anti {n j j' : ℕ} {h : Matrix (Fin n) (Fin n) ℚ_[p]} (hh : InLoc j' h)
    (hj : j ≤ j') : InLoc j h := fun i => (hh i).trans (bnd_anti hj)

theorem inLoc_one (n j : ℕ) : InLoc j (1 : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  intro i; rw [lastRow_one, sub_self, norm_zero]; exact (bnd_pos _).le

theorem inLoc_of_lastRow_eq {n j : ℕ} {M : Matrix (Fin n) (Fin n) ℚ_[p]} (h : lastRow M = eLast n) :
    InLoc j M := fun i => by rw [h, sub_self, norm_zero]; exact (bnd_pos _).le

theorem Near.inLoc {n j : ℕ} {k : Matrix (Fin n) (Fin n) ℚ_[p]} (hk : Near j k) : InLoc j k := by
  have := (inLoc_one n j).mul_near hk
  rwa [Matrix.one_mul] at this

end Selberg.Automorphic.Local
