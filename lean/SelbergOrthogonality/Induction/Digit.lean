module

public import SelbergOrthogonality.Induction.LocalBase
public import SelbergOrthogonality.Induction.Flag

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

def q (p : ℕ) [Fact p.Prime] := ‖(p : ℚ_[p])‖

theorem q_lt (p : ℕ) [Fact p.Prime] : q p < 1 := Padic.norm_p_lt_one

theorem q_pos (p : ℕ) [Fact p.Prime] : 0 < q p := norm_pos_iff.mpr p_ne_zero'

theorem small {x : ℚ_[p]} : ‖x‖ ≤ q p ↔ ‖x‖ < 1 := by
  simpa [q,Padic.norm_p] using Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)

theorem sub_small {x y z : ℚ_[p]} (h : ‖x-y‖ ≤ q p) (k : ‖y-z‖ ≤ q p) :
    ‖x-z‖ ≤ q p := by
  simpa using (Padic.nonarchimedean (x-y) (y-z)).trans (max_le h k)

theorem near_norm {x y : ℚ_[p]} (h : ‖x-y‖ ≤ q p) : ‖x‖ ≤ q p ↔ ‖y‖ ≤ q p := by
  constructor
  · intro hx
    rw [norm_sub_rev] at h
    simpa using (Padic.nonarchimedean (y-x) x).trans (max_le h hx)
  · intro hy
    simpa using (Padic.nonarchimedean (x-y) y).trans (max_le h hy)

def digit (z : ℚ_[p]) : Fin p :=
  if h : ‖z‖ ≤ 1 then ⟨(exists_digit h).choose,(exists_digit h).choose_spec.1⟩ else 0

theorem digit_spec {z : ℚ_[p]} (h : ‖z‖ ≤ 1) : ‖z - ((digit z).val : ℚ_[p])‖ ≤ q p := by
  unfold digit
  rw [dite_eq_left h]
  have h1 := (exists_digit h).choose_spec.2
  rw [norm_div,div_le_one (norm_pos_iff.mpr p_ne_zero')] at h1
  exact h1

theorem digit_eq {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : digit x = digit y) :
    ‖x-y‖ ≤ q p := by
  have he := digit_spec hx
  rw [h] at he
  exact sub_small he (by rw [norm_sub_rev]; exact digit_spec hy)

theorem digit_sep {a b : Fin p} (h : ‖(a.val : ℚ_[p]) - (b.val : ℚ_[p])‖ ≤ q p) : a = b := by
  have hd : ‖(((a.val : ℤ) - b.val : ℤ) : ℚ_[p])‖ < 1 := by
    push_cast
    exact small.mp h
  rw [Padic.norm_intCast_lt_one_iff] at hd
  have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  exact Fin.ext (by omega)

theorem digit_zero {z : ℚ_[p]} (h : ‖z‖ ≤ 1) : digit z = 0 ↔ ‖z‖ ≤ q p := by
  constructor
  · intro hz
    simpa [hz] using digit_spec h
  · intro hz
    apply digit_sep
    simpa using (near_norm (digit_spec h)).mp hz

theorem vec_small {A : Mat p n} (hA : Integral A) {x : Fin n → ℚ_[p]} {C : ℝ}
    (hc : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C) (j : Fin n) : ‖(x ᵥ* A) j‖ ≤ C := by
  rw [vecMul,dotProduct]
  refine norm_sum_le' _ _ hc fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hA i j)).trans (hx i)

theorem vec_cancel {g : G p n} (hg : g ∈ K p n) {x y : Fin n → ℚ_[p]}
    (h : ∀ i, ‖(x ᵥ* g.val) i - (y ᵥ* g.val) i‖ ≤ q p) (i : Fin n) :
    ‖x i - y i‖ ≤ q p := by
  have h1 : ∀ i, ‖((x-y) ᵥ* g.val) i‖ ≤ q p := by
    simpa [sub_vecMul] using h
  have h2 := vec_small (mem_K_iff.mp hg).2 (q_pos p).le h1 i
  rwa [vecMul_vecMul,Units.mul_inv,vecMul_one,Pi.sub_apply] at h2

def Focus (g : G p n) (i l : Fin n) : Prop :=
  ‖g.val l i‖ = 1 ∧ ∀ j, j ≠ l → ‖g.val j i‖ ≤ q p

theorem focus_norm {g : G p n} (hg : g ∈ K p n) {i l : Fin n}
    (hc : ∀ j, j ≠ l → ‖g.val j i‖ ≤ q p) : Focus g i l := by
  refine ⟨le_antisymm ((mem_K_iff.mp hg).1 l i) ?_, hc⟩
  by_contra! h
  have he : ‖((g⁻¹).val * g.val) i i‖ ≤ q p := by
    rw [Matrix.mul_apply]
    refine norm_sum_le' _ _ (q_pos p).le fun j _ => ?_
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ((mem_K_iff.mp hg).2 i j)).trans
    rcases eq_or_ne j l with rfl | hn
    · exact small.mpr h
    exact hc j hn
  rw [Units.inv_mul,Matrix.one_apply_eq,norm_one] at he
  exact (q_lt p).not_ge he

def rowVec (l : Fin n) (x : Fin n → Fin p) (r : Fin n) : ℚ_[p] :=
  if r = l then 1 else (x r).val

theorem rowVec_bound (l : Fin n) (x : Fin n → Fin p) (r : Fin n) :
    ‖rowVec l x r‖ ≤ 1 := by
  unfold rowVec
  split
  · exact norm_one.le
  exact_mod_cast Padic.norm_int_le_one (((x r).val : ℕ) : ℤ)

theorem row_focus {g : G p n} {i l : Fin n} (h : Focus g i l) (x : Fin n → Fin p) :
    ‖(rowVec l x ᵥ* g.val) i - g.val l i‖ ≤ q p := by
  rw [vecMul,dotProduct,← add_sum_erase _ _ (mem_univ l),show rowVec l x l = 1 by simp [rowVec],
    one_mul,add_sub_cancel_left]
  refine norm_sum_le' _ _ (q_pos p).le fun j hj => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rowVec_bound l x j)).trans (h.2 j (mem_erase.mp hj).1)

def rowCode (g : G p n) (i l : Fin n) (x : Fin n → Fin p) (j : Fin n) : Fin p :=
  if j = i then x l else digit ((rowVec l x ᵥ* g.val) j)

theorem row_injective {g : G p n} (hg : g ∈ K p n) {i l : Fin n} (h : Focus g i l) :
    Function.Injective (rowCode g i l) := by
  intro x y he
  have ha (z : Fin n → Fin p) := vec_small (mem_K_iff.mp hg).1 zero_le_one (rowVec_bound l z)
  have hh : ∀ j, ‖(rowVec l x ᵥ* g.val) j - (rowVec l y ᵥ* g.val) j‖ ≤ q p := by
    intro j
    by_cases hj : j = i
    · subst j
      exact sub_small (row_focus h _) (by rw [norm_sub_rev]; exact row_focus h _)
    exact digit_eq (ha x j) (ha y j) (by simpa [rowCode,hj] using congrFun he j)
  funext j
  by_cases hj : j = l
  · subst j
    simpa [rowCode] using congrFun he i
  exact digit_sep (by simpa [rowVec,hj] using vec_cancel hg hh j)

end Selberg.Induction.PadicModel
