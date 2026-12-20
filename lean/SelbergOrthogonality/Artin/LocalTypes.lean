module

public import SelbergDefinitions.Artin.LocalTypes
public import SelbergOrthogonality.Artin.Blaschke
public import SelbergOrthogonality.Artin.Euler

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Selberg.Artin

def pr (a b : ℝ) : List ℂ := [⟨a, b⟩, ⟨a, -b⟩]

theorem psum_append (Z Z' : List ℂ) (k : ℕ) : psum (Z ++ Z') k = psum Z k + psum Z' k := by
  simp [psum]

theorem psum_pr_one (a b : ℝ) : psum (pr a b) 1 = ((2 * a : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [psum, pr]; ring

theorem psum_pr_two (a b : ℝ) : psum (pr a b) 2 = ((2 * (a ^ 2 - b ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [psum, pr, pow_two] <;> ring

theorem psum_pr_three (a b : ℝ) : psum (pr a b) 3 = ((2 * (a ^ 3 - 3 * a * b ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [psum, pr, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem psum_real (r : ℝ) (k : ℕ) : psum [(r : ℂ)] k = ((r ^ k : ℝ) : ℂ) := by
  simp [psum]

theorem norm_mk_lt {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) : ‖(⟨a, b⟩ : ℂ)‖ < 1 := by
  have h1 := Complex.sq_norm (⟨a, b⟩ : ℂ)
  rw [Complex.normSq_mk] at h1
  have h2 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 < 1 := by rw [h1]; nlinarith
  nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]

theorem pr_norm {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) : ∀ z ∈ pr a b, ‖z‖ < 1 := by
  intro z hz
  simp only [pr, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact norm_mk_lt h
  · exact norm_mk_lt (by nlinarith)

theorem pr_conj (a b : ℝ) : ((pr a b).map (starRingEnd ℂ)).Perm (pr a b) := by
  have e1 : conj (⟨a, b⟩ : ℂ) = ⟨a, -b⟩ := by apply Complex.ext <;> simp
  have e2 : conj (⟨a, -b⟩ : ℂ) = ⟨a, b⟩ := by apply Complex.ext <;> simp
  simp only [pr, List.map_cons, List.map_nil, e1, e2]
  exact List.Perm.swap _ _ _

theorem real_conj (r : ℝ) : ([(r : ℂ)].map (starRingEnd ℂ)).Perm [(r : ℂ)] := by
  simp

def z11 : List ℂ := [((2 / 3 : ℝ) : ℂ), ((2 / 3 : ℝ) : ℂ)] ++ pr (-1 / 2) (√11 / 6) ++
  pr (5 / 6) (√3 / 6)

def zww : List ℂ := [((1 / 2 : ℝ) : ℂ)] ++ pr (-1 / 2) (√2 / 2) ++ pr (-1 / 4) (√7 / 4)

def zpm : List ℂ := pr (3 / 4) (1 / 4) ++ pr (-3 / 4) (1 / 4)

theorem sq_sqrt' (x : ℝ) (hx : 0 ≤ x) : √x ^ 2 = x := Real.sq_sqrt hx

theorem psum_z11 {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : psum z11 k = 2 := by
  have h11 := sq_sqrt' 11 (by norm_num)
  have h3 := sq_sqrt' 3 (by norm_num)
  have e : z11 = [((2 / 3 : ℝ) : ℂ)] ++ [((2 / 3 : ℝ) : ℂ)] ++ pr (-1 / 2) (√11 / 6) ++
      pr (5 / 6) (√3 / 6) := rfl
  rw [e, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  interval_cases k
  · simp only [psum_append, psum_real, psum_pr_one]
    push_cast; ring
  · simp only [psum_append, psum_real, psum_pr_two]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_inj]
    simp only [div_pow, h11, h3]
    norm_num
  · simp only [psum_append, psum_real, psum_pr_three]
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_inj]
    simp only [div_pow, h11, h3]
    norm_num

theorem psum_zww_one : psum zww 1 = -1 := by
  simp only [zww, psum_append, psum_real, psum_pr_one]
  push_cast; ring

theorem psum_zww_two : psum zww 2 = -1 := by
  have h2 := sq_sqrt' 2 (by norm_num)
  have h7 := sq_sqrt' 7 (by norm_num)
  simp only [zww, psum_append, psum_real, psum_pr_two]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add]
  simp only [div_pow, h2, h7]
  norm_num

theorem psum_zww_three : psum zww 3 = 2 := by
  have h2 := sq_sqrt' 2 (by norm_num)
  have h7 := sq_sqrt' 7 (by norm_num)
  simp only [zww, psum_append, psum_real, psum_pr_three]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add]
  simp only [div_pow, h2, h7]
  norm_num

theorem psum_zpm_one : psum zpm 1 = 0 := by
  simp only [zpm, psum_append, psum_pr_one]
  push_cast; ring

theorem psum_zpm_two : psum zpm 2 = 2 := by
  simp only [zpm, psum_append, psum_pr_two]
  push_cast; ring

theorem psum_zpm_three : psum zpm 3 = 0 := by
  simp only [zpm, psum_append, psum_pr_three]
  push_cast; ring

theorem z11_norm : ∀ z ∈ z11, ‖z‖ < 1 := by
  have h11 := sq_sqrt' 11 (by norm_num)
  have h3 := sq_sqrt' 3 (by norm_num)
  intro z hz
  simp only [z11, List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hz
    rw [hz, Complex.norm_real, Real.norm_eq_abs]; norm_num
  · exact pr_norm (by simp only [div_pow, h11]; norm_num) z hz
  · exact pr_norm (by simp only [div_pow, h3]; norm_num) z hz

theorem zww_norm : ∀ z ∈ zww, ‖z‖ < 1 := by
  have h2 := sq_sqrt' 2 (by norm_num)
  have h7 := sq_sqrt' 7 (by norm_num)
  intro z hz
  simp only [zww, List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [hz, Complex.norm_real, Real.norm_eq_abs]; norm_num
  · exact pr_norm (by simp only [div_pow, h2]; norm_num) z hz
  · exact pr_norm (by simp only [div_pow, h7]; norm_num) z hz

theorem zpm_norm : ∀ z ∈ zpm, ‖z‖ < 1 := by
  intro z hz
  simp only [zpm, List.mem_append] at hz
  rcases hz with hz | hz
  · exact pr_norm (by norm_num) z hz
  · exact pr_norm (by norm_num) z hz

theorem z11_conj : (z11.map (starRingEnd ℂ)).Perm z11 := by
  simp only [z11, List.map_append]
  exact (((real_conj _).append (real_conj _)).append (pr_conj _ _)).append (pr_conj _ _)

theorem zww_conj : (zww.map (starRingEnd ℂ)).Perm zww := by
  simp only [zww, List.map_append]
  exact ((real_conj _).append (pr_conj _ _)).append (pr_conj _ _)

theorem zpm_conj : (zpm.map (starRingEnd ℂ)).Perm zpm := by
  simp only [zpm, List.map_append]
  exact (pr_conj _ _).append (pr_conj _ _)

end Selberg.Artin
