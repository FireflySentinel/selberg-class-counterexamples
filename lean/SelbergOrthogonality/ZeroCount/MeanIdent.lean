module

public import SelbergOrthogonality.ZeroCount.MeanBlocks
public import SelbergOrthogonality.ZeroCount.LocalLaw

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open Selberg.RadialEuler

namespace Selberg.ZeroCount

variable {d b cW ϑ Q κ η C₂ Cls : ℝ} {K : ℝ → ℝ} {lv : JointLevels} {X : JointData lv.L}

theorem tail_term_le (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {J : ℕ} (hJ : X.i₀ ≤ J) {x t R : ℝ} (hx1 : σ₁ ≤ x)
    (hx2 : x ≤ 1 - σ₁) (hR : |t| ≤ R) (i : ℕ) :
    ‖if J ≤ i then ∑ l : Fin lv.L, blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + (t : ℂ) * I)
        else 0‖ ≤
      lv.L * (|K σ₁| * Q ^ (-(b / 4)) * (2 + R) ^ lv.k) *
        ((2 : ℝ) ^ (-(lv.u0 * lv.k - 1))) ^ i := by
  have hQ0 : 0 < Q ^ (-(b / 4)) := Real.rpow_pos_of_pos hQ _
  have hR0 : 0 ≤ R := (abs_nonneg t).trans hR
  split_ifs with h
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ l : Fin lv.L, ‖blockE (2 ^ i) (X.ba i l) (X.bv i l) ((x : ℂ) + (t : ℂ) * I)‖ ≤
        |K σ₁| * Q ^ (-(b / 4)) * (2 + R) ^ lv.k * ((2 : ℝ) ^ (-(lv.u0 * lv.k - 1))) ^ i := by
      intro l
      refine (block_pt hspec hQ hσ₁ (hJ.trans h) hx1 hx2).trans ?_
      have hθ := theta_pos hlv l (show 0 ≤ x by linarith)
      have h1 : ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) ≤
          ((2 : ℝ) ^ i) ^ (-(lv.u0 * lv.k - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
      rw [two_pow_rpow i (-(lv.u0 * lv.k - 1))] at h1
      have h2 : (2 + |t|) ^ lv.k ≤ (2 + R) ^ lv.k :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h3 : 0 ≤ ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) := by positivity
      calc |K σ₁| * Q ^ (-(b / 4)) * (2 + |t|) ^ lv.k *
            ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x))
          ≤ |K σ₁| * Q ^ (-(b / 4)) * (2 + R) ^ lv.k *
            ((2 : ℝ) ^ i) ^ (-(lv.u l * lv.k - lv.rho l + x)) := by gcongr
        _ ≤ |K σ₁| * Q ^ (-(b / 4)) * (2 + R) ^ lv.k *
            ((2 : ℝ) ^ (-(lv.u0 * lv.k - 1))) ^ i :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [norm_zero]
    positivity

theorem tail_bound_summable (hlv : LevelProps d b lv) (c : ℝ) :
    Summable fun i : ℕ => c * ((2 : ℝ) ^ (-(lv.u0 * lv.k - 1))) ^ i := by
  obtain ⟨h0, h1⟩ := geom_ratio (show 0 < lv.u0 * lv.k - 1 by linarith [ku0_gt hlv])
  exact (summable_geometric_of_lt_one h0.le h1).mul_left c

theorem tail_summable (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) (hlv : LevelProps d b lv)
    (hQ : 0 < Q) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {J : ℕ} (hJ : X.i₀ ≤ J) {s : ℂ} (h1 : σ₁ ≤ s.re)
    (h2 : s.re ≤ 1 - σ₁) :
    Summable fun i => if J ≤ i then ∑ l : Fin lv.L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s else 0 := by
  have hs : s = ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * I := (Complex.re_add_im s).symm
  rw [hs]
  exact Summable.of_norm_bounded (tail_bound_summable hlv _)
    (tail_term_le hspec hlv hQ hσ₁ hJ h1 h2 le_rfl)

theorem sum_dyadic_atoms (c : ℕ → ℂ) {i₀ I : ℕ} (hI : i₀ ≤ I) :
    ∑ i ∈ Finset.Ico i₀ I, ∑ n ∈ Finset.Ioc (2 ^ i) (2 * 2 ^ i), c n =
      ∑ n ∈ Finset.Ioc (2 ^ i₀) (2 ^ I), c n := by
  induction I, hI using Nat.le_induction with
  | base => simp
  | succ I hI ih =>
    rw [Finset.sum_Ico_succ_top hI, ih, ← pow_succ',
      Finset.sum_Ioc_consecutive _ (Nat.pow_le_pow_right two_pos hI)
        (Nat.pow_le_pow_right two_pos (Nat.le_succ I))]

theorem eFull_sub_pN (hspec : JointSpec d b cW ϑ Q κ η C₂ Cls K lv X) {I : ℕ} (hI : X.i₀ ≤ I)
    {s : ℂ}
    (hsum : Summable fun i => if X.i₀ ≤ i then
      ∑ l : Fin lv.L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s else 0)
    (hsum' : Summable fun i => if I ≤ i then
      ∑ l : Fin lv.L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s else 0) :
    eFull X.i₀ X.a₀ X.v₀ X.ba X.bv s - pN X.F (2 ^ I + 1) s =
      (∫ y in (0 : ℝ)..(2 ^ X.i₀ : ℝ), X.v₀ y * (y : ℂ) ^ (-s)) +
        (∑ i ∈ Finset.Ico X.i₀ I, ∑ l : Fin lv.L,
          ∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)), X.bv i l y * (y : ℂ) ^ (-s)) +
        ∑' i, (if I ≤ i then ∑ l : Fin lv.L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s else 0) := by
  set blk : ℕ → ℂ := fun i => ∑ l : Fin lv.L, blockE (2 ^ i) (X.ba i l) (X.bv i l) s with hblk
  set atom : ℕ → ℂ := fun n => X.F n * (n : ℂ) ^ (-s) with hatom
  set cont : ℕ → ℂ := fun i => ∑ l : Fin lv.L,
    ∫ y in ((2 ^ i : ℕ) : ℝ)..(2 * ((2 ^ i : ℕ) : ℝ)), X.bv i l y * (y : ℂ) ^ (-s) with hcont
  have hblk_eq : ∀ i, X.i₀ ≤ i → blk i = ∑ n ∈ Finset.Ioc (2 ^ i) (2 * 2 ^ i), atom n + cont i := by
    intro i hi
    simp only [hblk, hcont, hatom, blockE, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.sum_mul]
    congr 1
    refine hspec.atoms_blocks i hi n ?_
    rwa [pow_succ']
  have htail : ∑' i, (if X.i₀ ≤ i then blk i else 0) =
      ∑ i ∈ Finset.Ico X.i₀ I, blk i + ∑' i, (if I ≤ i then blk i else 0) := by
    rw [← hsum.sum_add_tsum_nat_add I, ← hsum'.sum_add_tsum_nat_add I]
    have e1 : ∑ i ∈ Finset.range I, (if X.i₀ ≤ i then blk i else 0) =
        ∑ i ∈ Finset.Ico X.i₀ I, blk i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [Finset.mem_Ico, and_comm]
    have e2 : ∑ i ∈ Finset.range I, (if I ≤ i then blk i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [not_le.mpr (Finset.mem_range.mp hi)]
    have e3 : ∀ j, (if X.i₀ ≤ j + I then blk (j + I) else 0) =
        (if I ≤ j + I then blk (j + I) else 0) := fun j => by
      simp [show X.i₀ ≤ j + I by omega]
    rw [e1, e2, zero_add]
    congr 1
    exact tsum_congr e3
  have hfin : ∑ i ∈ Finset.Ico X.i₀ I, blk i =
      ∑ n ∈ Finset.Ioc (2 ^ X.i₀) (2 ^ I), atom n + ∑ i ∈ Finset.Ico X.i₀ I, cont i := by
    rw [Finset.sum_congr rfl fun i hi => hblk_eq i (Finset.mem_Ico.mp hi).1,
      Finset.sum_add_distrib, sum_dyadic_atoms atom hI]
  have hzero : 1 + ∑ n ∈ Finset.Icc 1 (2 ^ X.i₀), X.a₀ n * (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 (2 ^ X.i₀), atom n := by
    have h1 : X.F 1 = 1 := hspec.selberg.1.1
    have hd : ∑ n ∈ Finset.Icc 1 (2 ^ X.i₀), (atom n - X.a₀ n * (n : ℂ) ^ (-s)) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [hatom, h1, hspec.atoms_initial.1]
      · intro n hn hn1
        have hn' := Finset.mem_Icc.mp hn
        rw [hatom]
        simp only
        rw [hspec.atoms_initial.2 n (by omega) hn'.2, sub_self]
      · intro h
        exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩) h
    rw [Finset.sum_sub_distrib] at hd
    rw [← hd]
    ring
  have hpN : pN X.F (2 ^ I + 1) s = ∑ n ∈ Finset.Icc 1 (2 ^ X.i₀), atom n +
      ∑ n ∈ Finset.Ioc (2 ^ X.i₀) (2 ^ I), atom n := by
    unfold pN
    have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by ext; simp; omega
    rw [Finset.Ico_add_one_right_eq_Icc, e, e,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_right two_pos hI)]
  unfold eFull eZero
  rw [htail, hfin, hpN, ← hzero]
  simp only [hcont]
  ring

end Selberg.ZeroCount
