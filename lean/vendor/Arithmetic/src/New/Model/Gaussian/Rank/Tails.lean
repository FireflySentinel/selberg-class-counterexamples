module

public import New.Model.Gaussian.Rank.DilationSlope

@[expose] public section

open Real Discrete Set Matrix
open scoped NNReal

noncomputable section

namespace Gaussian.GaussianRank

variable {O κ κ' ι ι' : Type} [CommRing O] [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    (N : GaussianRank O) (b : κ → Label) (a : ι → Label)

abbrev rankAllOnes : ℝ := N.rank b a (.of fun _ _ => 1)

variable {b a} in

theorem rankAllOnes_mono {b' : κ' → _} {a' : ι' → _} (rows : ∀ k', ∃ k, b' k' ≤ b k)
    (columns : ∀ i', ∃ i, a' i' ≤ a i) : N.rankAllOnes b' a' ≤ N.rankAllOnes b a := by
  choose e rows using rows
  choose f columns using columns
  exact N.rank_submatrix_le b a (.of fun _ _ => 1) e f rows columns

local notation "o" => (0 : Unit → Label)

theorem pairLogVolume_dilationSlope (δ p r) : (N.dilationSlope δ).pairLogVolume p r =
    (N.rankAllOnes o (δ • Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)) - 1) / δ := by
  have row : (1 : Matrix Unit Unit O).bordered = .of fun _ _ => 1 := by simp [← Matrix.ext_iff]
  simp [ValuedModule.LogVolume.pairLogVolume, dilationSlope, row]

theorem pairLogVolume_sub_le_of_small_scale (p) {h : ℝ} (nonpos : h ≤ 0) {δ} (hδ : δ ∈ Ioc 0 1) :
    let M (δ) := (N.dilationSlope δ).pairLogVolume p
    M 1 0 - M 1 h ≤ M δ 0 - M δ h := by
  let A (r : ℝ) := Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)
  let R (a : Unit → _) := N.rankAllOnes o (Sum.elim a (δ • A h))
  have submodular : N.rankAllOnes o (δ • A h) + N.rankAllOnes o (A 0) ≤ R (fun _ => p) + R o := by
    convert N.add_rank_fromCols_le (ι := Unit) o _ o (.of 1) (δ • A h) (.of 1) _ <;>
      simp [← Matrix.ext_iff]
  have convex : R (fun _ => p) ≤ (1 - δ) * N.rankAllOnes o (A 0) + δ * N.rankAllOnes o (A h) := by
    refine (N.rank_smul_le hδ.2 ..).trans ?_
    gcongr
    · simpa using hδ.2
    all_goals exact N.rankAllOnes_mono (by simp) (by simp [A, Prod.le_def])
  have raised : R o ≤ N.rankAllOnes o (δ • A 0) := N.rankAllOnes_mono (by simp)
    (by simp [A, Prod.le_def, smul_nonpos_of_nonneg_of_nonpos zero_le nonpos])
  simp only [pairLogVolume_dilationSlope, ← sub_div, one_smul, NNReal.coe_one, div_one]
  rw [le_div_iff₀' (mod_cast hδ.1)]
  linarith

variable (g : LocalPerm)

local notation "⟦" p "⟧" => fun _ : Unit => frame g p

theorem pairLogVolume_le (y r) {δ} (hδ : δ ∈ Ioc 0 1) :
    (N.dilationSlope δ).pairLogVolume (frame g y) r ≤ laplace y + (exp r - 1) := by
  let c : Unit ⊕ Unit → _ := Sum.elim (fun _ => y) fun _ => (0, r)
  calc _ = N.dilationSlope δ _ (frames (fun _ => g) c) := congrArg _ (by simp [c, funext_iff])
    _ ≤ ∑ k, laplace (c k) - Fintype.card Unit :=
        (N.dilationSlope_mem_Icc _ c (bordered_mulVec_surjective 1) hδ).2
    _ = _ := by simp [c, add_sub_assoc]

theorem laplace_add_le_rankAllOnes_add (y) (d : ℝ) :
    laplace y + 2 * (exp d * laplace (-((1 / 2 : ℝ) • y))) ≤
      N.rankAllOnes o (Sum.elim ⟦y⟧ o) + 2 * exp d + exp (2 * d) * laplace (-y) := by
  let r := (y.1, d - y.2)
  let E (s t : ℝ) := N.rank ⟦s • r⟧ ⟦t • y⟧ 1
  have entry (s t) : E s t = exp (s * d) * laplace ((t - s) • y) := by
    simp [E, N.rank_frame_one, r, laplace, ← sub_smul, ← exp_add]
    ring
  let z (θ : ℝ) : (Unit ⊕ Unit → _) × (Unit ⊕ Unit → _) :=
    (Sum.elim 0 fun _ => (2 * θ) • r, Sum.elim (fun _ => y) fun _ => θ • y)
  let R (θ) := N.rankAllOnes (frame g ∘ (z θ).1) (frame g ∘ (z θ).2)
  have convex : R (1 / 2) ≤ 1 / 2 * R 0 + 1 / 2 * R 1 := by
    have mean : z (1 / 2) = (1 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 := by
      norm_num [z, funext_iff, smul_smul]
      calc y = (1 : ℝ) • y := (one_smul ℝ y).symm
        _ = ((1 / 2 : ℝ) + 1 / 2) • y := by norm_num
        _ = _ := add_smul (1 / 2 : ℝ) (1 / 2 : ℝ) y
    simp only [R, mean]
    exact (N.convexOn_prod (fun _ => g) (fun _ => g) _).2 trivial trivial one_half_pos.le
      one_half_pos.le (add_halves 1)
  have start : R 0 ≤ N.rankAllOnes o (Sum.elim ⟦y⟧ o) :=
    N.rankAllOnes_mono (by simp [z]) (by simp [z])
  have middle : E 0 1 + E 1 (1 / 2) ≤ R (1 / 2) + E 1 1 := by
    convert N.add_le_rank_fromBlocks_add _ _ _ _ _ _ (.of 1) _ <;>
      simp [z, funext_iff, ← Matrix.ext_iff]
  have last : R 1 ≤ E 0 1 + E 2 1 := by
    simpa [R, E, z, N.rank_frame_one] using! N.rank_const_le g (z 1).1 y _
  norm_num [entry, show laplace 0 = exp 0 from laplace_zero 0] at middle last
  rw [show (-(1 / 2 : ℝ)) • y = -((1 / 2 : ℝ) • y) from neg_smul (1 / 2 : ℝ) y] at middle
  rw [show (-1 : ℝ) • y = -y from neg_one_smul ℝ y] at last
  linarith only [convex, start, middle, last]

theorem le_pairLogVolume_sub {ξ} (variance : siteVariance ξ = 12) {δ : ℝ≥0} (hδ : δ ∈ Ioc 0 1) :
    let M (h) := (N.dilationSlope δ).pairLogVolume (frame g (ξ, 1)) h
    exp (-5) ≤ M 0 - M (-5) := by
  intro M
  let M₁ := (N.dilationSlope 1).pairLogVolume (frame g (ξ, 1))
  have rank : N.rankAllOnes o (Sum.elim ⟦(ξ, 1)⟧ o) = M₁ 0 + 1 := by
    simp [M₁, pairLogVolume_dilationSlope, Pi.zero_def, Prod.zero_eq_mk]
  have high : exp 7 + 2 * exp (-4) ≤ M₁ 0 + 1 + 2 * exp (-5) + exp (-5) := by
    convert rank ▸ N.laplace_add_le_rankAllOnes_add g (ξ, 1) (-5) using 2 <;>
      norm_num [laplace, variance, ← exp_add]
  have low : M₁ (-5) ≤ exp 7 + (exp (-5) - 1) := by
    convert N.pairLogVolume_le g (ξ, 1) (-5) (right_mem_Ioc.2 one_pos)
    norm_num [laplace, variance]
  calc exp (-5) ≤ 2 * exp (-4) - 4 * exp (-5) := by
        grw [show (-4 : ℝ) = 1 + -5 by norm_num, exp_add, ← exp_one_gt_d9]
        linarith [exp_pos (-5)]
    _ ≤ M₁ 0 - M₁ (-5) := by linarith
    _ ≤ M 0 - M (-5) := N.pairLogVolume_sub_le_of_small_scale _ (by norm_num) hδ

end Gaussian.GaussianRank
