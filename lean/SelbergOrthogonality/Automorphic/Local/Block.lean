module

public import SelbergOrthogonality.Automorphic.Local.Basic

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def blk (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b c : Fin n → ℚ_[p]) (d : ℚ_[p]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases d c j)
    (fun i' => Fin.lastCases (b i') (fun j' => A i' j') j) i

section blk

variable (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b c : Fin n → ℚ_[p]) (d : ℚ_[p])

@[simp] theorem blk_cc (i j : Fin n) : blk A b c d i.castSucc j.castSucc = A i j := by
  simp [blk]

@[simp] theorem blk_cl (i : Fin n) : blk A b c d i.castSucc (Fin.last n) = b i := by
  simp [blk]

@[simp] theorem blk_lc (j : Fin n) : blk A b c d (Fin.last n) j.castSucc = c j := by
  simp [blk]

@[simp] theorem blk_ll : blk A b c d (Fin.last n) (Fin.last n) = d := by
  simp [blk]

end blk

theorem blk_ext {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]}
    (h1 : ∀ i j : Fin n, M i.castSucc j.castSucc = N i.castSucc j.castSucc)
    (h2 : ∀ i : Fin n, M i.castSucc (Fin.last n) = N i.castSucc (Fin.last n))
    (h3 : ∀ j : Fin n, M (Fin.last n) j.castSucc = N (Fin.last n) j.castSucc)
    (h4 : M (Fin.last n) (Fin.last n) = N (Fin.last n) (Fin.last n)) : M = N := by
  ext i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => exact h4
    | cast j => exact h3 j
  | cast i => induction j using Fin.lastCases with
    | last => exact h2 i
    | cast j => exact h1 i j

theorem blk_mul (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b c : Fin n → ℚ_[p]) (d : ℚ_[p])
    (A' : Matrix (Fin n) (Fin n) ℚ_[p]) (b' c' : Fin n → ℚ_[p]) (d' : ℚ_[p]) :
    blk A b c d * blk A' b' c' d' =
      blk (A * A' + vecMulVec b c') (A *ᵥ b' + d' • b) (c ᵥ* A' + d • c') (c ⬝ᵥ b' + d * d') := by
  refine blk_ext (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, vecMul, dotProduct, vecMulVec,
      mul_comm]

theorem blk_one : blk (1 : Matrix (Fin n) (Fin n) ℚ_[p]) 0 0 1 = 1 := by
  refine blk_ext (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_ <;>
    simp [Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem blk_eta (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) :
    blk (fun i j => M i.castSucc j.castSucc) (fun i => M i.castSucc (Fin.last n))
      (fun j => M (Fin.last n) j.castSucc) (M (Fin.last n) (Fin.last n)) = M :=
  blk_ext (fun i j => blk_cc _ _ _ _ i j) (fun i => blk_cl _ _ _ _ i) (fun j => blk_lc _ _ _ _ j)
    (blk_ll _ _ _ _)

theorem eLast_succ (i : Fin (n + 1)) :
    eLast (p := p) (n + 1) i = if i = Fin.last n then 1 else 0 := by
  unfold eLast
  congr 1
  apply propext
  rw [Fin.ext_iff, Fin.val_last]
  omega

theorem lastRow_succ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) (i : Fin (n + 1)) :
    lastRow M i = M (Fin.last n) i := by
  simp [lastRow, vecMul, dotProduct, eLast_succ]

theorem eLast_succ_castSucc (j : Fin n) : eLast (p := p) (n + 1) j.castSucc = 0 := by
  rw [eLast_succ]; simp [Fin.castSucc_ne_last]

theorem eLast_succ_last : eLast (p := p) (n + 1) (Fin.last n) = 1 := by
  rw [eLast_succ]; simp

theorem lastRow_blk (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b c : Fin n → ℚ_[p]) (d : ℚ_[p]) :
    lastRow (blk A b c d) = Fin.lastCases d c := by
  funext i
  rw [lastRow_succ]
  induction i using Fin.lastCases <;> simp

def embM (A : Matrix (Fin n) (Fin n) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] :=
  blk A 0 0 1

def colM (b : Fin n → ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] := blk 1 b 0 1

theorem embM_mul (A B : Matrix (Fin n) (Fin n) ℚ_[p]) : embM (A * B) = embM A * embM B := by
  simp [embM, blk_mul]

theorem embM_one : embM (1 : Matrix (Fin n) (Fin n) ℚ_[p]) = 1 := blk_one

theorem colM_add (b b' : Fin n → ℚ_[p]) : colM (b + b') = colM b * colM b' := by
  simp [colM, blk_mul, add_comm]

theorem colM_zero : colM (0 : Fin n → ℚ_[p]) = 1 := blk_one

theorem embM_mul_colM (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b : Fin n → ℚ_[p]) :
    embM A * colM b = colM (A *ᵥ b) * embM A := by
  simp [embM, colM, blk_mul]

theorem colM_mul_embM (b : Fin n → ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    colM b * embM A = blk A b 0 1 := by
  simp [embM, colM, blk_mul]

def embHom : Matrix (Fin n) (Fin n) ℚ_[p] →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p] where
  toFun := embM
  map_one' := embM_one
  map_mul' := embM_mul

def emb : GL (Fin n) ℚ_[p] →* GL (Fin (n + 1)) ℚ_[p] := Units.map embHom

@[simp] theorem coe_emb (A : GL (Fin n) ℚ_[p]) :
    ((emb A : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) =
      embM (A : Matrix (Fin n) (Fin n) ℚ_[p]) := rfl

def colU (b : Fin n → ℚ_[p]) : GL (Fin (n + 1)) ℚ_[p] where
  val := colM b
  inv := colM (-b)
  val_inv := by rw [← colM_add, add_neg_cancel, colM_zero]
  inv_val := by rw [← colM_add, neg_add_cancel, colM_zero]

@[simp] theorem coe_colU (b : Fin n → ℚ_[p]) :
    ((colU b : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) = colM b := rfl

theorem emb_mul_colU (A : GL (Fin n) ℚ_[p]) (b : Fin n → ℚ_[p]) :
    emb A * colU b = colU ((A : Matrix (Fin n) (Fin n) ℚ_[p]) *ᵥ b) * emb A := by
  ext1
  simp [embM_mul_colM]

theorem lastRow_embM (A : Matrix (Fin n) (Fin n) ℚ_[p]) : lastRow (embM A) = eLast (n + 1) := by
  rw [embM, lastRow_blk]
  funext i
  induction i using Fin.lastCases <;> simp [eLast_succ_castSucc, eLast_succ_last]

theorem superSum_blk (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b : Fin n → ℚ_[p]) (c : Fin n → ℚ_[p])
    (d : ℚ_[p]) : superSum (blk A b c d) = superSum A + lastEntry b := by
  unfold superSum lastEntry
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, blk_cc, blk_cl, blk_lc,
    blk_ll]
  have h1 : ∀ j : Fin n, ((j : ℕ) = n + 1) = False := fun j => by
    have := j.isLt; simp only [eq_iff_iff, iff_false]; omega
  have h2 : (n = n + 1) = False := by simp
  simp only [h1, h2, ite_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]

theorem Unip.blk {A : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : Unip A) (b : Fin n → ℚ_[p]) :
    Unip (blk A b 0 1) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.lastCases <;> simp [hA.1]
  · induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j => simp
    | cast i => induction j using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last i).le)
      | cast j => simpa using hA.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem unip_one : Unip (1 : Matrix (Fin n) (Fin n) ℚ_[p]) :=
  ⟨fun i => by simp, fun i j hij => by simp [(ne_of_lt hij).symm]⟩

theorem psiN_blk (ψ : AddChar ℚ_[p] ℂ) (A : Matrix (Fin n) (Fin n) ℚ_[p]) (b c : Fin n → ℚ_[p])
    (d : ℚ_[p]) : psiN ψ (blk A b c d) = psiN ψ A * ψ (lastEntry b) := by
  rw [psiN, superSum_blk, AddChar.map_add_eq_mul, psiN]

theorem superSum_one : superSum (1 : Matrix (Fin n) (Fin n) ℚ_[p]) = 0 := by
  unfold superSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [Matrix.one_apply_ne]
    intro hij; rw [hij] at h; omega
  · rfl

theorem psiN_colM (ψ : AddChar ℚ_[p] ℂ) (b : Fin n → ℚ_[p]) :
    psiN ψ (colM b) = ψ (lastEntry b) := by
  rw [colM, psiN_blk, psiN, superSum_one, AddChar.map_zero_eq_one, one_mul]

theorem psiN_embM (ψ : AddChar ℚ_[p] ℂ) (A : Matrix (Fin n) (Fin n) ℚ_[p]) :
    psiN ψ (embM A) = psiN ψ A := by
  rw [embM, psiN_blk, lastEntry]
  simp

theorem near_blk {m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ_[p]} {b c : Fin n → ℚ_[p]} {d : ℚ_[p]}
    (hA : Near m A) (hb : ∀ i, ‖b i‖ ≤ (p : ℝ) ^ (-(m : ℤ)))
    (hc : ∀ i, ‖c i‖ ≤ (p : ℝ) ^ (-(m : ℤ))) (hd : ‖d - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    Near m (blk A b c d) := by
  intro i j
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => rw [blk_ll, Matrix.one_apply_eq]; exact hd
    | cast j =>
      rw [blk_lc, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm, sub_zero]; exact hc j
  | cast i => induction j using Fin.lastCases with
    | last => rw [blk_cl, Matrix.one_apply_ne (Fin.castSucc_ne_last i), sub_zero]; exact hb i
    | cast j =>
      have e : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) i.castSucc j.castSucc =
          (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j := by
        simp [Matrix.one_apply, Fin.castSucc_inj]
      rw [blk_cc, e]; exact hA i j

theorem emb_mem_congr {m : ℕ} {A : GL (Fin n) ℚ_[p]} (hA : A ∈ congr n m) :
    emb A ∈ congr (n + 1) m := by
  refine ⟨?_, ?_⟩
  · exact near_blk hA.1 (fun _ => by simp) (fun _ => by simp)
      (by simp)
  · rw [← map_inv]
    exact near_blk hA.2 (fun _ => by simp) (fun _ => by simp)
      (by simp)

theorem colU_mem_congr {m : ℕ} {b : Fin n → ℚ_[p]} (hb : ∀ i, ‖b i‖ ≤ (p : ℝ) ^ (-(m : ℤ))) :
    colU b ∈ congr (n + 1) m := by
  refine ⟨?_, ?_⟩
  · exact near_blk (fun i j => by simp) hb (fun _ => by simp)
      (by simp)
  · exact near_blk (fun i j => by simp) (fun i => by simpa using hb i)
      (fun _ => by simp) (by simp)

end Selberg.Automorphic.Local
