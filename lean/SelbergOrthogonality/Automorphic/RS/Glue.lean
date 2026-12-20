module

public import SelbergOrthogonality.Automorphic.RS.Coset
public import SelbergOrthogonality.Automorphic.RS.Shintani

@[expose] public section

noncomputable section

open Finset Matrix IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem liftGL_comm {v : Place} {y : GL (Fin n) FiniteAdeles} (hy : localComponent v y = 1)
    (x : GL (Fin n) (Loc v)) : y * liftGL v x = liftGL v x * y := by
  apply Units.ext
  apply matrix_ext_loc
  intro w
  rw [Units.val_mul, Units.val_mul, loc_mul, loc_mul]
  by_cases hw : w = v
  · subst hw
    rw [loc_liftGL_self, ← localComponent_eq_loc, hy, one_mul, mul_one]
  · have h1 := localComponent_liftGL_ne hw x
    rw [localComponent_eq_loc] at h1
    rw [h1, one_mul, mul_one]

theorem sqrt_pow_eq (p k : ℕ) :
    ((√(p : ℝ) : ℝ) : ℂ) ^ k = (((p : ℝ) ^ ((k : ℕ) / 2 : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem glue_shintani (v : Place) {ψ : AddChar ℚ_[pr v] ℂ} (hψ : StdChar ψ)
    (Wf : AdelicGL n → ℂ)
    (hN : ∀ g : AdelicGL n, ∀ u : GL (Fin n) ℚ_[pr v], Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) →
      Wf (g.1, liftGL v (ofP v u) * g.2) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) * Wf g)
    (hK : ∀ g : AdelicGL n, ∀ κ ∈ localMaximalCompact v, Wf (g.1, g.2 * κ) = Wf g)
    (β : Fin n → ℂ)
    (hH : ∀ k, 1 ≤ k → k ≤ n → ∀ g : AdelicGL n, ∑ r ∈ adR v n k, Wf (g.1, g.2 * r) =
      (((pr v : ℝ) ^ ((k * (n - k) : ℕ) / 2 : ℝ) : ℝ) : ℂ) * (univ.val.map β).esymm k * Wf g)
    (g : AdelicGL n) (hg : localComponent v g.2 = 1) {l : Fin n → ℕ} (hl : Antitone l) :
    Wf (g.1, g.2 * liftGL v (ofP v (pN l))) =
      ((√(pr v : ℝ) : ℝ) : ℂ) ^ (-cw l) * MvPolynomial.aeval β (schur l) * Wf g := by
  set W : GL (Fin n) ℚ_[pr v] → ℂ := fun h => Wf (g.1, g.2 * liftGL v (ofP v h)) with hW
  have heq : ∀ u h : GL (Fin n) ℚ_[pr v], Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) →
      W (u * h) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) * W h := by
    intro u h hu
    simp only [hW, map_mul]
    rw [← mul_assoc, liftGL_comm hg, mul_assoc]
    exact hN (g.1, g.2 * liftGL v (ofP v h)) u hu
  have hK' : ∀ h, ∀ κ ∈ congr (p := pr v) n 0, W (h * κ) = W h := by
    intro h κ hκ
    simp only [hW, map_mul]
    rw [← mul_assoc]
    exact hK (g.1, g.2 * liftGL v (ofP v h)) _ (liftGL_mem_Kv v hκ)
  have hq : ((√(pr v : ℝ) : ℝ) : ℂ) ^ 2 = (pr v : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hH' : ∀ k, 1 ≤ k → k ≤ n → ∀ h, ∑ x : Idx (pr v) n k, W (h * rep x) =
      ((√(pr v : ℝ) : ℝ) : ℂ) ^ (k * (n - k)) * (univ.val.map β).esymm k * W h := by
    intro k hk1 hkn h
    have e := hH k hk1 hkn (g.1, g.2 * liftGL v (ofP v h))
    simp only [adR, sum_map, Function.Embedding.coeFn_mk] at e
    simp only [hW, map_mul]
    rw [sqrt_pow_eq, ← e]
    refine sum_congr rfl fun x _ => ?_
    rw [adRep, mul_assoc]
  have h := shintani ψ hψ heq hK' hq β hH' hl
  have h1 : W 1 = Wf g := by
    simp only [hW, map_one, mul_one]
  rw [h1] at h
  exact h

end Selberg.Automorphic.RS
