module

public import SelbergOrthogonality.Automorphic.RS.Stage
public import SelbergOrthogonality.Automorphic.RS.Flag

@[expose] public section

noncomputable section

open Complex Finset
open scoped Matrix

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem mask_mulVec_levi {j c : ℕ} (hc : j ≤ c) {B : Matrix (Fin n) (Fin n) ℝ} (hB : Levi j B)
    (z : Fin n → ℝ) : mask c (B *ᵥ z) = B *ᵥ mask c z := by
  funext k
  simp only [mask, Matrix.mulVec, dotProduct]
  by_cases hk : (k : ℕ) < c
  · rw [ite_eq_left hk]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : (l : ℕ) < c
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl, hB k l (Or.inr (by omega)), ite_eq_right (show k ≠ l from fun e => hl (e ▸ hk)),
        zero_mul, mul_zero]
  · rw [ite_eq_right hk, Finset.sum_eq_single k]
    · rw [ite_eq_right hk, mul_zero]
    · intro l _ hl
      rw [hB k l (Or.inl (by omega)), ite_eq_right (Ne.symm hl), zero_mul]
    · simp

theorem levi_conj {j c : ℕ} (hc : j ≤ c) (a : GL (Fin n) ℝ)
    (ha : Levi j (a : Matrix (Fin n) (Fin n) ℝ))
    (hai : Levi j ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) (z : Fin n → ℝ) :
    colGL c z * a = a * colGL c (((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ z) := by
  by_cases hcn : c < n
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_colGL, coe_colGL, colM, colM, add_mul, mul_add, one_mul,
      mul_one]
    congr 1
    ext r s
    rw [colN_mul_apply hcn, Matrix.mul_apply]
    by_cases hs : (s : ℕ) = c
    · have hs' : s = ⟨c, hcn⟩ := Fin.ext hs
      subst hs'
      rw [ha ⟨c, hcn⟩ ⟨c, hcn⟩ (Or.inl hc), ite_eq_left rfl, mul_one]
      have e : ∀ k, (a : Matrix (Fin n) (Fin n) ℝ) r k *
          colN c (((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ z) k ⟨c, hcn⟩ =
          (a : Matrix (Fin n) (Fin n) ℝ) r k *
            mask c (((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ z) k := by
        intro k
        simp [colN, mask]
      simp_rw [e]
      rw [mask_mulVec_levi hc hai, ← dotProduct, ← Matrix.mulVec, Matrix.mulVec_mulVec,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      rfl
    · rw [ha ⟨c, hcn⟩ s (Or.inl hc), ite_eq_right (fun e => hs (congrArg Fin.val e).symm), mul_zero]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      simp [colN, hs]
  · rw [colGL_of_le (by omega), colGL_of_le (by omega), one_mul, mul_one]

theorem chi_levi {j c : ℕ} (hc : j < c) {B : Matrix (Fin n) (Fin n) ℝ} (hB : Levi j B)
    (z : Fin n → ℝ) : chi c (B *ᵥ z) = chi c z := by
  have hl : lin c (B *ᵥ z) = lin c z := by
    simp only [lin]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : (r : ℕ) + 1 = c ∧ c < n
    · rw [ite_eq_left h, ite_eq_left h, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
      · rw [hB r r (Or.inl (by omega)), ite_eq_left rfl, one_mul]
      · intro l _ hl
        rw [hB r l (Or.inl (by omega)), ite_eq_right (Ne.symm hl), zero_mul]
      · simp
    · rw [ite_eq_right h, ite_eq_right h]
  rw [chi, chi, hl]

theorem levi_map {j : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} (h : Levi j M) :
    Levi j (M.map (algebraMap ℚ ℝ)) := by
  intro r c hrc
  rw [Matrix.map_apply, h r c hrc]
  split_ifs <;> simp

theorem rat_map_eq (M : Matrix (Fin n) (Fin n) ℚ) :
    M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
  ext r c
  simp [eq_ratCast]

theorem sA_levi {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {j : ℕ} (γ : GL (Fin n) ℚ)
    (hγ : Levi j (γ : Matrix (Fin n) (Fin n) ℚ))
    (hγi : Levi j ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ))
    {d : ℕ} (hd : d + j + 1 ≤ n) (g : AdelicGL n) : sA φ d (γ • g) = sA φ d g := by
  refine sA_conj hφ γ j (fun _ => ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ))
    (fun _ _ => (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _) |>.ne_zero) ?_ ?_ hd g
  · intro c hc z
    have h1 : ((rationalPoint γ).1 : Matrix (Fin n) (Fin n) ℝ) =
        (γ : Matrix (Fin n) (Fin n) ℚ).map (algebraMap ℚ ℝ) := rfl
    have h2 : (((rationalPoint γ).1⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).map (algebraMap ℚ ℝ) := by
      rw [rationalPoint, ← map_inv]
      rfl
    have := levi_conj hc.le (rationalPoint γ).1 (by rw [h1]; exact levi_map hγ)
      (by rw [h2]; exact levi_map hγi) z
    rw [h2, ← rat_map_eq] at this
    exact this
  · intro c hc z
    rw [rat_map_eq]
    exact chi_levi hc (levi_map hγi) z

theorem sA_closure {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d : ℕ} (hd : d ≤ n) {u : GL (Fin n) ℚ}
    (hu : u ∈ Subgroup.closure {g : GL (Fin n) ℚ | ∃ c q, g = colGL c q}) :
    ∀ g, sA φ d (u • g) = sA φ d g := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, q, rfl⟩ := hx
    exact sA_colGL hφ c q hd
  | one => intro g; rw [one_smul]
  | mul x y _ _ hx hy => intro g; rw [mul_smul, hx, hy]
  | inv x _ hx => intro g; rw [← hx (x⁻¹ • g), smul_inv_smul]

theorem sA_Hj {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {j d : ℕ} (hd : d + j + 1 ≤ n)
    {γ : GL (Fin n) ℚ} (hγ : γ ∈ Hj j) (g : AdelicGL n) : sA φ d (γ • g) = sA φ d g := by
  set a := leviGL γ hγ
  have e : γ = (γ * a⁻¹) * a := by group
  rw [e, mul_smul, sA_closure hφ (by omega) (mem_closure_of_UT0 _ (UT_decomp γ hγ)),
    sA_levi hφ a (levi_leviGL γ hγ) (levi_inv γ hγ) hd]

end Selberg.Automorphic.RS
