module

public import SelbergOrthogonality.Automorphic.Local.Mirabolic

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem psi_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

structure WSpace (n : ℕ) (M : Submodule ℂ (GL (Fin n) ℚ_[p] → E)) : Prop where
  equiv : ∀ f ∈ M, ∀ u h : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) →
    f (u * h) = psiN ψ (u : Matrix (Fin n) (Fin n) ℚ_[p]) • f h
  smooth : ∀ f ∈ M, ∃ m : ℕ, ∀ h : GL (Fin n) ℚ_[p], ∀ k ∈ congr n m, f (h * k) = f h
  translate : ∀ f ∈ M, ∀ g : GL (Fin n) ℚ_[p], (fun h => f (h * g)) ∈ M

structure KSpace (n : ℕ) (M : Submodule ℂ (GL (Fin n) ℚ_[p] → E)) : Prop extends WSpace ψ n M where
  multiply : ∀ f ∈ M, ∀ x : Fin n → ℚ_[p],
    (fun h : GL (Fin n) ℚ_[p] => ψ (lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ x) • f h) ∈ M
  bounded : ∀ f ∈ M, ∃ m : ℕ, ∀ h : GL (Fin n) ℚ_[p], f h ≠ 0 →
    ∀ i, ‖lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) i‖ ≤ (p : ℝ) ^ (m : ℤ)

variable {ψ}

theorem norm_zpow_p (k : ℤ) : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-k) := Padic.norm_p_zpow k

theorem char_sum (hψ : StdChar ψ) {t : ℚ_[p]} {m j : ℕ} (ht : ‖t‖ ≤ (p : ℝ) ^ (m : ℤ)) :
    ∑ a ∈ Finset.range (p ^ (j + m)), ψ (t * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * (a : ℚ_[p])) =
      if ‖t‖ ≤ (p : ℝ) ^ (-(j : ℤ)) then ((p ^ (j + m) : ℕ) : ℂ) else 0 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpr : (0 : ℝ) < p := by linarith [one_lt_p (p := p)]
  set ζ := ψ (t * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹)
  have hterm : ∀ a : ℕ, ψ (t * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * (a : ℚ_[p])) = ζ ^ a := fun a => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  simp_rw [hterm]
  have hnorm : ‖t * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹‖ = ‖t‖ * (p : ℝ) ^ (j : ℤ) := by
    rw [norm_mul, norm_inv, norm_zpow_p, _root_.zpow_neg, inv_inv]
  split_ifs with h
  · have hζ : ζ = 1 := by
      rw [hψ, hnorm]
      calc ‖t‖ * (p : ℝ) ^ (j : ℤ) ≤ (p : ℝ) ^ (-(j : ℤ)) * (p : ℝ) ^ (j : ℤ) :=
            mul_le_mul_of_nonneg_right h (bnd_pos _).le
        _ = 1 := by rw [← zpow_add₀ hpr.ne']; simp
    simp [hζ]
  · have hζ : ζ ≠ 1 := by
      rw [Ne, hψ, hnorm, not_le]
      replace h := not_le.mp h
      calc (1 : ℝ) = (p : ℝ) ^ (-(j : ℤ)) * (p : ℝ) ^ (j : ℤ) := by
            rw [← zpow_add₀ hpr.ne']; simp
        _ < ‖t‖ * (p : ℝ) ^ (j : ℤ) := mul_lt_mul_of_pos_right h (bnd_pos _)
    have hN : ζ ^ (p ^ (j + m)) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, hψ, nsmul_eq_mul, norm_mul, hnorm]
      have : ‖((p ^ (j + m) : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-((j + m : ℕ) : ℤ)) := by
        rw [Nat.cast_pow, ← zpow_natCast, norm_zpow_p]
      rw [this]
      calc (p : ℝ) ^ (-((j + m : ℕ) : ℤ)) * (‖t‖ * (p : ℝ) ^ (j : ℤ))
          ≤ (p : ℝ) ^ (-((j + m : ℕ) : ℤ)) * ((p : ℝ) ^ (m : ℤ) * (p : ℝ) ^ (j : ℤ)) := by
            gcongr
        _ = 1 := by
          rw [← zpow_add₀ hpr.ne', ← zpow_add₀ hpr.ne']; push_cast; ring_nf; simp
    rw [geom_sum_eq hζ, hN, sub_self, zero_div]

open scoped Classical in
def locF {n : ℕ} (j : ℕ) (f : GL (Fin n) ℚ_[p] → E) : GL (Fin n) ℚ_[p] → E :=
  fun h => if InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p]) then f h else 0

omit [Module ℂ E] in
theorem locF_apply_of {n j : ℕ} {f : GL (Fin n) ℚ_[p] → E} {h : GL (Fin n) ℚ_[p]}
    (hh : InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p])) : locF j f h = f h := by
  simp [locF, hh]

omit [Module ℂ E] in
theorem locF_apply_of_not {n j : ℕ} {f : GL (Fin n) ℚ_[p] → E} {h : GL (Fin n) ℚ_[p]}
    (hh : ¬ InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p])) : locF j f h = 0 := by
  simp [locF, hh]

omit [Module ℂ E] in
theorem inLoc_of_locF_ne {n j : ℕ} {f : GL (Fin n) ℚ_[p] → E} {h : GL (Fin n) ℚ_[p]}
    (hh : locF j f h ≠ 0) : InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  by_contra hc; exact hh (locF_apply_of_not hc)

theorem locF_mem (hψ : StdChar ψ) {n : ℕ} {M : Submodule ℂ (GL (Fin n) ℚ_[p] → E)}
    (hM : KSpace ψ n M) {f : GL (Fin n) ℚ_[p] → E} (hf : f ∈ M) (j : ℕ) : locF j f ∈ M := by
  classical
  obtain ⟨m, hm⟩ := hM.bounded f hf
  set N := p ^ (j + m) with hN
  set x : (Fin n → Fin N) → Fin n → ℚ_[p] :=
    fun a i => ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * ((a i : ℕ) : ℚ_[p])
  set c : (Fin n → Fin N) → ℂ := fun a => (((N : ℂ) ^ n)⁻¹ * ψ (-(eLast n ⬝ᵥ x a)))
  have key : locF j f = ∑ a, c a • (fun h : GL (Fin n) ℚ_[p] =>
      ψ (lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ x a) • f h) := by
    funext h
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_smul]
    rw [← Finset.sum_smul]
    by_cases hfh : f h = 0
    · simp [locF, hfh]
    have hb := hm h hfh
    set t := lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) - eLast n
    have ht : ∀ i, ‖t i‖ ≤ (p : ℝ) ^ (m : ℤ) := fun i => by
      rw [show t i = lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) i + -eLast n i from
        by simp [t, sub_eq_add_neg]]
      refine (Padic.nonarchimedean _ _).trans (max_le (hb i) ?_)
      rw [norm_neg]
      exact (norm_eLast_le i).trans (one_le_zpow₀ (one_lt_p (p := p)).le (by omega))
    have hsum : ∑ a : Fin n → Fin N, c a * ψ (lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ x a) =
        ((N : ℂ) ^ n)⁻¹ * ∏ i, ∑ b : Fin N,
          ψ (t i * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * ((b : ℕ) : ℚ_[p])) := by
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [c]
      rw [mul_assoc, ← AddChar.map_add_eq_mul, ← psi_sum]
      congr 2
      have htd : ∀ i, t i = lastRow (h : Matrix (Fin n) (Fin n) ℚ_[p]) i - eLast n i :=
        fun i => rfl
      have hxd : ∀ i, x a i = ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * ((a i : ℕ) : ℚ_[p]) := fun i => rfl
      simp only [dotProduct, htd, hxd, sub_mul, Finset.sum_sub_distrib, mul_assoc]
      ring
    rw [hsum]
    have hcs : ∀ i, ∑ b : Fin N, ψ (t i * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * ((b : ℕ) : ℚ_[p])) =
        if ‖t i‖ ≤ (p : ℝ) ^ (-(j : ℤ)) then ((N : ℕ) : ℂ) else 0 := fun i => by
      rw [Fin.sum_univ_eq_sum_range (fun b => ψ (t i * ((p : ℚ_[p]) ^ (j : ℤ))⁻¹ * (b : ℚ_[p]))),
        hN]
      exact char_sum hψ (ht i)
    simp only [hcs]
    by_cases hloc : InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p])
    · rw [locF_apply_of hloc]
      have : ∀ i, ‖t i‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := hloc
      simp only [this, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [inv_mul_cancel₀, one_smul]
      exact pow_ne_zero _ (by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos _).ne')
    · rw [locF_apply_of_not hloc]
      have : ∃ i, ¬ ‖t i‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
        by_contra hc; exact hloc fun i => not_not.mp (not_exists.mp hc i)
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte]), mul_zero,
        zero_smul]
  rw [key]
  exact M.sum_mem fun a _ => M.smul_mem _ (hM.multiply f hf (x a))

theorem inLoc_mul_iff {n j m : ℕ} (hjm : j ≤ m) {h k : GL (Fin n) ℚ_[p]} (hk : k ∈ congr n m) :
    InLoc j ((h * k : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ↔
      InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p]) := by
  constructor
  · intro hh
    have := hh.mul_near (hk.2.mono hjm)
    rwa [← Units.val_mul, mul_inv_cancel_right] at this
  · intro hh
    rw [Units.val_mul]
    exact hh.mul_near (hk.1.mono hjm)

omit [Module ℂ E] in
theorem locF_inv {n j m : ℕ} (hjm : j ≤ m) {f : GL (Fin n) ℚ_[p] → E}
    (hf : ∀ h, ∀ k ∈ congr n m, f (h * k) = f h) :
    ∀ h, ∀ k ∈ congr n m, locF j f (h * k) = locF j f h := by
  intro h k hk
  by_cases hh : InLoc j (h : Matrix (Fin n) (Fin n) ℚ_[p])
  · rw [locF_apply_of hh, locF_apply_of ((inLoc_mul_iff hjm hk).mpr hh), hf h k hk]
  · rw [locF_apply_of_not hh, locF_apply_of_not (fun h' => hh ((inLoc_mul_iff hjm hk).mp h'))]

end Selberg.Automorphic.Local
