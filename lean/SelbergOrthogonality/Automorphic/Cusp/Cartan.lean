module

public import SelbergOrthogonality.Automorphic.RS.Hermite
public import SelbergOrthogonality.Automorphic.Cusp.Gelfand

@[expose] public section

noncomputable section

open Matrix Finset Selberg.Automorphic.Local Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

variable {p : ℕ} [Fact p.Prime]

theorem pGL_mul_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (M : Matrix (Fin m) (Fin m) ℚ_[p])
    (i j : Fin m) :
    (((pGL σ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) * M) i j = M (σ⁻¹ i) j := by
  rw [coe_pGL, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id]

theorem pD_snoc {m : ℕ} (μ : Fin m → ℤ) (v : ℤ) :
    ((pD (p := p) (Fin.snoc μ v : Fin (m + 1) → ℤ) : GL (Fin (m + 1)) ℚ_[p]) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) =
      blk ((pD (p := p) μ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) 0 0
        ((p : ℚ_[p]) ^ v) := by
  rw [coe_pD, coe_pD]
  refine blk_ext (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_
  · simp [diagonal_apply, Fin.castSucc_inj]
  · simp [Fin.castSucc_ne_last]
  · simp [(Fin.castSucc_ne_last j).symm]
  · simp

theorem colU_mem_K {m : ℕ} {y : Fin m → ℚ_[p]} (hy : ∀ i, ‖y i‖ ≤ 1) :
    colU y ∈ congr (p := p) (m + 1) 0 := by
  refine mem_K_iff.mpr ⟨integral_blk integral_one hy (fun _ => by simp) (by simp), ?_⟩
  show Integral (colM (-y))
  exact integral_blk integral_one (fun i => by simpa using hy i) (fun _ => by simp) (by simp)

theorem blkGL_mem_K {m : ℕ} {A : GL (Fin m) ℚ_[p]} (hA : A ∈ congr (p := p) m 0) {u : ℚ_[p]}
    (hu0 : u ≠ 0) (hu : ‖u‖ = 1) : blkGL A 0 u hu0 ∈ congr (p := p) (m + 1) 0 := by
  obtain ⟨h1, h2⟩ := mem_K_iff.mp hA
  refine mem_K_iff.mpr ⟨integral_blk h1 (fun _ => by simp) (fun _ => by simp) hu.le, ?_⟩
  show Integral (blk ((A⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p])
    (-(u⁻¹ • (((A⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) *ᵥ 0))) 0 u⁻¹)
  exact integral_blk h2 (fun _ => by simp) (fun _ => by simp) (by rw [norm_inv, hu, inv_one])

theorem emb_mem_K {m : ℕ} {A : GL (Fin m) ℚ_[p]} (hA : A ∈ congr (p := p) m 0) :
    emb A ∈ congr (p := p) (m + 1) 0 := by
  obtain ⟨h1, h2⟩ := mem_K_iff.mp hA
  refine mem_K_iff.mpr ⟨integral_blk h1 (fun _ => by simp) (fun _ => by simp) (by simp), ?_⟩
  rw [← map_inv, coe_emb]
  exact integral_blk h2 (fun _ => by simp) (fun _ => by simp) (by simp)

theorem exists_unit_pow {d : ℚ_[p]} (hd : d ≠ 0) :
    ∃ (v : ℤ) (u : ℚ_[p]), u ≠ 0 ∧ ‖u‖ = 1 ∧ d = u * (p : ℚ_[p]) ^ v := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := p_ne_zero'
  refine ⟨d.valuation, d / (p : ℚ_[p]) ^ d.valuation, div_ne_zero hd (zpow_ne_zero _ hp0), ?_,
    by rw [div_mul_cancel₀ _ (zpow_ne_zero _ hp0)]⟩
  rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hd,
    div_self (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]

theorem pivot_step {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ_[p]) (b c : Fin m → ℚ_[p]) (d : ℚ_[p])
    (hd : d ≠ 0) :
    colM (-(d⁻¹ • b)) * blk A b c d * blk 1 0 (-(d⁻¹ • c)) 1 =
      blk (A + vecMulVec (-(d⁻¹ • b)) c) 0 0 d := by
  simp only [colM, blk_mul]
  congr 1 <;> simp [smul_smul, mul_inv_cancel₀ hd]

theorem cartan : ∀ (m : ℕ) (g : GL (Fin m) ℚ_[p]), ∃ κ₁ ∈ congr (p := p) m 0,
    ∃ κ₂ ∈ congr (p := p) m 0, ∃ μ : Fin m → ℤ, g = κ₁ * pD μ * κ₂
  | 0, g => ⟨1, one_mem _, 1, one_mem _, fun i => i.elim0,
      Units.ext (by ext i; exact i.elim0)⟩
  | m + 1, g => by
    set G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p] :=
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) with hG
    obtain ⟨ij, -, hij⟩ := exists_max_image univ
      (fun ij : Fin (m + 1) × Fin (m + 1) => ‖G ij.1 ij.2‖) univ_nonempty
    have hmax : ∀ i j, ‖G i j‖ ≤ ‖G ij.1 ij.2‖ := fun i j => hij (i, j) (mem_univ _)
    have hr0 : G ij.1 ij.2 ≠ 0 := by
      intro h0
      apply det_ne_zero_GL g
      rw [← hG]
      refine det_eq_zero_of_row_eq_zero (Fin.last m) fun j => ?_
      have := hmax (Fin.last m) j
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    set σ := Equiv.swap ij.1 (Fin.last m)
    set τ := Equiv.swap ij.2 (Fin.last m)
    set H : GL (Fin (m + 1)) ℚ_[p] := pGL σ * g * pGL τ with hHdef
    have hH : ∀ i j, (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) i j = G (σ⁻¹ i) (τ j) := by
      intro i j
      rw [hHdef, Units.val_mul, Units.val_mul, mul_pGL_apply, pGL_mul_apply]
    have hd : (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) (Fin.last m) (Fin.last m) =
        G ij.1 ij.2 := by
      rw [hH]
      simp [σ, τ, Equiv.swap_inv, Equiv.swap_apply_right]
    set A : Matrix (Fin m) (Fin m) ℚ_[p] := fun i j =>
      (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) i.castSucc j.castSucc
    set b : Fin m → ℚ_[p] := fun i => (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) i.castSucc
      (Fin.last m)
    set c : Fin m → ℚ_[p] := fun j => (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p])
      (Fin.last m) j.castSucc
    set d := G ij.1 ij.2
    have hHblk : (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) = blk A b c d := by
      rw [← hd]; exact (blk_eta _).symm
    have hbd : ∀ i, ‖(-(d⁻¹ • b)) i‖ ≤ 1 := fun i => by
      rw [Pi.neg_apply, norm_neg, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.mpr hr0), mul_one]
      simp only [b]; rw [hH]; exact hmax _ _
    have hcd : ∀ j, ‖(-(d⁻¹ • c)) j‖ ≤ 1 := fun j => by
      rw [Pi.neg_apply, norm_neg, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.mpr hr0), mul_one]
      simp only [c]; rw [hH]; exact hmax _ _
    set U := colU (p := p) (-(d⁻¹ • b))
    set Lw := lowGL (p := p) (-(d⁻¹ • c)) 1 one_ne_zero
    have hU : U ∈ congr (p := p) (m + 1) 0 := colU_mem_K hbd
    have hLw : Lw ∈ congr (p := p) (m + 1) 0 := lowGL_mem_K one_ne_zero hcd norm_one
    set A' := A + vecMulVec (-(d⁻¹ • b)) c
    have hUHL : ((U * H * Lw : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p]) =
        blk A' 0 0 d := by
      rw [Units.val_mul, Units.val_mul, hHblk]
      exact pivot_step A b c d hr0
    set X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p] :=
      (((U * H * Lw)⁻¹ : GL (Fin (m + 1)) ℚ_[p]) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[p])
    have hX : blk A' 0 0 d * X = 1 := by
      rw [← hUHL, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hA'X : A' * (Matrix.of fun (i j : Fin m) => X i.castSucc j.castSucc) = 1 := by
      ext i j
      have := congrFun (congrFun hX i.castSucc) j.castSucc
      rw [mul_apply, Fin.sum_univ_castSucc] at this
      simpa [mul_apply, one_apply, Fin.castSucc_inj] using this
    set A'GL : GL (Fin m) ℚ_[p] := ⟨A', _, hA'X, mul_eq_one_comm.mp hA'X⟩
    obtain ⟨κ₁', h1', κ₂', h2', μ', hA'⟩ := cartan m A'GL
    obtain ⟨v, u, hu0, hu, hdu⟩ := exists_unit_pow hr0
    have key : U * H * Lw = blkGL κ₁' 0 u hu0 * pD (Fin.snoc μ' v) * emb κ₂' := by
      apply Units.ext
      rw [hUHL, Units.val_mul, Units.val_mul, coe_blkGL, pD_snoc, coe_emb, embM, blk_mul,
        blk_mul]
      have e : A' = ((κ₁' * pD μ' * κ₂' : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p]) := by
        rw [← hA']
      rw [e, Units.val_mul, Units.val_mul, hdu]
      congr 1
      · simp
      · simp
      · simp
      · simp
    refine ⟨(pGL σ)⁻¹ * U⁻¹ * blkGL κ₁' 0 u hu0,
      mul_mem (mul_mem (inv_mem (pGL_mem_K σ)) (inv_mem hU)) (blkGL_mem_K h1' hu0 hu),
      emb κ₂' * Lw⁻¹ * (pGL τ)⁻¹,
      mul_mem (mul_mem (emb_mem_K h2') (inv_mem hLw)) (inv_mem (pGL_mem_K τ)),
      Fin.snoc μ' v, ?_⟩
    have e2 : g = (pGL σ)⁻¹ * U⁻¹ * (U * H * Lw) * Lw⁻¹ * (pGL τ)⁻¹ := by
      rw [hHdef]; group
    rw [e2, key]
    group

def trGL {m : ℕ} (g : GL (Fin m) ℚ_[p]) : GL (Fin m) ℚ_[p] where
  val := (g : Matrix (Fin m) (Fin m) ℚ_[p])ᵀ
  inv := ((g⁻¹ : GL (Fin m) ℚ_[p]) : Matrix (Fin m) (Fin m) ℚ_[p])ᵀ
  val_inv := by rw [← transpose_mul, Units.inv_mul, transpose_one]
  inv_val := by rw [← transpose_mul, Units.mul_inv, transpose_one]

theorem integral_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ_[p]} (hA : Integral A) :
    Integral Aᵀ := fun i j => hA j i

theorem gelfand_trGL (m : ℕ) : Gelfand (congr (p := p) m 0) trGL where
  mul a b := Units.ext (by simp [trGL, transpose_mul])
  invol a := Units.ext (by simp [trGL])
  mem k hk := by
    obtain ⟨h1, h2⟩ := mem_K_iff.mp hk
    exact mem_K_iff.mpr ⟨integral_transpose h1, integral_transpose h2⟩
  cartan y := by
    obtain ⟨κ₁, h1, κ₂, h2, μ, e⟩ := cartan m y
    exact ⟨κ₁, h1, κ₂, h2, pD μ, Units.ext (by simp [trGL, coe_pD]), e⟩

theorem hecke_comm_padic {m : ℕ} {M : Type*} [AddCommMonoid M] {A B : Set (GL (Fin m) ℚ_[p])}
    (hA : BiInv (congr m 0) A) (hB : BiInv (congr m 0) B) {R S : Finset (GL (Fin m) ℚ_[p])}
    (hR : IsReps (congr m 0) A R) (hS : IsReps (congr m 0) B S) (Φ : GL (Fin m) ℚ_[p] → M)
    (hΦ : ∀ g, ∀ k ∈ congr (p := p) m 0, Φ (g * k) = Φ g) :
    ∑ r ∈ R, ∑ s ∈ S, Φ (r * s) = ∑ s ∈ S, ∑ r ∈ R, Φ (s * r) :=
  hecke_comm (gelfand_trGL m) hA hB hR hS Φ hΦ

end Selberg.Automorphic.Cusp
