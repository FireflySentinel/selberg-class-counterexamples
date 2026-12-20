module

public import SelbergOrthogonality.Induction.PadicHaar

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

variable {p n : ℕ} [Fact p.Prime]

theorem unitaryData_normChar {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) :
    UnitaryData p (normChar (fun _ => α) p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  refine ⟨(p : ℝ) ^ n * (Real.sqrt p) ^ (-((n : ℤ) - 1)), by positivity, fun i => ?_⟩
  unfold normChar
  rw [norm_mul, hα i, one_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg hsq.le, neg_sub, sub_eq_add_neg, zpow_add₀ hsq.ne',
    show (2 * (i.val : ℤ)) = ((2 * i.val : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul, Real.sq_sqrt hp.le, mul_right_comm, ← pow_add,
    show i.val + (n - i.val) = n by omega]

theorem cell_one : cell (1 : G p n) := by
  intro i j hij
  rw [Units.val_one, Matrix.one_apply_ne hij.ne', norm_zero]
  exact (q_pos p).le

theorem cell_inv {g : G p n} (hg : g ∈ N p n) (hc : cell g) : cell g⁻¹ := by
  have hg' := mem_N.mp hg
  have hinv := mem_N.mp ((N p n).inv_mem hg)
  suffices h : ∀ d : ℕ, ∀ i j : Fin n, j < i → i.val - j.val = d → ‖(g⁻¹).val i j‖ ≤ q p from
    fun {i j} hij => h (i.val - j.val) i j hij rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hij hd
    have he : (g.val * (g⁻¹).val) i j = 0 := by rw [Units.mul_inv, Matrix.one_apply_ne hij.ne']
    rw [Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i), hg'.2 i, one_mul,
      add_eq_zero_iff_eq_neg'] at he
    have ht := congrArg norm he
    rw [norm_neg] at ht
    rw [← ht]
    refine norm_sum_le' _ _ (q_pos p).le fun k hk => ?_
    have hki := (mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rcases lt_trichotomy k j with hkj | rfl | hjk
      · rw [hinv.1 hkj, mul_zero, norm_zero]
        exact (q_pos p).le
      · rw [hinv.2 k, mul_one]
        exact hc hlt
      · rw [norm_mul]
        have h1 : ‖g.val i k‖ ≤ q p := hc hlt
        have h2 : ‖(g⁻¹).val k j‖ ≤ q p := ih (k.val - j.val) (by omega) k j hjk rfl
        exact (mul_le_mul h1 h2 (norm_nonneg _) (q_pos p).le).trans
          ((mul_le_of_le_one_right (q_pos p).le (q_lt p).le))
    · rw [hg'.1 hgt, zero_mul, norm_zero]
      exact (q_pos p).le

theorem exists_lower_whittaker {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) :
    ∃ A : cyclic (p := p) (vector (normChar (fun _ => α) p)) →ₗ[ℂ] ℂ,
      A ≠ 0 ∧ ∀ (h : N p n) (v : cyclic (p := p) (vector (normChar (fun _ => α) p))),
        A ⟨R h.val v.val, cyclic_R _ _ v.2⟩ = psi p n h * A v := by
  let a := normChar (fun _ => α) p
  have hu := unitaryData_normChar (p := p) hα
  have ha := hu.nz
  obtain ⟨u, hu_mem, hu_val⟩ := cell_vector hu
  let V := cyclic (p := p) (vector a)
  let ρ : N p n → V → V := fun h v => ⟨R h.val v.val, cyclic_R _ _ v.2⟩
  let f : V →ₗ[ℂ] (N p n → ℂ) := {
    toFun := fun v x => v.val x.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h1 : f ⟨u, hu_mem⟩ 1 = 1 := by
    change u 1 = 1
    rw [hu_val 1 (N p n).one_mem, ite_eq_left cell_one]
  have hp : ∀ x : N p n, 0 ≤ (psi p n x * f ⟨u, hu_mem⟩ x⁻¹).re := by
    intro x
    change 0 ≤ (psi p n x * u x.val⁻¹).re
    rw [hu_val x.val⁻¹ ((N p n).inv_mem x.property)]
    by_cases hc : cell x.val⁻¹
    · have hcx : cell x.val := by simpa using cell_inv ((N p n).inv_mem x.property) hc
      rw [ite_eq_left hc, psi_cell hcx, mul_one, Complex.one_re]
      exact zero_le_one
    · rw [ite_eq_right hc, mul_zero, Complex.zero_re]
  obtain ⟨A, hAu, hA⟩ := whittaker_cell exhaustible_N (psi p n) psi_cont ρ f
    (fun v => (eval_cont ha v.2).comp continuous_subtype_val) (fun _ _ _ => rfl)
    ⟨u, hu_mem⟩ h1 hp
  exact ⟨A, fun h0 => hAu (by rw [h0]; rfl), hA⟩

def w0 (p n : ℕ) [Fact p.Prime] : G p n := pGL Fin.revPerm

theorem w0_sq : w0 p n * w0 p n = 1 := by
  apply Units.ext
  ext r c
  rw [Units.val_mul, w0, pGL_mul_apply, coe_pGL, Units.val_one]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Equiv.Perm.inv_def, Matrix.one_apply]
  change (if r.rev.rev = c then (1 : ℚ_[p]) else 0) = if r = c then 1 else 0
  rw [Fin.rev_rev]

theorem w0_conj_apply (M : Mat p n) (i j : Fin n) :
    ((w0 p n).val * M * (w0 p n).val) i j = M i.rev j.rev := by
  rw [w0, mul_pGL_apply, pGL_mul_apply]
  simp

theorem w0_conj_mem_N {u : G p n} (hu : u ∈ JPSS.unipSub ℚ_[p] n) :
    w0 p n * u * w0 p n ∈ N p n := by
  have hu' := JPSS.mem_unipSub.mp hu
  rw [mem_N]
  refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
  · rw [Units.val_mul, Units.val_mul, w0_conj_apply]
    exact hu'.1 (Fin.rev_lt_rev.mpr hij)
  · rw [Units.val_mul, Units.val_mul, w0_conj_apply]
    exact hu'.2 i.rev

theorem subSum_w0_conj {u : G p n} :
    subSum (w0 p n * u * w0 p n) = superSum u.val := by
  unfold subSum superSum
  rw [sum_comm]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, transpose_apply, Units.val_mul]
  rw [w0_conj_apply, Fin.rev_rev, Fin.rev_rev]
  have hiff : i.rev.val = j.rev.val + 1 ↔ j.val = i.val + 1 := by
    simp only [Fin.val_rev]
    omega
  by_cases h : j.val = i.val + 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem exists_upper_whittaker {α : Fin n → ℂ} (hα : ∀ i, ‖α i‖ = 1) :
    ∃ A : cyclic (p := p) (vector (normChar (fun _ => α) p)) →ₗ[ℂ] ℂ,
      A ≠ 0 ∧ ∀ (u : G p n), u ∈ JPSS.unipSub ℚ_[p] n →
        ∀ v : cyclic (p := p) (vector (normChar (fun _ => α) p)),
        A ⟨R u v.val, cyclic_R _ _ v.2⟩ = stdChar p (superSum u.val) * A v := by
  obtain ⟨B, hB0, hB⟩ := exists_lower_whittaker (p := p) hα
  let a := normChar (fun _ => α) p
  let V := cyclic (p := p) (vector a)
  let W : V →ₗ[ℂ] V := {
    toFun := fun v => ⟨R (w0 p n) v.val, cyclic_R _ _ v.2⟩
    map_add' := fun _ _ => by ext x; rfl
    map_smul' := fun _ _ => by ext x; rfl }
  refine ⟨B.comp W, ?_, fun u hu v => ?_⟩
  · intro h0
    apply hB0
    ext v
    have h1 := LinearMap.congr_fun h0 (W v)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
    have hW2 : W (W v) = v := by
      ext x
      change R (w0 p n) (R (w0 p n) v.val) x = v.val x
      rw [← R_mul, w0_sq]
      simp [R_apply]
    rwa [hW2] at h1
  · let u' : N p n := ⟨w0 p n * u * w0 p n, w0_conj_mem_N hu⟩
    have hmul : W ⟨R u v.val, cyclic_R _ _ v.2⟩ = ⟨R u'.val (W v).val, cyclic_R _ _ (W v).2⟩ := by
      ext x
      change R (w0 p n) (R u v.val) x = R (w0 p n * u * w0 p n) (R (w0 p n) v.val) x
      rw [← R_mul, ← R_mul, mul_assoc, mul_assoc, w0_sq, mul_one]
    change B (W ⟨R u v.val, cyclic_R _ _ v.2⟩) = stdChar p (superSum u.val) * B (W v)
    rw [hmul, hB u' (W v)]
    congr 1
    change stdChar p (subSum (w0 p n * u * w0 p n)) = stdChar p (superSum u.val)
    rw [subSum_w0_conj]

end Selberg.Induction.PadicModel
