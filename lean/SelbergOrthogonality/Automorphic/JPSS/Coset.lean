module

public import SelbergDefinitions.Automorphic.JPSS.Coset
public import SelbergOrthogonality.Automorphic.Reduce.Strong
public import SelbergOrthogonality.Automorphic.Reduce.Siegel
public import SelbergOrthogonality.Automorphic.Measure.Adelic
public import SelbergOrthogonality.Automorphic.Measure.Unfold
public import SelbergOrthogonality.Automorphic.Arch.IwasawaExp

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

variable {m : ℕ}

section unip

variable (R : Type*) [CommRing R] (m : ℕ)

theorem diag_mul_of_upper {A B : Matrix (Fin m) (Fin m) R} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable {R m}

theorem mem_unipSub {γ : GL (Fin m) R} :
    γ ∈ unipSub R m ↔ (γ : Matrix (Fin m) (Fin m) R).IsUpperTriangular ∧
      ∀ i, (γ : Matrix (Fin m) (Fin m) R) i i = 1 := Iff.rfl

end unip

section rowred

def FixOut (C : Finset (Fin m)) (δ : GL (Fin m) ℤ) : Prop :=
  ∀ k l, (k ∉ C ∨ l ∉ C) → (δ : Matrix (Fin m) (Fin m) ℤ) k l = (1 : Matrix (Fin m) (Fin m) ℤ) k l

theorem FixOut.one (C : Finset (Fin m)) : FixOut C 1 := fun _ _ _ => rfl

theorem FixOut.mul {C : Finset (Fin m)} {δ δ' : GL (Fin m) ℤ} (h : FixOut C δ) (h' : FixOut C δ') :
    FixOut C (δ * δ') := by
  intro k l hkl
  rw [Units.val_mul, Matrix.mul_apply]
  rcases hkl with hk | hl
  · simp_rw [h k _ (Or.inl hk), one_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj])
      (fun h => absurd (mem_univ k) h)]
    simp only [↓reduceIte, one_mul]
    exact h' k l (Or.inl hk)
  · simp_rw [h' _ l (Or.inr hl), one_apply]
    rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj])
      (fun h => absurd (mem_univ l) h)]
    simp only [↓reduceIte, mul_one]
    exact h k l (Or.inr hl)

theorem vecMul_fixOut_out {C : Finset (Fin m)} {δ : GL (Fin m) ℤ} (h : FixOut C δ)
    (v : Fin m → ℤ) {l : Fin m} (hl : l ∉ C) : (v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ)) l = v l := by
  simp only [vecMul, dotProduct]
  simp_rw [h _ l (Or.inr hl), one_apply]
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj])
    (fun h => absurd (mem_univ l) h)]
  simp

theorem vecMul_fixOut_zero {C : Finset (Fin m)} {δ : GL (Fin m) ℤ} (h : FixOut C δ)
    {v : Fin m → ℤ} (hv : ∀ k ∈ C, v k = 0) : v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ) = v := by
  funext l
  by_cases hl : l ∈ C
  · simp only [vecMul, dotProduct]
    rw [hv l hl, Finset.sum_eq_zero]
    intro k _
    by_cases hk : k ∈ C
    · rw [hv k hk, zero_mul]
    · rw [h k l (Or.inl hk), one_apply_ne (by rintro rfl; exact hk hl), mul_zero]
  · exact vecMul_fixOut_out h v hl

theorem vecMul_transvection (v : Fin m → ℤ) {i j : Fin m} (c : ℤ) (k : Fin m) :
    (v ᵥ* transvection i j c) k = v k + if k = j then v i * c else 0 := by
  simp only [transvection, vecMul_add, vecMul_one, Pi.add_apply]
  congr 1
  simp only [vecMul, dotProduct, single_apply]
  split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl])
      (fun h => absurd (mem_univ i) h)]
    simp
  · exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]

theorem fixOut_transv {C : Finset (Fin m)} {i j : Fin m} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j)
    (c : ℤ) : FixOut C (transvUnit i j hij c) := by
  intro k l hkl
  change transvection i j c k l = _
  simp only [transvection, Matrix.add_apply, single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rcases hkl with h | h <;> contradiction
  · rw [add_zero]

theorem exists_kill (C : Finset (Fin m)) {i j : Fin m} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
    ∀ (N : ℕ) (v : Fin m → ℤ), (v j).natAbs ≤ N → ∃ δ : GL (Fin m) ℤ, FixOut C δ ∧
      (v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ)) i = 0 ∧
      ∀ k, k ≠ i → k ≠ j → (v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ)) k = v k := by
  have hji : j ≠ i := Ne.symm hij
  intro N
  induction N with
  | zero =>
    intro v hv
    have hv0 : v j = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hv)
    refine ⟨transvUnit i j hij 1 * transvUnit j i hji (-1), (fixOut_transv hi hj hij 1).mul
      (fixOut_transv hj hi hji (-1)), ?_, fun k hki hkj => ?_⟩
    · rw [Units.val_mul, ← vecMul_vecMul]
      change ((v ᵥ* transvection i j 1) ᵥ* transvection j i (-1)) i = 0
      simp only [vecMul_transvection, hij, ↓reduceIte, hv0]
      ring
    · rw [Units.val_mul, ← vecMul_vecMul]
      change ((v ᵥ* transvection i j 1) ᵥ* transvection j i (-1)) k = v k
      simp only [vecMul_transvection, hki, hkj, ↓reduceIte, add_zero]
  | succ N ih =>
    intro v hv
    by_cases hv0 : v j = 0
    · exact ih v (by rw [hv0]; simp)
    set q := v i / v j
    set r := v i % v j
    have hr : v i - v j * q = r := (Int.emod_def _ _).symm
    have hrlt : r.natAbs < (v j).natAbs := by
      have h1 : 0 ≤ r := Int.emod_nonneg _ hv0
      have h2 : r < ((v j).natAbs : ℤ) := Int.emod_lt _ hv0
      have h3 : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg h1
      omega
    set w : Fin m → ℤ := (((v ᵥ* transvection j i (-q)) ᵥ* transvection i j 1) ᵥ*
      transvection j i (-1)) ᵥ* transvection i j 1
    have hwj : w j = r := by
      simp only [w, vecMul_transvection, hij, hji, ↓reduceIte, add_zero]
      rw [← hr]
      ring
    have hwi : w i = -v j := by
      simp only [w, vecMul_transvection, hij, hji, ↓reduceIte, add_zero]
      ring
    have hwk : ∀ k, k ≠ i → k ≠ j → w k = v k := fun k hki hkj => by
      simp only [w, vecMul_transvection, hki, hkj, ↓reduceIte, add_zero]
    obtain ⟨δ, hδ, hδi, hδk⟩ := ih w (by rw [hwj]; omega)
    refine ⟨transvUnit j i hji (-q) * transvUnit i j hij 1 * transvUnit j i hji (-1) *
      transvUnit i j hij 1 * δ,
      ((((fixOut_transv hj hi hji _).mul (fixOut_transv hi hj hij _)).mul
        (fixOut_transv hj hi hji _)).mul (fixOut_transv hi hj hij _)).mul hδ, ?_,
      fun k hki hkj => ?_⟩
    · simp only [Units.val_mul, ← vecMul_vecMul]
      exact hδi
    · simp only [Units.val_mul, ← vecMul_vecMul]
      change (w ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ)) k = v k
      rw [hδk k hki hkj]
      exact hwk k hki hkj

theorem exists_kill_all (C : Finset (Fin m)) {j : Fin m} (hj : j ∈ C) (v : Fin m → ℤ) :
    ∃ δ : GL (Fin m) ℤ, FixOut C δ ∧
      ∀ k ∈ C, k ≠ j → (v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ)) k = 0 := by
  classical
  suffices h : ∀ s : Finset (Fin m), s ⊆ C → j ∉ s → ∃ δ : GL (Fin m) ℤ, FixOut C δ ∧
      ∀ k ∈ s, (v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ)) k = 0 by
    obtain ⟨δ, hδ, h0⟩ := h (C.erase j) (erase_subset j C) (notMem_erase j C)
    exact ⟨δ, hδ, fun k hk hkj => h0 k (mem_erase.mpr ⟨hkj, hk⟩)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => ⟨1, FixOut.one C, fun k hk => absurd hk (notMem_empty k)⟩
  | insert i s his ih =>
    intro hsC hjs
    have hiC : i ∈ C := hsC (mem_insert_self i s)
    have hij : i ≠ j := fun e => hjs (e ▸ mem_insert_self i s)
    obtain ⟨δ, hδ, h0⟩ := ih ((subset_insert i s).trans hsC) (fun h => hjs (mem_insert_of_mem h))
    obtain ⟨δ', hδ', hi', hk'⟩ := exists_kill C hiC hj hij _ (v ᵥ* (δ : Matrix (Fin m) (Fin m) ℤ))
      le_rfl
    refine ⟨δ * δ', hδ.mul hδ', fun k hk => ?_⟩
    rw [Units.val_mul, ← vecMul_vecMul]
    rcases mem_insert.mp hk with rfl | hks
    · exact hi'
    · have hki : k ≠ i := fun e => his (e ▸ hks)
      have hkj : k ≠ j := fun e => hjs (e ▸ mem_insert_of_mem hks)
      rw [hk' k hki hkj, h0 k hks]

theorem exists_upper_int (A : Matrix (Fin m) (Fin m) ℤ) :
    ∃ δ : GL (Fin m) ℤ, (A * (δ : Matrix (Fin m) (Fin m) ℤ)).IsUpperTriangular := by
  suffices h : ∀ r ≤ m, ∃ δ : GL (Fin m) ℤ, ∀ i : Fin m, m - r ≤ (i : ℕ) → ∀ j : Fin m, j < i →
      (A * (δ : Matrix (Fin m) (Fin m) ℤ)) i j = 0 by
    obtain ⟨δ, hδ⟩ := h m le_rfl
    exact ⟨δ, fun i j hij => hδ i (by omega) j hij⟩
  intro r
  induction r with
  | zero => exact fun _ => ⟨1, fun i hi => absurd i.2 (by omega)⟩
  | succ r ih =>
    intro hr
    obtain ⟨δ, hδ⟩ := ih (by omega)
    set i : Fin m := ⟨m - r - 1, by omega⟩ with hi
    set C : Finset (Fin m) := univ.filter (· ≤ i) with hC
    obtain ⟨δ', hδ', h0⟩ := exists_kill_all C (j := i) (by simp [C])
      ((A * (δ : Matrix (Fin m) (Fin m) ℤ)) i)
    refine ⟨δ * δ', fun i' hi' j hj => ?_⟩
    rw [Units.val_mul, ← Matrix.mul_assoc, mul_apply_eq_vecMul]
    rcases (show (i' : ℕ) = m - r - 1 ∨ m - r ≤ i' by omega) with h | h
    · have e : i' = i := Fin.ext h
      subst e
      exact h0 j (by simp only [C, mem_filter, mem_univ, true_and]; exact hj.le) hj.ne
    · rw [vecMul_fixOut_zero hδ' (fun k hk => hδ i' h k (by
        simp only [C, mem_filter, mem_univ, true_and] at hk
        rw [Fin.le_def] at hk
        rw [Fin.lt_def]
        have : (i : ℕ) = m - r - 1 := rfl
        omega))]
      exact hδ i' h j hj

theorem exists_den (A : Matrix (Fin m) (Fin m) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ A' : Matrix (Fin m) (Fin m) ℤ, ∀ i j, ((A' i j : ℤ) : ℚ) = D * A i j := by
  refine ⟨∏ i, ∏ j, (A i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    (A i j).den_pos, ?_⟩
  have hd : ∀ i j, (A i j).den ∣ ∏ i, ∏ j, (A i j).den := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (A i j).den) (mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (mem_univ i))
  refine ⟨fun i j => (A i j).num * ((∏ i, ∏ j, (A i j).den) / (A i j).den : ℕ), fun i j => ?_⟩
  obtain ⟨c, hc⟩ := hd i j
  have hden : (A i j).den ≠ 0 := (A i j).den_nz
  show (((A i j).num * ((∏ i, ∏ j, (A i j).den) / (A i j).den : ℕ) : ℤ) : ℚ) = _
  rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hden)]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem exists_upper_rat (γ : GL (Fin m) ℚ) :
    ∃ δ : GL (Fin m) ℤ, ((γ * intGL m δ : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ).IsUpperTriangular := by
  obtain ⟨D, hD, A', hA'⟩ := exists_den (γ : Matrix (Fin m) (Fin m) ℚ)
  obtain ⟨δ, hδ⟩ := exists_upper_int A'
  refine ⟨δ, fun i j hij => ?_⟩
  have h := hδ hij
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : ((A' * (δ : Matrix (Fin m) (Fin m) ℤ)) i j : ℚ) =
      D * ((γ * intGL m δ : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) i j := by
    simp only [Matrix.mul_apply, Units.val_mul, Int.cast_sum, Int.cast_mul, hA', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [intGL, mul_assoc]
  rw [h, Int.cast_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hD'

end rowred

section borel

def PosQ (m : ℕ) : Type := {t : Fin m → ℚ // ∀ i, 0 < t i}

def dP (t : PosQ m) : GL (Fin m) ℚ := diagGL fun i => Units.mk0 (t.1 i) (t.2 i).ne'

theorem coe_dP (t : PosQ m) : (dP t : Matrix (Fin m) (Fin m) ℚ) = diagonal t.1 := rfl

theorem map_diagGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : Fin m → Rˣ) :
    Matrix.GeneralLinearGroup.map f (diagGL d) = diagGL fun i => Units.map f.toMonoidHom (d i) := by
  refine Units.ext ?_
  ext i j
  simp [diagGL, diagonal_apply]
  split_ifs <;> simp

theorem exists_iwQ (γ : GL (Fin m) ℚ) : ∃ n ∈ unipSub ℚ m, ∃ t : PosQ m, ∃ δ : GL (Fin m) ℤ,
    γ = n * dP t * intGL m δ := by
  obtain ⟨δ, hδ⟩ := exists_upper_rat γ
  set b := γ * intGL m δ with hb
  have hdet : ∏ i, (b : Matrix (Fin m) (Fin m) ℚ) i i ≠ 0 := by
    rw [← det_of_isUpperTriangular hδ]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit).ne_zero
  have he : ∀ i, (b : Matrix (Fin m) (Fin m) ℚ) i i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp hdet i (mem_univ i)
  set e : Fin m → ℚˣ := fun i => Units.mk0 _ (he i) with heq
  set σ : Fin m → ℤˣ := fun i => if 0 < (b : Matrix (Fin m) (Fin m) ℚ) i i then 1 else -1 with hσ
  set t : PosQ m := ⟨fun i => |(b : Matrix (Fin m) (Fin m) ℚ) i i|, fun i => abs_pos.mpr (he i)⟩
  set n := b * (diagGL e)⁻¹ with hn
  have hnm : (n : Matrix (Fin m) (Fin m) ℚ) = (b : Matrix (Fin m) (Fin m) ℚ) *
      diagonal fun i => ((b : Matrix (Fin m) (Fin m) ℚ) i i)⁻¹ := by
    rw [hn, diagGL_inv, Units.val_mul]
    rfl
  have hnU : n ∈ unipSub ℚ m := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [hnm, mul_diagonal, hδ hij, zero_mul]
    · rw [hnm, mul_diagonal, mul_inv_cancel₀ (he i)]
  have key : dP t * intGL m (diagGL σ) = diagGL e := by
    refine Units.ext ?_
    rw [Units.val_mul, intGL, map_diagGL]
    change diagonal t.1 * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [t, σ, e, Units.val_mk0]
    split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (he i))]
  refine ⟨n, hnU, t, diagGL σ * δ⁻¹, ?_⟩
  rw [map_mul, map_inv, ← mul_assoc, mul_assoc n, key, hn, inv_mul_cancel_right, hb,
    mul_inv_cancel_right]

theorem diag_eq_one_of_int {ε : GL (Fin m) ℤ} (hu : (ε : Matrix (Fin m) (Fin m) ℤ).IsUpperTriangular)
    (hpos : ∀ i, 0 < (ε : Matrix (Fin m) (Fin m) ℤ) i i) (i : Fin m) :
    (ε : Matrix (Fin m) (Fin m) ℤ) i i = 1 := by
  have hinv : ((ε⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ).IsUpperTriangular := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hu
  have h := diag_mul_of_upper ℤ m hu hinv i
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq] at h
  exact Int.eq_one_of_mul_eq_one_right (hpos i).le h.symm

theorem coe_dP_conj (t t' : PosQ m) (n : GL (Fin m) ℚ) (i j : Fin m) :
    (((dP t')⁻¹ * n * dP t : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) i j =
      (t'.1 i)⁻¹ * (n : Matrix (Fin m) (Fin m) ℚ) i j * t.1 j := by
  rw [dP, diagGL_inv, Units.val_mul, Units.val_mul]
  change (diagonal _ * (n : Matrix (Fin m) (Fin m) ℚ) * diagonal t.1 : Matrix (Fin m) (Fin m) ℚ) i j = _
  rw [mul_diagonal, diagonal_mul]
  simp

theorem dP_conj_mem {t t' : PosQ m} {n : GL (Fin m) ℚ} (hn : n ∈ unipSub ℚ m)
    (h : ratGL m ((dP t')⁻¹ * n * dP t) ∈ Kf m) :
    t = t' ∧ (dP t')⁻¹ * n * dP t ∈ unipSub ℚ m ∧
      ∃ ε : GL (Fin m) ℤ, intGL m ε = (dP t')⁻¹ * n * dP t := by
  obtain ⟨ε, hε⟩ := exists_intGL_of_mem_Kf h
  have hent : ∀ i j, (((ε : Matrix (Fin m) (Fin m) ℤ) i j : ℤ) : ℚ) =
      (t'.1 i)⁻¹ * (n : Matrix (Fin m) (Fin m) ℚ) i j * t.1 j := by
    intro i j
    rw [← coe_dP_conj, ← hε]
    rfl
  have hu : (ε : Matrix (Fin m) (Fin m) ℤ).IsUpperTriangular := fun i j hij => by
    have := hent i j
    rw [hn.1 hij, mul_zero, zero_mul] at this
    exact_mod_cast this
  have hpos : ∀ i, 0 < (ε : Matrix (Fin m) (Fin m) ℤ) i i := fun i => by
    have := hent i i
    rw [hn.2 i, mul_one] at this
    have h2 : (0 : ℚ) < (t'.1 i)⁻¹ * t.1 i := mul_pos (inv_pos.mpr (t'.2 i)) (t.2 i)
    rw [← this] at h2
    exact_mod_cast h2
  have h1 := diag_eq_one_of_int hu hpos
  have htt : ∀ i, t.1 i = t'.1 i := fun i => by
    have := hent i i
    rw [h1 i, hn.2 i, mul_one, Int.cast_one] at this
    field_simp [(t'.2 i).ne'] at this
    linarith
  refine ⟨Subtype.ext (funext htt), ⟨fun i j hij => ?_, fun i => ?_⟩, ε, hε⟩
  · rw [coe_dP_conj, hn.1 hij, mul_zero, zero_mul]
  · rw [coe_dP_conj, hn.2 i, mul_one, htt i, inv_mul_cancel₀ (t'.2 i).ne']

theorem conj_mem_unipSub {R : Type*} [CommRing R] (d : Fin m → Rˣ) {n : GL (Fin m) R}
    (hn : n ∈ unipSub R m) : diagGL d * n * (diagGL d)⁻¹ ∈ unipSub R m := by
  rw [diagGL_inv]
  have e : ∀ i j, ((diagGL d * n * diagGL d⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j =
      (d i : R) * (n : Matrix (Fin m) (Fin m) R) i j * ((d⁻¹) j : R) := by
    intro i j
    rw [Units.val_mul, Units.val_mul]
    change (diagonal _ * (n : Matrix (Fin m) (Fin m) R) * diagonal _ : Matrix (Fin m) (Fin m) R) i j = _
    rw [mul_diagonal, diagonal_mul]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [e, hn.1 hij, mul_zero, zero_mul]
  · rw [e, hn.2 i, mul_one, Pi.inv_apply, Units.mul_inv]

theorem map_mem_unipSub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : GL (Fin m) R}
    (hn : n ∈ unipSub R m) : Matrix.GeneralLinearGroup.map f n ∈ unipSub S m := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change f ((n : Matrix (Fin m) (Fin m) R) i j) = 0
    rw [hn.1 hij, map_zero]
  · change f ((n : Matrix (Fin m) (Fin m) R) i i) = 1
    rw [hn.2 i, map_one]

end borel

section cube

theorem unip_mul_apply {R : Type*} [CommRing R] {N X : Matrix (Fin m) (Fin m) R}
    (hN : N.IsUpperTriangular) (hN1 : ∀ i, N i i = 1) (hX : X.IsUpperTriangular)
    (hX1 : ∀ i, X i i = 1) {i j : Fin m} (hij : i < j) (h0 : ∀ l, i < l → l < j → N i l = 0) :
    (N * X) i j = N i j + X i j := by
  rw [Matrix.mul_apply]
  have e : ∀ l, N i l * X l j = (if l = i then X i j else 0) + (if l = j then N i j else 0) := by
    intro l
    by_cases hli : l = i
    · subst hli
      simp [hij.ne, hN1]
    by_cases hlj : l = j
    · subst hlj
      simp [hli, hX1]
    simp only [hli, hlj, ↓reduceIte, add_zero]
    rcases lt_or_gt_of_ne hli with h | h
    · rw [hN h, zero_mul]
    rcases lt_or_gt_of_ne hlj with h' | h'
    · rw [h0 l h h', zero_mul]
    · rw [hX h', mul_zero]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ]
  simp only [↓reduceIte]
  ring

theorem exists_row (X : Matrix (Fin m) (Fin m) ℝ) (hX : X.IsUpperTriangular)
    (hX1 : ∀ i, X i i = 1) (i : Fin m) :
    ∃ r : Fin m → ℤ, r i = 1 ∧ (∀ l, l < i → r l = 0) ∧
      ∀ j, i < j → ((fun l => (r l : ℝ)) ᵥ* X) j ∈ Set.Ico (0 : ℝ) 1 := by
  suffices h : ∀ J : ℕ, ∃ r : Fin m → ℤ, r i = 1 ∧ (∀ l, l ≠ i → (l < i ∨ J ≤ (l : ℕ)) → r l = 0) ∧
      ∀ j : Fin m, i < j → (j : ℕ) < J → ((fun l => (r l : ℝ)) ᵥ* X) j ∈ Set.Ico (0 : ℝ) 1 by
    obtain ⟨r, h1, h2, h3⟩ := h m
    exact ⟨r, h1, fun l hl => h2 l hl.ne (Or.inl hl), fun j hj => h3 j hj j.2⟩
  intro J
  induction J with
  | zero =>
    refine ⟨Pi.single i 1, Pi.single_eq_same _ _, fun l hl _ => Pi.single_eq_of_ne hl _,
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ J ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih
    by_cases hJ : (i : ℕ) < J ∧ J < m
    · set j0 : Fin m := ⟨J, hJ.2⟩
      have hij0 : i < j0 := hJ.1
      set c : ℤ := -⌊((fun l => (r l : ℝ)) ᵥ* X) j0⌋
      refine ⟨r + Pi.single j0 c, ?_, fun l hl hl' => ?_, fun j hj hjJ => ?_⟩
      · rw [Pi.add_apply, Pi.single_eq_of_ne hij0.ne, add_zero, h1]
      · have hlj : l ≠ j0 := by
          rintro rfl
          rcases hl' with h | h
          · exact absurd (h.trans hij0) (lt_irrefl _)
          · exact absurd h (by simp [j0])
        rw [Pi.add_apply, Pi.single_eq_of_ne hlj, add_zero]
        exact h2 l hl (hl'.imp_right fun h => by omega)
      · have e : ((fun l => (((r + Pi.single j0 c : Fin m → ℤ) l : ℤ) : ℝ)) ᵥ* X) j =
            ((fun l => (r l : ℝ)) ᵥ* X) j + c * X j0 j := by
          simp only [Pi.add_apply, Int.cast_add, vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j0 (fun l _ hl => by rw [Pi.single_eq_of_ne hl, Int.cast_zero,
            zero_mul]) (fun h => absurd (mem_univ j0) h), Pi.single_eq_same]
        rw [e]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjJ with h | h
        · rw [hX (show j < j0 from h), mul_zero, add_zero]
          exact h3 j hj h
        · have hj0 : j = j0 := Fin.ext h
          subst hj0
          rw [hX1, mul_one]
          simp only [c, Int.cast_neg, ← sub_eq_add_neg]
          exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · refine ⟨r, h1, fun l hl hl' => h2 l hl (hl'.imp_right fun h => ?_), fun j hj hjJ => ?_⟩
      · rcases Nat.lt_or_ge (l : ℕ) J with h' | h'
        · exfalso
          have : (l : ℕ) = J := by omega
          apply hJ
          refine ⟨?_, by omega⟩
          by_contra hc
          have : l ≤ i := by rw [Fin.le_def]; omega
          rcases hl' with h'' | h''
          · omega
          · omega
        · exact h'
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hjJ with h | h
        · exact h3 j hj h
        · exfalso
          apply hJ
          exact ⟨by rw [← h]; exact hj, by rw [← h]; exact j.2⟩

theorem exists_cube (X : Matrix (Fin m) (Fin m) ℝ) (hX : X.IsUpperTriangular)
    (hX1 : ∀ i, X i i = 1) :
    ∃ N : GL (Fin m) ℤ, N ∈ unipSub ℤ m ∧ ∀ i j, i < j →
      (((intGLR m N : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) * X) i j ∈ Set.Ico (0 : ℝ) 1 := by
  choose r hr1 hr0 hrX using exists_row X hX hX1
  set M : Matrix (Fin m) (Fin m) ℤ := fun i l => r i l with hM
  have hMu : M.IsUpperTriangular := fun i l h => hr0 i l h
  have hdet : IsUnit M.det := by
    rw [det_of_isUpperTriangular hMu]
    simp [M, hr1]
  refine ⟨Matrix.nonsingInvUnit M hdet, ⟨hMu, fun i => hr1 i⟩, fun i j hij => ?_⟩
  rw [mul_apply_eq_vecMul]
  exact hrX i j hij

theorem cube_unique {N X X' : Matrix (Fin m) (Fin m) ℝ} (hN : N.IsUpperTriangular)
    (hN1 : ∀ i, N i i = 1) (hNZ : ∀ i j, ∃ z : ℤ, N i j = z) (hX : X.IsUpperTriangular)
    (hX1 : ∀ i, X i i = 1) (hXc : ∀ i j, i < j → X i j ∈ Set.Ico (0 : ℝ) 1)
    (hX'c : ∀ i j, i < j → X' i j ∈ Set.Ico (0 : ℝ) 1) (h : N * X = X') : N = 1 := by
  have key : ∀ i, ∀ J : ℕ, ∀ j : Fin m, i < j → (j : ℕ) < J → N i j = 0 := by
    intro i J
    induction J with
    | zero => exact fun j _ hj => absurd hj (Nat.not_lt_zero _)
    | succ J ih =>
      intro j hij hjJ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjJ with hj | hj
      · exact ih j hij hj
      · have e := unip_mul_apply hN hN1 hX hX1 hij (fun l hil hlj => ih l hil (by
          rw [Fin.lt_def] at hlj
          omega))
        rw [h] at e
        obtain ⟨z, hz⟩ := hNZ i j
        have h1 := hXc i j hij
        have h2 := hX'c i j hij
        rw [e, hz] at h2
        rw [hz]
        have a1 : (z : ℝ) < 1 := by linarith [h1.1, h2.2]
        have a2 : (-1 : ℝ) < z := by linarith [h1.2, h2.1]
        have b1 : z < 1 := by exact_mod_cast a1
        have b2 : -1 < z := by exact_mod_cast a2
        have : z = 0 := by omega
        simp [this]
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [key i m j hij j.2, one_apply_ne hij.ne]
  · rw [hN1, one_apply_eq]
  · rw [hN hij, one_apply_ne hij.ne']

end cube

section cubeR

open Selberg.Automorphic.Arch MeasureTheory
open scoped Pointwise

def cubeR (m : ℕ) : Set (GL (Fin m) ℝ) := {y | ∀ q, (iwCoord y).2 q ∈ Set.Ico (0 : ℝ) 1}

theorem measurableSet_cubeR : MeasurableSet (cubeR m) := by
  have : cubeR m = ⋂ q, (fun y => (iwCoord y).2 q) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext y
    simp [cubeR]
  rw [this]
  exact MeasurableSet.iInter fun q =>
    ((measurable_pi_apply q).comp (measurable_snd.comp measurable_iwCoord)) measurableSet_Ico

theorem eq_nU {V : GL (Fin m) ℝ} (hV : V ∈ unipSub ℝ m) :
    V = nU (fun q => (V : Matrix (Fin m) (Fin m) ℝ) q.1.row q.1.col) := by
  refine Units.ext ?_
  ext i j
  change _ = nMatU (fun q => (V : Matrix (Fin m) (Fin m) ℝ) q.1.row q.1.col) i j
  unfold nMatU
  split_ifs with h h'
  · rfl
  · subst h'
    rw [hV.2]
  · rw [hV.1 (lt_of_le_of_ne (not_lt.mp h) (Ne.symm h'))]

theorem iwCoord_unip_mul {V : GL (Fin m) ℝ} (hV : V ∈ unipSub ℝ m) (y : GL (Fin m) ℝ) :
    iwCoord (V * y) = ((iwCoord y).1,
      fun q => ((V * nU (iwCoord y).2 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) q.1.row q.1.col) := by
  have hW : V * nU (iwCoord y).2 ∈ unipSub ℝ m := mul_mem hV (unipU_nU _)
  have e : V * y = iwPsi m ((iwCoord y).1,
      fun q => ((V * nU (iwCoord y).2 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) q.1.row q.1.col) := by
    conv_lhs => rw [← iwPsi_iwCoord y]
    simp only [iwPsi]
    rw [← mul_assoc, ← eq_nU hW]
  rw [e, iwCoord_iwPsi]

theorem exists_cubeR (y : GL (Fin m) ℝ) :
    ∃ N : GL (Fin m) ℤ, N ∈ unipSub ℤ m ∧ intGLR m N * y ∈ cubeR m := by
  obtain ⟨N, hN, hc⟩ := exists_cube ((nU (iwCoord y).2 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
    (unipU_nU (iwCoord y).2).1 (unipU_nU _).2
  refine ⟨N, hN, fun q => ?_⟩
  rw [iwCoord_unip_mul (by exact map_mem_unipSub (Int.castRingHom ℝ) hN)]
  exact hc _ _ (lt_of_le_of_ne q.1.row_le q.2)

theorem eq_one_of_cubeR {N : GL (Fin m) ℤ} (hN : intGLR m N ∈ unipSub ℝ m) {y : GL (Fin m) ℝ}
    (hy : y ∈ cubeR m) (hNy : intGLR m N * y ∈ cubeR m) : N = 1 := by
  have hc := iwCoord_unip_mul hN y
  have hX := unipU_nU (iwCoord y).2
  have h1 := cube_unique (N := ((intGLR m N : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ))
    (X := ((nU (iwCoord y).2 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ))
    (X' := ((intGLR m N * nU (iwCoord y).2 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ))
    hN.1 hN.2 (fun i j => ⟨(N : Matrix (Fin m) (Fin m) ℤ) i j, rfl⟩) hX.1 hX.2
    (fun i j hij => by
      have := hy ⟨TIdx.mk i j hij.le, hij.ne⟩
      change nMatU (iwCoord y).2 i j ∈ _
      simp only [nMatU, hij, ↓reduceDIte]
      exact this)
    (fun i j hij => by
      have := hNy ⟨TIdx.mk i j hij.le, hij.ne⟩
      rw [hc] at this
      exact this)
    rfl
  apply intGLR_injective
  rw [map_one]
  exact Units.ext h1

end cubeR

section domD

open Selberg.Automorphic.Arch MeasureTheory
open scoped Pointwise

instance : Countable (PosQ m) := inferInstanceAs (Countable {t : Fin m → ℚ // ∀ i, 0 < t i})

instance (μ : Measure (AdelicGL m)) [SMulInvariantMeasure (GL (Fin m) ℚ) (AdelicGL m) μ]
    (H : Subgroup (GL (Fin m) ℚ)) : SMulInvariantMeasure H (AdelicGL m) μ :=
  ⟨fun n _ hs => SMulInvariantMeasure.measure_preimage_smul (n : GL (Fin m) ℚ) hs⟩

def boxA (m : ℕ) : Set (AdelicGL m) := cubeR m ×ˢ (Kf m : Set (GL (Fin m) FiniteAdeles))

def domD (m : ℕ) : Set (AdelicGL m) := ⋃ t : PosQ m, dP t • boxA m

theorem measurableSet_boxA : MeasurableSet (boxA m) :=
  measurableSet_cubeR.prod isOpen_Kf.measurableSet

theorem measurableSet_domD : MeasurableSet (domD m) :=
  MeasurableSet.iUnion fun t => measurableSet_boxA.const_smul (dP t)

theorem smul_fst (γ : GL (Fin m) ℚ) (z : AdelicGL m) :
    (γ • z).1 = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * z.1 := rfl

theorem smul_snd (γ : GL (Fin m) ℚ) (z : AdelicGL m) : (γ • z).2 = ratGL m γ * z.2 := rfl

theorem eq_of_boxA {t t' : PosQ m} {n : GL (Fin m) ℚ} (hn : n ∈ unipSub ℚ m) {z z' : AdelicGL m}
    (hz : z ∈ boxA m) (hz' : z' ∈ boxA m) (h : n • (dP t • z) = dP t' • z') : t = t' ∧ n = 1 := by
  rw [smul_smul] at h
  have h2 : ((dP t')⁻¹ * n * dP t) • z = z' := by
    rw [mul_assoc, mul_smul, h, inv_smul_smul]
  have hf : ratGL m ((dP t')⁻¹ * n * dP t) ∈ Kf m := by
    have e : ratGL m ((dP t')⁻¹ * n * dP t) * z.2 = z'.2 := by
      rw [← smul_snd, h2]
    rw [eq_mul_inv_iff_mul_eq.mpr e]
    exact mul_mem hz'.2 (inv_mem hz.2)
  obtain ⟨htt, hM, ε, hε⟩ := dP_conj_mem hn hf
  subst htt
  refine ⟨rfl, ?_⟩
  have hεR : intGLR m ε ∈ unipSub ℝ m := by
    rw [← map_intGL_real, hε]
    exact map_mem_unipSub _ hM
  have h1 : intGLR m ε * z.1 ∈ cubeR m := by
    rw [← map_intGL_real, hε, ← smul_fst, h2]
    exact hz'.1
  have h3 := eq_one_of_cubeR hεR hz.1 h1
  subst h3
  rw [map_one] at hε
  calc n = dP t * ((dP t)⁻¹ * n * dP t) * (dP t)⁻¹ := by group
    _ = 1 := by rw [← hε]; group

theorem exists_smul_mem_domD (x : AdelicGL m) : ∃ n ∈ unipSub ℚ m, n • x ∈ domD m := by
  obtain ⟨γ, s, -, k, hk, rfl⟩ := adelic_reduction x
  obtain ⟨n0, hn0, t, δ, rfl⟩ := exists_iwQ γ
  obtain ⟨N, hN, hc⟩ := exists_cubeR (intGLR m δ * s)
  refine ⟨dP t * intGL m N * (dP t)⁻¹ * n0⁻¹,
    mul_mem (conj_mem_unipSub _ (map_mem_unipSub _ hN)) (inv_mem hn0), ?_⟩
  refine Set.mem_iUnion.mpr ⟨t, Set.mem_smul_set.mpr ⟨intGL m (N * δ) • (s, k), ⟨?_, ?_⟩, ?_⟩⟩
  · rw [smul_fst, map_intGL_real, map_mul, mul_assoc]
    exact hc
  · rw [smul_snd]
    exact mul_mem (ratGL_intGL_mem_Kf _) hk
  · rw [← smul_def, smul_smul, smul_smul]
    congr 1
    rw [map_mul]
    group

theorem existsUnique_smul_mem_domD (x : AdelicGL m) :
    ∃! n : unipSub ℚ m, n • x ∈ domD m := by
  obtain ⟨n, hn, hx⟩ := exists_smul_mem_domD x
  refine ⟨⟨n, hn⟩, hx, fun n' hn' => ?_⟩
  obtain ⟨t, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t', hn'⟩ := Set.mem_iUnion.mp hn'
  obtain ⟨z, hz, hzx⟩ := Set.mem_smul_set.mp hx
  obtain ⟨z', hz', hzx'⟩ := Set.mem_smul_set.mp hn'
  have e : ((n' : GL (Fin m) ℚ) * n⁻¹) • (dP t • z) = dP t' • z' := by
    rw [hzx, hzx', mul_smul, inv_smul_smul]
    rfl
  have h1 := (eq_of_boxA (mul_mem n'.2 (inv_mem hn)) hz hz' e).2
  exact Subtype.ext (mul_inv_eq_one.mp h1)

theorem isFundamentalDomain_domD (μ : Measure (AdelicGL m)) :
    IsFundamentalDomain (unipSub ℚ m) (domD m) μ :=
  IsFundamentalDomain.mk' measurableSet_domD.nullMeasurableSet existsUnique_smul_mem_domD

theorem pairwise_disjoint_domD :
    Pairwise (Function.onFun Disjoint fun t : PosQ m => dP t • boxA m) := by
  intro t t' htt
  refine Set.disjoint_left.mpr fun x hx hx' => htt ?_
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨z', hz', e⟩ := Set.mem_smul_set.mp hx'
  exact (eq_of_boxA (one_mem _) hz hz' (by rw [one_smul, e])).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem setIntegral_fundH_domD {F : AdelicGL m → E} (hF : ∀ n ∈ unipSub ℚ m, ∀ x, F (n • x) = F x) :
    ∫ x in fundH (unipSub ℚ m), F x ∂haarA m = ∫ x in domD m, F x ∂haarA m :=
  (isFundamentalDomain_fundH _ _).setIntegral_eq (isFundamentalDomain_domD _) fun n x => hF n n.2 x

theorem setIntegral_domD {F : AdelicGL m → E} (hF : IntegrableOn F (domD m) (haarA m)) :
    ∫ x in domD m, F x ∂haarA m = ∑' t : PosQ m, ∫ x in boxA m, F (dP t • x) ∂haarA m := by
  rw [domD, integral_iUnion (fun t => measurableSet_boxA.const_smul (dP t)) pairwise_disjoint_domD hF]
  exact tsum_congr fun t => setIntegral_smul (haarA m) _ _ F

end domD

section boxInt

open Selberg.Automorphic.Arch MeasureTheory

def cubeO (m : ℕ) : Set (OffIdx m → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1

def chiC (m : ℕ) : (OffIdx m → ℝ) → ℂ := (cubeO m).indicator 1

theorem integral_chiC : ∫ u, chiC m u = 1 := by
  unfold chiC
  rw [integral_indicator (show MeasurableSet (cubeO m) from
    MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
  simp [Measure.real, cubeO, Real.volume_pi_Ico]

theorem nCut_chiC (y : GL (Fin m) ℝ) : nCut (chiC m) y = (cubeR m).indicator 1 y := by
  by_cases hy : y ∈ cubeR m
  · rw [Set.indicator_of_mem hy, nCut, chiC, Set.indicator_of_mem (by
      simp only [cubeO, Set.mem_pi, Set.mem_univ, true_implies]
      exact hy)]
    rfl
  · rw [Set.indicator_of_notMem hy, nCut, chiC, Set.indicator_of_notMem (by
      simp only [cubeO, Set.mem_pi, Set.mem_univ, true_implies]
      exact hy)]

theorem setIntegral_cubeR {F : GL (Fin m) ℝ → ℂ} (s : ℂ)
    (hF : ∀ u g : GL (Fin m) ℝ, UnipU u → F (u * g) = F g)
    (hint : IntegrableOn (fun g : GL (Fin m) ℝ => F g *
      Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|))
      (cubeR m) (haarR m)) :
    ∫ g in cubeR m, F g * Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ).det|) ∂haarR m = ((iwC (haarB m) : ℝ) : ℂ) * iwInt m F s := by
  rw [← integral_indicator measurableSet_cubeR]
  have e : (cubeR m).indicator (fun g : GL (Fin m) ℝ => F g *
      Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|)) =
      fun g => nCut (chiC m) g * (F g *
        Complex.exp (s * Real.log |((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|)) := by
    funext g
    rw [nCut_chiC]
    by_cases hg : g ∈ cubeR m <;> simp [hg]
  rw [e]
  refine integral_cutoff_nCut_iwInt s hF integral_chiC ?_
  rw [← e]
  exact (integrable_indicator_iff measurableSet_cubeR).mpr hint

theorem setIntegral_boxA {Φ : AdelicGL m → ℂ} (s : ℂ)
    (hΦ : ∀ (u y : GL (Fin m) ℝ) κ, UnipU u → Φ (u * y, κ) = Φ (y, κ))
    (hint : IntegrableOn (fun x : AdelicGL m => Φ x *
      Complex.exp (s * Real.log |((x.1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|))
      (boxA m) (haarA m)) :
    ∫ x in boxA m, Φ x * Complex.exp (s * Real.log |((x.1 : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ).det|) ∂haarA m =
      ∫ κ in (Kf m : Set (GL (Fin m) FiniteAdeles)),
        ((iwC (haarB m) : ℝ) : ℂ) * iwInt m (fun y => Φ (y, κ)) s ∂haarF m := by
  have : IsFiniteMeasure ((haarF m).restrict (Kf m : Set (GL (Fin m) FiniteAdeles))) :=
    isFiniteMeasure_restrict.mpr (by rw [haarF_Kf]; exact ENNReal.one_ne_top)
  have hint' : Integrable (fun x : AdelicGL m => Φ x *
      Complex.exp (s * Real.log |((x.1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det|))
      (((haarR m).restrict (cubeR m)).prod
        ((haarF m).restrict (Kf m : Set (GL (Fin m) FiniteAdeles)))) := by
    rw [Measure.prod_restrict]
    exact hint
  rw [boxA, haarA, ← Measure.prod_restrict, integral_prod_symm _ hint']
  refine integral_congr_ae ?_
  filter_upwards [hint'.prod_left_ae] with κ hκ
  exact setIntegral_cubeR s (fun u g hu => hΦ u g κ hu) hκ

theorem rhoB_add (x L : Fin m → ℝ) : rhoB (x + L) = rhoB x + rhoB L := by
  simp only [rhoB, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem expDiag_add (a b : Fin m → ℝ) : expDiag a * expDiag b = expDiag (a + b) := by
  ext i j
  simp only [expDiag, Units.val_mul, IsUnit.unit_spec, diagonal_mul_diagonal, Pi.add_apply,
    ← Real.exp_add]

theorem iwInt_shift (F : GL (Fin m) ℝ → ℂ) (L : Fin m → ℝ) (s : ℂ) :
    iwInt m (fun g => F (expDiag L * g)) s =
      Complex.exp (-(s * ((∑ i, L i : ℝ) : ℂ)) + (rhoB L : ℂ)) * iwInt m F s := by
  unfold iwInt
  have hmp : MeasurePreserving (Prod.map (fun x : Fin m → ℝ => x + L) (id : Ksub m → Ksub m))
      (iwMeas m) (iwMeas m) :=
    (measurePreserving_add_right volume L).prod (MeasurePreserving.id (haarK m))
  have hemb : MeasurableEmbedding
      (Prod.map (fun x : Fin m → ℝ => x + L) (id : Ksub m → Ksub m)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.addRight L)
      (MeasurableEquiv.refl (Ksub m))).measurableEmbedding
  conv_rhs => rw [← hmp.integral_comp hemb]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.map, id, iwPt, ← mul_assoc, expDiag_add, add_comm L p.1]
  rw [mul_comm (Complex.exp _) (F _), mul_assoc, ← Complex.exp_add]
  congr 2
  rw [rhoB_add]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  push_cast
  ring

end boxInt

section fundTsum

open MeasureTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E]

theorem integrableOn_domD {F : AdelicGL m → E} (hQ : ∀ n ∈ unipSub ℚ m, ∀ x, F (n • x) = F x)
    (hint : IntegrableOn F (fundH (unipSub ℚ m)) (haarA m)) : IntegrableOn F (domD m) (haarA m) :=
  ((isFundamentalDomain_fundH _ _).integrableOn_iff (isFundamentalDomain_domD _)
    fun n x => hQ n n.2 x).mp hint

theorem integrableOn_boxA {F : AdelicGL m → E} (hint : IntegrableOn F (domD m) (haarA m))
    (t : PosQ m) : IntegrableOn (fun x => F (dP t • x)) (boxA m) (haarA m) := by
  have h1 : IntegrableOn F (dP t • boxA m) (haarA m) :=
    hint.mono_set (Set.subset_iUnion (fun t : PosQ m => dP t • boxA m) t)
  exact ((measurePreserving_smul (dP t) (haarA m)).integrableOn_image
    (measurableEmbedding_const_smul (dP t))).mp h1

theorem integral_fundH_tsum [NormedSpace ℝ E] {F : AdelicGL m → E} (hQ : ∀ n ∈ unipSub ℚ m, ∀ x, F (n • x) = F x)
    (hint : IntegrableOn F (fundH (unipSub ℚ m)) (haarA m)) :
    ∫ x in fundH (unipSub ℚ m), F x ∂haarA m =
      ∑' t : PosQ m, ∫ x in boxA m, F (dP t • x) ∂haarA m := by
  rw [setIntegral_fundH_domD hQ, setIntegral_domD (integrableOn_domD hQ hint)]

theorem summable_boxA [NormedSpace ℝ E] {F : AdelicGL m → E}
    (hint : IntegrableOn F (domD m) (haarA m)) :
    Summable fun t : PosQ m => ‖∫ x in boxA m, F (dP t • x) ∂haarA m‖ := by
  have h := hasSum_integral_iUnion (fun t => measurableSet_boxA.const_smul (dP t))
    pairwise_disjoint_domD hint.norm
  refine h.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun t => ?_
  rw [← setIntegral_smul (haarA m) _ _ F]
  exact norm_integral_le_integral_norm _

end fundTsum

end Selberg.Automorphic.JPSS
