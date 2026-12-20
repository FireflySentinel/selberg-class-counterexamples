module

public import SelbergOrthogonality.Automorphic.Measure.Adelic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Matrix ENNReal
open scoped NNReal

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

instance locallyCompactSpace_GLf : LocallyCompactSpace (GL (Fin n) FiniteAdeles) :=
  isCompact_Kf.locallyCompactSpace_of_mem_nhds_of_group (isOpen_Kf.mem_nhds (Kf n).one_mem)

instance regular_haarF : (haarF n).Regular := by
  unfold haarF; infer_instance

def modF (g : GL (Fin n) FiniteAdeles) : ℝ≥0∞ :=
  haarF n ((· * g) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles)))

theorem map_mul_right_haarF (g : GL (Fin n) FiniteAdeles) :
    (haarF n).map (· * g) = modF g • haarF n := by
  have : ((haarF n).map (· * g)).Regular := Regular.map (Homeomorph.mulRight g)
  have h := isMulLeftInvariant_eq_smul_of_regular ((haarF n).map (· * g)) (haarF n)
  have hK : MeasurableSet (Kf n : Set (GL (Fin n) FiniteAdeles)) := isOpen_Kf.measurableSet
  have hc : ((haarScalarFactor ((haarF n).map (· * g)) (haarF n) : ℝ≥0) : ℝ≥0∞) = modF g := by
    have e := congrArg (fun μ : Measure (GL (Fin n) FiniteAdeles) => μ (Kf n)) h
    simp only [Measure.map_apply (measurable_mul_const g) hK, Measure.smul_apply, haarF_Kf] at e
    rw [modF, e]
    simp
  rw [h, ← hc]
  ext s _
  simp

theorem modF_mul (g h : GL (Fin n) FiniteAdeles) : modF (g * h) = modF g * modF h := by
  have hS : MeasurableSet ((· * h) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles))) :=
    measurable_mul_const h isOpen_Kf.measurableSet
  have e := congrArg (fun μ : Measure (GL (Fin n) FiniteAdeles) =>
    μ ((· * h) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles)))) (map_mul_right_haarF g)
  simp only [Measure.map_apply (measurable_mul_const g) hS, Measure.smul_apply, smul_eq_mul] at e
  have hpre : (· * (g * h)) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles)) =
      (· * g) ⁻¹' ((· * h) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles))) := by
    ext x
    simp [mul_assoc]
  rw [modF, hpre, e]
  rfl

theorem modF_one : modF (1 : GL (Fin n) FiniteAdeles) = 1 := by
  simp [modF, haarF_Kf]

theorem modF_of_mem {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) : modF k = 1 := by
  have e : (· * k) ⁻¹' (Kf n : Set (GL (Fin n) FiniteAdeles)) = Kf n := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe]
    exact ⟨fun h => by simpa using (Kf n).mul_mem h ((Kf n).inv_mem hk),
      fun h => (Kf n).mul_mem h hk⟩
  rw [modF, e, haarF_Kf]

theorem modF_of_central {z : GL (Fin n) FiniteAdeles} (hz : ∀ x, z * x = x * z) : modF z = 1 := by
  have hK : MeasurableSet (Kf n : Set (GL (Fin n) FiniteAdeles)) := isOpen_Kf.measurableSet
  have e : (fun x => x * z) = fun x => z * x := funext fun x => (hz x).symm
  rw [modF, ← Measure.map_apply (measurable_mul_const z) hK, e, map_mul_left_eq_self, haarF_Kf]

theorem modF_mul_inv (g : GL (Fin n) FiniteAdeles) : modF g * modF g⁻¹ = 1 := by
  rw [← modF_mul, mul_inv_cancel, modF_one]

theorem modF_conj (x g : GL (Fin n) FiniteAdeles) : modF (x * g * x⁻¹) = modF g := by
  rw [modF_mul, modF_mul, mul_comm (modF x), mul_assoc, modF_mul_inv, mul_one]

def modQ : GL (Fin n) ℚ →* ℝ≥0∞ where
  toFun γ := modF (ratGL n γ)
  map_one' := by rw [map_one, modF_one]
  map_mul' a b := by rw [map_mul, modF_mul]

theorem modQ_conj (x g : GL (Fin n) ℚ) : modQ (x * g * x⁻¹) = modQ g := by
  show modF (ratGL n (x * g * x⁻¹)) = modF (ratGL n g)
  rw [map_mul, map_mul, map_inv, modF_conj]

theorem modQ_intGL (ε : GL (Fin n) ℤ) : modQ (intGL n ε) = 1 :=
  modF_of_mem (ratGL_intGL_mem_Kf ε)

def diagU : (Fin n → ℚˣ) →* GL (Fin n) ℚ :=
  (Units.map (diagonalRingHom (Fin n) ℚ).toMonoidHom).comp (MulEquiv.piUnits.symm.toMonoidHom)

theorem val_diagU (v : Fin n → ℚˣ) :
    ((diagU v : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = diagonal fun i => (v i : ℚ) := rfl

def permU (σ : Equiv.Perm (Fin n)) : GL (Fin n) ℚ where
  val := σ.permMatrix ℚ
  inv := (σ⁻¹).permMatrix ℚ
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permU_conj_diagU (σ : Equiv.Perm (Fin n)) (v : Fin n → ℚˣ) :
    permU σ * diagU v * (permU σ)⁻¹ = diagU (v ∘ σ) := by
  ext1
  rw [Units.val_mul, Units.val_mul, val_diagU, val_diagU]
  show σ.toPEquiv.toMatrix * _ * (σ⁻¹).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix]
  have e : (σ⁻¹ : Equiv.Perm (Fin n)).symm = σ := by rw [Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [e, Function.comp_id, Function.id_comp]
  exact submatrix_diagonal_equiv _ σ

theorem modQ_diagU_single_eq (x : ℚˣ) (i j : Fin n) :
    modQ (diagU (Pi.mulSingle i x)) = modQ (diagU (Pi.mulSingle j x)) := by
  rw [← modQ_conj (permU (Equiv.swap i j)), permU_conj_diagU]
  congr 2
  funext k
  simp only [Function.comp_apply]
  by_cases hkj : k = j
  · rw [hkj, Equiv.swap_apply_right, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left, Pi.mulSingle_eq_of_ne (fun h => hkj (hki.trans h.symm)),
        Pi.mulSingle_eq_of_ne (fun h => hkj (hki.symm ▸ h))]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Pi.mulSingle_eq_of_ne hki,
        Pi.mulSingle_eq_of_ne hkj]

theorem modQ_diagU_eq_prod (w : Fin n → ℚˣ) :
    modQ (diagU w) = ∏ j, modQ (diagU (Pi.mulSingle j (w j))) := by
  have := map_prod (modQ.comp diagU) (fun j => Pi.mulSingle j (w j)) Finset.univ
  rw [Finset.univ_prod_mulSingle] at this
  simpa using this

theorem pow_eq_one_ennreal {a : ℝ≥0∞} {m : ℕ} (hm : m ≠ 0) (h : a ^ m = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with ha | ha | ha
  · exact absurd h (pow_lt_one₀ (zero_le) ha hm).ne
  · exact ha
  · exact absurd h (one_lt_pow₀ ha hm).ne'

theorem modQ_diagU_single (x : ℚˣ) (i : Fin n) : modQ (diagU (Pi.mulSingle i x)) = 1 := by
  have hn : n ≠ 0 := (Fin.pos i).ne'
  refine pow_eq_one_ennreal hn ?_
  have hc : modQ (diagU (fun _ : Fin n => x)) = 1 := by
    refine modF_of_central fun y => ?_
    ext1
    have e : ((ratGL n (diagU fun _ : Fin n => x) : GL (Fin n) FiniteAdeles) :
        Matrix (Fin n) (Fin n) FiniteAdeles) = algebraMap ℚ FiniteAdeles (x : ℚ) • 1 := by
      ext a b
      rw [ratGL_apply, val_diagU, Matrix.smul_apply, one_apply, diagonal_apply]
      split_ifs <;> simp
    rw [Units.val_mul, Units.val_mul, e, smul_one_mul, mul_smul_one]
  calc modQ (diagU (Pi.mulSingle i x)) ^ n = ∏ j : Fin n, modQ (diagU (Pi.mulSingle j x)) := by
        rw [Finset.prod_congr rfl fun j _ => modQ_diagU_single_eq x j i, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
    _ = modQ (diagU fun _ : Fin n => x) := (modQ_diagU_eq_prod _).symm
    _ = 1 := hc

theorem modQ_diagU (v : Fin n → ℚˣ) : modQ (diagU v) = 1 := by
  rw [modQ_diagU_eq_prod]
  exact Finset.prod_eq_one fun i _ => modQ_diagU_single (v i) i

def transvecZ (i j : Fin n) (hij : i ≠ j) : GL (Fin n) ℤ where
  val := transvection i j 1
  inv := transvection i j (-1)
  val_inv := by rw [transvection_mul_transvection_same (h := hij), add_neg_cancel, transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same (h := hij), neg_add_cancel, transvection_zero]

theorem intGL_transvecZ {i j : Fin n} (hij : i ≠ j) :
    ((intGL n (transvecZ i j hij) : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = transvection i j 1 := by
  ext a b
  show ((transvection i j (1 : ℤ) a b : ℤ) : ℚ) = transvection i j (1 : ℚ) a b
  simp only [transvection, Matrix.add_apply, one_apply, single_apply]
  push_cast
  rfl

theorem conj_transvection {i j : Fin n} (hij : i ≠ j) {c : ℚ} (hc : c ≠ 0) :
    diagonal (fun k => (((Pi.mulSingle i (Units.mk0 c hc) : Fin n → ℚˣ) k : ℚˣ) : ℚ)) *
      transvection i j 1 *
      diagonal (fun k => ((((Pi.mulSingle i (Units.mk0 c hc) : Fin n → ℚˣ) k)⁻¹ : ℚˣ) : ℚ)) =
      transvection i j c := by
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [transvection, Matrix.add_apply, one_apply, single_apply, Pi.mulSingle_apply]
  by_cases hab : a = b
  · subst hab
    have h1 : ¬ (i = a ∧ j = a) := fun h => hij (h.1.trans h.2.symm)
    by_cases hai : a = i
    · subst hai
      simp [hc, Ne.symm hij]
    · simp [hai, h1]
  · by_cases h2 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hab, Ne.symm hij]
    · by_cases hai : a = i
      · subst hai
        have hjb : j ≠ b := fun h => h2 ⟨rfl, h⟩
        simp [hab, hjb, Ne.symm hab]
      · simp [hab, h2, hai]

theorem modQ_transvection {i j : Fin n} (hij : i ≠ j) (c : ℚ) {u : GL (Fin n) ℚ}
    (hu : (u : Matrix (Fin n) (Fin n) ℚ) = transvection i j c) : modQ u = 1 := by
  by_cases hc : c = 0
  · have : u = 1 := Units.ext (by rw [hu, hc, transvection_zero, Units.val_one])
    rw [this, map_one]
  · set v : Fin n → ℚˣ := Pi.mulSingle i (Units.mk0 c hc)
    have e : u = diagU v * intGL n (transvecZ i j hij) * (diagU v)⁻¹ := by
      ext1
      rw [hu, Units.val_mul, Units.val_mul, ← map_inv, val_diagU, val_diagU, intGL_transvecZ]
      exact (conj_transvection hij hc).symm
    rw [e, modQ_conj, modQ_intGL]

theorem modQ_eq_one (γ : GL (Fin n) ℚ) : modQ γ = 1 := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℚ, M.det ≠ 0 → ∀ u : GL (Fin n) ℚ,
      (u : Matrix (Fin n) (Fin n) ℚ) = M → modQ u = 1 := by
    intro M hM
    refine diagonal_transvection_induction (fun A => ∀ u : GL (Fin n) ℚ,
      (u : Matrix (Fin n) (Fin n) ℚ) = A → modQ u = 1) M ?_ ?_ ?_
    · intro D hD u hu
      have hD0 : ∀ i, D i ≠ 0 := by
        intro i h0
        rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h0] at hD
        exact hM hD.symm
      have : u = diagU fun i => Units.mk0 (D i) (hD0 i) := Units.ext (by rw [hu, val_diagU]; rfl)
      rw [this, modQ_diagU]
    · intro t u hu
      exact modQ_transvection t.hij t.c hu
    · intro A B hA hB u hu
      have hdet : A.det * B.det ≠ 0 := by
        rw [← det_mul, ← hu]
        exact (Matrix.isUnits_det_units u).ne_zero
      have uA : IsUnit A := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet))
      have uB : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet))
      have : u = uA.unit * uB.unit := Units.ext (by rw [hu, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec])
      rw [this, map_mul, hA _ uA.unit_spec, hB _ uB.unit_spec, mul_one]
  exact key _ (Matrix.isUnits_det_units γ).ne_zero γ rfl

theorem modF_eq_one (g : GL (Fin n) FiniteAdeles) : modF g = 1 := by
  obtain ⟨γ, k, hk, rfl⟩ := strong_approximation g
  rw [modF_mul, modF_of_mem hk, mul_one]
  exact modQ_eq_one γ

instance isMulRightInvariant_haarF : IsMulRightInvariant (haarF n) :=
  ⟨fun g => by rw [map_mul_right_haarF, modF_eq_one, one_smul]⟩

instance isMulRightInvariant_haarA : IsMulRightInvariant (haarA n) := by
  unfold haarA; infer_instance

end Selberg.Automorphic.Measure
