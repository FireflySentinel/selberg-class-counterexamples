module

public import SelbergOrthogonality.Automorphic.Cusp.Intertwine

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace Selberg.Automorphic.Cusp

open Selberg

section Torus

variable {ι : Type*} [Fintype ι]

def torusHom (B : Matrix ι ι ℤ) : UnitAddTorus ι →+ UnitAddTorus ι where
  toFun t i := ∑ j, B i j • t j
  map_zero' := by funext i; simp
  map_add' s t := by funext i; simp [smul_add, Finset.sum_add_distrib]

theorem continuous_torusHom (B : Matrix ι ι ℤ) : Continuous (torusHom B) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    (continuous_zsmul _).comp (continuous_apply j)

omit [Fintype ι] in
theorem coe_finsum (s : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : UnitAddCircle) = ∑ j ∈ s, (f j : UnitAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, AddCircle.coe_add, ih]

theorem torusHom_coe (B : Matrix ι ι ℤ) (x : ι → ℝ) :
    torusHom B (fun i => (x i : UnitAddCircle)) =
      fun i => ((((B.map (Int.cast : ℤ → ℝ)).mulVec x) i : ℝ) : UnitAddCircle) := by
  funext i
  simp only [torusHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Matrix.map_apply]
  rw [coe_finsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem torusHom_surjective (B : Matrix ι ι ℤ)
    (hB : Function.Surjective fun x : ι → ℝ => (B.map (Int.cast : ℤ → ℝ)).mulVec x) :
    Function.Surjective (torusHom B) := by
  intro s
  obtain ⟨x, hx⟩ := hB (liftT s)
  refine ⟨fun i => (x i : UnitAddCircle), ?_⟩
  rw [torusHom_coe]
  funext i
  simp only at hx
  rw [hx]
  exact coe_liftC (s i)

theorem ZPeriodic.torusAvg_comp_int {G : (ι → ℝ) → ℂ} (hG : ZPeriodic G) (hGm : Measurable G)
    (B : Matrix ι ι ℤ)
    (hB : Function.Surjective fun x : ι → ℝ => (B.map (Int.cast : ℤ → ℝ)).mulVec x) :
    torusAvg (fun x => G ((B.map (Int.cast : ℤ → ℝ)).mulVec x)) = torusAvg G := by
  unfold torusAvg
  have key : ∀ t : UnitAddTorus ι,
      G ((B.map (Int.cast : ℤ → ℝ)).mulVec (liftT t)) = G (liftT (torusHom B t)) := by
    intro t
    apply hG.eq_of_coe
    intro i
    have ht : t = fun i => ((liftT t i : ℝ) : UnitAddCircle) := by
      funext i; exact (coe_liftC (t i)).symm
    have := congrFun (torusHom_coe B (liftT t)) i
    rw [← ht] at this
    rw [← this]
    simp only [liftT]
    rw [coe_liftC]
  simp_rw [key]
  have hmp := AddMonoidHom.measurePreserving (μ := (volume : Measure (UnitAddTorus ι)))
    (ν := (volume : Measure (UnitAddTorus ι))) (continuous_torusHom B)
    (torusHom_surjective B hB) rfl
  have h := integral_map (μ := volume) hmp.measurable.aemeasurable
    (f := fun s => G (liftT s)) (by
      rw [hmp.map_eq]; exact (hGm.comp measurable_liftT).aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

end Torus

theorem exists_common_den {κ : Type*} [Fintype κ] (q : κ → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ z : ℤ, (N : ℚ) * q k = z := by
  classical
  refine ⟨∏ k, (q k).den, Finset.prod_pos fun k _ => (q k).den_pos, fun k =>
    ⟨(∏ j ∈ univ.erase k, ((q j).den : ℤ)) * (q k).num, ?_⟩⟩
  rw [← Finset.mul_prod_erase univ (fun k => (q k).den) (mem_univ k)]
  push_cast
  rw [← Rat.den_mul_eq_num]
  ring

variable {n : ℕ}

section Blk

variable {R : Type*} [CommRing R]

def BlkUp (a : ℕ) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, a ≤ (i : ℕ) → (j : ℕ) < a → M i j = 0

theorem nilp_conj {a : ℕ} {P' P : Matrix (Fin n) (Fin n) R} (hP' : BlkUp a P') (hP : BlkUp a P)
    (x : Idx n → R) :
    P' * nilp a x * P = nilp a (fun e => (P' * nilp a x * P) e.1 e.2) := by
  ext i j
  by_cases h : InBlk a i j
  · simp only [nilp, h, ↓reduceIte]
  · have e0 : nilp a (fun e => (P' * nilp a x * P) e.1 e.2) i j = 0 := by
      simp only [nilp, h, ↓reduceIte]
    rw [e0, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkl : InBlk a k l
    · unfold InBlk at h hkl
      by_cases hi : a ≤ (i : ℕ)
      · rw [hP' i k hi hkl.1]; ring
      · have hj : (j : ℕ) < a := by omega
        rw [hP l j hkl.2 hj]; ring
    · simp only [nilp, hkl, ↓reduceIte]; ring

theorem nilp_eq_iff {a : ℕ} {x y : Idx n → R} :
    nilp a x = nilp a y ↔ ∀ e : Idx n, InBlk a e.1 e.2 → x e = y e := by
  constructor
  · intro h e he
    have := congrFun (congrFun h e.1) e.2
    simpa [nilp, he] using this
  · intro h
    ext i j
    simp only [nilp]
    split_ifs with hij
    · exact h (i, j) hij
    · rfl

end Blk

def ParQ (a : ℕ) (γ : GL (Fin n) ℚ) : Prop :=
  BlkUp a (γ : Matrix (Fin n) (Fin n) ℚ) ∧ BlkUp a ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)

abbrev gR (γ : GL (Fin n) ℚ) : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ

theorem gR_apply (γ : GL (Fin n) ℚ) (i j : Fin n) :
    (gR γ : Matrix (Fin n) (Fin n) ℝ) i j = ((γ : Matrix (Fin n) (Fin n) ℚ) i j : ℝ) := rfl

theorem gR_inv_apply (γ : GL (Fin n) ℚ) (i j : Fin n) :
    (((gR γ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      (((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) i j : ℝ) := by
  rw [gR, ← map_inv]; rfl

theorem ParQ.real {a : ℕ} {γ : GL (Fin n) ℚ} (h : ParQ a γ) :
    BlkUp a (gR γ : Matrix (Fin n) (Fin n) ℝ) ∧
      BlkUp a (((gR γ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun i j hi hj => by rw [gR_apply, h.1 i j hi hj]; simp,
    fun i j hi hj => by rw [gR_inv_apply, h.2 i j hi hj]; simp⟩

def Bmat (a : ℕ) (z : Idx n × Idx n → ℤ) : Matrix (Idx n) (Idx n) ℤ :=
  fun e e' => if InBlk a e.1 e.2 then (if InBlk a e'.1 e'.2 then z (e, e') else 0)
    else (if e = e' then 1 else 0)

abbrev BR (a : ℕ) (z : Idx n × Idx n → ℤ) : Matrix (Idx n) (Idx n) ℝ :=
  (Bmat a z).map (Int.cast : ℤ → ℝ)

theorem BR_mulVec_of_not {a : ℕ} (z : Idx n × Idx n → ℤ) (x : Idx n → ℝ) {e : Idx n}
    (he : ¬ InBlk a e.1 e.2) : (BR a z).mulVec x e = x e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Bmat, he, ↓reduceIte]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem conj_nilp {a : ℕ} {γ : GL (Fin n) ℚ} (hγ : ParQ a γ) {N : ℕ} {z : Idx n × Idx n → ℤ}
    (hz : ∀ e e' : Idx n, (N : ℚ) * (((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) e.1 e'.1 *
      (γ : Matrix (Fin n) (Fin n) ℚ) e'.2 e.2) = z (e, e')) (L : ℕ) (x : Idx n → ℝ) :
    (((gR γ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * nilp a (scl (L * N) x) *
        (gR γ : Matrix (Fin n) (Fin n) ℝ) = nilp a (scl L ((BR a z).mulVec x)) := by
  rw [nilp_conj hγ.real.2 hγ.real.1, nilp_eq_iff]
  intro e he
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    scl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : InBlk a k l
  · have h := congrArg (fun q : ℚ => (q : ℝ)) (hz e (k, l))
    simp only at h
    push_cast at h
    simp only [nilp, hkl, ↓reduceIte, Bmat, he, Matrix.map_apply, gR_apply, gR_inv_apply, ← h]
    simp only [scl]
    push_cast
    ring
  · simp [nilp, hkl, Bmat, he]

theorem conj_unip {a : ℕ} {γ : GL (Fin n) ℚ} (hγ : ParQ a γ) {N : ℕ} {z : Idx n × Idx n → ℤ}
    (hz : ∀ e e' : Idx n, (N : ℚ) * (((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) e.1 e'.1 *
      (γ : Matrix (Fin n) (Fin n) ℚ) e'.2 e.2) = z (e, e')) (L : ℕ) (x : Idx n → ℝ) :
    (gR γ)⁻¹ * unip a (scl (L * N) x) * gR γ = unip a (scl L ((BR a z).mulVec x)) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, unip_coe, unip_coe, unipMat, unipMat, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    conj_nilp hγ hz]

theorem BR_surjective {a : ℕ} {γ : GL (Fin n) ℚ} (hγ : ParQ a γ) {N : ℕ} (hN : 0 < N)
    {z : Idx n × Idx n → ℤ}
    (hz : ∀ e e' : Idx n, (N : ℚ) * (((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) e.1 e'.1 *
      (γ : Matrix (Fin n) (Fin n) ℚ) e'.2 e.2) = z (e, e')) :
    Function.Surjective fun x : Idx n → ℝ => (BR a z).mulVec x := by
  intro y
  set C : Matrix (Fin n) (Fin n) ℝ := (gR γ : Matrix (Fin n) (Fin n) ℝ) * nilp a y *
    (((gR γ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  set x : Idx n → ℝ := fun e => if InBlk a e.1 e.2 then C e.1 e.2 / N else y e
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : (((gR γ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (gR γ : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hC : C = nilp a (fun e => C e.1 e.2) := nilp_conj hγ.real.1 hγ.real.2 y
  have h1 : nilp a (scl (1 * N) x) = C := by
    rw [hC, nilp_eq_iff]
    intro e he
    simp only [scl, x, he, ↓reduceIte]
    push_cast
    field_simp
  refine ⟨x, funext fun e => ?_⟩
  by_cases he : InBlk a e.1 e.2
  · have h2 := conj_unip hγ hz 1 x
    have h3 : nilp a (scl 1 ((BR a z).mulVec x)) = nilp a y := by
      rw [← conj_nilp hγ hz 1 x, h1]
      simp only [C, ← mul_assoc, e1, Matrix.one_mul]
      rw [mul_assoc, e1, Matrix.mul_one]
    have := nilp_eq_iff.mp h3 e he
    simpa [scl] using this
  · show (BR a z).mulVec x e = y e
    rw [BR_mulVec_of_not z x he]
    simp [x, he]

theorem ct_unip_real {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (y : Idx n → ℝ) (g : AdelicGL n) :
    ct a φ (unip a y * g.1, g.2) = ct a φ g := by
  obtain ⟨L, hL, hP⟩ := hφ.per g.2
  rw [ct_eq (g := (unip a y * g.1, g.2)) (hφ.cont g.2) hL hP, ct_eq (hφ.cont g.2) hL hP]
  unfold ctAux
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : fiber a φ L (unip a y * g.1, g.2) =
      fun x => fiber a φ L g (x + fun e => y e / L) := by
    funext x
    simp only [fiber]
    rw [← mul_assoc, unip_mul]
    congr 3
    congr 1
    funext e
    simp only [scl, Pi.add_apply]
    field_simp
  rw [e]
  exact (fiber_periodic hP).torusAvg_add _

theorem ct_congr {a : ℕ} {φ : Fn n} (hφ : Nice a φ) (x : GL (Fin n) ℝ) {h h' : GL (Fin n) FiniteAdeles}
    (hh : ∀ y, φ (y, h) = φ (y, h')) : ct a φ (x, h) = ct a φ (x, h') := by
  obtain ⟨L, hL, hP⟩ := hφ.per h
  have hP' : Per a φ h' L := fun k y => by rw [← hh, ← hh]; exact hP k y
  rw [ct_eq (g := (x, h)) (hφ.cont h) hL hP, ct_eq (g := (x, h')) (hφ.cont h') hL hP']
  unfold ctAux
  congr 1
  funext y
  exact hh _

end Selberg.Automorphic.Cusp
