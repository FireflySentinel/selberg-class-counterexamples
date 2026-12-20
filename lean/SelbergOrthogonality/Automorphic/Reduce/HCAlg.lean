module

public import SelbergOrthogonality.Automorphic.Reduce.HCCore

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Reduce

open Selberg.Automorphic.Cusp Selberg

variable {n : ℕ}

def smoothSub (n : ℕ) : Submodule ℂ (Fn n) where
  carrier := {f | RealSmooth f}
  add_mem' := fun hf hg => RealSmooth.add hf hg
  zero_mem' := realSmooth_zero
  smul_mem' := fun c _ hf => RealSmooth.smul hf c

def dL (X : Matrix (Fin n) (Fin n) ℝ) : Module.End ℂ (smoothSub n) where
  toFun f := ⟨lieDeriv X f, RealSmooth.lieDerivSmooth f.2 X⟩
  map_add' f g := Subtype.ext (lieDeriv_add (RealSmooth.lieSmooth f.2) (RealSmooth.lieSmooth g.2))
  map_smul' c f := Subtype.ext (lieDeriv_smul X c f)

theorem dL_apply (X : Matrix (Fin n) (Fin n) ℝ) (f : smoothSub n) :
    ((dL X f : smoothSub n) : Fn n) = lieDeriv X f := rfl

theorem dL_bracket (X Y : Matrix (Fin n) (Fin n) ℝ) :
    dL Y * dL X - dL X * dL Y = dL (Y * X - X * Y) :=
  LinearMap.ext fun f => Subtype.ext (lieDeriv_bracket f.2 X Y)

theorem dL_zero : dL (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  LinearMap.ext fun f => Subtype.ext (lieDeriv_zeroX (f : Fn n))

theorem dL_sub (X Y : Matrix (Fin n) (Fin n) ℝ) : dL (X - Y) = dL X - dL Y :=
  LinearMap.ext fun f => Subtype.ext (lieDeriv_subX f.2 X Y)

theorem dL_ite (c : Prop) [Decidable c] (X : Matrix (Fin n) (Fin n) ℝ) :
    dL (if c then X else 0) = if c then dL X else 0 := by
  split_ifs
  · rfl
  · exact dL_zero

abbrev E (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ := single a b (1 : ℝ)

theorem E_mul_E (p q a b : Fin n) : E p q * E a b = if q = a then E p b else 0 := by
  split_ifs with h
  · subst h
    rw [E, E, E, single_mul_single_same, mul_one]
  · simp [E, h]

theorem dL_comm_E (p q a b : Fin n) :
    dL (E p q) * dL (E a b) = dL (E a b) * dL (E p q) +
      ((if q = a then dL (E p b) else 0) - (if b = p then dL (E a q) else 0)) := by
  have h := dL_bracket (E a b) (E p q)
  rw [dL_sub, E_mul_E, E_mul_E, dL_ite, dL_ite] at h
  rw [← h]
  abel

def C2 : Module.End ℂ (smoothSub n) := ∑ a : Fin n, ∑ b : Fin n, dL (E a b) * dL (E b a)

def CK : Module.End ℂ (smoothSub n) := ∑ a : Fin n, ∑ b : Fin n, dL (skw a b) * dL (skw a b)

def C1 : Module.End ℂ (smoothSub n) := dL 1

theorem C2_apply (f : smoothSub n) : ((C2 f : smoothSub n) : Fn n) = casimir 2 (f : Fn n) := by
  rw [casimir_two, C2, LinearMap.sum_apply, Submodule.coe_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  rfl

theorem CK_apply (f : smoothSub n) : ((CK f : smoothSub n) : Fn n) = kcas (f : Fn n) := by
  rw [kcas, CK, LinearMap.sum_apply, Submodule.coe_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  rfl

theorem casimir_one (φ : Fn n) : casimir 1 φ = ∑ a : Fin n, lieDeriv (E a a) φ := by
  unfold casimir
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  simp [List.ofFn_succ, Equiv.funUnique, finRotate]

theorem C1_apply (f : smoothSub n) : ((C1 f : smoothSub n) : Fn n) = casimir 1 (f : Fn n) := by
  rw [casimir_one, C1, dL_apply, ← RealSmooth.lieDeriv_sumX f.2]
  congr 1
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp [E]
    · simp [E, h, Matrix.one_apply_ne h]
  · intro a _ ha
    simp [E, ha]
  · simp

theorem C1_comm_dL (X : Matrix (Fin n) (Fin n) ℝ) : Commute (C1 (n := n)) (dL X) :=
  LinearMap.ext fun f => Subtype.ext (by
    have h := lieDeriv_bracket f.2 X 1
    rw [Matrix.mul_one, Matrix.one_mul, sub_self, lieDeriv_zeroX, sub_eq_zero] at h
    exact h)

theorem emul_sub (a b c : Module.End ℂ (smoothSub n)) : a * (b - c) = a * b - a * c := mul_sub a b c

theorem esub_mul (a b c : Module.End ℂ (smoothSub n)) : (a - b) * c = a * c - b * c := sub_mul a b c

theorem esum_sub {κ : Type*} (s : Finset κ) (f g : κ → Module.End ℂ (smoothSub n)) :
    ∑ i ∈ s, (f i - g i) = ∑ i ∈ s, f i - ∑ i ∈ s, g i := Finset.sum_sub_distrib f g

theorem dL_E_comm_C2 (p q : Fin n) : Commute (dL (E p q)) (C2 (n := n)) := by
  have key : ∀ a b : Fin n, dL (E p q) * (dL (E a b) * dL (E b a)) =
      dL (E a b) * dL (E b a) * dL (E p q) +
        ((if q = b then dL (E a b) * dL (E p a) else 0) -
          (if a = p then dL (E a b) * dL (E b q) else 0) +
        ((if q = a then dL (E p b) * dL (E b a) else 0) -
          (if b = p then dL (E a q) * dL (E b a) else 0))) := by
    intro a b
    rw [← mul_assoc, dL_comm_E p q a b, add_mul, mul_assoc, dL_comm_E p q b a, mul_add, ← mul_assoc]
    simp only [emul_sub, esub_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    abel
  have h1 : ∑ a : Fin n, ∑ b : Fin n, (if q = b then dL (E a b) * dL (E p a) else 0) =
      ∑ a : Fin n, dL (E a q) * dL (E p a) := by
    simp
  have h2 : ∑ a : Fin n, ∑ b : Fin n, (if a = p then dL (E a b) * dL (E b q) else 0) =
      ∑ b : Fin n, dL (E p b) * dL (E b q) := by
    rw [Finset.sum_comm]
    simp
  have h3 : ∑ a : Fin n, ∑ b : Fin n, (if q = a then dL (E p b) * dL (E b a) else 0) =
      ∑ b : Fin n, dL (E p b) * dL (E b q) := by
    rw [Finset.sum_comm]
    simp
  have h4 : ∑ a : Fin n, ∑ b : Fin n, (if b = p then dL (E a q) * dL (E b a) else 0) =
      ∑ a : Fin n, dL (E a q) * dL (E p a) := by
    simp
  unfold Commute SemiconjBy
  rw [C2, Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, key, Finset.sum_add_distrib, esum_sub,
    h1, h2, h3, h4]
  abel

theorem dL_skw_comm_C2 (a b : Fin n) : Commute (dL (skw a b)) (C2 (n := n)) := by
  have h : dL (skw a b) = dL (E a b) - dL (E b a) := dL_sub _ _
  unfold Commute SemiconjBy
  rw [h, esub_mul, emul_sub, (dL_E_comm_C2 a b).eq, (dL_E_comm_C2 b a).eq]

theorem CK_comm_C2 : Commute (CK (n := n)) C2 :=
  Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
    (dL_skw_comm_C2 a b).mul_left (dL_skw_comm_C2 a b)

theorem C1_comm_C2 : Commute (C1 (n := n)) C2 :=
  Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    (C1_comm_dL _).mul_right (C1_comm_dL _)

theorem C1_comm_CK : Commute (C1 (n := n)) CK :=
  Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    (C1_comm_dL _).mul_right (C1_comm_dL _)

theorem aeval_comm {M : Type*} [AddCommGroup M] [Module ℂ M] {T B : Module.End ℂ M}
    (h : Commute T B) (P : Polynomial ℂ) : Commute (Polynomial.aeval T P) B := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun i _ => (h.pow_left i).smul_left _

theorem aeval_apply_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {T B : Module.End ℂ M}
    (h : Commute T B) {P : Polynomial ℂ} {x : M} (hx : Polynomial.aeval T P x = 0) :
    Polynomial.aeval T P (B x) = 0 := by
  rw [← Module.End.mul_apply, (aeval_comm h P).eq, Module.End.mul_apply, hx, map_zero]

def comp (P : Polynomial ℂ) (k k' : Fin P.natDegree) : ℂ :=
  if k.1 + 1 < P.natDegree then (if k'.1 = k.1 + 1 then 1 else 0)
  else -(P.coeff k' / P.leadingCoeff)

theorem companion {M : Type*} [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M)
    {P : Polynomial ℂ} (hP : P ≠ 0) {y : M} (hy : Polynomial.aeval T P y = 0)
    (k : Fin P.natDegree) :
    T ((T ^ k.1) y) = ∑ k' : Fin P.natDegree, comp P k k' • (T ^ k'.1) y := by
  have hTk : T ((T ^ k.1) y) = (T ^ (k.1 + 1)) y := by rw [pow_succ', Module.End.mul_apply]
  rw [hTk]
  unfold comp
  split_ifs with h
  · simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single ⟨k.1 + 1, h⟩ (fun b _ hb => by
      rw [ite_eq_right_iff]
      intro hb'
      exact absurd (Fin.ext hb') hb) (by simp)]
    simp
  · have hd : k.1 + 1 = P.natDegree := by omega
    rw [hd]
    have hy' : ∑ i ∈ range P.natDegree, P.coeff i • (T ^ i) y +
        P.leadingCoeff • (T ^ P.natDegree) y = 0 := by
      have := hy
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, LinearMap.add_apply,
        LinearMap.sum_apply] at this
      simp only [LinearMap.smul_apply] at this
      exact this
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hs : ∑ k' : Fin P.natDegree, -(P.coeff k' / P.leadingCoeff) • (T ^ k'.1) y =
        -(P.leadingCoeff⁻¹) • ∑ i ∈ range P.natDegree, P.coeff i • (T ^ i) y := by
      rw [Finset.smul_sum, ← Fin.sum_univ_eq_sum_range (fun i => -(P.leadingCoeff⁻¹) •
        (P.coeff i • (T ^ i) y))]
      refine sum_congr rfl fun k' _ => ?_
      rw [smul_smul]
      congr 1
      field_simp
    rw [hs, eq_neg_of_add_eq_zero_left hy', neg_smul_neg, smul_smul, inv_mul_cancel₀ hlc, one_smul]

theorem iter_coe {T : Module.End ℂ (smoothSub n)} {t : Fn n → Fn n}
    (hT : ∀ f : smoothSub n, ((T f : smoothSub n) : Fn n) = t f) (k : ℕ) (f : smoothSub n) :
    (((T ^ k) f : smoothSub n) : Fn n) = t^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hT, Function.iterate_succ_apply]

theorem polyAct_eq {T : Module.End ℂ (smoothSub n)} {t : Fn n → Fn n}
    (hT : ∀ f : smoothSub n, ((T f : smoothSub n) : Fn n) = t f) (P : Polynomial ℂ)
    (g : smoothSub n) : polyAct P t g = ((Polynomial.aeval T P g : smoothSub n) : Fn n) := by
  rw [polyAct, Polynomial.sum_over_range (f := fun i c => c • t^[i] (g : Fn n)) P
    (fun i => zero_smul ℂ _), Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, iter_coe hT]

theorem eq_zero_of_polyAct {P : Polynomial ℂ} (hP : P ≠ 0) (hd : P.natDegree = 0)
    {t : Fn n → Fn n} {φ : Fn n} (h : polyAct P t φ = 0) : φ = 0 := by
  rw [polyAct, Polynomial.sum_over_range (f := fun i c => c • t^[i] φ) P
    (fun i => zero_smul ℂ _), hd, Finset.sum_range_one, Function.iterate_zero, id] at h
  have hc : P.coeff 0 ≠ 0 := by
    intro h0
    apply hP
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero]
  exact (smul_eq_zero.mp h).resolve_left hc

section Family

variable (P₁ P₂ Q : Polynomial ℂ)

abbrev Ix := Fin P₂.natDegree × Fin Q.natDegree × Fin P₁.natDegree

def Gop (p : Ix P₁ P₂ Q) : Module.End ℂ (smoothSub n) :=
  C2 ^ p.1.1 * CK ^ p.2.1.1 * C1 ^ p.2.2.1

def famA (p q : Ix P₁ P₂ Q) : ℂ :=
  (if q.1 = p.1 then 1 else 0) * (if q.2.1 = p.2.1 then 1 else 0) * comp P₁ p.2.2 q.2.2

def famC2 (p q : Ix P₁ P₂ Q) : ℂ :=
  (if q.2.1 = p.2.1 then 1 else 0) * (if q.2.2 = p.2.2 then 1 else 0) * comp P₂ p.1 q.1

def famCK (p q : Ix P₁ P₂ Q) : ℂ :=
  (if q.1 = p.1 then 1 else 0) * (if q.2.2 = p.2.2 then 1 else 0) * comp Q p.2.1 q.2.1

def famM (p q : Ix P₁ P₂ Q) : ℂ := famC2 P₁ P₂ Q p q + (1 / 2) * famCK P₁ P₂ Q p q

variable {P₁ P₂ Q}

theorem sumA {M : Type*} [AddCommMonoid M] [Module ℂ M] (p : Ix P₁ P₂ Q) (v : Ix P₁ P₂ Q → M) :
    ∑ q, famA P₁ P₂ Q p q • v q = ∑ l, comp P₁ p.2.2 l • v (p.1, p.2.1, l) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p.1 (mem_univ _) fun b _ hb =>
    Finset.sum_eq_zero fun jl _ => by simp [famA, hb], Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem p.2.1 (mem_univ _) fun b _ hb =>
    Finset.sum_eq_zero fun l _ => by simp [famA, hb]]
  simp [famA]

theorem sumC2 {M : Type*} [AddCommMonoid M] [Module ℂ M] (p : Ix P₁ P₂ Q) (v : Ix P₁ P₂ Q → M) :
    ∑ q, famC2 P₁ P₂ Q p q • v q = ∑ i, comp P₂ p.1 i • v (i, p.2.1, p.2.2) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p.2.1 (mem_univ _) fun b _ hb =>
    Finset.sum_eq_zero fun l _ => by simp [famC2, hb],
    Finset.sum_eq_single_of_mem p.2.2 (mem_univ _) fun b _ hb => by simp [famC2, hb]]
  simp [famC2]

theorem sumCK {M : Type*} [AddCommMonoid M] [Module ℂ M] (p : Ix P₁ P₂ Q) (v : Ix P₁ P₂ Q → M) :
    ∑ q, famCK P₁ P₂ Q p q • v q = ∑ j, comp Q p.2.1 j • v (p.1, j, p.2.2) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p.1 (mem_univ _) fun b _ hb =>
    Finset.sum_eq_zero fun jl _ => by simp [famCK, hb], Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem p.2.2 (mem_univ _) fun b _ hb => by simp [famCK, hb]]
  simp [famCK]

theorem rel1 (hP₁ : P₁ ≠ 0) {x : smoothSub n} (h1 : Polynomial.aeval C1 P₁ x = 0)
    (p : Ix P₁ P₂ Q) : C1 (Gop P₁ P₂ Q p x) = ∑ q, famA P₁ P₂ Q p q • Gop P₁ P₂ Q q x := by
  rw [sumA]
  have hc : (C1 (n := n)) * (C2 ^ p.1.1 * CK ^ p.2.1.1) = C2 ^ p.1.1 * CK ^ p.2.1.1 * C1 :=
    ((C1_comm_C2.pow_right _).mul_right (C1_comm_CK.pow_right _)).eq
  have e : C1 (Gop P₁ P₂ Q p x) = (C2 ^ p.1.1 * CK ^ p.2.1.1 : Module.End ℂ (smoothSub n)) (C1 ((C1 ^ p.2.2.1) x)) := by
    calc C1 (Gop P₁ P₂ Q p x) = (C1 * (C2 ^ p.1.1 * CK ^ p.2.1.1 * C1 ^ p.2.2.1) : Module.End ℂ (smoothSub n)) x := rfl
      _ = ((C2 ^ p.1.1 * CK ^ p.2.1.1) * (C1 * C1 ^ p.2.2.1) : Module.End ℂ (smoothSub n)) x := by
          rw [← mul_assoc, hc, mul_assoc]
      _ = _ := rfl
  rw [e, companion C1 hP₁ h1 p.2.2, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul]
  rfl

theorem rel2 (hP₂ : P₂ ≠ 0) {x : smoothSub n} (h2 : Polynomial.aeval C2 P₂ x = 0)
    (p : Ix P₁ P₂ Q) : C2 (Gop P₁ P₂ Q p x) = ∑ q, famC2 P₁ P₂ Q p q • Gop P₁ P₂ Q q x := by
  rw [sumC2]
  have hy : Polynomial.aeval C2 P₂ ((CK ^ p.2.1.1 * C1 ^ p.2.2.1 : Module.End ℂ (smoothSub n)) x) = 0 :=
    aeval_apply_eq_zero ((CK_comm_C2.symm.pow_right _).mul_right (C1_comm_C2.symm.pow_right _)) h2
  have e : ∀ i : ℕ, ((C2 ^ i) ((CK ^ p.2.1.1 * C1 ^ p.2.2.1 : Module.End ℂ (smoothSub n)) x) : smoothSub n) =
      (C2 ^ i * CK ^ p.2.1.1 * C1 ^ p.2.2.1 : Module.End ℂ (smoothSub n)) x := by
    intro i
    rw [mul_assoc]
    rfl
  have e0 : Gop P₁ P₂ Q p x = (C2 ^ p.1.1) ((CK ^ p.2.1.1 * C1 ^ p.2.2.1 : Module.End ℂ (smoothSub n)) x) := (e _).symm
  rw [e0, companion C2 hP₂ hy p.1]
  refine sum_congr rfl fun i _ => ?_
  rw [e]
  rfl

theorem rel3 (hQ : Q ≠ 0) {x : smoothSub n} (h3 : Polynomial.aeval CK Q x = 0)
    (p : Ix P₁ P₂ Q) : CK (Gop P₁ P₂ Q p x) = ∑ q, famCK P₁ P₂ Q p q • Gop P₁ P₂ Q q x := by
  rw [sumCK]
  have hz : Polynomial.aeval CK Q ((C1 ^ p.2.2.1) x) = 0 :=
    aeval_apply_eq_zero (C1_comm_CK.symm.pow_right _) h3
  have hc : (CK (n := n)) * C2 ^ p.1.1 = C2 ^ p.1.1 * CK := (CK_comm_C2.pow_right _).eq
  have e : CK (Gop P₁ P₂ Q p x) = (C2 ^ p.1.1) (CK ((CK ^ p.2.1.1) ((C1 ^ p.2.2.1) x))) := by
    calc CK (Gop P₁ P₂ Q p x) = (CK * (C2 ^ p.1.1 * (CK ^ p.2.1.1 * C1 ^ p.2.2.1)) : Module.End ℂ (smoothSub n)) x := by
          rw [Gop, mul_assoc (C2 ^ p.1.1)]
          rfl
      _ = (C2 ^ p.1.1 * (CK * (CK ^ p.2.1.1 * C1 ^ p.2.2.1)) : Module.End ℂ (smoothSub n)) x := by
          rw [← mul_assoc CK, hc, mul_assoc]
      _ = _ := rfl
  rw [e, companion CK hQ hz p.2.1, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

end Family

def Pres (W : Submodule ℂ (Fn n)) (T : Module.End ℂ (smoothSub n)) : Prop :=
  ∀ y : smoothSub n, (y : Fn n) ∈ W → ((T y : smoothSub n) : Fn n) ∈ W

section Pres

variable {W : Submodule ℂ (Fn n)} (hW : ∀ f ∈ W, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X f ∈ W)
include hW

theorem pres_dL (X : Matrix (Fin n) (Fin n) ℝ) : Pres W (dL X) := fun _ hy => hW _ hy X

omit hW in
theorem pres_mul {T S : Module.End ℂ (smoothSub n)} (hT : Pres W T) (hS : Pres W S) :
    Pres W (T * S) := fun y hy => hT _ (hS y hy)

omit hW in
theorem pres_pow {T : Module.End ℂ (smoothSub n)} (hT : Pres W T) : ∀ k : ℕ, Pres W (T ^ k)
  | 0 => fun y hy => by rw [pow_zero]; exact hy
  | k + 1 => by rw [pow_succ]; exact pres_mul (pres_pow hT k) hT

omit hW in
theorem pres_sum {κ : Type*} (s : Finset κ) (T : κ → Module.End ℂ (smoothSub n))
    (h : ∀ i ∈ s, Pres W (T i)) : Pres W (∑ i ∈ s, T i) := fun y hy => by
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  exact W.sum_mem fun i hi => h i hi y hy

theorem pres_Gop {P₁ P₂ Q : Polynomial ℂ} (p : Ix P₁ P₂ Q) : Pres W (Gop P₁ P₂ Q p) :=
  pres_mul (pres_mul (pres_pow (pres_sum _ _ fun _ _ => pres_sum _ _ fun _ _ =>
    pres_mul (pres_dL hW _) (pres_dL hW _)) _) (pres_pow (pres_sum _ _ fun _ _ =>
    pres_sum _ _ fun _ _ => pres_mul (pres_dL hW _) (pres_dL hW _)) _)) (pres_pow (pres_dL hW _) _)

end Pres

def levelSub (U : Subgroup (GL (Fin n) FiniteAdeles)) : Submodule ℂ (Fn n) where
  carrier := {f | ∀ u ∈ U, rightFinite u f = f}
  add_mem' := fun {f g} hf hg u hu => by
    rw [show rightFinite u (f + g) = rightFinite u f + rightFinite u g from rfl, hf u hu, hg u hu]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf u hu => by
    rw [show rightFinite u (c • f) = c • rightFinite u f from rfl, hf u hu]

theorem levelSub_lieDeriv (U : Subgroup (GL (Fin n) FiniteAdeles)) :
    ∀ f ∈ levelSub U, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X f ∈ levelSub U := by
  intro f hf X u hu
  rw [show rightFinite u (lieDeriv X f) = lieDeriv X (rightFinite u f) from rfl, hf u hu]

theorem isFam_Gop {V : Submodule ℂ (Fn n)} {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) {P₁ P₂ Q : Polynomial ℂ}
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hQ : Q ≠ 0) {x : smoothSub n} (hxV : (x : Fn n) ∈ V)
    (hxU : ∀ u ∈ U, rightFinite u (x : Fn n) = x) (h1 : Polynomial.aeval C1 P₁ x = 0)
    (h2 : Polynomial.aeval C2 P₂ x = 0) (h3 : Polynomial.aeval CK Q x = 0) :
    IsFam V U (famM P₁ P₂ Q) (famA P₁ P₂ Q)
      (fun p => ((Gop P₁ P₂ Q p x : smoothSub n) : Fn n)) where
  mem p := pres_Gop hL p x hxV
  level p := pres_Gop (levelSub_lieDeriv U) p x hxU
  lap p := by
    rw [lapl_eq_casimir (Gop P₁ P₂ Q p x).2, ← C2_apply,
      show (∑ a : Fin n, ∑ b : Fin n, lieDeriv (skw a b) (lieDeriv (skw a b)
        ((Gop P₁ P₂ Q p x : smoothSub n) : Fn n))) = ((CK (Gop P₁ P₂ Q p x) : smoothSub n) : Fn n)
        from (CK_apply _).symm, rel2 hP₂ h2 p, rel3 hQ h3 p]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib, ← add_smul]
    rfl
  cen p := by
    show ((C1 (Gop P₁ P₂ Q p x) : smoothSub n) : Fn n) = _
    rw [rel1 hP₁ h1 p, Submodule.coe_sum]
    simp only [Submodule.coe_smul]

theorem hcFinite (hn : 2 ≤ n) : HCFinite n := by
  intro V hA hc hL U hU P₁ P₂ Q hP₁ hP₂ hQ S hSV hS
  classical
  have hsm : S ≤ smoothSub n := fun φ hφ => (hA φ (hSV hφ)).realSmooth
  by_cases hd : 0 < P₂.natDegree ∧ 0 < Q.natDegree ∧ 0 < P₁.natDegree
  · obtain ⟨d2, d3, d1⟩ := hd
    obtain ⟨pts, hpts⟩ := hc_core hn hA hc hU (famM P₁ P₂ Q) (famA P₁ P₂ Q)
    let incl : S →ₗ[ℂ] smoothSub n := Submodule.inclusion hsm
    let ev : S →ₗ[ℂ] (pts × Ix P₁ P₂ Q → ℂ) := LinearMap.pi fun q =>
      (LinearMap.proj (R := ℂ) (φ := fun _ : AdelicGL n => ℂ) (q.1 : AdelicGL n)) ∘ₗ
        (smoothSub n).subtype ∘ₗ Gop P₁ P₂ Q q.2 ∘ₗ incl
    have hinj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro φ hφ
      obtain ⟨hlev, h1, h2, h3⟩ := hS φ φ.2
      have e1 : Polynomial.aeval C1 P₁ (incl φ) = 0 :=
        Subtype.ext ((polyAct_eq C1_apply P₁ (incl φ)).symm.trans h1)
      have e2 : Polynomial.aeval C2 P₂ (incl φ) = 0 :=
        Subtype.ext ((polyAct_eq C2_apply P₂ (incl φ)).symm.trans h2)
      have e3 : Polynomial.aeval CK Q (incl φ) = 0 :=
        Subtype.ext ((polyAct_eq CK_apply Q (incl φ)).symm.trans h3)
      have hfam := isFam_Gop hL hP₁ hP₂ hQ (x := incl φ) (hSV φ.2) hlev e1 e2 e3
      have hz : ∀ y ∈ pts, ∀ p, ((Gop P₁ P₂ Q p (incl φ) : smoothSub n) : Fn n) y = 0 :=
        fun y hy p => congrFun hφ (⟨y, hy⟩, p)
      have h0 := hpts _ hfam hz (⟨0, d2⟩, ⟨0, d3⟩, ⟨0, d1⟩)
      simp only [Gop, pow_zero, mul_one, Module.End.one_apply] at h0
      exact Subtype.ext h0
    exact Module.Finite.of_injective ev hinj
  · have hzero : ∀ φ ∈ S, φ = 0 := by
      intro φ hφ
      obtain ⟨-, h1, h2, h3⟩ := hS φ hφ
      rcases not_and_or.mp hd with h | h
      · exact eq_zero_of_polyAct hP₂ (by omega) h2
      · rcases not_and_or.mp h with h | h
        · exact eq_zero_of_polyAct hQ (by omega) h3
        · exact eq_zero_of_polyAct hP₁ (by omega) h1
    rw [(Submodule.eq_bot_iff S).mpr hzero]
    infer_instance

end Selberg.Automorphic.Reduce
