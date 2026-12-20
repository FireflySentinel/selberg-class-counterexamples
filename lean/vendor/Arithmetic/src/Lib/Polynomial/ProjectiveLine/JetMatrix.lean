module

public import Lib.LinearAlgebra.Determinant.Pivoting
public import Lib.LinearAlgebra.MatrixOnTuples
public import Lib.Polynomial.ProjectiveLine.Expansion

@[expose] public section

open Polynomial OnePoint
open MvPolynomial (bind₁)

namespace ParabolicBundle

variable {A B κ ρ : Type} [CommRing A] [CommRing B]

noncomputable def formRows (ℓ : ρ → A[X,Y] →ₗ[A] A) (e : ℕ) : Matrix ρ (Fin e) A :=
  .of fun r i => ℓ r (monomials e i)

noncomputable def jetAt (γ : Matrix (Fin 2) (Fin 2) A) (j : ℕ) : A[X,Y] →ₗ[A] A :=
  lcoeff A j ∘ₗ (expansion γ).toLinearMap

noncomputable def coeffMatrix (e : ℕ) (F : κ → A[X,Y]) : Matrix (Fin e) κ A :=
  .of fun j k => jetAt 1 j (F k)

noncomputable def formMatrix (T : A[X,Y] →ₗ[A] A[X,Y]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  formRows (fun j : Fin e' => jetAt 1 j ∘ₗ T) e

noncomputable def mulMatrix (Q : A[X,Y]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  formMatrix (.mulLeft A Q) e e'

noncomputable def substMatrix (γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  formRows (fun j : Fin e => jetAt γ j) e

noncomputable def jetMatrix (s : OnePoint A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  substMatrix (frame s) e

noncomputable def jointJetMatrix {ι : Type} (ν : ι → OnePoint A) (q : ι → ℕ) (e : ℕ) :
    Matrix (Σ v, Fin (q v)) (Fin e) A :=
  formRows (fun r => jetAt (frame (ν r.1)) r.2) e

noncomputable def jetRow (s : OnePoint A) (e j : ℕ) : Matrix Unit (Fin e) A :=
  formRows (fun _ => jetAt (frame s) j) e

noncomputable abbrev moduleJet {T : Type*} [AddCommGroup T] [Module A T] (s : OnePoint A) {e : ℕ}
    (x : Fin e → T) (j : ℕ) : T :=
  (jetRow s e j).onTuples x ()

variable {s : OnePoint A} {γ δ : Matrix (Fin 2) (Fin 2) A} {e e' k : ℕ} {F : κ → A[X,Y]}
  {P Q : A[X,Y]} (ℓ : ρ → A[X,Y] →ₗ[A] A)

theorem jetAt_frame (j : ℕ) : jetAt (frame s) j P = (localExpansion s P).coeff j := rfl

theorem jetMatrix_apply (j i : Fin e) : jetMatrix s e j i = jetRow s e j () i := rfl

theorem map_jetAt (f : A →+* B) (j : ℕ) : f (jetAt γ j P) = jetAt (γ.map f) j (P.map f) := by
  have expansion_map : (expansion γ P).map f = expansion (γ.map f) (P.map f) := by
    induction P using MvPolynomial.induction_on <;> simp_all [expansion]
  simp [jetAt, ← expansion_map]

theorem formRows_mul_coeffMatrix (hF : ∀ k, IsSection e (F k)) :
    formRows ℓ e * coeffMatrix e F = .of fun r k => ℓ r (F k) := by
  ext r k
  simpa [formRows, coeffMatrix, jetAt, Matrix.mul_apply, mul_comm] using
    congr(ℓ r $((hF k).eq_sum_monomials)).symm

theorem formRows_mul_formMatrix {T : A[X,Y] →ₗ[A] A[X,Y]}
    (hT : ∀ P, IsSection e P → IsSection e' (T P)) :
    formRows ℓ e' * formMatrix T e e' = formRows (ℓ · ∘ₗ T) e :=
  formRows_mul_coeffMatrix ℓ fun i => hT _ (isSection_monomials i)

theorem formRows_mul_mulMatrix (hQ : Q.IsHomogeneous k) (degree : e + k = e') :
    formRows ℓ e' * mulMatrix Q e e' = formRows (ℓ · ∘ₗ .mulLeft A Q) e :=
  formRows_mul_formMatrix ℓ fun _ hF => hF.mul hQ degree

theorem formRows_mul_substMatrix :
    formRows ℓ e * substMatrix γ e = formRows
      (ℓ · ∘ₗ (bind₁ γ.toMvPolynomial).toLinearMap) e := by
  rw [← formRows_mul_formMatrix ℓ fun _ hP => hP.bind₁ γ]
  simp [substMatrix, formRows, formMatrix, jetAt, expansion_bind₁, -expansion_one]

theorem substMatrix_mul_substMatrix :
    substMatrix δ e * substMatrix γ e = substMatrix (γ * δ) e := by
  rw [substMatrix, formRows_mul_substMatrix]
  simp [substMatrix, formRows, jetAt, expansion_bind₁]

theorem substMatrix_apply (l m : Fin e) : substMatrix γ e l m =
    ((C (γ 0 1) + γ 0 0 • X) ^ (m : ℕ) * (C (γ 1 1) + γ 1 0 • X) ^ (e - 1 - m) : A[X]).coeff l := by
  simp [substMatrix, formRows, jetAt, monomials, expansion]

theorem substMatrix_diagonal (a d : A) :
    substMatrix !![a, 0; 0, d] e = .diagonal fun l => a ^ (l : ℕ) * d ^ (e - 1 - l) := by
  ext l m
  simp +contextual [substMatrix_apply, _root_.smul_pow, ← C_pow, Matrix.diagonal_apply, Fin.ext_iff,
    -map_pow]

theorem substMatrix_one : substMatrix (1 : Matrix _ _ A) e = 1 := by
  simp [Matrix.one_fin_two, substMatrix_diagonal]

theorem substMatrix_mul_eq_one (inverse : γ * δ = 1) :
    substMatrix δ e * substMatrix γ e = 1 := by
  rw [substMatrix_mul_substMatrix, inverse, substMatrix_one]

theorem pow_sub_dvd_substMatrix {π : A} (fixes : π ∣ γ 0 1) (l m : Fin e) :
    π ^ (m - l : ℕ) ∣ substMatrix γ e l m := by
  rw [substMatrix_apply]
  exact pow_sub_dvd_coeff (by simpa) ..

theorem substMatrix_map (f : A →+* B) : (substMatrix γ e).map f = substMatrix (γ.map f) e := by
  ext
  simp [substMatrix, formRows, monomials, map_jetAt]

theorem isUnit_jetMatrix (s : OnePoint A) (e : ℕ) : IsUnit (jetMatrix s e) :=
  .of_mul_eq_one _ (substMatrix_mul_eq_one (frame s).inv_mul)

variable (s) in

theorem formRows_eq_sum (φ : A[X,Y] →ₗ[A] A) : formRows (fun _ : Unit => φ) e = ∑ j : Fin e,
    φ (localParameter s ^ (j : ℕ) * localUnit s ^ (e - 1 - j)) • jetRow s e j := by
  let row := formRows (fun _ : Unit => φ) e * substMatrix (frame s)⁻¹.1 e
  have entry (j : Fin e) :
      row () j = φ (localParameter s ^ (j : ℕ) * localUnit s ^ (e - 1 - j)) := by
    simp only [row, formRows_mul_substMatrix, toMvPolynomial_inv_frame]
    simp [formRows, monomials]
  calc _ = row * jetMatrix s e := by
        rw [Matrix.mul_assoc, jetMatrix, substMatrix_mul_eq_one (frame s).mul_inv, Matrix.mul_one]
    _ = _ := by
        ext
        simp [Matrix.mul_apply, Matrix.sum_apply, entry, jetMatrix_apply]

theorem jetMatrix_zero : jetMatrix ((0 : A) : OnePoint A) e = 1 := by
  simp [jetMatrix, val_frame, substMatrix_diagonal]

theorem jetRow_apply (j : ℕ) (u) (i : Fin e) :
    jetRow s e j u i = (s.elim (X ^ (e - 1 - i)) fun c => (X + C c) ^ (i : ℕ)).coeff j := by
  cases s <;> simp [jetRow, formRows, jetAt, monomials, expansion, val_frame, add_comm]

theorem jetMatrix_map (f : A →+* B) (s : OnePoint A) (e : ℕ) :
    (jetMatrix s e).map f = jetMatrix (s.map f) e := by
  rw [jetMatrix, substMatrix_map, map_frame, jetMatrix]

theorem jetRow_map (f : A →+* B) (s : OnePoint A) (e j : ℕ) :
    (jetRow s e j).map f = jetRow (s.map f) e j := by
  ext
  simp [jetRow, formRows, monomials, map_jetAt, map_frame]

theorem jetRow_eq_zero {j : ℕ} (le : e ≤ j) : jetRow s e j = 0 := by
  ext _ i
  obtain ⟨n, rfl, form⟩ := isSection_monomials (A := A) i
  exact coeff_eq_zero_of_natDegree_lt <|
    ((MvPolynomial.natDegree_onLine_le ..).trans form.totalDegree_le).trans_lt le

theorem jetMatrix_coe_apply (c : A) (j i : Fin e) :
    jetMatrix (c : OnePoint A) e j i = c ^ (i - j : ℕ) * (i : ℕ).choose j := by
  simp [jetMatrix_apply, jetRow_apply, coeff_X_add_C_pow]

theorem jetMatrix_infty_apply (j i : Fin e) :
    jetMatrix (∞ : OnePoint A) e j i = if i = j.rev then 1 else 0 := by
  have index_iff : j = e - 1 - i ↔ i = j.rev := by grind
  simp [jetMatrix_apply, jetRow_apply, index_iff]

theorem mulMatrix_one : mulMatrix (1 : A[X,Y]) e e = 1 := by
  simpa [mulMatrix, formMatrix] using! substMatrix_one

theorem mulMatrix_map (f : A →+* B) (Q : A[X,Y]) (e e' : ℕ) :
    (mulMatrix Q e e').map f = mulMatrix (Q.map f) e e' := by
  ext
  simp [mulMatrix, formMatrix, formRows, monomials, map_jetAt]

theorem mulMatrix_mul_mulMatrix (hQ : Q.IsHomogeneous k) :
    mulMatrix P (e + k) e' * mulMatrix Q e (e + k) = mulMatrix (P * Q) e e' :=
  (formRows_mul_mulMatrix _ hQ rfl).trans (by simp [mulMatrix, formMatrix, LinearMap.comp_assoc])

theorem jetRow_mul_mulMatrix_eq_sum (hQ : Q.IsHomogeneous k) (j : ℕ) :
    jetRow s (e + k) j * mulMatrix Q e (e + k) =
      ∑ i ∈ .range (j + 1), (localExpansion s Q).coeff (j - i) • jetRow s e i := by
  rw [jetRow, formRows_mul_mulMatrix _ hQ rfl]
  ext _ m
  simpa [jetRow, formRows, jetAt_frame, Matrix.sum_apply, mul_comm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    coeff_mul (localExpansion s (monomials e m)) (localExpansion s Q) j

variable (s) in

theorem jetRow_mul_mulMatrix {n : ℕ} (degree : e + n = e') (j : ℕ) :
    jetRow s e' j * mulMatrix (localParameter s ^ n) e e' =
      if n ≤ j then jetRow s e (j - n) else 0 := by
  rw [jetRow, formRows_mul_mulMatrix _ ((isHomogeneous_localParameter s).pow n) (by omega)]
  ext _ i
  split_ifs <;> simp [coeff_X_pow_mul', jetRow, formRows, jetAt_frame, *]

theorem det_jets_ne_zero [IsDomain A] [Fintype κ] [DecidableEq κ] {s : κ → OnePoint A} {n : κ → ℕ}
    (exact : ∀ k, ∃ G, F k = localParameter (s k) ^ n k * G ∧ valueAt (s k) G ≠ 0)
    (higher : ∀ i k, k ≠ i → n i ≤ n k → localParameter (s i) ^ (n i + 1) ∣ F k) :
    (Matrix.of fun i k => jetAt (frame (s i)) (n i) (F k)).det ≠ 0 := by
  rw [Matrix.det_eq_prod_diag_of_triangular n, Finset.prod_ne_zero_iff]
  · intro i _
    obtain ⟨G, eq, value⟩ := exact i
    simpa [jetAt_frame, eq, coeff_X_pow_mul'] using value
  · intro i k ne
    by_contra! lower
    have vanishes : X ^ (n i + 1) ∣ localExpansion (s i) (F k) := by
      simpa using map_dvd (localExpansion (s i)) (higher i k lower.1.symm lower.2)
    exact ne (X_pow_dvd_iff.1 vanishes _ (lt_add_one _))

theorem exists_jointJetMatrix_mul_eq_one {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (ν : ι ↪ OnePoint K) {m : ι → ℕ} {n : ℕ} (hn : ∑ v, m v ≤ n) :
    ∃ w : Matrix (Fin n) (Σ v, Fin (m v)) K, jointJetMatrix ν m n * w = 1 := by
  let order (c : Σ v, Fin (m v)) := Function.update m c.1 c.2
  let F (c) :=
    (∏ w, localParameter (ν w) ^ order c w) * localUnit (ν c.1) ^ (n - 1 - ∑ w, order c w)
  have isSection (c) : IsSection n (F c) :=
    have lt : ∑ w, order c w < ∑ w, m w := Fintype.sum_strictMono (update_lt_self_iff.2 c.2.isLt)
    ⟨_, by omega, (isHomogeneous_prod_localParameter ..).mul ((isHomogeneous_localUnit _).pow _)⟩
  have exact (c) : ∃ G, F c = localParameter (ν c.1) ^ (c.2 : ℕ) * G ∧ valueAt (ν c.1) G ≠ 0 := by
    simp only [F, order, Fintype.prod_eq_mul_prod_compl c.1, Function.update_self, mul_assoc]
    exact ⟨_, rfl, by simp +contextual [Finset.prod_eq_zero_iff, eq_comm (a := c.1)]⟩
  have higher (r c : Σ v, Fin (m v)) (ne : c ≠ r) (le : (r.2 : ℕ) ≤ c.2) :
      localParameter (ν r.1) ^ (r.2 + 1 : ℕ) ∣ F c :=
    have lt : r.2 < order c r.1 := by grind [Sigma.ext_iff, Fin.heq_ext_iff]
    (pow_dvd_pow _ lt).trans (.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r.1)) _)
  have unit : IsUnit (jointJetMatrix ν m n * coeffMatrix n F) := by
    rw [jointJetMatrix, formRows_mul_coeffMatrix _ isSection, Matrix.isUnit_iff_isUnit_det]
    exact (det_jets_ne_zero exact higher).isUnit
  obtain ⟨w, inverse⟩ := unit.exists_right_inv
  exact ⟨coeffMatrix n F * w, by rwa [← Matrix.mul_assoc]⟩

end ParabolicBundle
