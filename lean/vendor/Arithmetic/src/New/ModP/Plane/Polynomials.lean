module

public import Lib.Polynomial.ProjectiveLine.JetMatrix

@[expose] public section

open Function Matrix ParabolicBundle Polynomial OnePoint
open MvPolynomial (bind₁ polar isHomogeneous_X_pow)

def ModP.linearFormThrough {K : Type} [Field K] (s : OnePoint K) (b a : K) : K × K :=
  s.elim (b, a) fun s => (a, b - s * a)

namespace MvPolynomial

variable {R ι : Type*} [CommRing R] {P : MvPolynomial ι R} {v w : ι → R} {j k : ℕ}

private theorem polar_zero (v : ι → R) (P : MvPolynomial ι R) : polar v 0 P = P := by
  simp [polar, coeff_zero_onLine]

private theorem polar_succ_C (v : ι → R) (j : ℕ) (a : R) : polar v (j + 1) (C a) = 0 := by
  simp [polar, onLine]

private theorem polar_succ_mul_X (v : ι → R) (j : ℕ) (i : ι) (P : MvPolynomial ι R) :
    polar v (j + 1) (P * X i) = polar v (j + 1) P * X i + v i • polar v j P := by
  simp [polar, onLine, mul_add]

theorem polar_comm : polar v j (polar w k P) = polar w k (polar v j P) := by
  induction P using induction_on generalizing j k with
  | C a => cases j <;> cases k <;> simp only [polar_zero, polar_succ_C, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i ih =>
    cases j with
    | zero => simp only [polar_zero]
    | succ j =>
      cases k with
      | zero => simp only [polar_zero]
      | succ k =>
        simp only [polar_succ_mul_X, map_add, _root_.map_smul, ih]
        abel

theorem IsHomogeneous.polar_eq_C (hP : P.IsHomogeneous k) : .polar v k P = C (eval v P) :=
  hP.coeff_onLine X v

end MvPolynomial

namespace ModP.Plane

section Incidence

variable (K : Type) [Field K]

abbrev Line := OnePoint K ⊕ K × K

abbrev Point := OnePoint (OnePoint K × K)

variable {K} (Q : Point K) (t : OnePoint K)

def Point.through : Line K :=
  match Q, t with
  | ∞, t => .inl t
  | .some (s, _), ∞ => .inl s
  | .some (s, b), .some a => .inr (linearFormThrough s b a)

def Point.position : OnePoint K := Q.elim ∞ fun Q => t.elim Q.2 fun _ => Q.1

theorem bijective_position_through :
    Bijective fun φ : Point K × OnePoint K => (φ.1.position φ.2, φ.1.through φ.2) := by
  simp +contextual [Bijective, Injective, Surjective, OnePoint.forall, OnePoint.exists,
    Point.through, Point.position, linearFormThrough, sub_eq_iff_eq_add]

theorem Point.injective_through : Injective Q.through := by
  revert Q
  simp +contextual [Injective, OnePoint.forall, Point.through, linearFormThrough]

theorem Point.eq_of_through_eq {Q Q' : Point K} {s s' t t' : OnePoint K} (ne : s ≠ t)
    (first : Q.through s = Q'.through s') (second : Q.through t = Q'.through t') : Q = Q' := by
  revert Q Q' s s' t t'
  simp +contextual [OnePoint.forall, Point.through, linearFormThrough]
  grind

theorem Point.exists_through_eq (l l' : Line K) :
    ∃ (Q : Point K) (s s' : OnePoint K), Q.through s = l ∧ Q.through s' = l' := by
  obtain s | ⟨a, b⟩ := l <;> obtain s' | ⟨a', b'⟩ := l'
  ·
    exact ⟨∞, s, s', rfl, rfl⟩
  iterate 2
    cases ‹OnePoint K› <;>
      simp [OnePoint.exists, through, linearFormThrough, sub_eq_iff_eq_add]
  obtain rfl | ne := eq_or_ne a a'
  ·
    exact ⟨.some (∞, a), b, b', rfl, rfl⟩
  ·
    let s := (b' - b) / (a - a')
    use .some (s, b + s * a), a, a'
    simp [through, linearFormThrough]
    grind

end Incidence

variable {K : Type} [Field K] {n d : ℕ} (s t : OnePoint K)

abbrev Exponent (n : ℕ) := Σ j : Fin (n + 1), Fin (n - j + 1)

variable (K) in

noncomputable def Exponent.monomial (m : Exponent n) : MvPolynomial (Fin 3) K :=
  .X 0 ^ (m.2 : ℕ) * .X 1 ^ (n - m.1 - m.2) * .X 2 ^ (m.1 : ℕ)

theorem Exponent.isHomogeneous_monomial (m : Exponent n) : (m.monomial K).IsHomogeneous n := by
  obtain ⟨j, i⟩ := m
  have degree : (monomial K ⟨j, i⟩).IsHomogeneous (i + (n - j - i) + j) :=
    ((isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)).mul (isHomogeneous_X_pow ..)
  convert degree
  omega

variable (K) in

structure Frame where
  line : Matrix (Fin 3) (Fin 2) K
  C : Fin 3 → K

variable {W : Type*} [AddCommGroup W] [Module K W] (G : Exponent n → W)

namespace Frame

variable (P : Frame K)

def lineAt : Fin 2 → Fin 3 → K := (P.line * (frame s).1)ᵀ

variable (n d) in

noncomputable def slice : Matrix (Fin (d + 1)) (Exponent n) K := coeffMatrix _ fun m =>
  bind₁ P.line.toMvPolynomial (polar P.C (n - d) (m.monomial K))

theorem moduleJet_slice (i j k : ℕ) (degree : i + j = d ∧ d + k = n) :
    moduleJet s ((P.slice n d).onTuples G) j = ∑ m, MvPolynomial.constantCoeff
      (polar (P.lineAt s 1) i (polar (P.lineAt s 0) j (polar P.C k (m.monomial K)))) • G m := by
  obtain ⟨rfl, rfl⟩ := degree
  let Φ (m : Exponent (i + j + k)) := polar P.C k (m.monomial K)
  have degree (m) : (Φ m).IsHomogeneous (j + i) :=
    .polar (by convert m.isHomogeneous_monomial using 1; omega)
  have isSection (m) : IsSection (i + j + 1) (bind₁ P.line.toMvPolynomial (Φ m)) :=
    ⟨_, by omega, (degree m).aeval _ P.line.toMvPolynomial_isHomogeneous⟩
  have jet (m) : jetAt (frame s) j (bind₁ P.line.toMvPolynomial (Φ m)) =
      (polar (P.lineAt s 0) j (Φ m)).eval (P.lineAt s 1) := by
    rw [jetAt_frame, localExpansion, expansion_bind₁]
    exact (MvPolynomial.aeval_polar _).symm
  rw [moduleJet, ← onTuples_mul, jetRow, slice, Nat.add_sub_cancel_left,
    formRows_mul_coeffMatrix _ isSection]
  simp only [onTuples_apply, of_apply, jet, (degree _).polar.polar_eq_C, Φ,
    MvPolynomial.constantCoeff_C]

end Frame

local notation "γ" => ParabolicBundle.frame

def Line.frame : Line K → Frame K :=
  Sum.elim (fun s => ⟨!![0, γ s 0 1; 0, γ s 1 1; 1, 0], ![γ s 0 0, γ s 1 0, 0]⟩)
    fun w => ⟨!![1, 0; 0, 1; w.1, w.2], ![0, 0, 1]⟩

def Point.frame (Q : Point K) : Frame K :=
  match Q with
  | ∞ => { line := !![1, 0; 0, 1; 0, 0], C := ![0, 0, 1] }
  | .some (.some s, c) => { line := !![0, 1; 0, 0; 1, 0], C := ![s, 1, c] }
  | .some (∞, c) => { line := !![0, 0; 0, 1; 1, 0], C := ![1, 0, c] }

theorem slice_origin (j : Fin (n + 1)) :
    (Point.frame ∞).slice n (n - j) = selectionMatrix K (⟨j, ·⟩) := by
  ext k ⟨j', i⟩
  let m := Exponent.monomial K ⟨j', i⟩
  have entry : (Point.frame ∞).slice n (n - j) k ⟨j', i⟩ =
      ((.C (X ^ i.1) * X ^ j'.1 : K[X][X]).coeff j).coeff k := calc
    _ = (expansion 1 (bind₁ !![1, 0; 0, 1; 0, 0].toMvPolynomial
          (polar ![0, 0, 1] (n - (n - j)) m))).coeff k := rfl
    _ = _ := by
        rw [expansion_bind₁, expansion, MvPolynomial.onLine, MvPolynomial.aeval_polar]
        simp [m, Exponent.monomial, Nat.sub_sub_self j.is_le]
  rw [entry, coeff_C_mul_X_pow]
  obtain rfl | ne := eq_or_ne j' j
  · simp [selectionMatrix, Fin.ext_iff, eq_comm]
  · simp [selectionMatrix, ne, Fin.val_ne_of_ne ne.symm]

theorem Point.frame_eq_lineAt : ∀ (Q : Point K) (t),
    let P := Q.frame
    let ℓ := (Q.through t).frame
    P.C = ℓ.lineAt (Q.position t) 1 ∧ P.lineAt t 1 = ℓ.lineAt (Q.position t) 0 ∧
      P.lineAt t 0 = ℓ.C := by
  simp [OnePoint.forall, through, position, frame, Line.frame, Frame.lineAt, val_frame, funext_iff,
    Fin.forall_fin_succ, linearFormThrough, mul_comm, -transpose_mul]

open Plane.Frame

noncomputable abbrev Line.jet (ℓ : Line K) (G : Exponent n → W) (j : ℕ) : Fin (n - j + 1) → W :=
  (ℓ.frame.slice n (n - j)).onTuples G

noncomputable abbrev Point.part (Q : Point K) (G : Exponent n → W) (d : ℕ) : Fin (d + 1) → W :=
  (Q.frame.slice n d).onTuples G

theorem jet_slice_point_eq_jet_slice_line (Q : Point K) (d i j : ℕ)
    (degree : i + j = d ∧ d ≤ n := by grind) :
    moduleJet t (Q.part G d) j = moduleJet (Q.position t) ((Q.through t).jet G j) i := by
  obtain ⟨point_eq, along_eq, across_eq⟩ := Q.frame_eq_lineAt t
  rw [moduleJet_slice _ _ _ i j (n - d) (by omega), moduleJet_slice _ _ _ (n - d) i j (by omega),
    ← point_eq, ← along_eq, ← across_eq]
  simp only [MvPolynomial.polar_comm (w := Q.frame.C)]

variable {G t} in

theorem Point.moduleJet_part_eq_zero {Q : Point K} {j k : ℕ}
    (across : ∀ j' < j, (Q.through t).jet G j' = 0) (orders : k < j ∧ k ≤ d ∧ d ≤ n) :
    moduleJet t (Q.part G d) k = 0 := by
  rw [jet_slice_point_eq_jet_slice_line t G Q d (d - k) k, across k orders.1]
  simp [moduleJet]

theorem moduleJet_jet_eq_of_axes {t t' : OnePoint K} (axes : s(t, t') = s(.some 0, ∞)) {i j : ℕ}
    (le : i + j ≤ n) :
    moduleJet (∞ : OnePoint K) (Line.jet (.inl t) G j) i =
      moduleJet (∞ : OnePoint K) (Line.jet (.inl t') G i) j := by
  have reverse (a b) (sum : a + b = i + j) :
      jetRow ((0 : K) : OnePoint K) (i + j + 1) a = jetRow ∞ (i + j + 1) b := by
    ext _ k
    simp [jetRow_apply, coeff_X_pow, show a = k ↔ b = i + j - k by omega]
  refine (jet_slice_point_eq_jet_slice_line t G ∞ (i + j) i j).symm.trans
    (.trans ?_ (jet_slice_point_eq_jet_slice_line t' G ∞ (i + j) j i))
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 axes <;>
    simp only [moduleJet, reverse i j rfl, reverse j i (add_comm ..)]

end ModP.Plane
