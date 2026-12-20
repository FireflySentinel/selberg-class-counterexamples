module

public import Lib.Polynomial.ProjectiveLine.JetMatrix

@[expose] public section

open Polynomial OnePoint
open MvPolynomial (bind₁ isHomogeneous_X_pow isHomogeneous_C_mul_X)

namespace ParabolicBundle

variable {K : Type} [Field K]

variable (K) in

structure RationalMap where
  degree : ℕ
  degree_pos : 0 < degree
  coord : Fin 2 → K[X,Y]
  isHomogeneous (i) : (coord i).IsHomogeneous degree
  valueAt_ne_zero (s) : valueAt s (coord 0) ≠ 0 ∨ valueAt s (coord 1) ≠ 0

namespace RationalMap

variable (φ : RationalMap K)

open Classical in

noncomputable def toFun (s : OnePoint K) : OnePoint K :=
  if valueAt s (φ.coord 1) = 0 then ∞ else ↑(valueAt s (φ.coord 0) / valueAt s (φ.coord 1))

noncomputable instance : CoeFun (RationalMap K) fun _ => OnePoint K → OnePoint K := ⟨toFun⟩

noncomputable def substitutionMatrix (e : ℕ) : Matrix (Fin (φ.degree * (e - 1) + 1)) (Fin e) K :=
  formMatrix (bind₁ φ.coord).toLinearMap e _

noncomputable def multiplicity (s b : OnePoint K) : ℕ∞ :=
  emultiplicity X (localExpansion s (bind₁ φ.coord (localParameter b)))

theorem isSection_bind₁ {e : ℕ} (F : K[X,Y]) (hF : IsSection e F) :
    IsSection (φ.degree * (e - 1) + 1) (bind₁ φ.coord F) := by
  obtain ⟨n, rfl, hF⟩ := hF
  exact ⟨_, rfl, hF.aeval _ φ.isHomogeneous⟩

variable {φ} {m : ℕ} {s b : OnePoint K}

variable (φ s) in

theorem exists_valueAt_bind₁ : ∃ c ≠ (0 : K), ∀ {n} {F : K[X,Y]}, F.IsHomogeneous n →
    valueAt s (bind₁ φ.coord F) = c ^ n * valueAt (φ s) F := by
  let v : Fin 2 → K := (frame (φ s) · 1)
  obtain ⟨c, ne, proportional⟩ : ∃ c ≠ (0 : K), (fun i => valueAt s (φ.coord i)) = c • v := by
    obtain pole | finite := eq_or_ne (valueAt s (φ.coord 1)) 0
    · use valueAt s (φ.coord 0)
      simpa [v, toFun, pole, val_frame, funext_iff] using φ.valueAt_ne_zero s
    · use valueAt s (φ.coord 1), finite
      simp [v, toFun, finite, val_frame, funext_iff, mul_div_cancel₀]
  refine ⟨c, ne, fun {n F} hF => ?_⟩
  calc valueAt s (bind₁ φ.coord F) = F.aeval (c • v) := by
        rw [bind₁, MvPolynomial.comp_aeval_apply, proportional]
    _ = c ^ n * valueAt (φ s) F := hF.aeval_smul_eq_pow_mul ..

theorem le_multiplicity_iff :
    m ≤ φ.multiplicity s b ↔ X ^ m ∣ localExpansion s (bind₁ φ.coord (localParameter b)) :=
  pow_dvd_iff_le_emultiplicity.symm

theorem apply_eq_iff_one_le_multiplicity : φ s = b ↔ 1 ≤ φ.multiplicity s b := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  rw [← Nat.cast_one, le_multiplicity_iff, pow_one, X_dvd_iff, coeff_zero_localExpansion,
    value (isHomogeneous_localParameter b)]
  simp [ne]

theorem apply_eq_of_le_multiplicity (hm : m ≠ 0) (le : m ≤ φ.multiplicity s b) : φ s = b :=
  apply_eq_iff_one_le_multiplicity.2 (le.trans' (mod_cast hm.pos))

variable (φ)

open Classical in

structure HasFibres {ι κ : Type} [Fintype κ] (ν' : κ → OnePoint K) (ν : ι → OnePoint K)
    (j : κ → ι) (m : κ → ℕ) : Prop where
  eventually_notMem : ∀ᶠ s in Filter.cofinite, φ s ∉ Set.range ν
  le_multiplicity (w) : m w ≤ φ.multiplicity (ν' w) (ν (j w))
  sum_fibre (v) : ∑ w with j w = v, m w = φ.degree

variable {φ} in

theorem HasFibres.sum_eq {ι κ : Type} [Fintype ι] [Fintype κ] {ν' ν m} {j : κ → ι}
    (cover : φ.HasFibres ν' ν j m) (r : ι → ℝ) :
    ∑ w, m w * r (j w) = φ.degree * ∑ v, r v := by
  classical
  calc _ = ∑ v, (∑ w with j w = v, m w : ℕ) * r v := by
        simp [Finset.sum_mul, Finset.sum_filter, Finset.sum_comm (γ := ι)]
    _ = _ := by simp only [cover.sum_fibre, Finset.mul_sum]

variable {ι : Type} [Fintype ι] {ν' ν : ι → OnePoint K}

variable {φ} in

theorem hasFibres_of_injective (injective : Function.Injective φ)
    (ramified : ∀ v, φ.degree ≤ φ.multiplicity (ν' v) (ν v)) :
    φ.HasFibres ν' ν id fun _ => φ.degree where
  eventually_notMem :=
    injective.tendsto_cofinite.eventually (Set.finite_range ν).eventually_cofinite_notMem
  le_multiplicity := ramified
  sum_fibre v := Finset.sum_eq_single_of_mem v (by simp) (by simp)

theorem jetRow_zero_mul_substitutionMatrix (s : OnePoint K) (e : ℕ) :
    ∃ c ≠ (0 : K), jetRow s (φ.degree * (e - 1) + 1) 0 * φ.substitutionMatrix e =
      c • jetRow (φ s) e 0 := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  use c ^ (e - 1), pow_ne_zero _ ne
  refine (formRows_mul_formMatrix _ φ.isSection_bind₁).trans (Matrix.ext fun _ i => ?_)
  obtain ⟨n, rfl, form⟩ := isSection_monomials (A := K) i
  simp [jetRow, formRows, jetAt_frame, value form]

theorem exists_of_eval_ne_zero {N D : K[X]} (values : ∀ c, N.eval c ≠ 0 ∨ D.eval c ≠ 0)
    (pos : 0 < m) (le : D.natDegree + m ≤ N.natDegree) :
    ∃ φ : RationalMap K, φ.degree = N.natDegree ∧ m ≤ φ.multiplicity ∞ ∞ ∧
      (∀ c b : K, φ c = b ↔ N.eval c = b * D.eval c) ∧
      ∀ (c b : K) (k : ℕ), k ≤ φ.multiplicity c b ↔ (X - C c) ^ k ∣ N - b • D := by
  set n := N.natDegree
  let G := ![N.homogenize n, D.homogenize n]
  have finite {P : K[X]} (le : P.natDegree ≤ n) (c : K) :
      localExpansion (.some c) (P.homogenize n) = P.comp (X + C c) := by
    rw [localExpansion_coe, aeval_homogenize_of_eq_one le _ rfl]
    rfl
  have infinite (P : K[X]) {j} (le : j ≤ n) :
      (localExpansion ∞ (P.homogenize n)).coeff j = P.coeff (n - j) := by
    rw [homogenize, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, coeff_X_pow, le]
  have D_le : D.natDegree ≤ n := le_of_add_le_left le
  have apart : ∀ s, valueAt s (N.homogenize n) ≠ 0 ∨ valueAt s (D.homogenize n) ≠ 0
    | ∞ => .inl <| by
      rw [← coeff_zero_localExpansion, infinite N n.zero_le]
      exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega))
    | .some c => by
      simpa only [← coeff_zero_localExpansion, finite le_rfl, finite D_le, ← taylor_apply,
        taylor_coeff_zero] using values c
  let φ : RationalMap K :=
    { degree := n
      degree_pos := by omega
      coord := G
      isHomogeneous := Fin.forall_fin_two.2 ⟨isHomogeneous_homogenize N, isHomogeneous_homogenize D⟩
      valueAt_ne_zero := apart }
  have pole : bind₁ G (localParameter ∞) = D.homogenize n := by
    simp [localParameter, G]
  have fibre (b : K) : bind₁ G (localParameter b) = (N - b • D).homogenize n := by
    simp [localParameter, G, MvPolynomial.C_mul']
  have order (c b : K) (k : ℕ) : k ≤ φ.multiplicity c b ↔ (X - C c) ^ k ∣ N - b • D := by
    rw [le_multiplicity_iff, fibre, finite (by compute_degree; omega), X_sub_C_pow_dvd_iff]
  refine ⟨φ, rfl, le_multiplicity_iff.2 (X_pow_dvd_iff.2 fun j lt => ?_), fun c b => ?_, order⟩
  · rw [pole, infinite D (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · simpa [apply_eq_iff_one_le_multiplicity, dvd_iff_isRoot, sub_eq_zero] using order c b 1

variable (K) in

@[simps degree] noncomputable def pow (k : ℕ) [NeZero k] : RationalMap K where
  degree := k
  degree_pos := NeZero.pos k
  coord i := .X i ^ k
  isHomogeneous _ := isHomogeneous_X_pow ..
  valueAt_ne_zero s := by cases s <;> simp

theorem pow_apply (k : ℕ) [NeZero k] (s : OnePoint K) : pow K k s = s.map (· ^ k) := by
  cases s <;> simp [toFun, pow, NeZero.ne k]

theorem le_multiplicity_pow_char {p f : ℕ} [ExpChar K p] [NeZero p] (root : s.map (· ^ p ^ f) = b) :
    (p ^ f : ℕ) ≤ (pow K (p ^ f)).multiplicity s b := by
  rw [← root, le_multiplicity_iff]
  cases s <;> simp [localParameter, pow, add_pow_expChar_pow]

theorem hasFibres_pow_char {p f : ℕ} [ExpChar K p] [NeZero p]
    (hν : ∀ v, (ν' v).map (· ^ p ^ f) = ν v) :
    (pow K (p ^ f)).HasFibres ν' ν id fun _ => p ^ f := by
  have injective : Function.Injective (pow K (p ^ f)) := by
    rw [_root_.funext (pow_apply _)]
    exact Option.map_injective (iterateFrobenius_inj K p f)
  exact hasFibres_of_injective injective fun v => le_multiplicity_pow_char (hν v)

variable (γ : GL (Fin 2) K)

@[simps degree] noncomputable def mobius : RationalMap K where
  degree := 1
  degree_pos := one_pos
  coord i := .C (γ i 0) * .X 0 + .C (γ i 1) * .X 1
  isHomogeneous := by simp [isHomogeneous_C_mul_X, MvPolynomial.IsHomogeneous.add]
  valueAt_ne_zero s := by
    have det := Matrix.det_fin_two γ.1 ▸ γ.det_ne_zero
    cases s <;> simp <;> grind

variable [DecidableEq K]

@[simp] theorem mobius_apply (s : OnePoint K) : mobius γ s = γ • s := by
  cases s <;> simp [toFun, mobius, smul_infty_eq_ite, smul_some_eq_ite]

theorem hasFibres_mobius (hν : ∀ v, γ • ν' v = ν v) : (mobius γ).HasFibres ν' ν id 1 :=
  hasFibres_of_injective (fun _ _ => by simp)
    fun v => apply_eq_iff_one_le_multiplicity.1 (by simp [hν])

end RationalMap

end ParabolicBundle
