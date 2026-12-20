module

public import SelbergOrthogonality.Automorphic.RS.Pieri

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def rho (n : ℕ) : Fin n → ℕ := fun i => n - 1 - i

theorem alt_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R)
    (μ : Fin n → ℕ) : f (alt x μ) = alt (fun i => f (x i)) μ := by
  rw [alt, alt, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, map_pow]

theorem alt_rho {R : Type*} [CommRing R] (x : Fin n → R) :
    alt x (rho n) = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : R) *
      (Matrix.vandermonde x).det := by
  rw [alt, ← Matrix.det_permute']
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.vandermonde_apply,
    Fin.revPerm_apply, Fin.val_rev, rho]
  congr 1
  omega

theorem alt_rho_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : Fin n → R}
    (hx : Function.Injective x) : alt x (rho n) ≠ 0 := by
  rw [alt_rho]
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
    rw [h] <;> simp

theorem exists_adj_lt {f : Fin n → ℕ} (hf : ¬ Antitone f) :
    ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ f i < f j := by
  by_contra hc
  apply hf
  have key : ∀ d : ℕ, ∀ a b : Fin n, (b : ℕ) = a + d → f b ≤ f a := by
    intro d
    induction d with
    | zero => intro a b h; rw [Fin.ext (by omega : (b : ℕ) = a)]
    | succ d ih =>
      intro a b h
      have hc' : ((⟨a + d, by omega⟩ : Fin n) : ℕ) = a + d := rfl
      have h1 := ih a ⟨a + d, by omega⟩ hc'
      have h2 : f b ≤ f ⟨a + d, by omega⟩ := by
        by_contra hlt
        exact hc ⟨⟨a + d, by omega⟩, b, by simp; omega, lt_of_not_ge hlt⟩
      exact h2.trans h1
  intro a b hab
  exact key ((b : ℕ) - a) a b (by have := Fin.le_def.mp hab; omega)

theorem alt_add_ind_rho_eq_zero {R : Type*} [CommRing R] (x : Fin n → R) {l : Fin n → ℕ}
    (hl : Antitone l) {t : Finset (Fin n)} (ht : ¬ Antitone (l + ind t)) :
    alt x (l + ind t + rho n) = 0 := by
  classical
  obtain ⟨i, j, hij, hlt⟩ := exists_adj_lt ht
  have hle : l j ≤ l i := hl (Fin.le_def.mpr (by omega))
  have hjn : (j : ℕ) < n := j.isLt
  refine alt_eq_zero_of_eq x (i := i) (j := j) (fun h => by rw [h] at hij; omega) ?_
  simp only [Pi.add_apply, ind, rho] at hlt ⊢
  split_ifs at hlt ⊢ <;> omega

section Universal

variable (n) in
abbrev UK := FractionRing (MvPolynomial (Fin n) ℚ)

variable (n) in
def xK : Fin n → UK n := fun i => algebraMap (MvPolynomial (Fin n) ℚ) (UK n) (X i)

theorem xK_injective : Function.Injective (xK n) :=
  (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (UK n)).comp (X_injective)

theorem alt_xK_rho_ne_zero : alt (xK n) (rho n) ≠ 0 := alt_rho_ne_zero xK_injective

variable (n) in
def uK (μ : Fin n → ℕ) : UK n := alt (xK n) (μ + rho n) / alt (xK n) (rho n)

theorem esymm_map_eq {R : Type*} [CommRing R] (x : Fin n → R) (k : ℕ) :
    (univ.val.map x).esymm k = ∑ t ∈ powersetCard k (univ : Finset (Fin n)), ∏ i ∈ t, x i :=
  esymm_eq x k

theorem uK_isPieri : IsPieri (fun k => (univ.val.map (xK n)).esymm k) (uK n) := by
  refine ⟨fun l hl t ht => ?_, fun l hl k _ _ => ?_⟩
  · simp [uK, alt_add_ind_rho_eq_zero _ hl ht]
  · simp only [uK]
    rw [← sum_div, mul_div_assoc', alt_pieri]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [add_right_comm]

theorem uK_zero : uK n 0 = 1 := by
  simp [uK, div_self alt_xK_rho_ne_zero]

theorem uK_mem_range (μ : Fin n → ℕ) (hμ : Antitone μ) :
    uK n μ ∈ (algebraMap (MvPolynomial (Fin n) ℚ) (UK n)).range := by
  refine uK_isPieri.mem (algebraMap (MvPolynomial (Fin n) ℚ) (UK n)).range.toAddSubgroup
    (fun k a ha => ?_) (by rw [uK_zero]; exact Subring.one_mem _) μ hμ
  refine Subring.mul_mem _ ?_ ha
  rw [esymm_map_eq]
  exact ⟨∑ t ∈ powersetCard k (univ : Finset (Fin n)), ∏ i ∈ t, X i, by simp [xK, map_sum, map_prod]⟩

end Universal

open Classical in
def schur (μ : Fin n → ℕ) : MvPolynomial (Fin n) ℚ :=
  if h : Antitone μ then Classical.choose (uK_mem_range μ h) else 0

theorem algebraMap_schur {μ : Fin n → ℕ} (hμ : Antitone μ) :
    algebraMap (MvPolynomial (Fin n) ℚ) (UK n) (schur μ) = uK n μ := by
  rw [schur, dite_eq_left hμ]
  exact Classical.choose_spec (uK_mem_range μ hμ)

theorem schur_of_not_antitone {μ : Fin n → ℕ} (hμ : ¬ Antitone μ) : schur μ = 0 := by
  rw [schur, dite_eq_right hμ]

theorem algebraMap_inj : Function.Injective (algebraMap (MvPolynomial (Fin n) ℚ) (UK n)) :=
  IsFractionRing.injective _ _

theorem alt_X_rho_mul_schur {μ : Fin n → ℕ} (hμ : Antitone μ) :
    alt (X : Fin n → MvPolynomial (Fin n) ℚ) (rho n) * schur μ =
      alt (X : Fin n → MvPolynomial (Fin n) ℚ) (μ + rho n) := by
  apply algebraMap_inj
  rw [map_mul, algebraMap_schur hμ, alt_map, alt_map]
  change alt (xK n) (rho n) * uK n μ = alt (xK n) (μ + rho n)
  rw [uK, mul_div_cancel₀ _ alt_xK_rho_ne_zero]

theorem schur_zero : schur (0 : Fin n → ℕ) = 1 := by
  apply algebraMap_inj
  rw [algebraMap_schur (fun _ _ _ => le_rfl), uK_zero, map_one]

theorem uK_eq_zero {l : Fin n → ℕ} (hl : Antitone l) {t : Finset (Fin n)}
    (ht : ¬ Antitone (l + ind t)) : uK n (l + ind t) = 0 := uK_isPieri.1 l hl t ht

theorem schur_isPieri :
    IsPieri (fun k => (univ.val.map (X : Fin n → MvPolynomial (Fin n) ℚ)).esymm k) schur := by
  refine ⟨fun l hl t ht => schur_of_not_antitone ht, fun l hl k hk1 hkn => ?_⟩
  apply algebraMap_inj
  have hsum : ∀ t ∈ powersetCard k (univ : Finset (Fin n)),
      algebraMap (MvPolynomial (Fin n) ℚ) (UK n) (schur (l + ind t)) = uK n (l + ind t) := by
    intro t _
    by_cases ha : Antitone (l + ind t)
    · exact algebraMap_schur ha
    · rw [schur_of_not_antitone ha, uK_eq_zero hl ha, map_zero]
  rw [map_sum, sum_congr rfl hsum, uK_isPieri.2 l hl k hk1 hkn, map_mul, algebraMap_schur hl]
  dsimp only
  rw [esymm_map_eq, esymm_map_eq, map_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [map_prod]
  rfl

theorem IsPieri.smul {A : Type*} [CommRing A] {c : ℕ → A} {u : (Fin n → ℕ) → A}
    (hu : IsPieri c u) (a : A) : IsPieri c (fun μ => a * u μ) := by
  refine ⟨fun l hl t ht => by simp [hu.1 l hl t ht], fun l hl k hk1 hkn => ?_⟩
  rw [← mul_sum, hu.2 l hl k hk1 hkn]
  ring

theorem schur_aeval_isPieri {A : Type*} [CommRing A] [Algebra ℚ A] (α : Fin n → A) :
    IsPieri (fun k => (univ.val.map α).esymm k) (fun μ => aeval α (schur μ)) := by
  have h := schur_isPieri.map (aeval α).toRingHom
  convert h using 2 with k
  rw [esymm_map_eq, esymm_map_eq]
  simp [map_sum, map_prod]

theorem eq_schur {A : Type*} [CommRing A] [Algebra ℚ A] (α : Fin n → A) {f : (Fin n → ℕ) → A}
    (hf : IsPieri (fun k => (univ.val.map α).esymm k) f) {μ : Fin n → ℕ} (hμ : Antitone μ) :
    f μ = f 0 * aeval α (schur μ) :=
  hf.eq ((schur_aeval_isPieri α).smul (f 0)) (by simp [schur_zero]) μ hμ

end Selberg.Automorphic.RS
