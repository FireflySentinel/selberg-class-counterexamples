module

public import SelbergOrthogonality.Automorphic.RS.Schur
public import SelbergOrthogonality.Automorphic.RS.CauchyDet

@[expose] public section

noncomputable section

open Finset Matrix

namespace Selberg.Automorphic.RS

variable {R : Type*} [CommRing R] {n : ℕ}

def vdm (x : Fin n → R) : R := ∏ i, ∏ j ∈ Ioi i, (x j - x i)

def hsum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → R) (D : ℕ) : R :=
  ∑ l ∈ piAntidiag univ D, ∏ i, w i ^ l i

abbrev PZ (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℤ

abbrev KZ (n : ℕ) := FractionRing (PZ n)

theorem one_sub_X_mul_X_ne_zero (i j : Fin n) :
    (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) : PZ n) ≠ 0 := by
  intro h
  have := congrArg MvPolynomial.constantCoeff h
  simp at this

theorem det_prod_erase_univ :
    (Matrix.of fun i j : Fin n => ∏ k ∈ univ.erase j,
      (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k) : PZ n)).det =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inl i)) *
        (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inr i)) : PZ n) := by
  apply IsFractionRing.injective (PZ n) (KZ n)
  obtain ⟨u, hu⟩ : ∃ u : Fin n ⊕ Fin n → KZ n, ∀ v, u v = algebraMap (PZ n) (KZ n)
      (MvPolynomial.X v) := ⟨_, fun _ => rfl⟩
  have hne : ∀ i j, (1 : KZ n) - u (Sum.inl i) * u (Sum.inr j) ≠ 0 := by
    intro i j
    rw [hu, hu, ← map_mul, ← map_one (algebraMap (PZ n) (KZ n)), ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (PZ n) (KZ n))).mpr
      (one_sub_X_mul_X_ne_zero i j)
  have key : (Matrix.of fun i j : Fin n => (1 - u (Sum.inl i) * u (Sum.inr j))⁻¹).det *
      ∏ i, ∏ j, (1 - u (Sum.inl i) * u (Sum.inr j)) =
      ∏ i, ∏ j ∈ Ioi i, ((u (Sum.inl j) - u (Sum.inl i)) * (u (Sum.inr j) - u (Sum.inr i))) :=
    det_cauchy _ _ hne
  have hmat : (algebraMap (PZ n) (KZ n)).mapMatrix (Matrix.of fun i j : Fin n => ∏ k ∈ univ.erase j,
      (1 - MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr k) : PZ n)) =
      Matrix.of fun i j => (∏ k, (1 - u (Sum.inl i) * u (Sum.inr k))) *
        (Matrix.of fun i j : Fin n => (1 - u (Sum.inl i) * u (Sum.inr j))⁻¹) i j := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_prod, map_sub, map_one, map_mul,
      ← hu]
    rw [← Finset.prod_erase_mul _ _ (mem_univ j), mul_inv_cancel_right₀ (hne i j)]
  rw [RingHom.map_det, hmat, det_mul_column, mul_comm, key]
  simp only [map_prod, map_mul, map_sub, hu]

theorem det_prod_erase (a b : Fin n → R) :
    (Matrix.of fun i j => ∏ k ∈ univ.erase j, (1 - a i * b k)).det =
      ∏ i, ∏ j ∈ Ioi i, ((a j - a i) * (b j - b i)) := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim a b))
    (det_prod_erase_univ (n := n))
  rw [RingHom.map_det] at h
  convert h using 1
  · congr 1
    ext i j
    simp [RingHom.mapMatrix_apply]
  · simp

theorem geom_mul (a : R) :
    (PowerSeries.mk fun m => a ^ m : PowerSeries R) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one (S := R))
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h
  convert h using 2
  ext m
  simp

theorem sum_finsuppAntidiag_eq {ι : Type*} [DecidableEq ι] [Fintype ι] (F : (ι → ℕ) → R)
    (N : ℕ) : ∑ l ∈ finsuppAntidiag (univ : Finset ι) N, F ⇑l =
      ∑ l ∈ piAntidiag (univ : Finset ι) N, F l := by
  rw [finsuppAntidiag, sum_map]
  exact sum_attach (piAntidiag univ N) F

theorem coeff_prod_geom {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → R) (D : ℕ) :
    PowerSeries.coeff D (∏ i, (PowerSeries.mk fun m => w i ^ m : PowerSeries R)) = hsum w D := by
  rw [PowerSeries.coeff_prod, hsum]
  simp only [PowerSeries.coeff_mk]
  exact sum_finsuppAntidiag_eq (fun l => ∏ i, w i ^ l i) D

theorem coeff_det_geom (x y : Fin n → R) (N : ℕ) :
    PowerSeries.coeff N (Matrix.of fun i j =>
      (PowerSeries.mk fun m => (x i * y j) ^ m : PowerSeries R)).det =
      ∑ l ∈ piAntidiag univ N, (∏ j, y j ^ l j) * alt x l := by
  rw [det_apply, map_sum]
  simp_rw [alt_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  simp only [of_apply]
  rw [coeff_prod_geom (fun i => x (σ i) * y i), hsum, zsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_pow, prod_mul_distrib]
  ring

theorem det_geom_mul (x y : Fin n → R) :
    (Matrix.of fun i j => (PowerSeries.mk fun m => (x i * y j) ^ m : PowerSeries R)).det *
      ∏ i, ∏ k, (1 - PowerSeries.C (x i * y k) * PowerSeries.X) =
      PowerSeries.X ^ (∑ i, rho n i) * PowerSeries.C (vdm x * vdm y) := by
  have h1 := det_mul_column
    (fun i => ∏ k, (1 - PowerSeries.C (x i * y k) * PowerSeries.X : PowerSeries R))
    (Matrix.of fun i j => (PowerSeries.mk fun m => (x i * y j) ^ m : PowerSeries R))
  have h2 : (Matrix.of fun i j => ∏ k ∈ univ.erase j,
      (1 - (PowerSeries.C (x i) * PowerSeries.X) * PowerSeries.C (y k) : PowerSeries R)).det =
      ∏ i, ∏ j ∈ Ioi i, ((PowerSeries.C (x j) * PowerSeries.X - PowerSeries.C (x i) * PowerSeries.X) *
        (PowerSeries.C (y j) - PowerSeries.C (y i))) :=
    det_prod_erase (fun i => PowerSeries.C (x i) * PowerSeries.X) (fun k => PowerSeries.C (y k))
  rw [mul_comm, ← h1]
  have hm : (Matrix.of fun i j =>
      (∏ k, (1 - PowerSeries.C (x i * y k) * PowerSeries.X : PowerSeries R)) *
        (Matrix.of fun i j => (PowerSeries.mk fun m => (x i * y j) ^ m : PowerSeries R)) i j) =
      Matrix.of fun i j => ∏ k ∈ univ.erase j,
        (1 - (PowerSeries.C (x i) * PowerSeries.X) * PowerSeries.C (y k) : PowerSeries R) := by
    ext i j : 1
    simp only [of_apply]
    rw [← Finset.prod_erase_mul _ _ (mem_univ j), mul_assoc, mul_comm (1 - _) (PowerSeries.mk _),
      geom_mul, mul_one]
    refine prod_congr rfl fun k _ => ?_
    rw [map_mul]
    ring
  rw [hm, h2]
  have e : ∀ i j : Fin n, ((PowerSeries.C (x j) * PowerSeries.X - PowerSeries.C (x i) * PowerSeries.X) *
      (PowerSeries.C (y j) - PowerSeries.C (y i)) : PowerSeries R) =
      PowerSeries.X * PowerSeries.C ((x j - x i) * (y j - y i)) := by
    intro i j
    simp only [map_mul, map_sub]
    ring
  simp only [e, prod_mul_distrib, prod_const, Fin.card_Ioi, prod_pow_eq_pow_sum, ← map_prod, vdm, rho]

theorem sum_alt_eq (x y : Fin n → R) (D : ℕ) :
    ∑ l ∈ piAntidiag univ (D + ∑ i, rho n i), (∏ j, y j ^ l j) * alt x l =
      vdm x * vdm y * hsum (fun p : Fin n × Fin n => x p.1 * y p.2) D := by
  rw [← coeff_det_geom]
  have hcg : (∏ i, ∏ k, (1 - PowerSeries.C (x i * y k) * PowerSeries.X : PowerSeries R)) *
      ∏ i, ∏ k, (PowerSeries.mk fun m => (x i * y k) ^ m : PowerSeries R) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [← prod_mul_distrib]
    exact prod_eq_one fun k _ => by rw [mul_comm]; exact geom_mul _
  have hdet : (Matrix.of fun i j => (PowerSeries.mk fun m => (x i * y j) ^ m : PowerSeries R)).det =
      PowerSeries.C (vdm x * vdm y) *
        (∏ p : Fin n × Fin n, (PowerSeries.mk fun m => (x p.1 * y p.2) ^ m : PowerSeries R)) *
          PowerSeries.X ^ (∑ i, rho n i) := by
    rw [Fintype.prod_prod_type' (fun i k => (PowerSeries.mk fun m => (x i * y k) ^ m : PowerSeries R))]
    calc _ = (Matrix.of fun i j => (PowerSeries.mk fun m => (x i * y j) ^ m : PowerSeries R)).det *
          ((∏ i, ∏ k, (1 - PowerSeries.C (x i * y k) * PowerSeries.X : PowerSeries R)) *
            ∏ i, ∏ k, (PowerSeries.mk fun m => (x i * y k) ^ m : PowerSeries R)) := by
          rw [hcg, mul_one]
      _ = _ := by
          rw [← mul_assoc, det_geom_mul]
          ring
  rw [hdet, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_C_mul,
    coeff_prod_geom (fun p : Fin n × Fin n => x p.1 * y p.2)]

theorem rho_strictAnti : StrictAnti (rho n) := by
  intro i j hij
  have := j.isLt
  have : (i : ℕ) < j := hij
  simp only [rho]
  omega

theorem strictAnti_add_rho {μ : Fin n → ℕ} (hμ : Antitone μ) : StrictAnti (μ + rho n) := by
  intro i j hij
  have h1 := hμ hij.le
  have h2 := rho_strictAnti hij
  simp only [Pi.add_apply]
  omega

theorem strictAnti_gap {ν : Fin n → ℕ} (hν : StrictAnti ν) :
    ∀ d : ℕ, ∀ i j : Fin n, (j : ℕ) = i + d → ν j + d ≤ ν i := by
  intro d
  induction d with
  | zero =>
    intro i j h
    rw [Fin.ext (by omega : (j : ℕ) = i)]
    simp
  | succ d ih =>
    intro i j h
    have hk : (i : ℕ) + d < n := by have := j.isLt; omega
    have h1 := ih i ⟨i + d, hk⟩ rfl
    have h2 : ν j < ν ⟨i + d, hk⟩ := hν (Fin.lt_def.mpr (by simp only; omega))
    omega

theorem alt_mul_alt_eq_sum (x y : Fin n → R) (ν : Fin n → ℕ) :
    alt y ν * alt x ν =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, y j ^ (ν ∘ σ) j) * alt x (ν ∘ σ) := by
  rw [alt_eq_sum, sum_mul]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, alt_comp_perm, Equiv.Perm.sign_inv, Function.comp_apply]
  rw [← Equiv.prod_comp σ (fun j => y j ^ ν (σ⁻¹ j))]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  ring

theorem sum_alt_sort (x y : Fin n → R) (D : ℕ) :
    ∑ l ∈ piAntidiag univ (D + ∑ i, rho n i), (∏ j, y j ^ l j) * alt x l =
      ∑ μ ∈ (piAntidiag univ D).filter Antitone, alt y (μ + rho n) * alt x (μ + rho n) := by
  classical
  rw [sum_congr rfl fun μ _ => alt_mul_alt_eq_sum x y (μ + rho n), ← sum_product']
  symm
  refine sum_bij_ne_zero (fun p _ _ => (p.1 + rho n) ∘ p.2) ?_ ?_ ?_ fun _ _ _ => rfl
  · rintro ⟨μ, σ⟩ hp _
    simp only [mem_product, mem_filter, mem_piAntidiag, mem_univ, and_true] at hp ⊢
    refine ⟨?_, fun _ _ => trivial⟩
    change ∑ i, (μ + rho n) (σ i) = _
    rw [Equiv.sum_comp σ (μ + rho n)]
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, hp.1.1]
  · rintro ⟨μ, σ⟩ hp _ ⟨μ', σ'⟩ hp' _ heq
    simp only [mem_product, mem_filter, mem_univ, and_true] at hp hp'
    dsimp only at heq
    have hA := strictAnti_add_rho hp.2
    have hA' := strictAnti_add_rho hp'.2
    have h1 : ((μ + rho n) ∘ σ) ∘ ⇑σ⁻¹ = μ + rho n := by
      ext i
      simp
    have h2 : ((μ + rho n) ∘ σ) ∘ ⇑σ'⁻¹ = μ' + rho n := by
      rw [heq]
      ext i
      simp
    have hν : μ + rho n = μ' + rho n := by
      rw [← h1, ← h2]
      exact Tuple.unique_antitone (by rw [h1]; exact hA.antitone) (by rw [h2]; exact hA'.antitone)
    have hμ : μ = μ' := by
      funext i
      have := congrFun hν i
      simp only [Pi.add_apply] at this
      omega
    subst hμ
    have hσ : σ = σ' := by
      ext i
      have := congrFun heq i
      simp only [Function.comp_apply] at this
      exact congrArg Fin.val (hA.injective this)
    rw [hσ]
  · intro l hl hne
    have hinj : Function.Injective l := by
      intro i j hij
      by_contra hij'
      exact hne (by rw [alt_eq_zero_of_eq x hij' hij, mul_zero])
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), τ = Tuple.sort l * Fin.revPerm := ⟨_, rfl⟩
    have hanti : Antitone (l ∘ τ) := by
      intro a b hab
      simp only [hτ, Function.comp_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply]
      exact Tuple.monotone_sort l (Fin.rev_le_rev.mpr hab)
    have hsa : StrictAnti (l ∘ τ) := hanti.strictAnti_of_injective (hinj.comp τ.injective)
    have hgap := strictAnti_gap hsa
    have hge : ∀ i, rho n i ≤ (l ∘ τ) i := by
      intro i
      have hi := i.isLt
      have := hgap (n - 1 - i) i ⟨n - 1, by omega⟩ (by simp only; omega)
      simp only [rho]
      omega
    have hadd : (fun i => (l ∘ τ) i - rho n i) + rho n = l ∘ τ := by
      funext i
      simp only [Pi.add_apply]
      have := hge i
      omega
    have hφ : ((fun i => (l ∘ τ) i - rho n i) + rho n) ∘ ⇑τ⁻¹ = l := by
      rw [hadd]
      ext i
      simp
    have hlA : Antitone fun i => (l ∘ τ) i - rho n i := by
      intro i j hij
      have h1 := hgap ((j : ℕ) - i) i j (by have := Fin.le_def.mp hij; omega)
      have h2 := hge j
      have hj := j.isLt
      have := Fin.le_def.mp hij
      simp only [rho]
      omega
    refine ⟨((fun i => (l ∘ τ) i - rho n i), τ⁻¹), ?_, ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_piAntidiag, mem_univ, and_true]
      refine ⟨⟨?_, fun _ _ => trivial⟩, hlA⟩
      have hs : ∑ i, ((fun i => (l ∘ τ) i - rho n i) + rho n) i = D + ∑ i, rho n i := by
        rw [hadd, Function.comp_def, Equiv.sum_comp τ l]
        exact (mem_piAntidiag.mp hl).1
      simp only [Pi.add_apply] at hs
      rw [Finset.sum_add_distrib] at hs
      omega
    · dsimp only
      rw [hφ]
      exact hne
    · exact hφ

theorem alt_rho_eq_vdm (x : Fin n → R) :
    alt x (rho n) = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : R) * vdm x := by
  rw [alt_rho, det_vandermonde, vdm]

theorem sign_cast_mul_self (u : ℤˣ) : ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem vdm_ne_zero {A : Type*} [CommRing A] [IsDomain A] {x : Fin n → A}
    (hx : Function.Injective x) : vdm x ≠ 0 := by
  rw [vdm, ← det_vandermonde]
  exact det_vandermonde_ne_zero_iff.mpr hx

theorem cauchy_univ (D : ℕ) :
    ∑ μ ∈ (piAntidiag univ D).filter Antitone,
      MvPolynomial.rename Sum.inl (schur μ) * MvPolynomial.rename Sum.inr (schur μ) =
      hsum (fun p : Fin n × Fin n =>
        (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) :
          MvPolynomial (Fin n ⊕ Fin n) ℚ)) D := by
  set x : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ := fun i => MvPolynomial.X (Sum.inl i) with hx
  set y : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ := fun i => MvPolynomial.X (Sum.inr i) with hy
  have hxi : Function.Injective x :=
    (MvPolynomial.X_injective).comp Sum.inl_injective
  have hyi : Function.Injective y :=
    (MvPolynomial.X_injective).comp Sum.inr_injective
  have key := (sum_alt_sort x y D).symm.trans (sum_alt_eq x y D)
  have hren : ∀ (f : Fin n → Fin n ⊕ Fin n) (μ : Fin n → ℕ), Antitone μ →
      alt (fun i => (MvPolynomial.X (f i) : MvPolynomial (Fin n ⊕ Fin n) ℚ)) (μ + rho n) =
        alt (fun i => (MvPolynomial.X (f i) : MvPolynomial (Fin n ⊕ Fin n) ℚ)) (rho n) *
          MvPolynomial.rename f (schur μ) := by
    intro f μ hμ
    have h := congrArg (MvPolynomial.rename f).toRingHom (alt_X_rho_mul_schur hμ)
    rw [map_mul, alt_map, alt_map] at h
    simpa [MvPolynomial.rename_X] using h.symm
  have hs := sign_cast_mul_self (R := MvPolynomial (Fin n ⊕ Fin n) ℚ)
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)))
  have key2 : vdm x * vdm y * (∑ μ ∈ (piAntidiag univ D).filter Antitone,
      MvPolynomial.rename Sum.inl (schur μ) * MvPolynomial.rename Sum.inr (schur μ)) =
      vdm x * vdm y * hsum (fun p : Fin n × Fin n => x p.1 * y p.2) D := by
    rw [← key, mul_sum]
    refine sum_congr rfl fun μ hμ => ?_
    have hA := (mem_filter.mp hμ).2
    rw [hren Sum.inl μ hA, hren Sum.inr μ hA]
    change _ = alt y (rho n) * _ * (alt x (rho n) * _)
    rw [alt_rho_eq_vdm, alt_rho_eq_vdm]
    linear_combination (-(vdm x * vdm y * MvPolynomial.rename Sum.inl (schur μ)) *
      MvPolynomial.rename Sum.inr (schur μ)) * hs
  exact mul_left_cancel₀ (mul_ne_zero (vdm_ne_zero hxi) (vdm_ne_zero hyi)) key2

theorem map_hsum {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S)
    (w : ι → R) (D : ℕ) : f (hsum w D) = hsum (fun i => f (w i)) D := by
  simp [hsum, map_sum, map_prod, map_pow]

theorem cauchy_identity {A : Type*} [CommRing A] [Algebra ℚ A] (α β : Fin n → A) (D : ℕ) :
    ∑ μ ∈ (piAntidiag univ D).filter Antitone,
      MvPolynomial.aeval α (schur μ) * MvPolynomial.aeval β (schur μ) =
      hsum (fun p : Fin n × Fin n => α p.1 * β p.2) D := by
  have h := congrArg (MvPolynomial.aeval (Sum.elim α β)).toRingHom (cauchy_univ (n := n) D)
  rw [map_hsum] at h
  simpa [map_sum, map_mul, MvPolynomial.aeval_rename] using h

end Selberg.Automorphic.RS
