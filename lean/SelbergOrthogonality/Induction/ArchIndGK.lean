module

public import SelbergOrthogonality.Induction.ArchInduced
public import SelbergOrthogonality.Induction.ArchKFinite
public import SelbergOrthogonality.Induction.ArchBruhat
public import SelbergOrthogonality.Induction.TensorGenuine

@[expose] public section

noncomputable section

open Topology Matrix Set Finset Filter
open scoped ContDiff ComplexConjugate NNReal InnerProductSpace
open Selberg.Automorphic Selberg.Automorphic.Measure Selberg.Automorphic.Arch
open Selberg.Induction.ArchInduced

namespace Selberg.Induction.ArchIndGK

section IndKFiniteModule

variable {n : ℕ}

theorem indHilbert_ext {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {u v : IndHilbert n A hdim hwt} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  exact congrArg IndHilbert.mk h

theorem finiteDimensional_finset_sup {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ι : Type*} (s : Finset ι) (F : ι → Submodule ℂ M)
    (hF : ∀ i ∈ s, FiniteDimensional ℂ (F i)) :
    FiniteDimensional ℂ (s.sup F : Submodule ℂ M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | insert a t ha ih =>
    rw [Finset.sup_insert]
    have : FiniteDimensional ℂ (F a) := hF a (Finset.mem_insert_self a t)
    have : FiniteDimensional ℂ (t.sup F : Submodule ℂ M) := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    infer_instance

theorem Ad_Ad_inv (h : GL (Fin n) ℝ) (X : MatG n) : Ad h (Ad h⁻¹ X) = X := by
  simp only [Ad, inv_inv]
  calc ((h⁻¹ : GL (Fin n) ℝ) : MatG n) *
          ((h : MatG n) * X * ((h⁻¹ : GL (Fin n) ℝ) : MatG n)) * (h : MatG n)
      = (((h⁻¹ : GL (Fin n) ℝ) : MatG n) * (h : MatG n)) * X *
          (((h⁻¹ : GL (Fin n) ℝ) : MatG n) * (h : MatG n)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * X * 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = X := by simp

theorem R_inf_lieInf {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (h : GL (Fin n) ℝ) (X : MatG n) (f : IndSmooth n A hdim) :
    R_inf h (lieInf X f) = lieInf (Ad h⁻¹ X) (R_inf h f) := by
  apply embedPS_injective hwt
  rw [embedPS_R_inf, embedPS_lieInf, embedPS_lieInf, embedPS_R_inf,
    R_rTr h (Ad h⁻¹ X) (embedPS A hdim f), Ad_Ad_inv]

theorem lieInf_expand {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (X : MatG n) (f : IndSmooth n A hdim) :
    lieInf X f =
      ∑ a : Fin n × Fin n,
        ((X a.1 a.2 : ℝ) : ℂ) • lieInf (Matrix.single a.1 a.2 (1 : ℝ)) f := by
  apply embedPS_injective hwt
  rw [embedPS_lieInf, _root_.map_sum, R_expand (embedPS_smooth A hdim f) X]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, embedPS_lieInf]

def lieInfHilbert {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (X : MatG n) : IndHilbert n A hdim hwt →ₗ[ℂ] IndHilbert n A hdim hwt where
  toFun u := ⟨lieInf X u.val⟩
  map_add' u v := congrArg IndHilbert.mk (lieInf_add_fun X u.val v.val)
  map_smul' c u := congrArg IndHilbert.mk (lieInf_smul_fun X c u.val)

def J_infHilbert {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (u : IndHilbert n A hdim hwt) : IndHilbert n A hdim hwt :=
  ⟨J_inf u.val⟩

theorem J_infHilbert_add {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (u v : IndHilbert n A hdim hwt) :
    J_infHilbert (u + v) = J_infHilbert u + J_infHilbert v :=
  congrArg IndHilbert.mk (J_inf_add u.val v.val)

theorem J_infHilbert_smul {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (c : ℂ) (u : IndHilbert n A hdim hwt) :
    J_infHilbert (c • u) = starRingEnd ℂ c • J_infHilbert u :=
  congrArg IndHilbert.mk (J_inf_smul c u.val)

theorem J_infHilbert_zero {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k} :
    J_infHilbert (0 : IndHilbert n A hdim hwt) = 0 := by
  simpa using J_infHilbert_smul (hdim := hdim) (hwt := hwt) 0 0

theorem J_infHilbert_invol {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (u : IndHilbert n A hdim hwt) :
    J_infHilbert (J_infHilbert u) = u :=
  indHilbert_ext (J_inf_invol u.val)

theorem J_infHilbert_R_infLin {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (g : GL (Fin n) ℝ) (u : IndHilbert n A hdim hwt) :
    J_infHilbert (IndHilbert.R_infLin g u) = IndHilbert.R_infLin g (J_infHilbert u) :=
  congrArg IndHilbert.mk (J_inf_equivariant g u.val)

theorem J_infHilbert_lieInfHilbert {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (X : MatG n) (u : IndHilbert n A hdim hwt) :
    J_infHilbert (lieInfHilbert X u) = lieInfHilbert X (J_infHilbert u) :=
  congrArg IndHilbert.mk (J_inf_lieInf X u.val)

def kOrbitSpan {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (u : IndHilbert n A hdim hwt) : Submodule ℂ (IndHilbert n A hdim hwt) :=
  Submodule.span ℂ (Set.range fun k : Ksub n => IndHilbert.R_infLin k.1 u)

def IndKFin (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    Submodule ℂ (IndHilbert n A hdim hwt) where
  carrier := {u | FiniteDimensional ℂ (kOrbitSpan u)}
  zero_mem' := by
    change FiniteDimensional ℂ (kOrbitSpan (0 : IndHilbert n A hdim hwt))
    have hle : kOrbitSpan (0 : IndHilbert n A hdim hwt) ≤ ⊥ := by
      unfold kOrbitSpan
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp
    exact Submodule.finiteDimensional_of_le hle
  add_mem' {u v} hu hv := by
    have : FiniteDimensional ℂ (kOrbitSpan u) := hu
    have : FiniteDimensional ℂ (kOrbitSpan v) := hv
    have hle : kOrbitSpan (u + v) ≤ kOrbitSpan u ⊔ kOrbitSpan v := by
      unfold kOrbitSpan
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [map_add]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩)
        (Submodule.subset_span ⟨k, rfl⟩)
    exact Submodule.finiteDimensional_of_le hle
  smul_mem' c {u} hu := by
    have : FiniteDimensional ℂ (kOrbitSpan u) := hu
    have hle : kOrbitSpan (c • u) ≤ kOrbitSpan u := by
      unfold kOrbitSpan
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [map_smul]
      exact (kOrbitSpan u).smul_mem c (Submodule.subset_span ⟨k, rfl⟩)
    exact Submodule.finiteDimensional_of_le hle

theorem R_infLin_mem_IndKFin {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (k : Ksub n) {u : IndHilbert n A hdim hwt} (hu : u ∈ IndKFin n A hdim hwt) :
    IndHilbert.R_infLin k.1 u ∈ IndKFin n A hdim hwt := by
  have : FiniteDimensional ℂ (kOrbitSpan u) := hu
  have hle : kOrbitSpan (IndHilbert.R_infLin k.1 u) ≤ kOrbitSpan u := by
    unfold kOrbitSpan
    rw [Submodule.span_le]
    rintro _ ⟨k', rfl⟩
    dsimp only
    rw [← IndHilbert.R_infLin_mul]
    exact Submodule.subset_span ⟨k' * k, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

theorem lieInfHilbert_mem_IndKFin {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (X : MatG n) {u : IndHilbert n A hdim hwt} (hu : u ∈ IndKFin n A hdim hwt) :
    lieInfHilbert X u ∈ IndKFin n A hdim hwt := by
  have : FiniteDimensional ℂ (kOrbitSpan u) := hu
  let big : Submodule ℂ (IndHilbert n A hdim hwt) :=
    Finset.univ.sup fun a : Fin n × Fin n =>
      (kOrbitSpan u).map (lieInfHilbert (Matrix.single a.1 a.2 (1 : ℝ)))
  have : FiniteDimensional ℂ big :=
    finiteDimensional_finset_sup (Finset.univ : Finset (Fin n × Fin n))
      (fun a : Fin n × Fin n => (kOrbitSpan u).map (lieInfHilbert (Matrix.single a.1 a.2 (1 : ℝ))))
      fun a _ => Module.Finite.map (kOrbitSpan u) (lieInfHilbert (Matrix.single a.1 a.2 (1 : ℝ)))
  have hle : kOrbitSpan (lieInfHilbert X u) ≤ big := by
    unfold kOrbitSpan
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hcomm : IndHilbert.R_infLin k.1 (lieInfHilbert X u) =
        lieInfHilbert (Ad k.1⁻¹ X) (IndHilbert.R_infLin k.1 u) :=
      indHilbert_ext (R_inf_lieInf hwt k.1 X u.val)
    have hexp : lieInfHilbert (Ad k.1⁻¹ X) (IndHilbert.R_infLin k.1 u) =
        ∑ a : Fin n × Fin n,
          ((Ad k.1⁻¹ X a.1 a.2 : ℝ) : ℂ) •
            lieInfHilbert (Matrix.single a.1 a.2 (1 : ℝ)) (IndHilbert.R_infLin k.1 u) := by
      have h1 := lieInf_expand hwt (Ad k.1⁻¹ X) (R_inf k.1 u.val)
      have hsum : ∀ (s : Finset (Fin n × Fin n)) (F : Fin n × Fin n → IndSmooth n A hdim),
          (⟨∑ a ∈ s, F a⟩ : IndHilbert n A hdim hwt) = ∑ a ∈ s, ⟨F a⟩ := by
        intro s F
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
      apply indHilbert_ext
      change lieInf (Ad k.1⁻¹ X) (R_inf k.1 u.val) = _
      rw [h1]
      exact congrArg IndHilbert.val (hsum Finset.univ _)
    rw [hcomm, hexp]
    refine big.sum_mem fun a _ => big.smul_mem _ ?_
    exact Finset.le_sup (f := fun b : Fin n × Fin n =>
        (kOrbitSpan u).map (lieInfHilbert (Matrix.single b.1 b.2 (1 : ℝ))))
      (Finset.mem_univ a) ⟨IndHilbert.R_infLin k.1 u, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

theorem J_infHilbert_mem_IndKFin {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {u : IndHilbert n A hdim hwt} (hu : u ∈ IndKFin n A hdim hwt) :
    J_infHilbert u ∈ IndKFin n A hdim hwt := by
  classical
  have : FiniteDimensional ℂ (kOrbitSpan u) := hu
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := kOrbitSpan u)
  let t : Finset (IndHilbert n A hdim hwt) := s.image fun x => J_infHilbert x.1
  have hle : kOrbitSpan (J_infHilbert u) ≤ Submodule.span ℂ (t : Set (IndHilbert n A hdim hwt)) := by
    unfold kOrbitSpan
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← J_infHilbert_R_infLin]
    have hgen : ∀ y : kOrbitSpan u, y ∈ Submodule.span ℂ (s : Set (kOrbitSpan u)) →
        J_infHilbert y.1 ∈ Submodule.span ℂ (t : Set (IndHilbert n A hdim hwt)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | zero =>
        change J_infHilbert (0 : IndHilbert n A hdim hwt) ∈ _
        rw [J_infHilbert_zero]
        exact Submodule.zero_mem _
      | add x z _ _ ihx ihz =>
        change J_infHilbert (x.1 + z.1) ∈ _
        rw [J_infHilbert_add]
        exact Submodule.add_mem _ ihx ihz
      | smul c x _ ihx =>
        change J_infHilbert (c • x.1) ∈ _
        rw [J_infHilbert_smul]
        exact Submodule.smul_mem _ _ ihx
    exact hgen ⟨IndHilbert.R_infLin k.1 u, Submodule.subset_span ⟨k, rfl⟩⟩ (by
      rw [hs]
      exact Submodule.mem_top)
  have : FiniteDimensional ℂ (Submodule.span ℂ (t : Set (IndHilbert n A hdim hwt))) :=
    FiniteDimensional.span_of_finite ℂ t.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

def indKFinKAct (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (k : Ksub n) :
    IndKFin n A hdim hwt →ₗ[ℂ] IndKFin n A hdim hwt where
  toFun u := ⟨IndHilbert.R_infLin k.1 u.1, R_infLin_mem_IndKFin k u.2⟩
  map_add' u v := Subtype.ext (map_add (IndHilbert.R_infLin k.1) u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul (IndHilbert.R_infLin k.1) c u.1)

def indKFinGAct (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (X : MatG n) :
    IndKFin n A hdim hwt →ₗ[ℂ] IndKFin n A hdim hwt where
  toFun u := ⟨lieInfHilbert X u.1, lieInfHilbert_mem_IndKFin X u.2⟩
  map_add' u v := Subtype.ext (map_add (lieInfHilbert X) u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul (lieInfHilbert X) c u.1)

def indGKModule (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    ArchKFinite.UnitaryGKModule (Ksub n) (MatG n) (IndKFin n A hdim hwt) where
  kAct := indKFinKAct A hdim hwt
  kAct_one u := Subtype.ext (IndHilbert.R_infLin_one u.1)
  kAct_mul k₁ k₂ u := Subtype.ext (IndHilbert.R_infLin_mul k₁.1 k₂.1 u.1)
  kAct_unitary k u v := IndHilbert.inner_R_infLin k.1 u.1 v.1
  kFinite u := by
    have : FiniteDimensional ℂ (kOrbitSpan u.1) := u.2
    let S := Submodule.span ℂ (Set.range fun k : Ksub n => indKFinKAct A hdim hwt k u)
    let ι : S →ₗ[ℂ] kOrbitSpan u.1 :=
      { toFun := fun x =>
          ⟨x.1.1, by
            rcases x with ⟨y, hy⟩
            induction hy using Submodule.span_induction with
            | mem z hz =>
              obtain ⟨k, rfl⟩ := hz
              exact Submodule.subset_span ⟨k, rfl⟩
            | zero => exact Submodule.zero_mem _
            | add y₁ y₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
            | smul c y₁ _ ih₁ => exact Submodule.smul_mem _ c ih₁⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hinj : Function.Injective ι := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : kOrbitSpan u.1 => z.1) h))
    exact FiniteDimensional.of_injective ι hinj
  gAct := indKFinGAct A hdim hwt
  gAct_skew X u v := by
    change innerInf v.1.val (lieInf X u.1.val) + innerInf (lieInf X v.1.val) u.1.val = 0
    rw [add_comm]
    exact innerInf_lieInf_skew hwt X v.1.val u.1.val

def indJInv (n : ℕ) (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    ArchBruhat.AntiunitaryGKInvolution (indGKModule n A hdim hwt) where
  toFun u := ⟨J_infHilbert u.1, J_infHilbert_mem_IndKFin u.2⟩
  map_add' u v := Subtype.ext (J_infHilbert_add u.1 v.1)
  map_smul' c u := Subtype.ext (J_infHilbert_smul c u.1)
  involutive u := Subtype.ext (J_infHilbert_invol u.1)
  inner_map u v := by
    change innerInf (J_inf v.1.val) (J_inf u.1.val) = starRingEnd ℂ (innerInf v.1.val u.1.val)
    rw [innerInf_J_inf hwt v.1.val u.1.val, innerInf_conj_symm]
  kAct_map k u := Subtype.ext (J_infHilbert_R_infLin k.1 u.1)
  gAct_map X u := Subtype.ext (J_infHilbert_lieInfHilbert X u.1)

theorem casR_two_eq (V : GL (Fin n) ℝ → ℂ) :
    casR 2 V =
      ∑ r : Fin n, ∑ s : Fin n,
        R (Matrix.single r s (1 : ℝ)) (R (Matrix.single s r (1 : ℝ)) V) := by
  unfold casR
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun i => (i 0, i 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun i => by funext q; fin_cases q <;> rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.sum_equiv e _
    (fun p : Fin n × Fin n => R (Matrix.single p.1 p.2 (1 : ℝ)) (R (Matrix.single p.2 p.1 (1 : ℝ)) V))
    (fun i => by
      simp only [e, Equiv.coe_fn_mk, casWord, List.ofFn_succ, List.ofFn_zero, Rw]
      have h0 : finRotate 2 0 = 1 := by decide
      have h1 : finRotate 2 1 = 0 := by decide
      simp [h0, h1]), Fintype.sum_prod_type]

theorem lieInf_casimir_two {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (f : IndSmooth n A hdim) :
    (∑ r : Fin n, ∑ s : Fin n,
      lieInf (Matrix.single r s (1 : ℝ)) (lieInf (Matrix.single s r (1 : ℝ)) f)) =
      ArchModel.hcScalar n 2 (A.flatMap WeilBlock.weights) • f := by
  apply embedPS_injective hwt
  rw [_root_.map_sum, map_smul, ← casR_embedPS_hcScalar hexp f (by norm_num : 1 ≤ 2), casR_two_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [embedPS_lieInf, embedPS_lieInf]

theorem indGKModule_casimir_two (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (u : IndKFin n A hdim hwt) :
    (∑ r : Fin n, ∑ s : Fin n,
      (indGKModule n A hdim hwt).gAct (Matrix.single r s (1 : ℝ))
        ((indGKModule n A hdim hwt).gAct (Matrix.single s r (1 : ℝ)) u)) =
      ArchModel.hcScalar n 2 (A.flatMap WeilBlock.weights) • u := by
  apply Subtype.ext
  apply indHilbert_ext
  have hsum : ∀ (S : Finset (Fin n)) (F : Fin n → IndKFin n A hdim hwt),
      ((∑ i ∈ S, F i).1 : IndHilbert n A hdim hwt).val = ∑ i ∈ S, ((F i).1 : IndHilbert n A hdim hwt).val := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  change ((∑ r : Fin n, ∑ s : Fin n,
      (indGKModule n A hdim hwt).gAct (Matrix.single r s (1 : ℝ))
        ((indGKModule n A hdim hwt).gAct (Matrix.single s r (1 : ℝ)) u)).1 :
      IndHilbert n A hdim hwt).val =
    ArchModel.hcScalar n 2 (A.flatMap WeilBlock.weights) • u.1.val
  rw [hsum]
  have hinner : ∀ r : Fin n,
      ((∑ s : Fin n,
        (indGKModule n A hdim hwt).gAct (Matrix.single r s (1 : ℝ))
          ((indGKModule n A hdim hwt).gAct (Matrix.single s r (1 : ℝ)) u)).1 :
        IndHilbert n A hdim hwt).val =
      ∑ s : Fin n,
        lieInf (Matrix.single r s (1 : ℝ)) (lieInf (Matrix.single s r (1 : ℝ)) u.1.val) :=
    fun r => hsum Finset.univ _
  simp_rw [hinner]
  exact lieInf_casimir_two hexp hwt u.1.val

end IndKFiniteModule

section BorelBridgeAndEvalK

variable {n : ℕ}

theorem nuPaired_im_eq_zero {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (i : Fin n) :
    (nuPaired A hdim i).im = 0 := by
  let e := ArchModel.blockEquiv (blockDim A) (sum_blockDim hdim)
  let p := e.symm i
  have hi : i = e p := (e.apply_symm_apply i).symm
  rw [hi, nuPaired_blockEquiv]
  have he := hexp _ (List.get_mem A p.1)
  cases hb : A.get p.1 with
  | one t b =>
    rw [hb] at he
    simp only [WeilBlock.exponent] at he
    simp [he]
  | two k t =>
    rw [hb] at he
    simp only [WeilBlock.exponent] at he
    split_ifs <;> simp [he]

theorem nuPaired_eq_ofReal {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (i : Fin n) :
    nuPaired A hdim i = ((nuPaired A hdim i).re : ℂ) :=
  Complex.ext rfl (by simp [nuPaired_im_eq_zero hexp i])

def borelExpPos (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) : Fin n → ℝ :=
  fun i => (nuPaired A hdim i).re + ((n : ℝ) - 1 - 2 * (i.val : ℝ)) / 2

def borelExpNeg (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) : Fin n → ℝ :=
  fun i => -(nuPaired A hdim i).re + ((n : ℝ) - 1 - 2 * (i.val : ℝ)) / 2

def borelSignExp (A : List WeilBlock) : Fin n → ℕ :=
  fun i => realWeight A i.val

theorem borelExpPos_add_borelExpNeg (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (i : Fin n) :
    borelExpPos A hdim i + borelExpNeg A hdim i = (n : ℝ) - 1 - 2 * (i.val : ℝ) := by
  unfold borelExpPos borelExpNeg
  ring

def borelFiberPos (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) :
    ArchBruhat.SmoothFiberRep (ArchBruhat.borelBlk n) ℂ :=
  ArchBruhat.borelCharFiberRep (borelExpPos A hdim) (borelSignExp A)

def borelFiberNeg (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n) :
    ArchBruhat.SmoothFiberRep (ArchBruhat.borelBlk n) ℂ :=
  ArchBruhat.borelCharFiberRep (borelExpNeg A hdim) (borelSignExp A)

theorem realSgn_eq_sgnR {a : ℝ} (ha : a ≠ 0) :
    ArchBruhat.realSgn a = (ArchModel.sgnR a : ℂ) := by
  unfold ArchBruhat.realSgn ArchModel.sgnR
  rcases lt_or_gt_of_ne ha with h | h
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
    simp
  · rw [ite_eq_left h, ite_eq_left h]
    simp

theorem embedPS_borel_equiv {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0) (f : IndSmooth n A hdim)
    (p : ArchBruhat.Psub (ArchBruhat.borelBlk n)) (g : GL (Fin n) ℝ) :
    embedPS A hdim f (p.1 * g) = (borelFiberPos A hdim).act p (embedPS A hdim f g) := by
  have hd : ∀ i : Fin n, (p.1 : MatG n) i i ≠ 0 := ArchBruhat.borel_diag_ne_zero p
  let s : Fin n → ℝ := fun i => ArchModel.sgnR ((p.1 : MatG n) i i)
  have hs_sq : ∀ i : Fin n, s i * s i = 1 := fun i => sgnR_sq (hd i)
  have hdiag_sq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [hs_sq i]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  let u : GL (Fin n) ℝ := ⟨Matrix.diagonal s, Matrix.diagonal s, hdiag_sq, hdiag_sq⟩
  have huK : u ∈ Ksub n := by
    change (Matrix.diagonal s)ᵀ * Matrix.diagonal s = 1
    rw [Matrix.diagonal_transpose, hdiag_sq]
  let b : GL (Fin n) ℝ := u⁻¹ * p.1
  have hb_val : (b : MatG n) = Matrix.diagonal s * (p.1 : MatG n) := rfl
  have hb_diag : ∀ i : Fin n, (b : MatG n) i i = |(p.1 : MatG n) i i| := fun i => by
    rw [hb_val, Matrix.diagonal_mul]
    show ArchModel.sgnR ((p.1 : MatG n) i i) * (p.1 : MatG n) i i = |(p.1 : MatG n) i i|
    rw [ArchModel.sgnR_eq_abs_div (hd i), div_mul_cancel₀ _ (hd i)]
  have hb_mem : b ∈ Bsub n := by
    refine ⟨?_, fun i => by rw [hb_diag i]; exact abs_pos.mpr (hd i)⟩
    rw [hb_val]
    exact (Matrix.blockTriangular_diagonal s).mul p.2
  have hp_eq : p.1 = u * b := by simp [b]
  rw [hp_eq, mul_assoc, embedPS_sign f huK rfl (b * g), embedPS_B_exp hexp f hb_mem g, ← mul_assoc]
  change _ = (∏ i : Fin n,
      ((|(p.1 : MatG n) i i| ^ borelExpPos A hdim i : ℝ) : ℂ) *
        ArchBruhat.realSgn ((p.1 : MatG n) i i) ^ borelSignExp A i) *
      embedPS A hdim f g
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hb_diag i, nuPaired_eq_ofReal hexp i, realSgn_eq_sgnR (hd i)]
  have hpos : 0 < |(p.1 : MatG n) i i| := abs_pos.mpr (hd i)
  have hexp_eq : Complex.exp
      ((((nuPaired A hdim i).re : ℂ) + ((n : ℝ) - 1 - 2 * i.val) / 2) *
        Real.log |(p.1 : MatG n) i i|) =
      ((|(p.1 : MatG n) i i| ^ borelExpPos A hdim i : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
    congr 1
    unfold borelExpPos
    push_cast
    ring
  rw [hexp_eq]
  change (s i : ℂ) ^ realWeight A i.val *
      ((|(p.1 : MatG n) i i| ^ borelExpPos A hdim i : ℝ) : ℂ) =
    ((|(p.1 : MatG n) i i| ^ borelExpPos A hdim i : ℝ) : ℂ) *
      (s i : ℂ) ^ borelSignExp A i
  unfold borelSignExp
  ring

def toBorelInd (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    IndHilbert n A hdim hwt →ₗ[ℂ]
      ArchBruhat.IndSmooth (ArchBruhat.borelBlk n) (borelFiberPos A hdim) where
  toFun u := ⟨embedPS A hdim u.val, embedPS_smooth A hdim u.val,
    embedPS_borel_equiv hexp u.val⟩
  map_add' u v := Subtype.ext (map_add (embedPS A hdim) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (embedPS A hdim) c u.val)

theorem toBorelInd_injective (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    Function.Injective (toBorelInd A hdim hexp hwt) := by
  intro u v h
  exact indHilbert_ext (embedPS_injective hwt (congrArg Subtype.val h))

theorem toBorelInd_equiv (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (g : GL (Fin n) ℝ) (u : IndHilbert n A hdim hwt) :
    toBorelInd A hdim hexp hwt (IndHilbert.R_infLin g u) =
      ArchBruhat.indRshift g (toBorelInd A hdim hexp hwt u) := by
  apply Subtype.ext
  exact embedPS_R_inf A hdim g u.val

def toBorelIndKFin (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    IndKFin n A hdim hwt →ₗ[ℂ]
      ArchBruhat.IndSmooth (ArchBruhat.borelBlk n) (borelFiberPos A hdim) :=
  (toBorelInd A hdim hexp hwt).comp (IndKFin n A hdim hwt).subtype

theorem toBorelIndKFin_kAct (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (k : Ksub n) (u : IndKFin n A hdim hwt) :
    toBorelIndKFin A hdim hexp hwt ((indGKModule n A hdim hwt).kAct k u) =
      ArchBruhat.indRshift k.1 (toBorelIndKFin A hdim hexp hwt u) :=
  toBorelInd_equiv A hdim hexp hwt k.1 u.1

theorem borelFiberPos_whittaker_dim_le_one (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n) :
    Module.rank ℂ (ArchBruhat.ContWhittakerSpace (ArchBruhat.borelBlk n) (borelFiberPos A hdim)) ≤ 1 ∧
      Module.finrank ℂ
        (ArchBruhat.ContWhittakerSpace (ArchBruhat.borelBlk n) (borelFiberPos A hdim)) ≤ 1 :=
  ArchBruhat.borel_principalSeries_whittaker_dim_le_one (borelFiberPos A hdim)

theorem borelFiberPos_whittakerNeg_dim_le_one (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n) :
    Module.rank ℂ (ArchBruhat.ContWhittakerSpaceNeg (ArchBruhat.borelBlk n) (borelFiberPos A hdim)) ≤ 1 ∧
      Module.finrank ℂ
        (ArchBruhat.ContWhittakerSpaceNeg (ArchBruhat.borelBlk n) (borelFiberPos A hdim)) ≤ 1 := by
  rw [ArchBruhat.contWhittakerSpaceNeg_rank_eq, ArchBruhat.contWhittakerSpaceNeg_finrank_eq]
  exact borelFiberPos_whittaker_dim_le_one A hdim

theorem borelFiberNeg_whittaker_dim_le_one (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n) :
    Module.rank ℂ (ArchBruhat.ContWhittakerSpace (ArchBruhat.borelBlk n) (borelFiberNeg A hdim)) ≤ 1 ∧
      Module.finrank ℂ
        (ArchBruhat.ContWhittakerSpace (ArchBruhat.borelBlk n) (borelFiberNeg A hdim)) ≤ 1 :=
  ArchBruhat.borel_principalSeries_whittaker_dim_le_one (borelFiberNeg A hdim)

theorem borelFiberNeg_whittakerNeg_dim_le_one (A : List WeilBlock)
    (hdim : (A.map WeilBlock.dim).sum = n) :
    Module.rank ℂ (ArchBruhat.ContWhittakerSpaceNeg (ArchBruhat.borelBlk n) (borelFiberNeg A hdim)) ≤ 1 ∧
      Module.finrank ℂ
        (ArchBruhat.ContWhittakerSpaceNeg (ArchBruhat.borelBlk n) (borelFiberNeg A hdim)) ≤ 1 := by
  rw [ArchBruhat.contWhittakerSpaceNeg_rank_eq, ArchBruhat.contWhittakerSpaceNeg_finrank_eq]
  exact borelFiberNeg_whittaker_dim_le_one A hdim

def evalK (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    IndKFin n A hdim hwt →ₗ[ℂ] (Ksub n → ℂ) where
  toFun u k := embedPS A hdim u.1.val k.1
  map_add' u v := by
    funext k
    change embedPS A hdim (u.1.val + v.1.val) k.1 = _
    rw [map_add]
    rfl
  map_smul' c u := by
    funext k
    change embedPS A hdim (c • u.1.val) k.1 = _
    rw [map_smul]
    rfl

theorem evalK_kAct (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (k : Ksub n) (u : IndKFin n A hdim hwt) (k' : Ksub n) :
    evalK A hdim hwt ((indGKModule n A hdim hwt).kAct k u) k' =
      evalK A hdim hwt u (k' * k) := by
  change embedPS A hdim (R_inf k.1 u.1.val) k'.1 = embedPS A hdim u.1.val (k'.1 * k.1)
  rw [embedPS_R_inf]
  rfl

theorem evalK_injective {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    Function.Injective (evalK A hdim hwt) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply Subtype.ext
  apply indHilbert_ext
  apply embedPS_injective hwt
  change embedPS A hdim u.1.val = embedPS A hdim 0
  rw [map_zero]
  funext g
  conv_lhs => rw [split_real g]
  rw [embedPS_B hexp u.1.val (tri_mem g) (ort g)]
  have hk : embedPS A hdim u.1.val (ort g) = 0 := congrFun hu ⟨ort g, ort_mem g⟩
  rw [hk, mul_zero]
  rfl

theorem indGKModule_isKAdmissible (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    (indGKModule n A hdim hwt).IsKAdmissible := by
  let m := indGKModule n A hdim hwt
  intro S hS
  have hSfd : FiniteDimensional ℂ S := by
    obtain ⟨x₀, hx₀S, hx₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.2.1
    let W := Submodule.span ℂ (Set.range fun k : Ksub n => m.kAct k x₀)
    have hWK : m.IsKSubmodule W := by
      intro k y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k', rfl⟩ := hz
        rw [← m.kAct_mul]
        exact Submodule.subset_span ⟨k * k', rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y₁ _ ih₁ => rw [map_smul]; exact Submodule.smul_mem _ c ih₁
    have hWS : W ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hS.1 k x₀ hx₀S
    have hWne : W ≠ ⊥ := by
      intro hbot
      have hmem : x₀ ∈ W := Submodule.subset_span ⟨1, m.kAct_one x₀⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx₀ne hmem
    rcases hS.2.2 W hWK hWS with hbot | rfl
    · exact absurd hbot hWne
    · exact m.kFinite x₀
  let HomK : Submodule ℂ (S →ₗ[ℂ] IndKFin n A hdim hwt) :=
    { carrier := {f | ∀ (k : Ksub n) (x : S) (hx : m.kAct k x.1 ∈ S),
        f ⟨m.kAct k x.1, hx⟩ = m.kAct k (f x)}
      add_mem' {f₁ f₂} h₁ h₂ k x hx := by
        simp only [LinearMap.add_apply, h₁ k x hx, h₂ k x hx, map_add]
      zero_mem' k x hx := by simp
      smul_mem' c {f} hf k x hx := by
        simp only [LinearMap.smul_apply, hf k x hx, map_smul] }
  let Φ : HomK →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
    { toFun := fun f =>
        { toFun := fun x => evalK A hdim hwt (f.1 x) 1
          map_add' := fun x y => by simp [map_add]
          map_smul' := fun c x => by simp [map_smul] }
      map_add' := fun f₁ f₂ => by ext x; simp [map_add]
      map_smul' := fun c f => by ext x; simp [map_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    ext1 x
    apply evalK_injective hexp hwt
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero]
    funext k
    have hk1 : evalK A hdim hwt (f.1 x) k = evalK A hdim hwt (m.kAct k (f.1 x)) 1 := by
      rw [evalK_kAct, one_mul]
    rw [hk1, ← f.2 k x (hS.1 k x.1 x.2)]
    exact LinearMap.congr_fun hf ⟨m.kAct k x.1, hS.1 k x.1 x.2⟩
  have hHomK_fd : FiniteDimensional ℂ HomK := FiniteDimensional.of_injective Φ hΦ_inj
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := HomK)
  let big : Submodule ℂ (IndKFin n A hdim hwt) :=
    s.sup fun f : HomK => LinearMap.range f.1
  have : FiniteDimensional ℂ big :=
    finiteDimensional_finset_sup s (fun f : HomK => LinearMap.range f.1)
      fun f _ => Module.Finite.range f.1
  have hle : m.isotypicSpan S ≤ big := by
    unfold ArchKFinite.UnitaryGKModule.isotypicSpan
    rw [Submodule.span_le]
    rintro y ⟨f, hf, x, rfl⟩
    have hgen : ∀ g : HomK, g ∈ Submodule.span ℂ (s : Set HomK) → g.1 x ∈ big := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem h hh =>
        exact Finset.le_sup (f := fun h : HomK => LinearMap.range h.1) hh ⟨x, rfl⟩
      | zero =>
        change (0 : IndKFin n A hdim hwt) ∈ big
        exact big.zero_mem
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        change g₁.1 x + g₂.1 x ∈ big
        exact big.add_mem ih₁ ih₂
      | smul c g₁ _ ih₁ =>
        change c • g₁.1 x ∈ big
        exact big.smul_mem c ih₁
    exact hgen ⟨f, hf⟩ (by
      rw [hs]
      exact Submodule.mem_top)
  exact Submodule.finiteDimensional_of_le hle

end BorelBridgeAndEvalK

section TensorGenuineBridge

variable {n : ℕ}

def embedPS_on_IndKFin (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    IndKFin n A hdim hwt →ₗ[ℂ] (GL (Fin n) ℝ → ℂ) where
  toFun u := embedPS A hdim u.1.val
  map_add' u v := map_add (embedPS A hdim) u.1.val v.1.val
  map_smul' c u := map_smul (embedPS A hdim) c u.1.val

theorem embedPS_on_IndKFin_apply (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) (u : IndKFin n A hdim hwt) :
    embedPS_on_IndKFin A hdim hwt u = embedPS A hdim u.1.val := rfl

theorem embedPS_on_IndKFin_injective (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k) :
    Function.Injective (embedPS_on_IndKFin A hdim hwt) := by
  intro u v h
  exact Subtype.ext (indHilbert_ext (embedPS_injective hwt h))

theorem embedPS_on_IndKFin_kAct (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (k : Ksub n) (u : IndKFin n A hdim hwt) :
    embedPS_on_IndKFin A hdim hwt ((indGKModule n A hdim hwt).kAct k u) =
      rTr k.1 (embedPS_on_IndKFin A hdim hwt u) :=
  embedPS_R_inf A hdim k.1 u.1.val

theorem embedPS_on_IndKFin_gAct (A : List WeilBlock) (hdim : (A.map WeilBlock.dim).sum = n)
    (hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k)
    (X : MatG n) (u : IndKFin n A hdim hwt) :
    embedPS_on_IndKFin A hdim hwt ((indGKModule n A hdim hwt).gAct X u) =
      Arch.R X (embedPS_on_IndKFin A hdim hwt u) :=
  embedPS_lieInf A hdim X u.1.val

def subFnImage {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) : Submodule ℂ (GL (Fin n) ℝ → ℂ) :=
  U.map (embedPS_on_IndKFin A hdim hwt)

theorem subFnImage_smooth {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    ∀ f ∈ subFnImage U, Arch.Smooth f := by
  rintro _ ⟨u, _, rfl⟩
  exact embedPS_smooth A hdim u.1.val

theorem subFnImage_kFinite {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    ∀ f ∈ subFnImage U, ArchKFinite f := by
  rintro _ ⟨u, _, rfl⟩
  have : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : Ksub n => (indGKModule n A hdim hwt).kAct k u)) :=
    (indGKModule n A hdim hwt).kFinite u
  have hle : ArchKspan (embedPS_on_IndKFin A hdim hwt u) ≤
      (Submodule.span ℂ (Set.range fun k : Ksub n => (indGKModule n A hdim hwt).kAct k u)).map
        (embedPS_on_IndKFin A hdim hwt) := by
    unfold ArchKspan
    rw [Submodule.span_le]
    rintro g ⟨k, hk, rfl⟩
    refine ⟨(indGKModule n A hdim hwt).kAct ⟨k, hk⟩ u,
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, ?_⟩
    exact embedPS_on_IndKFin_kAct A hdim hwt ⟨k, hk⟩ u
  exact Submodule.finiteDimensional_of_le hle

theorem subFnImage_admissible {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    ArchAdmissible (subFnImage U) := by
  intro E hE
  have : FiniteDimensional ℂ E := hE
  let res : archIsoSub (subFnImage U) E →ₗ[ℂ] E :=
    { toFun := fun f =>
        ⟨fun k : OrthogonalElement n => f.1 k.val, by
          have h1 := f.2.2 1
          simpa [rTr] using h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    obtain ⟨u, _, hu⟩ := f.2.1
    funext g
    rw [← hu]
    change embedPS A hdim u.1.val g = 0
    conv_lhs => rw [split_real g]
    rw [embedPS_B hexp u.1.val (tri_mem g) (ort g)]
    have hk : f.1 (ort g) = 0 :=
      congrFun (congrArg Subtype.val hf) ⟨ort g, ort_mem g⟩
    rw [← hu, embedPS_on_IndKFin_apply] at hk
    rw [hk, mul_zero]
  exact FiniteDimensional.of_injective res hres_inj

theorem subFnImage_modStable {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U) :
    ArchModStable (subFnImage U) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, huU, rfl⟩ k hk
    exact ⟨(indGKModule n A hdim hwt).kAct ⟨k, hk⟩ u, hU.1 ⟨k, hk⟩ u huU,
      embedPS_on_IndKFin_kAct A hdim hwt ⟨k, hk⟩ u⟩
  · rintro _ ⟨u, huU, rfl⟩ X
    exact ⟨(indGKModule n A hdim hwt).gAct X u, hU.2 X u huU,
      embedPS_on_IndKFin_gAct A hdim hwt X u⟩

theorem subFnImage_irred {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKIrreducible U) :
    ArchIrred (subFnImage U) := by
  refine ⟨?_, fun W hW hWle => ?_⟩
  · intro hbot
    obtain ⟨u, huU, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.2.1
    have hmem : embedPS_on_IndKFin A hdim hwt u ∈ subFnImage U := ⟨u, huU, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hune (embedPS_on_IndKFin_injective A hdim hwt (hmem.trans (map_zero _).symm))
  · let V : Submodule ℂ (IndKFin n A hdim hwt) := W.comap (embedPS_on_IndKFin A hdim hwt)
    have hVGK : (indGKModule n A hdim hwt).IsGKSubmodule V := by
      refine ⟨fun k v hv => ?_, fun X v hv => ?_⟩
      · change embedPS_on_IndKFin A hdim hwt ((indGKModule n A hdim hwt).kAct k v) ∈ W
        rw [embedPS_on_IndKFin_kAct]
        exact hW.1 _ hv k.1 k.2
      · change embedPS_on_IndKFin A hdim hwt ((indGKModule n A hdim hwt).gAct X v) ∈ W
        rw [embedPS_on_IndKFin_gAct]
        exact hW.2 _ hv X
    have hVU : V ≤ U := by
      intro v hv
      obtain ⟨u, huU, huv⟩ := hWle hv
      have heq : u = v := embedPS_on_IndKFin_injective A hdim hwt huv
      rwa [← heq]
    have hW_eq : W = V.map (embedPS_on_IndKFin A hdim hwt) := by
      ext f
      constructor
      · intro hfW
        obtain ⟨u, _, rfl⟩ := hWle hfW
        exact ⟨u, hfW, rfl⟩
      · rintro ⟨u, huV, rfl⟩
        exact huV
    rcases hU.2.2 V hVGK hVU with hbot | htop
    · left
      rw [hW_eq, hbot, Submodule.map_bot]
    · right
      rw [hW_eq, htop]
      rfl

def subFnImageEquiv {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    U ≃ₗ[ℂ] subFnImage U :=
  LinearEquiv.ofInjective
    ((embedPS_on_IndKFin A hdim hwt).comp U.subtype)
    ((embedPS_on_IndKFin_injective A hdim hwt).comp Subtype.val_injective) |>.trans
    (LinearEquiv.ofEq _ _ (by
      ext f
      simp [subFnImage, LinearMap.mem_range]))

def subFnImageToHilbert {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    subFnImage U →ₗ[ℂ] IndHilbert n A hdim hwt :=
  ((IndKFin n A hdim hwt).subtype.comp U.subtype).comp (subFnImageEquiv U).symm.toLinearMap

theorem embedPS_subFnImageToHilbert {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) (f : subFnImage U) :
    embedPS A hdim (subFnImageToHilbert U f).val = f.1 := by
  have h := congrArg Subtype.val ((subFnImageEquiv U).apply_symm_apply f)
  exact h

theorem subFnImageToHilbert_injective {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    Function.Injective (subFnImageToHilbert U) :=
  (Subtype.val_injective.comp Subtype.val_injective).comp (subFnImageEquiv U).symm.injective

theorem subFnImageToHilbert_rTr {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U)
    (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (f : subFnImage U) :
    IndHilbert.R_infLin k (subFnImageToHilbert U f) =
      subFnImageToHilbert U ⟨rTr k f.1, (subFnImage_modStable hU).1 f.1 f.2 k hk⟩ := by
  apply indHilbert_ext
  apply embedPS_injective hwt
  change embedPS A hdim (R_inf k (subFnImageToHilbert U f).val) =
    embedPS A hdim (subFnImageToHilbert U ⟨rTr k f.1, (subFnImage_modStable hU).1 f.1 f.2 k hk⟩).val
  rw [embedPS_R_inf, embedPS_subFnImageToHilbert, embedPS_subFnImageToHilbert]

theorem subFnImageToHilbert_R {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U)
    (X : MatG n) (f : subFnImage U) :
    (⟨lieInf X (subFnImageToHilbert U f).val⟩ : IndHilbert n A hdim hwt) =
      subFnImageToHilbert U ⟨Arch.R X f.1, (subFnImage_modStable hU).2 f.1 f.2 X⟩ := by
  apply indHilbert_ext
  apply embedPS_injective hwt
  change embedPS A hdim (lieInf X (subFnImageToHilbert U f).val) =
    embedPS A hdim (subFnImageToHilbert U ⟨Arch.R X f.1, (subFnImage_modStable hU).2 f.1 f.2 X⟩).val
  rw [embedPS_lieInf, embedPS_subFnImageToHilbert, embedPS_subFnImageToHilbert]

def archTemperedDataOfSub {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U) :
    ArchTemperedData (subFnImage U) (subFnImage_modStable hU) (IndHilbert n A hdim hwt) where
  ι := subFnImageToHilbert U
  ι_inj := subFnImageToHilbert_injective U
  ρ := IndHilbert.R_infLin
  ρ_one := IndHilbert.R_infLin_one
  ρ_mul := IndHilbert.R_infLin_mul
  ρ_norm := IndHilbert.norm_R_infLin
  ρ_cont := IndHilbert.continuous_R_infLin
  ρ_K k hk f := subFnImageToHilbert_rTr hU k hk f
  ρ_lie X f := by
    rw [← subFnImageToHilbert_R hU X f]
    exact IndHilbert.hasDerivAt_R_infLin X (subFnImageToHilbert U f)
  ρ_center z hz := by
    rcases hz with ⟨a, ha, hza⟩
    refine ⟨(ArchModel.sgnR a : ℂ) ^ (A.map WeilBlock.detSign).sum, ?_, fun x => ?_⟩
    · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sgnR_abs ha, one_pow]
    · exact indHilbert_ext (R_inf_scalar ha hza x.val)
  matrixCoeff_bound := IndHilbert.norm_inner_R_infLin_bound

def archSelfDualDataOfSub {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKSubmodule U)
    (hUJ : (indJInv n A hdim hwt).mapSubmodule U = U) :
    ArchSelfDualData (subFnImage U) (subFnImage_modStable hU) where
  Binf :=
    { toFun := fun f₁ =>
        { toFun := fun f₂ => B_inf (subFnImageToHilbert U f₁).val (subFnImageToHilbert U f₂).val
          map_add' := fun f₂ f₃ => by
            rw [map_add]
            exact B_inf_add_right hwt _ _ _
          map_smul' := fun c f₂ => by
            rw [map_smul]
            exact B_inf_smul_right c _ _ }
      map_add' := fun f₁ f₂ => by
        ext f₃
        change B_inf (subFnImageToHilbert U (f₁ + f₂)).val _ = _
        rw [map_add]
        exact B_inf_add_left hwt _ _ _
      map_smul' := fun c f₁ => by
        ext f₂
        change B_inf (subFnImageToHilbert U (c • f₁)).val _ = _
        rw [map_smul]
        exact B_inf_smul_left c _ _ }
  nondeg_left f hf := by
    let u : U := (subFnImageEquiv U).symm f
    have huJ : (indJInv n A hdim hwt).toFun u.1 ∈ U := by
      have hmem := (indJInv n A hdim hwt).map_mem_mapSubmodule u.2
      rwa [hUJ] at hmem
    let f' : subFnImage U := subFnImageEquiv U ⟨(indJInv n A hdim hwt).toFun u.1, huJ⟩
    refine ⟨f', ?_⟩
    have hf_val : (subFnImageToHilbert U f).val = u.1.1.val := rfl
    have hf'_val : (subFnImageToHilbert U f').val = J_inf u.1.1.val := by
      change ((subFnImageEquiv U).symm f').1.1.val = J_inf u.1.1.val
      rw [LinearEquiv.symm_apply_apply]
      rfl
    change B_inf (subFnImageToHilbert U f).val (subFnImageToHilbert U f').val ≠ 0
    rw [hf_val, hf'_val, B_inf, J_inf_invol]
    intro h0
    have hval0 : u.1.1.val = 0 := (innerInf_self_eq_zero_iff hwt u.1.1.val).mp h0
    have hu0 : u = 0 := Subtype.ext (Subtype.ext (indHilbert_ext hval0))
    have hf0 : f = 0 := by
      have h1 : subFnImageEquiv U u = subFnImageEquiv U 0 := congrArg (subFnImageEquiv U) hu0
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at h1
      exact h1
    exact hf hf0
  equiv_K k hk f₁ f₂ := by
    change B_inf (subFnImageToHilbert U ⟨rTr k f₁.1, _⟩).val
        (subFnImageToHilbert U ⟨rTr k f₂.1, _⟩).val =
      B_inf (subFnImageToHilbert U f₁).val (subFnImageToHilbert U f₂).val
    rw [← subFnImageToHilbert_rTr hU k hk f₁, ← subFnImageToHilbert_rTr hU k hk f₂]
    exact B_inf_invariant hwt k (subFnImageToHilbert U f₁).val (subFnImageToHilbert U f₂).val
  equiv_lie X f₁ f₂ := by
    change B_inf (subFnImageToHilbert U ⟨Arch.R X f₁.1, _⟩).val (subFnImageToHilbert U f₂).val +
        B_inf (subFnImageToHilbert U f₁).val (subFnImageToHilbert U ⟨Arch.R X f₂.1, _⟩).val = 0
    rw [← subFnImageToHilbert_R hU X f₁, ← subFnImageToHilbert_R hU X f₂]
    exact B_inf_lieInf_inv hwt X (subFnImageToHilbert U f₁).val (subFnImageToHilbert U f₂).val

theorem subFnImage_casR {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (hexp : ∀ b ∈ A, b.exponent = 0)
    (U : Submodule ℂ (IndKFin n A hdim hwt))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ f ∈ subFnImage U,
      Arch.casR k f = ArchModel.hcScalar n k (A.flatMap WeilBlock.weights) • f := by
  rintro _ ⟨u, _, rfl⟩
  exact casR_embedPS_hcScalar hexp u.1.val hk

theorem subFnImage_central_trivial {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (hcent : (A.map WeilBlock.detSign).sum % 2 = 0)
    (U : Submodule ℂ (IndKFin n A hdim hwt))
    (z : ℝˣ) (x : GL (Fin n) ℝ)
    (hx : (x : MatG n) = Matrix.scalar (Fin n) (z : ℝ)) :
    ∀ f ∈ subFnImage U, rTr x f = f := by
  rintro _ ⟨u, _, rfl⟩
  exact embedPS_rTr_scalar_trivial hcent z x hx u.1.val

theorem subFnImage_tensorGenuine_bundle {A : List WeilBlock}
    {hdim : (A.map WeilBlock.dim).sum = n}
    (hexp : ∀ b ∈ A, b.exponent = 0)
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    {U : Submodule ℂ (IndKFin n A hdim hwt)}
    (hU : (indGKModule n A hdim hwt).IsGKIrreducible U)
    (hUJ : (indJInv n A hdim hwt).mapSubmodule U = U) :
    let M₀ := subFnImage U
    (∀ f ∈ M₀, Arch.Smooth f) ∧
    (∀ f ∈ M₀, ArchKFinite f) ∧
    ArchAdmissible M₀ ∧
    ArchModStable M₀ ∧
    ArchIrred M₀ ∧
    Nonempty (ArchTemperedData M₀ (subFnImage_modStable hU.1) (IndHilbert n A hdim hwt)) ∧
    Nonempty (ArchSelfDualData M₀ (subFnImage_modStable hU.1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ f ∈ M₀,
      Arch.casR k f = ArchModel.hcScalar n k (A.flatMap WeilBlock.weights) • f) ∧
    ((A.map WeilBlock.detSign).sum % 2 = 0 →
      ∀ (z : ℝˣ) (x : GL (Fin n) ℝ),
        (x : MatG n) = Matrix.scalar (Fin n) (z : ℝ) →
        ∀ f ∈ M₀, rTr x f = f) :=
  ⟨subFnImage_smooth U,
    subFnImage_kFinite U,
    subFnImage_admissible hexp U,
    subFnImage_modStable hU.1,
    subFnImage_irred hU,
    ⟨archTemperedDataOfSub hU.1⟩,
    ⟨archSelfDualDataOfSub hU.1 hUJ⟩,
    fun k hk => subFnImage_casR hexp U k hk,
    fun hcent z x hx => subFnImage_central_trivial hcent U z x hx⟩

end TensorGenuineBridge

end Selberg.Induction.ArchIndGK
