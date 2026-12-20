module

public import SelbergOrthogonality.Automorphic.Cusp.HeckeComm
public import SelbergOrthogonality.Automorphic.Reduce.HCFin

@[expose] public section

noncomputable section

open Filter Finset

namespace Selberg.Automorphic.Cusp

open Selberg Selberg.Automorphic.Reduce

variable {n : ℕ}

theorem lieDeriv_rightFinite (X : Matrix (Fin n) (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles)
    (φ : Fn n) : lieDeriv X (rightFinite h φ) = rightFinite h (lieDeriv X φ) := rfl

def FinComm (h : GL (Fin n) FiniteAdeles) (T : Fn n → Fn n) : Prop :=
  ∀ ψ, T (rightFinite h ψ) = rightFinite h (T ψ)

theorem finComm_foldr (h : GL (Fin n) FiniteAdeles) :
    ∀ L : List (Fn n → Fn n), (∀ D ∈ L, FinComm h D) →
      FinComm h (L.foldr (fun D acc => D ∘ acc) id)
  | [], _ => fun _ => rfl
  | D :: L, hL => fun ψ => by
    simp only [List.foldr_cons, Function.comp_apply]
    rw [finComm_foldr h L (fun D' hD' => hL D' (List.mem_cons_of_mem _ hD')) ψ,
      hL D List.mem_cons_self]

theorem finComm_sum (h : GL (Fin n) FiniteAdeles) {ι : Type*} (s : Finset ι)
    {T : ι → Fn n → Fn n} (hT : ∀ i ∈ s, FinComm h (T i)) :
    FinComm h fun φ => ∑ i ∈ s, T i φ := fun ψ => by
  simp only
  rw [rightFinite_sum]
  exact Finset.sum_congr rfl fun i hi => hT i hi ψ

theorem finComm_casimir (h : GL (Fin n) FiniteAdeles) (k : ℕ) : FinComm h (casimir (n := n) k) := by
  unfold casimir
  refine finComm_sum h _ fun i _ => finComm_foldr h _ fun D hD => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hD
  exact fun ψ => lieDeriv_rightFinite _ h ψ

theorem finComm_kcas (h : GL (Fin n) FiniteAdeles) : FinComm h (kcas (n := n)) := by
  unfold kcas
  refine finComm_sum h _ fun a _ => finComm_sum h _ fun b _ => fun ψ => ?_
  rw [lieDeriv_rightFinite, lieDeriv_rightFinite]

theorem finComm_iterate {h : GL (Fin n) FiniteAdeles} {T : Fn n → Fn n} (hT : FinComm h T) :
    ∀ i : ℕ, FinComm h T^[i]
  | 0 => fun _ => rfl
  | i + 1 => fun ψ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT, finComm_iterate hT i]

theorem finComm_polyAct {h : GL (Fin n) FiniteAdeles} {T : Fn n → Fn n} (hT : FinComm h T)
    (P : Polynomial ℂ) : FinComm h (polyAct P T) := fun ψ => by
  unfold polyAct Polynomial.sum
  rw [rightFinite_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only
  rw [finComm_iterate hT i, rightFinite_smul]

structure VLin (V : Submodule ℂ (Fn n)) (T : Fn n → Fn n) : Prop where
  mem : ∀ φ ∈ V, T φ ∈ V
  add : ∀ φ ∈ V, ∀ ψ ∈ V, T (φ + ψ) = T φ + T ψ
  smul : ∀ (c : ℂ), ∀ φ ∈ V, T (c • φ) = c • T φ

section VLin

variable {V : Submodule ℂ (Fn n)}

theorem VLin.zero {T : Fn n → Fn n} (hT : VLin V T) : T 0 = 0 := by
  have := hT.smul 0 0 V.zero_mem
  rwa [zero_smul, zero_smul] at this

theorem VLin.sum_apply {T : Fn n → Fn n} (hT : VLin V T) {ι : Type*} (s : Finset ι)
    {f : ι → Fn n} (hf : ∀ i ∈ s, f i ∈ V) : T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      hT.add _ (hf j (Finset.mem_insert_self j s)) _
        (V.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem vLin_id : VLin V id := ⟨fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem VLin.comp {S T : Fn n → Fn n} (hS : VLin V S) (hT : VLin V T) : VLin V (S ∘ T) :=
  ⟨fun φ hφ => hS.mem _ (hT.mem φ hφ),
    fun φ hφ ψ hψ => by
      simp only [Function.comp_apply]
      rw [hT.add φ hφ ψ hψ, hS.add _ (hT.mem φ hφ) _ (hT.mem ψ hψ)],
    fun c φ hφ => by
      simp only [Function.comp_apply]
      rw [hT.smul c φ hφ, hS.smul c _ (hT.mem φ hφ)]⟩

theorem vLin_sum {ι : Type*} (s : Finset ι) {T : ι → Fn n → Fn n} (hT : ∀ i ∈ s, VLin V (T i)) :
    VLin V fun φ => ∑ i ∈ s, T i φ :=
  ⟨fun φ hφ => V.sum_mem fun i hi => (hT i hi).mem φ hφ,
    fun φ hφ ψ hψ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => (hT i hi).add φ hφ ψ hψ,
    fun c φ hφ => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => (hT i hi).smul c φ hφ⟩

theorem vLin_foldr : ∀ L : List (Fn n → Fn n), (∀ D ∈ L, VLin V D) →
    VLin V (L.foldr (fun D acc => D ∘ acc) id)
  | [], _ => vLin_id
  | D :: L, hL => (hL D List.mem_cons_self).comp
      (vLin_foldr L fun D' hD' => hL D' (List.mem_cons_of_mem _ hD'))

theorem VLin.iterate {T : Fn n → Fn n} (hT : VLin V T) : ∀ i : ℕ, VLin V T^[i]
  | 0 => vLin_id
  | i + 1 => by
    rw [Function.iterate_succ]
    exact (hT.iterate i).comp hT

theorem VLin.polyAct {T : Fn n → Fn n} (hT : VLin V T) (P : Polynomial ℂ) :
    VLin V (polyAct P T) := by
  have e : Reduce.polyAct P T = fun φ => ∑ i ∈ P.support, (fun ψ => P.coeff i • T^[i] ψ) φ := by
    funext φ
    rfl
  rw [e]
  refine vLin_sum _ fun i _ => ⟨fun φ hφ => V.smul_mem _ ((hT.iterate i).mem φ hφ),
    fun φ hφ ψ hψ => by simp only [(hT.iterate i).add φ hφ ψ hψ, smul_add],
    fun c φ hφ => by simp only [(hT.iterate i).smul c φ hφ, smul_comm c]⟩

theorem vLin_lieDeriv (hs : ∀ φ ∈ V, LieSmooth φ)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V)
    (X : Matrix (Fin n) (Fin n) ℝ) : VLin V (lieDeriv X) :=
  ⟨fun φ hφ => hL φ hφ X, fun φ hφ ψ hψ => lieDeriv_add (hs φ hφ) (hs ψ hψ),
    fun c φ _ => lieDeriv_smul X c φ⟩

theorem vLin_casimir (hs : ∀ φ ∈ V, LieSmooth φ)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) (k : ℕ) :
    VLin V (casimir (n := n) k) := by
  have e : casimir (n := n) k = fun φ => ∑ i : Fin k → Fin n,
      ((List.ofFn fun r : Fin k => lieDeriv (Matrix.single (i r) (i (finRotate k r)) (1 : ℝ))).foldr
        (fun D acc => D ∘ acc) id) φ := rfl
  rw [e]
  refine vLin_sum _ fun i _ => vLin_foldr _ fun D hD => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hD
  exact vLin_lieDeriv hs hL _

theorem vLin_kcas (hs : ∀ φ ∈ V, LieSmooth φ)
    (hL : ∀ φ ∈ V, ∀ X : Matrix (Fin n) (Fin n) ℝ, lieDeriv X φ ∈ V) : VLin V (kcas (n := n)) := by
  have e : kcas (n := n) = fun φ => ∑ a : Fin n, (fun ψ => ∑ b : Fin n,
      (lieDeriv (skw a b) ∘ lieDeriv (skw a b)) ψ) φ := rfl
  rw [e]
  exact vLin_sum _ fun a _ => vLin_sum _ fun b _ =>
    (vLin_lieDeriv hs hL _).comp (vLin_lieDeriv hs hL _)

def kerSub (V : Submodule ℂ (Fn n)) {T : Fn n → Fn n} (hT : VLin V T) : Submodule ℂ (Fn n) where
  carrier := {φ | φ ∈ V ∧ T φ = 0}
  add_mem' {φ ψ} hφ hψ := ⟨V.add_mem hφ.1 hψ.1, by rw [hT.add φ hφ.1 ψ hψ.1, hφ.2, hψ.2, add_zero]⟩
  zero_mem' := ⟨V.zero_mem, hT.zero⟩
  smul_mem' c φ hφ := ⟨V.smul_mem c hφ.1, by
    show T (c • φ) = 0
    rw [hT.smul c φ hφ.1, hφ.2, smul_zero]⟩

end VLin

def invSub (U : Subgroup (GL (Fin n) FiniteAdeles)) : Submodule ℂ (Fn n) where
  carrier := {φ | ∀ u ∈ U, rightFinite u φ = φ}
  add_mem' {φ ψ} hφ hψ u hu := by rw [rightFinite_add, hφ u hu, hψ u hu]
  zero_mem' u _ := rightFinite_zero u
  smul_mem' c φ hφ u hu := by rw [rightFinite_smul, hφ u hu]

theorem exists_poly_of_orbit {T : Fn n → Fn n} {φ : Fn n} (E : Submodule ℂ (Fn n))
    [FiniteDimensional ℂ E] (h : ∀ i, T^[i] φ ∈ E) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ polyAct P T φ = 0 := by
  classical
  set d := Module.finrank ℂ E
  let f : Fin (d + 1) → E := fun i => ⟨T^[i] φ, h i⟩
  have hf : ¬ LinearIndependent ℂ f := fun hli => by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    exact absurd this (Nat.not_succ_le_self _)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hf
  let P : Polynomial ℂ := ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (g i)
  have hc : ∀ a : Fin (d + 1), P.coeff a = g a := fun a => by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun e => absurd (Fin.ext e) hb
    · simp
  have hdeg : P.natDegree < d + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.2)
  refine ⟨P, fun h0 => hi₀ (by rw [← hc i₀, h0, Polynomial.coeff_zero]), ?_⟩
  unfold polyAct
  rw [Polynomial.sum_over_range' P (f := fun i c => c • T^[i] φ) (fun _ => zero_smul ℂ _) (d + 1)
    hdeg,
    ← Fin.sum_univ_eq_sum_range (fun a => P.coeff a • T^[a] φ)]
  have := congrArg Subtype.val hg
  simp only [Submodule.coe_sum, Submodule.coe_smul, f, ZeroMemClass.coe_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by rw [hc a]

theorem iterate_mem {E : Submodule ℂ (Fn n)} {T : Fn n → Fn n} (hT : ∀ ψ ∈ E, T ψ ∈ E)
    {φ : Fn n} (hφ : φ ∈ E) : ∀ i : ℕ, T^[i] φ ∈ E
  | 0 => hφ
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact hT _ (iterate_mem hT hφ i)

theorem rightReal_kspan {χ : Fn n} {k : GL (Fin n) ℝ} (hk : IsOrthogonal k) {ψ : Fn n}
    (hψ : ψ ∈ kspan χ) : rightReal k ψ ∈ kspan χ := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k₀, hk₀, rfl⟩ := hx
    rw [rightReal_rightReal]
    exact Submodule.subset_span ⟨k * k₀, isOrthogonal_mul hk₀ hk, rfl⟩
  | zero => exact (kspan χ).zero_mem
  | add x y _ _ hx hy => exact (kspan χ).add_mem hx hy
  | smul a x _ hx => exact (kspan χ).smul_mem a hx

theorem mem_kspan {χ : Fn n} : χ ∈ kspan χ :=
  Submodule.subset_span ⟨1, by simp [IsOrthogonal], by
    funext g
    simp [rightReal]⟩

theorem kcas_mem_kspan {V : Submodule ℂ (Fn n)} (hA : ∀ φ ∈ V, IsAutomorphicForm φ) {χ : Fn n}
    (hle : kspan χ ≤ V) [FiniteDimensional ℂ (kspan χ)] {ψ : Fn n} (hψ : ψ ∈ kspan χ) :
    kcas ψ ∈ kspan χ := by
  have hskw : ∀ a b : Fin n, ∀ ψ ∈ kspan χ, lieDeriv (skw a b) ψ ∈ kspan χ := fun a b ψ hψ =>
    lieDeriv_mem_of_fd
      (fun ψ' hψ' t => rightReal_kspan (Reduce.isOrthogonal_expGL (skw_transpose a b) t) hψ') hψ
      (hA _ (hle hψ)).realSmooth.lieSmooth
  exact (kspan χ).sum_mem fun a _ => (kspan χ).sum_mem fun b _ => hskw a b _ (hskw a b _ hψ)

theorem casimir_two_one (ψ : Fn 1) : casimir 2 ψ = casimir 1 (casimir 1 ψ) := by
  rw [casimir_two]
  simp [casimir, List.ofFn_succ]

theorem exists_exact_eigen_of (hM5 : HCFinite n) (hn : 1 ≤ n) {V W : Submodule ℂ (Fn n)}
    (hVW : IsAutomorphicRep V W) (hc : ∀ φ ∈ V, IsCuspForm φ) {β : ℕ → Fin n → ℂ}
    (hβ : ∀ᶠ p in atTop, p.Prime → SatakeAt V W p (β p)) :
    ∃ φ ∈ V, φ ≠ 0 ∧ ∀ᶠ p in atTop, p.Prime → ExactAt φ p (β p) := by
  classical
  obtain ⟨hA, hSV, -, hlt, -⟩ := hVW
  obtain ⟨φ₀, hφ₀V, hφ₀W⟩ := IsConcreteLE.exists_of_lt hlt
  have hφ₀ := hA φ₀ hφ₀V
  obtain ⟨U₀, hU₀, hφ₀U⟩ := hφ₀.locallyConstant
  obtain ⟨W₀, hW₀fd, hφ₀W₀, hW₀⟩ := hφ₀.zFinite
  have := hW₀fd
  have : FiniteDimensional ℂ (kspan φ₀) := hφ₀.kFinite
  have hW1 : ∀ ψ ∈ W₀, casimir 1 ψ ∈ W₀ := hW₀ 1 le_rfl hn
  have hW2 : ∀ ψ ∈ W₀, casimir 2 ψ ∈ W₀ := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · intro ψ hψ
      rw [casimir_two_one]
      exact hW1 _ (hW1 _ hψ)
    · exact hW₀ 2 (by norm_num) h2
  have hkle : kspan φ₀ ≤ V := Submodule.span_le.mpr (by
    rintro _ ⟨k, hk, rfl⟩
    exact hSV.2.1 φ₀ hφ₀V k hk)
  obtain ⟨P₁, hP₁, e₁⟩ := exists_poly_of_orbit W₀ (iterate_mem hW1 hφ₀W₀)
  obtain ⟨P₂, hP₂, e₂⟩ := exists_poly_of_orbit W₀ (iterate_mem hW2 hφ₀W₀)
  obtain ⟨Q, hQ, e₃⟩ := exists_poly_of_orbit (kspan φ₀)
    (iterate_mem (fun ψ hψ => kcas_mem_kspan hA hkle hψ) mem_kspan)
  have hs : ∀ φ ∈ V, LieSmooth φ := fun φ hφ => (hA φ hφ).realSmooth.lieSmooth
  have L₁ := (vLin_casimir hs hSV.2.2 1).polyAct P₁
  have L₂ := (vLin_casimir hs hSV.2.2 2).polyAct P₂
  have L₃ := (vLin_kcas hs hSV.2.2).polyAct Q
  have C₁ : ∀ h : GL (Fin n) FiniteAdeles, FinComm h (polyAct P₁ (casimir (n := n) 1)) :=
    fun h => finComm_polyAct (finComm_casimir h 1) P₁
  have C₂ : ∀ h : GL (Fin n) FiniteAdeles, FinComm h (polyAct P₂ (casimir (n := n) 2)) :=
    fun h => finComm_polyAct (finComm_casimir h 2) P₂
  have C₃ : ∀ h : GL (Fin n) FiniteAdeles, FinComm h (polyAct Q (kcas (n := n))) :=
    fun h => finComm_polyAct (finComm_kcas h) Q
  let U : Subgroup (GL (Fin n) FiniteAdeles) := U₀ ⊓ Kf n
  have hUo : IsOpen (U : Set (GL (Fin n) FiniteAdeles)) := by
    rw [Subgroup.coe_inf]
    exact hU₀.inter isOpen_Kf
  let S : Submodule ℂ (Fn n) := invSub U ⊓ kerSub V L₁ ⊓ kerSub V L₂ ⊓ kerSub V L₃
  have hSV' : S ≤ V := fun φ hφ => hφ.2.1
  have hlev : ∀ φ ∈ S, LevelPoly U P₁ P₂ Q φ := fun φ hφ =>
    ⟨hφ.1.1.1, hφ.1.1.2.2, hφ.1.2.2, hφ.2.2⟩
  have : FiniteDimensional ℂ S := hM5 V hA hc hSV.2.2 U hUo P₁ P₂ Q hP₁ hP₂ hQ S hSV' hlev
  have hφ₀S : φ₀ ∈ S := ⟨⟨⟨fun u hu => hφ₀U u hu.1, hφ₀V, e₁⟩, hφ₀V, e₂⟩, hφ₀V, e₃⟩
  obtain ⟨N, hN0, hN⟩ := exists_level U₀ hU₀
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hβ
  have hKv : ∀ p, N + 1 ≤ p → ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      localMaximalCompact (n := n) v ⊆ (U₀ : Set (GL (Fin n) FiniteAdeles)) := by
    intro p hp v hv
    refine hN v ?_
    rw [hv, Ideal.mem_span_singleton]
    intro hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Int.natCast_dvd_natCast.mp hd)
    omega
  have hKU : ∀ p, N + 1 ≤ p → ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      localMaximalCompact (n := n) v ⊆ (U : Set (GL (Fin n) FiniteAdeles)) :=
    fun p hp v hv κ hκ => ⟨hKv p hp v hv hκ, localMaximalCompact_le_Kf v hκ⟩
  have hpoly : ∀ {T : Fn n → Fn n}, VLin V T → (∀ h, FinComm h T) →
      ∀ R : Finset (GL (Fin n) FiniteAdeles), ∀ φ ∈ V, T φ = 0 → T (heckeL R φ) = 0 := by
    intro T hT hC R φ hφ h0
    rw [heckeL_apply, hT.sum_apply R (fun r _ => hSV.1 φ hφ r)]
    exact Finset.sum_eq_zero fun r _ => by rw [hC r φ, h0, rightFinite_zero]
  have hHV : ∀ R : Finset (GL (Fin n) FiniteAdeles), ∀ φ ∈ V, heckeL R φ ∈ V := fun R φ hφ => by
    rw [heckeL_apply]
    exact V.sum_mem fun r _ => hSV.1 φ hφ r
  obtain ⟨φ, hφV, hφ0, hφ⟩ := exists_exact_of_space (P := max P₀ (N + 1))
    (fun p hp hpr => hP₀ p (le_of_max_le_left hp) hpr) S hSV' (fun h => hφ₀W (h hφ₀S))
    (fun p hp _ v hv φ hφ κ hκ => hφ.1.1.1 κ (hKU p (le_of_max_le_right hp) v hv hκ))
    (fun p hp _ v hv k _ _ R hR φ hφ =>
      ⟨⟨⟨heckeL_level hR (hKU p (le_of_max_le_right hp) v hv)
          (split_Kf (hKv p (le_of_max_le_right hp) v hv)) hφ.1.1.1,
        hHV R φ hφ.2.1, hpoly L₁ C₁ R φ hφ.2.1 hφ.1.1.2.2⟩,
        hHV R φ hφ.2.1, hpoly L₂ C₂ R φ hφ.2.1 hφ.1.2.2⟩,
        hHV R φ hφ.2.1, hpoly L₃ C₃ R φ hφ.2.1 hφ.2.2⟩)
    localHeckeComm
  exact ⟨φ, hφV, hφ0, eventually_atTop.mpr ⟨max P₀ (N + 1), hφ⟩⟩

end Selberg.Automorphic.Cusp
