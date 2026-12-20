module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

open Polynomial Module

namespace Selberg.Automorphic.Cusp

variable {T : Type*} [AddCommGroup T] [Module ℂ T] {Ξ : Type*}

def stab (Λ : Submodule ℂ (Ξ → T)) : Subalgebra ℂ (Module.End ℂ T) where
  carrier := {f | ∀ u ∈ Λ, (fun x => f (u x)) ∈ Λ}
  mul_mem' {f g} hf hg u hu := hf _ (hg u hu)
  one_mem' u hu := hu
  add_mem' {f g} hf hg u hu := Λ.add_mem (hf u hu) (hg u hu)
  zero_mem' u _ := Λ.zero_mem
  algebraMap_mem' c u hu := by
    convert Λ.smul_mem c hu using 1

theorem stab_apply {Λ : Submodule ℂ (Ξ → T)} {f : Module.End ℂ T} (hf : f ∈ stab Λ) {u : Ξ → T}
    (hu : u ∈ Λ) : (fun x => f (u x)) ∈ Λ := hf u hu

theorem fitting_step [FiniteDimensional ℂ T] (S : Module.End ℂ T) :
    ∃ (m : ℕ) (Q : Module.End ℂ T), Q ∈ Algebra.adjoin ℂ {S} ∧ S ^ m * (1 - Q * S) = 0 := by
  have hne : S.charpoly ≠ 0 := (LinearMap.charpoly_monic S).ne_zero
  obtain ⟨r, hr, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd S.charpoly hne 0
  rw [map_zero, sub_zero] at hr hdvd
  have h0 : r.coeff 0 ≠ 0 := fun h => hdvd (X_dvd_iff.mpr h)
  set m := rootMultiplicity 0 S.charpoly
  have hz : S ^ m * aeval S r = 0 := by
    have := LinearMap.aeval_self_charpoly S
    rw [hr, map_mul, map_pow, aeval_X] at this
    exact this
  have hrS : aeval S r = S * aeval S r.divX + algebraMap ℂ _ (r.coeff 0) := by
    conv_lhs => rw [← X_mul_divX_add r]
    rw [map_add, map_mul, aeval_X, aeval_C]
  refine ⟨m, -((r.coeff 0)⁻¹ • aeval S r.divX), ?_, ?_⟩
  · exact Subalgebra.neg_mem _ (Subalgebra.smul_mem _ (aeval_mem_adjoin_singleton ℂ S) _)
  · have hc : Commute (aeval S r.divX) S := by
      have e : aeval S (r.divX * X) = aeval S (X * r.divX) := by rw [mul_comm]
      rw [map_mul, map_mul, aeval_X] at e
      exact e
    have e : (1 : Module.End ℂ T) - -((r.coeff 0)⁻¹ • aeval S r.divX) * S =
        (r.coeff 0)⁻¹ • aeval S r := by
      rw [hrS, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ h0, one_smul,
        neg_mul, sub_neg_eq_add, smul_mul_assoc, hc.eq, add_comm]
    rw [e, mul_smul_comm, hz, smul_zero]

theorem exists_common_eigenvector [FiniteDimensional ℂ T] {ι : Type*} (b : ι → Module.End ℂ T)
    (hb : ∀ i j, Commute (b i) (b j)) :
    ∀ (N : ℕ) (U : Submodule ℂ T), Module.finrank ℂ U ≤ N → U ≠ ⊥ → (∀ i, ∀ t ∈ U, b i t ∈ U) →
      ∃ t ∈ U, t ≠ 0 ∧ ∀ i, ∃ μ : ℂ, b i t = μ • t
  | 0, U, hN, hU, _ => absurd (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hN)) hU
  | N + 1, U, hN, hU, hinv => by
    by_cases hs : ∀ i, ∃ μ : ℂ, ∀ t ∈ U, b i t = μ • t
    · obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      exact ⟨t, ht, ht0, fun i => by obtain ⟨μ, hμ⟩ := hs i; exact ⟨μ, hμ t ht⟩⟩
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((b i).restrict (hinv i))
      obtain ⟨⟨w, hwU⟩, hw⟩ := hμ.exists_hasEigenvector
      set U' : Submodule ℂ T := U ⊓ LinearMap.ker (b i - μ • 1) with hU'
      have hwU' : w ∈ U' := by
        refine ⟨hwU, ?_⟩
        have := congrArg Subtype.val hw.apply_eq_smul
        simp only [LinearMap.coe_restrict_apply, SetLike.val_smul] at this
        simp [this]
      have hw0 : w ≠ 0 := fun h => hw.2 (Subtype.ext h)
      have hU'0 : U' ≠ ⊥ := fun h => hw0 ((Submodule.mem_bot ℂ).mp (h ▸ hwU'))
      obtain ⟨t, htU, ht⟩ := hi μ
      have hlt : U' < U := by
        refine lt_of_le_of_ne inf_le_left fun e => ht ?_
        have h2 : t ∈ U' := e ▸ htU
        have h3 : (b i - μ • 1) t = 0 := h2.2
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h3
        exact h3
      have hfr : Module.finrank ℂ U' ≤ N := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨s, hs, hs0, hse⟩ := exists_common_eigenvector b hb N U' hfr hU'0 fun j s hs => by
        refine ⟨hinv j s hs.1, ?_⟩
        have h3 : (b i - μ • 1) s = 0 := hs.2
        show (b i - μ • 1) (b j s) = 0
        rw [← Module.End.mul_apply, ((hb j i).sub_right (Commute.smul_right (Commute.one_right _) μ)).symm.eq,
          Module.End.mul_apply, h3, map_zero]
      exact ⟨s, hs.1, hs0, hse⟩

theorem exists_eigen_levi [FiniteDimensional ℂ T] {ι κ : Type*} (a : ι → Module.End ℂ T)
    (d : κ → Module.End ℂ T) (haa : ∀ i j, Commute (a i) (a j)) (had : ∀ i k, Commute (a i) (d k))
    (hdd : ∀ k l, Commute (d k) (d l)) (c : κ → ℂ) (Λ ΛY : Submodule ℂ (Ξ → T))
    (hΛ : ∀ k, d k ∈ stab Λ) (hΛY : ∀ k, d k ∈ stab ΛY)
    (hc : ∀ k, ∀ u ∈ Λ, (fun x => d k (u x) - c k • u x) ∈ ΛY) {u : Ξ → T} (hu : u ∈ Λ)
    (huY : u ∉ ΛY) :
    ∃ t : T, t ≠ 0 ∧ (∀ i, ∃ μ : ℂ, a i t = μ • t) ∧ ∀ k, d k t = c k • t := by
  set S : κ → Module.End ℂ T := fun k => d k - c k • 1 with hS
  have hSΛ : ∀ k, S k ∈ stab Λ := fun k =>
    Subalgebra.sub_mem _ (hΛ k) (by rw [← Algebra.algebraMap_eq_smul_one]; exact Subalgebra.algebraMap_mem _ _)
  have hSΛY : ∀ k, S k ∈ stab ΛY := fun k =>
    Subalgebra.sub_mem _ (hΛY k) (by rw [← Algebra.algebraMap_eq_smul_one]; exact Subalgebra.algebraMap_mem _ _)
  have hSc : ∀ k, ∀ v ∈ Λ, (fun x => S k (v x)) ∈ ΛY := fun k v hv => by
    convert hc k v hv using 1
  set G : κ → Submodule ℂ T := fun k => (d k).maxGenEigenspace (c k) with hG
  have hstep : ∀ F : Finset κ, ∃ v ∈ Λ, v ∉ ΛY ∧ ∀ x, ∀ k ∈ F, v x ∈ G k := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => exact ⟨u, hu, huY, fun _ k hk => absurd hk (Finset.notMem_empty k)⟩
    | insert k F _ ih =>
      obtain ⟨v, hv, hvY, hvG⟩ := ih
      obtain ⟨m, Q, hQ, hmQ⟩ := fitting_step (S k)
      set P : Module.End ℂ T := 1 - Q * S k
      have hQΛ : Q ∈ stab Λ := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hSΛ k)) hQ
      have hQΛY : Q ∈ stab ΛY := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hSΛY k)) hQ
      have hPΛ : P ∈ stab Λ := Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ hQΛ (hSΛ k))
      have hdiff : (fun x => v x - P (v x)) ∈ ΛY := by
        convert stab_apply hQΛY (hSc k v hv) using 1
        funext x
        simp [P]
      have hPv : (fun x => P (v x)) ∉ ΛY := by
        intro h
        apply hvY
        convert ΛY.add_mem hdiff h using 1
        funext x
        simp
      have hQc : ∀ l, Commute Q (d l) := fun l => by
        have hSl : Commute (S k) (d l) :=
          ((hdd k l).sub_left (Commute.smul_left (Commute.one_left _) (c k)))
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute hQ hSl.symm |>.symm
      have hPc : ∀ l, Commute P (d l) := fun l =>
        (Commute.one_left _).sub_left ((hQc l).mul_left ((hdd k l).sub_left
          (Commute.smul_left (Commute.one_left _) (c k))))
      refine ⟨fun x => P (v x), stab_apply hPΛ hv, hPv, fun x l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · rw [Module.End.mem_maxGenEigenspace]
        exact ⟨m, by rw [← Module.End.mul_apply, hmQ, LinearMap.zero_apply]⟩
      · exact Module.End.mapsTo_maxGenEigenspace_of_comm (hPc l).symm (c l) (hvG x l hl)
  have hmin : ∃ F : Finset κ, ∀ k, (⨅ l ∈ F, G l) ≤ G k := by
    classical
    obtain ⟨F, hF⟩ := WellFounded.has_min (measure fun F : Finset κ =>
      Module.finrank ℂ (⨅ l ∈ F, G l : Submodule ℂ T)).wf Set.univ ⟨∅, trivial⟩
    refine ⟨F, fun k => ?_⟩
    have hle : (⨅ l ∈ insert k F, G l) ≤ ⨅ l ∈ F, G l :=
      le_iInf₂ fun l hl => iInf₂_le l (Finset.mem_insert_of_mem hl)
    have hnlt : ¬ Module.finrank ℂ (⨅ l ∈ insert k F, G l : Submodule ℂ T) <
        Module.finrank ℂ (⨅ l ∈ F, G l : Submodule ℂ T) := hF.2 (insert k F) trivial
    have heq := Submodule.eq_of_le_of_finrank_le hle (not_lt.mp hnlt)
    rw [← heq]
    exact iInf₂_le k (Finset.mem_insert_self k F)
  obtain ⟨F, hF⟩ := hmin
  obtain ⟨v, -, hvY, hvG⟩ := hstep F
  have hv0 : ∃ x, v x ≠ 0 := by
    by_contra h
    push Not at h
    apply hvY
    convert ΛY.zero_mem using 1
    funext x
    exact h x
  obtain ⟨x, hx⟩ := hv0
  set Gc : Submodule ℂ T := ⨅ l, G l with hGc
  have hxG : v x ∈ Gc := by
    have : v x ∈ ⨅ l ∈ F, G l := by
      simp only [Submodule.mem_iInf]
      exact fun l hl => hvG x l hl
    exact Submodule.mem_iInf _ |>.mpr fun k => hF k this
  have hGc0 : Gc ≠ ⊥ := fun h => hx ((Submodule.mem_bot ℂ).mp (h ▸ hxG))
  set b : ι ⊕ κ → Module.End ℂ T := Sum.elim a d with hb
  have hbc : ∀ i j, Commute (b i) (b j) := by
    rintro (i | k) (j | l)
    · exact haa i j
    · exact had i l
    · exact (had j k).symm
    · exact hdd k l
  have hinv : ∀ j, ∀ t ∈ Gc, b j t ∈ Gc := by
    intro j t ht
    rw [Submodule.mem_iInf] at ht ⊢
    intro l
    have hcomm : Commute (d l) (b j) := by
      rcases j with i | k
      · exact (had i l).symm
      · exact hdd l k
    exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (c l) (ht l)
  obtain ⟨t, htG, ht0, hte⟩ := exists_common_eigenvector b hbc _ Gc le_rfl hGc0 hinv
  refine ⟨t, ht0, fun i => hte (Sum.inl i), fun k => ?_⟩
  obtain ⟨μ, hμ⟩ := hte (Sum.inr k)
  have hμ' : d k t = μ • t := hμ
  have htk : t ∈ G k := (Submodule.mem_iInf _).mp htG k
  rw [Module.End.mem_maxGenEigenspace] at htk
  obtain ⟨m, hm⟩ := htk
  have hpow : ∀ j : ℕ, ((d k - c k • 1) ^ j) t = (μ - c k) ^ j • t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, hμ',
        LinearMap.smul_apply, Module.End.one_apply, ← sub_smul, smul_smul, pow_succ]
  rw [hpow m, smul_eq_zero] at hm
  rcases hm with hm | hm
  · rw [hμ', sub_eq_zero.mp (pow_eq_zero_iff'.mp hm).1]
  · exact absurd hm ht0

end Selberg.Automorphic.Cusp
