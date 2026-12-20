module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped ENNReal

namespace Selberg.Automorphic.RS

variable {ι M : Type*} [AddCommMonoid M]

abbrev Supp (M : Type*) [AddCommMonoid M] (U : Finset ι) : Type _ := {l : ι →₀ M // l.support ⊆ U}

def insEquiv [DecidableEq ι] {a : ι} {U : Finset ι} (ha : a ∉ U) :
    Supp M U × M ≃ Supp M (insert a U) where
  toFun x := ⟨x.1.1 + Finsupp.single a x.2, by
    intro i hi
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
    · exact Finset.mem_insert_of_mem (x.1.2 h)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      exact Finset.mem_insert_self a U⟩
  invFun l := (⟨l.1.erase a, by
    intro i hi
    rw [Finsupp.support_erase, Finset.mem_erase] at hi
    exact (Finset.mem_insert.mp (l.2 hi.2)).resolve_left hi.1⟩, l.1 a)
  left_inv x := by
    have h0 : a ∉ x.1.1.support := fun h => ha (x.1.2 h)
    have h0' : x.1.1 a = 0 := Finsupp.notMem_support_iff.mp h0
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [Finsupp.erase_add, Finsupp.erase_single, add_zero,
        Finsupp.erase_of_notMem_support h0]
    · simp [h0']
  right_inv l := Subtype.ext (Finsupp.erase_add_single a l.1)

theorem apply_eq_zero_of_supp {U : Finset ι} {a : ι} (ha : a ∉ U) (l : Supp M U) : l.1 a = 0 :=
  Finsupp.notMem_support_iff.mp fun h => ha (l.2 h)

theorem tsum_supp_insert_ennreal [DecidableEq ι] (A : (ι →₀ M) → ℝ≥0∞) (f : M → ℝ≥0∞) {a : ι}
    {U : Finset ι} (ha : a ∉ U)
    (hmul : ∀ l : ι →₀ M, l a = 0 → ∀ μ, A (l + Finsupp.single a μ) = A l * f μ) :
    ∑' l : Supp M (insert a U), A l = (∑' l : Supp M U, A l) * ∑' μ, f μ := by
  rw [← (insEquiv ha).tsum_eq]
  change (∑' x : Supp M U × M, A (x.1.1 + Finsupp.single a x.2)) = _
  rw [ENNReal.tsum_prod']
  simp_rw [fun (l : Supp M U) μ => hmul l.1 (apply_eq_zero_of_supp ha l) μ, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right]

theorem tsum_supp_insert_complex [DecidableEq ι] (A : (ι →₀ M) → ℂ) (f : M → ℂ) {a : ι}
    {U : Finset ι} (ha : a ∉ U)
    (hmul : ∀ l : ι →₀ M, l a = 0 → ∀ μ, A (l + Finsupp.single a μ) = A l * f μ)
    (hA : Summable fun l => ‖A l‖) (hf : Summable fun μ => ‖f μ‖) :
    ∑' l : Supp M (insert a U), A l = (∑' l : Supp M U, A l) * ∑' μ, f μ := by
  rw [← (insEquiv ha).tsum_eq]
  change (∑' x : Supp M U × M, A (x.1.1 + Finsupp.single a x.2)) = _
  rw [tsum_mul_tsum_of_summable_norm (hA.subtype _) hf]
  exact tsum_congr fun x => hmul x.1.1 (apply_eq_zero_of_supp ha x.1) x.2

theorem tsum_supp_union_ennreal [DecidableEq ι] (A : (ι →₀ M) → ℝ≥0∞) (f : ι → M → ℝ≥0∞)
    (S : Finset ι)
    (hmul : ∀ v ∉ S, ∀ l : ι →₀ M, l v = 0 → ∀ μ, A (l + Finsupp.single v μ) = A l * f v μ)
    (T : Finset ι) (hT : Disjoint S T) :
    ∑' l : Supp M (S ∪ T), A l = (∑' l : Supp M S, A l) * ∏ v ∈ T, ∑' μ, f v μ := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.prod_empty, mul_one]
  | insert a T haT ih =>
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hT h (Finset.mem_insert_self a T)
    have hT' : Disjoint S T := hT.mono_right (Finset.subset_insert a T)
    have ha : a ∉ S ∪ T := by
      rw [Finset.mem_union]
      exact fun h => h.elim haS haT
    rw [Finset.union_insert, tsum_supp_insert_ennreal A (f a) ha (hmul a haS), ih hT',
      Finset.prod_insert haT, mul_assoc, mul_comm (∏ v ∈ T, _)]

theorem tsum_supp_union_complex [DecidableEq ι] (A : (ι →₀ M) → ℂ) (f : ι → M → ℂ)
    (S : Finset ι)
    (hmul : ∀ v ∉ S, ∀ l : ι →₀ M, l v = 0 → ∀ μ, A (l + Finsupp.single v μ) = A l * f v μ)
    (hA : Summable fun l => ‖A l‖) (hf : ∀ v ∉ S, Summable fun μ => ‖f v μ‖)
    (T : Finset ι) (hT : Disjoint S T) :
    ∑' l : Supp M (S ∪ T), A l = (∑' l : Supp M S, A l) * ∏ v ∈ T, ∑' μ, f v μ := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.prod_empty, mul_one]
  | insert a T haT ih =>
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hT h (Finset.mem_insert_self a T)
    have hT' : Disjoint S T := hT.mono_right (Finset.subset_insert a T)
    have ha : a ∉ S ∪ T := by
      rw [Finset.mem_union]
      exact fun h => h.elim haS haT
    rw [Finset.union_insert, tsum_supp_insert_complex A (f a) ha (hmul a haS) hA (hf a haS),
      ih hT', Finset.prod_insert haT, mul_assoc, mul_comm (∏ v ∈ T, _)]

theorem tsum_supp_eq_indicator {R : Type*} [AddCommMonoid R] [TopologicalSpace R] [T2Space R]
    (A : (ι →₀ M) → R) (U : Finset ι) :
    ∑' l : Supp M U, A l = ∑' l, {l : ι →₀ M | l.support ⊆ U}.indicator A l :=
  tsum_subtype {l : ι →₀ M | l.support ⊆ U} A

theorem tendsto_tsum_supp_ennreal {β : Type*} {𝓕 : Filter β} (A : (ι →₀ M) → ℝ≥0∞)
    (U : β → Finset ι) (hU : ∀ l : ι →₀ M, ∀ᶠ b in 𝓕, l.support ⊆ U b) :
    Tendsto (fun b => ∑' l : Supp M (U b), A l) 𝓕 (𝓝 (∑' l, A l)) := by
  have hle : ∀ b, ∑' l : Supp M (U b), A l ≤ ∑' l, A l := fun b =>
    ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective A
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun b =>
    (hle b).trans_lt hc⟩
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hc
  obtain ⟨s, hs⟩ := hc
  have hev : ∀ᶠ b in 𝓕, ∀ l ∈ s, l.support ⊆ U b := (s.eventually_all).2 fun l _ => hU l
  refine hev.mono fun b hb => hs.trans_le ?_
  rw [tsum_supp_eq_indicator]
  calc ∑ l ∈ s, A l = ∑ l ∈ s, {l : ι →₀ M | l.support ⊆ U b}.indicator A l :=
        Finset.sum_congr rfl fun l hl => (Set.indicator_of_mem (hb l hl) A).symm
    _ ≤ _ := ENNReal.sum_le_tsum s

theorem tendsto_tsum_supp_complex {β : Type*} {𝓕 : Filter β} (A : (ι →₀ M) → ℂ)
    (hA : Summable fun l => ‖A l‖) (U : β → Finset ι)
    (hU : ∀ l : ι →₀ M, ∀ᶠ b in 𝓕, l.support ⊆ U b) :
    Tendsto (fun b => ∑' l : Supp M (U b), A l) 𝓕 (𝓝 (∑' l, A l)) := by
  simp_rw [tsum_supp_eq_indicator]
  refine tendsto_tsum_of_dominated_convergence hA (fun l => ?_)
    (Eventually.of_forall fun b l => norm_indicator_le_norm_self A l)
  exact tendsto_const_nhds.congr' ((hU l).mono fun b hb => (Set.indicator_of_mem hb A).symm)

theorem tsum_supp_empty {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (g : Supp M (∅ : Finset ι) → R) : ∑' l, g l = g ⟨0, by simp⟩ := by
  have h : ∀ l : Supp M (∅ : Finset ι), l = ⟨0, by simp⟩ := fun l =>
    Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp l.2))
  rw [tsum_eq_single ⟨0, by simp⟩ fun l hl => absurd (h l) hl]

theorem prod_add_single {N : Type*} [CommMonoid N] (g : ι → M → N) {l : ι →₀ M} {a : ι}
    (hl : l a = 0) (μ : M) (hg : g a 0 = 1) :
    (l + Finsupp.single a μ).prod g = l.prod g * g a μ := by
  classical
  by_cases hμ : μ = 0
  · rw [hμ, Finsupp.single_zero, add_zero, hg, mul_one]
  · rw [Finsupp.prod_add_index_of_disjoint, Finsupp.prod_single_index hg]
    rw [Finsupp.support_single a hμ, Finset.disjoint_singleton_right]
    exact Finsupp.notMem_support_iff.mpr hl

theorem tendsto_supp_union [DecidableEq ι] (S : Finset ι) (l : ι →₀ M) :
    ∀ᶠ T : Finset {v // v ∉ S} in atTop,
      l.support ⊆ S ∪ T.map (Function.Embedding.subtype _) := by
  classical
  refine (eventually_ge_atTop (l.support.subtype (· ∉ S))).mono fun T hT v hv => ?_
  by_cases hvS : v ∈ S
  · exact Finset.mem_union_left _ hvS
  · refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨v, hvS⟩, hT ?_, rfl⟩)
    exact Finset.mem_subtype.mpr hv

theorem hasProd_finsupp_ennreal [DecidableEq ι] (f : ι → M → ℝ≥0∞) (hf0 : ∀ v, f v 0 = 1) :
    HasProd (fun v => ∑' μ, f v μ) (∑' l : ι →₀ M, l.prod f) := by
  have hmul : ∀ v ∉ (∅ : Finset ι), ∀ l : ι →₀ M, l v = 0 → ∀ μ,
      (l + Finsupp.single v μ).prod f = l.prod f * f v μ := fun v _ l hl μ =>
    prod_add_single f hl μ (hf0 v)
  have hT : ∀ T : Finset ι, ∑' l : Supp M T, (l : ι →₀ M).prod f = ∏ v ∈ T, ∑' μ, f v μ := by
    intro T
    have := tsum_supp_union_ennreal (fun l => l.prod f) f ∅ hmul T (Finset.disjoint_empty_left T)
    rwa [Finset.empty_union, tsum_supp_empty, Finsupp.prod_zero_index, one_mul] at this
  have := tendsto_tsum_supp_ennreal (fun l => l.prod f) (fun T => T) fun l =>
    eventually_ge_atTop l.support
  simp_rw [hT] at this
  exact this

theorem hasProd_finsupp_complex [DecidableEq ι] (f : ι → M → ℂ) (hf0 : ∀ v, f v 0 = 1)
    (hP : Summable fun l : ι →₀ M => ‖l.prod f‖) :
    HasProd (fun v => ∑' μ, f v μ) (∑' l : ι →₀ M, l.prod f) := by
  have hmul : ∀ v ∉ (∅ : Finset ι), ∀ l : ι →₀ M, l v = 0 → ∀ μ,
      (l + Finsupp.single v μ).prod f = l.prod f * f v μ := fun v _ l hl μ =>
    prod_add_single f hl μ (hf0 v)
  have hf : ∀ v ∉ (∅ : Finset ι), Summable fun μ => ‖f v μ‖ := by
    intro v _
    refine (hP.comp_injective (Finsupp.single_injective v)).congr fun μ => ?_
    simp only [Function.comp_apply]
    rw [Finsupp.prod_single_index (h := f) (hf0 v)]
  have hT : ∀ T : Finset ι, ∑' l : Supp M T, (l : ι →₀ M).prod f = ∏ v ∈ T, ∑' μ, f v μ := by
    intro T
    have := tsum_supp_union_complex (fun l => l.prod f) f ∅ hmul hP hf T
      (Finset.disjoint_empty_left T)
    rwa [Finset.empty_union, tsum_supp_empty, Finsupp.prod_zero_index, one_mul] at this
  have := tendsto_tsum_supp_complex (fun l => l.prod f) hP (fun T => T) fun l =>
    eventually_ge_atTop l.support
  simp_rw [hT] at this
  exact this

theorem summable_norm_finsupp_prod [DecidableEq ι] (f : ι → M → ℂ) (hf0 : ∀ v, f v 0 = 1)
    (hfin : ∏' v, ∑' μ, ‖f v μ‖ₑ ≠ ⊤) : Summable fun l : ι →₀ M => ‖l.prod f‖ := by
  have hH := hasProd_finsupp_ennreal (fun v μ => ‖f v μ‖ₑ) fun v => by rw [hf0 v, enorm_one]
  rw [hH.tprod_eq] at hfin
  have e : ∀ l : ι →₀ M, (l.prod fun v μ => ‖f v μ‖ₑ) = ((‖l.prod f‖₊ : NNReal) : ℝ≥0∞) := by
    intro l
    rw [Finsupp.prod, Finsupp.prod, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    rfl
  simp_rw [e] at hfin
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hfin)

theorem disjoint_union_map (S : Finset ι) (T : Finset {v // v ∉ S}) :
    Disjoint S (T.map (Function.Embedding.subtype _)) :=
  Finset.disjoint_left.mpr fun v hv hv' => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hv'
    exact w.2 hv

theorem hasProd_split_ennreal [DecidableEq ι] (A : (ι →₀ M) → ℝ≥0∞) (f : ι → M → ℝ≥0∞)
    (S : Finset ι) (hf0 : ∀ v ∉ S, f v 0 = 1)
    (hmul : ∀ v ∉ S, ∀ l : ι →₀ M, l v = 0 → ∀ μ, A (l + Finsupp.single v μ) = A l * f v μ) :
    HasProd (fun v : {v // v ∉ S} => ∑' μ, f v μ) (∏' v : {v // v ∉ S}, ∑' μ, f v μ) ∧
      ∑' l, A l = (∑' l : Supp M S, A l) * ∏' v : {v // v ∉ S}, ∑' μ, f v μ := by
  have hP := hasProd_finsupp_ennreal (fun v : {v // v ∉ S} => f v.1) fun v => hf0 v.1 v.2
  refine ⟨hP.tprod_eq ▸ hP, ?_⟩
  rw [hP.tprod_eq]
  have hL : ∑' l : {v // v ∉ S} →₀ M, l.prod (fun v => f v.1) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum 0))
    simp
  have h1 := tendsto_tsum_supp_ennreal A (fun T : Finset {v // v ∉ S} =>
    S ∪ T.map (Function.Embedding.subtype _)) (tendsto_supp_union S)
  refine tendsto_nhds_unique h1 ((ENNReal.Tendsto.const_mul hP (Or.inl hL)).congr fun T => ?_)
  rw [tsum_supp_union_ennreal A f S hmul _ (disjoint_union_map S T), Finset.prod_map]
  rfl

theorem hasProd_split_complex [DecidableEq ι] (A : (ι →₀ M) → ℂ) (f : ι → M → ℂ)
    (S : Finset ι) (hf0 : ∀ v ∉ S, f v 0 = 1)
    (hmul : ∀ v ∉ S, ∀ l : ι →₀ M, l v = 0 → ∀ μ, A (l + Finsupp.single v μ) = A l * f v μ)
    (hA : Summable fun l => ‖A l‖)
    (hP : Summable fun l : {v // v ∉ S} →₀ M => ‖l.prod fun v μ => f v.1 μ‖) :
    HasProd (fun v : {v // v ∉ S} => ∑' μ, f v μ) (∏' v : {v // v ∉ S}, ∑' μ, f v μ) ∧
      ∑' l, A l = (∑' l : Supp M S, A l) * ∏' v : {v // v ∉ S}, ∑' μ, f v μ := by
  have hPr := hasProd_finsupp_complex (fun v : {v // v ∉ S} => f v.1) (fun v => hf0 v.1 v.2) hP
  refine ⟨hPr.tprod_eq ▸ hPr, ?_⟩
  rw [hPr.tprod_eq]
  have hf : ∀ v ∉ S, Summable fun μ => ‖f v μ‖ := by
    intro v hv
    refine (hP.comp_injective (Finsupp.single_injective ⟨v, hv⟩)).congr fun μ => ?_
    simp only [Function.comp_apply]
    rw [Finsupp.prod_single_index (h := fun v : {v // v ∉ S} => f v.1) (hf0 v hv)]
  have h1 := tendsto_tsum_supp_complex A hA (fun T : Finset {v // v ∉ S} =>
    S ∪ T.map (Function.Embedding.subtype _)) (tendsto_supp_union S)
  refine tendsto_nhds_unique h1 ((hPr.const_mul _).congr fun T => ?_)
  rw [tsum_supp_union_complex A f S hmul hA hf _ (disjoint_union_map S T), Finset.prod_map]
  rfl

theorem hasProd_le_mul_ennreal {X A B : ι → ℝ≥0∞} {x a b : ℝ≥0∞} (hX : HasProd X x)
    (hA : HasProd A a) (hB : HasProd B b) (hA1 : ∀ i, 1 ≤ A i) (hB1 : ∀ i, 1 ≤ B i)
    (h : ∀ i, X i ≤ A i * B i) : x ≤ a * b := by
  classical
  have mono : ∀ {F : ι → ℝ≥0∞} {c : ℝ≥0∞}, HasProd F c → (∀ i, 1 ≤ F i) →
      ∀ s : Finset ι, ∏ i ∈ s, F i ≤ c := fun {F c} hF h1 s =>
    Monotone.ge_of_tendsto (f := fun s : Finset ι => ∏ i ∈ s, F i)
      (fun s t hst => Finset.prod_le_prod_of_subset_of_one_le hst fun i _ _ => h1 i) hF s
  refine le_of_tendsto' hX fun s => ?_
  calc ∏ i ∈ s, X i ≤ ∏ i ∈ s, (A i * B i) := Finset.prod_le_prod fun i _ => h i
    _ = (∏ i ∈ s, A i) * ∏ i ∈ s, B i := Finset.prod_mul_distrib
    _ ≤ a * b := mul_le_mul' (mono hA hA1 s) (mono hB hB1 s)

theorem le_of_hasProd_ennreal {F : ι → ℝ≥0∞} {a : ℝ≥0∞} (hF : HasProd F a) (h1 : ∀ i, 1 ≤ F i)
    (j : ι) : F j ≤ a := by
  classical
  have := Monotone.ge_of_tendsto (f := fun s : Finset ι => ∏ i ∈ s, F i)
    (fun s t hst => Finset.prod_le_prod_of_subset_of_one_le hst fun i _ _ => h1 i) hF {j}
  simpa using this

end Selberg.Automorphic.RS
