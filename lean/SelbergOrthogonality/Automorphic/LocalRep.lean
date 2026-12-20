module

public import SelbergDefinitions.Statement.Langlands

@[expose] public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg.Automorphic

open Selberg

def LocalUnitParams (d : ℕ) (S : ℕ → Multiset ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → Multiset.card (S p) = d ∧ (∀ a ∈ S p, ‖a‖ = 1) ∧
    (S p).map (starRingEnd ℂ) = S p ∧ (S p).prod = 1

theorem mem_archTwists {d L : ℕ} {b : WeilBlock} :
    b ∈ archTwists d L ↔
      (∃ j, 1 ≤ j ∧ j ≤ d / 2 ∧ b = WeilBlock.two (weightK d L j) 0) ∨
        (d % 2 = 1 ∧ b = WeilBlock.one 0 (d / 2 % 2 == 1)) := by
  unfold archTwists
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨j, hj, rfl⟩ | h)
    · rw [List.mem_range'_1] at hj
      exact Or.inl ⟨j, hj.1, by omega, rfl⟩
    · split_ifs at h with hd
      · exact Or.inr ⟨hd, List.mem_singleton.mp h⟩
      · simp at h
  · rintro (⟨j, hj1, hj2, rfl⟩ | ⟨hd, rfl⟩)
    · exact Or.inl ⟨j, List.mem_range'_1.mpr ⟨hj1, by omega⟩, rfl⟩
    · right
      simp [hd]

theorem archTwists_dual (d L : ℕ) : (archTwists d L).map WeilBlock.dual = archTwists d L := by
  unfold archTwists
  rw [List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun j _ => ?_
    simp [WeilBlock.dual]
  · split_ifs <;> simp [WeilBlock.dual]

theorem archTwists_dim (d L : ℕ) : ((archTwists d L).map WeilBlock.dim).sum = d := by
  unfold archTwists
  rw [List.map_append, List.sum_append, List.map_map]
  have h1 : ((List.range' 1 (d / 2)).map (WeilBlock.dim ∘ fun j => WeilBlock.two (weightK d L j) 0)).sum =
      2 * (d / 2) := by
    simp [Function.comp_def, WeilBlock.dim, List.sum_replicate]
    ring
  rw [h1]
  split_ifs with hd <;> simp [WeilBlock.dim] <;> omega

theorem archTwists_detExponent (d L : ℕ) :
    ((archTwists d L).map WeilBlock.detExponent).sum = 0 := by
  unfold archTwists
  rw [List.map_append, List.sum_append, List.map_map]
  split_ifs <;> simp [Function.comp_def, WeilBlock.detExponent]

theorem range'_sum_mod (L δ : ℕ) (g : ℕ) :
    ((List.range' 1 g).map fun j => 2 * L + 2 * j + δ).sum % 2 = g * δ % 2 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.range'_concat, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [add_mul, one_mul]
    generalize g * δ = x at ih ⊢
    omega

theorem archTwists_detSign (d L : ℕ) : ((archTwists d L).map WeilBlock.detSign).sum % 2 = 0 := by
  unfold archTwists
  rw [List.map_append, List.sum_append, List.map_map]
  have h1 : (List.range' 1 (d / 2)).map (WeilBlock.detSign ∘ fun j => WeilBlock.two (weightK d L j) 0) =
      (List.range' 1 (d / 2)).map fun j => 2 * L + 2 * j + d % 2 := by
    simp [Function.comp_def, WeilBlock.detSign, weightK]
  rw [h1]
  have h2 := range'_sum_mod L (d % 2) (d / 2)
  split_ifs with hd
  · have h4 : d / 2 * (d % 2) = d / 2 := by rw [hd, mul_one]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, WeilBlock.detSign]
    have h3 : (d / 2 % 2 == 1).toNat = d / 2 % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (d / 2) with h | h <;> simp [h]
    rw [h3]
    omega
  · have h4 : d / 2 * (d % 2) = 0 := by rw [show d % 2 = 0 by omega, mul_zero]
    simp only [List.map_nil, List.sum_nil, add_zero]
    omega

def ZeroBlock : WeilBlock → Prop
  | WeilBlock.one t _ => t = 0
  | WeilBlock.two k t => t = 0 ∧ 1 ≤ k

theorem ZeroBlock.dual {b : WeilBlock} (h : ZeroBlock b) : ZeroBlock b.dual := by
  cases b with
  | one t e => simp only [ZeroBlock, WeilBlock.dual] at h ⊢; rw [h, neg_zero]
  | two k t => simp only [ZeroBlock, WeilBlock.dual] at h ⊢; exact ⟨by rw [h.1, neg_zero], h.2⟩

theorem ZeroBlock.twoOrSplit {m : ℕ} (hm : 1 ≤ m) : ∀ c ∈ WeilBlock.twoOrSplit m 0, ZeroBlock c := by
  intro c hc
  unfold WeilBlock.twoOrSplit at hc
  split_ifs at hc with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [ZeroBlock]
  · simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, hm⟩

theorem ZeroBlock.tensor {b₁ b₂ : WeilBlock} (h₁ : ZeroBlock b₁) (h₂ : ZeroBlock b₂) :
    ∀ c ∈ WeilBlock.tensor b₁ b₂, ZeroBlock c := by
  intro c hc
  cases b₁ with
  | one t e =>
    cases b₂ with
    | one u f =>
      simp only [ZeroBlock] at h₁ h₂
      simp only [WeilBlock.tensor, List.mem_singleton] at hc
      subst hc; simp [ZeroBlock, h₁, h₂]
    | two l u =>
      simp only [ZeroBlock] at h₁ h₂
      simp only [WeilBlock.tensor, List.mem_singleton] at hc
      subst hc; simp [ZeroBlock, h₁, h₂.1, h₂.2]
  | two k t =>
    cases b₂ with
    | one u f =>
      simp only [ZeroBlock] at h₁ h₂
      simp only [WeilBlock.tensor, List.mem_singleton] at hc
      subst hc; simp [ZeroBlock, h₁.1, h₂, h₁.2]
    | two l u =>
      simp only [ZeroBlock] at h₁ h₂
      simp only [WeilBlock.tensor, List.mem_append, h₁.1, h₂.1, add_zero] at hc
      rcases hc with hc | hc
      · exact ZeroBlock.twoOrSplit (by omega) c hc
      · exact ZeroBlock.twoOrSplit (by omega) c hc

theorem ZeroBlock.regular {c : WeilBlock} (h : ZeroBlock c) : c.RegularAtOne := by
  cases c with
  | one t e =>
    simp only [ZeroBlock] at h
    subst h
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ (e.toNat : ℝ) := Nat.cast_nonneg _
    linarith
  | two k t =>
    simp only [ZeroBlock] at h
    obtain ⟨rfl, hk⟩ := h
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

theorem archTwists_zero {d L : ℕ} {b : WeilBlock} (hb : b ∈ archTwists d L) : ZeroBlock b := by
  rcases mem_archTwists.mp hb with ⟨j, hj, _, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨rfl, by unfold weightK; omega⟩
  · rfl

def muC (d L j : ℕ) : ℂ := ((weightK d L j : ℂ) - 1) / 2

theorem muC_re (d L j : ℕ) : (muC d L j).re = ((weightK d L j : ℝ) - 1) / 2 := by
  simp [muC]

theorem muC_pos {d L j : ℕ} (hj : 1 ≤ j) : 0 < (muC d L j).re := by
  rw [muC_re]
  have : (2 : ℝ) ≤ weightK d L j := by unfold weightK; exact_mod_cast (by omega)
  linarith

theorem muC_inj {d L j j' : ℕ} (h : muC d L j = muC d L j') : j = j' := by
  have := congrArg Complex.re h
  rw [muC_re, muC_re] at this
  have h2 : (weightK d L j : ℝ) = weightK d L j' := by linarith
  have h3 : weightK d L j = weightK d L j' := by exact_mod_cast h2
  unfold weightK at h3
  omega

theorem archTwists_weights (d L : ℕ) : (archTwists d L).flatMap WeilBlock.weights =
    (List.range' 1 (d / 2)).flatMap (fun j => [muC d L j, -muC d L j]) ++
      (if d % 2 = 1 then [0] else []) := by
  unfold archTwists
  rw [List.flatMap_append, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun j _ => ?_
    simp [WeilBlock.weights, muC]
  · split_ifs <;> simp [WeilBlock.weights]

theorem ne_of_re_ne {z w : ℂ} (h : z.re ≠ w.re) : z ≠ w := fun e => h (congrArg Complex.re e)

theorem archTwists_nodup (d L : ℕ) : ((archTwists d L).flatMap WeilBlock.weights).Nodup := by
  rw [archTwists_weights]
  have hmem : ∀ w ∈ (List.range' 1 (d / 2)).flatMap (fun j => [muC d L j, -muC d L j]),
      ∃ j, 1 ≤ j ∧ (w = muC d L j ∨ w = -muC d L j) := by
    intro w hw
    obtain ⟨j, hj, hw⟩ := List.mem_flatMap.mp hw
    rw [List.mem_range'_1] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    exact ⟨j, hj.1, hw⟩
  refine List.Nodup.append ?_ ?_ ?_
  · refine List.nodup_flatMap.mpr ⟨fun j hj => ?_, ?_⟩
    · rw [List.mem_range'_1] at hj
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      refine ne_of_re_ne ?_
      have := muC_pos (d := d) (L := L) hj.1
      simp only [Complex.neg_re]
      linarith
    · refine (List.nodup_range').pairwise_of_forall_ne fun j hj j' hj' hne => ?_
      rw [List.mem_range'_1] at hj hj'
      have p1 := muC_pos (d := d) (L := L) hj.1
      have p2 := muC_pos (d := d) (L := L) hj'.1
      intro w hw hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hw'
      rcases hw with rfl | rfl <;> rcases hw' with h | h
      · exact hne (muC_inj h)
      · have := congrArg Complex.re h; simp only [Complex.neg_re] at this; linarith
      · have := congrArg Complex.re h; simp only [Complex.neg_re] at this; linarith
      · exact hne (muC_inj (neg_injective h))
  · split_ifs <;> simp
  · intro w hw hw'
    split_ifs at hw' with hd
    · simp only [List.mem_singleton] at hw'
      subst hw'
      obtain ⟨j, hj, h | h⟩ := hmem 0 hw
      · have := muC_pos (d := d) (L := L) hj
        rw [← h] at this
        simp at this
      · have := muC_pos (d := d) (L := L) hj
        rw [neg_eq_zero.mp h.symm] at this
        simp at this
    · simp at hw'

theorem archTwists_algebraic (d L : ℕ) : ∀ w ∈ (archTwists d L).flatMap WeilBlock.weights,
    ∃ m : ℤ, w = ((d : ℂ) - 1) / 2 + m := by
  have hd : (d : ℂ) = 2 * ((d / 2 : ℕ) : ℂ) + ((d % 2 : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod d 2).symm
  intro w hw
  rw [archTwists_weights, List.mem_append] at hw
  rcases hw with hw | hw
  · obtain ⟨j, hj, hw⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine ⟨(L : ℤ) + j - (d / 2 : ℕ), ?_⟩
      simp only [muC, weightK]
      rw [hd]
      generalize d / 2 = g
      generalize d % 2 = δ
      push_cast
      ring
    · refine ⟨-((L : ℤ) + j + (d / 2 : ℕ) + (d % 2 : ℕ) - 1), ?_⟩
      simp only [muC, weightK]
      rw [hd]
      generalize d / 2 = g
      generalize d % 2 = δ
      push_cast
      ring
  · split_ifs at hw with hodd
    · simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨-((d / 2 : ℕ) : ℤ), ?_⟩
      rw [hd, hodd]
      generalize d / 2 = g
      push_cast
      ring
    · simp at hw

theorem inv_eq_conj_of_norm {a : ℂ} (h : ‖a‖ = 1) : a⁻¹ = conj a := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

theorem repProps_of {d L : ℕ} {S : ℕ → Multiset ℂ} (hS : LocalUnitParams d S) :
    (⟨S, archTwists d L⟩ : LParam).RepProps d := by
  refine ⟨⟨fun p hp => (hS p hp).1, archTwists_dim d L, ?_⟩, ⟨fun p hp => ?_, ?_⟩,
    ⟨fun p hp => (hS p hp).2.2.2, archTwists_detExponent d L, archTwists_detSign d L⟩,
    ⟨fun p hp => (hS p hp).2.1, fun b hb => ?_⟩, ⟨fun p hp a ha b hb => ?_, ?_⟩,
    archTwists_nodup d L, archTwists_algebraic d L⟩
  · intro k t hkt
    rcases mem_archTwists.mp hkt with ⟨j, hj, _, h⟩ | ⟨_, h⟩
    · simp only [WeilBlock.two.injEq] at h
      rw [h.1]
      unfold weightK
      omega
    · simp at h
  · change (S p).map (·⁻¹) = S p
    rw [Multiset.map_congr rfl fun a ha => inv_eq_conj_of_norm ((hS p hp).2.1 a ha)]
    exact (hS p hp).2.2.1
  · change ((archTwists d L).map WeilBlock.dual).Perm (archTwists d L)
    rw [archTwists_dual]
  · have := archTwists_zero hb
    cases b with
    | one t e => simp only [ZeroBlock] at this; simp [WeilBlock.exponent, this]
    | two k t => simp only [ZeroBlock] at this; simp [WeilBlock.exponent, this.1]
  · intro h
    have h1 := (hS p hp).2.1 a ha
    have h2 := (hS p hp).2.1 b hb
    rw [h, norm_mul, Complex.norm_natCast, h2, mul_one] at h1
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  · intro b₁ hb₁ b₂ hb₂ c hc
    exact (ZeroBlock.tensor (archTwists_zero hb₁) (archTwists_zero hb₂).dual c hc).regular

end Selberg.Automorphic
