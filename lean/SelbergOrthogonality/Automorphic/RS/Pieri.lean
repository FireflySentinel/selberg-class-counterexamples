module

public import SelbergOrthogonality.Automorphic.RS.Alternant

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.RS

variable {n : ℕ}

def pot (μ : Fin n → ℕ) : ℕ := ∑ i : Fin n, (n - (i : ℕ)) * μ i

theorem pot_add_ind (μ : Fin n → ℕ) (t : Finset (Fin n)) :
    pot (μ + ind t) = pot μ + ∑ i ∈ t, (n - (i : ℕ)) := by
  simp only [pot, Pi.add_apply, mul_add, sum_add_distrib, ind, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_mem]

theorem sum_lt_of_downset {t0 t : Finset (Fin n)} (hdown : ∀ i ∈ t0, ∀ j : Fin n, j ≤ i → j ∈ t0)
    (hcard : t.card = t0.card) (hne : t ≠ t0) :
    ∑ i ∈ t, (n - (i : ℕ)) < ∑ i ∈ t0, (n - (i : ℕ)) := by
  classical
  set A := t0 \ t
  set B := t \ t0
  have h1 : ∑ i ∈ t, (n - (i : ℕ)) = ∑ i ∈ B, (n - (i : ℕ)) + ∑ i ∈ t ∩ t0, (n - (i : ℕ)) := by
    rw [← sum_sdiff (inter_subset_left : t ∩ t0 ⊆ t), sdiff_inter_self_left]
  have h2 : ∑ i ∈ t0, (n - (i : ℕ)) = ∑ i ∈ A, (n - (i : ℕ)) + ∑ i ∈ t ∩ t0, (n - (i : ℕ)) := by
    rw [← sum_sdiff (inter_subset_right : t ∩ t0 ⊆ t0), sdiff_inter_self_right]
  have hc1 : t.card = B.card + (t ∩ t0).card := by
    rw [← card_sdiff_add_card_inter t t0]
  have hc2 : t0.card = A.card + (t ∩ t0).card := by
    rw [← card_sdiff_add_card_inter t0 t, inter_comm]
  have hAB : A.card = B.card := by omega
  have hB : B.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hB
    apply hne
    have hsub : t ⊆ t0 := sdiff_eq_empty_iff_subset.mp hB
    exact eq_of_subset_of_card_le hsub (by omega)
  set b0 := B.min' hB
  have hb0 : b0 ∈ B := min'_mem B hB
  have hAb : ∀ a ∈ A, (a : ℕ) < b0 := by
    intro a ha
    by_contra hle
    replace hle := not_lt.mp hle
    have : b0 ∈ t0 := hdown a (mem_sdiff.mp ha).1 b0 (Fin.le_def.mpr hle)
    exact (mem_sdiff.mp hb0).2 this
  have hsB : ∑ i ∈ B, (n - (i : ℕ)) ≤ B.card • (n - (b0 : ℕ)) := by
    refine sum_le_card_nsmul _ _ _ fun b hb => ?_
    have : b0 ≤ b := min'_le B b hb
    have : (b0 : ℕ) ≤ b := Fin.le_def.mp this
    omega
  have hsA : A.card • (n - (b0 : ℕ) + 1) ≤ ∑ i ∈ A, (n - (i : ℕ)) := by
    refine card_nsmul_le_sum _ _ _ fun a ha => ?_
    have h := hAb a ha
    have : (b0 : ℕ) < n := b0.isLt
    omega
  have hBpos : 0 < B.card := card_pos.mpr hB
  rw [smul_eq_mul] at hsA hsB
  rw [h1, h2]
  have : B.card * (n - (b0 : ℕ)) < A.card * (n - (b0 : ℕ) + 1) := by
    rw [hAB, Nat.mul_add, Nat.mul_one]
    omega
  omega

def IsPieri {A : Type*} [CommRing A] (c : ℕ → A) (u : (Fin n → ℕ) → A) : Prop :=
  (∀ l : Fin n → ℕ, Antitone l → ∀ t : Finset (Fin n), ¬ Antitone (l + ind t) →
      u (l + ind t) = 0) ∧
    ∀ l : Fin n → ℕ, Antitone l → ∀ k, 1 ≤ k → k ≤ n →
      ∑ t ∈ powersetCard k (univ : Finset (Fin n)), u (l + ind t) = c k * u l

variable {A : Type*} [CommRing A]

theorem IsPieri.mem {c : ℕ → A} {u : (Fin n → ℕ) → A} (hu : IsPieri c u) (M : AddSubgroup A)
    (hc : ∀ k a, a ∈ M → c k * a ∈ M) (h0 : u 0 ∈ M) : ∀ μ, Antitone μ → u μ ∈ M := by
  classical
  intro μ hμ
  induction h : pot μ using Nat.strong_induction_on generalizing μ with
  | _ N ih =>
  by_cases hz : μ = 0
  · subst hz; exact h0
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd (funext fun i => Fin.elim0 i) hz
    · exact h0
  set z : Fin n := ⟨0, hn⟩
  have hzle : ∀ i : Fin n, z ≤ i := fun i => Fin.le_def.mpr (Nat.zero_le _)
  set t0 := univ.filter fun i => μ i = μ z
  have hz1 : 1 ≤ μ z := by
    obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
      by_contra hc
      exact hz (funext fun i => by simpa using not_exists.mp hc i)
    have := hμ (hzle i)
    omega
  have hzt : z ∈ t0 := by simp [t0]
  have hdown : ∀ i ∈ t0, ∀ j : Fin n, j ≤ i → j ∈ t0 := by
    intro i hi j hj
    simp only [t0, mem_filter, mem_univ, true_and] at hi ⊢
    have a1 := hμ hj
    have a2 := hμ (hzle j)
    omega
  set l : Fin n → ℕ := fun i => μ i - ind t0 i
  have hlμ : l + ind t0 = μ := by
    funext i
    simp only [Pi.add_apply, l, ind]
    split_ifs with hi
    · simp only [t0, mem_filter, mem_univ, true_and] at hi
      omega
    · omega
  have hl : Antitone l := by
    intro i j hij
    simp only [l, ind, t0, mem_filter, mem_univ, true_and]
    have a1 := hμ hij
    have a2 := hμ (hzle i)
    have a3 := hμ (hzle j)
    split_ifs <;> omega
  have hk1 : 1 ≤ t0.card := card_pos.mpr ⟨z, hzt⟩
  have hkn : t0.card ≤ n := by simpa using card_le_univ t0
  have hP := hu.2 l hl t0.card hk1 hkn
  have hmem : t0 ∈ powersetCard t0.card (univ : Finset (Fin n)) := by simp
  rw [← add_sum_erase _ _ hmem, hlμ] at hP
  have hpotμ : pot μ = pot l + ∑ i ∈ t0, (n - (i : ℕ)) := by rw [← hlμ, pot_add_ind]
  have hpos : 0 < ∑ i ∈ t0, (n - (i : ℕ)) := by
    have h1 : n - (z : ℕ) ≤ ∑ i ∈ t0, (n - (i : ℕ)) :=
      single_le_sum (f := fun i : Fin n => n - (i : ℕ)) (fun i _ => Nat.zero_le _) hzt
    have h2 : (z : ℕ) = 0 := rfl
    omega
  have hlM : u l ∈ M := ih (pot l) (by omega) l hl rfl
  have hrest : ∑ t ∈ (powersetCard t0.card (univ : Finset (Fin n))).erase t0, u (l + ind t) ∈ M := by
    refine M.sum_mem fun t ht => ?_
    obtain ⟨hne, ht⟩ := mem_erase.mp ht
    have htc : t.card = t0.card := (mem_powersetCard.mp ht).2
    by_cases ha : Antitone (l + ind t)
    · refine ih (pot (l + ind t)) ?_ _ ha rfl
      rw [pot_add_ind, ← h, hpotμ]
      have := sum_lt_of_downset hdown htc hne
      omega
    · rw [hu.1 l hl t ha]; exact M.zero_mem
  have : u μ = c t0.card * u l - ∑ t ∈ (powersetCard t0.card (univ : Finset (Fin n))).erase t0,
      u (l + ind t) := by rw [← hP]; ring
  rw [this]
  exact M.sub_mem (hc _ _ hlM) hrest

theorem IsPieri.sub {c : ℕ → A} {u v : (Fin n → ℕ) → A} (hu : IsPieri c u) (hv : IsPieri c v) :
    IsPieri c (u - v) := by
  refine ⟨fun l hl t ht => ?_, fun l hl k hk1 hkn => ?_⟩
  · simp [hu.1 l hl t ht, hv.1 l hl t ht]
  · simp only [Pi.sub_apply, sum_sub_distrib, hu.2 l hl k hk1 hkn, hv.2 l hl k hk1 hkn]
    ring

theorem IsPieri.eq {c : ℕ → A} {u v : (Fin n → ℕ) → A} (hu : IsPieri c u) (hv : IsPieri c v)
    (h0 : u 0 = v 0) : ∀ μ, Antitone μ → u μ = v μ := by
  intro μ hμ
  have := (hu.sub hv).mem ⊥ (fun k a ha => by simp [(AddSubgroup.mem_bot).mp ha])
    (by simp [h0]) μ hμ
  simpa [sub_eq_zero] using this

theorem IsPieri.map {B : Type*} [CommRing B] (f : A →+* B) {c : ℕ → A} {u : (Fin n → ℕ) → A}
    (hu : IsPieri c u) : IsPieri (fun k => f (c k)) (fun μ => f (u μ)) := by
  refine ⟨fun l hl t ht => by simp [hu.1 l hl t ht], fun l hl k hk1 hkn => ?_⟩
  rw [← map_sum, hu.2 l hl k hk1 hkn, map_mul]

end Selberg.Automorphic.RS
