module

public import Lib.Growth.Logarithm

@[expose] public section

open Real
open scoped BigOperators

namespace Finset

variable {Ω Ω' α β : Type*} (s : Finset Ω)

open Classical in

noncomputable def fibre (X : Ω → α) (ω : Ω) : Finset Ω := {ω' ∈ s | X ω' = X ω}

open Classical in

noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s

variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}

@[simp] theorem mem_fibre {ω ω' : Ω} : ω' ∈ s.fibre X ω ↔ ω' ∈ s ∧ X ω' = X ω := by
  simp [fibre]

theorem fibre_nonempty {ω : Ω} (hω : ω ∈ s) : (s.fibre X ω).Nonempty := ⟨ω, by simp [hω]⟩

theorem fibre_congr {ω ω' : Ω} (h : X ω = X ω') : s.fibre X ω = s.fibre X ω' := by
  rw [fibre, fibre, h]

theorem fibre_prod (ω : Ω) : s.fibre (fun ω ↦ (X ω, Y ω)) ω = (s.fibre X ω).fibre Y ω := by
  ext
  simp [and_assoc]

theorem prob_nonneg : 0 ≤ s.prob E := by
  unfold prob
  positivity

theorem prob_eq_expect [DecidablePred E] : s.prob E = 𝔼 ω ∈ s, if E ω then (1 : ℝ) else 0 := by
  rw [prob, expect_eq_sum_div_card, sum_boole]
  congr!

theorem expect_comp_eq_sum {t : Finset α} (maps : ∀ ω ∈ s, X ω ∈ t) (f : α → ℝ) :
    𝔼 ω ∈ s, f (X ω) = ∑ a ∈ t, s.prob (X · = a) * f a := by
  classical
  simp only [prob_eq_expect, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (by simp +contextual [maps])

theorem expect_expect_fibre_self (Y : Ω → β) (f : Finset Ω → Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f (s.fibre Y ω) ω' = 𝔼 ω ∈ s, f (s.fibre Y ω) ω := by
  set t := s.fibre Y
  simp only [expect_eq_sum_div_card, sum_div (t _)]
  congr 1
  calc _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω) ω' / #(t ω) := sum_comm' (by grind [mem_fibre])
    _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω') ω' / #(t ω') := by
        congr! 2 with _ _ _ mem
        rw [show t _ = t _ from fibre_congr (mem_fibre.1 mem).2]
    _ = _ := sum_congr rfl fun _ mem ↦ by simp [t, mul_div_cancel₀, (fibre_nonempty mem).ne_empty]

theorem expect_expect_fibre (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f ω' = 𝔼 ω ∈ s, f ω :=
  expect_expect_fibre_self Y fun _ ↦ f

theorem prob_mono (h : ∀ ω ∈ s, E ω → F ω) : s.prob E ≤ s.prob F := by
  classical
  simp only [prob_eq_expect]
  exact expect_le_expect (by grind)

theorem prob_eq_zero_iff : s.prob E = 0 ↔ ∀ ω ∈ s, ¬ E ω := by
  simp +contextual [prob, eq_empty_iff_forall_notMem]

theorem prob_pos {ω : Ω} (hω : ω ∈ s) (hE : E ω) : 0 < s.prob E :=
  prob_nonneg.lt_of_ne' fun zero ↦ prob_eq_zero_iff.1 zero ω hω hE

theorem prob_eq_one (hs : s.Nonempty) (h : ∀ ω ∈ s, E ω) : s.prob E = 1 := by
  classical simp [prob, filter_true_of_mem h, hs.ne_empty]

theorem prob_product (s : Finset Ω) (t : Finset Ω') (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = s.prob E * t.prob G := by
  classical
  simp only [prob, div_mul_div_comm, ← Nat.cast_mul, ← card_product, ← filter_product]

theorem prob_product_fst {t : Finset Ω'} (ht : t.Nonempty) (E : Ω → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1) = s.prob E := by
  simpa [prob_eq_one ht] using prob_product s t E fun _ ↦ True

theorem prob_product_snd (hs : s.Nonempty) {t : Finset Ω'} (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ G ω.2) = t.prob G := by
  simpa [prob_eq_one hs] using prob_product s t (fun _ ↦ True) G

theorem prob_product_and {t : Finset Ω'} (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = (s ×ˢ t).prob (E ·.1) * (s ×ˢ t).prob (G ·.2) := by
  obtain empty | nonempty := (s ×ˢ t).eq_empty_or_nonempty
  · simp [empty, prob]
  · rw [prob_product, prob_product_fst nonempty.snd, prob_product_snd nonempty.fst]

end Finset
