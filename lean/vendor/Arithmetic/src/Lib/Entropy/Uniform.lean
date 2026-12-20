module

public import Lib.Probability.Uniform

@[expose] public section

open Real
open scoped BigOperators

namespace Finset

variable {Ω α β : Type*} (s : Finset Ω)

noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))

protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)

noncomputable abbrev condSurprisal (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  (s.fibre Y ω).surprisal X (X ω)

noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := 𝔼 ω ∈ s, s.condSurprisal X Y ω

variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}

@[simp] theorem surprisal_const (a : α) : s.surprisal (fun _ ↦ a) a = 0 := by simp [surprisal, prob]

theorem surprisal_eq_log_sub (hω : ω ∈ s) : s.surprisal X (X ω) = log #s - log #(s.fibre X ω) := by
  rw [surprisal, prob, ← fibre, log_div, neg_sub]
  · exact mod_cast (fibre_nonempty hω).card_ne_zero
  · exact mod_cast card_ne_zero_of_mem hω

theorem surprisal_le_surprisal (hω : ω ∈ s) (h : ∀ χ ∈ s, X χ = X ω → Y χ = Y ω) :
    s.surprisal Y (Y ω) ≤ s.surprisal X (X ω) :=
  neg_le_neg (log_le_log (prob_pos hω rfl) (prob_mono h))

theorem entropy_le_of_factorsThrough (h : Y.FactorsThrough X) : s.entropy Y ≤ s.entropy X :=
  expect_le_expect fun _ hω ↦ surprisal_le_surprisal hω fun _ _ ↦ (h ·)

theorem sum_prob_eq_one (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    ∑ a ∈ t, s.prob (X · = a) = 1 := by
  simpa [hs] using (expect_comp_eq_sum ht 1).symm

theorem gibbs_inequality (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) (ℓ : α → ℝ) :
    s.entropy X ≤ 𝔼 ω ∈ s, ℓ (X ω) + log (∑ a ∈ t, exp (-ℓ a)) := by
  let p (a : α) := s.prob (X · = a)
  have exp_le := calc exp (s.entropy X - 𝔼 ω ∈ s, ℓ (X ω))
    _ = exp (∑ a ∈ t, p a * (s.surprisal X a - ℓ a)) := by
        rw [← expect_comp_eq_sum ht, expect_sub_distrib, Finset.entropy]
    _ ≤ ∑ a ∈ t, p a * exp (s.surprisal X a - ℓ a) :=
        convexOn_exp.map_sum_le (fun _ _ ↦ prob_nonneg) (sum_prob_eq_one hs ht) (by simp)
    _ ≤ ∑ a ∈ t, exp (-ℓ a) := sum_le_sum fun a _ ↦ by
        grw [le_exp_log (p a), ← exp_add]
        grind [surprisal]
  rwa [← sub_le_iff_le_add', le_log_iff_exp_le ((exp_pos _).trans_le exp_le)]

theorem entropy_le_log_card (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    s.entropy X ≤ log #t := by
  simpa using gibbs_inequality hs ht 0

theorem condEntropy_le_expect {t : β → Finset α} (ht : ∀ ω ∈ s, X ω ∈ t (Y ω)) (ℓ : β → α → ℝ) :
    s.condEntropy X Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (X ω) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
  calc s.condEntropy X Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy X :=
        (expect_expect_fibre_self Y fun t χ ↦ t.surprisal X (X χ)).symm
    _ ≤ 𝔼 ω ∈ s, (𝔼 χ ∈ s.fibre Y ω, ℓ (Y ω) (X χ) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
        expect_le_expect fun ω hω ↦ gibbs_inequality (fibre_nonempty hω) (by grind [mem_fibre]) _
    _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← expect_expect_fibre Y fun ω ↦ ℓ (Y ω) (X ω)]
        congr! 4 with ω _ χ hχ
        exact (mem_fibre.1 hχ).2.symm

theorem entropy_prod_eq : s.entropy (fun ω ↦ (X ω, Y ω)) = s.entropy X + s.condEntropy Y X := by
  refine (expect_congr rfl fun ω hω ↦ ?_).trans (expect_add_distrib ..)
  calc _ = log #s - log #((s.fibre X ω).fibre Y ω) := by
        rw [← fibre_prod, ← surprisal_eq_log_sub hω]
    _ = s.surprisal X (X ω) + s.condSurprisal Y X ω := by simp [surprisal_eq_log_sub, hω]

theorem condEntropy_le_entropy : s.condEntropy X Y ≤ s.entropy X := by
  classical
  have weight : ∀ a ∈ s.image X, exp (-s.surprisal X a) = s.prob (X · = a) :=
    forall_mem_image.2 fun ω hω ↦ by rw [surprisal, neg_neg, exp_log (prob_pos hω (by rfl))]
  grw [condEntropy_le_expect (t := fun _ ↦ s.image X) (fun _ ↦ mem_image_of_mem X)
    fun _ ↦ s.surprisal X, sum_congr rfl weight]
  exact expect_le_expect fun ω hω ↦ by simp [sum_prob_eq_one ⟨ω, hω⟩ fun _ ↦ mem_image_of_mem X]

end Finset
