module

public import Lib.Entropy.Basic

@[expose] public section

open Function Real Finset
open Fintype (card)
open scoped BigOperators

namespace Discrete

variable {Γ α Θ : Type} {κ : Γ → α}

variable (κ) in

abbrev Table := ∀ t : Γ, {s // κ s = κ t}

instance : Nonempty (Table κ) := ⟨fun t => ⟨t, rfl⟩⟩

theorem Table.exists_rest [Finite Γ] [Nonempty Γ] (κ : Γ → α) :
    ∃ A : Γ × Table κ → Table κ,
      (Bijective fun p : Γ × Table κ => ((p.2 p.1 : Γ), A p)) ∧
      ∀ {e e' : Γ} {f f' : Table κ}, (κ (f e), A (e, f)) = (κ (f' e'), A (e', f')) ↔
        e = e' ∧ ∀ t ≠ e, f t = f' t := by
  classical
  let ρ (e) := invFun κ (κ e)
  have base (e) : κ (ρ e) = κ e := invFun_eq ⟨_, rfl⟩
  let A (p : Γ × Table κ) : Table κ := fun t =>
    ⟨if t = ρ p.1 then p.1 else if t = p.1 then p.2 (ρ p.1) else p.2 t, by
      split_ifs <;> simp [*, (p.2 _).2]⟩
  refine ⟨A, (and_iff_right_of_imp fun names => ?coordinates).2 fun {e e' f f'} => ?names⟩
  case names =>
    rw [Prod.mk.injEq, (f e).2, (f' e').2]
    constructor
    ·
      rintro ⟨fibre, tables⟩
      have same (t) := congr(($tables t).1)
      obtain rfl : e = e' := by simpa [A, ρ, fibre] using same (ρ e)
      exact ⟨rfl, fun t ne => by grind only [same t, same e]⟩
    ·
      rintro ⟨rfl, others⟩
      by_cases same : ρ e = e <;> simp +contextual [A, others, same]
  case coordinates =>
    refine Finite.injective_iff_bijective.1 fun (e, f) (e', f') eq => ?_
    obtain ⟨rfl, others⟩ := names.1 congr(Prod.map κ id $eq)
    exact Prod.ext rfl (funext fun t => by grind only)

variable [Fintype Γ]

open Classical in
variable (κ) in

theorem card_mul_entropy_add :
    card Γ * univ.entropy κ + log (card (Table κ)) = card Γ * log (card Γ) := by
  have tables : card (Table κ) = ∏ t, #(univ.fibre κ t) := by simp [Fintype.card_subtype, fibre]
  have ne_zero (t) : (#(univ.fibre κ t) : ℝ) ≠ 0 :=
    mod_cast (fibre_nonempty (mem_univ _)).card_ne_zero
  rw [tables]
  simp [Finset.entropy, surprisal_eq_log_sub (X := κ), log_prod fun t _ => ne_zero t]

theorem entropy_pair_add_le [Fintype Θ] [Nonempty Θ] {e u : Θ → Γ} (hu : IsBalanced u)
    (same : ∀ p, κ (e p) = κ (u p)) :
    univ.entropy (fun p => (e p, u p)) + univ.entropy κ ≤ 2 * log (card Γ) := by
  have := Nonempty.map u ‹_›
  have given := calc univ.condEntropy u e
    _ ≤ 𝔼 p, log #(univ.fibre κ (e p)) := by
      simpa using condEntropy_le_expect (t := univ.fibre κ) (by simp [same]) 0
    _ = 𝔼 t, log #(univ.fibre κ t) := by simp only [fibre_congr (same _), ← hu.expect_comp]
    _ = log (card Γ) - univ.entropy κ := by
      simp [Finset.entropy, surprisal_eq_log_sub (X := κ), expect_sub_distrib]
  have le : univ.entropy e ≤ log (card Γ) := entropy_le_log_card univ_nonempty fun _ _ => mem_univ _
  grw [entropy_prod_eq, le, given]
  linarith

end Discrete
