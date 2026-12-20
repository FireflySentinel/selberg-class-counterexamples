module

public import Mathlib

@[expose] public section

open Finset Equiv
open Function hiding swap
open Sum (inl inr)
open Fintype (card)

namespace Weave

variable {A B P : Type} {M : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [AddCommMonoid M]

variable (A B) in

structure Arrangement where
  colour : A → B
  rank : A ⊕ B ≃ Fin (card (A ⊕ B))

namespace Arrangement

instance : Fintype (Arrangement A B) := .ofEquiv _ (proxy_equiv% Arrangement A B)

instance [Nonempty B] : Nonempty (Arrangement A B) := ⟨Classical.arbitrary _, Fintype.equivFin _⟩

variable (ω : Arrangement A B) (p q : B → P)

def exchange (a : A) (b : B) : Arrangement A B :=
  ⟨update ω.colour a b, (swap (inl a) (inr b)).trans ω.rank⟩

def word (a : A) : P :=
  if ω.rank (inl a) < ω.rank (inr (ω.colour a)) then q (ω.colour a) else p (ω.colour a)

def pathEnd (b : B) (x : P) (a : A) : P := if ω.colour a = b then x else ω.word p q a

theorem card_nsmul_sum_eq_sum_exchange (f : Arrangement A B → A → M) :
    card B • ∑ ω, ∑ a, f ω a = ∑ ω : Arrangement A B, ∑ a, ∑ b, f (ω.exchange a b) a := by
  let Φ : Arrangement A B × A × B → Arrangement A B × A × B :=
    fun (ω, a, b) => (ω.exchange a b, a, ω.colour a)
  have undo : LeftInverse (fun (ω, a, old) =>
      (⟨update ω.colour a old, (ω.exchange a (ω.colour a)).rank⟩, a, ω.colour a)) Φ :=
    fun _ => by simp [Φ, exchange, ← Equiv.trans_assoc]
  simpa [Fintype.sum_prod_type, smul_sum] using
    (undo.injective.bijective_of_finite.sum_comp fun z => f z.1 z.2.1).symm

theorem card_nsmul_sum_colour (f : B → M) :
    card B • ∑ ω : Arrangement A B, ∑ a, f (ω.colour a) =
      ∑ _ω : Arrangement A B, ∑ _a : A, ∑ b, f b := by
  simp [card_nsmul_sum_eq_sum_exchange, exchange]

theorem card_nsmul_sum_le_sum_jumps_add_moves [Preorder M] [IsOrderedAddMonoid M]
    {ρ : (A → P) → (A → P) → M} (triangle : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (β γ : B → A → P) :
    card B • ∑ _ω : Arrangement A B, ∑ b, ρ (β b) (γ b) ≤
      card B • ∑ ω : Arrangement A B, ∑ b,
          (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) +
        ∑ ω : Arrangement A B, ∑ a, ∑ b,
          ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
  let line (ω : Arrangement A B) (b) (t : ℕ) (a) :=
    ω.pathEnd p q b (if ω.rank (inl a) < t then q b else p b) a
  let move (ω a) :=
    ρ (line ω (ω.colour a) (ω.rank (inl a))) (line ω (ω.colour a) (ω.rank (inl a) + 1))
  have step (ω b) (t : ℕ) : ρ (β b) (line ω b (t + 1)) ≤
      ρ (β b) (line ω b t) + ∑ a with ω.colour a = b ∧ ω.rank (inl a) = t, move ω a := by
    by_cases! passed : ∃ a, ω.colour a = b ∧ ω.rank (inl a) = t
    ·
      obtain ⟨a, rfl, rfl⟩ := passed
      grw [sum_eq_single_of_mem a (by simp) (by simp +contextual [Fin.val_inj]), ← triangle]
    ·
      have fixed : line ω b (t + 1) = line ω b t :=
        funext fun a => by simp +contextual [line, pathEnd, le_iff_lt_or_eq, passed]
      rw [fixed, sum_eq_zero (by grind), add_zero]
  have path (ω b) (t : ℕ) : ρ (β b) (line ω b t) ≤ ρ (β b) (ω.pathEnd p q b (p b)) +
      ∑ a with ω.colour a = b ∧ ω.rank (inl a) < t, move ω a := by
    induction t with
    | zero => simp [line]
    | succ t ih =>
      grw [step, ih, add_assoc, ← sum_union (by grind [disjoint_filter]), ← filter_or]
      simp [← and_or_left, ← le_iff_lt_or_eq]
  have paths (ω) : ∑ b, ρ (β b) (γ b) ≤ ∑ b,
      (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) + ∑ a, move ω a := by
    rw [← sum_fiberwise univ ω.colour, ← sum_add_distrib]
    gcongr with b
    grw [triangle _ (line ω b (card (A ⊕ B))), path, add_right_comm]
    simp [line, -Fintype.card_sum]
  have exchanged (ω : Arrangement A B) (a b) : move (ω.exchange a b) a =
      ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
    refine congrArg₂ ρ ?before ?after
    all_goals
      refine eq_update_iff.2 ⟨by simp [line, pathEnd, exchange], fun a' ne => ?_⟩
      by_cases ω.colour a' = b <;>
        simp [line, pathEnd, exchange, word, swap_apply_def, le_iff_lt_or_eq, Fin.val_inj, *]
  grw [sum_le_sum fun ω _ => paths ω, sum_add_distrib, nsmul_add,
    card_nsmul_sum_eq_sum_exchange move]
  simp only [exchanged, le_rfl]

end Arrangement

end Weave
