module

public import Lib.Circuit.Logic

@[expose] public section

open Finset
open Fintype (card)

namespace Circuit

abbrev Node (k : ℕ) := Fin (2 ^ k)

variable {α β M : Type} [HasCode α] [HasCode β] [HasCode M] {ℓ : ℕ} {σ : GrowthScale}
  {k s w P : ℕ}

variable (ℓ σ s w) in

inductive IsLocal : ℕ → ∀ {β : Type} [HasCode β], ((Node k → α) → Node k → β) → Prop

  | start {P : ℕ} {β : Type} [HasCode β] {f : _ → β} (easy : HasCircuitOfLevel ℓ σ s f) :
      IsLocal P fun x j => f (j, x j)
  | round {P n : ℕ} {W β : Type} [HasCode W] [HasCode β] {F : _ → _ → W} {step : _ → β}
      (before : IsLocal P F) (short : size W ≤ w) (δ : Fin n → Node k)
      (easy : HasCircuitOfLevel ℓ σ s step) :
      IsLocal (P + n) fun x j => step ((j, x j), fun d => F x (j + δ d))

variable {F : (Node k → α) → Node k → β}

theorem IsLocal.mono (hF : IsLocal ℓ σ s w P F) {Q} (le : P ≤ Q) : IsLocal ℓ σ s w Q F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  induction hF with
  | start easy => exact .start easy
  | round _ short δ easy ih => exact add_assoc d .. ▸ (ih le_add_self).round short δ easy

open scoped Fin.CommRing in

theorem IsLocal.sum [AddCommMonoid M] {G : (Node k → α) → Node k → M}
    (before : IsLocal ℓ σ (s + 10) w P fun x j => (F x j, G x j)) (short : size (β × M) ≤ w)
    (add : HasCircuitOfLevel ℓ σ s fun z : M × M => z.1 + z.2) :
    IsLocal ℓ σ (s + 10) w (P + 2 * k) fun x j => (F x j, ∑ i, G x i) := by
  let step := fun ((_, y) : (Node k × α) × (Fin 2 → β × M)) => ((y 0).1, (y 0).2 + (y 1).2)
  have adds : HasCircuitOfLevel ℓ σ (s + 10) step := by first_order [add]
  have sums (n) : IsLocal ℓ σ (s + 10) w (P + 2 * n)
      fun x j => (F x j, ∑ i ∈ range (2 ^ n), G x (j + i)) := by
    induction n with
    | zero => simpa using before
    | succ n ih =>
      simpa [step, pow_succ, mul_two, sum_range_add, add_assoc] using!
        ih.round short ![0, 2 ^ n] adds
  have all (x j) : ∑ i ∈ range (2 ^ k), G x (j + i) = ∑ i, G x i := by
    simpa [sum_range] using Equiv.sum_comp (.addLeft j) (G x)
  simpa only [all] using sums k

variable (ℓ σ s w P F) in

structure ChannelProtocol where
  State : Type
  [code : HasCode State]
  δ : Fin P → Node k
  own : State → Node k × α
  word : Fin P → Bool → State → Bits w
  out : State → β
  run : (Node k → α) → Node k → State
  size_le : size State ≤ size (Node k × α) + P * w
  owns : HasCircuitOfLevel ℓ σ s own
  outs : HasCircuitOfLevel ℓ σ (s + 10) out
  words (c b) : HasCircuitOfLevel ℓ σ (s + 20) (word c b)
  unique (x t) : ((∀ j, own (t j) = (j, x j)) ∧
    ∀ j c, word c true (t j) = word c false (t (j + δ c))) ↔ t = run x
  out_run (x j) : out (run x j) = F x j

attribute [instance] ChannelProtocol.code

theorem IsLocal.exists_channels (hF : IsLocal ℓ σ s w P F) :
    Nonempty (ChannelProtocol ℓ σ s w P F) := by
  induction hF with
  | @start _ _ _ f easy =>
    exact ⟨{
      State := Node k × α, δ := 0, own := id, word := default, out := f, run x j := (j, x j)
      size_le := by simp
      owns := .id
      outs := easy.mono (by omega)
      words _ _ := .const _
      unique := by simp [funext_iff]
      out_run _ _ := rfl }⟩
  | @round _ n W _ _ _ _ step _ short δ' easy ih =>
    obtain ⟨C⟩ := ih
    let new (d : Fin n) : Bool → C.State × (Fin n → W) → Bits w
      | false => fun (t, _) => paddedCode w (C.out t)
      | true => fun (_, y) => paddedCode w (y d)
    let run (x j) := (C.run x j, fun d => C.out (C.run x (j + δ' d)))
    let word := Fin.append (fun c b (t, _) => C.word c b t) new
    refine ⟨{
      State := C.State × (Fin n → W), δ := Fin.append C.δ δ', own := fun (t, _) => C.own t
      out := fun (t, y) => step (C.own t, y), word, run
      size_le := by grw [size_prod, C.size_le, size_pi, short, Fintype.card_fin, add_mul, add_assoc]
      owns := C.owns.comp_fst
      outs := by first_order [easy, C.owns]
      words := ?words
      unique x t := ?unique
      out_run x j := by simp [run, C.out_run, ((C.unique x _).2 rfl).1 j] }⟩
    case words =>
      simp only [word, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      exact ⟨fun c b => (C.words c b).comp_fst, fun d b => by cases b <;> first_order [C.outs]⟩
    obtain ⟨t, y, rfl⟩ : ∃ t' y, t = Function.prod t' y := ⟨_, _, rfl⟩
    calc _ ↔ ((∀ j, C.own (t j) = (j, x j)) ∧
              ∀ j c, C.word c true (t j) = C.word c false (t (j + C.δ c))) ∧
            ∀ j d, paddedCode w (y j d) = paddedCode w (C.out (t (j + δ' d))) := by
          simp [word, new, Fin.forall_fin_add, forall_and, and_assoc]
      _ ↔ t = C.run x ∧ ∀ j d, y j d = C.out (t (j + δ' d)) := by
          simp only [C.unique, (paddedCode_injective short).eq_iff]
      _ ↔ Function.prod t y = run x := by simp +contextual [run, funext_iff, forall_and]

end Circuit
