module

public import Lib.Circuit.Basic

@[expose] public section

namespace Circuit

variable {α : Type} [HasCode α] {n : ℕ}

theorem isCheckedOnPairs_of_computes {V : Type} {G : Finset (α → Bits n)} {var : V → α → Bits n}
    (computed : ∀ ν i, Computes G fun y => var ν y i)
    (inputs : ∀ q, ∃ ν i, ∀ y, var ν y i = code y q)
    (gates : ∀ w ∈ G, (∀ i, Computes G fun y => w y i) → ∃ ν, var ν = w) :
    IsCheckedOnPairs var := by
  intro η pairs
  choose holder place holder_eq using inputs
  obtain ⟨y, code_y⟩ : ∃ y : α, ∀ q, η (holder q) (place q) = code y q :=
    isCheckedOnPairs_code _ fun q q' => (pairs (holder q) (holder q')).imp (by grind)
  have follows {ν i} (μ) (F : Bits n → Bool) (holds : ∀ z, var ν z i = F (var μ z)) :
      η ν i = F (η μ) := by grind [pairs ν μ]
  have right {u} (hu : Computes G u) {ν i} (holds : ∀ z, var ν z i = u z) : η ν i = u y := by
    induction hu generalizing ν i with
    | const b => exact follows ν (fun _ => b) holds
    | input q => rw [follows (holder q) (· (place q)) (by grind), code_y]
    | gate mem reads F ih =>
      obtain ⟨gate, rfl⟩ := gates _ mem reads
      have string : η gate = var gate y := funext fun j => ih j fun _ => rfl
      rw [follows gate F holds, string]
  exact ⟨y, fun ν => funext fun i => right (computed ν i) fun _ => rfl⟩

end Circuit
