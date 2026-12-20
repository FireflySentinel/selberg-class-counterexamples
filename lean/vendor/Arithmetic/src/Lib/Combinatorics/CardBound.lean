module

public import Mathlib

@[expose] public section

namespace Set

variable {α β : Type*} {s t : Set α} {x y : ℝ}

theorem Finite.exists_range_eq (finite : s.Finite) (nonempty : s.Nonempty) {n : ℕ}
    (le : s.ncard ≤ n) : ∃ t : Fin n → α, range t = s := by
  have := finite.fintype
  obtain ⟨t, onto⟩ : ∃ t : Fin n → s, t.Surjective := Function.exists_surjective_iff.2
    ⟨⟨fun _ ↦ nonempty.to_subtype.some⟩, Function.Embedding.nonempty_of_card_le (by simpa)⟩
  exact ⟨(↑) ∘ t, by simp [onto.range_comp]⟩

end Set

theorem Module.Basis.exists_map_eq_zero_abs_repr_le {κ M G : Type*} [Fintype κ] [Nonempty κ]
    [AddCommGroup M] [AddGroup G] [Finite G] (b : Basis κ ℤ M) (f : M →+ G) {t : ℝ} (nonneg : 0 ≤ t)
    (le : Nat.card G ≤ t ^ Fintype.card κ) : ∃ a ≠ 0, f a = 0 ∧ ∀ k, |(b.repr a k : ℝ)| ≤ t := by
  choose point coord using fun u : κ → Fin (⌊t⌋₊ + 1) ↦ b.equivFun.surjective (u ·)
  replace coord (u k) : b.repr (point u) k = u k := congrFun (coord u) k
  have lt : Nat.card G < Nat.card (κ → Fin (⌊t⌋₊ + 1)) := by
    rify [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := κ)]
    grw [le, ← Nat.lt_floor_add_one]
  obtain ⟨u, u', same : f (point u) = f (point u'), ne⟩ :=
    Function.not_injective_iff.1 (mt (Nat.card_le_card_of_injective (f ∘ point)) lt.not_ge)
  have close (k) : |b.repr (point u - point u') k| ≤ ⌊t⌋₊ := by grind [Finsupp.sub_apply]
  refine ⟨point u - point u', ?_, by simp [same],
    fun k ↦ (Nat.floor_le nonneg).trans' (mod_cast close k)⟩
  simpa [sub_eq_zero, b.ext_elem_iff, coord, Fin.val_inj, funext_iff] using ne
