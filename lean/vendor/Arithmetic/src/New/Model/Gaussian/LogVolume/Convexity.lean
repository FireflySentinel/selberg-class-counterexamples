module

public import Lib.Convex.Bounded
public import Lib.ValuedLattice.Basic

@[expose] public section

open Set

namespace MetricLattice

variable {L E : Type*} [Lattice L] [MetricLattice L] [AddCommGroup E] [Module ℝ E] {u : E → L}
  {p q r : E}

theorem sup_inf_sup_le_of_concaveOn_of_convexOn (concave : ConcaveOn ℝ univ fun a => val (u a))
    (convex : ConvexOn ℝ univ fun z : E × E => val (u z.1 ⊔ u z.2)) (mem : r ∈ segment ℝ p q) :
    (u p ⊔ u r) ⊓ (u r ⊔ u q) ≤ u r := by
  obtain ⟨θ, θ', hθ, hθ', sum, eq⟩ := mem
  have left : val (u p ⊔ u r) ≤ θ * val (u p) + θ' * val (u p ⊔ u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, p)) (mem_univ (p, q)) hθ hθ' sum
  have right : val (u r ⊔ u q) ≤ θ * val (u p ⊔ u q) + θ' * val (u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, q)) (mem_univ (q, q)) hθ hθ' sum
  have middle : θ * val (u p) + θ' * val (u q) ≤ val (u r) :=
    eq ▸ concave.2 (mem_univ p) (mem_univ q) hθ hθ' sum
  have join : val (u p ⊔ u q) ≤ val (u p ⊔ u r ⊔ (u r ⊔ u q)) := val_mono (by order)
  refine (eq_of_le_of_val_le (le_inf le_sup_right le_sup_left) ?_).ge
  linear_combination val_sup_add_val_inf (u p ⊔ u r) (u r ⊔ u q) + left + right + middle + join +
    val (u p ⊔ u q) * sum

variable {h : E →ₗ[ℝ] ℝ} (val_eq : ∀ a, val (u a) = h a)
include val_eq

theorem sup_inf_sup_le_of_convexOn
    (convex : ConvexOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊔ u (a 1) ⊔ (u (a 2) ⊔ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : (u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r := by
  let w (a : E) := u (b - r + a) ⊔ u a
  let start := ![b - r, 0, b - r, 0]
  have affine (a) : val (w a) = val (u (b - r) ⊔ u 0) + h a := by
    simpa [w, start] using
      convex.apply_add_eq_of_le_on_line (v := fun _ => a) (by simp [val_eq]) start
  have pairs : ConvexOn ℝ univ fun z : E × E => val (w z.1 ⊔ w z.2) := by
    simpa [start, Function.comp_def] using!
      (convex.translate_right start).comp_linearMap (.pi ![.fst .., .fst .., .snd .., .snd ..])
  have between : (w p ⊔ w r) ⊓ (w r ⊔ w q) ≤ w r := sup_inf_sup_le_of_concaveOn_of_convexOn
    (by simpa only [affine] using! (concaveOn_const _ convex_univ).add (h.concaveOn convex_univ))
    pairs mem
  simp only [w, sub_add_cancel] at between
  order

theorem inf_le_inf_sup_inf_of_concaveOn
    (concave : ConcaveOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊓ u (a 1) ⊓ (u (a 2) ⊓ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : u b ⊓ u r ≤ u b ⊓ u p ⊔ u b ⊓ u q :=
  sup_inf_sup_le_of_convexOn (L := Lᵒᵈ) (h := -h) (congrArg Neg.neg <| val_eq ·) concave.neg b mem

end MetricLattice
