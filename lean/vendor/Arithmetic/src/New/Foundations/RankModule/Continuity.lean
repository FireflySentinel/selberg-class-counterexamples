module

public import New.Foundations.RankModule.Definable

@[expose] public section

namespace ValuedModule

open MetricLattice

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J]

theorem relVal_infComap_le {X : M.Sub ι} {t : Matrix κ ι R} {B C : M.Sub κ} (maps : t ∈ X.hom C) :
    relVal X (X.infComap t B) ≤ relVal C B := by
  have image : X.mapSup t B ≤ C ⊔ B :=
    Sub.mapSup_le_iff.2 ⟨Sub.hom_mono le_rfl le_sup_left maps, le_sup_right⟩
  rw [relVal_of_ge (Sub.infComap_le_left ..), relVal_eq_val_sup_sub]
  linarith [val_mono image, val_mapSup_add_val_infComap X t B]

theorem relVal_le_sum {J α : Type} [LinearOrder α] {μ : J → Type} [∀ j, Fintype (μ j)]
    (s : Finset J) (g : J → α) (t : ∀ j, Matrix (μ j) ι R) {B C : ∀ j, M.Sub (μ j)} {X Y : M.Sub ι}
    (bound : ∀ x ∈ X, ∀ j ∈ s, (∀ k ∈ s, g k < g j → (t k).onTuples x ∈ B k) →
      (t j).onTuples x ∈ C j)
    (solutions : ∀ x ∈ X, (∀ j ∈ s, (t j).onTuples x ∈ B j) → x ∈ Y) :
    relVal X Y ≤ ∑ j ∈ s, relVal (C j) (B j) := by
  classical
  induction s using Finset.induction_on_min_value g generalizing X with
  | empty => exact relVal_nonpos_iff.2 (by simpa using! solutions)
  | insert j s notMem first ih =>
    let X' := X.infComap (t j) (B j)
    have cut : relVal X X' ≤ relVal (C j) (B j) :=
      relVal_infComap_le (Sub.mem_hom.2 fun x hx => bound x hx j (by simp) (by grind))
    have rest : relVal X' Y ≤ ∑ k ∈ s, relVal (C k) (B k) := by
      simp only [Finset.forall_mem_insert] at bound solutions
      exact ih (by grind [Sub.mem_infComap]) (by grind [Sub.mem_infComap])
    grw [relVal_triangle X X', cut, rest, Finset.sum_insert notMem]

theorem relVal_pi_le {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ)
    (A B : ∀ j, M.Sub (μ j)) :
    relVal (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, relVal (A j) (B j) :=
  relVal_le_sum _ (fun _ => 0) (fun j => .selectionMatrix R (e ∘ .mk j)) (by simp) (by simp)

@[fun_prop]
theorem continuous_mapSup (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.mapSup t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_mapSup

@[fun_prop]
theorem continuous_infComap (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.infComap t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_infComap

theorem continuous_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ) :
    Continuous (Sub.pi (M := M) e) := by
  refine (LipschitzWith.of_dist_le' (K := Fintype.card J) fun A B => ?_).continuous
  have le : dist (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, dist (A j) (B j) := by
    simpa only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib] using
      add_le_add (relVal_pi_le e A B) (relVal_pi_le e B A)
  grw [le, dist_le_pi_dist A B]
  simp

@[fun_prop]
theorem continuous_box : Continuous (Sub.box : (ι → M.Sub Unit) → M.Sub ι) := continuous_pi _

end ValuedModule
