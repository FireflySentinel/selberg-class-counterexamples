module

public import New.Foundations.Place.Pairing
public import New.Foundations.Sections.JetFiltration

@[expose] public section

open ParabolicBundle RankModule ValuedModule RealFiltration PlaceModule CatZeroCone
open scoped NNReal

noncomputable section

variable {O : Type} [CommRing O] {s t : O}

theorem ParabolicBundle.jetFiltration_eq_of_map_step_le (d : ℕ) {N : RankModule O}
    {E : N.Filtration} (raises : ∀ (n : ℕ) a, (E.step a).map ((s - t) ^ n • 1) ≤ E.step (a + n)) :
    jetFiltration (t : OnePoint O) d E = jetFiltration (s : OnePoint O) d E := by
  refine eq_of_le_of_mean_le (fun a v hv => ?_) (by simp [mean_jetFiltration])
  have powers (n : ℕ) {c v} (hv : v ∈ (E.step c).toSubmodule) :
      (s - t) ^ n • v ∈ (E.step (c + n)).toSubmodule := by
    simpa using! Sub.map_le_iff_forall_onTuples_mem.1 (raises n c) _ hv
  have shift : jetMatrix (s : OnePoint O) d = jetMatrix ↑(s - t) d * jetMatrix ↑t d := by
    simp [jetMatrix, substMatrix_mul_substMatrix, val_frame]
  refine Sub.mem_comap.2 (Sub.mem_box.2 fun j => ?_)
  rw [shift, Matrix.onTuples_mul, Matrix.onTuples_apply]
  refine sum_mem fun i _ => ?_
  have order_le : (i : ℝ) ≤ j + (i - j : ℕ) := mod_cast le_add_tsub
  have steps : E.step (a - i + (i - j : ℕ)) ≤ E.step (a - j) := E.antitone_step (by linarith)
  rw [jetMatrix_coe_apply, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (steps (powers _ (Sub.mem_box.1 (Sub.mem_comap.1 hv) i)))
