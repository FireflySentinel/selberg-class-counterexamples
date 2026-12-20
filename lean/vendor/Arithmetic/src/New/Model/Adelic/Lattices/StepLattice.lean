module

public import New.Model.Gaussian.Main
public import New.Model.Adelic.Lattices.BuiltFrom

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Filter Topology PlaceModule
  MetricLattice Matrix

noncomputable section

namespace Gaussian.LocalLogVolumeFamily

variable {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ]
  (h : LocalLogVolumeFamily K) (𝔭 : HeightOneSpectrum (𝓞 K)) (s : Finset (HeightOneSpectrum (𝓞 K)))

def countDefect {P : HeightOneSpectrum (𝓞 K) → PlaceModule (𝓞 (AlgebraicClosure K))}
    (X : h.placeModule.Sub κ) (Y : ∀ 𝔭, (P 𝔭).Sub κ) (v : Matrix ρ κ (𝓞 K)) (d : ρ → ℕ) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm *
    (X.conditions (v.mapAlgebraMap K) (.box fun j => ball _ (d j) Unit) -
      (Y 𝔭).conditions (v.mapAlgebraMap _) (.box fun j => ball _ (d j) Unit))

open ConvexLogVolume

theorem abs_countDefect_le (v : Matrix ρ κ (𝓞 K)) (p : κ → _) {n : ℕ} {d : ρ → ℕ}
    (le : ∀ j, d j ≤ n) :
    |h.countDefect s ((Sub.box fun i => h.step (p i)).1 n)
      (fun 𝔭 => (Sub.box fun i => (h.Δ 𝔭).step (p i)).1 n) v d| ≤
        Fintype.card κ * Real.log 2 + v.hadamardSize := by
  classical
  let δ (t : NNReal) := h.countDefect s (ball _ 0 κ ⊓ .box (h.lattice ∘ (t • p)))
    (fun 𝔭 => ball _ 0 κ ⊓ .box ((h.Δ 𝔭).lattice ∘ (t • p))) v d
  have limit : Tendsto δ atTop (𝓝 _) := tendsto_finsetSum s fun 𝔭 _ => .const_mul _ <|
    (h.tendsto_conditions _ p (ball_le_box le)).sub (tendsto_conditions _ _ p (ball_le_box le))
  refine le_of_tendsto' limit.abs fun t => ?_
  let loss {ι} [Fintype ι] [DecidableEq ι] (w : Matrix ι κ (𝓞 K)) (q) :=
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (h.vol (w.mapAlgebraMap K).bordered (Sum.elim 0 q) -
      (h.Δ 𝔭).vol (w.mapAlgebraMap _).bordered (Sum.elim 0 q))
  have loss_mem {ι} [Fintype ι] [DecidableEq ι] (w : Matrix ι κ (𝓞 K)) q :
      0 ≤ loss w q ∧ loss w q ≤ w.hadamardSize := by
    simpa [loss, fromCols_map] using!
      h.sum_loss_mem_Icc s w.bordered_mulVec_surjective (Sum.elim 0 q)
  have split : δ t = loss (fromRows 1 v) (Sum.elim (t • p) (0, -d ·)) - loss 1 (t • p) := by
    rw [← Finset.sum_sub_distrib]
    refine s.sum_congr rfl fun 𝔭 _ => ?_
    simp [ball_eq_lattice, conditions_inf_box, conditions_ball, fromRows_map]
    ring
  rw [split, ← hadamardSize_one (K := K), ← hadamardSize_fromRows]
  refine abs_sub_le_of_nonneg_of_le (loss_mem ..).1 (loss_mem ..).2 (loss_mem ..).1 ?_
  grw [(loss_mem ..).2, hadamardSize_fromRows, ← v.hadamardSize_nonneg, add_zero]

theorem dim_span_step_eq (v : Matrix ρ κ (𝓞 K)) (p : κ → Label) :
    dim ((Sub.box fun i => (h.Δ 𝔭).step (p i)).map (v.mapAlgebraMap _)) =
      dim ((Sub.box fun i => h.stepInClosure (p i)).map (v.mapAlgebraMap K)) := by
  let A := Sub.box fun i => h.step (p i)
  let A' (𝔭) := Sub.box fun i => (h.Δ 𝔭).step (p i)
  let δ (m : ℕ) := h.countDefect {𝔭} (A.1 m) (fun 𝔭 => (A' 𝔭).1 m) v fun _ => m
  have near (m) : |δ m| ≤ Fintype.card κ * Real.log 2 + v.hadamardSize :=
    h.abs_countDefect_le {𝔭} v p fun _ => le_rfl
  have zero : Tendsto (fun m => δ m / m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by simpa using div_le_div_of_nonneg_right (near m) m.cast_nonneg)
      (tendsto_const_div_atTop_nhds_zero_nat _)
  have rates : Tendsto (fun m => δ m / m) atTop (𝓝 (𝔭.normalizedLogNorm *
      (dim (A.map (v.mapAlgebraMap K)) - dim ((A' 𝔭).map (v.mapAlgebraMap _))))) := by
    refine (((tendsto_conditions_div ..).sub (tendsto_conditions_div ..)).const_mul _).congr ?_
    simp [δ, countDefect, mul_div_assoc, sub_div, ball_eq_box (ι := ρ)]
  rw [h.dim_span_step, eq_comm]
  simpa [𝔭.normalizedLogNorm_pos.ne', sub_eq_zero] using tendsto_nhds_unique rates zero

theorem exists_integralStructure :
    ∃ L : (h.Δ 𝔭).placeModule.IntegralStructure (𝓞 K) h.model.M,
      (∀ g, L.IsEquivariant (h.model.action g) (rayAction _ ((h.Δ 𝔭).action g))) ∧
        ∀ p, L.app (h.stepInClosure p) = (h.Δ 𝔭).step p := by
  obtain ⟨r, steps, moves⟩ := exists_reduction h.dense_isDefinableFrom
    (h.model.steps_union_bot_top.trans h.steps_model).le _ (h.dim_span_step_eq 𝔭)
  have source (g p) : h.stepInClosure (g • p) = (h.model.action g).app (h.stepInClosure p) :=
    Subtype.ext (h.step_smul g p)
  exact ⟨⟨r⟩, fun g => moves (g • ·) (source g) ((h.Δ 𝔭).step_smul g), steps⟩

def localLattices : LocalLattices h.model 𝔭 where
  place := (h.Δ 𝔭).placeModule
  toIntegralStructure := (h.exists_integralStructure 𝔭).choose
  pow_le_annihilator e a mem := (h.Δ 𝔭).smul_mem_hom (h.hasOrderGE 𝔭 e a mem)
  placeAction := (h.Δ 𝔭).action
  isEquivariant := (h.exists_integralStructure 𝔭).choose_spec.1

theorem localLattices_step (p : Label) :
    (h.localLattices 𝔭).app (h.stepInClosure p) = (h.Δ 𝔭).step p :=
  (h.exists_integralStructure 𝔭).choose_spec.2 p

end Gaussian.LocalLogVolumeFamily
