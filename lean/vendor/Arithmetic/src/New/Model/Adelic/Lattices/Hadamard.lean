module

public import New.Model.Adelic.Lattices.StepLattice

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice

noncomputable section

namespace Gaussian.LocalLogVolumeFamily

open ConvexLogVolume GaussianModel.Definable

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (h : LocalLogVolumeFamily K)

def trivialLattices : h.placeModule.IntegralStructure (𝓞 K) h.model.M where
  __ := h.toRays
  isLax := ⟨fun t _ _ => h.toRays.isLax.mem_hom (t.mapAlgebraMap K)⟩

theorem trivialLattices_app_box (a : ι → Label) :
    h.trivialLattices.app (.box fun i => h.stepInClosure (a i)) = .box fun i => h.step (a i) :=
  h.trivialLattices.isLax.map_box _

theorem truncatedIndex_trivialLattices_le (A : h.model.Definable) (p : Matrix ι A.ι (𝓞 K)) (n) :
    h.trivialLattices.truncatedIndex p A.sub n ≤ 0 := by
  obtain ⟨w, defines⟩ : ∃ w : PPFormula (𝓞 K) Label A.ι,
      w.eval (algebraMap _ K) h.stepInClosure = A.sub :=
    PPFormula.exists_eval_eq (h.model.steps_union_bot_top.trans h.steps_model).le A.mem
  set L := h.trivialLattices
  let V : h.model.M.Sub _ := .box (h.stepInClosure <| w.label ·)
  let v := w.eqn.fromRows (p * w.out)
  have count : (L.lattice V n).conditions (v.mapAlgebraMap K) (ball _ n _) =
      n * dim (V.map (v.mapAlgebraMap K)) := by
    rw [IntegralStructure.lattice, trivialLattices_app_box, h.conditions_eq_mul]
    exact congrArg _ (h.dim_span_step ..).symm
  calc
    _ ≤ L.truncatedIndex (p * w.out) (V.infKer (w.eqn.mapAlgebraMap K)) n :=
        defines ▸ L.truncatedIndex_map_le ..
    _ ≤ L.truncatedIndex v V n := L.truncatedIndex_infKer_le ..
    _ = 0 := by linarith [L.conditions_lattice v V n]

variable (L : GlobalLattices h.model)

local notation "δ[" s ", " A ", " n "]" =>
  countDefect h s (IntegralStructure.lattice (trivialLattices h) (sub A) n) fun 𝔭 =>
    IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub A) n

def IsHadamardConst (A : h.model.Definable) (y : ℝ) : Prop :=
  ∀ ⦃ρ : Type⦄ [Fintype ρ] (v : Matrix ρ A.ι (𝓞 K)) (n : ℕ) (d : ρ → ℕ), (∀ j, d j ≤ n) →
    ∀ᶠ s in .atTop, δ[s, A, n] v d ≤ y + v.hadamardSize

theorem isHadamardConst_box (U : ι → h.model.steps) :
    h.IsHadamardConst h.localLattices (box U) (Fintype.card ι * Real.log 2) := by
  intro _ _ v n d le
  choose a ha using fun i => h.steps_model.le (U i).2
  have over_K : h.trivialLattices.app (box U).sub = .box fun i => h.step (a i) := by
    simpa only [← ha] using h.trivialLattices_app_box a
  have at_prime (𝔭) : (h.localLattices 𝔭).app (box U).sub =
      .box fun i => (h.Δ 𝔭).step (a i) :=
    ((Reduction.isLax _).map_box _).trans (by simp only [← ha, localLattices_step])
  filter_upwards with s
  simpa only [IntegralStructure.lattice, over_K, at_prime] using!
    le_of_abs_le (h.abs_countDefect_le s v a le)

namespace IsHadamardConst

variable {h L} {A B : h.model.Definable} {y : ℝ} (bound : h.IsHadamardConst L A y)
include bound

theorem nonneg : 0 ≤ y := by
  obtain ⟨s, le⟩ := (bound (0 : Matrix Empty A.ι _) 0 0 nofun).exists
  simpa [countDefect, Sub.conditions_eq, hadamardSize] using le

theorem map (f : B.ι → A.ι) (eq : B.sub = A.sub.map (selectionMatrix K f)) :
    h.IsHadamardConst L B y := fun _ _ v n d le => by
  let w := selectionMatrix (𝓞 K) f
  rw [← selectionMatrix_map (algebraMap (𝓞 K) K)] at eq
  filter_upwards [bound (v * w) n d le] with s bound
  calc δ[s, B, n] v d
    _ ≤ δ[s, A, n] (v * w) d := by
        rw [eq]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        obtain ⟨-, le_index⟩ :=
          h.trivialLattices.conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        obtain ⟨nonneg, -⟩ := (L 𝔭).conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        linarith [h.truncatedIndex_trivialLattices_le A w n]
    _ ≤ y + (v * w).hadamardSize := bound
    _ ≤ y + v.hadamardSize := by grw [hadamardSize_mul_selectionMatrix_le]

theorem infKer (p : Matrix ι A.ι (𝓞 K)) (s k) : h.IsHadamardConst L (A.infKer p)
    (p.hadamardSize - L.index s k p A.sub + y) := fun _ _ v n d le => by
  let w := p.fromRows v
  let d' : ι ⊕ _ → ℕ := Sum.elim (fun _ => n + k) d
  have le' : ∀ j, d' j ≤ n + k := by simpa [d'] using fun j => le_add_right (le j)
  filter_upwards [bound w (n + k) d' le', Filter.eventually_ge_atTop s]
    with s' bound subset
  calc δ[s', A.infKer p, n] v d
    _ ≤ δ[s', A, n + k] w d' - L.index s' k p A.sub := by
        simp only [countDefect, index, ← sum_sub_distrib, ← mul_sub]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        linarith! [(h.trivialLattices.conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).2,
          h.truncatedIndex_trivialLattices_le A p (n + k),
          ((L 𝔭).conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).1]
    _ ≤ y + w.hadamardSize - L.index s k p A.sub := by grw [bound, index_mono _ subset]
    _ = p.hadamardSize - L.index s k p A.sub + y + v.hadamardSize := by
        linarith! [hadamardSize_fromRows p v]

end IsHadamardConst

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix Sum.elim_eq_iff Sum.comp_elim Sum.elim_comp_map

theorem hadamardBound (x) (built : Builds h.localLattices zero zero x) : 0 ≤ x := by
  let C (A : h.model.Definable) (y : ℝ) := ∀ ⦃μ : Type⦄ [Fintype μ] (V : μ → h.model.steps),
    h.IsHadamardConst h.localLattices (A.directSum (box V)) (y + Fintype.card μ * Real.log 2)
  have moves {A B x y} (built : Builds h.localLattices A B x) (bound : C A y) : C B (x + y) := by
    induction built generalizing y with
    | trans _ _ first second => simpa only [add_assoc] using second (first bound)
    | @box ν _ B U =>
      intro μ _ V
      have regrouped : h.IsHadamardConst h.localLattices ((B.directSum (box U)).directSum (box V))
          (y + Fintype.card (ν ⊕ μ) * Real.log 2) :=
        (bound (Sum.elim U V)).map (Equiv.sumAssoc ..)
          (by simp [Equiv.sumAssoc, ← Function.comp_assoc, and_assoc])
      simpa [add_mul, add_assoc, add_left_comm y] using regrouped
    | map f eq =>
      intro μ _ V
      simpa only [zero_add] using (bound V).map _ (directSum_eq_map eq (box V))
    | infKer p s n =>
      intro μ _ V
      rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n (box V), add_assoc]
      exact (bound V).infKer ..
  have start : C zero 0 := fun μ _ V => by
    rw [zero_add]
    exact (h.isHadamardConst_box V).map _ (zero_directSum_eq_map _)
  simpa using (moves built start (nofun : Empty → _)).nonneg

end Gaussian.LocalLogVolumeFamily
