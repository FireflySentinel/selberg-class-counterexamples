module

public import New.Model.Gaussian.Rank.MatrixLayout
public import New.Model.Gaussian.Spreading.Basic

@[expose] public section

open Finset Tensor Real Topology Filter TopologicalSpace Discrete NumberField
open Fintype (card)
open scoped Pointwise Classical

noncomputable section

theorem TopologicalSpace.NonemptyCompacts.exists_eventually_mem_convexHull
    (k : NonemptyCompacts Plane) : ∃ e ∈ k, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ φ in 𝓝 0, 0 < φ →
      ∀ x ∈ {-e} + k, δ • (0, 2⁻¹) + x ∈ convexHull ℝ {0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x} := by
  obtain ⟨p, hp, right⟩ := k.isCompact.exists_isMaxOn k.nonempty continuousOn_fst
  have face : IsCompact (k ∩ {x | p.1 ≤ x.1} : Set Plane) :=
    k.isCompact.inter_right (isClosed_le continuous_const continuous_fst)
  obtain ⟨e, ⟨he, rightmost : p.1 ≤ e.1⟩, lowest⟩ :=
    face.exists_isMinOn ⟨p, hp, le_refl p.1⟩ continuousOn_snd
  have side : ∀ x ∈ {-e} + k, x.1 ≤ 0 ∧ (0 ≤ x.1 → 0 ≤ x.2) := by
    rintro _ ⟨_, rfl, x, hx, rfl⟩
    simpa using ⟨(right hx).out.trans rightmost, fun le => lowest ⟨hx, rightmost.trans le⟩⟩
  refine ⟨e, he, fun δ ⟨pos, lt_one⟩ => ?_⟩
  have left : ∀ᶠ φ in 𝓝 0, ∀ x ∈ {-e} + k, 0 < max (2 * x.2 + δ) (φ * (2 * x.2 + δ) - x.1) :=
    (NonemptyCompacts.isCompact _).eventually_forall_of_forall_eventually fun x hx =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by grind [side x hx])
  filter_upwards [left] with φ left hφ x hx
  have nonpos : x.1 ≤ 0 := (side x hx).1
  have below : x.1 ≤ φ * (2 * x.2 + δ) :=
    (lt_max_iff.1 (left x hx)).elim (fun _ => nonpos.trans (by positivity)) (sub_pos.1 · |>.le)
  let w := ![φ * (1 - δ), -x.1 * (1 - δ), φ * (2 * x.2 + δ) - (1 + δ) * x.1]
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> nlinarith
  have total : 0 < ∑ i, w i := sum_pos' nonneg ⟨0, mem_univ _, mul_pos hφ (sub_pos.2 lt_one)⟩
  have mean : univ.centerMass w ![0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x] = δ • (0, 2⁻¹) + x := by
    rw [centerMass, inv_smul_eq_iff₀ total.ne']
    ext <;> simp [w, Fin.sum_univ_three] <;> ring
  exact mean ▸ centerMass_mem_convexHull _ nonneg total (by simp [Fin.forall_fin_succ])

namespace Gaussian

open Layout Partitions

variable {K κ ι : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]
  {k : NonemptyCompacts Plane}

theorem ghzRateOn_sub_gromovProduct_le {a b d : Plane}
    (mean : ∀ x ∈ k, d + x ∈ convexHull ℝ {0, a + x, b + x}) :
    let P := edge 1 b ⊔ edge 1 a
    F.ghzRateOn k - F.gromovProduct 0 a d ≤
      F.ghzRateOn (P ⊔ ({a} + k) ⊔ ({b} + k)) - F.ghzRateOn P := by
  intro P
  set Y := P ⊔ ({a} + k) ⊔ ({b} + k)
  have sides : ↑P = segment ℝ b 0 ∪ segment ℝ a 0 := by simp [P, coe_edge]
  have spans : ↑({d, a, b} + k) ⊆ convexHull ℝ (Y : Set Plane) := by
    rintro _ ⟨p, hp, x, hx : x ∈ k, rfl⟩
    have corners : {0, a + x, b + x} ⊆ (Y : Set Plane) := by
      simp [Y, Set.insert_subset_iff, right_mem_segment, *]
    obtain rfl | vertex := hp
    · exact convexHull_mono corners (mean x hx)
    · exact subset_convexHull _ _ (corners (.inr (by simpa using vertex)))
  have sum : F.ghzRateOn {d, a, b} + F.ghzRateOn k ≤ F.ghzRateOn Y :=
    (F.ghzRateOn_add ..).ge.trans (F.ghzRateOn_le_of_subset_convexHull spans)
  have corner := calc F.ghzRateOn P
    _ ≤ F.ghzRateOn {0, d, a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {d, a, b} + F.gromovProduct 0 a d := by
        apply F.ghzRateOn_insert_le <;> simp
  linarith

variable [Fintype κ] [Fintype ι] {n : ℕ}

abbrev logCardMinRowsColumns {A : Type} [Fintype A] (x : Fin n → κ × ι × A) : ℝ :=
  min (log (card (rearrangements (row ∘ x)))) (log (card (rearrangements (Prod.snd ∘ x))))

theorem size_mul_exp_le_size_refineByFibres_block {S b a} {x : Fin n → κ × ι × Patterns S}
    (m : Matrix κ ι (𝓞 K)) {P} (inside : S.fullEdges ≤ P) (C R) :
    let E := blockLayout b a x
    let μ := blockCoeff x m
    E.size F μ * exp ((F.ghzRateOn (P ⊔ C ⊔ R) - F.ghzRateOn P) * logCardMinRowsColumns x) ≤
      ((E.refineByFibres Block.column C).refineByFibres Block.row R).size F μ := by
  intro E μ
  set L := E.refineByFibres Block.column C
  have coeff_smul (τ : Equiv.Perm (Fin n)) (y) : μ (τ • y) = μ y :=
    τ.symm.prod_comp fun l => m (y.1 l).1 (y.1 l).2.1
  have symmetric (τ : Equiv.Perm (Fin n)) (p s t) :
      E.partitionAt p s t ↔ E.partitionAt p (τ • s) (τ • t) := .symm <|
    τ.symm.forall_congr_right (q := fun l => (arrayLayout S b a).partitionAt p (s.1 l) (t.1 l))
  have symmetric' (τ : Equiv.Perm (Fin n)) (p s t) :
      L.partitionAt p s t ↔ L.partitionAt p (τ • s) (τ • t) :=
    and_congr (symmetric τ ..) (by simp)
  set V := F.ghzRateOn
  let columns := log (card (rearrangements (Prod.snd ∘ x)))
  let rows := log (card (rearrangements (row ∘ x)))
  have first : E.size F μ * exp ((V (P ⊔ C) - V P) * columns) ≤ L.size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F blockLayout_column inside symmetric coeff_smul
  have second : L.size F μ * exp ((V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows) ≤
      (L.refineByFibres Block.row R).size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F (inf_le_left.trans blockLayout_row)
      (sup_le_sup_right inside _) symmetric' coeff_smul
  have gains : (V (P ⊔ C ⊔ R) - V P) * min rows columns ≤
      (V (P ⊔ C) - V P) * columns + (V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows := by
    rw [← sub_add_sub_cancel' (V (P ⊔ C)), add_mul]
    gcongr <;> simp [V, F.ghzRateOn_mono]
  grw [gains, exp_add, ← mul_assoc, first, second]
  exact size_nonneg ..

variable [F.IsCurved] {ε : ℝ} (hε : 0 < ε)
include hε

variable (κ k) in

theorem exists_eventually_ghzRateOn_sub_le : ∃ e ∈ k, ∀ᶠ S in lateStages, ∃ η ≥ 0,
    let P := edge 1 rowStart ⊔ edge 1 S.columnStart
    let k' := {-e} + k
    η * log (card (κ × Patterns S)) ≤ ε ∧ F.ghzRateOn k' - η ≤
      F.ghzRateOn (P ⊔ ({S.columnStart} + k') ⊔ ({rowStart} + k')) - F.ghzRateOn P := by
  obtain ⟨e, he, inside⟩ := k.exists_eventually_mem_convexHull
  refine ⟨e, he, eventually_lateStages (.of_forall fun I => ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  let ℓ := log (card (κ × Pattern I))
  have log_card {M : ℕ} (hM : 1 ≤ M) : log (card (κ × (Fin M → Pattern I))) ≤ M * ℓ := by
    have count : card (κ × (Fin M → Pattern I)) ≤ card (κ × Pattern I) ^ M := by
      grw [Fintype.card_prod, Fintype.card_prod, mul_pow, ← Nat.le_self_pow (by omega),
        Fintype.card_pi_const]
    simpa only [Nat.cast_pow, log_pow] using log_natCast_le_log_natCast count
  let limit (δ : ℝ) := 4 * δ / (1 + δ) / u ^ 4
  obtain ⟨δ, small, hδ⟩ : ∃ δ, limit δ * ℓ < ε ∧ δ ∈ Set.Ioo 0 1 := by
    have near : ∀ᶠ δ in 𝓝 0, limit δ * ℓ < ε :=
      ContinuousAt.eventually_lt (by fun_prop (disch := simp)) continuousAt_const (by simpa [limit])
    exact ((near.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  let η (M) := F.gromovProduct 0 (-(width u M, 2⁻¹)) (δ • rowStart)
  have converges : Tendsto (fun M : ℕ => M * η M) atTop (𝓝 (limit δ)) := by
    simpa only [one_smul, mul_one] using tendsto_mul_gromovProduct F u one_pos hδ.1
  have error : ∀ᶠ M : ℕ in atTop, M * η M * ℓ ≤ ε :=
    (converges.mul_const ℓ).eventually_le_const small
  filter_upwards [error, (tendsto_width u).eventually (inside δ hδ), eventually_ge_atTop 1]
    with M error thin hM
  have nonneg : 0 ≤ η M := F.gromovProduct_nonneg ..
  refine ⟨η M, nonneg, ?_, ghzRateOn_sub_gromovProduct_le (thin (by positivity))⟩
  calc η M * log (card (κ × (Fin M → Pattern I)))
    _ ≤ η M * (M * ℓ) := by grw [log_card hM]
    _ ≤ ε := by linarith

variable (k) in

theorem eventually_size_mul_exp_le (b a) (m : Matrix κ ι (𝓞 K)) :
    ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S) r,
      let E := blockLayout b a x
      let μ := blockCoeff x m
      (∀ P, (E.partitionAt.spread P fun _ => k).size F μ ≤ r) →
        E.size F μ * exp (F.ghzRateOn k * logCardMinRowsColumns x - n * ε) ≤ r := by
  obtain ⟨e, he, growth⟩ := exists_eventually_ghzRateOn_sub_le (F := F) κ k hε
  filter_upwards [growth, tendsto_ε.eventually (eventually_mem_Ioo 0)]
    with S ⟨η, hη, thin, grows⟩ ⟨_, (short : 2 * S.ε < 1)⟩ n x r E μ bound
  set k' := {-e} + k
  set A := S.columnStart
  set B := rowStart
  let L := (E.refineByFibres Block.column ({A} + k')).refineByFibres Block.row ({B} + k')
  have rows : log (card (rearrangements (row ∘ x))) ≤ n * log (card (κ × Patterns S)) := by
    simpa using log_natCast_le_log_natCast (set_fintype_card_le_univ (rearrangements (row ∘ x)))
  have error : η * logCardMinRowsColumns x ≤ n * ε := by
    grw [← thin, mul_left_comm, ← rows, logCardMinRowsColumns, min_le_left]
  have gain : E.size F μ * exp (F.ghzRateOn k * logCardMinRowsColumns x - n * ε) ≤ L.size F μ := by
    have nonneg : 0 ≤ E.size F μ := size_nonneg ..
    grw [← error, ← sub_mul, ← F.ghzRateOn_singleton_add k (-e), grows]
    exact size_mul_exp_le_size_refineByFibres_block m
      (sup_le_sup (edge_mono short.le) (edge_mono short.le)) ..
  refine gain.trans (ciSup_le fun Q => ?_)
  let T := E.partitionAt.spread (Q ∪ {A, B}) fun _ => k
  have moved {o q} (hq : q ∈ {o} + k') : q + e ∈ {o} + k := by
    simpa [k', ← SetLike.mem_coe, add_comm e, add_assoc] using hq
  have finer (q : Q) : T.partitionAt (q + e) ≤ L.partitionAt q := by
    refine fun s t known => ⟨⟨?own, fun hq => ?column⟩, fun hq => ?row⟩
    case own => exact spread_le (by simp) ⟨_, rfl, e, he, rfl⟩ known
    case column => exact blockLayout_column (spread_le (by simp [A]) (moved hq) known)
    case row => exact blockLayout_row (spread_le (by simp [B]) (moved hq) known)
  have le := comap_le_size F (μ := μ) finer
  rw [F.comap_add_const] at le
  exact le.trans (bound _)

end Gaussian
