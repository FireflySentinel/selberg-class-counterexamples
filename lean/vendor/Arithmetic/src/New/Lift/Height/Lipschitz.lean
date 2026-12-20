module

public import Lib.ValuedLattice.RealFiltration.LimitMap
public import New.Lift.FiltrationCone.CenteredPoints
public import New.ModP.Family.Entropy
public import New.Lift.Height.Limit
public import New.Lift.FibreHeight.Main

@[expose] public section

open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open ValuedModule (IsDefinableFrom)
open scoped NNReal RealInnerProductSpace House

noncomputable section

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {c c' : ℝ} {Λ Λ' G : ℝ≥0}
  {T : A → ℝ} {x y ξ : A} {ι : Type} [Fintype ι] {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F}
  {ν : ι ↪ OnePoint F} (integral : ∀ v, ν v = (b v).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range ν)

instance : Nonempty (heightWitnesses A) := ⟨_, zero_mem_heightWitnesses⟩

variable (Λ x) in

def lipschitzHeight (T : A → ℝ := 0) : ℝ :=
  ⨅ q : heightWitnesses A, q.1.2 - T q.1.1 + Λ * dist q.1.1 x

local notation "H" => @lipschitzHeight _ _ _ _

theorem IsLocalSum.neg_le_of_mem (hT : IsLocalSum Λ T) (mem : (ξ, c) ∈ heightWitnesses A) :
    -T x ≤ c - T ξ + Λ * dist ξ x := by
  linarith [nonneg_of_mem_heightWitnesses mem, hT.lipschitzWith.le_add_mul ξ x]

theorem lipschitzHeight_nonneg : 0 ≤ H Λ x :=
  le_ciInf fun q => by simpa using IsLocalSum.neg_le_of_mem (T := 0) inferInstance q.2

theorem lipschitzHeight_le [hT : IsLocalSum Λ T] (mem : (ξ, c) ∈ heightWitnesses A) :
    H Λ x T ≤ c - T ξ + Λ * dist ξ x :=
  ciInf_le ⟨-T x, Set.forall_mem_range.2 fun q => hT.neg_le_of_mem q.2⟩
    (⟨_, mem⟩ : heightWitnesses A)

theorem lipschitzHeight_le_of_mem [IsLocalSum Λ T] (mem : (ξ, c) ∈ heightWitnesses A) :
    H Λ ξ T ≤ c - T ξ := by
  simpa using lipschitzHeight_le (x := ξ) mem

theorem lipschitzHeight_zero [hT : IsLocalSum Λ T] : H Λ (0 : A) T = 0 := by
  have zero : T 0 = 0 := by simpa using hT.map_smul 0 0
  refine le_antisymm ?_ (le_ciInf fun q => ?_)
  · simpa [zero] using lipschitzHeight_le_of_mem (T := T) zero_mem_heightWitnesses
  · simpa [zero] using hT.neg_le_of_mem (x := 0) q.2

theorem lipschitzHeight_le_add_dist [IsLocalSum Λ T] : H Λ x T ≤ H Λ y T + Λ * dist x y :=
  le_ciInf_add fun q => by
    grw [lipschitzHeight_le q.2, dist_triangle_right _ x y, mul_add, add_assoc]

@[fun_prop]
theorem continuous_lipschitzHeight [IsLocalSum Λ T] : Continuous fun x : A => H Λ x T :=
  (LipschitzWith.of_le_add_mul Λ fun x y =>
    lipschitzHeight_le_add_dist (x := x) (y := y) (T := T)).continuous

theorem le_mul_lipschitzHeight {t : ℝ≥0}
    (le : ∀ ξ c, (ξ, c) ∈ heightWitnesses A → c' ≤ t * (c - T ξ + Λ * dist ξ x)) :
    c' ≤ t * H Λ x T :=
  (le_ciInf fun q => le _ _ q.2).trans_eq (Real.mul_iInf_of_nonneg t.coe_nonneg _).symm

theorem lipschitzHeight_smul [hT : IsLocalSum Λ T] (t : ℝ≥0) : H Λ (t • x) T = t * H Λ x T := by
  have le (t : ℝ≥0) (x : A) : H Λ (t • x) T ≤ t * H Λ x T :=
    le_mul_lipschitzHeight fun ξ c mem => by
      grw [lipschitzHeight_le (smul_mem_heightWitnesses mem t), dist_smul_smul, hT.map_smul]
      exact le_of_eq (by ring)
  obtain rfl | pos := eq_zero_or_pos t
  · simp [lipschitzHeight_zero]
  refine (le t x).antisymm ?_
  calc t * H Λ x T = t * H Λ (t⁻¹ • t • x) T := by rw [inv_smul_smul₀ pos.ne']
    _ ≤ t * (t⁻¹ * H Λ (t • x) T) := by grw [le t⁻¹]
    _ = H Λ (t • x) T := by simp [pos.ne']

theorem lipschitzHeight_localPerm_smul_le [IsLocalSum Λ T] {g : LocalPerm}
    (invariant : ∀ ξ, T (g • ξ) = T ξ) : H Λ (g • x) T ≤ H Λ x T :=
  le_ciInf fun q => by
    grw [lipschitzHeight_le (localPerm_smul_mem_heightWitnesses q.2 g), dist_smul, invariant]

theorem IsLocalSum.sub_le_lipschitzHeight (hT : IsLocalSum G T) : H Λ x - T x ≤ H (Λ + G) x T :=
  le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by
    grw [lipschitzHeight_le mem]
    push_cast [Pi.zero_apply]
    linarith [hT.lipschitzWith.le_add_mul ξ x]

theorem IsLocalSum.lipschitzHeight_le_sub (hT : IsLocalSum G T) :
    H (Λ + G) x T ≤ H (Λ + 2 * G) x - T x :=
  le_sub_iff_add_le.2 <| le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by
    grw [lipschitzHeight_le mem]
    push_cast [Pi.zero_apply, dist_comm ξ]
    linarith [hT.lipschitzWith.le_add_mul x ξ]

theorem IsDefinableApproximation.lipschitzHeight_le_sum_add [IsLocalSum Λ T] {R w}
    (h : IsDefinableApproximation R ξ w) {a : ι → ℕ → ℝ} {e : ι → ℝ} {g : ℕ → ℝ}
    (low : ∀ i, ∀ᶠ k in hyperfilter ℕ, a i k / k.factorial ^ 2 ≤ e i)
    (law : ∀ k, A.height (w k) ≤ ∑ i, a i k + g k)
    (limit : Tendsto (fun k => g k / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 c)) :
    H Λ ξ T ≤ ∑ i, e i + c - T ξ := by
  refine le_sub_iff_add_le.2 <| le_of_forall_gt_imp_ge_of_dense fun c' lt =>
    le_sub_iff_add_le.1 (lipschitzHeight_le_of_mem ⟨R, w, h, ?_⟩)
  filter_upwards [(limit.const_add _).eventually_le_const lt, eventually_all.2 low] with k le low
  grw [law, add_div, sum_div, low, le]

theorem exists_mem_heightWitnesses_of_lt (lt : H Λ x < c') :
    ∃ ξ c, (ξ, c) ∈ heightWitnesses A ∧ ‖ξ‖ ≤ 2 * ‖x‖ ∧ c + Λ * dist ξ x < c' := by
  obtain ⟨⟨⟨ξ, c⟩, mem⟩, witness⟩ := exists_lt_of_ciInf_lt lt
  rw [Pi.zero_apply, sub_zero] at witness
  obtain near | far := le_total (dist ξ x) (dist 0 x)
  · refine ⟨ξ, c, mem, ?_, witness⟩
    grw [norm_def, dist_triangle _ x, near, dist_comm, ← norm_def, two_mul]
  · refine ⟨0, 0, zero_mem_heightWitnesses, by simp [CatZeroCone.norm_nonneg], ?_⟩
    grw [far, nonneg_of_mem_heightWitnesses mem]
    exact witness

theorem le_sum_lipschitzHeight_add {x : ι → A}
    (le : ∀ (ξ : ι → A) (e : ι → ℝ), (∀ i, (ξ i, e i) ∈ heightWitnesses A) →
      (∀ i, ‖ξ i‖ ≤ 2 * ‖x i‖) → c ≤ ∑ i, (e i + Λ * dist (ξ i) (x i)) + c') :
    c ≤ ∑ i, H Λ (x i) + c' := by
  have near (ε) (pos : ε > 0) : c ≤ ∑ i, (H Λ (x i) + ε) + c' := by
    choose ξ e mem short lt using fun i =>
      exists_mem_heightWitnesses_of_lt (lt_add_of_pos_right (H Λ (x i)) pos)
    grw [le ξ e mem short, lt]
  simpa only [add_zero] using le_apply_zero near

theorem mem_closure_heightWitnesses (le : ∀ Λ, H Λ x ≤ c) :
    (x, c) ∈ closure (heightWitnesses A) := by
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε pos => ?_
  obtain ⟨Λ, large⟩ : ∃ Λ : ℕ, c + ε ≤ Λ * ε := by simpa using Archimedean.arch (c + ε) pos
  have lt : H Λ x < c + ε := (le Λ).trans_lt (by simpa)
  obtain ⟨ξ, e, mem, -, witness : e + Λ * dist ξ x < c + ε⟩ := exists_mem_heightWitnesses_of_lt lt
  have nonneg : 0 ≤ e := nonneg_of_mem_heightWitnesses mem
  have near : dist ξ x < ε := lt_of_mul_lt_mul_left (by linarith) Λ.cast_nonneg
  have low : e < c + ε := witness.trans_le' (le_add_of_nonneg_right (by positivity))
  have raised : (ξ, c + ε) ∈ heightWitnesses A :=
    let ⟨R, w, approx, le⟩ := mem
    ⟨R, w, approx, le.mono fun _ => low.le.trans'⟩
  exact ⟨_, raised, max_le near.le (by simp [abs_of_pos pos])⟩

theorem tendsto_mul_add_log_div_factorial_sq (e C : ℝ) :
    Tendsto (fun k : ℕ => e * k.factorial * (C + Real.log (e * k.factorial)) / k.factorial ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  have eq (k : ℕ) : e * k.factorial * (C + Real.log (e * k.factorial)) / k.factorial ^ 2 =
      e * ((C + Real.log (e * k.factorial)) / k.factorial) := by
    field [NeZero.ne]
  have small : (fun t => C + Real.log (e * t)) =o[atTop] id :=
    (Asymptotics.isLittleO_const_id_atTop C).add
      ((Real.isBigO_log_const_mul_log_atTop e).trans_isLittleO Real.isLittleO_log_id_atTop)
  simpa only [eq, mul_zero] using!
    (small.tendsto_div_nhds_zero.const_mul e).comp tendsto_factorial_hyperfilter

include integral in

theorem lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs [hT : IsLocalSum Λ T]
    {r : Option ι → ℝ≥0} (discs : PoleDiscs (Option.elim · (.some s) b) r) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v, (z v, c v) ∈ heightWitnesses A) :
    letI h := (hnFiltration ν z).fibre (s : F)
    H Λ h T ≤ ∑ v : ι, (c v - T (z v) - Real.log (r v) / 2 * ‖z v‖ ^ 2) -
      Real.log (r none) / 2 * ‖h‖ ^ 2 := by
  have off : ↑(s : F) ∉ Set.range ν := fun ⟨v, eq⟩ => Option.some_ne_none v <| discs.injective <|
    Option.map_injective RingOfIntegers.coe_injective ((integral v).symm.trans eq)
  choose R w approx low using hz
  set h := (hnFiltration ν z).fibre (s : F)
  let y (k) := (harderNarasimhanFiltration ν (w · k)).fibre (s : F)
  have fibres : IsDefinableApproximation _ h y := .fibre_hnFiltration off approx
  obtain ⟨I, x, pairings⟩ := hT.exists_tendsto
  obtain ⟨C, le⟩ :=
    discs.exists_height_fibre_harderNarasimhanFiltration_le A.toAdelicModel integral off
  let term (a : ℝ) (u : ℕ → A.M.Filtration) (k) := A.lattices.pair I (u k) (x k) + a * ‖u k‖ ^ 2
  let Φ (a : ℝ) (ξ) := T ξ + a * ‖ξ‖ ^ 2
  have at_disc (a) {R ξ u} (hu : IsDefinableApproximation R ξ u) :
      Tendsto (fun k => term a u k / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 (Φ a ξ)) := by
    simpa only [term, add_div, mul_div_assoc] using
      (pairings hu).add (hu.tendsto_norm_sq.const_mul a)
  let γ (v) := Real.log (r v) / 2
  let e : ℝ := Fintype.card (Option ι) * ∑ v, (R v : ℝ)
  let g (k : ℕ) := term (-γ none) y k - ∑ v : ι, term (γ v) (w v) k +
    e * k.factorial * (C + Real.log (e * k.factorial))
  have law (k) : A.height (y k) ≤ ∑ v, A.height (w v k) + g k := by
    have bound := le (approx · |>.hasIntegerJumps k) (approx · |>.stepsIn k) I (x k)
    have range : Fintype.card (Option ι) * (∑ v, k.factorial * R v :) = e * k.factorial := by
      simp only [e, ← mul_sum]
      push_cast
      ring
    simp only [range, sum_sub_distrib] at bound
    simp only [g, term, γ, y, sum_add_distrib]
    linarith
  have limit : Tendsto (fun k => g k / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (Φ (-γ none) h - ∑ v : ι, Φ (γ v) (z v))) := by
    simpa only [g, add_div, sub_div, sum_div, add_zero] using
      ((at_disc (-γ none) fibres).sub
        (tendsto_finsetSum _ fun (v : ι) _ => at_disc (γ v) (approx v))).add
        (tendsto_mul_add_log_div_factorial_sq e C)
  calc H Λ h T
    _ ≤ ∑ v, c v + (Φ (-γ none) h - ∑ v : ι, Φ (γ v) (z v)) - T h :=
      fibres.lipschitzHeight_le_sum_add low law limit
    _ = ∑ v : ι, (c v - T (z v) - γ v * ‖z v‖ ^ 2) - γ none * ‖h‖ ^ 2 := by
      simp only [Φ, sum_add_distrib, sum_sub_distrib]
      ring

include integral in

theorem lipschitzHeight_fibre_hnFiltration_le_of_forall_le {r : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v M, H M (z v) ≤ c v) :
    letI h := (hnFiltration ν z).fibre (s : F)
    H Λ h ≤ ∑ v : ι, (c v - Real.log (r v) / 2 * ‖z v‖ ^ 2) - Real.log (r none) / 2 * ‖h‖ ^ 2 := by
  let Φ (q : ι → A × ℝ) := (hnFiltration ν (q · |>.1)).fibre (s : F)
  let f (q) := ∑ v : ι, ((q v).2 - Real.log (r v) / 2 * dist (q v).1 0 ^ 2) -
    Real.log (r none) / 2 * dist (Φ q) 0 ^ 2
  have witnesses (q) (hq : q ∈ Set.univ.pi fun _ => heightWitnesses A) : H Λ (Φ q) ≤ f q := by
    simpa [f, norm_def] using lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (T := 0)
      integral discs (hq · trivial)
  exact le_on_closure witnesses (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := fun v => (z v, c v))
    (mem_closure_pi.2 fun v _ => mem_closure_heightWitnesses (hz v))

include integral off in

theorem lipschitzHeight_fibre_hnFiltration_le {N : ℝ≥0} (one_le : 1 ≤ N)
    (le : ∀ v : Option ι, ‖(v.elim (.some s) b).elim 0 id‖₊ ≤ N) {z : ι → A} {n r : ℝ}
    (few : Fintype.card ι ≤ n) (total : ∑ v, ‖z v‖ ≤ r) :
    H Λ ((hnFiltration ν z).fibre (s : F)) ≤
      ∑ v, H Λ (z v) + 4 * (n + 1) ^ 2 * Real.log (2 * N) * r ^ 2 := by
  have injective : Function.Injective (Option.elim · (.some s) b) := by
    refine .of_comp (f := OnePoint.map (algebraMap _ F)) (Option.injective_iff.2 ?_)
    simpa [Function.comp_def, ← integral] using And.intro ν.injective off
  obtain ⟨discs⟩ := PoleDiscs.nonempty_of_injective injective one_le le
  set σ := (2 * N) ^ Fintype.card (Option ι) ^ 2
  have log_nonneg : 0 ≤ Real.log (2 * N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two one_le)
  have log_le : Real.log σ ≤ (n + 1) ^ 2 * Real.log (2 * N) := by
    grw [← few]
    simp [σ]
  refine le_sum_lipschitzHeight_add fun ξ c mem short => ?_
  set h := (hnFiltration ν ξ).fibre (s : F)
  have law : H Λ h ≤ ∑ v, c v + Real.log σ / 2 * (∑ v, ‖ξ v‖ ^ 2 + ‖h‖ ^ 2) := by
    simpa [sum_add_distrib, add_assoc, neg_div, mul_add, mul_sum] using
      lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (T := 0) integral discs mem
  have fibre_le : ‖h‖ ≤ ∑ v, ‖ξ v‖ := norm_fibre_hnFiltration_le ..
  have bounded : ∑ v, ‖ξ v‖ ≤ 2 * r := by grw [short, ← mul_sum, total]
  have norms : ∑ v, ‖ξ v‖ ^ 2 + ‖h‖ ^ 2 ≤ 2 * (2 * r) ^ 2 := by
    grw [sum_sq_le_sq_sum_of_nonneg fun _ _ => CatZeroCone.norm_nonneg _, fibre_le, ← two_mul,
      bounded]
    · exact (CatZeroCone.norm_nonneg h).trans fibre_le
    · exact CatZeroCone.norm_nonneg h
  calc H Λ ((hnFiltration ν z).fibre (s : F))
    _ ≤ H Λ h + Λ * ∑ v, dist (ξ v) (z v) := by
      grw [lipschitzHeight_le_add_dist (y := h), dist_comm, dist_fibre_hnFiltration_le]
    _ ≤ ∑ v, c v + (n + 1) ^ 2 * Real.log (2 * N) / 2 * (2 * (2 * r) ^ 2) +
        Λ * ∑ v, dist (ξ v) (z v) := by grw [law, log_le, norms]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum]
      ring

theorem lipschitzHeight_coneAdd_le [hT : IsLocalSum Λ T] : H Λ (x ∔ y) T ≤ H Λ x T + H Λ y T := by
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, hξ⟩ ⟨⟨η, c'⟩, hη⟩ => ?_
  suffices H Λ (ξ ∔ η) T ≤ c - T ξ + (c' - T η) by
    grw [lipschitzHeight_le_add_dist (y := ξ ∔ η), this, dist_comm, dist_coneAdd_coneAdd_le]
    linarith
  obtain ⟨r, ⟨discs⟩⟩ :
      ∃ r, Nonempty (PoleDiscs (K := F) (Option.elim · (.some 1) ![.some 0, .infty]) r) :=
    ⟨_, PoleDiscs.nonempty_of_injective (by simp [Function.Injective, Option.forall]) le_rfl
      (by simp [Option.forall, house])⟩
  let E := Real.log (r (some 0)) * ‖ξ‖ ^ 2 + Real.log (r (some 1)) * ‖η‖ ^ 2 +
    Real.log (r none) * ‖ξ ∔ η‖ ^ 2
  have pencil (t : ℝ≥0) :
      t * H Λ (ξ ∔ η) T ≤ t * (c - T ξ + (c' - T η)) - E / 2 * t ^ 2 := by
    have law := lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (Λ := Λ) (T := T)
      (ν := ⟨![.some 0, .infty], by simp⟩) (by simp) discs (z := ![t • ξ, t • η])
      (c := ![t * c, t * c']) (by simp [smul_mem_heightWitnesses, hξ, hη])
    simp [hnFiltration_fin_two, ← smul_coneAdd, lipschitzHeight_smul, hT.map_smul,
      CatZeroCone.norm_smul] at law
    linear_combination law
  have divided (t) (pos : t > 0) : H Λ (ξ ∔ η) T ≤ c - T ξ + (c' - T η) - E / 2 * t := by
    lift t to ℝ≥0 using pos.le
    exact le_of_mul_le_mul_left (by linear_combination pencil t) pos
  simpa using le_apply_zero divided

theorem lipschitzHeight_coneSum_le [IsLocalSum Λ T] {κ : Type} (I : Finset κ) (z : κ → A) :
    H Λ (coneSum I z) T ≤ ∑ i ∈ I, H Λ (z i) T :=
  coneSum_induction_on (P := fun t u => H Λ u T ≤ ∑ i ∈ t, H Λ (z i) T) _ lipschitzHeight_zero.le
    fun _ _ _ _ _ ih => by grw [lipschitzHeight_coneAdd_le, ih, sum_cons]

theorem lipschitzHeight_condProj_le [IsLocalSum Λ T] {Z : SampleSpace → α} (y : A)
    (invariant : ∀ g : LocalPerm, g • Z = Z → ∀ ξ, T (g • ξ) = T ξ := by simp) :
    H Λ (condProj Z y) T ≤ H Λ y T := by
  have convex : IsConvex {ζ | H Λ ζ T ≤ H Λ y T} :=
    fun ζ (hζ : H Λ ζ T ≤ _) ζ' (hζ' : H Λ ζ' T ≤ _) a b hab =>
      calc H Λ (a • ζ ∔ b • ζ') T
        _ ≤ a * H Λ y T + b * H Λ y T := by
          grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_smul, hζ, hζ']
        _ = H Λ y T := by rw [← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
  exact condProj_mem convex (isClosed_le continuous_lipschitzHeight continuous_const)
    (fun g hg ζ hζ => (lipschitzHeight_localPerm_smul_le (invariant g hg)).trans hζ)
    (le_refl (H Λ y T))

theorem lipschitzHeight_ofConst {y : A.M.Filtration}
    (steps : y.StepsIn {U | IsDefinableFrom A.steps U}) : H Λ (ofConst _ y) = 0 := by
  refine Set.EqOn.closure ?_
    (continuous_lipschitzHeight.comp isConeEmbedding_ofConst.isometry.continuous) continuous_zero
    (steps.mem_closure .top .bot)
  intro y ⟨finite, steps, R, bounded⟩
  let w k := (Nat.factorial k : ℝ≥0) • y
  have heights : Tendsto (fun k => A.height (w k) / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 0) := by
    simpa [w, A.height_smul, sq, mul_div_mul_left, NeZero.ne] using
      tendsto_factorial_hyperfilter.const_div_atTop _
  have witness ε (pos : 0 < ε) : (ofConst _ y, ε) ∈ heightWitnesses A :=
    mem_heightWitnesses_of_represents (y := w) (by simpa [w, NeZero.ne] using .const y)
      (fun _ => finite.smul _) (fun _ => bounded.smul _) (fun _ => steps.smul .top .bot _)
      (heights.eventually_le_const pos)
  exact lipschitzHeight_nonneg.antisymm' <| le_of_forall_gt_imp_ge_of_dense fun ε pos =>
    (lipschitzHeight_le_of_mem (witness ε pos)).trans_eq (sub_zero ε)

theorem lipschitzHeight_point (u : PartitionProfile) : H Λ (EntropyCone.point A u) = 0 :=
  lipschitzHeight_ofConst fun a => .of_mem ⟨(u, a), rfl⟩

theorem lipschitzHeight_info (Z : SampleSpace → α) : H Λ (info A Z) = 0 :=
  lipschitzHeight_nonneg.antisymm' <|
    (lipschitzHeight_condProj_le _).trans_eq (lipschitzHeight_point _)

theorem lipschitzHeight_oppositeInfo (Z : SampleSpace → α) : H Λ (oppositeInfo A Z) = 0 :=
  lipschitzHeight_point _

theorem lipschitzHeight_le_coneAdd_smul_info {E : SampleSpace → α} [IsCentered x] (hE : Uniform E)
    (hx : DependsOnVar x E) (θ : ℝ≥0) : H Λ x ≤ H Λ (x ∔ θ • info A E) := by
  calc H Λ x = H Λ (x ∔ θ • info A E ∔ θ • oppositeInfo A E) := by
        rw [hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo hx]
    _ ≤ H Λ (x ∔ θ • info A E) := by
        grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_oppositeInfo]
        simp

end FiltrationCone
