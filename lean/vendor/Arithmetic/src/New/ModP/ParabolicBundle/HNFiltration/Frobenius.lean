module

public import Lib.Field.PrimeFieldClosure
public import New.ModP.ParabolicBundle.HNFiltration.Basic

@[expose] public section

open Polynomial Filter Topology RankModule MetricLattice CatZeroCone
  CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open LimitBundleFiltration WeightCone OnePoint

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι : Type}

theorem tendsto_pow_factorial : Tendsto (fun k : ℕ => (p ^ k.factorial : ℝ≥0)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (mod_cast (Fact.out : p.Prime).one_lt)).comp
    factorial_tendsto_atTop

noncomputable instance : WeightCone 𝔽̄_[p] M M.Filtration where
  scale k := p ^ k.factorial
  scale_pos _ := NeZero.pos _
  tendsto_scale := tendsto_pow_factorial
  toUltralimit := ofConst _
  isConeEmbedding_toUltralimit := isConeEmbedding_ofConst

local notation "q" k:max => (p : ℝ≥0) ^ Nat.factorial k

theorem represents_toUltralimit_iff_tendsto {x : ℕ → M.Filtration} {y : M.Filtration} :
    Represents x (toUltralimit y) ↔ Tendsto x (hyperfilter ℕ) (𝓝 y) := by
  have constant : Represents (fun _ => y) (toUltralimit y) := .const y
  rw [tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h => by simpa using h.tendsto_dist constant,
    constant.congr_dist (.of_forall fun _ => (dist_comm ..).le)⟩

variable [Fintype ι] (ν : ι ↪ OnePoint 𝔽̄_[p]) (z z' : ι → M.Filtration) (s : OnePoint 𝔽̄_[p])

theorem mean_fibre_hnFiltration : ((hnFiltration ν z).fibre s).mean = ∑ v, (z v).mean := by
  have mul_le (c : ℝ) : c * ∑ v, (z v).mean ≤ c * ((hnFiltration ν z).fibre s).mean := by
    simpa only [inner_const_right, Finset.mul_sum] using
      sum_inner_le_inner_fibre_hnFiltration ν z s (RealFiltration.const c)
  linarith [mul_le 1, mul_le (-1)]

variable {z} in

theorem fibre_hnFiltration_shift (c : ι → ℝ) :
    (hnFiltration ν fun v => (z v).shift (c v)).fibre s =
      ((hnFiltration ν z).fibre s).shift (∑ v, c v) := by
  have shift (z : ι → M.Filtration) (ε : ℝ) (a : ι → ℝ≥0) :
      (hnFiltration ν fun v => (z v).shift (a v * ε)).fibre s =
        ((hnFiltration ν z).fibre s).shift (∑ v, a v * ε) := by
    simpa [RealFiltration.smul_const, coneAdd_const, Finset.sum_mul] using
      fibre_hnFiltration_coneAdd_smul_of_inner_le ν s (z := z) (n := .const ε)
        (by simp [inner_const_right, mean_fibre_hnFiltration, Finset.mul_sum]) a
  have split (v) : c v = (c v).toNNReal * 1 + (-c v).toNNReal * -1 := by simp [← sub_eq_add_neg]
  rw [funext split]
  simp only [Finset.sum_add_distrib, ← RealFiltration.shift_shift, shift]

theorem eventually_hasFibres_pow_factorial : ∀ᶠ k : ℕ in atTop,
    (RationalMap.pow 𝔽̄_[p] (p ^ k.factorial)).HasFibres ν ν id (fun _ => p ^ k.factorial) ∧
      RationalMap.pow 𝔽̄_[p] (p ^ k.factorial) s = s := by
  filter_upwards [eventually_all.2 (eventually_map_pow_factorial_eq_self <| ν ·),
    eventually_map_pow_factorial_eq_self s] with k nodes fixed
  exact ⟨RationalMap.hasFibres_pow_char nodes, (RationalMap.pow_apply ..).trans fixed⟩

theorem eventually_fibre_hnFiltration_inv_smul :
    ∀ᶠ k in atTop, ∀ {M : RankModule 𝔽̄_[p]} (z : ι → M.Filtration),
      (hnFiltration ν ((q k)⁻¹ • z ·)).fibre s = (q k)⁻¹ • (hnFiltration ν z).fibre s := by
  filter_upwards [eventually_hasFibres_pow_factorial ν s] with k ⟨cover, fixed⟩ M z
  simpa [eq_inv_smul_iff₀, fixed, NeZero.ne p] using
    (fibre_hnFiltration_pullback ((q k)⁻¹ • z ·) s cover).symm

@[elab_as_elim]
theorem induction_on_hasIntegerJumps {motive : (ι → M.Filtration) → Prop} (z : ι → M.Filtration)
    (integer : ∀ w (R : ℕ), (∀ v, (w v).HasIntegerJumps R) → motive w)
    (scale : ∀ᶠ k in atTop, ∀ w, motive w → motive ((q k)⁻¹ • w ·))
    (closed : IsClosed {z | motive z}) : motive z := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  refine closed.mem_of_tendsto
    (tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model v).represents) ?_
  filter_upwards [Nat.hyperfilter_le_atTop scale] with k divide
  exact divide _ (integer _ (⨆ v, R v k)
    fun v => ((model v).hasIntegerJumps k).mono (Finite.le_ciSup (R · k) v))

variable {z} in

theorem limitFibre_hnFiltration_of_tendsto {w R : ι → _} {y}
    (model : ∀ v, IsIntegralApproximation (scale M.Filtration) (toUltralimit (z v)) (w v) (R v))
    (fibres : Tendsto (fun k => (q k)⁻¹ • (harderNarasimhanFiltration ν (w · k)).fibre s)
      (hyperfilter ℕ) (𝓝 y)) : (hnFiltration ν z).limitFibre s = toUltralimit y :=
  (isIntegralApproximation_limitFibre ν s model).represents.unique
    (represents_toUltralimit_iff_tendsto.2 fibres) fun _ => rfl

section Integer

variable {z} {R : ι → ℕ} (hz : ∀ v, (z v).HasIntegerJumps (R v))
include hz

theorem fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration :
    (hnFiltration ν z).fibre s = (harderNarasimhanFiltration ν z).fibre s := by
  have model (v) : IsIntegralApproximation (scale M.Filtration) (toUltralimit (z v)) (q · • z v)
      (p ^ ·.factorial * R v) :=
    { hasIntegerJumps k := mod_cast (hz v).natCast_smul (p ^ k.factorial)
      represents := represents_toUltralimit_iff_tendsto.2 (by simp [scale, NeZero.ne p]) }
  let y := (harderNarasimhanFiltration ν z).fibre s
  have constant : ∀ᶠ k in atTop,
      (q k)⁻¹ • (harderNarasimhanFiltration ν (q k • z ·)).fibre s = y := by
    filter_upwards [eventually_hasFibres_pow_factorial ν s] with k ⟨cover, fixed⟩
    simpa [y, inv_smul_eq_iff₀, fixed, NeZero.ne p] using!
      fibre_harderNarasimhanFiltration_naturality hz s 1 cover
  have limit : (hnFiltration ν z).limitFibre s = toUltralimit y :=
    limitFibre_hnFiltration_of_tendsto ν s model
      (tendsto_nhds_of_eventually_eq (Nat.hyperfilter_le_atTop constant))
  exact fibre_eq_of_limitFibre_eq limit

theorem hasIntegerJumps_fibre_hnFiltration :
    ((hnFiltration ν z).fibre s).HasIntegerJumps (∑ v, R v) :=
  fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s hz ▸
    hasIntegerJumps_fibre_harderNarasimhanFiltration hz s

end Integer

theorem limitFibre_hnFiltration :
    (hnFiltration ν z).limitFibre s = toUltralimit ((hnFiltration ν z).fibre s) := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  have weights : Tendsto (fun k v => (q k)⁻¹ • w v k) (hyperfilter ℕ) (𝓝 z) :=
    tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model v).represents
  have fibres : ∀ᶠ k in atTop,
      (hnFiltration ν ((q k)⁻¹ • w · k)).fibre s =
        (q k)⁻¹ • (harderNarasimhanFiltration ν (w · k)).fibre s := by
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s] with k scaled
    rw [scaled, fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s fun v =>
      (model v).hasIntegerJumps k]
  refine limitFibre_hnFiltration_of_tendsto ν s model ?_
  exact ((((continuous_hnFiltration ν).fibre s).tendsto z).comp weights).congr'
    (Nat.hyperfilter_le_atTop fibres)

theorem norm_fibre_hnFiltration : ‖(hnFiltration ν z).fibre s‖ = ‖hnFiltration ν z‖ := by
  rw [← (isConeEmbedding_toUltralimit _).norm_map, ← limitFibre_hnFiltration, norm_limitFibre]

theorem inner_hnFiltration_le_inner_fibre (ξ : LimitBundleFiltration M.Filtration) :
    ⟪ξ, hnFiltration ν z⟫ ≤ ⟪ξ.fibre s, (hnFiltration ν z).fibre s⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_hnFiltration ν z s)

local notation "h" z:max => LimitBundleFiltration.fibre (hnFiltration ν z) s

variable {z z'} in

theorem fibre_hnFiltration_mono (le : ∀ v, z v ≤ z' v) : h z ≤ h z' := by
  suffices meet : ∀ w : ι ⊕ ι → M.Filtration,
      (h fun v => w (.inl v) ⊓ w (.inr v)) ≤ h fun v => w (.inr v) by
    simpa [inf_eq_left.2 (le _)] using meet (Sum.elim z z')
  intro w
  induction w using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    have meet (v) := (jumps (.inl v)).inf (jumps (.inr v))
    have right (v) := jumps (.inr v)
    rw [fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s meet,
      fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s right]
    exact fibre_harderNarasimhanFiltration_mono meet s right fun _ => inf_le_right
  | scale =>
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s] with k scaled w le
    simpa only [← RealFiltration.smul_inf, scaled] using smul_le_smul_of_le _ le
  | closed => exact isClosed_le (by fun_prop) (by fun_prop)

theorem map_parabolicSections_le_step_fibre_hnFiltration (r : ι → ℝ) (e : ℕ) :
    (parabolicSections ν z r (e + 1)).valuesAt s ≤ (h z).step (∑ v, r v - e) := by
  have fibres : Tendsto (fun R : ℕ => h fun v => (z v).truncate R) atTop (𝓝 (h z)) :=
    (((continuous_hnFiltration _).fibre _).tendsto z).comp <|
      tendsto_pi_nhds.2 fun v => (z v).tendsto_truncate
  refine (isClosed_setOf_le_step _ _).mem_of_tendsto fibres ?_
  filter_upwards [eventually_all.2 fun v => tendsto_natCast_atTop_atTop.eventually_ge_atTop (r v)]
    with R large
  have bounded (v) : (((z v).shift (R - r v)).truncate R).IsBounded R := isBounded_truncate _ _
  choose w jumps step_eq _ using fun v => (bounded v).exists_rounding (↑) (by simp)
  have step_le (v) (j : ℕ) : (z v).step (r v - j) ≤ (w v).step (R - j) := by
    simp only [step_eq, step_truncate, step_shift]
    split_ifs <;> simp_all
  have weight_le (v) : w v ≤ ((z v).truncate R).shift (R - r v) := fun a => by
    grw [step_eq, antitone_step _ (Int.le_ceil a)]
    simp only [step_truncate, step_shift]
    grind [le_top, bot_le, NNReal.coe_natCast]
  calc _ ≤ (parabolicSections ν w (fun _ => R) (e + 1)).valuesAt s :=
        ValuedModule.Sub.map_mono _ (parabolicSections_mono step_le)
    _ ≤ (h w).step ((∑ _ : ι, R : ℕ) - e) := by
        rw [fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s jumps,
          step_fibre_harderNarasimhanFiltration jumps]
        exact Subbundle.valuesAt_le_fibre le_rfl
    _ ≤ (h fun v => ((z v).truncate R).shift (R - r v)).step ((∑ _ : ι, R : ℕ) - e) :=
        fibre_hnFiltration_mono ν s weight_le _
    _ = (h fun v => (z v).truncate R).step (∑ v, r v - e) := by
        simp [fibre_hnFiltration_shift, step_shift]

open MvPolynomial (polar) in
variable {ν z s} in

theorem jet_mem_step_fibre_hnFiltration (off : s ∉ Set.range ν) {r : ι → ℝ} {e j k n : ℕ} {x}
    (degree : e + k + j = n) (hx : x ∈ parabolicSections ν z r (n + 1))
    (vanish : ∀ i < j, moduleJet s x i = 0) :
    moduleJet s x (k + j) ∈
      ((h z).step (∑ v, r v - k * {v | ν v ≠ .infty}.ncard - e)).toSubmodule := by
  classical
  subst degree
  let A := parabolicSections ν z r (e + k + 1)
  obtain ⟨y, hy, shift⟩ : ∃ y ∈ A, ∀ i, moduleJet s x (i + j) = moduleJet s y i :=
    (isSaturatedAt_parabolicSections off).exists_moduleJet_add_eq hx vanish
  let D := polar (frame s · 0) k
  let T := formMatrix D (e + k + 1) (e + 1)
  have value : jetRow s (e + 1) 0 * T = jetRow s (e + k + 1) k := by
    have taylor (F) : (localExpansion s (D F)).coeff 0 = (localExpansion s F).coeff k :=
      (coeff_zero_localExpansion s).trans (MvPolynomial.aeval_polar _)
    exact (formRows_mul_formMatrix _ fun _ => .polar).trans (Matrix.ext fun _ _ => taylor _)
  let loss (v) := if ν v ≠ .infty then k else 0
  have order (v) (i : ℕ) (F) :
      localParameter (ν v) ^ (i - loss v) ∣ D (localParameter (ν v) ^ i * F) := by
    by_cases infinite : ν v = .infty
    ·
      have ne : s ≠ .infty := fun eq => off ⟨v, infinite.trans eq.symm⟩
      simp [D, loss, infinite, polar_localParameter_infty_pow_mul ne]
    · simpa [loss, infinite] using MvPolynomial.pow_sub_dvd_polar i
  have level (v) : ((jetFiltration (ν v) _ (z v)).step (r v)).map T ≤
      (jetFiltration (ν v) _ (z v)).step (r v - loss v) := by
    refine map_formMatrix_step_jetFiltration_le (f := (· - loss v)) (fun _ => .polar)
      (fun i F => ?order) fun i => antitone_step _ ?steps
    case order => simpa using map_dvd (localExpansion (ν v)) (order v i F)
    case steps => grw [sub_sub, ← Nat.cast_add, ← le_add_tsub]
  let B := parabolicSections ν z (fun v => r v - loss v) (e + 1)
  have lowers : A.map T ≤ B :=
    le_iInf fun v => (ValuedModule.Sub.map_mono _ (iInf_le _ v)).trans (level v)
  have jets := calc A.map (jetRow s (e + k + 1) k)
    _ = (A.map T).valuesAt s := by rw [← value, ← ValuedModule.Sub.map_map]
    _ ≤ B.valuesAt s := ValuedModule.Sub.map_mono _ lowers
    _ ≤ (h z).step (∑ v, (r v - loss v) - e) := map_parabolicSections_le_step_fibre_hnFiltration ..
    _ = (h z).step (∑ v, r v - k * {v | ν v ≠ .infty}.ncard - e) := by
        simp [loss, Finset.sum_ite, Set.ncard_eq_toFinset_card', mul_comm]
  rw [shift k]
  exact ValuedModule.Sub.map_le_iff_forall_onTuples_mem.1 jets y hy

end ParabolicBundle
