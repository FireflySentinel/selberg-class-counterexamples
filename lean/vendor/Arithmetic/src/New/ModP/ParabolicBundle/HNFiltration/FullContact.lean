module

public import New.ModP.ParabolicBundle.HNFiltration.Frobenius

@[expose] public section

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

theorem Filter.Eventually.exists_embedding {α : Type*} [Infinite α] {P : α → Prop}
    (h : ∀ᶠ a in cofinite, P a) : ∃ t : ℕ ↪ α, ∀ i, P (t i) :=
  let t := (frequently_cofinite_iff_infinite.1 h.frequently).natEmbedding
  ⟨t.trans (.subtype _), fun i => (t i).2⟩

namespace ParabolicBundle

open LimitBundleFiltration

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι : Type} [Fintype ι]

variable {ν : ι ↪ OnePoint 𝔽̄_[p]} (z : ι → M.Filtration)

local notation "h" => hnFiltration ν z

section

variable {s : OnePoint 𝔽̄_[p]} (off : s ∉ Set.range ν) {μ : ι ⊕ Unit ↪ OnePoint 𝔽̄_[p]}
  (hμ : ⇑μ = Sum.elim ν fun _ => s) {t : ℝ≥0}
  (le : t * {v | ν v ≠ .infty}.ncard ≤ 1 + t)
include off le

local notation "added" z:max =>
  Sum.elim z fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν z) s

include hμ in

theorem fibre_hnFiltration_add_fibre_of_hasIntegerJumps {w : ι → M.Filtration} {R : ℕ}
    (jumps : ∀ v, (w v).HasIntegerJumps R) :
    (hnFiltration μ (added w)).fibre s = (1 + t) • (hnFiltration ν w).fibre s := by
  refine (hasIntegerJumps_fibre_hnFiltration ν s jumps).eq_smul (by positivity)
    (by simp [mean_fibre_hnFiltration, mean_smul, add_mul, add_comm]) fun e => ?_
  set H := (hnFiltration ν w).fibre s
  set N := {v | ν v ≠ .infty}.ncard
  set a : ℝ := (∑ _ : ι, R : ℕ) - e
  let Γ := parabolicSections ν w (fun _ => R) (e + 1)
  have values : H.step a = Γ.valuesAt s := by
    simpa only [← fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s jumps] using
      step_fibre_harderNarasimhanFiltration_of_notMem jumps off e
  have jets {x} (hx : x ∈ Γ) {k : ℕ} (hk : k ≤ e) :
      moduleJet s x k ∈ (H.step (a - k * (N - 1))).toSubmodule := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have level : a - k * (N - 1) = ∑ _ : ι, (R : ℝ) - k * N - d := by
      simp [a]
      ring
    exact level ▸ jet_mem_step_fibre_hnFiltration off (j := 0) rfl hx nofun
  have steps (k : ℕ) : H.step (a - k * (N - 1)) ≤ (t • H).step (t * a - k) := by
    refine (step_le_step_smul t ..).trans ((t • H).antitone_step ?_)
    linear_combination (k : ℝ) * (mod_cast le : (t * N : ℝ) ≤ 1 + t)
  let r : ι ⊕ Unit → ℝ := Sum.elim (fun _ => R) fun _ => t * a
  have sections : Γ ≤ parabolicSections μ (added w) r (e + 1) := fun x hx => by
    refine mem_parabolicSections.2 ?_
    rw [hμ]
    exact Sum.rec (mem_parabolicSections.1 hx) fun _ k lt => steps k (jets hx (by omega))
  have level : ∑ v, r v - e = (1 + t : ℝ≥0) * a := by
    simp [r, a]
    ring
  grw [values, sections, map_parabolicSections_le_step_fibre_hnFiltration, level]

include hμ in

theorem fibre_hnFiltration_add_fibre :
    (hnFiltration μ (added z)).fibre s = (1 + t) • (h).fibre s := by
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps => exact fibre_hnFiltration_add_fibre_of_hasIntegerJumps off hμ le jumps
  | scale =>
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s,
      eventually_fibre_hnFiltration_inv_smul μ s] with k old new w eq
    let c := ((p : ℝ≥0) ^ k.factorial)⁻¹
    have data : added (c • w ·) = (c • (added w) ·) :=
      funext (Sum.rec (fun _ => rfl) (by simp [c, old, smul_comm t]))
    rw [data, new, old, eq, smul_comm]
  | closed =>
    have continuous : Continuous fun z : ι → M.Filtration => added z := continuous_pi <|
      Sum.rec continuous_apply fun _ => ((continuous_hnFiltration ν).fibre s).const_smul t
    exact isClosed_eq (by fun_prop) (by fun_prop)

theorem mul_norm_sq_le_localParabolicDegree :
    t * ‖h‖ ^ 2 ≤ localParabolicDegree s (t • (h).fibre s) h := by
  let μ : ι ⊕ Unit ↪ OnePoint 𝔽̄_[p] := ⟨Sum.elim ν fun _ => s,
    ν.injective.sumElim (Function.injective_of_subsingleton _) fun v _ eq => off ⟨v, eq⟩⟩
  have norm_added : ‖hnFiltration μ (added z)‖ = (1 + t) * ‖h‖ := by
    rw [← norm_fibre_hnFiltration μ _ s, fibre_hnFiltration_add_fibre z off rfl le]
    simp [CatZeroCone.norm_smul, norm_fibre_hnFiltration]
  have bound : ((1 + t) * ‖h‖) ^ 2 ≤
      ‖h‖ ^ 2 + 2 * localParabolicDegree s (t • (h).fibre s) h + (t * ‖h‖) ^ 2 := by
    simpa [norm_added, CatZeroCone.norm_smul, norm_fibre_hnFiltration] using!
      norm_hnFiltration_sumElim_sq_le μ z fun _ => t • (h).fibre s
  linarith

end

theorem tendsto_meanHNFiltration {t : ℕ ↪ OnePoint 𝔽̄_[p]} (off : ∀ i, t i ∉ Set.range ν) :
    Tendsto (fun n : ℕ => meanHNFiltration (fun i : Fin (n ^ 2) => (h).fibre (t i))
      (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹) atTop (𝓝 h) := by
  refine Metric.tendsto_nhds.2 fun δ pos => ?_
  filter_upwards [eventually_gt_atTop (Fintype.card ι), (tendsto_const_div_atTop_nhds_zero_nat
    (2 * (h).degree)).eventually_lt_const (pow_pos pos 2)] with n large small
  have : NeZero n := ⟨large.ne_bot⟩
  let μ : Fin (n ^ 2) ↪ _ := Fin.valEmbedding.trans t
  let y (i) := (h).fibre (μ i)
  let c : ℝ≥0 := (n : ℝ≥0)⁻¹
  have few : {v | ν v ≠ .infty}.ncard ≤ n := (Set.ncard_le_card _).trans (by simpa using large.le)
  have node (i) : c * ‖h‖ ^ 2 ≤ localParabolicDegree (μ i) (c • y i) h :=
    mul_norm_sq_le_localParabolicDegree z (off i)
      (le_add_right (inv_mul_le_one_of_le₀ (mod_cast few) zero_le))
  have total : (Fintype.card (Fin (n ^ 2)) * c : ℝ≥0) = (n : ℝ) := by simp [c, field]
  have contact : n * ‖h‖ ^ 2 - (h).degree ≤ parabolicDegree μ (c • y ·) h := by
    grw [parabolicDegree, ← node, ← total]
    simp [mul_assoc]
  have near : dist h (meanHNFiltration y μ c) ^ 2 ≤ 2 * (h).degree / n := by
    rw [← total] at contact ⊢
    exact dist_meanHNFiltration_sq_le (by simp [c, NeZero.ne])
      (isGradientOn_hnFiltration ν z).mem le_rfl (fun _ => (norm_fibre_hnFiltration ..).le) contact
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (near.trans_lt small)

variable {z}

theorem hnFiltration_eq_of_eventually {κ : Type} [Fintype κ] {μ : κ ↪ OnePoint 𝔽̄_[p]}
    {y : κ → M.Filtration} (eq : (h).fibre =ᶠ[cofinite] (hnFiltration μ y).fibre) :
    h = hnFiltration μ y := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ _, ∀ i, (h).fibre (t i) = (hnFiltration μ y).fibre (t i) ∧
      t i ∉ Set.range ν ∧ t i ∉ Set.range μ :=
    (eq.and ((Set.finite_range ν).eventually_cofinite_notMem.and
      (Set.finite_range μ).eventually_cofinite_notMem)).exists_embedding
  obtain ⟨same, off_ν, off_μ⟩ := by simpa only [forall_and] using ht
  refine tendsto_nhds_unique (tendsto_meanHNFiltration z off_ν) ?_
  simpa only [same] using tendsto_meanHNFiltration y off_μ

end ParabolicBundle
