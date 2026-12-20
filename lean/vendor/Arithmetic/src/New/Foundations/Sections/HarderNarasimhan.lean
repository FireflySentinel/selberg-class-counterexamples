module

public import Lib.CatZero.Gradient
public import New.Foundations.Sections.LocalDegree

@[expose] public section

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open Subbundle BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M N : RankModule K} {ι : Type} [Fintype ι]
  (ν : ι ↪ OnePoint K) (z : ι → M.Filtration) {R : ι → ℕ} {ξ : BundleFiltration M}
  {x : Subbundle M}

noncomputable def BundleFiltration.parabolicDegree (ξ : BundleFiltration M) : ℝ :=
  ∑ v, ξ.localDegree (ν v) (z v) - ξ.quotientDegree

noncomputable def harderNarasimhanFiltration : BundleFiltration M :=
  gradientOn {ξ | ξ.HasFiniteDegreeSteps} (parabolicDegree ν z)

theorem parabolicDegree_smul (t : ℝ≥0) :
    parabolicDegree ν z (t • ξ) = t * parabolicDegree ν z ξ := by
  simp [parabolicDegree, localDegree, BusemannPairing.smul_left, ξ.quotientDegree_smul,
    ← Finset.mul_sum, mul_sub]

theorem parabolicDegree_indicator : parabolicDegree ν z (indicator x) =
    ∑ v, localDegree (ν v) (z v) (indicator x) - x.quotientDegree := by
  simp [parabolicDegree, BundleFiltration.quotientDegree, lovasz_indicator]

theorem parabolicDegree_eq_lovasz (finite : ξ.IsFinite) :
    parabolicDegree ν z ξ = lovasz (parabolicDegree ν z <| indicator ·) ξ := by
  rw [parabolicDegree, BundleFiltration.quotientDegree, sub_eq_iff_eq_add, ← finite.lovasz_add]
  simp [parabolicDegree_indicator, (localPairing _).eq_lovasz finite, Pi.add_def, finite.lovasz_sum]

variable {ν z} {r : ι → ℝ}

theorem fibre_span_parabolicSections {s : OnePoint K} (hs : s ∉ Set.range ν) (e : ℕ) :
    fibre s (span (parabolicSections ν z r e)) = (parabolicSections ν z r e).valuesAt s := by
  refine (preservesRank_valuesAt M s).induced_span ?_
  rw [val_span_eq_dim_sub eventually_isSaturatedAt_parabolicSections]
  exact ((isSaturatedAt_parabolicSections hs).dim_valuesAt e).ge

variable (hz : ∀ v, (z v).HasIntegerJumps (R v))

local notation "Γ" => parabolicSections ν z (R ·)
local notation "ρ" => (∑ v, R v : ℕ)
local notation "Deg" => parabolicDegree ν z

variable (x) in

theorem eventually_isSaturatedAt_inf {ν : ι → OnePoint K} :
    ∀ᶠ s in cofinite, IsSaturatedAt (x.sections ⊓ parabolicSections ν z r) s :=
  eventually_isSaturatedAt_parabolicSections.mono fun s => (x.isSaturatedAt_sections s).inf

include hz

theorem span_parabolicSections_eq_top {e} (lt : 2 * ρ < e) : span (Γ e) = ⊤ := by
  let B : M.Sub (Σ v, Fin (2 * R v)) := .box fun c => (z c.1).step (R c.1 - c.2)
  have count {e} (le : 2 * ρ ≤ e) : dim (Γ e) = e - ∑ v, 2 * R v + dim B := by
    rw [parabolicSections_eq_comap (m := (2 * R ·))
        fun v => (hz v).isBounded.top _ (by simp [two_mul]),
      dim_comap_jointJetMatrix _ ((Finset.mul_sum ..).ge.trans le)]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero lt.ne_bot
  have rank := calc val (span (Γ (e + 1)))
    _ = dim (Γ (e + 1)) - dim (Γ e) :=
      val_span_eq_dim_sub eventually_isSaturatedAt_parabolicSections _
    _ = 1 := by simp [count lt.le, count (Nat.le_of_lt_succ lt)]
  exact CompleteMetricLattice.eq_top_of_val_top_le (by rw [rank, Subbundle.val_top_eq_one])

variable (ν) in

noncomputable def sectionFiltration : BundleFiltration M :=
  ofInt (m := -ρ) (n := ρ + 1) (s := fun c => span (Γ (ρ - c + 1).toNat))
    (anti := fun _ _ _ => monotone_span eventually_isSaturatedAt_parabolicSections (by omega))
    (top := span_parabolicSections_eq_top hz (by omega))
    (bot := by
      rw [show (ρ - (ρ + 1) + 1 : ℤ).toNat = 0 by omega, Subsingleton.elim (Γ 0) ⊥,
        (gc_span_sections 0).l_bot])

theorem hasIntegerJumps_sectionFiltration : (sectionFiltration ν hz).HasIntegerJumps ρ :=
  hasIntegerJumps_ofInt ..

theorem step_sectionFiltration (j : ℕ) :
    (sectionFiltration ν hz).step (ρ - j) = span (Γ (j + 1)) :=
  congrArg (fun e => span (Γ e)) (by simp [-Nat.cast_sum])

variable (x) in

theorem hasSum_relVal_span : HasSum (fun j => relVal x (span (Γ (j + 1))))
    (ρ * val x - ⟪indicator x, sectionFiltration ν hz⟫) := by
  have jumps := hasIntegerJumps_sectionFiltration (ν := ν) hz
  have first : ρ * val x - ⟪indicator x, sectionFiltration ν hz⟫ =
      ∑ j ∈ .range (ρ + ρ), relVal x (span (Γ (j + 1))) := by
    simp [-Nat.cast_sum, inner_indicator_eq_sum jumps.step_ceil jumps.isBounded,
      step_sectionFiltration hz, relVal]
    ring
  rw [first]
  exact hasSum_sum_of_ne_finset_zero fun j far =>
    relVal_of_le (le_top.trans (span_parabolicSections_eq_top hz (by grind)).ge)

section FiniteDegree

variable (hx : x ∈ finiteDegree M)
include hx

theorem tendsto_sub_dim_inf_sections :
    Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ Γ e)) atTop
      (𝓝 (ρ * val x - Deg (indicator x))) := by
  classical
  let Γ' (T : Finset ι) := parabolicSections (fun v : T => ν v) (z ·) (R ·)
  let cost (v) := R v * val x - localDegree (ν v) (z v) (indicator x)
  suffices ∀ T, Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ Γ' T e)) atTop
      (𝓝 (x.quotientDegree + ∑ v ∈ T, cost v)) by
    have total : x.quotientDegree + ∑ v, cost v = ρ * val x - Deg (indicator x) := by
      simp [cost, parabolicDegree_indicator, Finset.sum_mul]
      ring
    simpa [Γ', parabolicSections, iInf_subtype, total] using! this .univ
  intro T
  induction T using Finset.induction with
  | empty =>
    simpa [Γ', parabolicSections] using! tendsto_sectionDeficit hx
  | insert w T new ih =>
    let condition (e) := (jetFiltration (ν w) e (z w)).step (R w)
    have split (e) : Γ' (insert w T) e = Γ' T e ⊓ condition e := by
      simp [Γ', condition, parabolicSections, iInf_subtype, iInf_or, iInf_inf_eq, inf_comm]
    have here : IsSaturatedAt (x.sections ⊓ Γ' T) (ν w) :=
      (x.isSaturatedAt_sections _).inf (isSaturatedAt_parabolicSections (by simpa using new))
    have step : Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ Γ' T e ⊓ condition e)) atTop
        (𝓝 (x.quotientDegree + ∑ v ∈ T, cost v + cost w)) :=
      tendsto_sub_dim_inf_step_jetFiltration (hz w) inf_le_left ih here
        (eventually_isSaturatedAt_inf x)
    simpa [split, inf_assoc, new, add_comm, add_left_comm] using step

theorem hasSum_relVal_span_inf :
    HasSum (fun j => relVal x (span ((x.sections ⊓ Γ) (j + 1))))
      (ρ * val x - Deg (indicator x)) := by
  have inside (e) : span ((x.sections ⊓ Γ) e) ≤ x := (gc_span_sections e).l_le inf_le_left
  have partial_sum (e) : ∑ j ∈ .range e, relVal x (span ((x.sections ⊓ Γ) (j + 1))) =
      e * val x - dim ((x.sections ⊓ Γ) e) := by
    simp only [relVal_of_ge (inside _), dim_eq_sum_val_span (eventually_isSaturatedAt_inf x)]
    simp
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => relVal_nonneg ..]
  simpa only [partial_sum] using! tendsto_sub_dim_inf_sections hz hx

theorem parabolicDegree_indicator_le_inner :
    Deg (indicator x) ≤ ⟪indicator x, sectionFiltration ν hz⟫ :=
  (sub_le_sub_iff_left _).1 <| hasSum_le (fun _ => relVal_mono le_rfl (span_mono inf_le_right))
    (hasSum_relVal_span x hz) (hasSum_relVal_span_inf hz hx)

end FiniteDegree

theorem parabolicDegree_indicator_span (n : ℕ) : Deg (indicator (span (Γ n))) =
    ⟪indicator (span (Γ n)), sectionFiltration ν hz⟫ := by
  set x := span (Γ n)
  have grows : Monotone fun e => span (Γ e) :=
    monotone_span eventually_isSaturatedAt_parabolicSections
  have corank_le (e) : relVal x (span ((x.sections ⊓ Γ) e)) ≤ relVal x (span (Γ e)) :=
    relVal_le_of_inf_le <| calc x ⊓ span (Γ e)
      _ = span (Γ (min n e)) := grows.map_inf .. |>.symm
      _ ≤ span ((x.sections ⊓ Γ) (min n e)) :=
        span_mono (le_inf ((gc_span_sections _).le_u (grows (min_le_left ..))) le_rfl)
      _ ≤ _ := monotone_span (eventually_isSaturatedAt_inf x) (min_le_right ..)
  exact (parabolicDegree_indicator_le_inner hz span_mem).antisymm ((sub_le_sub_iff_left _).1 <|
    hasSum_le (fun _ => corank_le _) (hasSum_relVal_span_inf hz span_mem) (hasSum_relVal_span x hz))

theorem isGradientOn_sectionFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegreeSteps} Deg (sectionFiltration ν hz) := by
  set h := sectionFiltration ν hz
  have integral : h.HasIntegerJumps ρ := hasIntegerJumps_sectionFiltration hz
  have step (a) : Deg (indicator (h.step a)) = ⟪indicator (h.step a), h⟫ :=
    parabolicDegree_indicator_span hz _
  have bot : Deg (indicator ⊥) = ⟪indicator ⊥, h⟫ :=
    integral.isBounded.bot _ (lt_add_one _) ▸ step _
  have top : Deg (indicator ⊤) = ⟪indicator ⊤, h⟫ :=
    integral.isBounded.top _ le_rfl ▸ step _
  refine ⟨⟨integral.isFinite, fun _ => span_mem⟩, fun ξ hξ => ?bound, ?attained⟩
  case bound =>
    rw [parabolicDegree_eq_lovasz ν z hξ.isFinite, inner_comm, inner_eq_lovasz]
    exact hξ.isFinite.lovasz_mono bot top
      fun a => parabolicDegree_indicator_le_inner hz (hξ.stepsIn a)
  case attained =>
    rw [parabolicDegree_eq_lovasz ν z integral.isFinite, ← inner_self, inner_eq_lovasz]
    exact integral.isFinite.lovasz_mono bot.symm top.symm fun a => (step a).ge

theorem harderNarasimhanFiltration_eq : harderNarasimhanFiltration ν z = sectionFiltration ν hz :=
  (isGradientOn_sectionFiltration hz).gradientOn_eq

theorem isGradientOn_harderNarasimhanFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegreeSteps} Deg (harderNarasimhanFiltration ν z) :=
  harderNarasimhanFiltration_eq hz ▸ isGradientOn_sectionFiltration hz

theorem norm_harderNarasimhanFiltration_le : ‖harderNarasimhanFiltration ν z‖ ≤ ∑ v, ‖z v‖ := by
  refine (isGradientOn_harderNarasimhanFiltration hz).norm_le ?_
    (Finset.sum_nonneg fun _ _ => CatZeroCone.norm_nonneg _)
  grw [parabolicDegree, ← quotientDegree_nonneg, sub_zero, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  grw [localDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..), RealFiltration.norm_map, one_mul]

theorem hasIntegerJumps_harderNarasimhanFiltration :
    (harderNarasimhanFiltration ν z).HasIntegerJumps ρ :=
  harderNarasimhanFiltration_eq hz ▸ hasIntegerJumps_sectionFiltration hz

variable (s : OnePoint K)

theorem hasIntegerJumps_fibre_harderNarasimhanFiltration :
    ((harderNarasimhanFiltration ν z).fibre s).HasIntegerJumps ρ :=
  (hasIntegerJumps_harderNarasimhanFiltration hz).map _

theorem step_fibre_harderNarasimhanFiltration (j : ℕ) :
    ((harderNarasimhanFiltration ν z).fibre s).step (ρ - j) = fibre s (span (Γ (j + 1))) := by
  rw [BundleFiltration.fibre, step_map, harderNarasimhanFiltration_eq hz, step_sectionFiltration]

variable {s} in

theorem step_fibre_harderNarasimhanFiltration_of_notMem (off : s ∉ Set.range ν) (j : ℕ) :
    ((harderNarasimhanFiltration ν z).fibre s).step (ρ - j) = (Γ (j + 1)).valuesAt s := by
  rw [step_fibre_harderNarasimhanFiltration hz, fibre_span_parabolicSections off]

theorem dim_parabolicSections_eq_sum (e : ℕ) :
    dim (Γ e) = ∑ j ∈ .range e, dim (((harderNarasimhanFiltration ν z).fibre s).step (ρ - j)) := by
  simp only [step_fibre_harderNarasimhanFiltration hz, MetricLatticeHom.val_map,
    dim_eq_sum_val_span eventually_isSaturatedAt_parabolicSections]

theorem mean_fibre_harderNarasimhanFiltration :
    ((harderNarasimhanFiltration ν z).fibre s).mean = ∑ v, (z v).mean := by
  have top : span (Γ (2 * ρ + 1)) = ⊤ := span_parabolicSections_eq_top hz (lt_add_one _)
  calc _ = ⟪indicator ⊤, sectionFiltration ν hz⟫ := by
        rw [BundleFiltration.fibre, mean_map, harderNarasimhanFiltration_eq, inner_indicator_top]
    _ = Deg (indicator ⊤) := top ▸ (parabolicDegree_indicator_span hz _).symm
    _ = ∑ v, (z v).mean := by simp [parabolicDegree_indicator, mean_map]

theorem fibre_harderNarasimhanFiltration_mono {z' : ι → M.Filtration}
    (hz' : ∀ v, (z' v).HasIntegerJumps (R v)) (le : ∀ v, z v ≤ z' v) :
    (harderNarasimhanFiltration ν z).fibre s ≤ (harderNarasimhanFiltration ν z').fibre s := by
  simp only [BundleFiltration.fibre, harderNarasimhanFiltration_eq hz,
    harderNarasimhanFiltration_eq hz']
  exact fun _ => (fibre s).mono
    (span_mono (parabolicSections_mono fun v _ => le v _))

variable {s} in

theorem stepsIn_fibre_harderNarasimhanFiltration_of_notMem {𝒰 : Set (M.Sub Unit)}
    (steps : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒰 U}) (off : s ∉ Set.range ν) :
    ((harderNarasimhanFiltration ν z).fibre s).StepsIn {U | IsDefinableFrom 𝒰 U} := by
  intro a
  rw [BundleFiltration.fibre, harderNarasimhanFiltration_eq hz]
  change fibre s (span _) ∈ _
  rw [fibre_span_parabolicSections off]
  exact (isDefinableFrom_parabolicSections steps).map _

theorem fibre_harderNarasimhanFiltration_naturality {κ : Type} [Fintype κ] (f : M.Hom N)
    {φ : RationalMap K} {ν' : κ ↪ OnePoint K} {j : κ → ι} {m : κ → ℕ}
    (cover : φ.HasFibres ν' ν j m) :
    (harderNarasimhanFiltration ν' (fun w => (m w : ℝ≥0) • (z (j w)).map f.subspaceHom)).fibre s =
      (φ.degree : ℝ≥0) • ((harderNarasimhanFiltration ν z).fibre (φ s)).map f.subspaceHom := by
  set z' := fun w => (m w : ℝ≥0) • (z (j w)).map f.subspaceHom
  have hz' (w) : (z' w).HasIntegerJumps (m w * R (j w)) := ((hz _).map _).natCast_smul _
  let h := ((harderNarasimhanFiltration ν z).fibre (φ s)).map f.subspaceHom
  let h' := (harderNarasimhanFiltration ν' z').fibre s
  have integral : h.HasIntegerJumps ρ :=
    (hasIntegerJumps_fibre_harderNarasimhanFiltration hz _).map _
  have means : h'.mean = φ.degree * h.mean := by
    rw [mean_map, mean_fibre_harderNarasimhanFiltration hz,
      mean_fibre_harderNarasimhanFiltration hz']
    simp [z', mean_smul, mean_map, ← cover.sum_eq]
  suffices ∀ i : ℕ, h.step (ρ - i) ≤ h'.step (φ.degree * (ρ - i)) from
    integral.eq_smul (by simp [φ.degree_pos.ne']) means this
  intro i
  let g (A : M.Sub (Fin (i + 1))) := (f.app A).map (φ.substitutionMatrix _)
  have values (A t) : (g A).valuesAt t = f.app (A.valuesAt (φ t)) := by
    rw [valuesAt_map_substitutionMatrix, f.app_map]
  let B := (span (Γ (i + 1))).sections (i + 1)
  have span_le : span (g B) ≤ span (g (Γ (i + 1))) :=
    span_le_span <| cover.eventually_notMem.mono fun t off => by
      rw [values, values, ← fibre_span, fibre_span_parabolicSections off]
  let Γ' := parabolicSections ν' z' fun w => (m w * R (j w) : ℕ)
  have parabolic := calc g (Γ (i + 1))
    _ ≤ (parabolicSections ν (z · |>.map f.subspaceHom) (R ·) _).map (φ.substitutionMatrix _) :=
        Sub.map_mono _ (f.app_parabolicSections_le (b := ν) (by simp) (by simp))
    _ ≤ Γ' (φ.degree * i + 1) := by
        simpa [Γ'] using! map_substitutionMatrix_parabolicSections_le cover.le_multiplicity
  have level : φ.degree * (ρ - i : ℝ) = (∑ w, m w * R (j w) : ℕ) - (φ.degree * i : ℕ) := by
    simp [cover.sum_eq (R ·), mul_sub]
  calc f.app (((harderNarasimhanFiltration ν z).fibre (φ s)).step (ρ - i))
    _ = (g B).valuesAt s := by rw [values, step_fibre_harderNarasimhanFiltration hz, fibre_span]
    _ ≤ fibre s (span (g (Γ (i + 1)))) := valuesAt_le_fibre span_le
    _ ≤ fibre s (span (Γ' (φ.degree * i + 1))) := (fibre s).mono (span_mono parabolic)
    _ = h'.step (φ.degree * (ρ - i)) := by rw [level, step_fibre_harderNarasimhanFiltration hz']

end ParabolicBundle
