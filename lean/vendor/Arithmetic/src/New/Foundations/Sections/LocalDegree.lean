module

public import New.Foundations.Filtration.FiltrationPairing
public import New.Foundations.Sections.JetFiltration
public import New.Foundations.Sections.BundleFiltration

@[expose] public section

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open Subbundle BundleFiltration FiltrationPairing

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} (s : OnePoint K) (z : M.Filtration)
  {x : Subbundle M} {c : ∀ e, M.Sub (Fin e)}

section Tower

variable {O : Type} [CommRing O] [Algebra O K] {N : ℕ+ → RankModule O}
  (r : ∀ e, M.Reduction (.id O) (N e)) (Θ : ∀ e, (N e).Filtration) (s : OnePoint O)

noncomputable def jetPairing : FiltrationPairing (Subbundle M) 1 :=
  .ofTower (fun e => reducedInterpolation (r e) e) fun e => (jetFiltration s e (Θ e)).rescale e

theorem rescale_jetFiltration_coneAdd {N : RankModule O} (r : M.Reduction (.id O) N) (w) (e : ℕ+) :
    (jetFiltration s e w).rescale e ∔ (z.map (const M)).map (reducedInterpolation r e) =
      (jetFiltration s e (w ∔ z.map r.subspaceHom)).rescale e := by
  rw [map_const_map_reducedInterpolation, jetFiltration_coneAdd, rescale_coneAdd]

theorem tendsto_jetPairing_indicator (le : c ≤ x.sections)
    (bounded : BddAbove (.range fun e : ℕ => e * val x - dim (c e))) :
    letI weight (e : ℕ+) (w) := ⟪indicator ((r e).subspaceHom (c e)), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e (Θ e ∔ z.map (r e).subspaceHom) - weight e (Θ e)))
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).pair (indicator x) (z.map (const M)))) := by
  obtain ⟨C, bound⟩ := bounded
  have inside (e) : c e ≤ x.interpolation e := (le e).trans (sections_le_interpolation e)
  let f (e : ℕ+) := (r e).subspaceHom (ι := Fin e)
  have near (e : ℕ+) : e * dist (reducedInterpolation (r e) e x) (f e (c e)) ≤ C := calc
    _ = dist (f e (x.interpolation e)) (f e (c e)) := mul_div_cancel₀ _ (by simp)
    _ ≤ dist (x.interpolation e) (c e) := (r e).dist_app_le ..
    _ = e * val x - dim (c e) := by rw [dist_comm, dist_of_le (inside e), ← dim_interpolation]
    _ ≤ C := bound ⟨e, rfl⟩
  let y (e : ℕ+) := (indicator (f e (c e))).rescale e
  let Ξ (e : ℕ+) := (jetFiltration s e (Θ e)).rescale e
  have limit : Tendsto (fun e : ℕ+ =>
      ⟪y e, Ξ e ∔ (z.map (const M)).map (reducedInterpolation (r e) e)⟫ - ⟪y e, Ξ e⟫)
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).pair (indicator x) (z.map (const M)))) :=
    tendsto_ofTower_indicator _ _ near
  simpa only [y, Ξ, rescale_jetFiltration_coneAdd, inner_rescale, mul_sub] using limit

theorem jetPairing_const (η : M.Filtration) :
    (jetPairing r Θ s).pair (η.map (const M)) (z.map (const M)) =
      (ofTower (r · |>.subspaceHom) Θ).pair η z := by
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun e => ?_) (tendsto_ofTower ..)
  rw [rescale_jetFiltration_coneAdd, map_const_map_reducedInterpolation]
  simp [inner_rescale, inner_pow_jetFiltration, ← mul_sub]

end Tower

noncomputable def localPairing : FiltrationPairing (Subbundle M) 1 :=
  jetPairing (fun _ => (1 : M.Hom M).toReduction) 0 s

noncomputable abbrev BundleFiltration.localDegree (ξ : BundleFiltration M) : ℝ :=
  (localPairing s).pair ξ (z.map (Subbundle.const M))

theorem mul_localDegree_le_of_finiteDegree {L : Type*} [CompleteMetricLattice L]
    (f : MetricLatticeHom (Subbundle M) L) (g : RealFiltration L → ℝ) {c : ℝ}
    (continuous : Continuous g) (integral : ∀ {y}, y.IsFinite → g y = lovasz (g <| indicator ·) y)
    (bot : g (indicator ⊥) = 0) (top : g (indicator ⊤) = c * z.mean)
    (le : ∀ x ∈ finiteDegree M, c * localDegree s z (indicator x) ≤ g (indicator (f x))) (ξ) :
    c * localDegree s z ξ ≤ g (ξ.map f) := by
  have step (x) : c * localDegree s z (indicator x) ≤ g (indicator (f x)) :=
    dense_finiteDegree.induction le (isClosed_le (by fun_prop) (by fun_prop)) x
  refine dense_isFinite.induction (fun ξ finite => ?_) (isClosed_le (by fun_prop) (by fun_prop)) ξ
  rw [localDegree, eq_lovasz _ finite, integral (finite.map f), ← lovasz_const_mul, lovasz_map]
  exact finite.lovasz_mono (by simp [f.map_bot', bot]) (by simp [f.map_top', top, mean_map])
    fun _ => step _

theorem tendsto_localDegree_indicator (le : c ≤ x.sections)
    (bounded : BddAbove (.range fun e : ℕ => e * val x - dim (c e))) :
    letI weight (e : ℕ+) (w) := ⟪indicator (c e), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e z - weight e 0)) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
  simpa only [Pi.zero_apply, zero_coneAdd] using!
    tendsto_jetPairing_indicator z (fun _ => (1 : M.Hom M).toReduction) 0 s le bounded

variable {s z} {R m : ℕ} {φ : RationalMap K} {ξ : BundleFiltration M} (hz : z.HasIntegerJumps R)
include hz

section Saturated

variable {δ : ℝ} (le : c ≤ x.sections)
  (deficit : Tendsto (fun e : ℕ => e * val x - dim (c e)) atTop (𝓝 δ))
  (hc : IsSaturatedAt c s) (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
include le deficit hc generic

theorem localDegree_indicator_of_le_sections : localDegree s z (indicator x) =
    ∑ j ∈ .range (2 * R), dim (valuesOfWeight c s z (R - j)) - R * val x := by
  let gain (k) := ∑ j ∈ .range (2 * R),
    dim ((c (k + 1) ⊓ (jetFiltration s _ z).step (R - j)).valuesAt s) -
      R * (dim (c (k + 1)) - dim (c k))
  have total (e) : ⟪indicator (c e), jetFiltration s e z⟫ - ⟪indicator (c e), jetFiltration s e 0⟫ =
      ∑ k ∈ .range e, gain k := by
    rw [hc.inner_jetFiltration_zero, hc.inner_jetFiltration]
    simp [gain, lovasz_dim_valuesAt hz, hc.dim_valuesAt, Finset.sum_add_distrib]
  have rank : Tendsto (fun k => dim (c (k + 1)) - dim (c k)) atTop (𝓝 (val x)) := by
    convert (deficit.sub (deficit.comp (tendsto_add_atTop_nat 1))).add_const (val x) using 2
    · push_cast [Function.comp_apply]
      ring
    · ring
  have means : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * ∑ k ∈ .range e, gain k) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
    simpa only [total] using tendsto_localDegree_indicator s z le deficit.bddAbove_range
  refine tendsto_nhds_unique means ((Tendsto.cesaro ?_).comp PNat.tendsto_hyperfilter_atTop)
  exact (tendsto_finsetSum _ fun j _ => tendsto_dim_valuesOfWeight generic _).sub (rank.const_mul _)

theorem tendsto_sub_dim_inf_step_jetFiltration :
    Tendsto (fun e : ℕ => e * val x - dim (c e ⊓ (jetFiltration s e z).step R)) atTop
      (𝓝 (δ + (R * val x - localDegree s z (indicator x)))) := by
  let D (a) (e : ℕ) := e * val x - dim (c e ⊓ (jetFiltration s e z).step a)
  let cost (a) := val x - dim (valuesOfWeight c s z a)
  have step (a l) (lower : Tendsto (D (a - 1)) atTop (𝓝 l)) :
      Tendsto (D a) atTop (𝓝 (l + cost a)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 <| .congr (fun e => ?_) <|
      lower.add ((tendsto_dim_valuesOfWeight generic a).const_sub (val x))
    simp only [D, hc.dim_inf_step_jetFiltration_succ, Nat.cast_succ]
    ring
  have raise (n : ℕ) (a : ℝ) (top : z.step (a - n) = ⊤) :
      Tendsto (D a) atTop (𝓝 (δ + ∑ j ∈ .range n, cost (a - j))) := by
    induction n generalizing a with
    | zero => simpa [D, step_jetFiltration_eq_top_of_step_eq_top (by simpa using top)]
    | succ n ih =>
      simpa only [Finset.sum_range_succ', add_assoc, Nat.cast_succ, Nat.cast_zero, sub_zero,
        sub_add_eq_sub_sub_swap] using step a _ (ih _ (by simpa [sub_sub, add_comm] using top))
  have total : R * val x - localDegree s z (indicator x) = ∑ j ∈ .range (2 * R), cost (R - j) := by
    simp [cost, localDegree_indicator_of_le_sections hz le deficit hc generic]
    ring
  rw [total]
  exact raise _ R (hz.isBounded.top _ (by simp [two_mul]))

end Saturated

theorem localDegree_indicator (hx : x ∈ finiteDegree M) :
    localDegree s z (indicator x) =
      ∑ j ∈ .range (2 * R), dim (valuesOfWeight x.sections s z (R - j)) - R * val x :=
  localDegree_indicator_of_le_sections hz le_rfl (tendsto_sectionDeficit hx)
    (x.isSaturatedAt_sections s) (.of_forall x.isSaturatedAt_sections)

variable (s ξ)

theorem localDegree_le : localDegree s z ξ ≤ ⟪ξ.fibre s, z⟫ := by
  rw [← one_mul (localDegree s z ξ)]
  refine mul_localDegree_le_of_finiteDegree s z (fibre s) (⟪·, z⟫) (by fun_prop)
    (integral := fun _ => inner_eq_lovasz ..) (bot := inner_indicator_bot _)
    (top := by simp [inner_indicator_top]) (fun x hx => ?_) ξ
  have values_le (a) : valuesOfWeight x.sections s z a ≤ fibre s x ⊓ z.step a :=
    iSup_le fun e => (Sub.map_inf_le ..).trans
      (inf_le_inf (valuesAt_sections_le ..) (by simpa using map_jetRow_step_jetFiltration_le 0))
  calc _ ≤ ∑ j ∈ .range (2 * R), dim (fibre s x ⊓ z.step (R - j)) - R * val x := by
        grw [one_mul, localDegree_indicator hz hx, values_le]
    _ = _ := by
        rw [inner_indicator_eq_sum hz.step_ceil hz.isBounded, MetricLatticeHom.val_map, two_mul]

theorem mul_localDegree_le (ramified : m ≤ φ.multiplicity s (φ s)) :
    m * localDegree (φ s) z ξ ≤ localDegree s ((m : ℝ≥0) • z) (ξ.map (Subbundle.pullback φ)) := by
  refine mul_localDegree_le_of_finiteDegree (φ s) z (pullback φ) (localDegree s ((m : ℝ≥0) • z))
    (by fun_prop) (integral := (eq_lovasz _ · _)) (bot := pair_indicator_bot ..)
    (top := by simp [mean_map, mean_smul]) (fun x hx => ?_) ξ
  let values := valuesOfWeight x.sections (φ s) z
  let pulled := valuesOfWeight (Subbundle.pullback φ x).sections s ((m : ℝ≥0) • z)
  have values_le (i : ℕ) : values (R - (i / m : ℕ)) ≤ pulled (m * R - i) := iSup_le fun e => by
    have level : (m * R - i : ℝ) ≤ m * (R - (i / m : ℕ)) := by
      grw [mul_sub, ← Nat.cast_mul m (i / m), Nat.mul_div_le]
    have pull : (x.sections e ⊓ (jetFiltration (φ s) e z).step (R - (i / m : ℕ))).map
        (φ.substitutionMatrix e) ≤ (Subbundle.pullback φ x).sections _ ⊓
          (jetFiltration s _ ((m : ℝ≥0) • z)).step (m * R - i) := by
      grw [Sub.map_inf_le, map_substitutionMatrix_sections_le,
        map_substitutionMatrix_step_jetFiltration_le φ ramified, antitone_step _ level]
    rw [← valuesAt_map_substitutionMatrix]
    exact le_iSup_of_le _ (Sub.map_mono _ pull)
  calc m * localDegree (φ s) z (indicator x)
    _ = ∑ i ∈ .range (2 * (m * R)), dim (values (R - (i / m : ℕ))) - m * R * val x := by
      rw [localDegree_indicator hz hx, mul_sub, ← Finset.sum_range_mul_div, mul_left_comm,
        mul_assoc]
    _ ≤ ∑ i ∈ .range (2 * (m * R)), dim (pulled (m * R - i)) - m * R * val x := by grw [values_le]
    _ = _ := by
      rw [localDegree_indicator (hz.natCast_smul m) (pullback_mem_finiteDegree φ hx),
        MetricLatticeHom.val_map, Nat.cast_mul]

end ParabolicBundle
