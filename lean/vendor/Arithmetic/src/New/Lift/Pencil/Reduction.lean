module

public import New.Lift.Pencil.DiscPairing
public import New.Lift.FiltrationCone.LocalPairing
public import New.Lift.FiltrationCone.Defs

@[expose] public section

open ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
  NumberField Filter FiltrationCone MetricLatticeHom
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
  (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {ι : Type} [Fintype ι]

omit [Fintype ι] in

abbrev FiltrationCone.markedPointEmbedding {s : ι → OnePoint (𝓞 F)} (apart : s.Injective) :
    ι ↪ OnePoint F :=
  ⟨_, (Option.map_injective RingOfIntegers.coe_injective).comp apart⟩

omit [NumberField F] [Fintype ι] in

theorem FiltrationCone.notMem_range_markedPointEmbedding {s : ι → OnePoint (𝓞 F)}
    (apart : s.Injective) {u : 𝓞 F} (off : ∀ i, s i ≠ u) :
    ↑(u : F) ∉ Set.range (markedPointEmbedding apart) :=
  fun ⟨i, eq⟩ => off i (Option.map_injective RingOfIntegers.coe_injective eq)

namespace IsDedekindDomain.HeightOneSpectrum

def redBundleFiltration (ω : LimitBundleFiltration G) : LimitBundleFiltration (G.LimitFibre P) :=
  mapUltralimit (G.reductionAt P).subbundleHom ω

variable (ω : LimitBundleFiltration G)

theorem norm_redBundleFiltration : ‖P.redBundleFiltration ω‖ = ‖ω‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _

theorem redBundleFiltration_const (y : G) : P.redBundleFiltration (const y) = const (P.red y) := by
  let r := G.reductionAt P
  obtain ⟨u, hu⟩ : ∃ u, Represents u y := ⟨_, y.represents_out⟩
  have left := represents_mapUltralimit r.subbundleHom
    (represents_mapUltralimit (Subbundle.const _) hu)
  have right := represents_mapUltralimit (Subbundle.const _) (P.represents_red hu)
  exact left.unique right fun _ => RealFiltration.ext fun _ => r.subbundleHom_const _

theorem inner_const_le_redBundleFiltration (y : G) :
    ⟪ω, const y⟫ ≤ ⟪P.redBundleFiltration ω, const (P.red y)⟫ := by
  rw [← redBundleFiltration_const]
  exact (isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..

theorem dist_fibre_redBundleFiltration_le (y : G) (s) :
    dist ((P.redBundleFiltration ω).fibre s) (P.red y) ≤ dist ω (const y) := by
  grw [← fibre_const s (P.red y), dist_fibre_le, ← redBundleFiltration_const]
  exact (isNormPreservingContraction_mapUltralimit _).dist_le ..

variable {ω}

theorem parabolicDegree_le_redBundleFiltration (finite : ω.HasFiniteDegree)
    {s : ι → OnePoint (𝓞 F)} (apart : Function.Injective fun w => (s w).map P.toResidue)
    (z : ι → G) : (P.redBundleFiltration ω).HasFiniteDegree ∧
      parabolicDegree (markedPointEmbedding (.of_comp apart)) z ω ≤
        parabolicDegree ⟨_, apart⟩ (P.red ∘ z) (P.redBundleFiltration ω) := by
  let r := G.reductionAt P
  let ν := markedPointEmbedding (.of_comp apart)
  let x : ι ↪ OnePoint 𝔽̄_[P.p] := ⟨_, apart⟩
  choose y R model using fun w => WeightCone.exists_isIntegralApproximation (z w)
  obtain ⟨ζ, c, hζ, limit : Tendsto c _ (𝓝 (parabolicDegree ν z ω)), bound⟩ :=
    (le_parabolicDegree_iff_exists_represents ν model).1 ⟨finite, le_rfl⟩
  let ζ' (k) : BundleFiltration (G.fibre P).M := (ζ k).map r.subbundleHom
  have kept (k) : c k ≤
      (ζ' k).parabolicDegree x (y · k |>.map r.subspaceHom) / WeightCone.scale G k := by
    grw [(bound k).2]
    gcongr
    exact r.parabolicDegree_le_parabolicDegree_map (fun _ => rfl) (fun _ => rfl)
      (model · |>.hasIntegerJumps k) (bound k).1
  exact (le_parabolicDegree_iff_exists_represents x fun w => (model w).map _).2
    ⟨ζ', c, represents_mapUltralimit _ hζ, limit,
      fun k => ⟨r.hasFiniteDegreeSteps_map_subbundleHom (bound k).1, kept k⟩⟩

def discPairing (s : 𝓞 F) : BusemannPairing (LimitBundleFiltration G) 1 :=
  (G.discPairing P s).atScales NNReal.factorial_pos

variable {s t : 𝓞 F} {y : G}

theorem discPairing_congr (congr : P.toResidue s = P.toResidue t) :
    P.discPairing (G := G) t = P.discPairing s := by
  rw [discPairing, G.discPairing_congr P congr, discPairing]

theorem discPairing_const (η : G) :
    (P.discPairing s).pair (const η) (const y) = P.pairing.pair η y :=
  FiltrationPairing.atScales_mapUltralimit NNReal.factorial_pos (fun _ _ => jetPairing_const ..) η y

theorem localParabolicDegree_add_degree_le (finite : ω.HasFiniteDegree) :
    localParabolicDegree (s : F) y ω + (P.redBundleFiltration ω).degree ≤
      (P.discPairing s).pair ω (const y) + ω.degree := by
  obtain ⟨ζ, D, hζ, limit, bound⟩ := finite.degreeLE
  obtain ⟨z, R, model⟩ := WeightCone.exists_isIntegralApproximation y
  let reduced (k) : BundleFiltration (G.fibre P).M :=
    (ζ k).map (G.reductionAt P).subbundleHom
  let pair (k) := (G.discPairing P s).pair (ζ k) ((z k).map (Subbundle.const _))
  have pairs : Tendsto (fun k => pair k / k.factorial) (hyperfilter ℕ)
      (𝓝 ((P.discPairing s).pair ω (const y))) := by
    simpa [WeightCone.scale, NeZero.ne] using!
      FiltrationPairing.tendsto_atScales _ NNReal.factorial_pos hζ (model.map _).represents
  have rigid (k) : (ζ k).localDegree (s : F) (z k) + (reduced k).quotientDegree ≤
      pair k + (ζ k).quotientDegree :=
    G.localDegree_add_quotientDegree_le P _ _ (bound k).1
  have stage (k) : (reduced k).quotientDegree / k.factorial ≤
      D k - ((ζ k).localDegree (s : F) (z k) / k.factorial - pair k / k.factorial) := by
    have bounded : (ζ k).quotientDegree / k.factorial ≤ D k := (bound k).2
    linear_combination rigid k / (k.factorial : ℝ) + bounded
  have bounded : (P.redBundleFiltration ω).DegreeLE
      (ω.degree - (localParabolicDegree (s : F) y ω - (P.discPairing s).pair ω (const y))) :=
    ⟨reduced, _, represents_mapUltralimit _ hζ,
      limit.sub ((tendsto_localDegree_div_scale _ model.represents hζ).sub pairs),
      fun k => ⟨(G.reductionAt P).hasFiniteDegreeSteps_map_subbundleHom (bound k).1, stage k⟩⟩
  linarith [bounded.degree_le]

end IsDedekindDomain.HeightOneSpectrum
