module

public import Lib.NumberField.Prime.Weight
public import New.Foundations.Place.Pairing
public import New.Model.Gaussian.Model.Laws

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset
  Discrete.PartitionProfile

noncomputable section

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}

structure LocalLattices (G : GaussianModel K) (𝔭 : HeightOneSpectrum (𝓞 K))
    extends place : PlaceModule (𝓞 (AlgebraicClosure K)), place.IntegralStructure (𝓞 K) G.M where
  pow_le_annihilator (e : ℕ) :
    𝔭.asIdeal ^ e ≤ (place.ballInterval e).annihilator.comap (algebraMap (𝓞 K) _)
  placeAction : Symmetry →* place.symmetries
  isEquivariant (g : Symmetry) :
    toIntegralStructure.IsEquivariant (G.action g) (place.rayAction (placeAction g))

theorem LocalLattices.pow_smul_mem_reesHom {𝔭} (L : LocalLattices G 𝔭)
    {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι (𝓞 K)}
    {S x z} (maps : t ∈ L.reesHom S x z) (u : 𝓞 K) (i : ℕ) :
    u ^ i • t ∈ L.reesHom S x (z.shift (-(i * divisor u 𝔭))) := by
  obtain ⟨e, order, mem⟩ := exists_divisor_eq u 𝔭
  have mem_pow : u ^ i ∈ 𝔭.asIdeal ^ (e * i) := by
    simpa only [pow_mul] using Ideal.pow_mem_pow mem i
  simpa [order, mul_comm] using L.smul_mem_reesHom maps (L.pow_le_annihilator _ mem_pow)

abbrev GlobalLattices (G : GaussianModel K) := ∀ 𝔭, LocalLattices G 𝔭

namespace GlobalLattices

variable (L : GlobalLattices G) {ι κ : Type} [Fintype ι] [Fintype κ]

def index (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (t : Matrix κ ι (𝓞 K))
    (S : G.M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).truncatedIndex t S n

variable {t : Matrix κ ι (𝓞 K)} {S : G.M.Sub ι}

theorem index_mono {s s' n} (subset : s ⊆ s') : L.index s n t S ≤ L.index s' n t S :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le ((L 𝔭).truncatedIndex_nonneg ..)

omit [NumberField K] in

theorem truncatedIndex_app (𝔭) (g : Symmetry) :
    (L 𝔭).truncatedIndex t ((G.action g).app S) = (L 𝔭).truncatedIndex t S := funext fun n => by
  simp only [IntegralStructure.truncatedIndex, ← Hom.app_map, val_app,
    IntegralStructure.lattice_app ((L 𝔭).isEquivariant g)]
  rw [← app_ball ((L 𝔭).placeAction g), ← Hom.app_mapSup, val_app, app_ball]

theorem index_app (g : Symmetry) (s n) : L.index s n t ((G.action g).app S) = L.index s n t S := by
  simp only [index, truncatedIndex_app]

variable (s : Finset (HeightOneSpectrum (𝓞 K))) (y : RealFiltration (G.M.Sub ι))
  (x : HeightOneSpectrum (𝓞 K) → G.M.Filtration)

def pair : ℝ := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.pair y ((x 𝔭).pow ι)

theorem pair_shift (c) :
    L.pair s (y.shift c) x = L.pair s y x + c * L.pair s (.indicator (⊤ : G.M.Sub ι)) x := by
  simp only [pair, FiltrationPairing.shift_left, mul_add, mul_sum, mul_left_comm c,
    sum_add_distrib]

theorem pair_indicator_shift_neg (c : _ → ℝ) (S : G.M.Sub ι) :
    L.pair s (.indicator S) (fun 𝔭 => (x 𝔭).shift (-c 𝔭)) =
      L.pair s (.indicator S) x - (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * c 𝔭) * dim S := by
  simp [pair, Filtration.shift_pow, FiltrationPairing.shift_right,
    RealFiltration.mean_indicator, mul_sub, ← sub_eq_add_neg, sum_mul, mul_assoc]

end GlobalLattices
