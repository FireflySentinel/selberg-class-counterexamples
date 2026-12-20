module

public import New.Model.Adelic.Degree.SlopeInequality
public import Lib.ValuedLattice.RealFiltration.IntegerJumps

@[expose] public section

open NumberField IsDedekindDomain RankModule ValuedModule PlaceModule CatZeroCone
  RealFiltration
open scoped NNReal

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {s : Finset (HeightOneSpectrum (𝓞 K))}

namespace AdelicModel

variable (𝒜 : AdelicModel K)

theorem pair_sub_height {y : 𝒜.M.Filtration} (hy : y.IsFinite) (x) :
    𝒜.lattices.pair s y x - 𝒜.height y = lovasz (𝒜.adelicDeg s 0 x) y := by
  have pair : 𝒜.lattices.pair s y x = lovasz (fun S => 𝒜.lattices.pair s (indicator S) x) y := by
    simp only [GlobalLattices.pair, hy.lovasz_sum, lovasz_const_mul,
      ← FiltrationPairing.eq_lovasz _ hy]
  rw [pair, height, sub_neg_eq_add, add_comm]
  exact (hy.lovasz_add ..).symm

open Finset in

theorem sum_adelicDeg_step {q : 𝒜.M.Filtration} {R a : ℕ} (hq : q.HasIntegerJumps R) (le : R ≤ a)
    (x) (r : ℝ) : letI χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 x
    ∑ j ∈ range (a + R), (χ (q.step (a - j)) + (a - j - 1 / 2) * r * dim (q.step (a - j))) =
      𝒜.lattices.pair s (q.shift R) x - 𝒜.height q + R * 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit) +
        r / 2 * (‖q‖ ^ 2 - R ^ 2) := by
  have bounds : q ∈ Set.Icc (const (-R)) (const a) := ⟨hq.isBounded.1, (hq.mono le).isBounded.2⟩
  have dimensions : r / 2 * (‖q‖ ^ 2 - R ^ 2) =
      ∑ j ∈ range (a + R), (a - j - 1 / 2) * r * dim (q.step (a - j)) := by
    simpa [norm_sq_eq_sum hq.step_ceil bounds, mul_sum] using! sum_congr rfl fun j _ => by ring!
  have degrees : 𝒜.lattices.pair s q x - 𝒜.height q = ∑ j ∈ range (a + R),
      𝒜.adelicDeg s 0 x (q.step (a - j)) - R * 𝒜.adelicDeg s 0 x (⊤ : 𝒜.M.Sub Unit) :=
    (𝒜.pair_sub_height hq.isFinite x).trans
      (lovasz_eq_sum_of_mem_Icc hq.step_ceil bounds (by simp))
  rw [sum_add_distrib, ← dimensions, GlobalLattices.pair_shift]
  unfold adelicDeg at degrees ⊢
  linear_combination -degrees

theorem slope_inequality_row {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub Unit}
    (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {l : ι → ℝ} {r : Matrix Unit ι (𝓞 K)} {b : ℝ}
    (norm_le : ∑ i, house (r () i : K) * (l i).exp ≤ b.exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, r ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI V := S.mapSup (r.mapAlgebraMap K) U
    letI Z := S.infComap (r.mapAlgebraMap K) U
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s 0 z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s 0 z V + b * (dim V - dim U) + 1 := by
  set V := S.mapSup (r.mapAlgebraMap K) U
  set Z := S.infComap (r.mapAlgebraMap K) U
  have radii : ∑ i, house (r () i : K) * (l i).exp + b.exp ≤ (b + 1).exp := by
    grw [norm_le, Real.exp_add, ← Real.exp_one_gt_two, mul_two]
  have exact : 𝒜.adelicDeg s l x S + 𝒜.adelicDeg s (fun _ => b) z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s (fun _ => b + 1) z V :=
    𝒜.slope_inequality hS hU (fun _ => radii) maps
  unfold adelicDeg at exact ⊢
  rw [boxDeg_const hU, boxDeg_const (hS.mapSup _ hU)] at exact
  have le_one : dim V ≤ 1 := by simpa [dim_top] using dim_mono (le_top (a := V))
  linear_combination exact + le_one

end AdelicModel
