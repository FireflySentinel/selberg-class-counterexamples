module

public import New.Model.Gaussian.Rank.Existence
public import New.Model.Gaussian.ProductFormula.Defs
public import New.Model.Gaussian.ProductFormula.LocalFunctional

@[expose] public section

open Finset Tensor Real Filter Topology Discrete NumberField IsDedekindDomain
open Fintype (card)
open scoped NNReal Classical House

namespace Gaussian

open Layout

section Array

variable {K O O' κ ι : Type} [Field K] [NumberField K] [CommRing O] [CommRing O'] [Algebra (𝓞 K) O]
  [Algebra (𝓞 K) O'] [Fintype κ] [Fintype ι] {n : ℕ} {m : Matrix κ ι (𝓞 K)} {m' : Matrix κ ι O}
  {F : GeodesicFunctional (𝓞 K)} {σ : ValuedPoint O} {G : F.LocalFunctional σ} {S : Stage}
  {b : κ → Label} {a : ι → Label} {z B : ℝ}

theorem blockSize_mapAlgebraMap (x : Fin n → κ × ι × Patterns S) :
    blockSize b a (m.mapAlgebraMap O) G x = blockWeight F b a x *
      (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) := by
  simp [blockSize, Function.comp_def, blockCoeff, ← IsScalarTower.algebraMap_apply]

variable (G) in

theorem size_algebraMap_le {Ω : Type} [Fintype Ω] (E : Layout Ω) (μ : Ω → 𝓞 K) :
    E.size G.functional (algebraMap (𝓞 K) σ.Ω ∘ μ) ≤ E.size F μ :=
  ciSup_le fun P => (G.le (E.tensorOn μ P)).trans (apply_tensorOn_le_size F P)

theorem stageSize_le_of_localFunctional
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    {u : ValuedPoint O'} (G' : F.LocalFunctional u) :
    stageSize S b a (m.mapAlgebraMap O') G' ≤ stageSize S b a (m.mapAlgebraMap O) G := by
  refine stageSize_le_of_blockSize_le _ _ (stageSize_nonneg ..) fun n x => ?_
  have same : (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) =
      (blockLayout b a x).size F (blockCoeff x m) :=
    iSup_congr fun P => extension (tensorOn _ _ P)
  grw [← blockSize_le_pow _ G x, blockSize_mapAlgebraMap, blockSize_mapAlgebraMap, same,
    size_algebraMap_le G']

theorem blockSize_le_pow_mul_exp (hz : 0 < z) (le : stageSize S b a m' G ≤ z + B)
    (x : Fin n → κ × ι × Patterns S) : blockSize b a m' G x ≤ z ^ n * exp (n / z * B) := by
  have tangent : z + B ≤ z * exp (B / z) := by
    grw [← add_one_le_exp, mul_add_one, mul_div_cancel₀ _ hz.ne', add_comm]
  calc _ ≤ stageSize S b a m' G ^ n := blockSize_le_pow ..
    _ ≤ (z * exp (B / z)) ^ n := pow_le_pow_left₀ (stageSize_nonneg ..) (le.trans tangent) n
    _ = _ := by rw [mul_pow, ← exp_nat_mul, div_mul_comm, mul_comm _ (n : ℝ)]

theorem sum_le_of_pow_lt_blockSize (hz : 0 < z) {x : Fin n → κ × ι × Patterns S}
    (large : z ^ n < blockSize 0 a m' G x) {d : κ → ℝ} {e : ι → ℝ}
    (le : stageSize S (0, d ·) (e +ᵥ a) m' G ≤ z + B) :
    ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  set D := ∑ l, (d (x l).1 + e (x l).2.1)
  have raised : blockWeight F (0, d ·) (e +ᵥ a) x = exp D * blockWeight F 0 a x := by
    rw [← exp_add, ← sum_add_distrib]
    exact congrArg exp (sum_congr rfl fun _ _ => by simp [logWeight, Label.vadd_def]; ring)
  refine exp_le_exp.1 (le_of_mul_le_mul_right ?_ (pow_pos hz n))
  calc exp D * z ^ n ≤ exp D * blockSize 0 a m' G x := by grw [large]
    _ ≤ _ := by simpa only [blockSize, raised, mul_assoc, mul_comm (z ^ n)] using!
        blockSize_le_pow_mul_exp hz le x

variable {h : κ → ℝ} {c : ι → ℝ}

theorem exists_sum_exp_lt (rows : ∀ j, mass (m j) ≤ exp (h j)) :
    ∃ c : ι → ℝ, (∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i)) ∧ ∑ i, exp (c i) < card κ + 1 := by
  let s (i) := ∑ j, ‖m j i‖ / exp (h j)
  have total : ∑ i, s i ≤ card κ := by
    simpa [s, mass, sum_comm (γ := ι), ← sum_div] using
      sum_le_sum (s := univ) fun j _ => (div_le_one (exp_pos _)).2 (rows j)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos (card ι : ℝ)
  have pos (i) : 0 < s i + ε := by positivity
  refine ⟨(log <| s · + ε), fun i => by grw [exp_log (pos i), ← hε, add_zero], ?_⟩
  simpa [exp_log, pos, sum_add_distrib] using add_lt_add_of_le_of_lt total small

theorem sum_prod_le_of_comp_mem_rearrangements {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : (Fin n → Ω) → Prop} [Fintype (Subtype p)] (f : Ω → α) {w : Fin n → α}
    (mem : ∀ y : Subtype p, f ∘ y.1 ∈ rearrangements w) {u : Ω → ℝ} (nonneg : ∀ s, 0 ≤ u s)
    {g : α → ℝ} (fibres : ∀ v, ∑ s with f s = v, u s ≤ exp (g v)) {C : ℝ}
    (total : ∑ l, g (w l) ≤ C) :
    ∑ y : Subtype p, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements w))) := by
  let k (y : Subtype p) : rearrangements w := ⟨f ∘ y.1, mem y⟩
  have same_image (w') : ∑ y with k y = w', ∏ l, u (y.1 l) ≤ exp C :=
    calc _ ≤ ∏ l, ∑ s with f s = w'.1 l, u s := by
          rw [prod_univ_sum]
          exact sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
            (by simp +contextual [image_subset_iff, k, Subtype.ext_iff, funext_iff])
            (fun _ _ => le_rfl) fun y _ _ => prod_nonneg fun l _ => nonneg (y l)
      _ ≤ exp (∑ l, g (w'.1 l)) := by
          rw [exp_sum]
          exact prod_le_prod₀ (fun _ _ => sum_nonneg fun s _ => nonneg s) fun _ _ => fibres _
      _ ≤ exp C := exp_le_exp.2 ((rearrangements.sum_comp w' g).trans_le total)
  grw [← sum_fiberwise _ k, same_image, sum_const, nsmul_eq_mul', exp_add, ← le_exp_log, card_univ]

theorem mass_blockCoeff_le {A : Type} [Fintype A] {x : Fin n → κ × ι × A} {H C : ℝ} (hC : 0 ≤ C)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) (columns : ∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i))
    (rows_le : ∑ l, h (x l).1 ≤ H) (columns_le : ∑ l, c (x l).2.1 ≤ C) :
    mass (blockCoeff x m) ≤ exp (H + C + logCardMinRowsColumns x) := by
  let u (s : κ × ι × A) := ‖m s.1 s.2.1‖ / exp (h s.1)
  have factor (y : Block x) : ‖blockCoeff x m y‖ ≤ exp H * ∏ l, u (y.1 l) := by
    have same : ∑ l, h (y.1 l).1 = ∑ l, h (x l).1 := rearrangements.sum_comp (Block.row y) (h ·.1)
    grw [← rows_le, prod_div_distrib, ← exp_sum, same, mul_div_cancel₀ _ (exp_ne_zero _)]
    exact Finset.norm_prod_le ..
  have nonneg (s) : 0 ≤ u s := by positivity
  have row_le (v : κ × A) : ∑ s with row s = v, u s ≤ exp 0 := by
    simpa [u, sum_filter, Fintype.sum_prod_type, Prod.ext_iff, ite_and, ← sum_div,
      div_le_one (exp_pos _), mass] using rows v.1
  have byRows : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (row ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements row (fun y => (Block.row y).2) nonneg row_le (by simpa)
  have column_le (v : ι × A) : ∑ s with s.2 = v, u s ≤ exp (c v.1) := by
    simpa [u, sum_filter, Fintype.sum_prod_type (α₁ := κ)] using columns v.1
  have byColumns :
      ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (Prod.snd ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements Prod.snd (fun y => (Block.column y).2) nonneg column_le
      columns_le
  have both : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + logCardMinRowsColumns x) := by
    rw [← min_add_add_left, exp_monotone.map_min]
    exact le_min byRows byColumns
  grw [mass, factor, ← mul_sum, both, ← exp_add, add_assoc]

variable [F.IsCurved] [F.IsHomogeneous]

variable (a) in

theorem eventually_sum_le_of_rank_lt [Nonempty κ] (hm : m'.mulVec.Surjective) {d : κ → ℝ}
    {e : ι → ℝ} (lt : (profileRank fun _ => G).rank (0, d ·) (0, e ·) m' < card κ + B) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) m', 0 < z ∧
      ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) m' G x → ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  set N := profileRank fun _ => G
  let r (t : ℝ≥0) := N.rank 0 (t • a) m'
  have limit : Tendsto r (𝓝 0) (𝓝 (card κ)) := by
    simpa [← N.rank_zero_zero hm] using! N.tendsto_rank_smul_add m' a 0 0
  filter_upwards [limit.eventually_const_lt (Nat.cast_pos.2 Fintype.card_pos),
    (N.tendsto_rank_smul_add m' a _ e).eventually_lt (limit.add_const B) lt]
    with t (pos : 0 < r t) (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < r t + B)
  filter_upwards [Ioo_mem_nhdsLT pos,
    nhdsWithin_le_nhds ((tendsto_id.add_const B).eventually_const_lt lt)]
    with z ⟨hz, _⟩ (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < z + B)
  exact ⟨hz, (tendsto_stageSize.eventually_le_const lt).mono fun S le n x large =>
    sum_le_of_pow_lt_blockSize hz large le⟩

variable (G a) in

theorem eventually_exists_pow_lt_blockSize [Nonempty κ] (hm : m.mulVec.Surjective)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) (m.mapAlgebraMap O), 0 < z ∧
      ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) (m.mapAlgebraMap O) G x ∧
        mass (blockCoeff x m) ≤ exp (n / z * (∑ j, h j + 2) + logCardMinRowsColumns x) := by
  set m' := m.mapAlgebraMap O
  let N := profileRank fun _ => G
  let B := ∑ j, h j + 1
  obtain ⟨δ, hδ, tangent⟩ : ∃ δ > 0, ∑ j, exp (δ * h j) < card κ + δ * B := by
    have slope : Tendsto (fun δ => (∑ j, exp (δ * h j) - card κ) / δ) (𝓝[>] 0) (𝓝 (∑ j, h j)) := by
      simpa using tendsto_slope_sum_laplace (0, h ·)
    obtain ⟨δ, lt, pos : 0 < δ⟩ :=
      ((slope.eventually_lt_const (lt_add_one _)).and self_mem_nhdsWithin).exists
    exact ⟨δ, pos, by rwa [div_lt_iff₀' pos, sub_lt_iff_lt_add'] at lt⟩
  obtain ⟨c, columns, total : ∑ i, exp (c i) < card κ + 1⟩ := exists_sum_exp_lt rows
  have rows_lt := calc N.rank (0, δ * h ·) 0 m'
    _ ≤ ∑ j, exp (δ * h j) := by
        simpa [Function.comp_def] using! N.rank_const_le 1 (0, δ * h ·) 0 m'
    _ < card κ + δ * B := tangent
  have columns_lt := calc N.rank 0 (0, c ·) m'
    _ ≤ ∑ i, exp (c i) := by simpa [frames.eq_unfold] using! N.rank_zero_le m' 1 (0, c ·)
    _ < card κ + 1 := total
  have onto : m'.mulVec.Surjective := m.mulVec_surjective_map _ hm
  filter_upwards [eventually_sum_le_of_rank_lt a onto (e := 0) rows_lt,
    eventually_sum_le_of_rank_lt a onto (d := 0) columns_lt] with t rows_sum columns_sum
  filter_upwards [self_mem_nhdsWithin, rows_sum, columns_sum]
    with z below ⟨hz, rows_sum⟩ ⟨_, columns_sum⟩
  refine ⟨hz, ?_⟩
  filter_upwards [tendsto_stageSize.eventually_const_lt below, rows_sum, columns_sum]
    with S (lt : z < stageSize S 0 (t • a) m' G) rows_sum columns_sum
  obtain ⟨n, x, large⟩ : ∃ (n : ℕ) (x : Fin n → _), z ^ n < blockSize 0 (t • a) m' G x := by
    by_contra! small
    exact lt.not_ge (stageSize_le_of_blockSize_le m' G hz.le small)
  have rows_le : ∑ l, h (x l).1 ≤ n / z * B := by
    refine le_of_mul_le_mul_left ?_ hδ
    simpa [← mul_sum, mul_left_comm δ] using rows_sum n x large
  have columns_le : ∑ l, c (x l).2.1 ≤ n / z := by simpa using columns_sum n x large
  refine ⟨n, x, large, ?_⟩
  rw [show n / z * (∑ j, h j + 2) = n / z * B + n / z by ring]
  exact mass_blockCoeff_le (by positivity) rows columns rows_le columns_le

theorem lt_sum_of_stageSize_le (hF : F.ObeysLiouville) {𝒱 : WeightedValuedPoints K}
    (price : 0 < 𝒱.massCoeff) (hz : 0 < z)
    (blocks : ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
      z ^ n < blockSize 0 a (m.mapAlgebraMap O) G x ∧
      mass (blockCoeff x m) ≤ exp (n / z * B + logCardMinRowsColumns x)) {Z : 𝒱.ι → ℝ}
    (le : ∀ i, ∀ᶠ S in lateStages, ∀ G' : F.LocalFunctional (𝒱.valuedPoint i),
      stageSize S 0 a (m.mapAlgebraMap _) G' ≤ Z i) :
    z < ∑ i, 𝒱.weight i * Z i + 𝒱.massCoeff * (B + 1) := by
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  set l := 𝒱.massCoeff
  have spreads := eventually_size_mul_exp_le (F := F) k (div_pos price hz) 0 a m
  obtain ⟨S, ⟨n, x, large, mass_le⟩, le, spreads⟩ :=
    (blocks.and ((eventually_all.2 le).and spreads)).exists
  let μ := blockCoeff x m
  let M := logCardMinRowsColumns x
  let E := blockLayout 0 a x
  let weight := blockWeight F 0 a x
  have unweighted : z ^ n / weight < E.size F μ := by
    grw [div_lt_iff₀' (exp_pos _), large, blockSize_mapAlgebraMap, size_algebraMap_le]
  obtain ⟨s, below, above⟩ := exists_between unweighted
  obtain ⟨ζ, rfl⟩ : ∃ ζ, exp ζ = s := ⟨log s, exp_log (below.trans_le' (by positivity))⟩
  let y (i) := ζ + n / z * (Z i - z)
  have small (i) (G' : F.LocalFunctional (𝒱.valuedPoint i)) :
      E.size G'.functional (algebraMap (𝓞 K) (𝒱.valuedPoint i).Ω ∘ μ) < exp (y i) := by
    refine lt_of_mul_lt_mul_left (a := weight) ?_ (exp_nonneg _)
    calc _ = blockSize 0 a (m.mapAlgebraMap _) G' x := (blockSize_mapAlgebraMap x).symm
      _ ≤ z ^ n * exp (n / z * (Z i - z)) := blockSize_le_pow_mul_exp hz (by simp [le]) x
      _ < weight * exp ζ * exp (n / z * (Z i - z)) := by grw [(div_lt_iff₀' (exp_pos _)).1 below]
      _ = _ := by rw [mul_assoc, ← exp_add]
  have mean : ∑ i, 𝒱.weight i * y i = ζ + n / z * (∑ i, 𝒱.weight i * Z i - z) := by
    simp [y, mul_add, mul_sub, sum_add_distrib, ← sum_mul, mul_left_comm _ (n / z), ← mul_sum]
  have liouville := calc exp (ζ + (l * M - n * (l / z)))
    _ < E.size F μ * exp (F.ghzRateOn k * M - n * (l / z)) := by grw [exp_add, above, rate]
    _ ≤ exp (∑ i, 𝒱.weight i * y i + l * (n / z * B + M)) :=
        spreads n x _ (size_spread_le keeps rate E mass_le small)
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ n / z by positivity)
  linear_combination exp_lt_exp.1 liouville + mean

variable (b a m) in

theorem exists_eventually_stageSize_le
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    (u : ValuedPoint O') [Nonempty (F.LocalFunctional u)] {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Stage → F.LocalFunctional u, ∀ᶠ S in lateStages,
      ∀ G'' : F.LocalFunctional u, stageSize S b a (m.mapAlgebraMap O') G'' ≤
        (profileRank G').rank b a (m.mapAlgebraMap O') + ε := by
  let size (S) (G' : F.LocalFunctional u) := stageSize S b a (m.mapAlgebraMap O') G'
  have bounded (S) : BddAbove (.range (size S)) :=
    ⟨_, Set.forall_mem_range.2 (stageSize_le_of_localFunctional extension)⟩
  choose G' (near : ∀ S, iSup (size S) - ε / 2 < size S (G' S)) using
    fun S => exists_lt_of_lt_ciSup (sub_lt_self (iSup (size S)) (half_pos hε))
  have close : ∀ᶠ S in lateStages,
      size S (G' S) ≤ (profileRank G').rank b a (m.mapAlgebraMap O') + ε / 2 :=
    tendsto_stageSize.eventually_le_const (lt_add_of_pos_right _ (half_pos hε))
  exact ⟨G', close.mono fun S _ G'' => by linarith [le_ciSup (bounded S) G'', near S]⟩

end Array

theorem RankFamily.frequently_weightedLoss_le {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ]
    [Fintype κ] [Nonempty ρ] {v : Matrix ρ κ (𝓞 K)} {P p} (hv : v.mulVec.Surjective)
    (hP : P.Nonempty) :
    ∃ᶠ i in smallScaleFilter K, weightedLoss P v p i ≤ ∑ j, log (mass (v j)) + 4 := by
  obtain ⟨F, _, _, hF : F.ObeysLiouville⟩ := exists_obeysLiouville K
  let w₀ : ValuedPoint K := ⟨1, Valuation.one_apply_le_one⟩
  have trivial (a : 𝓞 K) (ne : a ≠ 0) : w₀.val a = 1 := Valuation.one_apply_of_ne_zero (by simpa)
  obtain ⟨G₀, extension⟩ := F.exists_localFunctional_eq trivial hF
  let N := profileRank fun _ => G₀
  let H := ∑ j, log (mass (v j))
  suffices ∀ᶠ t in 𝓝[>] 0, ∃ L : RankFamily K,
      (L.rank, L.scale) = (N, t) ∧ weightedLoss P v p L ≤ H + 4 from
    frequently_comap.2 <| (frequently_curry_iff _).2 <| frequently_top.2 ⟨N, this.frequently⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <|
    eventually_exists_pow_lt_blockSize G₀ p hv fun j => le_exp_log (mass (v j))]
    with t (ht : 0 < t) blocks
  choose w hw using fun 𝔭 =>
    exists_valuedPoint_val_eq_exp_ord (K := K) (t := t) (AlgebraicClosure K) 𝔭 ht
  obtain ⟨W, total⟩ : ∃ W, ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = W := ⟨_, rfl⟩
  have pos : 0 < W := total ▸ sum_pos (fun 𝔭 _ => 𝔭.normalizedLogNorm_pos) hP
  let 𝒱 : WeightedValuedPoints K := .ofPrimes ht hw total pos
  have price : 0 < 𝒱.massCoeff := mul_pos (inv_pos.2 pos) ht
  have nonempty (𝔭) : Nonempty (F.LocalFunctional (w 𝔭)) := by
    simpa [WeightedValuedPoints.ofPrimes] using! exists_nonempty_localFunctional
      (.ofPrimes ht hw (sum_singleton _ 𝔭) 𝔭.normalizedLogNorm_pos) hF
  choose G largest using fun 𝔭 => exists_eventually_stageSize_le v 0 (t • p) extension (w 𝔭) price
  let M (𝔭) := profileRank (G 𝔭)
  let L : RankFamily K :=
    { scale := t
      rank := N
      rankAt := M
      hasOrderGE 𝔭 e a mem := hasOrderGE_profileRank _ t fun ne => by
        replace ne := ne_zero_of_map ne
        have order : e ≤ 𝔭.ord (a : K) := (𝔭.le_ord_iff_mem_pow ne).2 mem
        grw [hw 𝔭 a ne, ← order, Int.cast_natCast]
      rank_le 𝔭 b a m := le_of_tendsto_of_tendsto' tendsto_stageSize tendsto_stageSize fun S =>
        stageSize_le_of_localFunctional extension (G 𝔭 S) }
  let r := N.rank 0 (t • p) (v.mapAlgebraMap K)
  let Z (𝔭) := (M 𝔭).rank 0 (t • p) (v.mapAlgebraMap _)
  have product : r ≤ ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) + 𝒱.massCoeff * (H + 2 + 1) :=
    le_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) <| blocks.mono fun z ⟨hz, blocks⟩ =>
      (lt_sum_of_stageSize_le hF price hz blocks (largest ·.1)).le
  have terms : weightedLoss P v p L = ∑ 𝔭 : P, 𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t) := by
    simp [weightedLoss, GaussianRank.dilationSlope, ← sum_coe_sort P, ← sub_div, L, r, Z]
  have loss := calc 𝒱.massCoeff * weightedLoss P v p L
    _ = ∑ 𝔭 : P, W⁻¹ * t * (𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t)) := terms ▸ mul_sum ..
    _ = ∑ 𝔭 : P, W⁻¹ * 𝔭.1.normalizedLogNorm * (r - Z 𝔭) := sum_congr rfl fun _ _ => by field
    _ = ∑ i : 𝒱.ι, 𝒱.weight i * (r - Z i.1) := rfl
    _ = r + 𝒱.massCoeff - ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) := by
        simp [mul_sub, mul_add, sum_add_distrib, ← sum_mul]
    _ ≤ 𝒱.massCoeff * (H + 4) := by linear_combination product
  exact ⟨L, rfl, le_of_mul_le_mul_left loss price⟩

end Gaussian
