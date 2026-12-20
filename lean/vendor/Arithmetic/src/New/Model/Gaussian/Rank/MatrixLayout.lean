module

public import New.Model.Gaussian.Rank.Edge
public import New.Model.Gaussian.Profile.Frame
public import New.Model.Geodesic.ValuedPoints.BaseChange

@[expose] public section

open Filter Finset Tensor Matrix Real Discrete Discrete.PartitionProfile MulAction NumberField
open Fintype (card)
open scoped Classical NNReal

noncomputable section

namespace Gaussian

open Layout

variable {K O κ κ' ι ι' : Type} (S : Stage) (o : Plane)

abbrev Patterns : Type := Fin S.count → Pattern S.sites

local notation "ω[" w "]" => ofPattern _ w

@[simps! support] def fullEdgeLayout (a : ι → Label) : Layout (ι × Patterns S) :=
  .on (S.fullEdge o) fun p => .refineFibers Prod.fst fun i =>
    ⨅ (t) (_ : p ∈ S.edgeUntil t o) (l), ((a i).1 t).comap (ω[·.2 l])

section FullEdge

variable {S o} {a : ι → Label} {g : ι → LocalPerm} {p : Plane} {v w : ι × Patterns S}

theorem partitionAt_fullEdgeLayout :
    (fullEdgeLayout S o a).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧
      ∀ t, p ∈ S.edgeUntil t o → ∀ l, (a v.1).1 t ω[v.2 l] ω[w.2 l]) :=
  imp_congr_right fun _ => and_congr_right' (by simp only [Setoid.iInf_iff, Setoid.comap_rel])

theorem fullEdgeLayout_start : (fullEdgeLayout S o a).partitionAt o ≤ ⊥ := fun _ _ same =>
  have ⟨index, letter⟩ := partitionAt_fullEdgeLayout.1 same start_mem_edge
  Prod.ext index <| funext fun l => Function.LeftInverse.injective (pattern_updateFinset 0)
    (eq_of_forall _ (letter · start_mem_edge l))

theorem partitionAt_fullEdgeLayout_frames {a} :
    (fullEdgeLayout S o (frames g a)).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧ ∀ l n,
      p ∈ S.edgeUntil ((a v.1).1 n) o → (g v.1).1.symm ω[v.2 l] n = (g v.1).1.symm ω[w.2 l] n) := by
  rw [partitionAt_fullEdgeLayout]
  refine imp_congr_right fun _ => and_congr_right' ⟨fun h l n mem => ?_, fun h t mem l => ?_⟩
  · exact ofCoeffs_iff.1 (h _ mem l) n le_rfl
  · exact ofCoeffs_iff.2 fun n later => h l n (edge_mono (by gcongr) mem)

theorem eventually_edgeUntil_le (ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ n,
    S.ε + S.ε ^ 2 * ξ n ∈ Set.Icc 0 1 ∧ ∀ o, S.edgeUntil (ξ n) o ≤ S.fullEdge o := by
  filter_upwards [ξ.finite_range.eventually_all.2 fun t _ =>
    tendsto_ε.eventually (eventually_mem_Ioo t)] with S fits n
  have ⟨⟨_, early⟩, _⟩ := fits _ ⟨n, rfl⟩
  exact ⟨by grind, fun o => edge_mono early.le⟩

variable (g) in

theorem eventually_mean_le [Finite ι] {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) (a a') : ∀ᶠ S in lateStages, ∀ o,
      let L (a) := fullEdgeLayout S o (frames g a)
      (L a).mean (L a') θ θ' ≤ (L (θ • a + θ' • a')).partitionAt := by
  filter_upwards [eventually_all.2 fun i => eventually_edgeUntil_le (a i).1,
    eventually_all.2 fun i => eventually_edgeUntil_le (a' i).1]
    with S fits fits' o L p (i, x) (j, w) known
  have agree {Y : Type} (c : ι × Patterns S → Y) {q q'} (centre : θ • q + θ' • q' = p)
      (left : (L a).partitionAt q ≤ .ker c) (right : (L a').partitionAt q' ≤ .ker c) :
      c (i, x) = c (j, w) := mean_le centre left right known
  refine partitionAt_fullEdgeLayout_frames.2 fun hp : p ∈ S.fullEdge o => ?_
  have index (a) : (L a).partitionAt p ≤ .ker Prod.fst := fun _ _ same => (same hp).1
  obtain rfl : i = j := agree Prod.fst (Convex.combo_self add_eq p) (index a) (index a')
  refine ⟨rfl, fun l n (mem : p ∈ S.edgeUntil (θ * (a i).1 n + θ' * (a' i).1 n) o) => ?_⟩
  show (g i).1.symm ω[x l] n = (g i).1.symm ω[w l] n
  have affine (t t') : S.ε + S.ε ^ 2 * (θ * t + θ' * t') =
      θ * (S.ε + S.ε ^ 2 * t) + θ' * (S.ε + S.ε ^ 2 * t') := by linear_combination -S.ε * add_eq
  obtain ⟨q, hq, q', hq', centre⟩ : ∃ q ∈ S.edgeUntil ((a i).1 n) o,
      ∃ q' ∈ S.edgeUntil ((a' i).1 n) o, θ • q + θ' • q' = p :=
    exists_smul_add_smul_eq hθ hθ' add_eq (edge_mono (affine ..).le mem)
  let symbol (v : ι × Patterns S) := if v.1 = i then (g i).1.symm ω[v.2 l] n else 0
  have knows {a q} (hq : q ∈ S.edgeUntil ((a i).1 n) o) (inside : q ∈ S.fullEdge o) :
      (L a).partitionAt q ≤ .ker symbol := by
    rintro ⟨k, y⟩ ⟨k', z⟩ same
    obtain ⟨rfl : k = k', symbols⟩ := partitionAt_fullEdgeLayout_frames.1 same inside
    show symbol (k, y) = symbol (k, z)
    obtain rfl | other := eq_or_ne k i
    · simpa [symbol] using symbols l n hq
    · simp [symbol, other]
  simpa [symbol] using
    agree symbol centre (knows hq ((fits i n).2 o hq)) (knows hq' ((fits' i n).2 o hq'))

end FullEdge

abbrev row {A : Type} (s : κ × ι × A) : κ × A := (s.1, s.2.2)

abbrev arrayLayout (b : κ → Label) (a : ι → Label) (B := rowStart) (A := S.columnStart) :
    Layout (κ × ι × Patterns S) :=
  ((fullEdgeLayout S B b).comap row).commonRefinement ((fullEdgeLayout S A a).comap Prod.snd)

section Bare

variable [ValuedSeminormedRing K] (F : GeodesicFunctional K) {S} [Fintype κ] [Fintype ι]
  {b : κ → Label} {a : ι → Label} {g : LocalPerm}

theorem size_arrayLayout_smul (hg : g.1 ∈ localPermsOn S.sites) (μ : κ → ι → K) :
    ((arrayLayout S (g • b) (g • a)).size F fun (k, i, _) => μ k i) =
      (arrayLayout S b a).size F fun (k, i, _) => μ k i := by
  obtain ⟨e, eq⟩ := inv_mem hg
  have he (w) : g.1⁻¹ ω[w] = ω[e w] := by
    simp [← eq, ofPattern, extendPerm_apply, pattern_updateFinset,
      Function.updateFinset_updateFinset_of_subset]
  let back : Equiv.Perm (κ × ι × Patterns S) :=
    .prodCongr (.refl κ) (.prodCongr (.refl ι) (.piCongrRight fun _ => e))
  have moved (y : Label) (t v w) : (g • y).1 t ω[v] ω[w] ↔ y.1 t ω[e v] ω[e w] :=
    calc _ ↔ y.1 t (g.1⁻¹ ω[v]) (g.1⁻¹ ω[w]) := .rfl
      _ ↔ _ := by rw [he, he]
  have known (p s s') : (arrayLayout S b a).partitionAt p (back s) (back s') ↔
      (arrayLayout S (g • b) (g • a)).partitionAt p s s' :=
    and_congr (by simp [partitionAt_fullEdgeLayout, back, ← moved])
      (by simp [partitionAt_fullEdgeLayout, back, ← moved])
  exact .symm (size_eq_of_injective _ back.injective (by simp) (fun _ => rfl)
    fun p s s' _ _ => known p s s')

variable (S) in

abbrev entrySize (y x : PartitionProfile) : ℝ :=
  (arrayLayout S (fun _ : Unit => (y, 0)) fun _ : Unit => (x, 0)).size F 1

variable (K g) in

theorem eventually_entrySize_eq (η ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ F : GeodesicFunctional K,
    entrySize S F (g • ofCoeffs η) (g • ofCoeffs ξ) =
      exp (S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1) := by
  filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn,
    eventually_edgeUntil_le η, eventually_edgeUntil_le ξ] with S hg rows columns F
  have agree (v w : Pattern S.sites) (n) :
      ω[v] n = ω[w] n ↔ ∀ site : n ∈ S.sites, v ⟨n, site⟩ = w ⟨n, site⟩ := by
    simp +contextual [ofPattern, Function.updateFinset, dite_eq_iff']
  have sees {ζ o q v w} (inside : ∀ n o, S.edgeUntil (ζ n) o ≤ S.fullEdge o) :
      (fullEdgeLayout S o fun _ => (ofCoeffs ζ, 0)).partitionAt q ((), v) ((), w) ↔
        ∀ l (n : S.sites), q ∈ S.edgeUntil (ζ n) o → v l n = w l n := by
    calc _ ↔ (q ∈ S.fullEdge o → () = () ∧
            ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n) :=
          partitionAt_fullEdgeLayout_frames (g := 1) (a := fun _ => (ζ, 0))
      _ ↔ ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n :=
          ⟨fun h l n hq => (h (inside n o hq)).2 l n hq, fun h _ => ⟨rfl, h⟩⟩
      _ ↔ _ := by simp only [agree, Subtype.forall, forall_comm (α := q ∈ _)]
  let L (i : Fin S.count × S.sites) :=
    discreteOn (S.edgesUntil (η i.2) (ξ i.2)) (Discrete.Symbol i.2)
  let symbols : Unit × Unit × Patterns S ≃ ∀ i : Fin S.count × S.sites, Discrete.Symbol i.2 :=
    { toFun s i := s.2.2 i.1 i.2
      invFun v := ((), (), fun l n => v (l, n)) }
  have known (q s t) :
      (arrayLayout S (fun _ => (ofCoeffs η, 0)) fun _ => (ofCoeffs ξ, 0)).partitionAt q s t ↔
        ∀ i, (L i).partitionAt q (symbols s i) (symbols t i) := by
    obtain ⟨⟨_, _, v⟩, _, _, w⟩ := s, t
    calc _ ↔ _ := and_congr (sees fun n => (rows n).2) (sees fun n => (columns n).2)
      _ ↔ ∀ l (n : S.sites), q ∈ S.edgesUntil (η n) (ξ n) → v l n = w l n := by
          simp [or_imp, forall_and]
      _ ↔ _ := by simp [L, symbols]
  calc _ = entrySize S F (ofCoeffs η) (ofCoeffs ξ) := size_arrayLayout_smul F hg 1
    _ = ∏ i, (L i).size F 1 := by simpa using! size_eq_prod F L 1 symbols known
    _ = (∏ n : S.sites, exp (F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1.1)) ^ S.count := by
        simp [L, size_discreteOn, Fintype.prod_prod_type]
    _ = _ := by rw [← sum_coe_sort S.sites, exp_nat_mul, exp_sum]

end Bare

variable [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O] (F : GeodesicFunctional (𝓞 K))

def logWeight (x : Label) : ℝ := x.2 - log (entrySize S F x.1 x.1) / 2

theorem eventually_logWeight_smul_add_smul [F.IsHomogeneous] {θ θ' : ℝ} (add_eq : θ + θ' = 1)
    (g a a') : ∀ᶠ S in lateStages, logWeight S F (frame g (θ • a + θ' • a')) =
      logWeight S F (frame g a) * θ + logWeight S F (frame g a') * θ' := by
  let V (S : Stage) (t) := F.dist S.columnStart rowStart +
    (S.ε + S.ε ^ 2 * t) * F.gromovProduct 0 S.columnStart rowStart
  have formula (a) : ∀ᶠ S in lateStages, logWeight S F (frame g a) =
      a.2 - S.count * (∑ n ∈ S.sites, V S (a.1 n) * log n.1) / 2 := by
    filter_upwards [eventually_entrySize_eq (𝓞 K) g a.1 a.1, eventually_edgeUntil_le a.1]
      with S entry fits
    simp only [logWeight, frame, entry F, log_exp, F.ghzRateOn_edge_sup_edge_self (fits _).1, V]
  filter_upwards [formula a, formula a', formula (θ • a + θ' • a')] with S left right mean
  obtain rfl := eq_sub_of_add_eq add_eq
  rw [left, right, mean]
  simp [V, add_mul, mul_add, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

variable (σ : ValuedPoint O) (b : κ → Label) (a : ι → Label) (m : Matrix κ ι O)

structure _root_.Tensor.GeodesicFunctional.LocalFunctional extends Functional σ.Ω Plane where
  comap_ghz {n} (y : Fin (n + 1) → Plane) : toFunctional.comap y (.ghz Bool) = F.comap y (.ghz Bool)
  le (T : TensorClass (𝓞 K) Plane) : toFunctional (T.map (algebraMap (𝓞 K) σ.Ω)) ≤ F T

variable {F σ} in

def _root_.Tensor.GeodesicFunctional.LocalFunctional.functional (G : F.LocalFunctional σ) :
    GeodesicFunctional σ.Ω :=
  { G, F with dist_eq_norm_sub p q := (congrArg _ (G.comap_ghz _)).trans (F.dist_eq_norm_sub p q) }

variable {F σ} in

theorem _root_.Tensor.GeodesicFunctional.LocalFunctional.ghzRateOn_eq (G : F.LocalFunctional σ) :
    G.functional.ghzRateOn = F.ghzRateOn :=
  funext fun _ => iSup_congr fun _ => congrArg _ (G.comap_ghz _)

variable {σ} in

theorem size_realPower_smul {Θ : Type} [Fintype Θ] (L : Layout Θ) (G w) (μ : Θ → σ.Ω) :
    L.size G (σ.realPower w • μ) = exp w * L.size G μ := by
  have le (w μ) : L.size G (σ.realPower w • μ) ≤ exp w * L.size G μ := by
    grw [size_smul_le, σ.abv_realPower]
  refine (le w μ).antisymm ?_
  simpa [smul_smul, ← AddChar.map_add_eq_mul, exp_neg, le_inv_mul_iff₀ (exp_pos w)] using
    le (-w) (σ.realPower w • μ)

def arrayCoeff (s : κ × ι × Patterns S) : σ.Ω :=
  σ.realPower (logWeight S F (b s.1) + logWeight S F (a s.2.1)) * algebraMap O _ (m s.1 s.2.1)

def _root_.Matrix.RespectsLabelsAt (a : ι → Label) (b : κ → Label) : Prop :=
  ∀ k i, m k i ≠ 0 → (a i).1 = (b k).1 ∧ σ.val (m k i) * exp (a i).2 ≤ exp (b k).2

variable {F σ} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] (G : F.LocalFunctional σ)

def stageSize : ℝ := (arrayLayout S b a).size G.functional (arrayCoeff S F σ b a m)

variable {S b a}

@[bound] theorem stageSize_nonneg : 0 ≤ stageSize S b a m G := size_nonneg ..

theorem stageSize_smul {g : LocalPerm} (hg : g.1 ∈ localPermsOn S.sites) :
    stageSize S (g • b) (g • a) m G = stageSize S b a m G := by
  have weight (x) : logWeight S F (g • x) = logWeight S F x :=
    congrArg (_ - log · / 2) (size_arrayLayout_smul F hg 1)
  have same : arrayCoeff S F σ (g • b) (g • a) m = arrayCoeff S F σ b a m := by
    simp [funext_iff, arrayCoeff, weight]
  rw [stageSize, same]
  exact size_arrayLayout_smul _ hg (arrayCoeff S F σ b a m ⟨·, ·, 0⟩)

theorem size_arrayLayout_mul_le {B A b'} {p : Matrix κ' κ O} (hp : pᵀ.RespectsLabelsAt σ b' b) :
    (arrayLayout S b' a B A).size G.functional (arrayCoeff S F σ b' a (p * m)) ≤
      (arrayLayout S b a B A).size G.functional (arrayCoeff S F σ b a m) *
        exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) := by
  set old := arrayLayout S b a B A
  set new := arrayLayout S b' a B A
  set μ := arrayCoeff S F σ b a m
  set μ' := arrayCoeff S F σ b' a (p * m)
  let X := discreteOn (S.fullEdge B) (κ × κ')
  let p' : κ × κ' → σ.Ω := fun (j, j') =>
    σ.realPower (logWeight S F (b' j') - logWeight S F (b j)) * algebraMap O _ (p j' j)
  have respects {j j'} (ne : p' (j, j') ≠ 0) := hp j j' (ne_zero_of_map (right_ne_zero_of_mul ne))
  have integral : ∀ e, abv σ.Ω (p' e) ≤ 1 := fun (j, j') => by
    by_cases zero : p' (j, j') = 0
    · simp [zero]
    obtain ⟨profile, shift⟩ := respects zero
    exact_mod_cast calc (abv σ.Ω (p' (j, j')) : ℝ)
      _ = σ.val (p j' j) * exp (b' j').2 / exp (b j).2 := by
          simp [p', logWeight, profile, exp_sub, field]
      _ ≤ 1 := (div_le_one (exp_pos _)).2 shift
  have contracted (j' s) : μ' (j', s) = ∑ j, μ (j, s) * p' (j, j') := by
    let w := logWeight S F
    calc _ = ∑ j, σ.realPower (w (b' j') + w (a s.1)) * algebraMap O _ (p j' j * m j s.1) := by
          simp [μ', arrayCoeff, Matrix.mul_apply, mul_sum, w]
      _ = ∑ j, σ.realPower ((w (b j) + w (a s.1)) + (w (b' j') - w (b j))) *
            algebraMap O _ (m j s.1 * p j' j) := by grind
      _ = _ := by
          simp only [μ, p', w, arrayCoeff, AddChar.map_add_eq_mul, map_mul, mul_mul_mul_comm]
  let ν : _ × κ × κ' → σ.Ω := fun (s, e) => if s.1 = e.1 then μ s * p' e else 0
  let forget : (κ × _) × κ × κ' → κ' × ι × Patterns S := fun (s, e) => (e.2, s.2)
  have sum : ∀ s, μ' s = ∑ x with forget x = s, ν x := fun (j', s) =>
    calc μ' (j', s) = ∑ j, ν ((j, s), (j, j')) := by simp [ν, contracted]
      _ = ∑ j, ∑ i, ν ((j, s), (i, j')) := by simp [ν]
      _ = _ := by
          simp [forget, sum_filter, Fintype.sum_prod_type (α₁ := κ),
            Fintype.sum_prod_type (α₂ := κ × κ'), ite_and]
  have finer (z) : ∀ x ∈ ν.support, ∀ y ∈ ν.support, (old.prod X).partitionAt z x y →
      new.partitionAt z (forget x) (forget y) := by
    rintro ⟨s, e⟩ ne ⟨s', e'⟩ - ⟨⟨rows, columns⟩, entry : z ∈ S.fullEdge B → e = e'⟩
    obtain ⟨same : s.1 = e.1, ne : μ s * p' e ≠ 0⟩ := ite_ne_right_iff.1 ne
    have profile : (b' e.2).1 = (b s.1).1 := same ▸ (respects (right_ne_zero_of_mul ne)).1
    refine ⟨partitionAt_fullEdgeLayout.2 fun hz => ⟨?index, ?patterns⟩, columns⟩
    case index => exact congrArg Prod.snd (entry hz)
    case patterns =>
      rw [profile]
      exact (partitionAt_fullEdgeLayout.1 rows hz).2
  have compare : (old.prod X).partitionAt B ≤ .ker fun (s, e) => s.1 = e.1 := by
    rintro ⟨s, e⟩ ⟨s', e'⟩ ⟨⟨rows, -⟩, entry⟩
    obtain ⟨same, rfl⟩ : s.1 = s'.1 ∧ e = e' := ⟨(rows start_mem_edge).1, entry start_mem_edge⟩
    exact congr($same = e.1)
  have small : X.size G.functional p' ≤ exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) :=
    G.ghzRateOn_eq ▸ size_le_exp _ X integral
  calc new.size G.functional μ'
    _ ≤ (old.prod X).size G.functional ν :=
        size_le_of_isSimulatedBy _ (.of_sum_fiber forget sum finer)
    _ ≤ (old.prod X).size G.functional (μ ⊠ p') := size_ite_le_of_le_ker _ compare
    _ = old.size G.functional μ * X.size G.functional p' := size_prod ..
    _ ≤ _ := mul_le_mul_of_nonneg_left small (size_nonneg ..)

theorem stageSize_mul_mul_le {b' a'} {p : Matrix κ' κ O} {q : Matrix ι ι' O}
    (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    stageSize S b' a' (p * m * q) G ≤ stageSize S b a m G *
      exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) *
      exp (F.ghzRateOn (S.fullEdge rowStart) * log (card (κ × κ'))) := by
  have transpose {ι : Type} [Fintype ι] (a : ι → Label) (m) : stageSize S b a m G =
      (arrayLayout S a b S.columnStart rowStart).size G.functional (arrayCoeff S F σ a b mᵀ) :=
    size_eq_of_injective _ (f := fun (i, k, x) => (k, i, x)) (fun _ => by grind)
      (fun (k, i, x) _ => ⟨(i, k, x), rfl⟩) (by simp [arrayCoeff, add_comm])
      fun _ _ _ _ _ => and_comm
  have columns : stageSize S b a' (m * q) G ≤
      stageSize S b a m G * exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) := by
    rw [transpose, transpose, transpose_mul]
    exact size_arrayLayout_mul_le _ G (p := qᵀ) hq
  grw [Matrix.mul_assoc, ← columns]
  exact size_arrayLayout_mul_le _ G hp

section Blocks

omit [Fintype κ] [Fintype ι]
variable {A : Type} {n : ℕ} (x : Fin n → κ × ι × A)

abbrev blockType : Set (Fin n → κ × A) × Set (Fin n → ι × A) :=
  (rearrangements (row ∘ x), rearrangements (Prod.snd ∘ x))

theorem blockType_smul (τ : Equiv.Perm (Fin n)) (x : Fin n → κ × ι × A) :
    blockType (τ • x) = blockType x :=
  Prod.ext (orbit_smul τ (row ∘ x)) (orbit_smul τ (Prod.snd ∘ x))

def Block : SubMulAction (Equiv.Perm (Fin n)) (Fin n → κ × ι × A) where
  carrier := {y | blockType y = blockType x}
  smul_mem' _ _ same := (blockType_smul ..).trans same

instance [Fintype A] : Fintype (Block x) := Subtype.fintype _

def blockCoeff (m : Matrix κ ι O) (y : Block x) : O := ∏ l, m (y.1 l).1 (y.1 l).2.1

variable {x}

def Block.row : Block x →[Equiv.Perm (Fin n)] rearrangements (row ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.fst y.2)⟩, fun _ _ => rfl⟩

def Block.column : Block x →[Equiv.Perm (Fin n)] rearrangements (Prod.snd ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.snd y.2)⟩, fun _ _ => rfl⟩

variable (b a) (x : Fin n → κ × ι × Patterns S)

abbrev blockLayout : Layout (Block x) := ((arrayLayout S b a).pow n).comap (·.1)

variable (F) in

abbrev blockWeight : ℝ := exp (∑ l, (logWeight S F (b (x l).1) + logWeight S F (a (x l).2.1)))

abbrev blockSize : ℝ :=
  blockWeight F b a x * (blockLayout b a x).size G.functional (algebraMap O σ.Ω ∘ blockCoeff x m)

variable {b a x}

theorem blockLayout_row : (blockLayout b a x).partitionAt rowStart ≤ .ker Block.row :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).1)

theorem blockLayout_column :
    (blockLayout b a x).partitionAt S.columnStart ≤ .ker Block.column :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).2)

end Blocks

variable {n : ℕ} (x : Fin n → κ × ι × Patterns S)

theorem blockSize_eq : blockSize b a m G x = ((arrayLayout S b a).pow n).size G.functional fun y =>
    if blockType y = blockType x then ∏ l, arrayCoeff S F σ b a m (y l) else 0 := by
  let w := logWeight S F
  have rows (y : Block x) : ∑ l, w (b (y.1 l).1) = ∑ l, w (b (x l).1) :=
    rearrangements.sum_comp (Block.row y) (w <| b ·.1)
  have columns (y : Block x) : ∑ l, w (a (y.1 l).2.1) = ∑ l, w (a (x l).2.1) :=
    rearrangements.sum_comp (Block.column y) (w <| a ·.1)
  have power (f : Fin n → ℝ) : ∏ l, σ.realPower (f l) = σ.realPower (∑ l, f l) :=
    (map_prod σ.realPower.toMonoidHom ..).symm
  rw [blockSize, ← size_realPower_smul]
  refine .symm (size_eq_of_injective _ Subtype.val_injective ?support ?coeff (by simp))
  case support => exact fun y ne => ⟨⟨y, (ite_ne_right_iff.1 ne).1⟩, rfl⟩
  case coeff =>
    intro y
    simp [show blockType y.1 = blockType x from y.2, arrayCoeff, blockCoeff, prod_mul_distrib,
      power, sum_add_distrib, w, rows y, columns y]

theorem blockSize_le_pow : blockSize b a m G x ≤ stageSize S b a m G ^ n := by
  simp only [blockSize_eq, Prod.ext_iff, ite_and]
  grw [size_ite_le_of_le_ker _ ?rows, size_ite_le_of_le_ker _ ?columns, size_pow, stageSize]
  case rows =>
    exact fun _ _ same => congr(rearrangements (fun l => $(fullEdgeLayout_start (same l).1)) = _)
  case columns =>
    exact fun _ _ same => congr(rearrangements (fun l => $(fullEdgeLayout_start (same l).2)) = _)

theorem stageSize_le_of_blockSize_le {z : ℝ} (hz : 0 ≤ z)
    (le : ∀ n (x : Fin n → κ × ι × Patterns S), blockSize b a m G x ≤ z ^ n) :
    stageSize S b a m G ≤ z :=
  size_le_of_types _ blockType blockType_smul hz (by simpa only [blockSize_eq] using le)

attribute [irreducible] stageSize

end Gaussian
