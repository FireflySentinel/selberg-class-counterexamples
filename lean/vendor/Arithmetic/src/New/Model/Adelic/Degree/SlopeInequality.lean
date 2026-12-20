module

public import New.Model.Adelic.Defs

@[expose] public section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice Filter
  Topology Discrete
open Tensor (mass mass_nonneg)
open scoped House

noncomputable section

namespace AdelicModel

variable {K : Type} [Field K] [NumberField K] (𝒜 : AdelicModel K) {ι κ : Type} [Fintype ι]
  [Fintype κ] {s : Finset (HeightOneSpectrum (𝓞 K))}

theorem truncatedIndex_le (A : 𝒜.Definable) (p : Matrix κ A.ι (𝓞 K)) (𝔮 n) :
    (𝒜.lattices 𝔮).truncatedIndex p A.sub n ≤
      (𝒜.η A + p.hadamardSize - 𝒜.η (A.infKer p)) / 𝔮.normalizedLogNorm := by
  rw [le_div_iff₀' 𝔮.normalizedLogNorm_pos, le_sub_iff_add_le']
  simpa [GlobalLattices.index] using 𝒜.η_infKer_add_le A p {𝔮} n

structure Presentation (S : 𝒜.M.Sub ι) where
  A : 𝒜.Definable
  p : Matrix ι A.ι (𝓞 K)
  q : ℕ+
  map_eq : A.sub.map (p.mapAlgebraMap K) = S

namespace Presentation

variable {𝒜} {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub κ} (P : 𝒜.Presentation S) (t : Matrix κ ι (𝓞 K))
  (Q : 𝒜.Presentation U)

abbrev kernel : 𝒜.Definable := P.A.infKer P.p

def index : ℝ := ∑' 𝔮, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub

def deg : ℝ := 𝒜.η P.kernel + P.index - 𝒜.η P.A - Real.log P.q * dim S

theorem hasFiniteIndex (𝔮) : (𝒜.lattices 𝔮).HasFiniteIndex P.p P.A.sub :=
  ⟨_, Set.forall_mem_range.2 (𝒜.truncatedIndex_le P.A P.p 𝔮)⟩

theorem mul_index_nonneg (𝔮) : 0 ≤ 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub :=
  mul_nonneg 𝔮.normalizedLogNorm_pos.le
    (Real.iSup_nonneg ((𝒜.lattices 𝔮).truncatedIndex_nonneg _ _))

theorem sum_mul_index_le (s : Finset _) :
    ∑ 𝔮 ∈ s, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub ≤
      𝒜.η P.A + P.p.hadamardSize - 𝒜.η P.kernel :=
  le_of_tendsto' (tendsto_finsetSum s fun 𝔮 _ => (tendsto_atTop_ciSup
    ((𝒜.lattices 𝔮).truncatedIndex_mono ..) (P.hasFiniteIndex 𝔮)).const_mul _) fun n =>
      le_sub_iff_add_le'.2 (𝒜.η_infKer_add_le _ P.p s n)

theorem hasSum_index :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub) P.index :=
  (summable_of_sum_le P.mul_index_nonneg P.sum_mul_index_le).hasSum

open Classical in

theorem hasSum_pair_indicator_add_index (x : _ → 𝒜.M.Filtration) :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm *
      ((𝒜.lattices 𝔮).pairing.pair (.indicator (P.A.sub.map (P.p.mapAlgebraMap K)))
        (Filtration.pow (s.piecewise x 0 𝔮) ι) + (𝒜.lattices 𝔮).index P.p P.A.sub))
      (𝒜.lattices.pair s (.indicator S) x + P.index) := by
  have same : 𝒜.lattices.pair s (.indicator S) x =
      𝒜.lattices.pair s (.indicator S) (s.piecewise x 0) :=
    Finset.sum_congr rfl fun 𝔮 mem => by simp [mem]
  simp only [mul_add, map_eq, same]
  refine (hasSum_sum_of_ne_finset_zero fun 𝔮 notMem => ?_).add P.hasSum_index
  simp [notMem, Filtration.pi_zero, CatZeroCone.BusemannPairing.zero_right]

theorem deg_le : P.deg ≤ P.p.hadamardSize - Real.log P.q * dim S := by
  have index_le := hasSum_le_of_sum_le P.hasSum_index P.sum_mul_index_le
  unfold deg
  linarith

theorem deg_eq_zero (eq : S = ⊥) : P.deg = 0 := by
  have image : P.A.sub.map (P.p.mapAlgebraMap K) = ⊥ := P.map_eq.trans eq
  have kernel_eq : P.A.sub.infKer (P.p.mapAlgebraMap K) = P.A.sub :=
    Sub.infComap_eq_left (Sub.map_le_iff_mem_hom.1 image.le)
  have truncated (𝔮 n) : (𝒜.lattices 𝔮).truncatedIndex P.p P.A.sub n = 0 := by
    refine le_antisymm ?_ (IntegralStructure.truncatedIndex_nonneg ..)
    rw [IntegralStructure.truncatedIndex, image, IntegralStructure.lattice_bot]
    exact sub_nonpos.2 (val_mono (Sub.right_le_mapSup ..))
  have index_eq : P.index = 0 := by simp [index, IntegralStructure.index, truncated]
  simp [deg, kernel, GaussianModel.Definable.infKer, kernel_eq, index_eq, eq, dim_bot]

abbrev mapSup : 𝒜.Presentation (S.mapSup (t.mapAlgebraMap K) U) where
  A := P.A.directSum Q.A
  p := (t * P.p).fromCols Q.p
  q := Q.q
  map_eq := by simp [fromCols_map, Sub.map_directSum_mul_fromCols, map_eq]

abbrev infComap : 𝒜.Presentation (S.infComap (t.mapAlgebraMap K) U) where
  A := (P.mapSup t Q).kernel
  p := P.p.fromCols 0
  q := P.q
  map_eq := by simp [kernel, fromCols_map, Sub.map_infKer_directSum, map_eq]

theorem kernel_infComap : (P.infComap t Q).kernel = P.kernel.directSum Q.kernel := by
  refine GaussianModel.Definable.mk_congr (Sub.ext fun x => ?_)
  by_cases zero : (P.p.mapAlgebraMap K).onTuples (x ∘ .inl) = 0 <;>
    simp [fromCols_map, onTuples_fromCols, onTuples_mul, zero, and_assoc]

variable {t} in

theorem deg_add_deg_le {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, t ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI j {ι} [Fintype ι] {S : 𝒜.M.Sub ι} (y) (R : 𝒜.Presentation S) :=
      R.deg + 𝒜.lattices.pair s (.indicator S) y
    j x P + j z Q ≤ j x (P.infComap t Q) + j z (P.mapSup t Q) +
      (Real.log Q.q - Real.log P.q) * (dim (S.mapSup (t.mapAlgebraMap K) U) - dim U) := by
  classical
  set Z := P.infComap t Q
  set V := P.mapSup t Q
  have everywhere (𝔮) : t ∈ (𝒜.lattices 𝔮).reesHom S (s.piecewise x 0 𝔮) (s.piecewise z 0 𝔮) := by
    by_cases mem : 𝔮 ∈ s <;> simp [mem, maps, (𝒜.lattices 𝔮).mem_reesHom_self]
  let i {ι} [Fintype ι] {S : 𝒜.M.Sub ι} (y) (R : 𝒜.Presentation S) :=
    𝒜.lattices.pair s (.indicator S) y + R.index
  have indices : i x P + i z Q ≤ i x Z + i z V := by
    refine hasSum_le (fun 𝔮 => ?_)
      ((P.hasSum_pair_indicator_add_index x).add (Q.hasSum_pair_indicator_add_index z))
      ((Z.hasSum_pair_indicator_add_index x).add (V.hasSum_pair_indicator_add_index z))
    rw [← mul_add, ← mul_add, mul_le_mul_iff_right₀ 𝔮.normalizedLogNorm_pos]
    exact (𝒜.lattices 𝔮).pair_indicator_add_index_le (by simp only [map_eq, everywhere])
      (P.hasFiniteIndex 𝔮) (Q.hasFiniteIndex 𝔮) (Z.hasFiniteIndex 𝔮) (V.hasFiniteIndex 𝔮)
  have source : 𝒜.η V.A = 𝒜.η P.A + 𝒜.η Q.A := 𝒜.η_add P.A Q.A
  have target : 𝒜.η Z.kernel = 𝒜.η P.kernel + 𝒜.η Q.kernel := by rw [kernel_infComap, 𝒜.η_add]
  simp only [deg, source, target, i] at indices ⊢
  linear_combination indices + Real.log P.q * val_mapSup_add_val_infComap S (t.mapAlgebraMap K) U

theorem deg_add_deg_le_smul {m : ℕ+} (hq : Q.q = P.q * m) :
    P.deg + Q.deg ≤ (P.infComap ((m : 𝓞 K) • t) Q).deg + (P.mapSup ((m : 𝓞 K) • t) Q).deg := by
  let e := divisor (m : 𝓞 K)
  have orders : ∑ 𝔭 ∈ e.support, 𝔭.normalizedLogNorm * e 𝔭 = Real.log Q.q - Real.log P.q := by
    simp [e, ← normalizedLogAbsNorm_eq_sum_of_subset, hq, Real.log_mul]
  have divisible (𝔭) (_ : 𝔭 ∈ e.support) :
      (m : 𝓞 K) • t ∈ (𝒜.lattices 𝔭).reesHom S 0 (.shift 0 (-e 𝔭)) := by
    simpa using (𝒜.lattices 𝔭).pow_smul_mem_reesHom (𝒜.lattices 𝔭).mem_reesHom_self m 1
  have unchanged {ι} [Fintype ι] (Y : 𝒜.M.Sub ι) :
      𝒜.lattices.pair e.support (.indicator Y) (fun _ => 0) = 0 := by
    simp [GlobalLattices.pair, Filtration.pi_zero,
      CatZeroCone.BusemannPairing.zero_right]
  have law := P.deg_add_deg_le Q divisible
  simp only [GlobalLattices.pair_indicator_shift_neg, orders, unchanged] at law
  linarith

def FitsIn (l : ι → ℝ) : Prop := ∀ j, mass (P.p j) ≤ P.q * (l j).exp

variable {P} {l : ι → ℝ}

theorem FitsIn.exists_expand (fits : P.FitsIn l) (k : ℕ+) :
    ∃ Q : 𝒜.Presentation S, Q.FitsIn l ∧ Q.q = P.q * k ∧ P.deg ≤ Q.deg := by
  classical
  let O : 𝒜.Presentation (⊥ : 𝒜.M.Sub ι) := ⟨.zero, 0, P.q * k, Sub.map_bot _⟩
  let t := (k : 𝓞 K) • (1 : Matrix ι ι (𝓞 K))
  let V := P.mapSup t O
  have law : P.deg + O.deg ≤ (P.infComap t O).deg + V.deg := P.deg_add_deg_le_smul 1 O rfl
  have zero : S.infComap (t.mapAlgebraMap K) ⊥ = ⊥ := by
    simp [t, Matrix.map_smul', Sub.infComap_smul_of_isUnit]
  have same : S.mapSup (t.mapAlgebraMap K) ⊥ = S := by
    simp [t, Matrix.map_smul', Sub.mapSup_smul_of_isUnit]
  rw [O.deg_eq_zero rfl, deg_eq_zero _ zero, add_zero, zero_add] at law
  have rows (j) : mass (V.p j) ≤ V.q * (l j).exp := calc
    mass (V.p j) = k * mass (P.p j) := by simp [V, O, t]
    _ ≤ k * (P.q * (l j).exp) := by grw [fits j]
    _ = V.q * (l j).exp := by simp [V, O, field]
  exact ⟨{ V with map_eq := V.map_eq.trans same }, rows, rfl,
    by simpa only [deg, index, same] using law⟩

variable (𝒜) in

abbrev self [DecidableEq ι] (hS : IsDefinableFrom 𝒜.steps S) (q : ℕ+) : 𝒜.Presentation S :=
  ⟨⟨S, hS⟩, 1, q, by simp⟩

open Classical in

theorem FitsIn.deg_le (fits : P.FitsIn l) :
    P.deg ≤ ∑ j, (Real.log 2 + Real.log (2 + (l j).exp)) - (self (ι := ι) 𝒜 .top 1).deg := by
  set T : 𝒜.Presentation (⊤ : 𝒜.M.Sub ι) := self 𝒜 .top 1
  let t := (P.q : 𝓞 K) • (1 : Matrix ι ι (𝓞 K))
  let Z := T.infComap t P
  let V := T.mapSup t P
  have law : T.deg + P.deg ≤ Z.deg + V.deg := T.deg_add_deg_le_smul 1 P (one_mul _).symm
  have whole : Sub.mapSup ⊤ (t.mapAlgebraMap K) S = ⊤ := by
    simp [t, Matrix.map_smul', Sub.mapSup_smul_of_isUnit]
  have rows (j) : mass (V.p j) = P.q + mass (P.p j) := by simp [V, T, t]
  have meet : Z.deg ≤ ∑ _ : ι, Real.log 2 := by
    simpa [Z, T, hadamardSize, one_add_one_eq_two] using Z.deg_le
  have join := calc V.deg
    _ ≤ ∑ j, (Real.log (P.q + mass (P.p j) + 1) - Real.log P.q) := by
        simpa [hadamardSize, rows, whole, mul_comm] using V.deg_le
    _ ≤ ∑ j, Real.log (2 + (l j).exp) := Finset.sum_le_sum fun j _ => by
        have one_le : (1 : ℝ) ≤ P.q := Nat.one_le_cast.2 P.q.pos
        have nonneg : 0 ≤ mass (P.p j) := mass_nonneg
        rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith [fits j])
  rw [Finset.sum_add_distrib]
  linarith

end Presentation

open Presentation

variable {l : ι → ℝ} {S : 𝒜.M.Sub ι}

variable (l S) in

def boxDeg : ℝ := ⨆ P : {P : 𝒜.Presentation S // P.FitsIn l}, P.1.deg

variable {𝒜}

theorem Presentation.FitsIn.le_boxDeg {P : 𝒜.Presentation S} (fits : P.FitsIn l) :
    P.deg ≤ 𝒜.boxDeg l S :=
  le_ciSup (f := fun P : {P // FitsIn P l} => P.1.deg) ⟨_, Set.forall_mem_range.2 (·.2.deg_le)⟩
    ⟨P, fits⟩

theorem nonempty_fitsIn (hS : IsDefinableFrom 𝒜.steps S) (l : ι → ℝ) :
    Nonempty {P : 𝒜.Presentation S // P.FitsIn l} := by
  classical
  obtain ⟨q, large⟩ := Finite.exists_le fun j => ⌈(l j).exp⁻¹⌉₊
  refine ⟨self 𝒜 hS q.succPNat, fun j => ?_⟩
  rw [mass_one, ← inv_le_iff_one_le_mul₀ (l j).exp_pos]
  exact Nat.ceil_le.1 ((large j).trans q.le_succ)

theorem boxDeg_const (hS : IsDefinableFrom 𝒜.steps S) (c : ℝ) :
    𝒜.boxDeg (fun _ => c) S = 𝒜.boxDeg 0 S + c * dim S := by
  suffices le : ∀ a c, 𝒜.boxDeg (fun _ => a + c) S ≤ 𝒜.boxDeg (fun _ => a) S + c * dim S from
    le_antisymm (by simpa using! le 0 c) (by simpa using! le c (-c))
  intro a c
  have nonempty := nonempty_fitsIn hS fun _ => a + c
  refine ciSup_le fun ⟨P, fits⟩ => ?_
  let m (k : ℕ+) : ℕ+ := ⟨⌈c.exp * k⌉₊, by positivity⟩
  have ratio : Tendsto (fun k => Real.log (m k / k)) atTop (𝓝 c) := by
    simpa using! ((tendsto_nat_ceil_mul_div_atTop c.exp_pos.le).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)).log c.exp_ne_zero
  refine ge_of_tendsto' ((ratio.mul_const _).const_add _) fun k => ?_
  obtain ⟨Q, fits, hq, le⟩ := fits.exists_expand k
  let R : 𝒜.Presentation S := { Q with q := P.q * m k }
  have smaller : R.FitsIn fun _ => a := fun j => calc mass (Q.p j)
    _ ≤ P.q * (c.exp * k) * a.exp := (fits j).trans_eq (by simp [hq, Real.exp_add, field])
    _ ≤ ↑(P.q * m k) * a.exp := by
        push_cast
        gcongr
        exact Nat.le_ceil _
  have scaled : Q.deg = R.deg + Real.log (m k / k) * dim S := by
    simp [deg, R, hq, index, Real.log_mul, Real.log_div]
    ring
  linarith [smaller.le_boxDeg]

variable (𝒜)

@[simp] theorem boxDeg_bot : 𝒜.boxDeg l ⊥ = 0 := by simp [boxDeg, deg_eq_zero]

theorem bddAbove_boxDeg : BddAbove (Set.range (𝒜.boxDeg l)) :=
  ⟨max _ 0, Set.forall_mem_range.2 fun _ =>
    Real.iSup_le (le_max_of_le_left ·.2.deg_le) (le_max_right ..)⟩

theorem boxDeg_action (g : LocalPerm) : 𝒜.boxDeg l (g • S) = 𝒜.boxDeg l S := by
  let D (S) := Set.range fun P : {P : 𝒜.Presentation S // P.FitsIn l} => P.1.deg
  have subset (g : LocalPerm) (S) : D S ⊆ D (g • S) := by
    rintro _ ⟨⟨P, fits⟩, rfl⟩
    let σ := 𝒜.action (.ofLocalPerm g)
    let Q : 𝒜.Presentation (g • S) :=
      ⟨g • P.A, P.p, P.q, (σ.app_map ..).symm.trans (congrArg _ P.map_eq)⟩
    have kernel_eq : Q.kernel = g • P.kernel := (P.A.smul_infKer g P.p).symm
    have index_eq : Q.index = P.index :=
      tsum_congr fun 𝔮 => congrArg (_ * iSup ·) (𝒜.lattices.truncatedIndex_app 𝔮 _)
    have dim_eq : dim (g • S) = dim S := σ.dim_app _
    exact ⟨⟨Q, fits⟩, by simp only [deg, kernel_eq, index_eq, dim_eq, Q, η_smul]⟩
  have back : D (g • S) ⊆ D S := by simpa using subset g⁻¹ (g • S)
  exact congrArg sSup (back.antisymm (subset g S))

def height (y : 𝒜.M.Filtration) : ℝ := -RealFiltration.lovasz (𝒜.boxDeg 0) y

variable (s) in

def adelicDeg (l : ι → ℝ) (x : HeightOneSpectrum (𝓞 K) → 𝒜.M.Filtration) (S : 𝒜.M.Sub ι) : ℝ :=
  𝒜.boxDeg l S + 𝒜.lattices.pair s (.indicator S) x

@[simp] theorem adelicDeg_bot (x) : 𝒜.adelicDeg s l x ⊥ = 0 := by
  simp [adelicDeg, GlobalLattices.pair]

theorem slope_inequality {U} (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {u v : κ → ℝ} {t : Matrix κ ι (𝓞 K)}
    (radii : ∀ j, ∑ i, house (t j i : K) * (l i).exp + (u j).exp ≤ (v j).exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, t ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s u z U ≤
      𝒜.adelicDeg s l x (S.infComap (t.mapAlgebraMap K) U) +
        𝒜.adelicDeg s v z (S.mapSup (t.mapAlgebraMap K) U) := by
  have nonempty := nonempty_fitsIn hS l
  have nonempty' := nonempty_fitsIn hU u
  unfold adelicDeg
  rw [add_add_add_comm, ← le_sub_iff_add_le]
  refine ciSup_add_ciSup_le fun ⟨P₀, fitsP₀⟩ ⟨Q₀, fitsQ₀⟩ => ?_
  obtain ⟨P, fitsP, hP, P_le⟩ := fitsP₀.exists_expand Q₀.q
  obtain ⟨Q, fitsQ, hQ, Q_le⟩ := fitsQ₀.exists_expand P₀.q
  have common : Q.q = P.q := by rw [hP, hQ, mul_comm]
  have fitsZ : (P.infComap t Q).FitsIn l := by simpa [FitsIn] using fitsP
  have fitsV : (P.mapSup t Q).FitsIn v := fun j => by
    grw [mass_fromCols, t.mass_mul_le fitsP, fitsQ j, ← radii j]
    simp [common, mul_add, Finset.mul_sum, mul_left_comm]
  have law := P.deg_add_deg_le Q maps
  rw [common] at law
  linarith [fitsZ.le_boxDeg, fitsV.le_boxDeg]

end AdelicModel
