module

public import Lib.CatZero.Embedding
public import Lib.Topology.Ultralimit

@[expose] public section

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {I : Type*} (𝒰 : Ultrafilter I) (X Y : I → Type*) [∀ i, CatZeroCone (X i)]
    [∀ i, CatZeroCone (Y i)]

def BoundedFamily : Type _ := {x : ∀ i, X i // IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)}

variable {𝒰 X Y}

theorem isBoundedUnder_norm_zero : IsBoundedUnder (· ≤ ·) 𝒰 fun i => ‖(0 : X i)‖ :=
  isBoundedUnder_of ⟨0, fun _ => norm_zero.le⟩

theorem BoundedFamily.tendsto_limUnder_dist (x y : BoundedFamily 𝒰 X) :
    Tendsto (fun i => dist (x.1 i) (y.1 i)) 𝒰
      (𝓝 (limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i))) := by
  obtain ⟨C, bound : ∀ᶠ i in 𝒰, ‖x.1 i‖ + ‖y.1 i‖ ≤ C⟩ := isBoundedUnder_le_add x.2 y.2
  refine 𝒰.tendsto_limUnder_of_norm_le (M := C) (bound.mono fun i le => ?_)
  exact abs_dist.trans_le ((dist_triangle_right _ _ 0).trans le)

noncomputable instance : PseudoMetricSpace (BoundedFamily 𝒰 X) where
  dist x y := limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i)
  dist_self x := by
    simp only [dist_self]
    exact tendsto_const_nhds.limUnder_eq
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z :=
    le_of_tendsto_of_tendsto' (x.tendsto_limUnder_dist z)
      ((x.tendsto_limUnder_dist y).add (y.tendsto_limUnder_dist z)) fun _ => dist_triangle _ _ _

variable (𝒰 X) in

def Ultralimit : Type _ := SeparationQuotient (BoundedFamily 𝒰 X)

abbrev Ultrapower (Z : Type*) [CatZeroCone Z] : Type _ := Ultralimit (hyperfilter ℕ) fun _ => Z

namespace Ultralimit

noncomputable instance : MetricSpace (Ultralimit 𝒰 X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (BoundedFamily 𝒰 X)))

noncomputable instance : Zero (Ultralimit 𝒰 X) :=
  ⟨SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨_, isBoundedUnder_norm_zero⟩⟩

open Classical in
variable (𝒰) in

noncomputable def ofFamily (x : ∀ i, X i) : Ultralimit 𝒰 X :=
  if h : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖) then SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨x, h⟩
  else 0

structure Represents (x : ∀ i, X i) (ξ : Ultralimit 𝒰 X) : Prop where
  bounded : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)
  ofFamily_eq : ofFamily 𝒰 x = ξ

noncomputable def out (ξ : Ultralimit 𝒰 X) : ∀ i, X i := (Quotient.out ξ).1

theorem represents_out (ξ : Ultralimit 𝒰 X) : Represents ξ.out ξ :=
  ⟨(Quotient.out ξ).2, (dite_eq_left _).trans (Quotient.out_eq ξ)⟩

variable {x y : ∀ i, X i} {ξ η : Ultralimit 𝒰 X}

namespace Represents

theorem zero : Represents (fun i => (0 : X i)) (0 : Ultralimit 𝒰 X) :=
  ⟨isBoundedUnder_norm_zero, dite_eq_left _⟩

variable (hx : Represents x ξ)
include hx

theorem unique (hy : Represents y η) (eq : ∀ i, x i = y i) : ξ = η := by
  rw [← hx.ofFamily_eq, ← hy.ofFamily_eq, funext eq]

theorem tendsto_dist (hy : Represents y η) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist ξ η)) := by
  rw [hx.ofFamily_eq.symm.trans (dite_eq_left hx.bounded),
    hy.ofFamily_eq.symm.trans (dite_eq_left hy.bounded)]
  exact BoundedFamily.tendsto_limUnder_dist ⟨x, _⟩ ⟨y, _⟩

theorem dist_ofFamily_le {d : I → ℝ} {c : ℝ} (le : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ d i)
    (limit : Tendsto d 𝒰 (𝓝 c)) : Represents y (ofFamily 𝒰 y) ∧ dist ξ (ofFamily 𝒰 y) ≤ c :=
  have norm_le : ∀ᶠ i in 𝒰, ‖y i‖ ≤ d i + ‖x i‖ :=
    le.mono fun i le => (dist_triangle_left _ _ (x i)).trans (add_le_add_left le _)
  have hy : Represents y _ :=
    ⟨(isBoundedUnder_le_add limit.isBoundedUnder_le hx.bounded).mono_le norm_le, rfl⟩
  ⟨hy, le_of_tendsto_of_tendsto (hx.tendsto_dist hy) limit le⟩

theorem congr_dist {d : I → ℝ} (le : ∀ᶠ i in 𝒰, dist (x i) (y i) ≤ d i)
    (limit : Tendsto d 𝒰 (𝓝 0)) : Represents y ξ := by
  obtain ⟨hy, near⟩ := hx.dist_ofFamily_le le limit
  rwa [dist_le_zero.1 near]

theorem congr (eq : ∀ᶠ i in 𝒰, x i = y i) : Represents y ξ :=
  hx.congr_dist (eq.mono fun _ => dist_le_zero.2) tendsto_const_nhds

theorem exists_forall_dist_lt {ε : ℝ} (lt : dist ξ η < ε) :
    ∃ y, Represents y η ∧ ∀ i, dist (x i) (y i) < ε := by
  let y (i) := if dist (x i) (η.out i) < ε then η.out i else x i
  have agree : ∀ᶠ i in 𝒰, η.out i = y i :=
    ((hx.tendsto_dist η.represents_out).eventually_lt_const lt).mono (by simp +contextual [y])
  exact ⟨y, η.represents_out.congr agree, by grind [dist_self, dist_nonneg.trans_lt lt]⟩

theorem inv_smul_of_dist_smul_le {t : I → ℝ≥0} {C : ℝ}
    (large : Tendsto (fun i => (t i : ℝ)) 𝒰 atTop)
    (near : ∀ᶠ i in 𝒰, dist (t i • x i) (y i) ≤ C) : Represents (fun i => (t i)⁻¹ • y i) ξ := by
  refine hx.congr_dist ?_ (large.const_div_atTop C)
  filter_upwards [large.eventually_gt_atTop 0, near] with i pos near
  rwa [le_div_iff₀' pos, ← dist_smul_smul, smul_inv_smul₀ (mod_cast pos.ne')]

end Represents

theorem Represents.map₂ {f : ∀ {i}, X i → X i → Y i} {K : ℝ} (hx : Represents x ξ)
    (hy : Represents y η)
    (lipschitz : ∀ {i} (a a' b b' : X i), dist (f a b) (f a' b') ≤ K * (dist a a' + dist b b'))
    (map_zero : ∀ i, f 0 0 = (0 : Y i)) :
    Represents (fun i => f (x i) (y i)) (ofFamily 𝒰 fun i => f (ξ.out i) (η.out i)) := by
  have ⟨chosen, _⟩ := zero.dist_ofFamily_le (y := fun i => f (ξ.out i) (η.out i))
    (.of_forall fun i => by simpa only [map_zero] using lipschitz 0 (ξ.out i) 0 (η.out i))
    (((zero.tendsto_dist ξ.represents_out).add (zero.tendsto_dist η.represents_out)).const_mul K)
  have near : Tendsto (fun i => K * (dist (ξ.out i) (x i) + dist (η.out i) (y i))) 𝒰 (𝓝 0) := by
    simpa using
      ((ξ.represents_out.tendsto_dist hx).add (η.represents_out.tendsto_dist hy)).const_mul K
  exact chosen.congr_dist (.of_forall fun _ => lipschitz ..) near

noncomputable def map (f : ∀ i, X i → Y i) (ξ : Ultralimit 𝒰 X) : Ultralimit 𝒰 Y :=
  ofFamily 𝒰 fun i => f i (ξ.out i)

section Map

variable {f : ∀ i, X i → Y i} {K : ℝ≥0} (lipschitz : ∀ i, LipschitzWith K (f i))
  (map_zero : ∀ i, f i 0 = 0)
include lipschitz map_zero

theorem Represents.map (hx : Represents x ξ) : Represents (fun i => f i (x i)) (ξ.map f) :=
  hx.map₂ (f := fun a _ => f _ a) (K := K) hx
    (fun _ _ _ _ => by grw [(lipschitz _).dist_le_mul, ← le_add_of_nonneg_right dist_nonneg])
    map_zero

theorem dist_map_le (ξ η : Ultralimit 𝒰 X) : dist (ξ.map f) (η.map f) ≤ K * dist ξ η :=
  have image (ξ : Ultralimit 𝒰 X) := ξ.represents_out.map lipschitz map_zero
  le_of_tendsto_of_tendsto' ((image ξ).tendsto_dist (image η))
    ((ξ.represents_out.tendsto_dist η.represents_out).const_mul _)
    fun i => (lipschitz i).dist_le_mul ..

end Map

noncomputable instance {G : Type*} [∀ i, SMul G (X i)] : SMul G (Ultralimit 𝒰 X) :=
  ⟨fun g => map fun _ a => g • a⟩

theorem Represents.smul (hx : Represents x ξ) (c : ℝ≥0) : Represents (fun i => c • x i) (c • ξ) :=
  hx.map (fun _ => lipschitzWith_smul c) fun _ => smul_zero c

noncomputable instance : Inner ℝ (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => (dist ξ 0 ^ 2 + dist η 0 ^ 2 - dist ξ η ^ 2) / 2⟩

theorem Represents.tendsto_inner (hx : Represents x ξ) (hy : Represents y η) :
    Tendsto (fun i => ⟪x i, y i⟫) 𝒰 (𝓝 ⟪ξ, η⟫) := by
  have norms := ((hx.tendsto_dist .zero).pow 2).add ((hy.tendsto_dist .zero).pow 2)
  simpa only [inner_def] using! (norms.sub ((hx.tendsto_dist hy).pow 2)).div_const 2

instance : CompleteSpace (Ultralimit 𝒰 X) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 2 / 2 / 2 ^ n) (by simp)
    fun ξ fast => ?_
  choose next represents near using fun n (x : {x // Represents x (ξ n)}) =>
    x.2.exists_forall_dist_lt (fast n n (n + 1) le_rfl n.le_succ)
  let x (n : ℕ) : {x // Represents x (ξ n)} :=
    n.rec ⟨_, (ξ 0).represents_out⟩ fun n x => ⟨next n x, represents n x⟩
  have small (i n) : dist ((x n).1 i) ((x (n + 1)).1 i) ≤ 2 / 2 / 2 ^ n := (near n (x n) i).le
  choose y hy using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (small i))
  have close (n) : dist (ξ n) (ofFamily 𝒰 y) ≤ 2 / 2 ^ n :=
    ((x n).2.dist_ofFamily_le (.of_forall fun i =>
      dist_le_of_le_geometric_two_of_tendsto (small i) (hy i) n) tendsto_const_nhds).2
  exact ⟨_, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) close <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

noncomputable instance : ConeAdd (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ∔ η.out i⟩

theorem Represents.coneAdd (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ∔ y i) (ξ ∔ η) :=
  hx.map₂ (K := 1) hy (by simp [dist_coneAdd_coneAdd_le]) fun _ => coneAdd_zero 0

noncomputable instance : CatZeroCone (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  have inner (ξ η) := (out ξ).tendsto_inner (out η)
  have sum (ξ η) := (out ξ).coneAdd (out η)
  { inner_eq _ _ := rfl
    inner_smul_left a ξ η := tendsto_nhds_unique
      ((((out ξ).smul a).tendsto_inner (out η)).congr fun _ => inner_smul_left ..)
        ((inner ξ η).const_mul _)
    inner_add_inner_le ζ ξ η := le_of_tendsto_of_tendsto' ((inner ζ ξ).add (inner ζ η))
      ((out ζ).tendsto_inner (sum ξ η)) fun _ => inner_add_inner_le ..
    inner_coneAdd_self_le ξ η := le_of_tendsto_of_tendsto' ((sum ξ η).tendsto_inner (sum ξ η))
      (((inner ξ ξ).add (inner η η)).add ((inner ξ η).const_mul 2))
      fun _ => inner_coneAdd_self_le .. }

theorem Represents.tendsto_norm (hx : Represents x ξ) : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖ξ‖) :=
  hx.tendsto_dist .zero

theorem isClosed_setOf_exists_represents {n : I → ℕ} (large : Tendsto n 𝒰 atTop) {E : Type*}
    [PseudoMetricSpace E] {S : ∀ i, X i → E → Prop} :
    IsClosed {q : Ultralimit 𝒰 X × E | ∃ x a,
      Represents x q.1 ∧ Tendsto a 𝒰 (𝓝 q.2) ∧ ∀ i, S i (x i) (a i)} := by
  refine isClosed_of_closure_subset fun (ξ, e) mem_closure => ?_
  let δ (i) := Metric.infDist (ξ.out i, e) {q | S i q.1 q.2}
  have δ_null : Tendsto δ 𝒰 (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ neg => .of_forall fun _ => neg.trans_le Metric.infDist_nonneg,
      fun ε pos => ?_⟩
    obtain ⟨⟨η, e'⟩, ⟨x, a, hx, ha, mem⟩, near⟩ := Metric.mem_closure_iff.1 mem_closure ε pos
    have distances :
        Tendsto (fun i => dist (ξ.out i, e) (x i, a i)) 𝒰 (𝓝 (dist (ξ, e) (η, e'))) :=
      (ξ.represents_out.tendsto_dist hx).max (tendsto_const_nhds.dist ha)
    filter_upwards [distances.eventually_lt_const near] with i lt
    exact (Metric.infDist_le_dist_of_mem (x := (ξ.out i, e))
      (show (x i, a i) ∈ {q : X i × E | S i q.1 q.2} from mem i)).trans_lt lt
  obtain ⟨_, x₀, a₀, -, -, mem₀⟩ := closure_nonempty_iff.1 ⟨_, mem_closure⟩
  let d (i) := δ i + 1 / (n i + 1)
  have d_null : Tendsto d 𝒰 (𝓝 0) := by
    simpa [d] using δ_null.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp large)
  have near (i) : ∃ q ∈ {q : X i × E | S i q.1 q.2}, dist (ξ.out i, e) q < d i :=
    (Metric.infDist_lt_iff ⟨(x₀ i, a₀ i), mem₀ i⟩).1
      (lt_add_of_pos_right _ (n i).one_div_pos_of_nat)
  choose q mem near using near
  simp only [Prod.dist_eq, max_lt_iff] at near
  exact ⟨_, _, ξ.represents_out.congr_dist (.of_forall fun i => (near i).1.le) d_null,
    tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun i => (near i).2.le) d_null), mem⟩

section Action

variable {G : Type*} [Monoid G] [∀ i, MulAction G (X i)] [∀ i, IsIsometricSMul G (X i)]
  [∀ i, SMulCommClass G ℝ≥0 (X i)]

theorem Represents.group_smul (hx : Represents x ξ) (g : G) :
    Represents (fun i => g • x i) (g • ξ) :=
  hx.map (fun i => (isometry_smul (X i) g).lipschitzWith) fun _ => group_smul_zero g

noncomputable instance : MulAction G (Ultralimit 𝒰 X) where
  one_smul ξ := (ξ.represents_out.group_smul 1).unique ξ.represents_out fun _ => one_smul ..
  mul_smul g h ξ := (ξ.represents_out.group_smul _).unique
    ((ξ.represents_out.group_smul h).group_smul g) fun _ => mul_smul ..

instance : IsIsometricSMul G (Ultralimit 𝒰 X) where
  isometry_smul g := .of_dist_eq fun ξ η => tendsto_nhds_unique
    ((ξ.represents_out.group_smul g).tendsto_dist (η.represents_out.group_smul g))
    (by simpa only [dist_smul] using ξ.represents_out.tendsto_dist η.represents_out)

instance : SMulCommClass G ℝ≥0 (Ultralimit 𝒰 X) where
  smul_comm g c ξ := ((ξ.represents_out.smul c).group_smul g).unique
    ((ξ.represents_out.group_smul g).smul c) fun _ => smul_comm ..

end Action

section Const

variable {Z : Type*} [CatZeroCone Z] (a : Z)

variable (𝒰) in

noncomputable def ofConst : Ultralimit 𝒰 fun _ => Z := ofFamily 𝒰 fun _ => a

theorem Represents.const : Represents (fun _ => a) (ofConst 𝒰 a) :=
  ⟨isBoundedUnder_const, rfl⟩

theorem isConeEmbedding_ofConst : IsConeEmbedding (ofConst 𝒰 : Z → _) :=
  ⟨fun a b => tendsto_nhds_unique
    ((Represents.const a).tendsto_inner (.const b)) tendsto_const_nhds⟩

theorem ofConst_group_smul {G : Type*} [Monoid G] [MulAction G Z] [IsIsometricSMul G Z]
    [SMulCommClass G ℝ≥0 Z] (g : G) : ofConst 𝒰 (g • a) = g • ofConst 𝒰 a :=
  ((Represents.const a).group_smul g).ofFamily_eq

end Const

end Ultralimit

end CatZeroCone
