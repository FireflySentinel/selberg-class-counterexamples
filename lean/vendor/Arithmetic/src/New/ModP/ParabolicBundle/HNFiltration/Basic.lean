module

public import Lib.CatZero.Basic
public import New.ModP.ParabolicBundle.ParabolicDegree

@[expose] public section

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open WeightCone LimitBundleFiltration
open RealFiltration (IsIntegralApproximation)

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def hnFiltration (ν : ι ↪ OnePoint K) (z : ι → X) : LimitBundleFiltration X :=
  gradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z)

variable (ν : ι ↪ OnePoint K) (z z' : ι → X) (s : OnePoint K)

theorem isGradientOn_hnFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) (hnFiltration ν z) := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  obtain ⟨η, -, gradient⟩ := exists_isGradientOn_parabolicDegree ν model
  rwa [hnFiltration, gradient.gradientOn_eq]

variable {z} in

theorem isIntegralApproximation_limitFibre {w : ι → ℕ → M.Filtration} {R : ι → ℕ → ℕ}
    (h : ∀ v, IsIntegralApproximation (scale X) (toUltralimit (z v)) (w v) (R v)) :
    IsIntegralApproximation (scale X) ((hnFiltration ν z).limitFibre s)
      (fun k => (harderNarasimhanFiltration ν (w · k)).fibre s) (∑ v, R v ·) := by
  obtain ⟨η, approximation, gradient⟩ := exists_isGradientOn_parabolicDegree ν h
  rw [hnFiltration, gradient.gradientOn_eq]
  exact approximation.map (Subbundle.fibre s)

section Subcone

variable {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) (y : ι → Y)

theorem hnFiltration_comap : letI := comap hj
    hnFiltration ν y = hnFiltration ν (j <| y ·) := by
  unfold hnFiltration parabolicDegree localParabolicDegree
  rfl

theorem fibre_hnFiltration_comap {w : Y} (eq : j w = (hnFiltration ν (j <| y ·)).fibre s) :
    letI := comap hj
    (hnFiltration ν y).fibre s = w := by
  let := comap hj
  refine ((isConeEmbedding_toUltralimit Y).eq_nearest_of_dist_le ?_).symm
  rw [hnFiltration_comap ν hj]
  exact (congrArg (dist _ <| toUltralimit ·) eq).trans_le
    ((isConeEmbedding_toUltralimit X).dist_apply_nearest_le ..)

end Subcone

section Naturality

variable {ν} {φ : RationalMap K} {ν' : κ ↪ OnePoint K} {j : κ → ι} {m : κ → ℕ}
  (cover : φ.HasFibres ν' ν j m) (f : M.Hom M) {g : X → X}
  (induced : ∀ u, toUltralimit (g u) = f.subspaceHom.mapUltralimit (toUltralimit u))

include cover induced in

theorem limitFibre_hnFiltration_naturality :
    (hnFiltration ν' fun w => (m w : ℝ≥0) • g (z (j w))).limitFibre s =
      (φ.degree : ℝ≥0) • f.subspaceHom.mapUltralimit ((hnFiltration ν z).limitFibre (φ s)) := by
  choose x R model using fun v => exists_isIntegralApproximation (z v)
  have weights (w) : IsIntegralApproximation (scale X) (toUltralimit ((m w : ℝ≥0) • g (z (j w))))
      (fun k => (m w : ℝ≥0) • (x (j w) k).map f.subspaceHom) (m w * R (j w) ·) := by
    rw [(isConeEmbedding_toUltralimit X).map_smul, induced]
    exact ((model (j w)).map _).natCast_smul (m w)
  have left := isIntegralApproximation_limitFibre ν' s weights
  have right :=
    ((isIntegralApproximation_limitFibre ν (φ s) model).map f.subspaceHom).natCast_smul φ.degree
  exact left.represents.unique right.represents fun k => by
    rw [fibre_harderNarasimhanFiltration_naturality (model · |>.hasIntegerJumps k) s f cover]

include cover in

theorem fibre_hnFiltration_pullback : (hnFiltration ν' fun w => (m w : ℝ≥0) • z (j w)).fibre s =
    (φ.degree : ℝ≥0) • (hnFiltration ν z).fibre (φ s) := by
  have same (ξ : Ultrapower M.Filtration) : (1 : M.Hom M).subspaceHom.mapUltralimit ξ = ξ :=
    (represents_mapUltralimit _ ξ.represents_out).unique ξ.represents_out fun _ => rfl
  have limit : (hnFiltration ν' fun w => (m w : ℝ≥0) • z (j w)).limitFibre s =
      (φ.degree : ℝ≥0) • (hnFiltration ν z).limitFibre (φ s) := by
    rw [limitFibre_hnFiltration_naturality z s cover 1 (g := (·)) (by simp [same]), same]
  rw [fibre, fibre, limit, IsConeEmbedding.nearest_smul]

include induced in

theorem fibre_hnFiltration_map
    (converges : (hnFiltration ν z).limitFibre s = toUltralimit ((hnFiltration ν z).fibre s)) :
    (hnFiltration ν (g <| z ·)).fibre s = g ((hnFiltration ν z).fibre s) := by
  classical
  have identity : (RationalMap.mobius 1).HasFibres ν ν id 1 :=
    RationalMap.hasFibres_mobius 1 fun _ => one_smul ..
  have limit : (hnFiltration ν (g <| z ·)).limitFibre s =
      f.subspaceHom.mapUltralimit ((hnFiltration ν z).limitFibre s) := by
    simpa using limitFibre_hnFiltration_naturality z s identity f induced
  rw [converges, ← induced] at limit
  exact fibre_eq_of_limitFibre_eq limit

end Naturality

theorem fibre_hnFiltration_mobius [DecidableEq K] (γ : GL (Fin 2) K) {ν' : ι ↪ OnePoint K}
    (hν : ∀ v, γ • ν' v = ν v) :
    (hnFiltration ν' z).fibre s = (hnFiltration ν z).fibre (γ • s) := by
  simpa using! fibre_hnFiltration_pullback z s (RationalMap.hasFibres_mobius γ hν)

theorem dist_hnFiltration_le :
    dist (hnFiltration ν z) (hnFiltration ν z') ≤ ∑ v, dist (z v) (z' v) := by
  refine (isGradientOn_hnFiltration ν z).dist_le_of_lipschitz_sub (isGradientOn_hnFiltration ν z')
    ?_ (by positivity)
  simp only [parabolicDegree, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => localParabolicDegree_sub_sub_le ..

theorem dist_fibre_hnFiltration_le :
    dist ((hnFiltration ν z).fibre s) ((hnFiltration ν z').fibre s) ≤ ∑ v, dist (z v) (z' v) :=
  (dist_fibre_le _ _ s).trans (dist_hnFiltration_le ν z z')

@[fun_prop] theorem continuous_hnFiltration : Continuous fun z : ι → X => hnFiltration ν z := by
  refine (LipschitzWith.of_dist_le_mul (K := Fintype.card ι) fun z z' => ?_).continuous
  grw [dist_hnFiltration_le, dist_le_pi_dist z z']
  simp

theorem parabolicDegree_le_inner_hnFiltration {ξ : LimitBundleFiltration X}
    (hξ : ξ.HasFiniteDegree) :
    parabolicDegree ν z ξ ≤ ⟪ξ, hnFiltration ν z⟫ :=
  ((isGradientOn_hnFiltration ν z).le_inner ξ hξ).trans_eq (inner_comm ..)

theorem sum_inner_le_inner_hnFiltration (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪hnFiltration ν z, const u⟫ := by
  rw [← parabolicDegree_const ν]
  exact (isGradientOn_hnFiltration ν z).le_inner _ (hasFiniteDegree_const _)

theorem sum_inner_le_inner_fibre_hnFiltration (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪(hnFiltration ν z).fibre s, u⟫ :=
  (sum_inner_le_inner_hnFiltration ν z u).trans (inner_const_le_inner_fibre _ s u)

theorem parabolicDegree_add_sum_inner_le {ξ : LimitBundleFiltration X} (hξ : ξ.HasFiniteDegree)
    (y : ι → X) : parabolicDegree ν z ξ + ∑ v, ⟪ξ, const (y v)⟫ ≤
      ⟪ξ, hnFiltration ν fun v => z v ∔ y v⟫ := by
  grw [← parabolicDegree_le_inner_hnFiltration ν _ hξ, parabolicDegree, parabolicDegree,
    sub_add_eq_add_sub, ← Finset.sum_add_distrib, localParabolicDegree_add_inner_le]

variable {ν z z'} in

theorem parabolicDegree_add_mul_inner_le {c : ℝ≥0} {ξ ζ : LimitBundleFiltration X}
    (near : ∑ v, dist (z' v) (z v) ≤ c * ‖ξ‖)
    (rises : c * ‖ξ‖ ^ 2 ≤ parabolicDegree ν z' ξ - parabolicDegree ν z ξ)
    (finite : ζ.HasFiniteDegree) :
    parabolicDegree ν z ζ + c * ⟪ξ, ζ⟫ ≤ ⟪ζ, hnFiltration ν z'⟫ := by
  let rise (η) := ∑ v, (localParabolicDegree (ν v) (z' v) η - localParabolicDegree (ν v) (z v) η)
  have rise_eq (η) : parabolicDegree ν z' η - parabolicDegree ν z η = rise η := by
    simp [rise, parabolicDegree]
  have lipschitz (t : ℝ≥0) := calc rise ξ - t * rise ζ
    _ = rise ξ - rise (t • ζ) := by
        simp only [rise, localParabolicDegree_smul_right, Finset.mul_sum, mul_sub]
    _ ≤ dist ξ (t • ζ) * (c * ‖ξ‖) := by
        grw [← Finset.sum_sub_distrib, localParabolicDegree_sub_sub_le, ← Finset.sum_mul, near,
          mul_comm]
  have steepest : c * ⟪ξ, ζ⟫ ≤ rise ζ :=
    mul_inner_le_of_lipschitz ζ c.coe_nonneg lipschitz (rises.trans_eq (rise_eq ξ))
  linarith [rise_eq ζ, parabolicDegree_le_inner_hnFiltration ν z' finite]

theorem norm_hnFiltration_sumElim_sq_le (ν : ι ⊕ κ ↪ OnePoint K) (z : ι → X) (y : κ → X) :
    letI h := hnFiltration (.trans .inl ν) z
    ‖hnFiltration ν (Sum.elim z y)‖ ^ 2 ≤
      ‖h‖ ^ 2 + 2 * ∑ w, localParabolicDegree (ν (.inr w)) (y w) h + (∑ w, ‖y w‖) ^ 2 := by
  set h := hnFiltration (.trans .inl ν) z
  set h' := hnFiltration ν (Sum.elim z y)
  let c (ξ) := ∑ w, localParabolicDegree (ν (.inr w)) (y w) ξ
  have gradient := isGradientOn_hnFiltration ν (Sum.elim z y)
  have new : ‖h'‖ ^ 2 ≤ ⟪h', h⟫ + c h' := by
    grw [gradient.norm_sq_le, ← parabolicDegree_le_inner_hnFiltration _ z gradient.mem]
    simp [c, h', parabolicDegree, sub_add_eq_add_sub]
  have lipschitz : c h' - c h ≤ (∑ w, ‖y w‖) * dist h' h := by
    grw [← Finset.sum_sub_distrib, localParabolicDegree_sub_le_norm_mul_dist, Finset.sum_mul]
  linarith [two_mul_le_add_sq (∑ w, ‖y w‖) (dist h' h), dist_sq_eq h' h]

theorem norm_hnFiltration_sq_add_two_mul_degree_le :
    ‖hnFiltration ν z‖ ^ 2 + 2 * (hnFiltration ν z).degree ≤ (∑ v, ‖z v‖) ^ 2 := by
  set h := hnFiltration ν z
  have attained : ‖h‖ ^ 2 ≤ (∑ v, ‖z v‖) * ‖h‖ - h.degree := by
    grw [(isGradientOn_hnFiltration ν z).norm_sq_le, parabolicDegree,
      localParabolicDegree_le_norm_mul_norm, Finset.sum_mul]
  linarith [two_mul_le_add_sq (∑ v, ‖z v‖) ‖h‖]

theorem norm_hnFiltration_le : ‖hnFiltration ν z‖ ≤ ∑ v, ‖z v‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => dist_nonneg)
  linarith [norm_hnFiltration_sq_add_two_mul_degree_le ν z, (hnFiltration ν z).degree_nonneg]

theorem norm_fibre_hnFiltration_le : ‖(hnFiltration ν z).fibre s‖ ≤ ∑ v, ‖z v‖ :=
  (norm_fibre_le ..).trans (norm_hnFiltration_le ν z)

theorem hnFiltration_comp_of_eq_zero (e : κ ↪ ι) (zero : ∀ v ∉ Set.range e, z v = 0) :
    hnFiltration (e.trans ν) (fun k => z (e k)) = hnFiltration ν z := by
  have same : parabolicDegree (e.trans ν) (fun k => z (e k)) = parabolicDegree ν z :=
    funext fun ξ => congrArg (· - ξ.degree) <| Fintype.sum_of_injective e e.injective _ _
      (fun v off => by rw [zero v off, localParabolicDegree_zero_left]) fun _ => rfl
  rw [hnFiltration, same, hnFiltration]

theorem fibre_hnFiltration_mobius_equiv [DecidableEq K] (γ : GL (Fin 2) K) {ν' : κ ↪ OnePoint K}
    (e : κ ≃ ι) (hν : ∀ w, γ • ν' w = ν (e w)) :
    (hnFiltration ν' (z <| e ·)).fibre s = (hnFiltration ν z).fibre (γ • s) := calc
  _ = (hnFiltration (e.toEmbedding.trans ν) (z <| e ·)).fibre (γ • s) :=
      fibre_hnFiltration_mobius _ _ s γ hν
  _ = _ := congrArg (·.fibre (γ • s)) (hnFiltration_comp_of_eq_zero ν z e.toEmbedding (by simp))

theorem fibre_hnFiltration_comp_equiv {a : K} (ne : a ≠ 0) (b : K) (e : ι ≃ ι)
    (nodes : ∀ v, (ν v).map (a * · + b) = ν (e v)) (u : K) :
    (hnFiltration ν (z <| e ·)).fibre u = (hnFiltration ν z).fibre (a * u + b : K) := by
  classical
  let γ : GL (Fin 2) K := .mkOfDetNeZero !![a, b; 0, 1] (by simpa)
  have affine (s : OnePoint K) : γ • s = s.map (a * · + b) := by
    cases s <;> simp [γ, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite]
  rw [fibre_hnFiltration_mobius_equiv ν z _ γ e fun v => (affine _).trans (nodes v), affine]
  rfl

section Shift

variable {z} {n : X}

theorem fibre_hnFiltration_coneAdd_smul_of_inner_le
    (tight : ⟪(hnFiltration ν z).fibre s, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    (hnFiltration ν fun v => z v ∔ a v • n).fibre s = (hnFiltration ν z).fibre s ∔ (∑ v, a v) • n :=
  eq_coneAdd_sum_smul rfl (dist_fibre_hnFiltration_le ..) tight
    (sum_inner_le_inner_fibre_hnFiltration ..)

theorem hnFiltration_coneAdd_smul_eq_const {m : X} (constant : hnFiltration ν z = const m)
    (tight : ⟪m, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    hnFiltration ν (fun v => z v ∔ a v • n) = const (m ∔ (∑ v, a v) • n) := by
  rw [← inner_const_const, ← constant] at tight
  rw [const_coneAdd, const_smul, ← constant]
  exact eq_coneAdd_sum_smul (norm_eq := norm_const n) (dist_le := dist_hnFiltration_le ..)
    (before := tight) (after := sum_inner_le_inner_hnFiltration ν _ n)

end Shift

variable {z} in

theorem hnFiltration_eq_const {m : X} (short : ‖hnFiltration ν z‖ ≤ ‖m‖)
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : hnFiltration ν z = const m :=
  (isGradientOn_hnFiltration ν z).eq_of_norm_le (hasFiniteDegree_const m) (by rwa [norm_const])
    (by rwa [norm_const, parabolicDegree_const])

theorem hnFiltration_smul_eq_const_sum_smul (a : ι → ℝ≥0) (x : X) :
    hnFiltration ν (a · • x) = const ((∑ v, a v) • x) := by
  refine hnFiltration_eq_const ν ?_ ?_
  · simpa [CatZeroCone.norm_smul, Finset.sum_mul] using norm_hnFiltration_le ν (a · • x)
  · simp [← inner_self, CatZeroCone.inner_smul_left, Finset.sum_mul]

theorem hnFiltration_punit (ν : Unit ↪ OnePoint K) (z : Unit → X) :
    hnFiltration ν z = const (z ()) := by
  simpa using hnFiltration_smul_eq_const_sum_smul ν 1 (z ())

theorem LimitBundleFiltration.HasFiniteDegree.localParabolicDegree_le {ξ : LimitBundleFiltration X}
    (h : ξ.HasFiniteDegree) (s) (x : X) :
    localParabolicDegree s x ξ ≤ ⟪ξ, const x⟫ + ξ.degree := by
  simpa [parabolicDegree, hnFiltration_punit] using!
    parabolicDegree_le_inner_hnFiltration (.punit s) (fun _ : Unit => x) h

theorem hnFiltration_smul_coneAdd_smul (p q : ι → ℝ≥0) (x y : X) :
    hnFiltration ν (fun v => p v • x ∔ q v • y) = const ((∑ v, p v) • x ∔ (∑ v, q v) • y) :=
  hnFiltration_coneAdd_smul_eq_const ν (hnFiltration_smul_eq_const_sum_smul ν p x)
    (by simp [CatZeroCone.inner_smul_left, Finset.sum_mul]) q

theorem fibre_hnFiltration_elim_const {ν : OnePoint ι ↪ OnePoint K} {w u : X} :
    (hnFiltration ν (·.elim w fun _ => u)).fibre s = w ∔ (Fintype.card ι : ℝ≥0) • u := by
  have constant (ν : Option ι ↪ OnePoint K) :
      hnFiltration ν (·.elim w fun _ => u) = const (w ∔ (Fintype.card ι : ℝ≥0) • u) := by
    convert hnFiltration_smul_coneAdd_smul ν (·.elim 1 0) (·.elim 0 1) w u with (_ | _) <;> simp
  exact (congrArg (fibre · s) (constant ν)).trans (fibre_const ..)

theorem dist_fibre_hnFiltration_elim_le (ν : Option ι ↪ OnePoint K) (w : X) :
    dist ((hnFiltration ν (·.elim w z)).fibre s) w ≤ ∑ i, ‖z i‖ := by
  have alone : (hnFiltration ν (·.elim w fun _ => 0)).fibre s = w := by
    simpa using! fibre_hnFiltration_elim_const (ν := ν) (w := w) (u := 0) s
  simpa [alone, ← CatZeroCone.norm_def] using
    dist_fibre_hnFiltration_le ν (·.elim w z) (·.elim w fun _ => 0) s

variable {ν z z'} in

theorem hnFiltration_eq_const_of_le_sub {c : ℝ≥0} {ξ : LimitBundleFiltration X} {n : X}
    (added : hnFiltration ν z' = c • ξ ∔ const n) (near : ∑ v, dist (z' v) (z v) ≤ c * ‖ξ‖)
    (falls : c * ‖ξ‖ ^ 2 ≤ parabolicDegree ν z' ξ - parabolicDegree ν z ξ)
    (sees : ‖n‖ ^ 2 ≤ ∑ v, ⟪z v, n⟫) : hnFiltration ν z = const n := by
  have gradient := isGradientOn_hnFiltration ν z
  set h := hnFiltration ν z
  refine hnFiltration_eq_const ν (gradient.norm_le ?_ dist_nonneg) sees
  calc parabolicDegree ν z h
    _ ≤ ⟪h, c • ξ ∔ const n⟫ - ⟪h, c • ξ⟫ := by
        rw [← added, CatZeroCone.inner_smul_right, inner_comm h ξ, le_sub_iff_add_le]
        exact parabolicDegree_add_mul_inner_le near falls gradient.mem
    _ ≤ ‖n‖ * ‖h‖ := by grw [inner_sub_inner_le, dist_comm, dist_self_coneAdd, norm_const, mul_comm]

variable {z} in

theorem hnFiltration_eq_const_of_coneAdd_smul {a : ι → ℝ≥0} {m n : X}
    (added : hnFiltration ν (fun v => z v ∔ a v • n) = const (m ∔ (∑ v, a v) • n))
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : hnFiltration ν z = const m := by
  refine hnFiltration_eq_const_of_le_sub (c := ∑ v, a v) (ξ := const n)
    (by rw [added, const_coneAdd, const_smul, coneAdd_comm]) ?near ?falls sees
  case near =>
    simp [dist_comm _ (z _), dist_self_coneAdd, CatZeroCone.norm_smul, norm_const, Finset.sum_mul]
  case falls =>
    simp only [parabolicDegree_const, norm_const, inner_comm _ n]
    grw [← inner_add_inner_le]
    simp [CatZeroCone.inner_smul_right, inner_self, Finset.sum_add_distrib, Finset.sum_mul]

theorem hnFiltration_fin_two (ν : Fin 2 ↪ OnePoint K) (z : Fin 2 → X) :
    hnFiltration ν z = const (z 0 ∔ z 1) := by
  convert hnFiltration_smul_coneAdd_smul ν ![1, 0] ![0, 1] (z 0) (z 1) using 2 <;>
    simp [funext_iff]

theorem card_mul_norm_sq_add_sum_dist_sq_le (ν : Option ι ↪ OnePoint K) (z : Option ι → X) :
    letI m (a : ι) := z none ∔ (Fintype.card ι : ℝ≥0) • z a
    Fintype.card ι * ‖hnFiltration ν z‖ ^ 2 +
      ∑ a : ι, dist ((hnFiltration ν z).fibre (ν a)) (m a) ^ 2 ≤ ∑ a, ‖m a‖ ^ 2 := by
  have gradient := isGradientOn_hnFiltration ν z
  set h := hnFiltration ν z
  set N := Fintype.card ι
  let c := ⟪h, const (z none)⟫
  let b (a : ι) := localParabolicDegree (ν a) (z a) h
  have le_sum_inner := calc (N * ‖h‖ ^ 2 : ℝ)
    _ ≤ N * (c + ∑ a, b a) := by
        grw [gradient.norm_sq_le, parabolicDegree, Fintype.sum_option,
          gradient.mem.localParabolicDegree_le (ν none), add_sub_right_comm, add_sub_cancel_right]
    _ = ∑ a, (c + N * b a) := by simp [N, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    _ ≤ ∑ a : ι, ⟪h.fibre (ν a), z none ∔ (N : ℝ≥0) • z a⟫ := Finset.sum_le_sum fun a _ => by
        grw [← inner_add_inner_le, CatZeroCone.inner_smul_right, NNReal.coe_natCast,
          ← localParabolicDegree_le_inner_fibre (ν a) (z a), ← inner_const_le_inner_fibre]
  have short : ∑ a : ι, ‖h.fibre (ν a)‖ ^ 2 ≤ N * ‖h‖ ^ 2 := by
    grw [norm_fibre_le] <;> simp [N, CatZeroCone.norm_nonneg]
  simp only [dist_sq_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

theorem hnFiltration_eq_const_of_balanced [Nonempty ι] (ν : Option ι ↪ OnePoint K)
    {z : Option ι → X} {m : X}
    (balanced : ∀ a : ι, z none ∔ (Fintype.card ι : ℝ≥0) • z a = m) :
    hnFiltration ν z = const m := by
  have short : ‖hnFiltration ν z‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    simpa [balanced, Fintype.card_pos] using
      (le_add_of_nonneg_right (by positivity)).trans (card_mul_norm_sq_add_sum_dist_sq_le ν z)
  have rest (a : ι) : ⟪z a, m⟫ = (‖m‖ ^ 2 - ⟪z none, m⟫) / Fintype.card ι := by
    simp [← balanced a, norm_coneAdd_sq_eq_inner_add_inner, CatZeroCone.inner_smul_left,
      inner_comm]
  exact hnFiltration_eq_const ν (le_of_sq_le_sq short dist_nonneg) (by simp [rest, field])

section Mean

variable [Nonempty ι] (x : ι → X) {t : ℝ≥0}

noncomputable def meanHNFiltration (ν : ι ↪ OnePoint K) (t : ℝ≥0) : LimitBundleFiltration X :=
  (Fintype.card ι * t)⁻¹ • hnFiltration ν fun i => t • x i

variable {x ν} {o : X} {r : ℝ} (ne : t ≠ 0)
include ne

theorem dist_meanHNFiltration_const_le (le : ∀ i, dist (x i) o ≤ r) :
    dist (meanHNFiltration x ν t) (const o) ≤ r := by
  have constant : meanHNFiltration (fun _ => o) ν t = const o := by
    simp [meanHNFiltration, hnFiltration_smul_eq_const_sum_smul, ← const_smul, smul_smul, ne,
      -mul_inv_rev]
  have weights (i) : dist (t • x i) (t • o) ≤ t * r := by grw [dist_smul_smul, le]
  rw [← constant, meanHNFiltration, meanHNFiltration, dist_smul_smul]
  grw [dist_hnFiltration_le, weights]
  simp [field]

theorem norm_meanHNFiltration_le (ν : ι ↪ OnePoint K) (le : ∀ i, ‖x i‖ ≤ r) :
    ‖meanHNFiltration x ν t‖ ≤ r := by
  simpa only [LimitBundleFiltration.const_zero, CatZeroCone.norm_def] using
    dist_meanHNFiltration_const_le (o := 0) ne le

theorem le_inner_meanHNFiltration (le : ∀ i, r ≤ ⟪x i, o⟫) :
    r ≤ ⟪meanHNFiltration x ν t, const o⟫ := by
  have weights (i) : t * r ≤ ⟪t • x i, o⟫ := by grw [CatZeroCone.inner_smul_left, ← le]
  rw [meanHNFiltration, CatZeroCone.inner_smul_left]
  grw [← sum_inner_le_inner_hnFiltration, ← weights]
  simp [field]

theorem dist_meanHNFiltration_sq_le {ξ : LimitBundleFiltration X} {e : ℝ}
    (finite : ξ.HasFiniteDegree) (short : ‖ξ‖ ≤ r) (le : ∀ i, ‖x i‖ ≤ r)
    (large : (Fintype.card ι * t : ℝ≥0) * r ^ 2 - e ≤ parabolicDegree ν (t • x ·) ξ) :
    dist ξ (meanHNFiltration x ν t) ^ 2 ≤ 2 * e / (Fintype.card ι * t : ℝ≥0) :=
  dist_inv_smul_sq_le (by positivity) short (norm_meanHNFiltration_le ne ν le)
    (large.trans (parabolicDegree_le_inner_hnFiltration ν _ finite))

theorem le_parabolicDegree_meanHNFiltration {ν : ι ⊕ κ ↪ OnePoint K} {z : κ → X} {b : ℝ}
    (least : ∀ i, r ≤ ‖x i‖)
    (long : ∑ i, t * ‖x i‖ ^ 2 + b ≤ r * ‖hnFiltration ν (Sum.elim (t • x ·) z)‖) :
    b - (∑ w, ‖z w‖) ^ 2 / (Fintype.card ι * t) ≤
      parabolicDegree (.trans .inr ν) z (meanHNFiltration x (.trans .inl ν) t) := by
  set y := (t • x ·)
  set h := hnFiltration ν (Sum.elim y z)
  have gradient := isGradientOn_hnFiltration (.trans .inl ν) y
  set g := hnFiltration (.trans .inl ν) y
  let M := Fintype.card ι * t
  let S := ∑ i, t * ‖x i‖
  let γ := ∑ w, localParabolicDegree (ν (.inr w)) (z w) g
  have total := calc M * r
    _ = ∑ _ : ι, t * r := by simp [M, mul_assoc]
    _ ≤ S := Finset.sum_le_sum fun i _ => by grw [least i]
  have exceeds := calc S ^ 2 + M * b
    _ ≤ M * (∑ i, t * ‖x i‖ ^ 2 + b) := by
        grw [sq_sum_le_card_mul_sum_sq]
        simp [M, mul_pow, ← Finset.mul_sum, sq (t : ℝ), mul_assoc, mul_add]
    _ ≤ S * ‖h‖ := by
        grw [long, ← mul_assoc, total]
        exact CatZeroCone.norm_nonneg _
    _ ≤ (S ^ 2 + ‖h‖ ^ 2) / 2 := by linarith [two_mul_le_add_sq S ‖h‖]
  have added : ‖h‖ ^ 2 ≤ ‖g‖ ^ 2 + 2 * γ + (∑ w, ‖z w‖) ^ 2 :=
    norm_hnFiltration_sumElim_sq_le ν y z
  have attained : ‖g‖ ^ 2 + 2 * g.degree ≤ S ^ 2 := by
    simpa only [y, CatZeroCone.norm_smul] using
      norm_hnFiltration_sq_add_two_mul_degree_le (.trans .inl ν) y
  calc b - (∑ w, ‖z w‖) ^ 2 / M
    _ = M⁻¹ * (M * b - (∑ w, ‖z w‖) ^ 2) := by simp [M, field]
    _ ≤ M⁻¹ * (γ - g.degree) := by
        gcongr _ * ?_
        linarith [sq_nonneg (∑ w, ‖z w‖)]
    _ ≤ parabolicDegree (.trans .inr ν) z (M⁻¹ • g) := by
        grw [parabolicDegree, (gradient.mem.degreeLE.smul M⁻¹).degree_le]
        simp [localParabolicDegree_smul_right, ← Finset.mul_sum, mul_sub, γ]

end Mean

section Scale

variable (h : ℝ≥0) (ν : ι ↪ OnePoint K) (z z' : ι → X) (s : OnePoint K)

noncomputable abbrev hnFibreInUnit : X := h⁻¹ • (hnFiltration ν (h • z ·)).fibre s

variable [NeZero h]

theorem dist_hnFibreInUnit_le :
    dist (hnFibreInUnit h ν z s) (hnFibreInUnit h ν z' s) ≤ ∑ i, dist (z i) (z' i) := by
  grw [dist_smul_smul, dist_fibre_hnFiltration_le]
  simp [dist_smul_smul, ← Finset.mul_sum, NeZero.ne]

theorem norm_hnFibreInUnit_le : ‖hnFibreInUnit h ν z s‖ ≤ ∑ i, ‖z i‖ := by
  grw [CatZeroCone.norm_smul, norm_fibre_hnFiltration_le]
  simp [CatZeroCone.norm_smul, ← Finset.mul_sum, NeZero.ne]

variable {h ν z s} {n : X}

theorem sum_inner_le_inner_hnFibreInUnit : ∑ i, ⟪z i, n⟫ ≤ ⟪hnFibreInUnit h ν z s, n⟫ := by
  grw [CatZeroCone.inner_smul_left, ← sum_inner_le_inner_fibre_hnFiltration]
  simp [CatZeroCone.inner_smul_left, ← Finset.mul_sum, NeZero.ne]

theorem hnFibreInUnit_coneAdd_smul (tight : ⟪hnFibreInUnit h ν z s, n⟫ ≤ ∑ i, ⟪z i, n⟫)
    (a : ι → ℝ≥0) :
    hnFibreInUnit h ν (fun i => z i ∔ a i • n) s = hnFibreInUnit h ν z s ∔ (∑ i, a i) • n :=
  eq_coneAdd_sum_smul rfl (dist_hnFibreInUnit_le ..) tight sum_inner_le_inner_hnFibreInUnit

theorem hnFibreInUnit_eq_of_eq_const (const : hnFiltration ν (h • z ·) = .const (h • n)) :
    hnFibreInUnit h ν z s = n := by
  rw [hnFibreInUnit, const, LimitBundleFiltration.fibre_const, inv_smul_smul₀ (NeZero.ne h)]

end Scale

end ParabolicBundle
