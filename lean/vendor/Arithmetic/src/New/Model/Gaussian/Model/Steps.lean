module

public import New.Foundations.Place.GenericFibre
public import New.Model.Gaussian.LogVolume.Realization

@[expose] public section

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology Discrete
open scoped NNReal

noncomputable section

namespace Gaussian.ConvexLogVolume

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (J : ConvexLogVolume O)

local notation "U" => lattice J
local notation "B" => PlaceModule.ball (placeModule J)

def layers (p : Label) (n : ℕ) : J.placeModule.Sub Unit := layer 0 n (U p)

theorem layer_mem_uIcc (g n) {a b c} (mem : c ∈ segment ℝ a b) :
    J.layers (frame g c) n ∈ Set.uIcc (J.layers (frame g a) n) (J.layers (frame g b) n) := by
  let W (a) := U (frame g a)
  have meet : (W a ⊔ B n Unit) ⊓ (W b ⊔ B n Unit) ≤ W c ⊔ B n Unit := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_natCast, sup_comm] using
      J.sup_inf_sup_le_of_mem_segment g (0, -n) mem
  have join : B 0 Unit ⊓ W c ≤ B 0 Unit ⊓ W a ⊔ B 0 Unit ⊓ W b := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_zero] using
      J.inf_le_inf_sup_inf_of_mem_segment g (0, -0) mem
  have modular (p) : J.layers p n = B 0 Unit ⊓ (U p ⊔ B n Unit) := by simp [layers, layer_eq]
  have sum (p) : J.layers p n = B 0 Unit ⊓ U p ⊔ B n Unit := by simp [layers, layer]
  constructor
  · simpa only [modular, ← inf_inf_distrib_left] using inf_le_inf_left _ meet
  · simpa only [sum, ← sup_sup_distrib_right] using sup_le_sup_right join _

theorem layers_zero (n : ℕ) : J.layers 0 n = B 0 Unit := by
  simpa [J.ball_eq_lattice, Prod.zero_eq_mk] using!
    layer_ball (P := J.placeModule) (ι := Unit) 0 n 0

theorem monotone_layers (x) : Monotone (J.layers ⟨x, ·⟩) :=
  fun _ _ le _ => (isLax_layer ..).monotone (J.lattice_mono x le)

theorem antitone_layers (p) : Antitone fun t : ℝ≥0 => J.layers (t • p) := fun s t le n => by
  obtain ⟨g, a, rfl⟩ := exists_frame p
  let V (a) := J.layers (frame g a) n
  suffices V (t • a) ≤ V (s • a) by simpa only [V, frame_smul]
  have mem : (s : ℝ) • a ∈ segment ℝ 0 ((t : ℝ) • a) := by
    by_cases ht : t = 0
    · have hs : s = 0 := le_antisymm (ht ▸ le) bot_le
      rw [ht, hs]
      refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
      simp
    · have ht0 : 0 < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht
      have hst : (s : ℝ) ≤ (t : ℝ) := le
      refine ⟨1 - (s : ℝ) / t, (s : ℝ) / t, sub_nonneg.mpr ((div_le_one ht0).mpr hst),
        div_nonneg s.2 ht0.le, by ring, ?_⟩
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht0.ne']
  have top : V 0 = B 0 Unit := by
    simpa only [V, Prod.zero_eq_mk, frame_zero] using J.layers_zero n
  calc V (t • a)
    _ ≤ V 0 ⊓ V (t • a) := le_inf ((layer_mem_Icc ..).2.trans top.ge) le_rfl
    _ ≤ V (s • a) := (J.layer_mem_uIcc g n mem).1

def stepLattice (p : Label) : ℕ → J.placeModule.Sub Unit :=
  limUnder atTop fun t : ℝ≥0 => J.layers (t • p)

variable {n : ℕ}

theorem tendsto_layers (p) :
    Tendsto (fun t : ℝ≥0 => J.layers (t • p)) atTop (𝓝 (J.stepLattice p)) :=
  tendsto_nhds_limUnder
    (exists_tendsto_of_mem_Icc (.inr (J.antitone_layers p)) fun _ _ => layer_mem_Icc ..)

theorem stepLattice_smul {c : ℝ≥0} (hc : c ≠ 0) (p) :
    J.stepLattice (c • p) = J.stepLattice p := Tendsto.limUnder_eq <| by
  simpa only [smul_smul, mul_comm c] using!
    (J.tendsto_layers p).comp (tendsto_id.const_mul_atTop hc.bot_lt)

theorem stepLattice_le (p) (t : ℝ≥0) : J.stepLattice p ≤ J.layers (t • p) :=
  (J.antitone_layers p).le_of_tendsto (J.tendsto_layers p) t

theorem le_stepLattice {S x α} (le : ∀ β > α, S ≤ J.stepLattice (x, β)) :
    S ≤ J.stepLattice (x, α) := by
  refine ge_of_tendsto' (J.tendsto_layers _) fun t n => ?_
  have lattice : Continuous fun β => U (t • (x, β)) :=
    (J.continuous_lattice (t • x)).comp (continuous_const_mul (t : ℝ))
  have limit : ContinuousWithinAt (fun β => J.layers (t • (x, β)) n) (Set.Ioi α) α :=
    ((continuous_layer 0 n).comp lattice).continuousWithinAt
  exact ge_of_tendsto limit
    (eventually_nhdsWithin_of_forall fun β lt => (le β lt).trans (J.stepLattice_le _ t) n)

theorem stepLattice_add_mem_uIcc (g a b n) : J.stepLattice (frame g (a + b)) n ∈
    Set.uIcc (J.stepLattice (frame g a) n) (J.stepLattice (frame g b) n) := by
  rw [← J.stepLattice_smul (c := 2⁻¹) (by simp) (frame g (a + b))]
  have between (t : ℝ≥0) : J.layers (t • (2⁻¹ : ℝ≥0) • frame g (a + b)) n ∈
      Set.uIcc (J.layers (t • frame g a) n) (J.layers (t • frame g b) n) := by
    have hseg : t • ((2 : ℝ≥0)⁻¹ • (a + b)) ∈ segment ℝ (t • a) (t • b) := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_add, smul_smul]
      rw [mul_comm (t : ℝ)]
    simpa only [frame_smul] using J.layer_mem_uIcc g n
      (a := t • a) (b := t • b) (c := t • ((2 : ℝ≥0)⁻¹ • (a + b))) hseg
  have limit (p) := (J.tendsto_layers p).apply_nhds n
  constructor
  · exact le_of_tendsto_of_tendsto' ((limit _).inf_nhds (limit _)) (limit _) fun t => (between t).1
  · exact le_of_tendsto_of_tendsto' (limit _) ((limit _).sup_nhds (limit _)) fun t => (between t).2

theorem isRay_stepLattice (p : Label) : IsRay (J.stepLattice p) := fun (s, l) => by
  obtain ⟨x, α⟩ := p
  let V (β) := J.stepLattice (x, β)
  have step (β) : Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * β)) atTop (𝓝 (V β)) :=
    J.tendsto_layers (x, β)
  have raised (y γ) : depthShift (s, l) (J.layers (y, γ)) = J.layers (y, γ + s) := by
    funext n
    rw [depthShift, layers, layer_layer _ le_self_add]
    simp [layers, layer, twist_lattice]
  have limit :
      Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * α + s)) atTop (𝓝 (depthShift (s, l) (V α))) :=
    (((continuous_depthShift _).tendsto _).comp (step α)).congr fun _ => raised ..
  have lower : V α ≤ depthShift (s, l) (V α) := le_of_tendsto_of_tendsto' (step α) limit
    fun t => J.monotone_layers _ (le_add_of_nonneg_right s.cast_nonneg)
  have upper (β) (lt : β > α) : depthShift (s, l) (V α) ≤ V β := by
    have gap : Tendsto (fun t : ℝ≥0 => t * (β - α)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 lt)
    exact le_of_tendsto_of_tendsto limit (step β) <|
      (gap.eventually_ge_atTop s).mono fun t far => J.monotone_layers _ (by linarith)
  exact (J.le_stepLattice upper).antisymm lower

def step (p : Label) : J.placeModule.genericFibre.Sub Unit :=
  ⟨_, J.isRay_stepLattice p⟩

theorem monotone_step (x) : Monotone (J.step ⟨x, ·⟩) := fun _ _ le => ray_le_iff.2 <|
  le_of_tendsto_of_tendsto' (J.tendsto_layers _) (J.tendsto_layers _) fun t =>
    J.monotone_layers _ (smul_le_smul_of_nonneg_left le t.2)

theorem le_step {S x α} (le : ∀ β > α, S ≤ J.step (x, β)) : S ≤ J.step (x, α) :=
  ray_le_iff.2 (J.le_stepLattice fun β lt => ray_le_iff.1 (le β lt))

theorem step_smul (g : PartitionProfile.Symmetry) (p : Label) :
    J.step (g • p) = (J.placeModule.rayAction (J.action g)).app (J.step p) := by
  let a := (J.action g).1
  have moves (t : ℝ≥0) : a.app ∘ J.layers (t • p) = J.layers (t • g • p) := by
    simp [funext_iff, a, layers, app_layer, action_lattice, smul_comm g]
  have limit : Tendsto (fun t : ℝ≥0 => a.app ∘ J.layers (t • p)) atTop
      (𝓝 (a.app ∘ J.stepLattice p)) :=
    ((Pi.continuous_postcomp a.continuous_app).tendsto _).comp (J.tendsto_layers p)
  exact Subtype.ext (limit.congr moves).limUnder_eq

theorem step_add_mem_uIcc (g a b) :
    J.step (frame g (a + b)) ∈ Set.uIcc (J.step (frame g a)) (J.step (frame g b)) :=
  Set.mem_uIcc_of_apply ray_le_iff.symm (forall_and.1 (J.stepLattice_add_mem_uIcc g a b))

theorem one_le_dim_step_add_dim_step (g a) :
    1 ≤ dim (J.step (frame g a)) + dim (J.step (frame g (-a))) := by
  have whole : ⊤ ≤ J.step 0 := ray_le_iff.2 <| ge_of_tendsto' (J.tendsto_layers 0)
    fun t n => by simpa using! (J.layers_zero n).ge
  have spans : J.step 0 ≤ J.step (frame g a) ⊔ J.step (frame g (-a)) := by
    simpa using (J.step_add_mem_uIcc g a (-a)).2
  simpa using
    (val_mono (whole.trans spans)).trans (CompleteMetricLattice.val_sup_le ..)

theorem dim_step_le (x β) : dim (J.step (x, β)) ≤ J.pairLogVolume (x, β + 1) 0 := by
  let S := U (x, β) ⊔ B 1 Unit
  have below : J.stepLattice (x, β) 1 ≤ S := by
    simpa using (J.stepLattice_le _ 1 1).trans (sup_le_sup_right inf_le_right _)
  calc val (J.stepLattice (x, β) 1) + Fintype.card Unit
    _ ≤ val ((J.placeModule.twist (-1)).app S) := by simpa [val_twist] using val_mono below
    _ = val (U (x, β + 1) ⊔ B 0 Unit) := by simp [S, Hom.app_sup, twist_ball, twist_lattice]
    _ = _ := by simp [val_lattice_sup_ball]

theorem pairLogVolume_sub_le (p) (n : ℕ) :
    J.pairLogVolume p 0 - J.pairLogVolume p (-n) ≤ n * (1 - dim (J.step p)) := by
  have le := calc n * (dim (J.step p) - 1)
    _ = val (J.stepLattice p n) := by simpa using! (val_ray (J.step p) n).symm
    _ ≤ val (J.layers p n) := by simpa using val_mono (J.stepLattice_le p 1 n)
    _ = J.pairLogVolume p (-n) - J.pairLogVolume p 0 := by
      simp [layers, val_layer, val_lattice_sup_ball]
  linarith

variable (v : Matrix ρ κ O) (p : κ → Label)

theorem tendsto_conditions {D : J.placeModule.Sub ρ} (deep : B n ρ ≤ D) :
    Tendsto (fun t : ℝ≥0 => (B 0 κ ⊓ .box (U ∘ (t • p))).conditions v D) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v D)) := by
  have box : (Sub.box fun i => J.step (p i)).1 n = .box fun i => J.stepLattice (p i) n :=
    (isLax_ray n).map_box _
  have box' (q : κ → Label) : layer 0 n (.box (U ∘ q)) = .box fun i => J.layers (q i) n :=
    (isLax_layer ..).map_box _
  have limit : Tendsto (fun t : ℝ≥0 => Sub.box fun i => J.layers (t • p i) n) atTop
      (𝓝 (.box fun i => J.stepLattice (p i) n)) :=
    (continuous_box.tendsto _).comp (tendsto_pi_nhds.2 fun _ => (J.tendsto_layers _).apply_nhds n)
  have continuous : Continuous fun X : J.placeModule.Sub κ => X.conditions v D := by
    unfold Sub.conditions
    fun_prop
  have same (X) : (layer 0 n X).conditions v D = (B 0 κ ⊓ X).conditions v D := by
    simp [layer, Sub.conditions, sup_ball_mapSup _ _ deep]
  simpa only [← same, box, box'] using! (continuous.tendsto _).comp limit

theorem _root_.Gaussian.GaussianLogVolume.conditions_ball_smul (J : GaussianLogVolume O) {c : ℝ≥0}
    (pos : 0 < c) (q : ρ → Label) :
    (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ (c • q))) =
      c * (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ q)) := by
  classical
  have labels : Sum.elim (0 : κ → Label) (c • q) = c • Sum.elim (0 : κ → Label) q := by
    simp [funext_iff]
  simp [conditions_ball, labels, J.homogeneous v.bordered_mulVec_surjective c pos, mul_sub,
    Finset.mul_sum, NNReal.smul_def]

theorem _root_.Gaussian.GaussianLogVolume.conditions_mul_depth
    (J : GaussianLogVolume O) {m : ℕ} (ne : m ≠ 0) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 (m * n)).conditions v (J.placeModule.ball (m * n : ℕ) ρ) =
      m * ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) := by
  classical
  let count (n : ℕ) (t : ℝ≥0) :=
    (J.placeModule.ball 0 κ ⊓ .box (J.lattice ∘ (t • p))).conditions v (J.placeModule.ball n ρ)
  have limit (n : ℕ) : Tendsto (count n) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ))) :=
    J.tendsto_conditions v p le_rfl
  have pos : (0 : ℝ≥0) < m := by positivity
  have labels (t : ℝ≥0) : Sum.elim ((m * t) • p) (fun _ : ρ => (0, -(m * n : ℕ))) =
      (m : ℝ≥0) • Sum.elim (t • p) fun _ => (0, -n) := by
    simp [funext_iff, mul_smul, NNReal.smul_def]
  have scale (t) : m * count n t = count (m * n) (m * t) := by
    simp only [count, ball_eq_box (ι := ρ), ball_eq_lattice, Int.cast_natCast, conditions_inf_box,
      labels]
    simp [mul_smul, J.conditions_ball_smul _ pos, mul_sub]
  exact tendsto_nhds_unique ((limit _).comp (tendsto_id.const_mul_atTop pos))
    (((limit n).const_mul _).congr scale)

theorem _root_.Gaussian.GaussianLogVolume.conditions_eq_mul (J : GaussianLogVolume O) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) =
      n * dim ((Sub.box fun i => J.step (p i)).map v) := by
  let A := Sub.box fun i => J.step (p i)
  let count (m : ℕ) := (A.1 m).conditions v (J.placeModule.ball m ρ)
  have linear {m : ℕ} (ne : m ≠ 0) : count m = m * count 1 := by
    simpa only [mul_one] using J.conditions_mul_depth v p ne 1
  have rate : Tendsto (fun m => count m / m) atTop (𝓝 (count 1)) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ne_atTop 0] with m ne
    simp [linear ne, ne]
  have dimension : count 1 = dim (A.map v) := tendsto_nhds_unique rate (tendsto_conditions_div A v)
  obtain rfl | ne := eq_or_ne n 0
  ·
    simpa [two_mul] using J.conditions_mul_depth v p two_ne_zero 0
  · exact (linear ne).trans (congrArg _ dimension)

end Gaussian.ConvexLogVolume
