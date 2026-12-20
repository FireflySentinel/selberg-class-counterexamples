module

public import New.ModP.Family.Order
public import New.ModP.CenteredPoint.SelfSimilar

@[expose] public section

open Filter Topology Discrete CatZeroCone ParabolicBundle RankModule GaussianModel
  ValuedModule RealFiltration MetricLattice
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]}

local notation "ι" => PartitionProfile.Symmetry.copy

theorem inner_copy_zero_copy_one_eq_zero {u v} (hu : u ∈ centeredPoints G.filtration)
    (hv : v ∈ centeredPoints G.filtration) : ⟪ι 0 • u, ι 1 • v⟫ = 0 := by
  refine isClosed_singleton.closure_subset
    (map_mem_closure₂ (f := (⟪ι 0 • ·, ι 1 • ·⟫)) (by fun_prop) hu hv ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have cross : ⟪ι 0 • x 1, ι 1 • y 1⟫ + ⟪ι 0 • y 1, ι 1 • x 1⟫ ≤ 0 :=
    hx.isSelfSimilar.inner_copy_add_inner_copy_nonpos hy.isSelfSimilar
      (IsCenteredPath.inner_eq (subset_closure hx) (subset_closure hy))
  exact le_antisymm (by linarith [hy.inner_copy_nonneg hx 1 1]) (hx.inner_copy_nonneg hy 1 1)

noncomputable instance : EntropyCone G.M.Filtration :=
  isSymmetryAction.entropyCone G.filtration_ofCoeffs_add G.norm_sq_eq
    fun _ hu _ => inner_copy_zero_copy_one_eq_zero hu

section Additivity

variable {κ : Type} [Fintype κ] (ν : κ ↪ OnePoint 𝔽̄_[p]) (s : OnePoint 𝔽̄_[p])
  (z z' : κ → G.M.Filtration) [∀ v, IsCentered (z v)] [∀ v, IsCentered (z' v)]

instance : IsCentered ((hnFiltration ν z).fibre s) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ OnePoint 𝔽̄_[p], ∀ i, t i ≠ s ∧ t i ∉ Set.range ν :=
    ((eventually_cofinite_ne s).and
      (Set.finite_range ν).eventually_cofinite_notMem).exists_embedding
  have unmarked (i) : IsCentered ((hnFiltration ν z).fibre (t i)) :=
    ⟨fibre_hnFiltration_mem_centeredPoints_of_notMem (ht i).2 fun _ => IsCentered.mem⟩
  let η (n : ℕ) := meanHNFiltration (fun i : Fin (n ^ 2) => (hnFiltration ν z).fibre (t i))
    (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹
  have interpolated (n) : (η n).fibre s ∈ centeredPoints G.filtration := by
    simp only [η, meanHNFiltration, LimitBundleFiltration.fibre_smul]
    exact isSubcone_centeredPoints.smul_mem _ _
      (fibre_hnFiltration_mem_centeredPoints_of_notMem (by simp [ht]) fun _ => IsCentered.mem)
  have limit : Tendsto (fun n => (η n).fibre s) atTop (𝓝 ((hnFiltration ν z).fibre s)) :=
    ((LimitBundleFiltration.continuous_fibre s).tendsto _).comp
      (tendsto_meanHNFiltration z (ht · |>.2))
  exact ⟨isClosed_closure.mem_of_tendsto limit (.of_forall interpolated)⟩

theorem fibre_hnFiltration_copy_coneAdd :
    letI h (y : κ → G.M.Filtration) := (hnFiltration ν y).fibre s
    (h fun v => ι 0 • z v ∔ ι 1 • z' v) = h (ι 0 • z ·) ∔ h (ι 1 • z' ·) :=
  have orthogonal (u v : G.M.Filtration) [hu : IsCentered u] [hv : IsCentered v] :
      ⟪ι 0 • u, ι 1 • v⟫ = 0 :=
    inner_copy_zero_copy_one_eq_zero hu.mem hv.mem
  fibre_hnFiltration_coneAdd_of_inner_eq_zero _ _ (by simp [orthogonal])
    (by simp [← isSymmetryAction.fibre, orthogonal])

end Additivity

namespace CenteredFamily

variable {Γ : Type} [Finite Γ] [Nonempty Γ] (c : ℝ≥0)
  (x y : CenteredFamily G.M.Filtration Γ) {E : SampleSpace → Γ}

theorem exists_isCenteredPath :
    ∃ z : ℝ≥0 → CenteredFamily G.M.Filtration Γ, z 1 = x ∧ ∀ E, IsCenteredPath (z · E) := by
  obtain ⟨u, fixed, pure⟩ := x
  obtain ⟨z, path, rfl⟩ := mem_centeredPoints_iff.1 pure
  have moved (g : LocalPerm) : IsCenteredPath (g • z ·) := by simpa using path.smul_comp g 1
  have depends (c) : DependsOnVar (z c) (uniformVariable Γ) :=
    fun g hg => (moved g).eq_of_apply_one_eq path (fixed g hg) c
  have isPure (c) : z c ∈ centeredPoints _ :=
    mem_centeredPoints_iff.2 ⟨_, path.smul_comp 1 c, by simp⟩
  refine ⟨fun c => ⟨z c, depends c, isPure c⟩, rfl, fun E => ?_⟩
  unfold toFun
  exact moved _

noncomputable def dilate : CenteredFamily G.M.Filtration Γ := x.exists_isCenteredPath.choose c

@[simp] theorem one_dilate : x.dilate 1 = x := x.exists_isCenteredPath.choose_spec.1

variable (E) in

theorem isCenteredPath_dilate :
    IsCenteredPath (x.dilate · E) := x.exists_isCenteredPath.choose_spec.2 E

variable {x} in

theorem dilate_apply {z} (path : IsCenteredPath z) (eq : x E = z 1) : x.dilate c E = z c :=
  (x.isCenteredPath_dilate E).eq_of_apply_one_eq path (by simpa) c

theorem dilate_one : (1 : CenteredFamily G.M.Filtration Γ).dilate c = c • 1 := ext fun E hE => by
  obtain ⟨g, I, reads⟩ := hE.exists_ker_eq_ker_smul
  have ray : IsCenteredPath (· • info G.M.Filtration E) := by
    rw [info_eq_point reads]
    exact subset_closure (.ray _)
  simpa [hE] using dilate_apply (x := 1) c ray (by simp [hE])

theorem dilate_smul (a : ℝ≥0) : (a • x).dilate c = a • x.dilate c := ext fun E _ => by
  simpa using dilate_apply c ((x.isCenteredPath_dilate E).nnreal_smul a) (by simp)

theorem dilate_dilate (a : ℝ≥0) : (x.dilate a).dilate c = x.dilate (c * a) := ext fun E _ => by
  simpa using dilate_apply c ((x.isCenteredPath_dilate E).smul_comp 1 a) (by simp)

theorem inner_dilate : ⟪x.dilate c, y.dilate c⟫ = c ^ 2 * ⟪x, y⟫ := by
  simpa using (x.isCenteredPath_dilate (uniformVariable Γ)).inner_eq
    (y.isCenteredPath_dilate (uniformVariable Γ)) c

theorem LeAlong.dilate {Γ : Type} [Finite Γ] [AddCommGroup Γ]
    {x y : CenteredFamily G.M.Filtration Γ} (h : x ≤ y) : x.dilate c ≤ y.dilate c := by
  intro E D hED
  have path (L) : IsCenteredPath fun c => x.dilate c L ∔ y.dilate c D :=
    (x.isCenteredPath_dilate L).coneAdd (y.isCenteredPath_dilate D)
  exact dist_le_zero.2 ((path (E + D)).eq_of_apply_one_eq (path E) (by simpa using h hED) c)

end CenteredFamily

end ModP
