module

public import New.ModP.Family.Lattice
public import New.ModP.CenteredPoint.Main

@[expose] public section

open Discrete CatZeroCone ParabolicBundle RankModule
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {ι Γ Δ : Type} [Fintype ι] [Finite Γ] [Finite Δ] [Nonempty Γ] [Nonempty Δ]
  {E : SampleSpace → Γ}

section Cone

variable {K : Type} [Field K] (ν : ι ↪ OnePoint K) {M : RankModule K} {X : Type*} [CatZeroCone X]
  [EntropyCone X] [WeightCone K M X]

noncomputable instance :
    WeightCone K M (CenteredFamily X Γ) := .comap (isConeEmbedding_apply (uniformVariable Γ))

theorem fibre_hnFiltration_apply_of_isCentered [Infinite K] {x : ι → CenteredFamily X Γ}
    {s : OnePoint K} (smul : ∀ (g : LocalPerm) (z : ι → X),
    g • (hnFiltration ν z).fibre s = (hnFiltration ν (g • z ·)).fibre s)
    [∀ E, IsCentered ((hnFiltration ν (x · E)).fibre s)] (hE : Uniform E) :
    (hnFiltration ν x).fibre s E = (hnFiltration ν (x · E)).fibre s := by
  let f E := (hnFiltration ν (x · E)).fibre s
  have equivariant (g : LocalPerm) {E} (hE : Uniform E) : g • f E = f (g • E) := by
    simp only [f, smul, smul_apply_eq_apply_smul _ g hE]
  let w := mk f equivariant
  have value : w (uniformVariable Γ) = f (uniformVariable Γ) := mk_apply (uniform_uniformVariable Γ)
  have eq : (hnFiltration ν x).fibre s = w :=
    fibre_hnFiltration_comap ν s (isConeEmbedding_apply _) x value
  rw [eq, mk_apply hE]

end Cone

variable {p : ℕ} [Fact p.Prime] (ν : ι ↪ OnePoint 𝔽̄_[p]) {G : GaussianModel 𝔽̄_[p]}
  (x : ι → CenteredFamily G.M.Filtration Γ) (s : OnePoint 𝔽̄_[p])

theorem fibre_hnFiltration_apply (hE : Uniform E) :
    (hnFiltration ν x).fibre s E = (hnFiltration ν (x · E)).fibre s :=
  fibre_hnFiltration_apply_of_isCentered ν
    (fun g _ => isSymmetryAction.fibre (.ofLocalPerm g) ..) hE

local notation "h" z:max => LimitBundleFiltration.fibre (hnFiltration ν z) s

theorem inner_fibre_hnFiltration_one : ⟪h x, 1⟫ = ∑ v, ⟪x v, 1⟫ :=
  inner_one_eq_sum fun _ hE _ =>
    fibre_hnFiltration_apply ν x s hE ▸ sum_inner_le_inner_fibre_hnFiltration ..

variable (z : ι → CenteredFamily G.M.Filtration Δ)

theorem fibre_hnFiltration_apply_coneAdd {D} (hED : Uniform (pair E D)) :
    (h x) E ∔ (h z) D = h fun v => x v E ∔ z v D := by
  rw [fibre_hnFiltration_apply (hE := hED.fst), fibre_hnFiltration_apply (hE := hED.snd)]
  exact .symm <| isSymmetryAction.fibre_hnFiltration_coneAdd hED.independent
    (fun _ => ⟨IsCentered.mem, dependsOnVar _ hED.fst⟩)
    (fun _ => ⟨IsCentered.mem, dependsOnVar _ hED.snd⟩) (fibre_hnFiltration_copy_coneAdd ..)

variable {Γ : Type} [Finite Γ] [AddCommGroup Γ] {x : ι → CenteredFamily G.M.Filtration Γ} {z}

theorem LeAlong.fibre_hnFiltration {ψ : Δ → Γ} (le : ∀ v, LeAlong ψ (x v) (z v)) :
    LeAlong ψ (h x) (h z) := fun E D hED => by
  simp [fibre_hnFiltration_apply_coneAdd, hED, hED.shear ψ, (le _).eq hED]

theorem LeAlong.fibre_hnFiltration_of_embedding {κ : Type} [Fintype κ] (e : κ ↪ ι) {ψ : Δ → Γ}
    {x : κ → CenteredFamily G.M.Filtration Γ} (le : ∀ k, LeAlong ψ (x k) (z (e k))) :
    LeAlong ψ ((hnFiltration (e.trans ν) x).fibre s) (h z) := by
  let x' := Function.extend e x 0
  have zero (v) (off : v ∉ Set.range e) : x' v = 0 := Function.extend_apply' _ _ _ off
  have below (v) : LeAlong ψ (x' v) (z v) := by
    by_cases mem : v ∈ Set.range e
    · obtain ⟨k, rfl⟩ := mem
      simpa only [x', e.injective.extend_apply] using le k
    · exact zero v mem ▸ .zero_left
  simpa only [← hnFiltration_comp_of_eq_zero ν x' e zero, x',
    e.injective.extend_apply] using fibre_hnFiltration ν s below

theorem LeAlong.fibre_hnFiltration_right {ψ : Δ → Γ} {u : CenteredFamily G.M.Filtration Γ} (i : ι)
    (le : LeAlong ψ u (z i)) : LeAlong ψ u (h z) := by
  simpa [hnFiltration_punit] using fibre_hnFiltration_of_embedding ν s (.punit i) fun _ => le

instance [hx : ∀ v, (x v).IsSelfAbsorbing] : (h x).IsSelfAbsorbing where
  le_self := .fibre_hnFiltration ν s fun v => (hx v).le_self
  exists_le := by
    choose ϱ le using fun v => (hx v).exists_le
    exact ⟨∑ v, ϱ v, by simpa [hnFiltration_smul_eq_const_sum_smul] using!
      LeAlong.fibre_hnFiltration ν s le⟩

end ModP.CenteredFamily
