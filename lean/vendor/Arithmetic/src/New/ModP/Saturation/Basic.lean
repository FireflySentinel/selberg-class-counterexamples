module

public import New.ModP.Saturation.HNFamily
public import New.ModP.Family.Lattice
public import New.ModP.ParabolicBundle.HNFiltration.Basic
public import New.ModP.Plane.Superadditivity

@[expose] public section

open Function Discrete CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]}
  {ι Γ Γ' Δ Δ' : Type} [Fintype ι] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Fintype Δ']
  [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup Δ] [AddCommGroup Δ']
  {ν : OnePoint ι ↪ OnePoint 𝔽̄_[p]} {s : OnePoint 𝔽̄_[p]} {φ : ι → Δ →+ Γ} {ψ : ι → Δ' →+ Γ'}
  {f : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Γ'}
  {u w : CenteredFamily G.M.Filtration Δ} {u' w' : CenteredFamily G.M.Filtration Δ'}

local notation "N" => (Fintype.card ι : ℝ≥0)

variable (φ f u w) in

def translates (v : OnePoint ι) : CenteredFamily G.M.Filtration (Γ × Δ) :=
  v.elim (.prod 0 w) (f ⊗[φ ·] u)

theorem translates_infty_coneAdd (a : ι) :
    translates φ f 0 w ∞ ∔ N • translates φ f 0 w a = N • f ⊗[φ a] w := by
  rw [coneAdd_comm]
  simp [translates, prod, comap_comap, comp_def]

local notation "y[" φ ", " f ", " u ", " w "]" =>
  LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))

theorem fibre_hnFiltration_translates_leAlong {π : Γ' →+ Γ} {χ : Δ' →+ Γ} {g : Δ' →+ Δ}
    (left : LeAlong π f f') (middle : LeAlong g u u') (right : LeAlong g w w')
    (comm : ∀ a d, φ a (g d) + χ d = π (ψ a d)) :
    LeAlong ((π.coprod χ).prod (g.comp (.snd ..))) (y[φ, f, u, w] s) (y[ψ, f', u', w'] s) :=
  .fibre_hnFiltration ν s <| OnePoint.rec (LeAlong.zero_left.prod_left right.prod_snd) fun a =>
    (left.prod middle).comap (shearHom _) _ _ (funext (by simp [← comm, add_comm, add_assoc]))

section Kernel

variable [f.IsSelfAbsorbing] [u.IsSelfAbsorbing] [w.IsSelfAbsorbing]

instance : ∀ v, (translates φ f u w v).IsSelfAbsorbing :=
  OnePoint.rec .prod fun _ => .shear _

local notation "y" => y[φ, f, u, w] s

omit [f.IsSelfAbsorbing] in

theorem le_ker : w ∔ N • u ≤ ker y := by
  have weights : ∀ v, LeAlong Prod.snd (v.elim w fun _ => u) (translates φ f u w v) :=
    OnePoint.rec (le_self (x := w)).prod_snd fun _ => LeAlong.zero.shear_right (le_self (x := u))
  have fibre : LeAlong Prod.snd (w ∔ N • u) y := by
    simpa [fibre_hnFiltration_elim_const] using LeAlong.fibre_hnFiltration ν s weights
  exact .map_right fibre

theorem im_le : im y ≤ N • f := by
  have weights : ∀ v, LeAlong (·, 0) (translates φ f u w v) (v.elim 0 fun _ => f) :=
    OnePoint.rec (.prod_left .zero_left .zero) fun _ => le_self.shear_left .zero
  have fibre : LeAlong (·, 0) y (N • f) := by
    simpa [fibre_hnFiltration_elim_const] using LeAlong.fibre_hnFiltration ν s weights
  exact restrict_leAlong_iff.2 fibre

theorem ker_le_iff_le_im : ker y ≤ w ∔ N • u ↔ N • f ≤ im y := by
  have mass := calc ⟪ker y, 1⟫ + ⟪im y, 1⟫
    _ = ⟪y, 1⟫ := by simpa [kernel_inl] using mass_meetAlong_add_mass_joinAlong y 0 (.inl Γ Δ)
    _ = ⟪w ∔ N • u, 1⟫ + ⟪N • f, 1⟫ := by
      simp [inner_fibre_hnFiltration_one, sum_eq_apply_infty_add_sum, translates,
        inner_coneAdd_one, CatZeroCone.inner_smul_left, add_assoc, add_comm]
  constructor <;> intro le
  · rw [eq_of_le_of_inner_one_le im_le (by linarith [le.inner_one_le])]
  · rw [← eq_of_le_of_inner_one_le le_ker (by linarith [le.inner_one_le])]

end Kernel

theorem norm_fibre_hnFiltration_eq {ν : ι ↪ OnePoint 𝔽̄_[p]}
    {x : ι → CenteredFamily G.M.Filtration Γ} {E} (hE : Uniform E) :
    ‖(hnFiltration ν x).fibre s‖ = ‖hnFiltration ν (x · E)‖ := by
  rw [← norm_apply _ E, fibre_hnFiltration_apply _ _ _ hE, norm_fibre_hnFiltration]

variable (ν φ f w) in

def Saturates : Prop := ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖hnFiltration ν (translates φ f 0 w)‖ ^ 2

variable (s) in

theorem saturates_iff : Saturates ν φ f w ↔ ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y[φ, f, 0, w] s‖ ^ 2 := by
  rw [norm_fibre_hnFiltration_eq (uniform_uniformVariable _), Saturates,
    hnFiltration_comap ν (isConeEmbedding_apply _)]

theorem saturates_iff_apply {E D} (hED : Uniform (pair E D)) : Saturates ν φ f w ↔
    ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖hnFiltration ν (·.elim (w D) fun a => f (E + φ a ∘ D))‖ ^ 2 := by
  rw [saturates_iff ∞, norm_fibre_hnFiltration_eq hED]
  congr! with v
  cases v <;> simp [-comap_apply, translates, prod_pair hED, shear_pair hED]

namespace Saturates

theorem of_leAlong [Nonempty ι] (le : ∀ a, LeAlong (φ a) f w) : Saturates ν φ f (N • w) := by
  have balanced : hnFiltration ν (translates φ f 0 (N • w)) = .const ((N • f).prod (N • w)) :=
    hnFiltration_eq_const_of_balanced ν fun a => (translates_infty_coneAdd a).trans
      (leAlong_iff_comap_shear_prod_eq.1 ((le a).smul N))
  rw [Saturates, balanced, LimitBundleFiltration.norm_const, norm_prod_sq, add_comm]

section Tests

variable [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]

theorem of_le_im (le : N • f ≤ (y[φ, f, 0, w] s).im) : Saturates ν φ f w := by
  set y := y[φ, f, 0, w] s
  have parts : ‖ker y‖ ^ 2 + ‖im y‖ ^ 2 = ‖y‖ ^ 2 := by
    simpa [kernel_inl, norm_prod_sq] using norm_meetAlong_sq_add y 0 (.inl Γ Δ)
  have kernel : w ≤ ker y := by simpa using le_ker (u := 0)
  grw [saturates_iff s, norm_sq_le le, norm_sq_le kernel, parts]

theorem of_ker_le (le : (y[φ, f, 0, w] s).ker ≤ w) : Saturates ν φ f w :=
  of_le_im (ker_le_iff_le_im.1 (by simpa))

end Tests

variable (h : Saturates ν φ f w)
include h

theorem fibre_hnFiltration_eq (a : ι) : y[φ, f, 0, w] (ν a) = N • f ⊗[φ a] w := by
  let H := hnFiltration ν (translates φ f 0 w)
  let m (a) := N • f ⊗[φ a] w
  have long (a) : ‖m a‖ ^ 2 ≤ ‖H‖ ^ 2 := by
    simpa [m, Saturates, norm_prod_sq, add_comm] using h
  have close : N * ‖H‖ ^ 2 + ∑ a : ι, dist (y[φ, f, 0, w] (ν a)) (m a) ^ 2 ≤ ∑ a, ‖m a‖ ^ 2 := by
    simpa only [m, ← translates_infty_coneAdd] using! card_mul_norm_sq_add_sum_dist_sq_le ν _
  grw [long, ← Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)] at close
  simpa using close

theorem dilate (c : ℝ≥0) : Saturates ν φ (f.dilate c) (w.dilate c) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z (v : OnePoint ι) (c) := v.elim (w.dilate c D) fun a => f.dilate c (E + φ a ∘ D)
  have data : ∀ v, IsCenteredPath (z v) :=
    OnePoint.rec (w.isCenteredPath_dilate D) fun _ => f.isCenteredPath_dilate _
  have scaled : ‖hnFiltration ν (z · c)‖ ^ 2 = c ^ 2 * ‖hnFiltration ν (z · 1)‖ ^ 2 := by
    obtain ⟨s, off⟩ := (Set.finite_range ν).exists_notMem
    simpa only [norm_fibre_hnFiltration] using (IsCenteredPath.fibre off data).norm_sq_eq c
  rw [saturates_iff_apply hED] at h ⊢
  calc _ = c ^ 2 * (‖w‖ ^ 2 + ‖N • f‖ ^ 2) := by
        simp only [← dilate_smul, ← inner_self, inner_dilate, mul_add]
    _ ≤ c ^ 2 * ‖hnFiltration ν (z · 1)‖ ^ 2 := by
        simpa [z] using mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := scaled.symm

theorem mono_right [Nonempty ι] {ψ : ι → Δ' →+ Γ} {g : Δ' →+ Δ} [f.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (le : LeAlong g w w') (χ : Δ' →+ Γ := 0)
    (comm : ∀ a d, φ a (g d) + χ d = ψ a d := by simp) : Saturates ν ψ f w' := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  have first : LeAlong ((AddMonoidHom.id Γ).coprod (φ a)) (N • f) (y[φ, f, 0, w] (ν a)) :=
    h.fibre_hnFiltration_eq a ▸ le_self.shear_right .zero
  have larger : LeAlong _ (y[φ, f, 0, w] (ν a)) (y[ψ, f, 0, w'] (ν a)) :=
    fibre_hnFiltration_translates_leAlong (π := .id Γ) le_self .zero_left le comm
  exact of_le_im ((first.trans (larger.trans leAlong_joinAlong_left)).congr (by simp))

theorem ker_leAlong {π : Γ →+ Γ'} {g : Δ →+ Δ'} (left : LeAlong π f' f) (right : LeAlong g w' w)
    (a : ι) (comm : ∀ a d, ψ a (g d) = π (φ a d) := by simp) :
    LeAlong g (y[ψ, f', 0, w'] (ν a)).ker w := by
  have kernel : (y[φ, f, 0, w] (ν a)).ker = w := by
    rw [h.fibre_hnFiltration_eq]
    exact (map_comp_comap isBalanced_snd (isBalanced_shear _)).trans (map_snd_prod ..)
  rw [← kernel]
  exact .map (fibre_hnFiltration_translates_leAlong (χ := 0) left .zero_left right (by simpa))
    _ _ _ rfl

theorem prod [Nonempty ι] {ψ : ι → Δ' →+ Γ} [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (h' : Saturates ν ψ f w') :
    Saturates ν (fun a => (φ a).coprod (ψ a)) f (w.prod w') := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  let k := (y[fun a => (φ a).coprod (ψ a), f, 0, w.prod w'] (ν a)).ker
  have left : LeAlong (AddMonoidHom.inl Δ Δ') k w :=
    h.ker_leAlong le_self (le_self.prod_left .zero) a
  have right : LeAlong (AddMonoidHom.inr Δ Δ') k w' :=
    h'.ker_leAlong le_self (LeAlong.zero.prod_left le_self) a
  exact of_ker_le ((left.prod_right right).congr (by simp))

end Saturates

theorem saturates_iff_of_hasFibres {κ : Type} [Fintype κ] {ν' : OnePoint κ ↪ OnePoint 𝔽̄_[p]}
    {j : κ → ι} {ρ : RationalMap 𝔽̄_[p]} {d m : ℕ}
    (cover : ρ.HasFibres ν' ν (OnePoint.map j) (·.elim d fun _ => m)) :
    Saturates ν' (φ ∘ j) ((m : ℝ≥0) • f) ((d : ℝ≥0) • w) ↔ Saturates ν φ f w := by
  have degree : d = ρ.degree := by
    simpa [sum_eq_apply_infty_add_sum] using cover.sum_eq (·.elim 1 0)
  have card : (Fintype.card κ * m : ℝ≥0) = d * N :=
    NNReal.eq (by simpa [sum_eq_apply_infty_add_sum, degree] using cover.sum_eq (·.elim 0 1))
  let y := y[φ, f, 0, w] (ρ ∞)
  have fibre : (hnFiltration ν' (translates (φ ∘ j) ((m : ℝ≥0) • f) 0 ((d : ℝ≥0) • w))).fibre ∞ =
      (d : ℝ≥0) • y := by
    rw [degree, ← fibre_hnFiltration_pullback _ _ cover]
    congr! with v
    cases v <;> simp [translates, prod, degree]
  calc _ ↔ ‖(d : ℝ≥0) • w‖ ^ 2 + ‖(d : ℝ≥0) • N • f‖ ^ 2 ≤ ‖(d : ℝ≥0) • y‖ ^ 2 := by
        rw [saturates_iff ∞, fibre, smul_smul, card, mul_smul]
    _ ↔ ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        simp only [CatZeroCone.norm_smul (d : ℝ≥0), mul_pow, ← mul_add]
        exact mul_le_mul_iff_right₀ (by positivity [ρ.degree_pos.trans_eq degree.symm])
    _ ↔ _ := (saturates_iff (ρ ∞)).symm

local notation "t" => artinSchreierRoot p

theorem Saturates.fibre_hnFiltration {φ : ZMod p × ZMod p → Δ →+ Γ}
    {n : OnePoint (ZMod p) → CenteredFamily G.M.Filtration Δ}
    (h : ∀ s b, Saturates (primeFieldPoint p) (φ ∘ linearFormThrough s b) f (n s)) :
    Saturates (artinSchreierPoint p) φ f ((hnFiltration (primeFieldPoint p) n).fibre t) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z : Plane.Line (ZMod p) → _ := Sum.elim (n · D) fun v => f (E + φ v ∘ D)
  let T (Q : Plane.Point (ZMod p)) := ‖hnFiltration (primeFieldPoint p) (z ∘ Q.through)‖ ^ 2
  let H := hnFiltration (artinSchreierPoint p)
    (·.elim ((hnFiltration (primeFieldPoint p) (z ∘ .inl)).fibre t) (z ∘ .inr))
  suffices T ∞ + p ^ 4 * ‖f‖ ^ 2 ≤ ‖H‖ ^ 2 by
    rw [saturates_iff_apply hED, norm_fibre_hnFiltration_eq hED.snd,
      fibre_hnFiltration_apply _ _ _ hED.snd]
    simpa [card_eq, CatZeroCone.norm_smul, mul_pow, ← sq, ← pow_mul] using! this
  have long (s b) : ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 ≤ T (.some (s, b)) := by
    have pencil (a) : z (Plane.Point.through (.some (s, b)) a) =
        a.elim (n s D) fun a => f (E + φ (linearFormThrough s b a) ∘ D) := by
      cases a <;> rfl
    simpa [saturates_iff_apply hED, T, pencil, comp_def, CatZeroCone.norm_smul, mul_pow]
      using! h s b
  have points : T ∞ + p * ∑ s, ‖n s‖ ^ 2 + (p + 1) * p * (p ^ 2 * ‖f‖ ^ 2) ≤ ∑ Q, T Q := by
    grw [sum_eq_apply_infty_add_sum T, Fintype.sum_prod_type, ← long]
    simp [card_eq, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc, mul_assoc]
  have lines : ∑ l, ‖z l‖ ^ 2 = ∑ s, ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 := by simp [z, sq (p : ℝ)]
  have plane : ∑ Q, T Q ≤ ‖H‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := sum_norm_hnFiltration_sq_le z
  linear_combination points + plane + p * lines

end ModP.CenteredFamily
