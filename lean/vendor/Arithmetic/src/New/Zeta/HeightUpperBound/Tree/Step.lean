module

public import Lib.Polynomial.ProjectiveLine.FourNodes
public import New.Zeta.HeightUpperBound.Tree.FamilyFibre

@[expose] public section

open Function Discrete CatZeroCone ModP ParabolicBundle LimitBundleFiltration
open CenteredFamily LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

section Semistable

variable {K ι : Type} [Field K] [Infinite K] [Fintype ι] {M : RankModule K} {X : Type*}
  [CatZeroCone X] [WeightCone K M X] {m : X} {ν : ι ↪ OnePoint K} {x : ι → X} {w : ι → ℝ≥0}

variable (m ν x w) in

def IsSemistable : Prop := hnFiltration ν (w • x) = const (((∑ v, w v) / 2) • m)

theorem isSemistable_of_eq_smul_coneAdd_smul {y z : X} {α β : ι → ℝ≥0}
    (data : ∀ v, w v • x v = α v • y ∔ β v • z)
    (hα : ∑ v, α v = (∑ v, w v) / 2) (hβ : ∑ v, β v = (∑ v, w v) / 2) :
    IsSemistable (y ∔ z) ν x w := by
  rw [IsSemistable, Pi.smul_def', funext data, hnFiltration_smul_coneAdd_smul, hα, hβ, smul_coneAdd]

variable (half : ∀ v, ⟪x v, m⟫ = ‖m‖ ^ 2 / 2)
include half

theorem sum_inner_eq (c : ℝ≥0) :
    ∑ v, ⟪w v • x v, c • m⟫ = ⟪((∑ v, w v) / 2) • m, c • m⟫ := by
  simp [inner_smul_smul, half, inner_self, ← Finset.sum_mul]
  ring

theorem IsSemistable.coneAdd (start : IsSemistable m ν x w) (c : ι → ℝ≥0) :
    hnFiltration ν (fun v => w v • x v ∔ c v • m) = const (((∑ v, w v) / 2 + ∑ v, c v) • m) := by
  rw [← smul_coneAdd_smul]
  exact hnFiltration_coneAdd_smul_eq_const ν start
    (by simpa only [one_smul] using! (sum_inner_eq half 1).ge) c

theorem IsSemistable.of_coneAdd {n : X}
    (beside : IsSemistable (m ∔ (2 : ℝ≥0) • n) ν (x · ∔ n) w) : IsSemistable m ν x w := by
  refine hnFiltration_eq_const_of_coneAdd_smul ν (a := w) (n := n) ?_
    ((sum_inner_eq half _).trans (inner_self _)).ge
  simpa [IsSemistable, smul_coneAdd, smul_smul, Pi.smul_def'] using beside

end Semistable

variable {κ R : Type} [AddCommGroup R]

def linearForm (v : Option (Fin 3)) : (κ ⊕ κ → R) →+ κ → R where
  toFun Z k := v.elim (Z (.inr k)) ![Z (.inl k), Z (.inl k) + Z (.inr k), Z (.inl k) - Z (.inr k)]
  map_zero' := by fin_cases v <;> simp [Pi.zero_def]
  map_add' Z Z' := by fin_cases v <;> simp [Pi.add_def, add_add_add_comm, add_sub_add_comm]

theorem bijective_linearForms (i : Fin 3) :
    Bijective fun Z : κ ⊕ κ → R => (linearForm none Z, linearForm i Z) := by
  refine bijective_iff_has_inverse.2
    ⟨fun p => Sum.elim (p.2 - linearForm i (Sum.elim 0 p.1)) p.1, fun Z => ?_, fun p => ?_⟩ <;>
  fin_cases i <;> simp [linearForm, funext_iff]

theorem isBalanced_linearForm (v : Option (Fin 3)) :
    IsBalanced (linearForm v : (κ ⊕ κ → R) →+ _) := by
  cases v
  · exact isBalanced_fst.comp (.of_bijective (bijective_linearForms 0))
  · exact isBalanced_snd.comp (.of_bijective (bijective_linearForms _))

def partner (v : Option (Fin 3)) : Option (Fin 3) := v.elim none ![some 0, none, some 0]

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in

theorem linearForm_comp_cubeMod {q : ℕ} (v) :
    linearForm v ∘ cubeMod (κ := κ ⊕ κ) q = cubeMod q ∘ linearForm v := by
  ext Z k
  fin_cases v <;> simp [linearForm, coordMod]

local notation "𝓘" v:max => infoComp _ (linearForm v)

section Cone

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {G : Type} [Fintype G] [AddCommGroup G]

theorem infoComp_add_coneAdd {Δ : Type} [Fintype Δ] [Nonempty Δ] {V E : Δ → G}
    (both : Bijective fun d => (V d, E d)) {g : G → G} {A R : CenteredFamily X G} (linear : A ≤ A)
    (le : LeAlong g (1 ∔ A) R) : letI n := (A.prod R).comap _ (.of_bijective both)
    infoComp X (V + g ∘ E) ∔ n = infoComp X V ∔ n := by
  have hides : A ⊗[g] R = A.prod R :=
    leAlong_iff_comap_shear_prod_eq.1 (.of_le_left (linear.coneAdd_left 1) le)
  have on_pairs := calc 1 ⊗[g] 0 ∔ A.prod R
    _ = (1 ∔ A) ⊗[g] R := by rw [← hides, ← comap_add, prod_add_prod, zero_coneAdd]
    _ = prod 1 0 ∔ A.prod R := by
        rw [leAlong_iff_comap_shear_prod_eq.1 le, prod_add_prod, zero_coneAdd]
  simpa [prod.eq_1 1, one_comap, infoComp_comap] using!
    congr(comap $on_pairs _ (.of_bijective both))

theorem exists_leAlong_two_nsmul {k : ℕ} (x : CenteredFamily X G) [x.IsSelfAbsorbing]
    (fixed : LeAlong (2 ^ k • ·) x (0 : CenteredFamily X G)) :
    ∃ A : CenteredFamily X G, A ≤ A ∧ LeAlong (2 • ·) (x ∔ A) A := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, .zero_left, by simpa [Pi.add_def, two_nsmul] using fixed.add fixed⟩
  | succ k ih =>
    let y := x.restrict (nsmulAddMonoidHom 2 : G →+ G)
    obtain ⟨A, linear, le⟩ :=
      ih y (restrict_leAlong_iff.2 (fixed.congr (by simp [pow_succ, mul_nsmul])))
    have double : LeAlong (2 • ·) x y := leAlong_joinAlong_left
    exact ⟨y ∔ A, IsSelfAbsorbing.le_self.leAlong_coneAdd linear, double.leAlong_coneAdd le⟩

theorem exists_infoComp_linearForm_coneAdd_eq (k : ℕ) :
    ∃ n : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ k)), 𝓘 (some 0) ∔ n = 𝓘 none ∔ n ∧
      𝓘 (some 1) ∔ n = 𝓘 (some 2) ∔ n ∧
      𝓘 none ∔ n ∔ (𝓘 (some 2) ∔ n) = 1 ∔ (2 : ℝ≥0) • n := by
  let G := κ → ZMod (2 ^ k)
  have twice (x z : CenteredFamily X G) : x ∔ z ∔ z = x ∔ (2 : ℝ≥0) • z := by
    simpa [one_add_one_eq_two] using coneAdd_smul_coneAdd_smul x z 1 1
  obtain ⟨A, linear, le⟩ := exists_leAlong_two_nsmul (k := k) ((2 : ℝ≥0) • 1 : CenteredFamily X G)
    (LeAlong.zero.congr fun d => by ext; simp [G, -Nat.cast_pow])
  replace le : LeAlong (2 • ·) (1 ∔ (1 ∔ A)) A := by
    rwa [coneAdd_comm, ← twice, coneAdd_comm, coneAdd_comm A] at le
  have once : 1 ∔ A ≤ 1 ∔ A := one_le_one.leAlong_coneAdd linear
  let V : _ → G := linearForm (κ := κ) none
  let U : _ → G := linearForm (κ := κ) (some 2)
  have coordinates : Bijective fun Z => (V Z, U Z) := bijective_linearForms 2
  let sum (x y : CenteredFamily X G) := (x.prod y).comap _ (.of_bijective coordinates)
  let n := sum A (1 ∔ A)
  refine ⟨n, ?_, ?_, ?_⟩
  ·
    have shift : ⇑(linearForm (some 0)) = V + id ∘ U := by
      ext
      simp [U, V, linearForm]
    rw [shift]
    exact infoComp_add_coneAdd coordinates linear once
  ·
    have shift : ⇑(linearForm (some 1)) = U + (2 • ·) ∘ V := by
      ext
      simp [U, V, G, linearForm, two_mul]
    have swapped := Prod.swap_bijective.comp coordinates
    have n_eq : n = ((1 ∔ A).prod A).comap _ (.of_bijective swapped) := by
      simpa only [n, sum, prod, comap_add, comap_comap] using! coneAdd_comm ..
    rw [shift, n_eq]
    exact infoComp_add_coneAdd swapped once le
  ·
    have on_V : 𝓘 none = sum 1 0 := by simp [sum, prod, one_comap, infoComp_comap, comp_def, V]
    have on_U : 𝓘 (some 2) = sum 0 1 := by simp [sum, prod, one_comap, infoComp_comap, comp_def, U]
    have whole : sum 1 1 = 1 := by simp only [sum, one_prod_one, comap_one _ coordinates]
    rw [on_V, on_U, ← whole]
    simp only [n, sum, ← comap_add, ← comap_smul, prod_add_prod, smul_prod, zero_coneAdd,
      coneAdd_comm (1 ∔ A) (1 ∔ (1 ∔ A)), twice]

end Cone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Δ : Type} [Fintype Δ]
  [Nonempty Δ]

abbrev markedPointFamily (r : ℝ≥0) (Z : Δ → κ ⊕ κ → ℤ)
    (y : Option (Fin 3) → CenteredFamily X Δ) (v : Option (Fin 3)) : CenteredFamily X Δ :=
  r • infoComp X (linearForm v ∘ Z) ∔ (2⁻¹ : ℝ≥0) • y v

namespace HeightBoundParameters

variable (S : HeightBoundParameters L) (r : ℝ≥0) {Z : Δ → κ ⊕ κ → ℤ}
  (y : Option (Fin 3) → CenteredFamily X Δ)

theorem fibre_linearForms (k : ℕ) : S.fibre (fun v => r • 𝓘 v) =
    ((2 * r) • 1 : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ k))) := by
  obtain ⟨n, at_zero, at_one, sum_eq⟩ := exists_infoComp_linearForm_coneAdd_eq (X := X) (κ := κ) k
  set x := 𝓘 none ∔ n
  set y := 𝓘 (some 2) ∔ n
  let c := S.ϖ * r
  have weights (v) : c • (𝓘 v ∔ n) = onAxes c 0 v • x ∔ onAxes 0 c v • y := by
    fin_cases v <;> simp [at_zero, at_one, x, y]
  have slope : (∑ _ : Option (Fin 3), c) / 2 = 2 * c := by
    simp
    ring
  have beside : IsSemistable (x ∔ y) (fourMarkedPoints L) (𝓘 · ∔ n) fun _ => c := by
    refine isSemistable_of_eq_smul_coneAdd_smul weights ?_ ?_ <;> rw [slope] <;>
      simp [Fin.sum_univ_three, two_mul]
  let m : CenteredFamily X (κ ⊕ κ → ZMod (2 ^ k)) := 1
  have half (v) : ⟪𝓘 v, m⟫ = ‖m‖ ^ 2 / 2 := by
    simp [m, inner_infoComp_one, norm_infoComp_sq,
      (isBalanced_linearForm _).entropy_eq, norm_one_sq]
    ring
  have semistable : IsSemistable m (fourMarkedPoints L) (𝓘 ·) fun _ => c :=
    .of_coneAdd half (sum_eq ▸ beside)
  rw [IsSemistable, slope] at semistable
  apply hnFibreInUnit_eq_of_eq_const
  simpa only [smul_smul, mul_left_comm S.ϖ] using! semistable

omit [Fintype κ] [DecidableEq κ] in

theorem _root_.HeightUpperBound.leAlong_markedPointFamily {Γ α : Type} [Fintype Γ] [AddCommGroup Γ]
    {φ : Γ → κ ⊕ κ → ℤ} {f} {e δ : ℝ} (adds : HasSmallCarry e φ f Z) {v} {π : Δ → α}
    (known : (linearForm v ∘ Z).FactorsThrough π) {x : Option (Fin 3) → _} {u}
    (below : LeAlong f (x v) u δ) :
    LeAlong f (markedPointFamily r φ x v) (r • infoComp X π ∔ (2⁻¹ : ℝ≥0) • u)
      (r * (2 * e) + (2⁻¹ : ℝ≥0) * δ) :=
  (((adds.comp _).leAlong_infoComp_of_factorsThrough known).smul_mul r).coneAdd (below.smul_mul _)

omit [Fintype κ] [DecidableEq κ] in

theorem _root_.HeightUpperBound.inner_markedPointFamily_one (v) : ⟪markedPointFamily r Z y v, 1⟫ =
    r * Finset.univ.entropy (linearForm v ∘ Z) + 2⁻¹ * ⟪y v, 1⟫ := by
  simp [inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_infoComp_one, norm_infoComp_sq]

variable (Z) in

theorem exists_leAlong_fibre : ∃ k : ℕ, Z.FactorsThrough (cubeMod (2 ^ k) ∘ Z) ∧
    LeAlong (cubeMod (2 ^ k) ∘ Z) ((2 * r) • 1) (S.fibre (markedPointFamily r Z y)) := by
  obtain ⟨k, known⟩ := exists_factorsThrough_cubeMod Z
  refine ⟨k, known, ?_⟩
  set ψ := cubeMod (2 ^ k) ∘ Z
  have line (v) : LeAlong ψ (𝓘 v) (infoComp X (linearForm v ∘ Z)) := by
    rw [← one_comap (isBalanced_linearForm v)]
    exact (one_leAlong_infoComp (cubeMod (2 ^ k)) _).comap_left _ _
      (congrArg (· ∘ Z) (linearForm_comp_cubeMod v))
  have weight (v) : LeAlong ψ (r • 𝓘 v) (markedPointFamily r Z y v) :=
    ((line v).smul r).coneAdd_right _
  simpa [S.fibre_linearForms] using S.leAlong_fibre weight

variable {q : ℕ} [NeZero q] (x : CenteredFamily X (κ → ZMod q))

abbrev _root_.HeightUpperBound.onPartner (v : Option (Fin 3)) :
    CenteredFamily X (κ ⊕ κ → ZMod q) :=
  x.comap _ (isBalanced_linearForm (partner v))

theorem exists_coneAdd_eq_fibre :
    ∃ z, z ∔ (2 * r) • 1 = S.fibre (markedPointFamily r leastResidue (onPartner x)) :=
  have ⟨_, known, below⟩ := S.exists_leAlong_fibre r leastResidue (onPartner x)
  exists_coneAdd_smul_one_eq <| below.of_factorsThrough fun _ _ same =>
    boxRep_injective _ q (known same)

def step : CenteredFamily X (κ ⊕ κ → ZMod q) := (S.exists_coneAdd_eq_fibre r x).choose

theorem fibre_markedPointFamily :
    S.fibre (markedPointFamily r leastResidue (onPartner x)) = S.step r x ∔ (2 * r) • 1 :=
  (S.exists_coneAdd_eq_fibre r x).choose_spec.symm

end HeightBoundParameters

end HeightUpperBound
