module

public import New.ModP.Family.Lattice
public import Lib.ValuedLattice.Basic

@[expose] public section

open Function Discrete CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

open CenteredFamily IsSelfAbsorbing

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

variable (X Γ) in

@[ext] structure Indicator where
  family : CenteredFamily X Γ
  protected le_self : family ≤ family
  protected le_one : family ≤ 1
  protected inner_one : ⟪family, 1⟫ = ‖family‖ ^ 2

namespace Indicator

variable {e e' : Indicator X Γ} {w : Indicator X Δ} {g : Δ →+ Γ}

instance : e.family.IsSelfAbsorbing := .of_le e.le_self e.le_one

theorem leAlong_one (f : Δ → Γ) : LeAlong f e.family 1 :=
  .of_le_left e.le_one (one_leAlong_infoComp f id)

theorem joinAlong_le_one : e.family.joinAlong w.family g ≤ 1 :=
  joinAlong_leAlong (leAlong_one _) w.le_one

theorem inner_one_meetAlong_and_joinAlong :
    ⟪e.family.meetAlong w.family g, 1⟫ = ‖e.family.meetAlong w.family g‖ ^ 2 ∧
      ⟪e.family.joinAlong w.family g, 1⟫ = ‖e.family.joinAlong w.family g‖ ^ 2 := by
  set m := e.family.meetAlong w.family g
  set j := e.family.joinAlong w.family g
  have total : ⟪m, 1⟫ + ⟪j, 1⟫ = ‖m‖ ^ 2 + ‖j‖ ^ 2 := by
    rw [mass_meetAlong_add_mass_joinAlong, norm_meetAlong_sq_add, e.inner_one, w.inner_one]
  have meet : ‖m‖ ^ 2 ≤ ⟪m, 1⟫ := norm_sq_le_inner_of_le (meetAlong_le e.le_one)
  have join : ‖j‖ ^ 2 ≤ ⟪j, 1⟫ := norm_sq_le_inner_of_le joinAlong_le_one
  constructor <;> linarith

variable (e w g) in

protected abbrev meetAlong : Indicator X Γ :=
  ⟨e.family.meetAlong w.family g, le_self, meetAlong_le e.le_one,
    inner_one_meetAlong_and_joinAlong.1⟩

variable (e w g) in

protected abbrev joinAlong : Indicator X Δ :=
  ⟨e.family.joinAlong w.family g, le_self, joinAlong_le_one, inner_one_meetAlong_and_joinAlong.2⟩

instance : Lattice (Indicator X Γ) where
  le e e' := e.family ≤ e'.family
  le_refl := Indicator.le_self
  le_trans _ _ _ := CenteredFamily.le_trans
  le_antisymm _ _ le ge := Indicator.ext (eq_of_le_of_ge le ge)
  sup e e' := e.joinAlong e' (.id Γ)
  le_sup_left _ _ := leAlong_joinAlong_left
  le_sup_right _ _ := le_joinAlong_right
  sup_le _ _ _ := joinAlong_leAlong
  inf e e' := e.meetAlong e' (.id Γ)
  inf_le_left _ _ := meet_le_left
  inf_le_right _ _ := meet_le_right
  le_inf _ _ _ h h' := leAlong_meetAlong h h'

instance : BoundedOrder (Indicator X Γ) where
  top := ⟨1, le_self, le_self, inner_self _⟩
  le_top := Indicator.le_one
  bot := ⟨0, le_self, CenteredFamily.zero_le _, by simp⟩
  bot_le _ := CenteredFamily.zero_le _

@[gcongr] theorem family_mono (le : e ≤ e') : e.family ≤ e'.family := le

@[simp] theorem family_top : (⊤ : Indicator X Γ).family = 1 := rfl

@[simp] theorem family_bot : (⊥ : Indicator X Γ).family = 0 := rfl

instance : ValuedLattice (Indicator X Γ) where
  val e := ⟪e.family, 1⟫
  val_sup_add_val_inf e e' :=
    (add_comm ..).trans (mass_meetAlong_add_mass_joinAlong e.family e'.family _)
  val_mono _ _ le := by simpa using LeAlong.inner_one_le le

theorem val_eq_norm_sq : val e = ‖e.family‖ ^ 2 := e.inner_one

theorem inner_family_one : ⟪e.family, 1⟫ = val e := rfl

theorem inner_family : ⟪e.family, e'.family⟫ = val (e ⊓ e') := by
  refine le_antisymm ?_ ?_
  ·
    have super : ⟪e.family, e.family⟫ + ⟪e.family, e'.family⟫ ≤
        ⟪e.family, (e ⊓ e').family⟫ + ⟪e.family, 1⟫ :=
      inner_add_inner_le_inner_meet_add e.le_one e'.le_one le_self le_self
    rw [inner_self, ← val_eq_norm_sq, inner_family_one, add_comm, add_le_add_iff_right] at super
    grw [super, inner_comm, e.le_one, inner_family_one]
  ·
    grw [val_eq_norm_sq, norm_sq_le_inner_of_le (family_mono inf_le_left), inner_comm,
      inf_le_right]

theorem dist_family_sq : dist e.family e'.family ^ 2 = relVal e e' + relVal e' e := by
  rw [dist_sq_eq, inner_family, ← val_eq_norm_sq, ← val_eq_norm_sq, relVal, relVal,
    inf_comm e']
  ring

instance : MetricLattice (Indicator X Γ) where
  dist e e' := dist e.family e'.family ^ 2
  dist_self := by simp
  dist_comm := by simp [dist_comm]
  dist_triangle a b c := by
    simp only [dist_family_sq]
    linarith [relVal_triangle a b c, relVal_triangle c b a]
  eq_of_dist_eq_zero zero := Indicator.ext (by simpa using zero)
  dist_eq a b := by
    rw [dist_family_sq, relVal_eq_val_sup_sub, relVal, inf_comm]
    ring

theorem isUniformEmbedding_family : IsUniformEmbedding (family : Indicator X Γ → _) :=
  Metric.isUniformEmbedding_iff'.2
    ⟨fun ε pos => ⟨ε ^ 2, by positivity, fun lt => lt_of_pow_lt_pow_left₀ 2 pos.le lt⟩,
      fun δ pos => ⟨√δ, by positivity, fun lt => (Real.lt_sqrt dist_nonneg).1 lt⟩⟩

instance : CompleteSpace (Indicator X Γ) := by
  refine isUniformEmbedding_family.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have range_eq : Set.range (family : Indicator X Γ → _) =
      {x | x ≤ x} ∩ {x | x ≤ 1} ∩ {x | ⟪x, 1⟫ = ‖x‖ ^ 2} :=
    Set.ext fun x => ⟨fun ⟨e, eq⟩ => eq ▸ ⟨⟨e.le_self, e.le_one⟩, e.inner_one⟩,
      fun ⟨⟨self, le⟩, mass⟩ => ⟨⟨x, self, le, mass⟩, rfl⟩⟩
  rw [range_eq]
  refine .inter (isSubcone_le_self.isClosed.inter ?_) (isClosed_eq (by fun_prop) (by fun_prop))
  exact isClosed_leAlong continuous_id continuous_const

instance : CompleteMetricLattice (Indicator X Γ) where
  val_bot := inner_zero_left _

variable (e g) in

def restrict : Indicator X Δ := e.joinAlong ⊥ g

variable (w g) in

def preimage : Indicator X Γ := .meetAlong ⊤ w g

theorem restrict_le_iff : e.restrict g ≤ w ↔ LeAlong g e.family w.family := restrict_leAlong_iff

theorem le_preimage_iff : e ≤ w.preimage g ↔ LeAlong g e.family w.family :=
  (leAlong_meetAlong_iff (f := .id Γ)).trans (and_iff_right e.le_one)

variable (X g) in

theorem gc_restrict_preimage :
    GaloisConnection (restrict · g : Indicator X Γ → _) (preimage · g) :=
  fun _ _ => restrict_le_iff.trans le_preimage_iff.symm

variable (e g) in

protected abbrev kernel : Indicator X Γ := e ⊓ preimage ⊥ g

theorem le_kernel_iff : e' ≤ e.kernel g ↔ e' ≤ e ∧ e'.restrict g = ⊥ := by
  rw [le_inf_iff, ← gc_restrict_preimage X g, le_bot_iff]

@[simp] theorem restrict_kernel : (e.kernel g).restrict g = ⊥ := (le_kernel_iff.1 le_rfl).2

@[gcongr] theorem restrict_mono (le : e ≤ e') : e.restrict g ≤ e'.restrict g :=
  (gc_restrict_preimage X g).monotone_l le

theorem restrict_sup : (e ⊔ e').restrict g = e.restrict g ⊔ e'.restrict g :=
  (gc_restrict_preimage X g).l_sup

theorem restrict_restrict (f : Θ →+ Δ) : (e.restrict g).restrict f = e.restrict (g.comp f) :=
  eq_of_forall_ge_iff fun _ =>
    (restrict_le_iff.trans restrict_leAlong_iff).trans restrict_le_iff.symm

@[simp] theorem restrict_id : e.restrict (.id Γ) = e :=
  eq_of_forall_ge_iff fun _ => restrict_le_iff

theorem restrict_eq_bot (zero : ∀ d, g d = 0) : e.restrict g = ⊥ :=
  bot_unique (restrict_le_iff.2 (LeAlong.zero.congr fun d => (zero d).symm))

variable (e g) in

theorem val_kernel_add : val (e.kernel g) + val (e.restrict g) = val e := by
  have kernel : e.kernel g = e.meetAlong ⊥ g := eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, le_preimage_iff]
    exact (leAlong_meetAlong_iff (f := .id Γ)).symm
  simpa [kernel] using! mass_meetAlong_add_mass_joinAlong e.family 0 g

theorem continuous_restrict : Continuous (restrict · g : Indicator X Γ → _) := by
  refine LipschitzWith.continuous <| .mk_one fun a b =>
    dist_apply_le_of_val_sub_le (fun _ _ => restrict_mono) ?_
  have kernel_le : val ((a ⊓ b).kernel g) ≤ val ((a ⊔ b).kernel g) :=
    val_mono (inf_le_inf_right _ inf_le_sup)
  linarith [val_kernel_add (a ⊔ b) g, val_kernel_add (a ⊓ b) g]

theorem restrict_inf (kernel : preimage ⊥ g ≤ e') :
    (e ⊓ e').restrict g = e.restrict g ⊓ e'.restrict g := by
  have meet : val (e.kernel g) + val ((e ⊓ e').restrict g) = val (e ⊓ e') := by
    simpa only [inf_assoc, inf_of_le_right kernel] using val_kernel_add (e ⊓ e') g
  have join : val (e'.kernel g) + val (e.restrict g ⊔ e'.restrict g) = val (e ⊔ e') := by
    simpa only [restrict_sup, inf_of_le_right kernel, inf_of_le_right (le_sup_of_le_right kernel)]
      using val_kernel_add (e ⊔ e') g
  refine eq_of_le_of_val_le ((gc_restrict_preimage X g).monotone_l.map_inf_le ..) ?_
  linarith [val_kernel_add e g, val_kernel_add e' g, val_sup_add_val_inf e e',
    val_sup_add_val_inf (e.restrict g) (e'.restrict g)]

abbrev im (U : Indicator X (Γ × Δ)) : Indicator X Γ := U.restrict (.inl Γ Δ)

abbrev ker (U : Indicator X (Γ × Δ)) : Indicator X Δ :=
  (U.kernel (.inl Γ Δ)).restrict (.inr Γ Δ)

theorem im_inf_im_le_ker_sup_ker {U V A B : Indicator X (Γ × Γ)}
    (left : A ≤ U) (right : A ≤ V) (left' : B.restrict (shearHom (.id Γ)) ≤ U) (right' : B ≤ V) :
    A.im ⊓ B.im ≤ U.ker ⊔ V.ker := by
  have gc := gc_restrict_preimage X (.inl Γ Γ)
  let K : Indicator X (Γ × Γ) := preimage ⊥ (.inl Γ Γ)
  let C := B ⊓ (K ⊔ A)
  let W := V ⊓ K ⊔ U
  have pair := calc C
    _ ≤ V ⊓ (K ⊔ A) := inf_le_inf_right _ right'
    _ = V ⊓ K ⊔ A := (inf_sup_assoc_of_le _ right).symm
    _ ≤ W := sup_le_sup_left left _
  have sheared : C.restrict (shearHom (.id Γ)) ≤ W :=
    le_sup_of_le_right ((restrict_mono inf_le_left).trans left')
  let δ := (AddMonoidHom.inl Γ Γ).comp (.snd Γ Γ)
  have difference : C.restrict δ ≤ W := by
    have absorbed : LeAlong (⇑(shearHom (.id Γ)) - id) C.family W.family :=
      (restrict_le_iff.1 sheared).sub pair
    exact restrict_le_iff.2 (absorbed.congr (by simp [δ]))
  have killed : C.restrict δ ≤ K :=
    gc.le_u (by rw [restrict_restrict, restrict_eq_bot (by simp [δ])])
  have im_sup : (K ⊔ A).im = A.im := by rw [im, restrict_sup, gc.l_u_bot, bot_sup_eq]
  calc A.im ⊓ B.im = B.im ⊓ (K ⊔ A).im := by rw [im_sup, inf_comm]
    _ = C.im := (restrict_inf le_sup_left).symm
    _ = (C.restrict δ).restrict (.inr Γ Γ) := (restrict_restrict (g := δ) (.inr Γ Γ)).symm
    _ ≤ (W ⊓ K).restrict (.inr Γ Γ) := restrict_mono (le_inf difference killed)
    _ = (U ⊓ K ⊔ V ⊓ K).restrict (.inr Γ Γ) := by
        rw [sup_inf_assoc_of_le _ inf_le_right, sup_comm]
    _ = U.ker ⊔ V.ker := restrict_sup

scoped notation:73 k:74 " ⋆ " e:73 => Indicator.restrict e (nsmulAddMonoidHom k)

@[simp] theorem restrict_nsmul_one : 1 ⋆ e = e := by
  rw [show nsmulAddMonoidHom 1 = AddMonoidHom.id Γ by ext; simp, restrict_id]

theorem restrict_nsmul_restrict_nsmul (k l : ℕ) : l ⋆ k ⋆ e = (k * l) ⋆ e := by
  rw [restrict_restrict]
  congr 1
  ext
  simp [mul_smul]

theorem restrict_nsmul_le (k : ℕ) : k ⋆ e ≤ e :=
  restrict_le_iff.2 ((le_self.zsmul k).congr (by simp))

theorem val_restrict (hg : IsBalanced g) : val (e.restrict g) = val e := by
  simp only [val_eq_norm_sq, restrict, family_bot, restrict_eq_comap hg, norm_comap]

end Indicator

end ModP
