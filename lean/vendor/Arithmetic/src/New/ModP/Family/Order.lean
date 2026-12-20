module

public import New.ModP.Family.Basic

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ α : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ]
  {x x' y y' z u : CenteredFamily X Γ} {ϱ : ℝ≥0} {δ δ' : ℝ}

section Nonempty

variable [Nonempty Δ] [Nonempty Θ]

def LeAlong (f : Δ → Γ) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) (δ : ℝ := 0) : Prop :=
  ∀ ⦃E D⦄, Uniform (pair E D) → dist (x (E + f ∘ D) ∔ y D) (x E ∔ y D) ≤ δ

instance : LE (CenteredFamily X Γ) := ⟨(LeAlong (AddMonoidHom.id Γ) · ·)⟩

section Along

variable {f f' : Δ → Γ} {y y' : CenteredFamily X Δ}

omit [Finite Γ] [Finite Δ] [Nonempty Δ] in

theorem isBalanced_shear (f : Δ → Γ) : IsBalanced fun q : Γ × Δ => (q.1 + f q.2, q.2) :=
  .of_bijective (bijective_shear f)

scoped notation:70 x " ⊗[" f "] " y:71 => comap (prod x y) _ (isBalanced_shear f)

theorem shear_pair {E D} (h : Uniform (pair E D)) :
    (x ⊗[f] y) (pair E D) = x (E + f ∘ D) ∔ y D :=
  (comap_apply _ _ _ h).trans (prod_pair (h.shear f))

theorem leAlong_iff_dist : LeAlong f x y δ ↔ dist (x ⊗[f] y) (x.prod y) ≤ δ := by
  have eval {E D} (h : Uniform (pair E D)) :
      dist (x (E + f ∘ D) ∔ y D) (x E ∔ y D) = dist (x ⊗[f] y) (x.prod y) := by
    rw [← dist_apply _ _ (pair E D), shear_pair h, prod_pair h]
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact ⟨fun le => (eval h).ge.trans (le h), fun le _ _ h => (eval h).le.trans le⟩

theorem leAlong_iff_comap_shear_prod_eq : LeAlong f x y ↔ x ⊗[f] y = x.prod y :=
  leAlong_iff_dist.trans dist_le_zero

theorem isClosed_leAlong {τ : Type*} [TopologicalSpace τ] {x : τ → CenteredFamily X Γ}
    {y : τ → CenteredFamily X Δ} (hx : Continuous x) (hy : Continuous y) :
    IsClosed {t | LeAlong f (x t) (y t)} := by
  simp only [leAlong_iff_comap_shear_prod_eq, prod]
  exact isClosed_eq (by fun_prop) (by fun_prop)

namespace LeAlong

theorem eq (h : LeAlong f x y) {E D} (hED : Uniform (pair E D)) : x (E + f ∘ D) ∔ y D = x E ∔ y D :=
  dist_le_zero.1 (h hED)

theorem shear_eq (h : LeAlong (f - f') x y) : x ⊗[f] y = x ⊗[f'] y := by
  conv_rhs => rw [← leAlong_iff_comap_shear_prod_eq.1 h]
  simp [comap_comap, comp_def]

theorem zero : LeAlong 0 x y := fun _ _ _ => by simp

theorem zero_left : LeAlong f 0 y := fun _ _ _ => by simp

theorem sub (h : LeAlong f x y) (h' : LeAlong f' x y) : LeAlong (f - f') x y := by
  have same : x ⊗[f] y = x ⊗[f - f'] y := shear_eq (by rwa [sub_sub_cancel])
  rwa [leAlong_iff_comap_shear_prod_eq, ← same, ← leAlong_iff_comap_shear_prod_eq]

theorem neg (h : LeAlong f x y) : LeAlong (-f) x y := by simpa using zero.sub h

theorem add (h : LeAlong f x y) (h' : LeAlong f' x y) : LeAlong (f + f') x y := by
  simpa using h.sub h'.neg

theorem sum {σ : Type} [Fintype σ] {f : σ → Δ → Γ} (h : ∀ s, LeAlong (f s) x y) :
    LeAlong (∑ s, f s) x y :=
  Finset.sum_induction f (LeAlong · x y) (fun _ _ => add) zero fun s _ => h s

theorem zsmul (h : LeAlong f x y) (m : ℤ) : LeAlong (m • f) x y :=
  (AddSubgroup.ofSub {f | LeAlong f x y} ⟨0, zero⟩ fun _ hf _ hf' => add hf (neg hf')).zsmul_mem h m

section

variable {Γ' : Type} [Finite Γ'] [AddCommGroup Γ'] (h : LeAlong f x y δ)
include h

theorem nonneg : 0 ≤ δ := dist_nonneg.trans (leAlong_iff_dist.1 h)

theorem mono (le : δ ≤ δ') : LeAlong f x y δ' := fun _ _ hED => (h hED).trans le

theorem congr (eq : ∀ d, f d = f' d) : LeAlong f' x y δ := funext eq ▸ h

theorem smul_mul (c : ℝ≥0) : LeAlong f (c • x) (c • y) (c * δ) := fun E D hED => by
  simp only [nnreal_smul_apply, ← smul_coneAdd]
  grw [dist_smul_smul, h hED]

theorem comap {F : Θ → Γ'} {π' : Θ → Δ} (π : Γ' →+ Γ) (hπ : IsBalanced π) (hπ' : IsBalanced π')
    (comm : π ∘ F = f ∘ π') :
    LeAlong F (x.comap π hπ) (y.comap π' hπ') δ := fun E D hED => by
  rw [comap_apply _ _ _ (hED.shear F).fst, comap_apply _ _ _ hED.fst, comap_apply _ _ _ hED.snd,
    map_comp_add, ← comp_assoc, comm]
  exact h (hED.comp (hπ.prodMap hπ'))

theorem comap_right {π : Θ → Δ} (hπ : IsBalanced π) : LeAlong (f ∘ π) x (y.comap π hπ) δ := by
  simpa using h.comap (F := f ∘ π) (.id Γ) isBalanced_id hπ rfl

theorem comap_left {F : Δ → Γ'} (π : Γ' →+ Γ) (hπ : IsBalanced π) (comm : π ∘ F = f) :
    LeAlong F (x.comap π hπ) y δ := by
  simpa using h.comap π hπ isBalanced_id comm

theorem coneAdd (h' : LeAlong f x' y' δ') : LeAlong f (x ∔ x') (y ∔ y') (δ + δ') := by
  rw [leAlong_iff_dist] at *
  grw [← prod_add_prod, comap_add, dist_coneAdd_coneAdd_le, h, h']

theorem leAlong_coneAdd (h' : LeAlong f x' y') : LeAlong f (x ∔ x') (y ∔ y') δ := by
  simpa using h.coneAdd h'

theorem coneAdd_right (y' : CenteredFamily X Δ) : LeAlong f x (y ∔ y') δ := by
  simpa using h.coneAdd zero_left

theorem coneAdd_left (y' : CenteredFamily X Δ) : LeAlong f x (y' ∔ y) δ :=
  coneAdd_comm y y' ▸ h.coneAdd_right y'

theorem prod_fst {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.fst) x (y.prod w) δ := (h.comap_right _).coneAdd_right _

theorem prod_snd {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.snd) x (w.prod y) δ := (h.comap_right _).coneAdd_left _

theorem map {F : Θ → Γ'} {π' : Δ → Θ} (π : Γ →+ Γ') (hπ : IsBalanced π) (hπ' : IsBalanced π')
    (comm : F ∘ π' = π ∘ f) :
    LeAlong F (x.map π hπ) (y.map π' hπ') δ := by
  grw [leAlong_iff_dist, ← map_prod,
    ← map_comap_comm_of_bijective (hf' := hπ.prodMap hπ') _ (isBalanced_shear f)
    (bijective_shear F) (funext (by simpa using congrFun comm.symm)), dist_map_le,
    leAlong_iff_dist.1 h]

theorem map_left (π : Γ →+ Γ') (hπ : IsBalanced π) : LeAlong (π ∘ f) (x.map π hπ) y δ := by
  simpa using h.map π hπ isBalanced_id rfl

end

theorem map_right {f : Θ → Γ} {π : Δ → Θ} {hπ : IsBalanced π} (h : LeAlong (f ∘ π) x y δ) :
    LeAlong f x (y.map π hπ) δ := by
  simpa using h.map (.id Γ) isBalanced_id hπ rfl

theorem add_coneAdd (h : LeAlong f x y) (h' : LeAlong f' x y') : LeAlong (f + f') x (y ∔ y') :=
  (h.coneAdd_right y').add (h'.coneAdd_left y)

theorem coneSum_coneSum {σ : Type} {x : σ → CenteredFamily X Γ} {y : σ → CenteredFamily X Δ}
    (s : Finset σ) (h : ∀ i, LeAlong f (x i) (y i)) : LeAlong f (coneSum s x) (coneSum s y) :=
  coneSum_induction_on₂ (P := fun _ => (LeAlong f · ·)) s zero_left fun i _ _ _ _ _ =>
    (h i).leAlong_coneAdd

theorem smul (h : LeAlong f x y) (c : ℝ≥0) : LeAlong f (c • x) (c • y) := by
  simpa using h.smul_mul c

end LeAlong

end Along

theorem zero_le (x : CenteredFamily X Γ) : 0 ≤ x := .zero_left

theorem one_leAlong_infoComp (κ : α → Γ) (ζ : Θ → α) : LeAlong (κ ∘ ζ) 1 (infoComp X ζ) :=
  fun E D hED => by
    simpa [hED.fst, (hED.shear _).fst, infoComp_apply _ hED.snd] using!
      info_add_comp_coneAdd_info hED.fst (hED.independent.comp id ζ) κ

theorem one_le_one : (1 : CenteredFamily X Γ) ≤ 1 := one_leAlong_infoComp id id

theorem leAlong_const_mul_of_le {q : ℕ} [NeZero q] {x y : CenteredFamily X (ZMod q)} (h : x ≤ y)
    (c : ZMod q) :
    LeAlong (c * ·) x y := by
  simpa [Pi.smul_def] using h.zsmul c.val

@[gcongr] theorem smul_mono {a b : ℝ≥0} (hab : a ≤ b) (h : x ≤ y) : a • x ≤ b • y := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hab
  exact smul_coneAdd_smul a t y ▸ (h.smul a).coneAdd_right _

@[gcongr] theorem coneAdd_le_coneAdd (h : x ≤ y) (h' : x' ≤ y') : x ∔ x' ≤ y ∔ y' :=
  h.leAlong_coneAdd h'

end Nonempty

variable [AddCommGroup Δ] [Nonempty Θ]

section Prod

variable {y : CenteredFamily X Δ} {w : CenteredFamily X Θ} {f : Θ → Γ} {g : Θ → Δ}

theorem LeAlong.prod_left (h : LeAlong f x w) (h' : LeAlong g y w) :
    LeAlong (fun d => (f d, g d)) (x.prod y) w := by
  have left : LeAlong (f ·, 0) (x.prod y) (w ∔ 0) :=
    (h.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (zero.comap_left (.snd Γ Δ) _ rfl)
  have right : LeAlong (0, g ·) (x.prod y) (0 ∔ w) :=
    (zero.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (h'.comap_left (.snd Γ Δ) _ rfl)
  simp only [coneAdd_zero, zero_coneAdd] at left right
  exact (left.add right).congr (by simp)

omit [AddCommGroup Δ] in

theorem LeAlong.prod_right [Nonempty Δ] {y : CenteredFamily X Δ} {g : Δ → Γ} (h : LeAlong g x y)
    (h' : LeAlong f x w) :
    LeAlong (fun d => g d.1 + f d.2) x (y.prod w) :=
  h.prod_fst.add h'.prod_snd

theorem LeAlong.prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {w' : CenteredFamily X Θ'} {g : Θ' → Δ}
    (h : LeAlong f x w) (h' : LeAlong g y w') : LeAlong (Prod.map f g) (x.prod y) (w.prod w') :=
  h.prod_fst.prod_left h'.prod_snd

end Prod

section

variable {y : CenteredFamily X Δ} {z : CenteredFamily X Θ} {g : Δ →+ Γ} {f : Θ → Δ}

abbrev shearHom (g : Δ →+ Γ) : Γ × Δ →+ Γ × Δ := ((AddMonoidHom.id Γ).coprod g).prod (.snd Γ Δ)

theorem LeAlong.shear_left {φ F} (h : LeAlong φ x z) (h' : LeAlong f y z)
    (comm : ∀ a, shearHom g (F a) = (φ a, f a) := by simp) : LeAlong F (x ⊗[g] y) z :=
  (h.prod_left h').comap_left (shearHom g) _ (funext comm)

theorem LeAlong.shear_right {ψ φ F} (h : LeAlong φ y x) (h' : LeAlong f y z)
    (comm : ∀ e d, φ (e + ψ d) + f d = F (e, d) := by simp) :
    LeAlong F y (x ⊗[ψ] z) :=
  ((h.prod_right h').comap_right _).congr fun _ => comm ..

variable (x y) in

noncomputable def meetAlong (g : Δ →+ Γ := by exact .id _) : CenteredFamily X Γ :=
  (x ⊗[g] y).map _ isBalanced_fst

theorem dist_meetAlong_sq_le (x x' : CenteredFamily X Γ) (y y' : CenteredFamily X Δ) :
    dist (x.meetAlong y g) (x'.meetAlong y' g) ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  grw [meetAlong, meetAlong, dist_map_le, dist_comap, dist_prod_sq]

theorem LeAlong.dist_meetAlong_le (h : LeAlong g x y δ) : dist (x.meetAlong y g) x ≤ δ :=
  calc _ = dist (x.meetAlong y g) ((x.prod y).map _ isBalanced_fst) := by rw [map_fst_prod]
    _ ≤ δ := (dist_map_le ..).trans (leAlong_iff_dist.1 h)

theorem LeAlong.meetAlong_eq (h : LeAlong g x y) : x.meetAlong y g = x :=
  dist_le_zero.1 h.dist_meetAlong_le

theorem LeAlong.meetAlong (h : LeAlong f y z) : LeAlong (g ∘ f) (x.meetAlong y g) z :=
  (zero.shear_left h.neg (F := fun a => (g (f a), -f a))).map_left (.fst Γ Δ) _

theorem LeAlong.trans (h : LeAlong g x y) (h' : LeAlong f y z) : LeAlong (g ∘ f) x z :=
  h.meetAlong_eq ▸ h'.meetAlong

end

omit [AddCommGroup Δ] in
@[gcongr] theorem LeAlong.of_le_left {f : Θ → Γ} {w : CenteredFamily X Θ} (h : x ≤ y) :
    LeAlong f y w → LeAlong f x w :=
  LeAlong.trans (g := .id Γ) h

@[gcongr] theorem le_trans (h : x ≤ y) : y ≤ z → x ≤ z := LeAlong.of_le_left h

@[gcongr] theorem le_trans' (h : y ≤ z) : x ≤ y → x ≤ z := (le_trans · h)

theorem leAlong_infoComp (h : x ≤ ϱ • 1) (κ : α → Γ) (ζ : Θ → α) :
    LeAlong (κ ∘ ζ) x (ϱ • infoComp X ζ) :=
  .of_le_left h ((one_leAlong_infoComp κ ζ).smul ϱ)

theorem leAlong_smul_one (h : x ≤ ϱ • 1) (κ : Θ → Γ) : LeAlong κ x (ϱ • 1) :=
  leAlong_infoComp h κ id

section

variable {f : Θ → Γ} {y : CenteredFamily X Θ}

theorem LeAlong.dist_prod_comap_le (hu : LeAlong id u z δ) (hf : IsBalanced f) :
    dist (u ⊗[f] 0 ∔ z.prod 0) (z.prod (u.comap f hf)) ≤ δ := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Θ
  have independent : Uniform (pair (f ∘ D) E) := (hED.comp (isBalanced_id.prodMap hf)).swap
  have absorbed : dist (u (f ∘ D + E) ∔ z E) (u (f ∘ D) ∔ z E) ≤ δ := hu independent
  rw [← dist_apply _ _ (pair E D)]
  simpa [shear_pair hED, prod_pair hED, hED.snd, add_comm E, coneAdd_comm (z E)] using absorbed

theorem LeAlong.inner_le_inner_comap (h : LeAlong f x y) (hu : u ≤ z) (hf : IsBalanced f) :
    ⟪u, x⟫ ≤ ⟪u.comap f hf, y⟫ := by
  have moved : x ⊗[f] y = x.prod y := leAlong_iff_comap_shear_prod_eq.1 h
  have absorbed : u ⊗[f] 0 ∔ z.prod 0 = z.prod (u.comap f hf) :=
    dist_le_zero.1 (hu.dist_prod_comap_le hf)
  have paired := calc ⟪x, u⟫ + ⟪x, z⟫
    _ = ⟪x ⊗[f] y, u ⊗[f] 0⟫ + ⟪x.prod y, z.prod 0⟫ := by simp
    _ ≤ ⟪x.prod y, u ⊗[f] 0 ∔ z.prod 0⟫ := by grw [moved, inner_add_inner_le]
    _ = ⟪x, z⟫ + ⟪y, u.comap f hf⟫ := by rw [absorbed, inner_prod]
  linarith [inner_comm u x, inner_comm y (u.comap f hf)]

end

theorem inner_le_inner_of_le (hu : u ≤ z) (le : x ≤ y) : ⟪u, x⟫ ≤ ⟪u, y⟫ := by
  simpa using le.inner_le_inner_comap hu isBalanced_id

theorem norm_sq_le_inner_of_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ⟪x, y⟫ :=
  inner_self x ▸ inner_le_inner_of_le le le

theorem norm_sq_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  linarith [norm_sq_le_inner_of_le le, two_mul_inner_le x y]

theorem meetAlong_zero : x.meetAlong (0 : CenteredFamily X Γ) = 0 := by
  have below : x.meetAlong 0 ≤ 0 := (zero_le 0).meetAlong
  simpa using norm_sq_le below

theorem LeAlong.norm_le (h : LeAlong id x y δ) : ‖x‖ ≤ ‖y‖ + δ := by
  set m := x.meetAlong y
  have near : dist m x ≤ δ := LeAlong.dist_meetAlong_le (g := .id Γ) h
  have short : dist m (x.meetAlong 0) ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [norm_def] using dist_meetAlong_sq_le (g := .id Γ) x x y 0
  rw [meetAlong_zero] at short
  calc ‖x‖ ≤ dist m x + dist m 0 := dist_triangle_left x 0 m
    _ ≤ ‖y‖ + δ := by linarith [le_of_sq_le_sq short (CatZeroCone.norm_nonneg y)]

namespace LeAlong

variable {p : CenteredFamily X Γ} {θ : ℝ≥0} (h : LeAlong id p (θ • 1) δ)
include h

local notation "𝓘" => (1 : CenteredFamily X Γ)

theorem exchange (le : LeAlong id x y δ') : θ * ⟪x, 𝓘⟫ + ⟪y, p⟫ ≤
    ⟪x, p⟫ + θ * ⟪y, 𝓘⟫ + δ * ‖x.prod y‖ + δ' * ‖(θ • 𝓘).prod p‖ := by
  set n := θ • 𝓘
  let w := x ⊗[id] y
  let v := p ⊗[id] 0 ∔ n.prod 0
  have near : dist v (n.prod p) ≤ δ := by simpa using! h.dist_prod_comap_le isBalanced_id
  have on_pairs : p.prod n ∔ n.prod 0 = p.prod 0 ∔ θ • 1 := by
    rw [← prod_smul_one θ, prod_add_prod, prod_add_prod, coneAdd_comm 0]
  have coordinates : Bijective fun q : Γ × Γ => (q.1 + q.2, q.1) := by
    simpa [comp_def, add_comm] using (bijective_shear (@id Γ)).comp Prod.swap_bijective
  have sum : v ∔ n ⊗[id] 0 = p ⊗[id] 0 ∔ θ • 1 := by
    simpa [v, CenteredFamily.prod, comap_comap, comp_def, comap_one _ coordinates] using
      congr(($on_pairs).comap _ (.of_bijective coordinates))
  have added := calc ⟪w, v⟫ + θ * ⟪x, 𝓘⟫
    _ ≤ ⟪w, p ⊗[id] 0 ∔ θ • 1⟫ := by
        grw [← sum, ← inner_add_inner_le, ← CatZeroCone.inner_smul_right]
        simp [w, n]
    _ = ⟪x, p⟫ + θ * (⟪x, 𝓘⟫ + ⟪y, 𝓘⟫) := by simp [w, inner_add_smul_one]
  calc _ = ⟪x.prod y, n.prod p⟫ := by rw [inner_prod, CatZeroCone.inner_smul_right]
    _ ≤ ⟪w, n.prod p⟫ + δ' * ‖n.prod p‖ := inner_le_inner_add_of_dist_le (leAlong_iff_dist.1 le) _
    _ ≤ ⟪w, v⟫ + δ * ‖x.prod y‖ + δ' * ‖n.prod p‖ := by
        grw [inner_comm, inner_le_inner_add_of_dist_le near, inner_comm, norm_comap]
    _ ≤ _ := by linarith

theorem inner_le_add (y : CenteredFamily X Γ) : ⟪y, p⟫ ≤ θ * ⟪y, 𝓘⟫ + δ * ‖y‖ := by
  simpa [CenteredFamily.prod] using h.exchange (y := y) zero_left

omit h in

theorem inner_one_le (le : LeAlong id x y δ) : ⟪x, 𝓘⟫ ≤ ⟪y, 𝓘⟫ + δ * ‖𝓘‖ := by
  simpa [CenteredFamily.prod] using zero_left.exchange (θ := 1) le

theorem dist_sq_le (le : LeAlong id x p δ) :
    dist x p ^ 2 ≤ 2 * θ * (⟪p, 𝓘⟫ - ⟪x, 𝓘⟫) + 11 * (δ * (‖θ • 𝓘‖ + δ)) := by
  set N := ‖θ • 𝓘‖ + δ
  have nonneg := h.nonneg
  have δ_le : δ ≤ N := le_add_of_nonneg_left (CatZeroCone.norm_nonneg _)
  have p_le : ‖p‖ ≤ N := h.norm_le
  have shorter : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 + 3 * (δ * N) := by
    nlinarith [pow_le_pow_left₀ (CatZeroCone.norm_nonneg x) le.norm_le 2]
  have prod_le (u) : ‖u.prod p‖ ≤ ‖(u : CenteredFamily X Γ)‖ + N := by
    grw [CenteredFamily.prod, norm_coneAdd_le, norm_comap, norm_comap, p_le]
  have exchanged := calc θ * ⟪x, 𝓘⟫ + ⟪p, p⟫ - (⟪x, p⟫ + θ * ⟪p, 𝓘⟫)
    _ ≤ δ * (‖x.prod p‖ + ‖(θ • 𝓘).prod p‖) := by linarith [h.exchange le]
    _ ≤ δ * (N + δ + N + (‖θ • 𝓘‖ + N)) := by grw [prod_le, prod_le, le.norm_le, p_le]
    _ = 4 * (δ * N) := by ring
  linarith [dist_sq_eq x p, inner_self p]

omit h in

theorem norm_coneAdd_sq_le (h : LeAlong id (x ∔ y) (θ • 1) δ) :
    ‖x ∔ y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * θ * ⟪y, 1⟫ + δ ^ 2 := by
  have product : ⟪x, y⟫ + ‖y‖ ^ 2 ≤ θ * ⟪y, 1⟫ + δ * ‖y‖ := by
    grw [← inner_self, inner_comm, inner_add_inner_le, h.inner_le_add]
  linarith [norm_coneAdd_sq x y, sq_nonneg (‖y‖ - δ)]

end LeAlong

end CenteredFamily

export CenteredFamily (LeAlong)

end ModP
