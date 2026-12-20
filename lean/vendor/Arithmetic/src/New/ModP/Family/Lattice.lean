module

public import New.ModP.Family.SubtractInfo

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ]
  {p q u v x y : CenteredFamily X Γ} {w : CenteredFamily X Δ} {θ : ℝ≥0}

class IsSelfAbsorbing (x : CenteredFamily X Γ) : Prop where
  le_self : x ≤ x
  exists_le : ∃ ϱ : ℝ≥0, x ≤ ϱ • 1

attribute [refl] IsSelfAbsorbing.le_self

instance isSelfAbsorbing_zero :
    (0 : CenteredFamily X Γ).IsSelfAbsorbing := ⟨zero_le _, 0, zero_le _⟩

instance isSelfAbsorbing_one : (1 : CenteredFamily X Γ).IsSelfAbsorbing :=
  ⟨one_le_one, 1, by simp [one_le_one]⟩

namespace IsSelfAbsorbing

variable [hx : x.IsSelfAbsorbing]

omit hx in

theorem of_le [hy : y.IsSelfAbsorbing] (self : x ≤ x) (le : x ≤ y) : x.IsSelfAbsorbing :=
  ⟨self, hy.exists_le.imp fun _ => le_trans le⟩

theorem le_coneAdd_self : x ≤ y ∔ x := hx.le_self.coneAdd_left y

instance smul (c : ℝ≥0) : (c • x).IsSelfAbsorbing :=
  ⟨by gcongr, hx.exists_le.elim fun ϱ le => ⟨c * ϱ, by simpa only [mul_smul] using! le.smul c⟩⟩

instance add [hy : y.IsSelfAbsorbing] : (x ∔ y).IsSelfAbsorbing := by
  obtain ⟨⟨ϱ, le⟩, θ, le'⟩ := And.intro hx.exists_le hy.exists_le
  exact ⟨by gcongr, ϱ + θ, by grw [le, le', smul_coneAdd_smul]⟩

instance comap (f : Δ →+ Γ) (hf : IsBalanced f) : (x.comap f hf).IsSelfAbsorbing :=
  ⟨hx.le_self.comap f hf hf rfl, hx.exists_le.imp fun _ le =>
    (leAlong_smul_one le f).comap_left f hf rfl⟩

instance map (f : Γ →+ Δ) (hf : IsBalanced f) : (x.map f hf).IsSelfAbsorbing :=
  ⟨hx.le_self.map f hf hf rfl, hx.exists_le.imp fun _ le => by
    simpa only [map_smul, one_map] using! le.map (F := id) f hf hf rfl⟩

instance prod [w.IsSelfAbsorbing] : (x.prod w).IsSelfAbsorbing :=
  add (hx := comap (.fst Γ Δ) _) (hy := comap (.snd Γ Δ) _)

instance shear [w.IsSelfAbsorbing] (g : Δ →+ Γ) : (x ⊗[g] w).IsSelfAbsorbing :=
  comap (shearHom g) _

instance meetAlong [w.IsSelfAbsorbing] (g : Δ →+ Γ) : (x.meetAlong w g).IsSelfAbsorbing :=
  map (.fst Γ Δ) _

theorem comap_eq_self_of_leAlong {f : Γ → Γ} (h : LeAlong f x x) (hf : IsBalanced f) :
    x.comap f hf = x :=
  eq_of_norm_le_of_sq_le_inner (norm_comap ..).le le_rfl
    (by grw [← h.inner_le_inner_comap hx.le_self hf, inner_self])

@[gcongr] theorem inner_le_inner (le : p ≤ q) : ⟪x, p⟫ ≤ ⟪x, q⟫ := inner_le_inner_of_le le_self le

end IsSelfAbsorbing

open IsSelfAbsorbing

theorem eq_of_le_of_ge (le : x ≤ y) (ge : y ≤ x) : x = y :=
  eq_of_inner_self_le (inner_le_inner_of_le le le) (inner_le_inner_of_le ge ge)

theorem isSubcone_le_self : IsSubcone {u : CenteredFamily X Γ | u ≤ u} where
  isClosed := isClosed_leAlong continuous_id continuous_id
  zero_mem := zero_le _
  smul_mem c _ h := h.smul c
  coneAdd_mem _ h _ := h.leAlong_coneAdd

theorem smul_le_of_forall_lt (le : ∀ a < θ, a • u ≤ x) : θ • u ≤ x := by
  obtain rfl | pos := eq_zero_or_pos θ
  · simp [zero_le]
  have closed : IsClosed {a : ℝ≥0 | a • u ≤ x} := isClosed_leAlong (by fun_prop) continuous_const
  exact closed.closure_subset_iff.2 (show Set.Iio θ ⊆ _ from le) (isLUB_Iio.mem_closure ⟨0, pos⟩)

section Along

variable {Θ : Type} [Finite Θ] [AddCommGroup Θ] {v : CenteredFamily X Θ} {g : Δ →+ Γ}

theorem leAlong_meetAlong {f : Γ →+ Θ} (h : LeAlong f v x) (h' : LeAlong (f ∘ g) v w) :
    LeAlong f v (x.meetAlong w g) :=
  .map_right (h.shear_right h'.neg)

theorem meetAlong_le (h : x ≤ y) : x.meetAlong w g ≤ y :=
  (h.shear_left .zero (F := (·, 0))).map_left (.fst Γ Δ) _

theorem meetAlong_mono {w'} (h : x ≤ y) (h' : w ≤ w') : x.meetAlong w g ≤ y.meetAlong w' g :=
  leAlong_meetAlong (meetAlong_le h) h'.meetAlong

theorem meet_le_left [x.IsSelfAbsorbing] : x.meetAlong w g ≤ x := meetAlong_le le_self

theorem meet_le_right [w.IsSelfAbsorbing] : LeAlong g (x.meetAlong w g) w := le_self.meetAlong

theorem leAlong_of_meetAlong_eq [w.IsSelfAbsorbing] (eq : x.meetAlong w g = x) : LeAlong g x w :=
  eq ▸ meet_le_right

theorem leAlong_meetAlong_iff [x.IsSelfAbsorbing] [w.IsSelfAbsorbing] {f : Γ →+ Θ} :
    LeAlong f v (x.meetAlong w g) ↔ LeAlong f v x ∧ LeAlong (f ∘ g) v w :=
  ⟨fun h => ⟨h.trans meet_le_left, h.trans meet_le_right⟩,
    fun h => leAlong_meetAlong h.1 h.2⟩

variable (x g) in

abbrev kernel : CenteredFamily X Γ := x.meetAlong 0 g

theorem kernel_eq_comap_map [x.IsSelfAbsorbing] {π : Γ →+ Θ} (hπ : IsBalanced π)
    (exact : Exact g π) : x.kernel g = (x.map π hπ).comap π hπ := by
  obtain ⟨σ, lifts⟩ := hπ.surjective.hasRightInverse
  choose q eq using fun e => (exact (e - σ (π e))).1 (by simp [lifts _])
  set k := x.kernel g
  set m := (x.map π hπ).comap π hπ
  have unseen {y} : LeAlong (g ∘ q) k y := meet_le_right.trans .zero_left
  have lifted : LeAlong (σ ∘ π) k x := (meet_le_left.sub unseen).congr (by simp [eq])
  have le : k ≤ m := ((lifted.map_right.comap_right hπ).add unseen).congr (by simp [eq])
  have below : m ≤ x := (le_self.map_left π hπ).comap_left π hπ rfl
  exact eq_of_le_of_ge le
    (leAlong_meetAlong below (LeAlong.zero.comap_left π hπ exact.comp_eq_zero))

end Along

theorem le_of_dist_sq_add_le [y.IsSelfAbsorbing] {s} (le : x ≤ y)
    (nearest : dist x s ^ 2 + dist s (s.meetAlong y) ^ 2 ≤ dist x (s.meetAlong y) ^ 2) : s ≤ y := by
  have near : dist x (s.meetAlong y) ^ 2 ≤ dist x s ^ 2 := by
    simpa [le.meetAlong_eq] using dist_meetAlong_sq_le (g := .id Γ) x s y y
  exact leAlong_of_meetAlong_eq (by simpa [eq_comm] using nearest.trans near)

theorem exists_isGLB {S : Set (CenteredFamily X Γ)} (mem : y ∈ S)
    (self : ∀ v ∈ S, v.IsSelfAbsorbing) : ∃ x, x.IsSelfAbsorbing ∧ IsGLB S x := by
  let C := upperBounds (lowerBounds S)
  have closed : IsClosed C := by
    simpa only [C, upperBounds, Set.ofPred_forall] using!
      isClosed_biInter fun z _ => isClosed_leAlong (f := id) continuous_const continuous_id
  have convex : IsConvex C := fun u hu v hv a b sum z hz => by
    simpa [smul_coneAdd_smul, sum] using! ((hu hz).smul a).leAlong_coneAdd ((hv hz).smul b)
  obtain ⟨x, above, shortest⟩ := convex.exists_nearest closed ⟨y, fun _ hz => hz mem⟩ 0
  have below : x ∈ lowerBounds S := fun v hv =>
    have := self v hv
    have meet : x.meetAlong v ∈ C := fun _ hz => leAlong_meetAlong (above hz) (hz hv)
    le_of_dist_sq_add_le (zero_le v) (shortest _ meet)
  have le_self : x ≤ x := above below
  have := self y mem
  exact ⟨x, .of_le le_self (below mem), below, above⟩

theorem map_fst_coneAdd_prod_zero {u : CenteredFamily X (Γ × Δ)} [u.IsSelfAbsorbing]
    [x.IsSelfAbsorbing] : (u ∔ x.prod 0).map _ isBalanced_fst = u.map _ isBalanced_fst ∔ x := by
  rw [prod, comap_zero, coneAdd_zero]
  exact (isConeEmbedding_comap _ isBalanced_fst).nearest_coneAdd
    ((le_self.map_left (.fst Γ Δ) _).inner_le_inner_comap le_self _)

theorem eq_prod_of_leAlong {u : CenteredFamily X (Γ × Δ)} [u.IsSelfAbsorbing]
    (below : LeAlong (0, ·) u w) (above : LeAlong Prod.snd w u) :
    u = (u.map _ isBalanced_fst).prod w := by
  have second : LeAlong (fun q => (0, q.2)) u u := below.trans (g := .inr Γ Δ) above
  have first : LeAlong (fun q => (q.1, 0)) u u := (le_self.sub second).congr (by simp)
  have marginal : LeAlong (·, 0) u (u.map _ isBalanced_fst) := .map_right first
  exact eq_of_le_of_ge ((marginal.prod_right below).congr (by simp))
    ((le_self.map_left (.fst Γ Δ) _).prod_left above)

section Join

variable {Θ : Type} [Finite Θ] [Nonempty Θ] {g : Δ →+ Γ}
  {z : CenteredFamily X Θ} {φ : Θ → Δ} {ψ : Θ → Γ}

variable (x z ψ) in

def joinAlong : CenteredFamily X Θ := (x ⊗[ψ] z ∔ x.prod 0).map _ isBalanced_snd

variable (x ψ) in

abbrev restrict : CenteredFamily X Θ := x.joinAlong 0 ψ

theorem smul_joinAlong : θ • x.joinAlong z ψ = (θ • x).joinAlong (θ • z) ψ := by
  simp [joinAlong, ← map_smul, smul_coneAdd, ← comap_smul, smul_prod]

theorem LeAlong.dist_joinAlong_sq_le (v : CenteredFamily X Γ) (z : CenteredFamily X Θ) {m y}
    (le : LeAlong ψ m y) :
    dist (v.joinAlong z ψ) y ^ 2 ≤ dist v m ^ 2 + dist z y ^ 2 := by
  have value : (m ⊗[ψ] y ∔ v.prod 0).map _ isBalanced_snd = y := by
    rw [leAlong_iff_comap_shear_prod_eq.1 le, prod_add_prod, map_snd_prod, coneAdd_zero]
  nth_rw 1 [← value]
  grw [joinAlong, dist_map_le, dist_coneAdd_right_le, dist_comap, dist_prod_sq]

theorem LeAlong.dist_joinAlong_le (v : CenteredFamily X Γ) {m y} (le : LeAlong ψ m y) :
    dist (v.joinAlong y ψ) y ≤ dist v m :=
  le_of_sq_le_sq (by simpa using le.dist_joinAlong_sq_le v y) dist_nonneg

theorem norm_restrict_le : ‖x.restrict ψ‖ ≤ ‖x‖ := LeAlong.zero_left.dist_joinAlong_le x

theorem leAlong_joinAlong_left [x.IsSelfAbsorbing] : LeAlong ψ x (x.joinAlong z ψ) :=
  have sheared : LeAlong (fun q => q.1 + ψ q.2) x (x ⊗[ψ] z) := le_self.shear_right .zero
  .map_right ((sheared.add_coneAdd le_self.prod_fst.neg).congr (by simp))

theorem LeAlong.joinAlong_right (h : LeAlong φ w z) : LeAlong φ w (x.joinAlong z ψ) :=
  .map_right (.coneAdd_right (zero.shear_right h) _)

theorem shear_add_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong (fun a => (0, φ a)) (x ⊗[g] w ∔ v.prod 0) z := by
  have fixed : LeAlong (fun a => (0, φ a)) (v.prod 0) 0 := LeAlong.zero.prod_left .zero_left
  simpa using (left.shear_left right (g := g)).leAlong_coneAdd fixed

theorem joinAlong_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong φ (x.joinAlong w g) z :=
  (shear_add_leAlong left right).map_left (.snd Γ Δ) _

variable [hx : x.IsSelfAbsorbing] [hw : w.IsSelfAbsorbing]

omit hx in

theorem le_joinAlong_right : w ≤ x.joinAlong w g := hw.le_self.joinAlong_right

theorem joinAlong_leAlong_iff :
    LeAlong φ (x.joinAlong w g) z ↔ LeAlong (g ∘ φ) x z ∧ LeAlong φ w z :=
  ⟨fun h => ⟨leAlong_joinAlong_left.trans h, .of_le_left le_joinAlong_right h⟩,
    fun h => joinAlong_leAlong h.1 h.2⟩

omit hw in

theorem restrict_leAlong_iff : LeAlong φ (x.restrict g) z ↔ LeAlong (g ∘ φ) x z :=
  joinAlong_leAlong_iff.trans (and_iff_left .zero_left)

omit hw in

theorem restrict_eq_comap (hg : IsBalanced g) : x.restrict g = x.comap g hg :=
  (eq_of_le_of_ge (leAlong_joinAlong_left.comap_left g hg rfl)
    (restrict_leAlong_iff.2 (le_self.comap_right hg))).symm

instance IsSelfAbsorbing.joinAlong : (x.joinAlong w g).IsSelfAbsorbing := .map (.snd Γ Δ) _

local notation "m" x:max w:max => meetAlong x w g
local notation "j" x:max w:max => joinAlong x w g

theorem shear_add_eq_meet_prod_join [v.IsSelfAbsorbing] (le : x ≤ v) :
    x ⊗[g] w ∔ v.prod 0 = (m x w ∔ v).prod (j x w) := by
  set u := x ⊗[g] w ∔ v.prod 0
  have first : u.map _ isBalanced_fst = m x w ∔ v := map_fst_coneAdd_prod_zero
  have below : LeAlong (0, ·) u (j x w) :=
    shear_add_leAlong leAlong_joinAlong_left le_joinAlong_right
  have smaller : x ⊗[g] w ∔ x.prod 0 ≤ u := coneAdd_le_coneAdd le_self (le.prod (zero_le 0))
  exact first ▸ eq_prod_of_leAlong below (smaller.map_left (.snd Γ Δ) _)

variable (x w g) in

theorem norm_meetAlong_sq_add : ‖m x w‖ ^ 2 + ‖j x w‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
  calc _ = dist ((m x w ∔ x).prod (j x w)) (x.prod 0) ^ 2 := by
        rw [dist_prod_sq, dist_coneAdd_self, ← norm_def]
    _ = _ := by
        rw [← shear_add_eq_meet_prod_join le_self, dist_coneAdd_self, norm_comap, norm_prod_sq]

variable (x w g) in

theorem mass_meetAlong_add_mass_joinAlong : ⟪m x w, 1⟫ + ⟪j x w, 1⟫ = ⟪x, 1⟫ + ⟪w, 1⟫ := by
  have split : ⟪(m x w ∔ x).prod (j x w), 1⟫ = ⟪x ⊗[g] w ∔ x.prod 0, 1⟫ := by
    rw [shear_add_eq_meet_prod_join le_self]
  simp only [inner_coneAdd_one, inner_comap_one, inner_prod_one,
    CatZeroCone.inner_zero_left] at split
  linarith

end Join

section Pairs

variable (z : CenteredFamily X (Γ × Δ))

abbrev im : CenteredFamily X Γ := z.restrict (AddMonoidHom.inl Γ Δ)

abbrev ker : CenteredFamily X Δ := z.map (AddMonoidHom.snd Γ Δ) isBalanced_snd

instance [z.IsSelfAbsorbing] : z.ker.IsSelfAbsorbing := .map ..

theorem kernel_inl [z.IsSelfAbsorbing] : z.kernel (.inl Γ Δ) = prod 0 z.ker := by
  simpa [prod] using! kernel_eq_comap_map (π := .snd Γ Δ) isBalanced_snd (Exact.inl_snd (R := ℤ))

end Pairs

variable [hx : x.IsSelfAbsorbing] [hy : y.IsSelfAbsorbing]

theorem inner_add_inner_le_inner_meet_add (left : x ≤ v) (right : y ≤ v) (le : p ≤ q)
    (self : q ≤ q) : ⟪p, x⟫ + ⟪q, y⟫ ≤ ⟪p, x.meetAlong y⟫ + ⟪q, v⟫ := by
  obtain ⟨ϱ, bounded : x ≤ ϱ • 1⟩ := hx.exists_le
  let ι := AddMonoidHom.id Γ
  have split : x ⊗[ι] y ∔ prod (ϱ • 1) 0 = (x.meetAlong y ∔ ϱ • 1).prod (x.joinAlong y ι) :=
    shear_add_eq_meet_prod_join bounded
  have fixed : p ⊗[ι] q = p.prod q := leAlong_iff_comap_shear_prod_eq.1 le
  calc ⟪p, x⟫ + ⟪q, y⟫ = ⟪p.prod q, x ⊗[ι] y⟫ := by rw [← fixed, inner_comap, inner_prod]
    _ ≤ ⟪p, x.meetAlong y⟫ + ⟪q, x.joinAlong y ι⟫ :=
        inner_prod_le_of_add_smul_one_eq (c' := 0) (by simpa using split)
    _ ≤ _ := by grw [inner_le_inner_of_le self (joinAlong_leAlong left right)]

theorem IsSelfAbsorbing.exchange (le : x ≤ y) (le' : p ≤ q) (self : q ≤ q) :
    ⟪p, y⟫ + ⟪q, x⟫ ≤ ⟪p, x⟫ + ⟪q, y⟫ := by
  grw [inner_add_inner_le_inner_meet_add le_self le le' self,
    inner_le_inner_of_le le' meet_le_right]

omit hx in

theorem IsSelfAbsorbing.eq_of_le_of_inner_one_le (le : x ≤ y) (mass : ⟪y, 1⟫ ≤ ⟪x, 1⟫) :
    x = y := by
  obtain ⟨ϱ, bounded⟩ := hy.exists_le
  have rigid := bounded.dist_sq_le le
  grw [mass] at rigid
  simpa using rigid

theorem le_of_inner_le (left : x ≤ v) (right : y ≤ v) (le : ⟪x, v⟫ ≤ ⟪x, y⟫) : x ≤ y := by
  have full : ⟪x, x⟫ ≤ ⟪x, x.meetAlong y⟫ := by
    linarith [inner_add_inner_le_inner_meet_add left right le_self hx.le_self]
  exact leAlong_of_meetAlong_eq (eq_of_inner_self_le (inner_le_inner meet_le_left) full)

end ModP.CenteredFamily
