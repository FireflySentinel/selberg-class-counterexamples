module

public import New.ModP.Family.Order

@[expose] public section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [Nonempty Δ] {θ : ℝ≥0}

variable [AddCommGroup Γ] {x : CenteredFamily X Γ} {y : CenteredFamily X Δ} {f : Δ → Γ}
  {M : Type} [Finite M] [AddCommGroup M]

theorem LeAlong.of_add_smul_one {δ : ℝ} (h : LeAlong f (x ∔ θ • 1) (y ∔ θ • 1) δ) :
    LeAlong f x y δ := by
  rwa [leAlong_iff_dist, ← prod_add_prod, prod_smul_one, comap_add, comap_smul,
    comap_one _ (bijective_shear f),
    dist_add_smul_one, ← leAlong_iff_dist] at h

theorem LeAlong.prodMk {f' : Δ → M} (h : LeAlong f (θ • 1) y) (h' : LeAlong f' (θ • 1) y) :
    LeAlong (fun d => (f d, f' d)) (θ • 1) y := by
  simpa only [prod_smul_one] using! h.prod_left h'

section

variable (h : LeAlong f (θ • 1) y)
include h

theorem LeAlong.comap_perm_prod_eq (κ : Γ → Equiv.Perm M) :
    (CenteredFamily.prod (θ • 1) y).comap _
      (.of_bijective (Equiv.prodCongrLeft (κ ∘ f)).bijective) = .prod (θ • 1) y := by
  have reindex : Bijective fun p : (Γ → M) × Γ => (fun c => p.1 (c + p.2), p.2) :=
    (Equiv.prodCongrLeft fun a => (Equiv.addRight a).symm.arrowCongr (.refl M)).bijective
  let read (p : (Γ → M) × Γ) := p.1 (0 + p.2)
  have entry : IsBalanced read :=
    ((isBalanced_eval 0).comp isBalanced_fst).comp (.of_bijective reindex)
  let w := (θ • 1 : CenteredFamily X ((Γ → M) × Γ)).prod y
  have pushed : w.map _ (entry.prodMap isBalanced_id) = .prod (θ • 1) y := by
    rw [map_prod entry isBalanced_id, map_id, map_smul, one_map]
  let shift (g : Δ → Γ) (q : ((Γ → M) × Γ) × Δ) := (q.1 + (0, g q.2), q.2)
  have index {g} (h : LeAlong g (θ • 1) y) :
      w.comap (shift g) (isBalanced_shear (0, g ·)) = w :=
    leAlong_iff_comap_shear_prod_eq.1 ((zero (Γ := Γ → M)).prodMk h)
  let τ : Equiv.Perm ((Γ → M) × Γ) := .prodCongrLeft fun a => .piCongrRight (κ <| · - a)
  have permutes : IsBalanced τ := .of_bijective τ.bijective
  have table := calc w.comap _ (permutes.prodMap isBalanced_id)
    _ = (θ • (1 : CenteredFamily X _).comap τ permutes).prod y := by
      simp [w, CenteredFamily.prod, comap_comap, comp_def]
    _ = w := by rw [comap_one _ τ.bijective]
  let u := shift f ∘ Prod.map τ id ∘ shift (-f)
  have hu : IsBalanced u := (isBalanced_shear (0, f ·)).comp <|
    (permutes.prodMap isBalanced_id).comp (isBalanced_shear (0, (-f) ·))
  have fixed : w.comap u hu = w := by
    conv_rhs => rw [← index h.neg, ← table, ← index h, comap_comap, comap_comap]
  have cover : Prod.map read id ∘ u = Equiv.prodCongrLeft (κ ∘ f) ∘ Prod.map read id :=
    funext (by simp [read, u, shift, τ])
  rw [← pushed, ← map_comap_comm_of_bijective _ hu (Equiv.bijective _) cover, fixed]

theorem LeAlong.of_factorsThrough {ψ : Δ → M} (known : ψ.FactorsThrough f) :
    LeAlong ψ (θ • 1) y := by
  obtain ⟨κ, rfl⟩ := (factorsThrough_iff ψ).1 known
  exact leAlong_iff_comap_shear_prod_eq.2 (h.comap_perm_prod_eq (.addRight ∘ κ))

end

theorem LeAlong.coneAdd_smul_info_eq {y : CenteredFamily X Γ} (above : θ • 1 ≤ y)
    {A A' : SampleSpace → M} {D} (hA : Uniform (pair A D)) (hA' : Uniform (pair A' D))
    (known : A'.FactorsThrough (pair A D)) :
    y D ∔ θ • info X A' = y D ∔ θ • info X A := by
  obtain ⟨ψ, rfl⟩ := (factorsThrough_iff _).1 known
  have onto : Surjective fun q => (ψ q, q.2) := .of_comp hA'.surjective
  have permutes (d) : Bijective (ψ ⟨·, d⟩) :=
    Finite.surjective_iff_bijective.1 fun a => by simpa using onto (a, d)
  let w : CenteredFamily X (M × Γ) := .prod (θ • 1) y
  have value {A} (hA : Uniform (pair A D)) : y D ∔ θ • info X A = w (pair A D) := by
    simp [w, prod_pair hA, hA.fst, coneAdd_comm]
  have invariant : w.comap (fun q => (ψ q, q.2)) _ = w :=
    above.comap_perm_prod_eq fun d => .ofBijective _ (permutes d)
  rw [value hA, value hA']
  exact (comap_apply _ _ _ hA).symm.trans congr($invariant _)

theorem exists_coneAdd_smul_one_eq {y : CenteredFamily X Γ} (above : θ • 1 ≤ y) :
    ∃ z, z ∔ θ • 1 = y := by
  let n (L) := θ • info X (pattern L)
  let o (L) := θ • EntropyCone.point X (.block (-1) L)
  have opposite (L) : IsOpposite (o L) (n L) := (isOpposite_block L).symm.smul θ
  have splits {L} {v : X} [IsCentered v] (hv : DependsOnVar v (pattern L)) : Splits (o L) (n L) v :=
    ((isOpposite_block L).splits_of_nonneg <| neg_le_iff_add_nonneg'.1 <|
      hv.neg_inner_info_le_inner_block (dependsOnFinite_pattern L) L).symm.smul_pair θ θ
  obtain ⟨I, -, D, hD, word_eq : Setoid.ker D = .ker (pattern I)⟩ :=
    exists_uniform_ker_eq_ker_pattern Γ ∅
  have on_I : DependsOnVar (y D) (pattern I) := (y.dependsOnVar hD).mono word_eq.ge
  suffices DependsOnVar (y D ∔ o I) D by
    obtain ⟨c, eq : c D = y D ∔ o I⟩ := exists_apply_eq_of_dependsOnVar hD this
    have restored : y D ∔ o I ∔ n I = y D := (splits on_I).coneAdd_coneAdd_eq_self (opposite I)
    exact ⟨c, eq_of_apply_eq D (by simpa [eq, hD, info_congr word_eq] using restored)⟩
  intro g (fixes : g • D = D)
  obtain ⟨J, disjoint, hg⟩ : ∃ J, Disjoint J I ∧ g.1 ∈ localPermsOn (J ∪ I) :=
    have ⟨T, large⟩ := g.eventually_mem_localPermsOn.exists_forall_of_atTop
    ⟨T \ I, Finset.sdiff_disjoint, large _ (by simp)⟩
  have terms : Splits (y D) (n J) (o (J ∪ I)) := .of_isOpposite (opposite _)
    (splits (on_I.mono (.pattern_mono .rfl (by simp))))
    (splits ((dependsOnVar_info.nnreal_smul θ).mono (.pattern_mono .rfl (by simp))))
  have split : y D ∔ o I = y D ∔ n J ∔ o (J ∪ I) := by
    rw [terms.coneAdd_assoc, ← smul_coneAdd, ← block_neg_eq_coneAdd disjoint]
  have fixed_block : g • o (J ∪ I) = o (J ∪ I) := by
    rw [smul_comm, EntropyCone.smul_point, PartitionProfile.smul_block hg]
  suffices g • (y D ∔ n J) = y D ∔ n J by rw [split, group_smul_coneAdd, this, fixed_block]
  let A := pattern J
  have hA : Uniform (pair A D) :=
    ((independent_pattern disjoint).mono .rfl word_eq.ge).uniform_pair (uniform_pattern J) hD
  have whole : (pattern (J ∪ I)).FactorsThrough (pair A D) := fun ω ω' eq => by
    have same : pattern I ω = pattern I ω' := word_eq.le (congrArg Prod.snd eq)
    simp_all [A, funext_iff, pattern, or_imp]
  have known : (g • A).FactorsThrough (pair A D) := fun _ _ eq =>
    factorsThrough_smul hg (.pattern_mono .rfl (by simp)) (whole eq)
  have moved : Uniform (pair (g • A) D) := fixes ▸ hA.smul g
  calc g • (y D ∔ θ • info X A)
    _ = y D ∔ θ • info X (g • A) := by
      rw [group_smul_coneAdd, smul_apply_eq_apply_smul _ g hD, fixes, smul_comm,
        smul_info _ hA.fst.dependsOnFinite]
    _ = y D ∔ θ • info X A := above.coneAdd_smul_info_eq hA moved known

end ModP.CenteredFamily
