module

public import New.Model.Gaussian.Profile.Basic

@[expose] public section

open Finset Filter Function
open scoped NNReal

noncomputable section

namespace Discrete

variable (e : ℕ ↪ ℕ) (a : Fin 2) {J D : Finset Site}

def relabelSite : Site ↪ Site := .prodMap (.refl _) e

def relabel (ω : SampleSpace) : SampleSpace := fun n => ω (relabelSite e n)

theorem _root_.Function.FactorsThrough.comp_relabel {α : Type} {X : SampleSpace → α}
    (hX : X.FactorsThrough (pattern D)) :
    (X ∘ relabel e).FactorsThrough (pattern (D.map (relabelSite e))) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨_, mem_map_of_mem _ n.2⟩)

def indexCopy : ℕ ↪ ℕ := ⟨(2 * · + a), fun _ => by grind⟩

abbrev siteCopy : Site ↪ Site := relabelSite (indexCopy a)

abbrev restrictCopy : SampleSpace → SampleSpace := relabel (indexCopy a)

theorem forall_site {p : Site → Prop} : (∀ n, p n) ↔ ∀ a m, p (siteCopy a m) :=
  ⟨fun h _ _ => h _, fun h (q, l) => Nat.div_add_mod l 2 ▸ h (.ofNat 2 l) (q, l / 2)⟩

variable {a} in
theorem siteCopy_inj {b : Fin 2} {m n : Site} : siteCopy a m = siteCopy b n ↔ a = b ∧ m = n := by
  change (m.1, 2 * m.2 + a) = (n.1, 2 * n.2 + b) ↔ _
  grind

theorem disjoint_map_siteCopy : Disjoint (J.map (siteCopy 0)) (D.map (siteCopy 1)) :=
  disjoint_left.2 (by simp [siteCopy_inj, -Prod.forall, -Prod.exists])

theorem symbol_congr (ω : SampleSpace) {q l l'} (eq : l = l') : ω (q, l) = ω (q, l') := eq ▸ rfl

theorem bijective_restrictCopy : Bijective fun (ω : SampleSpace) a => restrictCopy a ω :=
  have sites : Bijective fun p : Σ _, Site => siteCopy p.1 p.2 :=
    ⟨fun _ _ => by simp [siteCopy_inj, Sigma.ext_iff], forall_site.2 fun a n => ⟨⟨a, n⟩, rfl⟩⟩
  (((Equiv.ofBijective _ sites).piCongrLeft Discrete.Symbol).symm.trans
    (.piCurry fun _ => Discrete.Symbol)).bijective

theorem exists_restrictCopy_inv_apply (k : Fin 2 → LocalPerm) : ∃ g : LocalPerm,
    ∀ a ω, restrictCopy a (g⁻¹.1 ω) = (k a)⁻¹.1 (restrictCopy a ω) := by
  let split := Equiv.ofBijective _ bijective_restrictCopy
  let u := split.symm.permCongr (.piCongrRight fun a => (k a)⁻¹.1)
  have acts (a ω n) : u ω (siteCopy a n) = (k a)⁻¹.1 (restrictCopy a ω) n :=
    congrFun₂ (split.apply_symm_apply _) a n
  suffices mem : u ∈ localPerms from ⟨⟨u, mem⟩⁻¹, fun a ω => funext (acts a ω)⟩
  obtain ⟨D, hk⟩ := (eventually_all.2 fun a => (k a)⁻¹.eventually_mem_localPermsOn).exists
  let I := univ.biUnion (D.map <| siteCopy ·)
  have outside (ω a n) (hn : siteCopy a n ∉ I) : u ω (siteCopy a n) = restrictCopy a ω n := by
    rw [acts, apply_eq_of_mem_localPermsOn (hk a)]
    simpa [I, siteCopy_inj, -Prod.exists] using hn
  have inside (a n) : DependsOnFinite (u · (siteCopy a n)) := by
    obtain ⟨_, known⟩ : DependsOnFinite ((k a)⁻¹.1 · n) := (dependsOnFinite_apply n).smul (k a)
    simp only [acts]
    exact ⟨_, known.comp_relabel _⟩
  exact mem_localPerms (fun ω => forall_site.2 (outside ω)) (forall_site.2 fun a n _ => inside a n)

variable (D) in

theorem exists_localPerm_permuting_sites : ∃ g : LocalPerm,
    (∀ ω, pattern D (g⁻¹.1 ω) = pattern D (relabel e ω)) ∧
      ∀ ω ω', sitePartition Dᶜ (g⁻¹.1 ω) (g⁻¹.1 ω') ↔ sitePartition (relabelSite e '' D)ᶜ ω ω' := by
  let I := D ∪ D.map (relabelSite e)
  have extend (q) : ∃ σ : Equiv.Perm ℕ, ∀ l, ((q, l) ∈ D → σ l = e l) ∧ ((q, l) ∉ I → σ l = l) := by
    let L := I.preimage (q, ·) (Prod.mk_right_injective q).injOn
    have maps : {l : L | (q, l.1) ∈ D}.MapsTo (e ·.1) L :=
      fun _ hl => mem_preimage.2 (mem_union_right _ (mem_map_of_mem _ hl))
    obtain ⟨σ, hσ⟩ := maps.exists_equiv_extend_of_card_eq (by simp) (by simp [Set.InjOn])
    refine ⟨.ofSubtype σ, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · exact (Equiv.Perm.ofSubtype_apply_coe σ ⟨l, by grind [mem_preimage]⟩).trans (hσ _ hl)
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simpa [L])
  choose σ copied outside using extend
  let π := Equiv.prodCongrRight σ
  let read : LocalPerm := ⟨(π.piCongrLeft Discrete.Symbol).symm,
    mem_localPerms (fun ω _ hn => symbol_congr ω (outside _ _ hn)) fun n _ =>
      dependsOnFinite_apply (π n)⟩
  refine ⟨read⁻¹, fun ω => funext fun n => symbol_congr ω (copied _ _ n.2), fun ω ω' => ?_⟩
  have image : relabelSite e '' D = π '' D :=
    Set.image_congr fun n hn => Prod.ext rfl (copied _ _ hn).symm
  rw [image, ← π.image_compl, sitePartition_iff, sitePartition_iff, Set.forall_mem_image]
  rfl

variable (D) in

def relabelOn : LocalPerm := (exists_localPerm_permuting_sites e D).choose

theorem pattern_relabelOn_inv (ω) : pattern D ((relabelOn e D)⁻¹.1 ω) = pattern D (relabel e ω) :=
  (exists_localPerm_permuting_sites e D).choose_spec.1 ω

theorem sitePartition_relabelOn_inv (ω ω') :
    sitePartition Dᶜ ((relabelOn e D)⁻¹.1 ω) ((relabelOn e D)⁻¹.1 ω') ↔
      sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
        sitePartition (Set.range (relabelSite e))ᶜ ω ω' := by
  refine ((exists_localPerm_permuting_sites e D).choose_spec.2 ..).trans ?_
  simp only [(relabelSite e).injective.compl_image_eq, sitePartition_iff, Set.forall_mem_union,
    Set.forall_mem_image]
  rfl

theorem PartitionProfile.eventually_relabelOn_smul {x y : PartitionProfile}
    (read : ∀ t ω ω', y t ω ω' ↔ x t (relabel e ω) (relabel e ω') ∧
      (t ≤ 0 → sitePartition (Set.range (relabelSite e))ᶜ ω ω')) :
    ∀ᶠ D in atTop, relabelOn e D • x = y := by
  filter_upwards [x.eventually_exists_rel_pattern] with D ⟨r, normal⟩
  ext t ω ω'
  calc (relabelOn e D • x) t ω ω'
    _ ↔ r t (pattern D (relabel e ω)) (pattern D (relabel e ω')) ∧
        (t ≤ 0 → sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
          sitePartition (Set.range (relabelSite e))ᶜ ω ω') := by
        simp only [smul_iff, normal, pattern_relabelOn_inv, sitePartition_relabelOn_inv]
    _ ↔ y t ω ω' := by rw [read, normal, imp_and, and_assoc]

section

variable {α β : Type} {X : SampleSpace → α} {Y : SampleSpace → β}

theorem DependsOnFinite.eventually_smul_eq (hX : DependsOnFinite X) :
    ∀ᶠ D in atTop, relabelOn e D • X = X ∘ relabel e := by
  filter_upwards [hX.eventually_factorsThrough] with D hD
  exact funext fun ω => hD (pattern_relabelOn_inv e ω)

theorem Uniform.comp_restrictCopy (hX : Uniform X) : Uniform (X ∘ restrictCopy a) :=
  (hX.dependsOnFinite.eventually_smul_eq (indexCopy a)).exists.elim fun _ eq => eq ▸ hX.smul _

theorem DependsOnFinite.independent_comp_restrictCopy (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    Independent (X ∘ restrictCopy 0) (Y ∘ restrictCopy 1) :=
  have ⟨⟨_, hX⟩, _, hY⟩ := And.intro hX hY
  (independent_pattern disjoint_map_siteCopy).mono (hX.comp_relabel _) (hY.comp_relabel _)

theorem Independent.exists_smul_eq_comp_restrictCopy (h : Independent X Y) :
    ∃ g : LocalPerm, g • X = X ∘ restrictCopy 0 ∧ g • Y = Y ∘ restrictCopy 1 := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  have copies : Uniform (pair (E ∘ restrictCopy 0) (E' ∘ restrictCopy 1)) :=
    (both.fst.dependsOnFinite.independent_comp_restrictCopy both.snd.dependsOnFinite).uniform_pair
      (both.fst.comp_restrictCopy 0) (both.snd.comp_restrictCopy 1)
  exact (both.exists_smul_eq_and copies).imp fun _ => .imp (congrArg (f ∘ ·)) (congrArg (f' ∘ ·))

end

structure UnitPair where
  toFun : Fin 2 → ℝ≥0
  sq_add_sq : toFun 0 ^ 2 + toFun 1 ^ 2 = 1

instance : CoeFun UnitPair fun _ => Fin 2 → ℝ≥0 := ⟨UnitPair.toFun⟩

theorem UnitPair.exists_mul_sqrt_eq (s t : ℝ≥0) :
    ∃ c : UnitPair, c 0 * .sqrt (s + t) = .sqrt s ∧ c 1 * .sqrt (s + t) = .sqrt t := by
  obtain zero | ne := eq_or_ne (s + t) 0
  · exact ⟨⟨![1, 0], by simp⟩, by simp_all⟩
  · refine ⟨⟨![.sqrt (s / (s + t)), .sqrt (t / (s + t))], ?_⟩, by simp [← NNReal.sqrt_mul, ne]⟩
    simp [← add_div, ne]

variable (c : UnitPair)

def rotateCoeffs : Module.End ℝ (Site →₀ ℝ) := ∑ a, c a • Finsupp.lmapDomain ℝ ℝ (siteCopy a)

theorem rotateCoeffs_apply (ξ n) : rotateCoeffs c ξ (siteCopy a n) = (c a • ξ) n := by
  fin_cases a <;>
    simp [rotateCoeffs, Finsupp.mapDomain_apply, (siteCopy _).injective, siteCopy_inj, -Prod.exists]

theorem siteVariance_rotateCoeffs (ξ) : siteVariance (rotateCoeffs c ξ) = siteVariance ξ :=
  calc _ = siteVariance ((c 0 • ξ).embDomain (siteCopy 0) + (c 1 • ξ).embDomain (siteCopy 1)) := by
        simp [rotateCoeffs, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]
    _ = siteVariance (c 0 • ξ) + siteVariance (c 1 • ξ) := by
        rw [siteVariance, Finsupp.sum_add_index_of_disjoint disjoint_map_siteCopy]
        exact congrArg₂ _ Finsupp.sum_embDomain Finsupp.sum_embDomain
    _ = _ := by
        simp [NNReal.smul_def, ← add_mul, ← NNReal.coe_pow, ← NNReal.coe_add, c.sq_add_sq]

namespace PartitionProfile

theorem ofCoeffs_rotateCoeffs_iff {ξ t ω ω'} : ofCoeffs (rotateCoeffs c ξ) t ω ω' ↔
    ∀ a, ofCoeffs (c a • ξ) t (restrictCopy a ω) (restrictCopy a ω') := by
  rw [ofCoeffs_iff, forall_site]
  simp only [rotateCoeffs_apply]
  exact forall_congr' fun _ => ofCoeffs_iff.symm

def rotate (x : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((c a • x) t).comap (restrictCopy a)
  exists_coeffs := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, acts⟩ := exists_restrictCopy_inv_apply fun _ => g
    simp only [nnreal_smul_smul_ofCoeffs]
    refine ⟨k, rotateCoeffs c ξ, ?_⟩
    ext t ω ω'
    calc _ ↔ ∀ a, (g • ofCoeffs (c a • ξ)) t (restrictCopy a ω) (restrictCopy a ω') :=
          Setoid.iInf_iff
      _ ↔ (k • ofCoeffs (rotateCoeffs c ξ)) t ω ω' := by
          simp only [smul_iff, ofCoeffs_rotateCoeffs_iff, acts]

def Symmetry : Type := Submonoid.closure (M := Function.End PartitionProfile)
  (.range (MulAction.toEndHom (M := LocalPerm)) ∪ .range rotate)
deriving Monoid

instance : MulAction Symmetry PartitionProfile := Submonoid.mulAction _

def Symmetry.ofLocalPerm : LocalPerm →* Symmetry :=
  MulAction.toEndHom.codRestrict _ fun g => Submonoid.subset_closure (.inl ⟨g, rfl⟩)

namespace Symmetry

variable {X : Type*} [MulAction Symmetry X]

instance (priority := low) : MulAction LocalPerm X := .compHom X ofLocalPerm

theorem ofLocalPerm_smul (g : LocalPerm) (x : X) : ofLocalPerm g • x = g • x := rfl

instance [PseudoEMetricSpace X] [IsIsometricSMul Symmetry X] : IsIsometricSMul LocalPerm X :=
  ⟨(isometry_smul _ <| ofLocalPerm ·)⟩

instance [SMul ℝ≥0 X] [SMulCommClass Symmetry ℝ≥0 X] : SMulCommClass LocalPerm ℝ≥0 X :=
  ⟨(smul_comm <| ofLocalPerm ·)⟩

end Symmetry

def Symmetry.rotation : Symmetry := ⟨rotate c, Submonoid.subset_closure (.inr ⟨c, rfl⟩)⟩

open Symmetry (rotation)

theorem rotation_smul_iff {x : PartitionProfile} {t ω ω'} :
    (rotation c • x) t ω ω' ↔ ∀ a, (c a • x) t (restrictCopy a ω) (restrictCopy a ω') :=
  Setoid.iInf_iff

abbrev Symmetry.copy : Symmetry := .rotation ⟨Pi.single a 1, by fin_cases a <;> simp⟩

open Symmetry (copy)

theorem copy_smul_iff {x : PartitionProfile} {t ω ω'} :
    (copy a • x) t ω ω' ↔ x t (restrictCopy a ω) (restrictCopy a ω') ∧
      (t ≤ 0 → restrictCopy a.rev ω = restrictCopy a.rev ω') := by
  have sides : (copy a • x) t ω ω' ↔ ((1 : ℝ≥0) • x) t (restrictCopy a ω) (restrictCopy a ω') ∧
      ((0 : ℝ≥0) • x) t (restrictCopy a.rev ω) (restrictCopy a.rev ω') := by
    rw [rotation_smul_iff, Fin.forall_fin_two]
    fin_cases a
    · rfl
    · exact and_comm
  rw [sides, one_smul, zero_smul, zero_iff]

@[elab_as_elim] theorem Symmetry.induction_on {P : Symmetry → Prop} (φ)
    (renamed : ∀ g, P (ofLocalPerm g)) (rotated : ∀ c, P (rotation c))
    (mul : ∀ φ φ', P φ → P φ' → P (φ * φ')) : P φ := by
  refine Submonoid.closure_induction (motive := fun φ mem => P ⟨φ, mem⟩) ?_ (renamed 1)
    (fun _ _ _ _ => mul _ _) φ.2
  rintro _ (⟨g, rfl⟩ | ⟨c, rfl⟩)
  exacts [renamed g, rotated c]

theorem rotate_ofCoeffs (ξ) : rotation c • ofCoeffs ξ = ofCoeffs (rotateCoeffs c ξ) := by
  ext
  rw [rotation_smul_iff, ofCoeffs_rotateCoeffs_iff]
  exact forall_congr' fun a => by rw [ofCoeffs_smul]

theorem exists_smul_rotate (g : LocalPerm) : ∃ k : LocalPerm,
    ∀ (c : UnitPair) (x : PartitionProfile), k • rotation c • x = rotation c • g • x := by
  refine (exists_restrictCopy_inv_apply fun _ => g).imp fun _ acts c x => ?_
  ext
  rw [smul_iff, rotation_smul_iff, rotation_smul_iff]
  exact forall_congr' fun a => by rw [acts, acts, ← smul_iff, localPerm_nnreal_smul_comm]

instance : SMulCommClass Symmetry ℝ≥0 PartitionProfile where
  smul_comm φ t := by
    induction φ using Symmetry.induction_on with
    | renamed g => exact localPerm_nnreal_smul_comm g t
    | rotated c =>
      intro x
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      obtain ⟨k, moved⟩ := exists_smul_rotate g
      simp only [nnreal_smul_smul_ofCoeffs, ← moved, rotate_ofCoeffs, LinearMap.map_smul_of_tower]
    | mul _ _ left right => exact fun x => by rw [mul_smul, right, left, mul_smul]

@[simp] theorem Symmetry.smul_zero (φ : Symmetry) : φ • (0 : PartitionProfile) = 0 := by
  simpa using smul_comm φ (0 : ℝ≥0) (0 : PartitionProfile)

theorem exists_smul_copy (g : Fin 2 → LocalPerm) : ∃ k : LocalPerm,
    ∀ a (x : PartitionProfile), k • copy a • x = copy a • g a • x := by
  refine (exists_restrictCopy_inv_apply g).imp fun _ acts a x => ?_
  ext
  rw [smul_iff, copy_smul_iff, copy_smul_iff, smul_iff]
  simp only [acts, Equiv.apply_eq_iff_eq]

theorem eventually_smul_eq_copy (x : PartitionProfile) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x = copy a • x := by
  refine eventually_relabelOn_smul _ fun t ω ω' => ?_
  have other : (Set.range (siteCopy a))ᶜ = Set.range (siteCopy a.rev) :=
    Set.ext <| forall_site.2 fun b n => by
      fin_cases a <;> fin_cases b <;> simp [siteCopy_inj, -Prod.exists]
  rw [copy_smul_iff, other, sitePartition_iff, Set.forall_mem_range, funext_iff]
  rfl

theorem exists_smul_eq_of_relabel (e : Equiv.Perm ℕ) {ι : Type} [Finite ι]
    {x y : ι → PartitionProfile}
    (read : ∀ i t ω ω', x i t (relabel e ω) (relabel e ω') ↔ y i t ω ω') :
    ∃ k : LocalPerm, ∀ i, k • x i = y i :=
  have moved (i) : ∀ᶠ D in atTop, relabelOn e D • x i = y i :=
    eventually_relabelOn_smul _ (by simp [read, sitePartition_iff, relabelSite])
  (eventually_all.2 moved).exists.elim fun _ all => ⟨_, all⟩

theorem exists_smul_copy_eq_copy_rev (z : Fin 2 → PartitionProfile) :
    ∃ k : LocalPerm, ∀ a, k • copy a • z a = copy a.rev • z a := by
  let flip (l : ℕ) := l / 2 * 2 + (1 - l % 2)
  let e := Involutive.toPerm flip fun _ => by grind
  have copies (a ω) : restrictCopy a (relabel e ω) = restrictCopy a.rev ω := funext fun n =>
    symbol_congr ω (show flip (2 * n.2 + a) = 2 * n.2 + a.rev by grind)
  exact exists_smul_eq_of_relabel e fun a t ω ω' => by simp only [copy_smul_iff, copies]

theorem exists_smul_rotate_rotate (d : UnitPair) {ι : Type} [Finite ι] (x : ι → PartitionProfile) :
    ∃ k : LocalPerm, ∀ i, k • rotation c • rotation d • x i = rotation d • rotation c • x i := by
  let swap (l : ℕ) := l / 4 * 4 + l % 2 * 2 + l / 2 % 2
  let e := Involutive.toPerm swap fun _ => by grind
  let quarter (a b ω) := restrictCopy b (restrictCopy a ω)
  have copies (a b ω) : quarter a b (relabel e ω) = quarter b a ω := funext fun n =>
    symbol_congr ω (show swap (2 * (2 * _ + b) + a) = 2 * (2 * _ + a) + b by grind)
  have quarters (c d : UnitPair) (x : PartitionProfile) (t ω ω') :
      (rotation c • rotation d • x) t ω ω' ↔
        ∀ a b, (d b • c a • x) t (quarter a b ω) (quarter a b ω') :=
    (rotation_smul_iff c).trans <| forall_congr' fun a => by
      rw [← smul_comm (rotation d), rotation_smul_iff]
  refine exists_smul_eq_of_relabel e fun i t ω ω' => ?_
  simp only [quarters, copies]
  exact forall_comm.trans (forall₂_congr fun a b => by rw [smul_comm])

end PartitionProfile

end Discrete
