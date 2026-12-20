module

public import New.Foundations.RankModule.Defs

@[expose] public section

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}

section Membership

@[ext] theorem ext (h : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := SetLike.ext h

theorem le_def : A ≤ A' ↔ ∀ x ∈ A, x ∈ A' := Iff.rfl

@[simp] theorem mem_inf {x} : x ∈ A ⊓ A' ↔ x ∈ A ∧ x ∈ A' := mem_infComap.trans (by simp)

theorem mem_sup {x} : x ∈ A ⊔ A' ↔ ∃ y ∈ A, ∃ z ∈ A', y + z = x := mem_mapSup.trans (by simp)

@[simp] theorem mem_pi {μ : J → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι}
    {A : ∀ j, M.Sub (μ j)} {x} :
    x ∈ pi e A ↔ ∀ j, x ∘ e ∘ .mk j ∈ A j := by
  classical
  have maps := (M.exists_pi e A).choose_spec
  refine ⟨fun hx j => ?_, fun hx => ?_⟩
  ·
    simpa using! mem_hom.1 (maps j).2 x hx
  ·
    rw [← onTuples_one (R := R) x, onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (maps j).1 _ (hx j)

@[simp] theorem mem_directSum {x} :
    x ∈ A.directSum B ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ B := mem_pi.trans Bool.forall_bool

@[simp] theorem mem_toSubmodule {w} : w ∈ U.toSubmodule ↔ (fun _ => w) ∈ U := Iff.rfl

theorem mem_iff_toSubmodule {x : Unit → M.Carrier} : x ∈ U ↔ x () ∈ U.toSubmodule := Iff.rfl

@[simp] theorem mem_box {U : ι → M.Sub Unit} {x} : x ∈ box U ↔ ∀ i, x i ∈ (U i).toSubmodule :=
  mem_pi

instance [IsEmpty ι] : Subsingleton (M.Sub ι) :=
  ⟨fun _ _ => ext fun x => by simp [Subsingleton.elim x 0]⟩

end Membership

attribute [local simp] mem_hom mem_mapSup mem_sup onTuples_mul

section Relative

theorem one_mem_hom_iff_le [DecidableEq ι] : 1 ∈ A.hom A' ↔ A ≤ A' := by simp [le_def]

@[gcongr] theorem hom_mono (hA : A' ≤ A) (hB : B ≤ B') : A.hom B ≤ A'.hom B' :=
  fun _ ht => mem_hom.2 fun x hx => hB (mem_hom.1 ht x (hA hx))

theorem mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by
  classical simp only [← one_mem_hom_iff_le, M.mem_mapSup, Matrix.one_mul]

theorem le_infComap_iff : A' ≤ A.infComap t B ↔ A' ≤ A ∧ t ∈ A'.hom B := by
    simp [le_def, forall_and]

theorem mem_hom_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : t ∈ A.hom (A.mapSup t B) :=
  (mapSup_le_iff.1 le_rfl).1

theorem right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B :=
  (mapSup_le_iff.1 le_rfl).2

theorem infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A :=
  (le_infComap_iff.1 le_rfl).1

theorem mem_hom_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    t ∈ (A.infComap t B).hom B :=
  (le_infComap_iff.1 le_rfl).2

theorem infComap_eq_left (h : t ∈ A.hom B) : A.infComap t B = A :=
  (infComap_le_left ..).antisymm (le_infComap_iff.2 ⟨le_rfl, h⟩)

theorem mapSup_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.mapSup t B = A.mapSup t' B :=
  eq_of_forall_ge_iff fun C => by
    simpa only [mapSup_le_iff, sub_add_cancel] using
      and_congr_left fun le => (A.hom C).add_mem_iff_right (y := t') (hom_mono le_rfl le h)

theorem mapSup_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.mapSup (c • t) B = A.mapSup t B :=
  eq_of_forall_ge_iff fun _ => by simp only [mapSup_le_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

theorem infComap_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.infComap (c • t) B = A.infComap t B :=
  eq_of_forall_le_iff fun _ => by simp only [le_infComap_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

theorem infComap_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.infComap t B = A.infComap t' B :=
  eq_of_forall_le_iff fun C => by
    simpa only [le_infComap_iff, sub_add_cancel] using
      and_congr_right fun le => (C.hom B).add_mem_iff_right (y := t') (hom_mono le le_rfl h)

@[gcongr] theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : A.mapSup t B ≤ A'.mapSup t B' :=
  mapSup_le_iff.2 ⟨hom_mono hA le_rfl (mem_hom_mapSup A' t B'), hB.trans (right_le_mapSup A' t B')⟩

@[gcongr] theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') :
    A.infComap t B ≤ A'.infComap t B' :=
  le_infComap_iff.2 ⟨(infComap_le_left ..).trans hA, hom_mono le_rfl hB (mem_hom_infComap A t B)⟩

@[simp] theorem mapSup_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.mapSup (1 : Matrix ι ι R) A' = A ⊔ A' := by
  simp [Sub.ext_iff]

@[simp] theorem infComap_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.infComap (1 : Matrix ι ι R) A' = A ⊓ A' := by
  simp [Sub.ext_iff]

@[simp] theorem infComap_zero (A : M.Sub ι) (B : M.Sub κ) :
    A.infComap (0 : Matrix κ ι R) B = A := infComap_eq_left (zero_mem _)

end Relative

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

@[simp] theorem mem_bot {x} : x ∈ (⊥ : M.Sub ι) ↔ x = 0 := by
  refine ⟨fun hx => funext fun i => ?_, fun zero => by simp [zero]⟩
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_eq_zero_iff.2 fun U =>
    toCarrier_comp_mem.1 (mem_box.1 (bot_le (a := pow U ι) hx) i)

@[simp] theorem mem_top (x) : x ∈ (⊤ : M.Sub ι) := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_comp_mem.2 (.of_forall fun σ => hom_mono le_rfl le_top (mem_hom_mapSup σ.obj _ ⊤))

theorem mem_map {y} : y ∈ A.map t ↔ ∃ x ∈ A, t.onTuples x = y :=
  mem_mapSup.trans (by simp)

@[simp] theorem mem_infKer {x} : x ∈ A.infKer t ↔ x ∈ A ∧ t.onTuples x = 0 :=
  mem_infComap.trans (by simp)

@[simp] theorem mem_comap {x} : x ∈ B.comap t ↔ t.onTuples x ∈ B :=
  mem_infComap.trans (by simp)

theorem mem_map_selectionMatrix {f : κ → ι} {y} :
    y ∈ A.map (selectionMatrix R f) ↔ ∃ x ∈ A, x ∘ f = y := by
  simp [mem_map]

theorem mem_finset_inf {I : Type*} {s : Finset I} {A : I → M.Sub ι} {x} :
    x ∈ s.inf A ↔ ∀ j ∈ s, x ∈ A j := by
  induction s using Finset.cons_induction <;> simp [*]

theorem _root_.RankModule.mem_iInf {M : RankModule R} {I : Type*} [Finite I] {A : I → M.Sub ι}
    {x} : x ∈ ⨅ j, A j ↔ ∀ j, x ∈ A j := by
  have := Fintype.ofFinite I
  simpa [Finset.inf_univ_eq_iInf] using mem_finset_inf (s := .univ) (A := A) (x := x)

@[simp] theorem toSubmodule_bot : (⊥ : M.Sub Unit).toSubmodule = ⊥ := by
  simp [SetLike.ext_iff, funext_iff]

attribute [local simp] mem_map

section Map

theorem mapSup_eq (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.mapSup t B = A.map t ⊔ B := by
  simp [Sub.ext_iff]

@[gcongr] theorem map_mono (t : Matrix κ ι R) (h : A ≤ A') : A.map t ≤ A'.map t :=
  mapSup_mono h le_rfl

theorem map_le_iff_mem_hom : A.map t ≤ B ↔ t ∈ A.hom B := mapSup_le_iff.trans (and_iff_left bot_le)

theorem map_le_iff_forall_onTuples_mem : A.map t ≤ B ↔ ∀ x ∈ A, t.onTuples x ∈ B :=
  map_le_iff_mem_hom.trans mem_hom

theorem map_le_iff_le_comap : A.map t ≤ B ↔ A ≤ B.comap t := by
  simp [le_def]

theorem gc_map_comap (t : Matrix κ ι R) : GaloisConnection (map (M := M) t) (comap t) :=
  fun _ _ => map_le_iff_le_comap

@[simp] theorem map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap t).l_bot

theorem map_inf_le (t : Matrix κ ι R) (A A' : M.Sub ι) : (A ⊓ A').map t ≤ A.map t ⊓ A'.map t :=
  (gc_map_comap t).monotone_l.map_inf_le A A'

theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) := by
  simp [Sub.ext_iff]

theorem infComap_map (A : M.Sub ι) (t : Matrix κ ι R) (s : Matrix μ κ R) (C : M.Sub μ) :
    (A.map t).infComap s C = (A.infComap (s * t) C).map t := by
  ext y
  simp
  grind

@[simp] theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

@[simp] theorem map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  bot_unique (map_le_iff_mem_hom.2 (zero_mem _))

theorem map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := mapSup_smul_of_isUnit hc ..

theorem map_top_of_mul_eq_one [DecidableEq κ] {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_unique fun y _ => mem_map.2
    ⟨s.onTuples y, mem_top _, by rw [← onTuples_mul, h, onTuples_one]⟩

end Map

section Preimage

theorem infKer_fromRows (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    A.infKer (k.fromRows p) = (A.infKer k).infKer p := by
  simp [Sub.ext_iff, onTuples_fromRows, Sum.elim_eq_zero_iff, and_assoc]

@[gcongr] theorem comap_mono (t : Matrix κ ι R) (h : B ≤ B') : B.comap t ≤ B'.comap t :=
  infComap_mono le_rfl h

theorem comap_inf (t : Matrix κ ι R) (B B' : M.Sub κ) :
    (B ⊓ B').comap t = B.comap t ⊓ B'.comap t := (gc_map_comap t).u_inf

@[simp] theorem comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (gc_map_comap t).u_top

end Preimage

end ValuedModule.Sub
