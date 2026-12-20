module

public import SelbergDefinitions.Induction.PadicGlobal
public import SelbergOrthogonality.Induction.PadicSelfDual
public import SelbergOrthogonality.Induction.PadicWhittaker

@[expose] public section

noncomputable section

open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Classical
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel

section ProductAverages

theorem avg_eq_integral {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (F : H → ℂ) :
    avg F = ∫ h, F h ∂prob H := by
  have hm : (inferInstance : MeasurableSpace H) = borel H := BorelSpace.measurable_eq
  cases hm
  rfl

theorem avg_prod {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space J] [SecondCountableTopology J]
    (F : H × J → ℂ) (hF : Continuous F) :
    avg F = avg (fun h : H => avg (fun j : J => F (h, j))) := by
  borelize H J
  rw [avg_eq_integral (H := H × J) F, avg_eq_integral (H := H)]
  have hinner : (fun h : H => avg (fun j : J => F (h, j))) =
      fun h => ∫ j, F (h, j) ∂prob J := by
    funext h
    exact avg_eq_integral (H := J) _
  rw [hinner]
  have heq : (prob H).prod (prob J) = prob (H × J) := by
    have h1 := isMulInvariant_eq_smul_of_compactSpace ((prob H).prod (prob J)) (prob (H × J))
    have hu := congrArg (fun ν : Measure (H × J) => ν Set.univ) h1
    simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    have hsf : haarScalarFactor ((prob H).prod (prob J)) (prob (H × J)) = 1 := by
      exact_mod_cast hu.symm
    rw [h1, hsf, one_smul]
  rw [← heq]
  exact integral_prod F (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem avg_prod_mul {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space J] [SecondCountableTopology J]
    (F : H → ℂ) (G : J → ℂ) (hF : Continuous F) (hG : Continuous G) :
    avg (fun p : H × J => F p.1 * G p.2) = avg F * avg G := by
  rw [avg_prod (fun p : H × J => F p.1 * G p.2) ((hF.comp continuous_fst).mul (hG.comp continuous_snd))]
  simp_rw [avg_mul, mul_comm (F _), avg_mul, mul_comm]

theorem avg_prod_fst {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space J] [SecondCountableTopology J]
    (F : H → ℂ) (hF : Continuous F) :
    avg (fun p : H × J => F p.1) = avg F := by
  have h := avg_prod_mul F (fun _ : J => (1 : ℂ)) hF continuous_const
  simpa [avg_const] using h

theorem avg_pi_prod {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, CompactSpace (H i)] [∀ i, T2Space (H i)] [∀ i, SecondCountableTopology (H i)]
    (S : Finset ι) (F : ∀ i : ι, H i → ℂ) (hF : ∀ i, Continuous (F i)) :
    avg (fun k : (i : ↥S) → H i.1 => ∏ i : ↥S, F i.1 (k i)) = ∏ i : ↥S, avg (F i.1) := by
  induction S using Finset.induction_on with
  | empty =>
    have heq : (fun k : (i : ↥(∅ : Finset ι)) → H i.1 => ∏ i : ↥(∅ : Finset ι), F i.1 (k i)) =
        fun _ => 1 := by
      funext k
      rw [Finset.univ_eq_empty, Finset.prod_empty]
    rw [heq, avg_const, Finset.univ_eq_empty, Finset.prod_empty]
  | insert a S ha ih =>
    let e : ((i : ↥(insert a S)) → H i.1) ≃* H a × ((i : ↥S) → H i.1) := {
      toFun := fun k => (k ⟨a, mem_insert_self a S⟩, fun i => k ⟨i.1, mem_insert_of_mem i.2⟩)
      invFun := fun p i =>
        if h : i.1 = a then h.symm ▸ p.1
        else p.2 ⟨i.1, (mem_insert.mp i.2).resolve_left h⟩
      left_inv := fun k => by
        funext ⟨i, hi⟩
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x, y⟩ => by
        refine Prod.ext (by simp) (funext fun ⟨i, hi⟩ => ?_)
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
      map_mul' := fun _ _ => rfl }
    have hc_to : Continuous e :=
      Continuous.prodMk (continuous_apply _) (continuous_pi fun _ => continuous_apply _)
    have hc_inv : Continuous e.symm := by
      refine continuous_pi fun ⟨i, hi⟩ => ?_
      by_cases h : i = a
      · subst h
        have hfn : (fun p : H i × ((j : ↥S) → H j.1) => e.symm p ⟨i, hi⟩) = Prod.fst := by
          funext p; simp [e]
        rw [hfn]
        exact continuous_fst
      · have hfn : (fun p : H a × ((j : ↥S) → H j.1) => e.symm p ⟨i, hi⟩) =
            fun p => p.2 ⟨i, (mem_insert.mp hi).resolve_left h⟩ := by
          funext p; simp [e, h]
        rw [hfn]
        exact (continuous_apply _).comp continuous_snd
    have hmul : ∀ k : (i : ↥(insert a S)) → H i.1,
        (∏ i : ↥(insert a S), F i.1 (k i)) =
          F a (e k).1 * ∏ i : ↥S, F i.1 ((e k).2 i) := by
      intro k
      have h1 := (mul_prod_erase univ (fun i : ↥(insert a S) => F i.1 (k i))
        (mem_univ (⟨a, mem_insert_self a S⟩ : ↥(insert a S)))).symm
      rw [h1]
      congr 1
      symm
      refine Finset.prod_nbij (fun i : ↥S => (⟨i.1, mem_insert_of_mem i.2⟩ : ↥(insert a S)))
        (fun i _ => mem_erase.mpr ⟨fun h => ha (by
          have h' : i.1 = a := congrArg Subtype.val h
          exact h' ▸ i.2), mem_univ _⟩)
        (fun i₁ _ i₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun i hi => ?_)
        (fun _ _ => rfl)
      have hne : i.1 ≠ a := fun h => (mem_erase.mp hi).1 (Subtype.ext h)
      exact ⟨⟨i.1, (mem_insert.mp i.2).resolve_left hne⟩, mem_univ _, rfl⟩
    have hprod_cont : Continuous (fun y : (i : ↥S) → H i.1 => ∏ i : ↥S, F i.1 (y i)) :=
      continuous_finsetProd univ fun i _ => (hF i.1).comp (continuous_apply i)
    have hstep := avg_iso e hc_to hc_inv (fun p : H a × ((i : ↥S) → H i.1) =>
      F a p.1 * ∏ i : ↥S, F i.1 (p.2 i))
    simp_rw [hmul]
    rw [hstep, avg_prod_mul (F a) (fun y : (i : ↥S) → H i.1 => ∏ i : ↥S, F i.1 (y i))
      (hF a) hprod_cont, ih]
    have h2 := (mul_prod_erase univ (fun i : ↥(insert a S) => avg (F i.1))
      (mem_univ (⟨a, mem_insert_self a S⟩ : ↥(insert a S)))).symm
    rw [h2]
    congr 1
    refine Finset.prod_nbij (fun i : ↥S => (⟨i.1, mem_insert_of_mem i.2⟩ : ↥(insert a S)))
      (fun i _ => mem_erase.mpr ⟨fun h => ha (by
        have h' : i.1 = a := congrArg Subtype.val h
        exact h' ▸ i.2), mem_univ _⟩)
      (fun i₁ _ i₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun i hi => ?_)
      (fun _ _ => rfl)
    have hne : i.1 ≠ a := fun h => (mem_erase.mp hi).1 (Subtype.ext h)
    exact ⟨⟨i.1, (mem_insert.mp i.2).resolve_left hne⟩, mem_univ _, rfl⟩

theorem avg_pi_subset {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, CompactSpace (H i)] [∀ i, T2Space (H i)] [∀ i, SecondCountableTopology (H i)]
    {S T : Finset ι} (hST : S ⊆ T) (F : ((i : ↥S) → H i.1) → ℂ) (hF : Continuous F) :
    avg (fun k : (i : ↥T) → H i.1 => F (fun i => k ⟨i.1, hST i.2⟩)) = avg F := by
  let e : ((i : ↥T) → H i.1) ≃* ((i : ↥S) → H i.1) × ((i : ↥(T \ S)) → H i.1) := {
    toFun := fun k => (fun i => k ⟨i.1, hST i.2⟩, fun i => k ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
    invFun := fun p i =>
      if h : i.1 ∈ S then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
    left_inv := fun k => by
      funext ⟨i, hi⟩
      by_cases h : i ∈ S <;> simp [h]
    right_inv := fun ⟨x, y⟩ =>
      Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2])
    map_mul' := fun _ _ => rfl }
  have hc_to : Continuous e :=
    Continuous.prodMk (continuous_pi fun _ => continuous_apply _)
      (continuous_pi fun _ => continuous_apply _)
  have hc_inv : Continuous e.symm := by
    refine continuous_pi fun ⟨i, hi⟩ => ?_
    by_cases h : i ∈ S
    · have hfn : (fun p : ((j : ↥S) → H j.1) × ((j : ↥(T \ S)) → H j.1) => e.symm p ⟨i, hi⟩) =
          fun p => p.1 ⟨i, h⟩ := by
        funext p; simp [e, h]
      rw [hfn]
      exact (continuous_apply _).comp continuous_fst
    · have hfn : (fun p : ((j : ↥S) → H j.1) × ((j : ↥(T \ S)) → H j.1) => e.symm p ⟨i, hi⟩) =
          fun p => p.2 ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩ := by
        funext p; simp [e, h]
      rw [hfn]
      exact (continuous_apply _).comp continuous_snd
  have h1 := avg_iso e hc_to hc_inv (fun p => F p.1)
  change avg (fun k : (i : ↥T) → H i.1 => F (e k).1) = avg F
  rw [h1]
  exact avg_prod_fst F hF

end ProductAverages

section GlobalSetup

variable {n : ℕ}

def Rf (h : FinG n) : Module.End ℂ (FinFun n) where
  toFun f g := f (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Rf_apply (h : FinG n) (f : FinFun n) (g : FinG n) : Rf h f g = f (g * h) := rfl

theorem Rf_mul (h₁ h₂ : FinG n) (f : FinFun n) : Rf (h₁ * h₂) f = Rf h₁ (Rf h₂ f) := by
  funext g; exact congrArg f (mul_assoc g h₁ h₂).symm

theorem Rf_one (f : FinFun n) : Rf (1 : FinG n) f = f := by
  funext g; exact congrArg f (mul_one g)

theorem mem_PiFin_spherical (α : ℕ → Fin n → ℂ) : spherical α ∈ PiFin α :=
  Submodule.subset_span ⟨1, funext fun g => congrArg (spherical α) (mul_one g)⟩

theorem PiFin_Rf (α : ℕ → Fin n → ℂ) (h : FinG n) {φ : FinFun n} (hφ : φ ∈ PiFin α) :
    Rf h φ ∈ PiFin α := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨h * x, ?_⟩
    funext g
    change spherical α (g * (h * x)) = spherical α (g * h * x)
    rw [mul_assoc]
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c _ _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

def GlobalUnit (α : ℕ → Fin n → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : Fin n, ‖α p i‖ = 1

theorem GlobalUnit.unitsAt {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) : UnitsAt α :=
  fun p hp i => norm_ne_zero_iff.mp (by rw [hα p hp i]; exact one_ne_zero)

theorem GlobalUnit.atPlace {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place) (i : Fin n) :
    ‖α (pr v) i‖ = 1 :=
  hα (pr v) Fact.out i

theorem GlobalUnit.inv {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) :
    GlobalUnit (fun p i => (α p i)⁻¹) :=
  fun p hp i => by rw [norm_inv, hα p hp i, inv_one]

def GlobalPaired (α : ℕ → Fin n → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ m : ℕ, IsPaired (α p) m

theorem GlobalPaired.unit {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) : GlobalUnit α :=
  fun p hp i => (hα p hp).choose_spec.unit i

abbrev LocalSpace (α : ℕ → Fin n → ℂ) (v : Place) :=
  cyclic (p := pr v) (vector (normChar α (pr v)))

abbrev GS (n : ℕ) (S : Finset Place) := (v : ↥S) → G (pr v.1) n

abbrev KS (n : ℕ) (S : Finset Place) := (v : ↥S) → K (pr v.1) n

def glueS (S : Finset Place) : GS n S →* FinG n where
  toFun x := {
    val := ofLocal (fun w => if hw : w ∈ S then
        ((ofP w (x ⟨w, hw⟩) : GL (Fin n) (Loc w)) : Matrix (Fin n) (Fin n) (Loc w)) else 1)
      (S.finite_toSet.eventually_cofinite_notMem.mono fun w hw => by
        rw [dite_eq_right (Finset.mem_coe.not.mp hw)]
        exact isIntMat_one w)
    inv := ofLocal (fun w => if hw : w ∈ S then
        (((ofP w (x ⟨w, hw⟩))⁻¹ : GL (Fin n) (Loc w)) : Matrix (Fin n) (Fin n) (Loc w)) else 1)
      (S.finite_toSet.eventually_cofinite_notMem.mono fun w hw => by
        rw [dite_eq_right (Finset.mem_coe.not.mp hw)]
        exact isIntMat_one w)
    val_inv := matrix_ext_loc fun w => by
      rw [loc_mul, loc_one]
      change (if hw : w ∈ S then _ else 1) * (if hw : w ∈ S then _ else 1) = 1
      split_ifs with hw
      · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      · exact one_mul 1
    inv_val := matrix_ext_loc fun w => by
      rw [loc_mul, loc_one]
      change (if hw : w ∈ S then _ else 1) * (if hw : w ∈ S then _ else 1) = 1
      split_ifs with hw
      · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      · exact one_mul 1 }
  map_one' := by
    ext1
    refine matrix_ext_loc fun w => ?_
    rw [Units.val_one, loc_one]
    change (if hw : w ∈ S then _ else 1) = 1
    split_ifs <;> simp
  map_mul' x y := by
    ext1
    refine matrix_ext_loc fun w => ?_
    rw [Units.val_mul, loc_mul]
    change (if hw : w ∈ S then ((ofP w ((x * y) ⟨w, hw⟩) : GL (Fin n) (Loc w)) :
        Matrix (Fin n) (Fin n) (Loc w)) else 1) =
      (if hw : w ∈ S then ((ofP w (x ⟨w, hw⟩) : GL (Fin n) (Loc w)) :
        Matrix (Fin n) (Fin n) (Loc w)) else 1) *
      (if hw : w ∈ S then ((ofP w (y ⟨w, hw⟩) : GL (Fin n) (Loc w)) :
        Matrix (Fin n) (Fin n) (Loc w)) else 1)
    by_cases hw : w ∈ S
    · rw [dite_eq_left hw, dite_eq_left hw, dite_eq_left hw, Pi.mul_apply, map_mul, Units.val_mul]
    · rw [dite_eq_right hw, dite_eq_right hw, dite_eq_right hw, Matrix.one_mul]

theorem locP_glueS_mem (S : Finset Place) (x : GS n S) {w : Place} (hw : w ∈ S) :
    locP w (glueS S x) = x ⟨w, hw⟩ := by
  simp only [locP, MonoidHom.comp_apply]
  have hloc : locG w (glueS S x) = ofP w (x ⟨w, hw⟩) := by
    ext1
    change (if hw' : w ∈ S then _ else 1) = _
    rw [dite_eq_left hw]
  rw [hloc, toP_ofP]

theorem locP_glueS_notMem (S : Finset Place) (x : GS n S) {w : Place} (hw : w ∉ S) :
    locP w (glueS S x) = 1 := by
  simp only [locP, MonoidHom.comp_apply]
  have hloc : locG w (glueS S x) = 1 := by
    ext1
    change (if hw' : w ∈ S then _ else 1) = 1
    rw [dite_eq_right hw]
  rw [hloc, map_one]

theorem cutGL_eq_glueS (S : Finset Place) (g : FinG n) :
    cutGL (S : Set Place) g = glueS S (fun v => locP v.1 g) := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [loc_cutGL]
  have hrhs : loc w ((glueS S (fun v => locP v.1 g) : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) =
      if hw : w ∈ S then ((ofP w (locP w g) : GL (Fin n) (Loc w)) : Matrix (Fin n) (Fin n) (Loc w))
      else 1 := rfl
  rw [hrhs]
  by_cases hw : w ∈ S
  · rw [ite_eq_left (Finset.mem_coe.mpr hw), dite_eq_left hw]
    simp only [locP, MonoidHom.comp_apply, RS.ofP_toP]
    rfl
  · rw [ite_eq_right (Finset.mem_coe.not.mpr hw), dite_eq_right hw]

theorem split_S (S : Finset Place) (g : FinG n) :
    g = glueS S (fun v => locP v.1 g) * cutGL (S : Set Place)ᶜ g := by
  rw [← cutGL_eq_glueS, cutGL_mul_cutGL_compl]

theorem cutGL_compl_glueS (S : Finset Place) (x : GS n S) :
    cutGL (S : Set Place)ᶜ (glueS S x) = 1 := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [loc_cutGL, Units.val_one, loc_one]
  by_cases hw : w ∈ S
  · have hw' : w ∉ (S : Set Place)ᶜ := by simp [hw]
    rw [ite_eq_right hw']
  · have hw' : w ∈ (S : Set Place)ᶜ := by simp [hw]
    rw [ite_eq_left hw']
    change (if hw'' : w ∈ S then _ else 1) = 1
    rw [dite_eq_right hw]

theorem glueS_comm_cutGL_compl (S : Finset Place) (x : GS n S) (g : FinG n) :
    glueS S x * cutGL (S : Set Place)ᶜ g = cutGL (S : Set Place)ᶜ g * glueS S x := by
  ext1
  refine matrix_ext_loc fun w => ?_
  rw [Units.val_mul, Units.val_mul, loc_mul, loc_mul, loc_cutGL]
  by_cases hw : w ∈ S
  · have hw' : w ∉ (S : Set Place)ᶜ := by simp [hw]
    rw [ite_eq_right hw', Matrix.mul_one, Matrix.one_mul]
  · have hloc : loc w ((glueS S x : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 := by
      change (if hw' : w ∈ S then _ else 1) = 1
      rw [dite_eq_right hw]
    rw [hloc, Matrix.mul_one, Matrix.one_mul]

theorem locP_mem_K_iff (v : Place) (g : FinG n) :
    locP v g ∈ K (pr v) n ↔
      IsIntMat (loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
      IsIntMat (loc v ((g⁻¹ : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles)) := by
  rw [K, mem_K_iff, ← map_inv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => (mem_integers_iff v _).mpr (h1 i j),
      fun i j => (mem_integers_iff v _).mpr (h2 i j)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => (mem_integers_iff v _).mp (h1 i j),
      fun i j => (mem_integers_iff v _).mp (h2 i j)⟩

theorem glueS_mem_Kf (S : Finset Place) (k : KS n S) :
    glueS S (fun v => (k v).val) ∈ Kf n := by
  intro w
  rw [← locP_mem_K_iff]
  by_cases hw : w ∈ S
  · rw [locP_glueS_mem S _ hw]
    exact (k ⟨w, hw⟩).property
  · rw [locP_glueS_notMem S _ hw]
    exact (K (pr w) n).one_mem

theorem exists_bad_places (h : FinG n) :
    ∃ S : Finset Place, ∀ v ∉ S, locP v h ∈ K (pr v) n := by
  have hev : ∀ᶠ v in cofinite, IsIntMat (loc v (h : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
      IsIntMat (loc v ((h⁻¹ : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles)) :=
    (eventually_isIntMat_loc _).and (eventually_isIntMat_loc _)
  have hfin := Filter.eventually_cofinite.mp hev
  refine ⟨hfin.toFinset, fun v hv => (locP_mem_K_iff v h).mpr ?_⟩
  by_contra hc
  exact hv (hfin.mem_toFinset.mpr hc)

theorem cutGL_compl_mem_Kf_of_locP (S : Finset Place) {h : FinG n}
    (hh : ∀ v ∉ S, locP v h ∈ K (pr v) n) : cutGL (S : Set Place)ᶜ h ∈ Kf n :=
  cutGL_compl_mem_Kf h (S : Set Place) fun v hv => (locP_mem_K_iff v h).mp (hh v hv)

theorem upper_cutGL (S : Set Place) {b : FinG n} (hb : Upper b) : Upper (cutGL S b) := by
  intro i j hij
  apply IsDedekindDomain.FiniteAdeleRing.ext ℚ
  intro w
  have h1 := congrFun (congrFun (loc_cutGL S b w) i) j
  change ((cutGL S b : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) i j w = 0
  rw [← loc_apply, h1]
  by_cases hw : w ∈ S
  · rw [ite_eq_left hw, loc_apply, hb hij]; rfl
  · rw [ite_eq_right hw, Matrix.one_apply_ne (ne_of_gt (show j < i from hij))]

theorem cutGL_mem_Kf (S : Set Place) {k : FinG n} (hk : k ∈ Kf n) : cutGL S k ∈ Kf n := by
  intro w
  rw [← map_inv, loc_cutGL, loc_cutGL]
  by_cases hw : w ∈ S
  · rw [ite_eq_left hw, ite_eq_left hw]; exact hk w
  · rw [ite_eq_right hw, ite_eq_right hw]; exact ⟨isIntMat_one w, isIntMat_one w⟩

theorem component_eq_value (α : ℕ → Fin n → ℂ) (b : FinG n) (v : Place) :
    component α b v = value (normChar α (pr v)) (locP v b) := rfl

theorem spherical_eq_prod_mul_compl {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    (S : Finset Place) (g : FinG n) :
    spherical α g =
      (∏ v : ↥S, vector (normChar α (pr v.1)) (locP v.1 g)) *
        spherical α (cutGL (S : Set Place)ᶜ g) := by
  obtain ⟨b, hb, k, hk, rfl⟩ := finite_iw g
  rw [spherical_iw hα.unitsAt hb hk, map_mul,
    spherical_iw hα.unitsAt (upper_cutGL _ hb) (cutGL_mem_Kf _ hk)]
  have hvec : ∀ v : ↥S, vector (normChar α (pr v.1)) (locP v.1 (b * k)) = component α b v.1 := by
    intro v
    have ha : ∀ i, normChar α (pr v.1) i ≠ 0 := normChar_nz (p := pr v.1) (hα.atPlace v.1)
    rw [map_mul, vector_iw ha (local_upper v.1 hb) (local_compact v.1 hk), component_eq_value]
  simp_rw [hvec]
  unfold finChar
  have hcomp_c : ∀ w : Place, component α (cutGL (S : Set Place)ᶜ b) w =
      if w ∈ S then 1 else component α b w := by
    intro w
    by_cases hw : w ∈ S
    · rw [ite_eq_left hw]
      have hw' : w ∉ (S : Set Place)ᶜ := by simp [hw]
      unfold component
      refine prod_eq_one fun i _ => ?_
      have hd : diag w (cutGL (S : Set Place)ᶜ b) i = 1 := by
        unfold diag
        rw [localComponent_eq_loc, loc_cutGL, ite_eq_right hw', Matrix.one_apply_eq, map_one]
      rw [hd, Padic.valuation_one, zpow_zero]
    · rw [ite_eq_right hw]
      have hw' : w ∈ (S : Set Place)ᶜ := by simp [hw]
      unfold component
      refine prod_congr rfl fun i _ => ?_
      have hd : diag w (cutGL (S : Set Place)ᶜ b) i = diag w b i := by
        unfold diag
        rw [localComponent_eq_loc, loc_cutGL, ite_eq_left hw']
        rfl
      rw [hd]
  have hprod_fin : (∏ v : ↥S, component α b v.1) =
      ∏ᶠ w : Place, if w ∈ S then component α b w else 1 := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra hnot
      have hnot' : w ∉ S := Finset.mem_coe.not.mp hnot
      simp only [Function.mem_mulSupport, ite_eq_right hnot', ne_eq, not_true_eq_false] at hw)]
    rw [← Finset.prod_coe_sort S]
    refine prod_congr rfl fun v _ => by rw [ite_eq_left v.2]
  have hsup1 : Function.HasFiniteMulSupport (fun w : Place => if w ∈ S then component α b w else 1) :=
    S.finite_toSet.subset fun w hw => by
      by_contra hnot
      have hnot' : w ∉ S := Finset.mem_coe.not.mp hnot
      simp only [Function.mem_mulSupport, ite_eq_right hnot', ne_eq, not_true_eq_false] at hw
  have hsup2 : Function.HasFiniteMulSupport (component α (cutGL (S : Set Place)ᶜ b)) :=
    component_support α (upper_cutGL _ hb)
  rw [hprod_fin, ← finprod_mul_distrib hsup1 hsup2]
  congr 1
  funext w
  rw [hcomp_c w]
  by_cases hw : w ∈ S <;> simp [hw]

theorem spherical_Kf {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {k : FinG n} (hk : k ∈ Kf n) :
    spherical α k = 1 := by
  rw [← one_mul k, spherical_right hα.unitsAt 1 hk, spherical_one hα.unitsAt]

theorem PiFin_left_upper {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {φ : FinFun n}
    (hφ : φ ∈ PiFin α) {b : FinG n} (hb : Upper b) (g : FinG n) :
    φ (b * g) = finChar α b * φ g := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨h, rfl⟩
    dsimp only
    rw [mul_assoc, spherical_left hα.unitsAt hb]
  · simp
  · intro f₁ f₂ _ _ ih₁ ih₂
    simp only [Pi.add_apply, ih₁, ih₂, mul_add]
  · intro c f₁ _ ih₁
    simp only [Pi.smul_apply, smul_eq_mul, ih₁]
    ring

end GlobalSetup

section RestrictedTensorProduct

variable {n : ℕ}

def RS_act {S : Finset Place} (x : GS n S) : Module.End ℂ (GS n S → ℂ) where
  toFun F y := F (fun v => y v * x v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pureTensor (α : ℕ → Fin n → ℂ) (S : Finset Place) (f : (v : ↥S) → LocalSpace α v.1) :
    GS n S → ℂ :=
  fun x => ∏ v : ↥S, (f v).val (x v)

def TensorS (α : ℕ → Fin n → ℂ) (S : Finset Place) : Submodule ℂ (GS n S → ℂ) :=
  Submodule.span ℂ (Set.range (pureTensor α S))

def liftSLin (α : ℕ → Fin n → ℂ) (S : Finset Place) : (GS n S → ℂ) →ₗ[ℂ] FinFun n where
  toFun F g := F (fun v => locP v.1 g) * spherical α (cutGL (S : Set Place)ᶜ g)
  map_add' F₁ F₂ := by funext g; simp [add_mul]
  map_smul' c F := by funext g; simp [mul_assoc]

def evalSLin (S : Finset Place) : FinFun n →ₗ[ℂ] (GS n S → ℂ) where
  toFun φ x := φ (glueS S x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalSLin_liftSLin {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place)
    (F : GS n S → ℂ) : evalSLin S (liftSLin α S F) = F := by
  funext x
  change F (fun v => locP v.1 (glueS S x)) * spherical α (cutGL (S : Set Place)ᶜ (glueS S x)) = F x
  have h1 : (fun v : ↥S => locP v.1 (glueS S x)) = x := funext fun v => locP_glueS_mem S x v.2
  rw [h1, cutGL_compl_glueS, spherical_one hα.unitsAt, mul_one]

theorem liftSLin_injective {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place) :
    Function.Injective (liftSLin α S) :=
  Function.LeftInverse.injective (evalSLin_liftSLin hα S)

theorem liftSLin_Rf_glueS (α : ℕ → Fin n → ℂ) (S : Finset Place) (x : GS n S) (F : GS n S → ℂ) :
    Rf (glueS S x) (liftSLin α S F) = liftSLin α S (RS_act x F) := by
  funext g
  change F (fun v => locP v.1 (g * glueS S x)) *
      spherical α (cutGL (S : Set Place)ᶜ (g * glueS S x)) =
    F (fun v => locP v.1 g * x v) * spherical α (cutGL (S : Set Place)ᶜ g)
  have h1 : (fun v : ↥S => locP v.1 (g * glueS S x)) = fun v => locP v.1 g * x v := by
    funext v
    rw [map_mul, locP_glueS_mem S x v.2]
  rw [h1, map_mul, cutGL_compl_glueS, mul_one]

theorem liftSLin_Rf_of_good {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place)
    {h : FinG n} (hh : ∀ v ∉ S, locP v h ∈ K (pr v) n) (F : GS n S → ℂ) :
    Rf h (liftSLin α S F) = liftSLin α S (RS_act (fun v => locP v.1 h) F) := by
  funext g
  change F (fun v => locP v.1 (g * h)) * spherical α (cutGL (S : Set Place)ᶜ (g * h)) =
    F (fun v => locP v.1 g * locP v.1 h) * spherical α (cutGL (S : Set Place)ᶜ g)
  simp only [map_mul]
  rw [spherical_right hα.unitsAt _ (cutGL_compl_mem_Kf_of_locP S hh)]

theorem liftSLin_spherical {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place) :
    liftSLin α S (pureTensor α S fun v => ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩) =
      spherical α := by
  funext g
  exact (spherical_eq_prod_mul_compl hα S g).symm

theorem pureTensor_mem_PiFin_aux {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) :
    ∀ T : Finset Place, ∀ f : (v : ↥T) → LocalSpace α v.1,
      liftSLin α T (pureTensor α T f) ∈ PiFin α := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro f
    have h1 : liftSLin α ∅ (pureTensor α ∅ f) = spherical α := by
      funext g
      change (∏ v : ↥(∅ : Finset Place), (f v).val (locP v.1 g)) *
          spherical α (cutGL ((∅ : Finset Place) : Set Place)ᶜ g) = spherical α g
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.coe_empty]
      have hcut : cutGL (∅ : Set Place)ᶜ g = g := by
        have h := cutGL_mul_cutGL_compl (∅ : Set Place) g
        rwa [cutGL_empty, one_mul] at h
      rw [hcut]
    rw [h1]
    exact mem_PiFin_spherical α
  | insert a T ha ih =>
    intro f
    let f0 : LocalSpace α a := f ⟨a, mem_insert_self a T⟩
    let fT : (v : ↥T) → LocalSpace α v.1 := fun v => f ⟨v.1, mem_insert_of_mem v.2⟩
    suffices H : ∀ u : Fun (pr a) n, u ∈ LocalSpace α a →
        liftSLin α (insert a T) (fun x => u (x ⟨a, mem_insert_self a T⟩) *
          pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) ∈ PiFin α by
      have heq : pureTensor α (insert a T) f =
          fun x => f0.val (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩) := by
        funext x
        unfold pureTensor
        rw [← mul_prod_erase univ _ (mem_univ (⟨a, mem_insert_self a T⟩ : ↥(insert a T)))]
        congr 1
        symm
        refine Finset.prod_nbij (fun v : ↥T => (⟨v.1, mem_insert_of_mem v.2⟩ : ↥(insert a T)))
          (fun v _ => mem_erase.mpr ⟨fun h => ha (by
            have h' : v.1 = a := congrArg Subtype.val h
            exact h' ▸ v.2), mem_univ _⟩)
          (fun v₁ _ v₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun v hv => ?_)
          (fun _ _ => rfl)
        have hne : v.1 ≠ a := fun h => (mem_erase.mp hv).1 (Subtype.ext h)
        exact ⟨⟨v.1, (mem_insert.mp v.2).resolve_left hne⟩, mem_univ _, rfl⟩
      rw [heq]
      exact H f0.val f0.2
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x0, rfl⟩
      have heq : liftSLin α (insert a T) (fun x => R x0 (vector (normChar α (pr a)))
            (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) =
          Rf (iota a x0) (liftSLin α T (pureTensor α T fT)) := by
        funext g
        change vector (normChar α (pr a)) (locP a g * x0) *
            (∏ v : ↥T, (fT v).val (locP v.1 g)) *
            spherical α (cutGL ((insert a T : Finset Place) : Set Place)ᶜ g) =
          (∏ v : ↥T, (fT v).val (locP v.1 (g * iota a x0))) *
            spherical α (cutGL (T : Set Place)ᶜ (g * iota a x0))
        have hlocT : ∀ v : ↥T, locP v.1 (g * iota a x0) = locP v.1 g := by
          intro v
          have hne : v.1 ≠ a := fun h => ha (h ▸ v.2)
          rw [map_mul]
          have h1 : locP v.1 (iota a x0) = 1 := by
            simp only [locP, iota, MonoidHom.comp_apply]
            have h2 : locG v.1 (liftGL a (ofP a x0)) = 1 := by
              ext1; exact localComponent_liftGL_ne hne _
            rw [h2, map_one]
          rw [h1, mul_one]
        simp_rw [hlocT]
        have hsph := spherical_eq_prod_mul_compl hα {a} (cutGL (T : Set Place)ᶜ (g * iota a x0))
        have hloca : locP a (cutGL (T : Set Place)ᶜ (g * iota a x0)) = locP a g * x0 := by
          rw [map_mul, map_mul]
          have hc1 : locP a (cutGL (T : Set Place)ᶜ g) = locP a g := by
            simp only [locP, MonoidHom.comp_apply]
            congr 1; ext1
            change loc a ((cutGL (T : Set Place)ᶜ g : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) = _
            rw [loc_cutGL, ite_eq_left (by simp [ha])]
            rfl
          have hc2 : locP a (cutGL (T : Set Place)ᶜ (iota a x0)) = x0 := by
            simp only [locP, MonoidHom.comp_apply]
            have h3 : locG a (cutGL (T : Set Place)ᶜ (iota a x0)) = locG a (iota a x0) := by
              ext1
              change loc a ((cutGL (T : Set Place)ᶜ (iota a x0) : FinG n) :
                Matrix (Fin n) (Fin n) FiniteAdeles) = _
              rw [loc_cutGL, ite_eq_left (by simp [ha])]
              rfl
            rw [h3]
            exact locP_iota a x0
          rw [hc1, hc2]
        have hcut2 : cutGL (({a} : Finset Place) : Set Place)ᶜ (cutGL (T : Set Place)ᶜ (g * iota a x0)) =
            cutGL ((insert a T : Finset Place) : Set Place)ᶜ g := by
          ext1
          refine matrix_ext_loc fun w => ?_
          rw [Finset.coe_singleton, loc_cutGL, loc_cutGL, Units.val_mul, loc_mul, loc_cutGL]
          by_cases hwa : w = a
          · subst hwa; simp
          · have h1 : w ∈ ({a} : Set Place)ᶜ := by simp [hwa]
            rw [ite_eq_left h1]
            have hloc_iota : loc w ((iota a x0 : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 :=
              localComponent_liftGL_ne hwa _
            rw [hloc_iota, Matrix.mul_one]
            by_cases hwT : w ∈ T
            · simp [hwT]
            · simp [hwT, hwa]
        have hprod_s : (∏ v : ↥({a} : Finset Place),
            vector (normChar α (pr v.1)) (locP v.1 (cutGL (T : Set Place)ᶜ (g * iota a x0)))) =
            vector (normChar α (pr a)) (locP a (cutGL (T : Set Place)ᶜ (g * iota a x0))) := by
          rw [Finset.prod_coe_sort ({a} : Finset Place)
            (fun v => vector (normChar α (pr v)) (locP v (cutGL (T : Set Place)ᶜ (g * iota a x0)))),
            Finset.prod_singleton]
        rw [hsph, hprod_s, hloca, hcut2]
        ring
      rw [heq]
      exact PiFin_Rf α (iota a x0) (ih fT)
    · have h0 : liftSLin α (insert a T) (fun x => (0 : Fun (pr a) n) (x ⟨a, mem_insert_self a T⟩) *
          pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) = 0 := by
        funext g; simp [liftSLin]
      rw [h0]
      exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ ih₁ ih₂
      have hadd : liftSLin α (insert a T) (fun x => (u₁ + u₂) (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) =
          liftSLin α (insert a T) (fun x => u₁ (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) +
          liftSLin α (insert a T) (fun x => u₂ (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) := by
        funext g; simp [liftSLin, add_mul]
      rw [hadd]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro c u₁ _ ih₁
      have hsm : liftSLin α (insert a T) (fun x => (c • u₁) (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) =
          c • liftSLin α (insert a T) (fun x => u₁ (x ⟨a, mem_insert_self a T⟩) *
            pureTensor α T fT (fun v => x ⟨v.1, mem_insert_of_mem v.2⟩)) := by
        funext g; simp [liftSLin, mul_assoc]
      rw [hsm]
      exact Submodule.smul_mem _ c ih₁

def PiFinS (α : ℕ → Fin n → ℂ) (S : Finset Place) : Submodule ℂ (FinFun n) :=
  (TensorS α S).map (liftSLin α S)

theorem PiFinS_le_PiFin {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place) :
    PiFinS α S ≤ PiFin α := by
  rw [PiFinS, TensorS, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  exact pureTensor_mem_PiFin_aux hα S f

theorem liftSLin_subset {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S T : Finset Place}
    (hST : S ⊆ T) (F : GS n S → ℂ) :
    liftSLin α S F =
      liftSLin α T (fun x => F (fun v => x ⟨v.1, hST v.2⟩) *
        ∏ v ∈ T.attach.filter (fun v => v.1 ∉ S), vector (normChar α (pr v.1)) (x v)) := by
  funext g
  change F (fun v => locP v.1 g) * spherical α (cutGL (S : Set Place)ᶜ g) =
    (F (fun v => locP v.1 g) *
      ∏ v ∈ T.attach.filter (fun v => v.1 ∉ S), vector (normChar α (pr v.1)) (locP v.1 g)) *
      spherical α (cutGL (T : Set Place)ᶜ g)
  rw [mul_assoc]
  congr 1
  have h1 := spherical_eq_prod_mul_compl hα (T \ S) (cutGL (S : Set Place)ᶜ g)
  have hcut : cutGL ((T \ S : Finset Place) : Set Place)ᶜ (cutGL (S : Set Place)ᶜ g) =
      cutGL (T : Set Place)ᶜ g := by
    ext1
    refine matrix_ext_loc fun w => ?_
    rw [loc_cutGL, loc_cutGL, loc_cutGL]
    by_cases hwT : w ∈ T
    · by_cases hwS : w ∈ S
      · simp [hwT, hwS]
      · simp [hwT, hwS]
    · have hwS : w ∉ S := fun h => hwT (hST h)
      simp [hwT, hwS]
  rw [h1, hcut]
  congr 1
  refine Finset.prod_nbij (fun v : ↥(T \ S) => (⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ : ↥T))
    (fun v _ => mem_filter.mpr ⟨mem_attach _ _, (Finset.mem_sdiff.mp v.2).2⟩)
    (fun v₁ _ v₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun v hv => ⟨⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, (mem_filter.mp hv).2⟩⟩, mem_univ _, rfl⟩)
    (fun v _ => ?_)
  have hloc : locP v.1 (cutGL (S : Set Place)ᶜ g) = locP v.1 g := by
    simp only [locP, MonoidHom.comp_apply]
    congr 1; ext1
    change loc v.1 ((cutGL (S : Set Place)ᶜ g : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) =
      loc v.1 (g : Matrix (Fin n) (Fin n) FiniteAdeles)
    rw [loc_cutGL, ite_eq_left (by simp [(Finset.mem_sdiff.mp v.2).2])]
  rw [hloc]

theorem PiFinS_mono {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S T : Finset Place} (hST : S ⊆ T) :
    PiFinS α S ≤ PiFinS α T := by
  rw [PiFinS, TensorS, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  let fT : (v : ↥T) → LocalSpace α v.1 := fun v =>
    if hv : v.1 ∈ S then f ⟨v.1, hv⟩ else ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩
  refine ⟨pureTensor α T fT, Submodule.subset_span ⟨fT, rfl⟩, ?_⟩
  rw [liftSLin_subset hα hST (pureTensor α S f)]
  congr 1
  funext x
  unfold pureTensor
  rw [← prod_filter_mul_prod_filter_not (univ : Finset ↥T) (fun v : ↥T => v.1 ∈ S)]
  congr 1
  · symm
    refine Finset.prod_nbij (fun v : ↥S => (⟨v.1, hST v.2⟩ : ↥T))
      (fun v _ => mem_filter.mpr ⟨mem_univ _, v.2⟩)
      (fun v₁ _ v₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun v hv => ⟨⟨v.1, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩)
      (fun v _ => by simp [fT, v.2])
  · refine prod_congr (by ext v; simp) fun v hv => ?_
    have hv' : v.1 ∉ S := (mem_filter.mp hv).2
    simp [fT, hv']

theorem exists_PiFinS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {φ : FinFun n} (hφ : φ ∈ PiFin α) :
    ∃ S : Finset Place, φ ∈ PiFinS α S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨h, rfl⟩
    obtain ⟨S, hS⟩ := exists_bad_places h
    refine ⟨S, pureTensor α S (fun v => ⟨R (locP v.1 h) (vector (normChar α (pr v.1))),
      cyclic_R _ _ (mem_cyclic _)⟩), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    have h1 := liftSLin_Rf_of_good hα S hS
      (pureTensor α S fun v => ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩)
    rw [liftSLin_spherical hα S] at h1
    exact h1.symm
  · exact ⟨∅, Submodule.zero_mem _⟩
  · intro φ₁ φ₂ _ _ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    exact ⟨S₁ ∪ S₂, Submodule.add_mem _ (PiFinS_mono hα subset_union_left h₁)
      (PiFinS_mono hα subset_union_right h₂)⟩
  · intro c φ₁ _ ⟨S, hS⟩
    exact ⟨S, Submodule.smul_mem _ c hS⟩

theorem evalSLin_mem_TensorS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {φ : FinFun n} (hφ : φ ∈ PiFinS α S) : evalSLin S φ ∈ TensorS α S := by
  rcases hφ with ⟨F, hF, rfl⟩
  rwa [evalSLin_liftSLin hα S F]

theorem liftSLin_evalSLin_of_mem {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {φ : FinFun n} (hφ : φ ∈ PiFinS α S) : liftSLin α S (evalSLin S φ) = φ := by
  rcases hφ with ⟨F, _, rfl⟩
  rw [evalSLin_liftSLin hα S F]

theorem linearIndependent_finset_prod {X κ : Place → Type*}
    (F : ∀ v : Place, κ v → X v → ℂ) (hF : ∀ v, LinearIndependent ℂ (F v))
    (S : Finset Place) :
    LinearIndependent ℂ (fun (p : ∀ v : ↥S, κ v.1) (x : ∀ v : ↥S, X v.1) =>
      ∏ v : ↥S, F v.1 (p v) (x v)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [linearIndependent_iff']
    intro s c hc p hp
    have h1 := congrFun hc (fun v => (Finset.notMem_empty v.1 v.2).elim)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Pi.zero_apply] at h1
    have hsub : s = {p} := by
      ext q
      constructor
      · intro _
        rw [mem_singleton]
        funext v
        exact (Finset.notMem_empty v.1 v.2).elim
      · intro hq
        rwa [mem_singleton.mp hq]
    rwa [hsub, sum_singleton] at h1
  | insert a S ha ih =>
    rw [linearIndependent_iff']
    intro s c hc p₀ hp₀
    let head : (∀ v : ↥(insert a S), κ v.1) → κ a := fun p => p ⟨a, mem_insert_self a S⟩
    let tail : (∀ v : ↥(insert a S), κ v.1) → (∀ v : ↥S, κ v.1) :=
      fun p v => p ⟨v.1, mem_insert_of_mem v.2⟩
    let consP : κ a → (∀ v : ↥S, κ v.1) → (∀ v : ↥(insert a S), κ v.1) :=
      fun k q v => if h : v.1 = a then h.symm ▸ k else q ⟨v.1, (mem_insert.mp v.2).resolve_left h⟩
    let consX : X a → (∀ v : ↥S, X v.1) → (∀ v : ↥(insert a S), X v.1) :=
      fun x0 y v => if h : v.1 = a then h.symm ▸ x0 else y ⟨v.1, (mem_insert.mp v.2).resolve_left h⟩
    have hcons_ht : ∀ p, consP (head p) (tail p) = p := by
      intro p; funext ⟨v, hv⟩
      by_cases h : v = a
      · subst h; simp [consP, head]
      · simp [consP, tail, h]
    have hhead_cons : ∀ k q, head (consP k q) = k := fun k q => by simp [head, consP]
    have htail_cons : ∀ k q, tail (consP k q) = q := fun k q => by
      funext ⟨v, hv⟩
      have hne : v ≠ a := fun h => ha (h ▸ hv)
      simp [tail, consP, hne]
    have hprod_cons : ∀ (k : κ a) (q : ∀ v : ↥S, κ v.1) (x0 : X a) (y : ∀ v : ↥S, X v.1),
        (∏ v : ↥(insert a S), F v.1 (consP k q v) (consX x0 y v)) =
          F a k x0 * ∏ v : ↥S, F v.1 (q v) (y v) := by
      intro k q x0 y
      rw [← mul_prod_erase univ _ (mem_univ (⟨a, mem_insert_self a S⟩ : ↥(insert a S)))]
      simp only [consP, consX, ↓reduceDIte]
      congr 1
      symm
      refine Finset.prod_nbij (fun v : ↥S => (⟨v.1, mem_insert_of_mem v.2⟩ : ↥(insert a S)))
        (fun v _ => mem_erase.mpr ⟨fun h => ha (by
          have h' : v.1 = a := congrArg Subtype.val h
          exact h' ▸ v.2), mem_univ _⟩)
        (fun v₁ _ v₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun v hv => ?_)
        (fun v _ => ?_)
      · have hne : v.1 ≠ a := fun h => (mem_erase.mp hv).1 (Subtype.ext h)
        exact ⟨⟨v.1, (mem_insert.mp v.2).resolve_left hne⟩, mem_univ _, rfl⟩
      · have hne : v.1 ≠ a := fun h => ha (h ▸ v.2)
        simp [hne]
    let s1 : Finset (κ a) := s.image head
    let s2 : Finset (∀ v : ↥S, κ v.1) := s.image tail
    let c' : (∀ v : ↥(insert a S), κ v.1) → ℂ := fun p => if p ∈ s then c p else 0
    have hsum_all : ∀ (x0 : X a) (y : ∀ v : ↥S, X v.1),
        ∑ q ∈ s2, (∑ k ∈ s1, c' (consP k q) * F a k x0) * (∏ v : ↥S, F v.1 (q v) (y v)) = 0 := by
      intro x0 y
      have h0 := congrFun hc (consX x0 y)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      let emb : κ a × (∀ v : ↥S, κ v.1) ↪ (∀ v : ↥(insert a S), κ v.1) :=
        ⟨fun pq => consP pq.1 pq.2, fun pq1 pq2 he =>
          Prod.ext (by simpa [hhead_cons] using congrArg head he)
            (by simpa [htail_cons] using congrArg tail he)⟩
      have h1 : (∑ q ∈ s2, (∑ k ∈ s1, c' (consP k q) * F a k x0) * (∏ v : ↥S, F v.1 (q v) (y v))) =
          ∑ p ∈ (s1 ×ˢ s2).map emb,
            c' p * ∏ v : ↥(insert a S), F v.1 (p v) (consX x0 y v) := by
        rw [Finset.sum_map, Finset.sum_product_right]
        refine sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        refine sum_congr rfl fun k _ => ?_
        change c' (consP k q) * F a k x0 * (∏ v : ↥S, F v.1 (q v) (y v)) =
          c' (consP k q) * ∏ v : ↥(insert a S), F v.1 (consP k q v) (consX x0 y v)
        rw [hprod_cons, mul_assoc]
      rw [h1]
      have hsub : s ⊆ (s1 ×ˢ s2).map emb := by
        intro p hp
        exact mem_map.mpr ⟨(head p, tail p), mem_product.mpr ⟨mem_image_of_mem _ hp,
          mem_image_of_mem _ hp⟩, hcons_ht p⟩
      rw [← Finset.sum_subset hsub (fun p _ hns => by simp [c', hns])]
      calc ∑ p ∈ s, c' p * ∏ v : ↥(insert a S), F v.1 (p v) (consX x0 y v)
          = ∑ p ∈ s, c p * ∏ v : ↥(insert a S), F v.1 (p v) (consX x0 y v) :=
            sum_congr rfl fun p hp => by simp [c', hp]
        _ = 0 := h0
    have hcoeff_q : ∀ q ∈ s2, ∀ x0 : X a, ∑ k ∈ s1, c' (consP k q) * F a k x0 = 0 := by
      intro q hq x0
      have hlin : ∑ q' ∈ s2, (∑ k ∈ s1, c' (consP k q') * F a k x0) •
          (fun y : ∀ v : ↥S, X v.1 => ∏ v : ↥S, F v.1 (q' v) (y v)) = 0 := by
        funext y
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum_all x0 y
      exact linearIndependent_iff'.mp ih s2 _ hlin q hq
    have hcoeff_kq : ∀ q ∈ s2, ∀ k ∈ s1, c' (consP k q) = 0 := by
      intro q hq k hk
      have hlin : ∑ k' ∈ s1, c' (consP k' q) • F a k' = 0 := by
        funext x0
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoeff_q q hq x0
      exact linearIndependent_iff'.mp (hF a) s1 _ hlin k hk
    have h0 := hcoeff_kq (tail p₀) (mem_image_of_mem _ hp₀) (head p₀) (mem_image_of_mem _ hp₀)
    rwa [hcons_ht p₀, show c' p₀ = c p₀ by simp [c', hp₀]] at h0

abbrev LocalTensor (α : ℕ → Fin n → ℂ) (S : Finset Place) :=
  PiTensorProduct ℂ (fun v : ↥S => LocalSpace α v.1)

def pureTensorML (α : ℕ → Fin n → ℂ) (S : Finset Place) :
    MultilinearMap ℂ (fun v : ↥S => LocalSpace α v.1) (GS n S → ℂ) where
  toFun := pureTensor α S
  map_update_add' := fun f v0 x y => by
    funext g
    unfold pureTensor
    simp only [Pi.add_apply]
    rw [← mul_prod_erase univ _ (mem_univ v0), ← mul_prod_erase univ _ (mem_univ v0),
      ← mul_prod_erase univ _ (mem_univ v0)]
    simp only [Function.update_self, Submodule.coe_add, Pi.add_apply]
    have hsame : ∀ z : LocalSpace α v0.1,
        (∏ v ∈ univ.erase v0, (Function.update f v0 z v).val (g v)) =
          ∏ v ∈ univ.erase v0, (f v).val (g v) := fun z =>
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.mp hv).1]
    rw [hsame (x + y), hsame x, hsame y, add_mul]
  map_update_smul' := fun f v0 c x => by
    funext g
    unfold pureTensor
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_prod_erase univ _ (mem_univ v0), ← mul_prod_erase univ _ (mem_univ v0)]
    simp only [Function.update_self, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    have hsame : ∀ z : LocalSpace α v0.1,
        (∏ v ∈ univ.erase v0, (Function.update f v0 z v).val (g v)) =
          ∏ v ∈ univ.erase v0, (f v).val (g v) := fun z =>
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.mp hv).1]
    rw [hsame (c • x), hsame x, mul_assoc]

def tensorToFunS (α : ℕ → Fin n → ℂ) (S : Finset Place) :
    LocalTensor α S →ₗ[ℂ] (GS n S → ℂ) :=
  PiTensorProduct.lift (pureTensorML α S)

theorem tensorToFunS_tprod (α : ℕ → Fin n → ℂ) (S : Finset Place)
    (f : (v : ↥S) → LocalSpace α v.1) :
    tensorToFunS α S (PiTensorProduct.tprod ℂ f) = pureTensor α S f :=
  PiTensorProduct.lift.tprod f

theorem tensorToFunS_injective (α : ℕ → Fin n → ℂ) (S : Finset Place) :
    Function.Injective (tensorToFunS α S) := by
  let b : ∀ v : Place, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (LocalSpace α v)) ℂ
      (LocalSpace α v) := fun v => Module.Basis.ofVectorSpace ℂ (LocalSpace α v)
  let B := Basis.piTensorProduct (fun v : ↥S => b v.1)
  have hli : LinearIndependent ℂ (fun p => tensorToFunS α S (B p)) := by
    have h1 := linearIndependent_finset_prod
      (fun v i => (b v i).val)
      (fun v => (b v).linearIndependent.map' (LocalSpace α v).subtype (Submodule.ker_subtype _)) S
    convert h1 using 1
    funext p x
    rw [Basis.piTensorProduct_apply, tensorToFunS_tprod]
    rfl
  intro t₁ t₂ h
  rw [← sub_eq_zero]
  have ht : tensorToFunS α S (t₁ - t₂) = 0 := by rw [map_sub, h, sub_self]
  rw [← B.linearCombination_repr (t₁ - t₂), Finsupp.linearCombination_apply, Finsupp.sum] at ht ⊢
  rw [_root_.map_sum] at ht
  simp_rw [map_smul] at ht
  have h0 : ∀ p ∈ (B.repr (t₁ - t₂)).support, B.repr (t₁ - t₂) p = 0 :=
    linearIndependent_iff'.mp hli (B.repr (t₁ - t₂)).support (B.repr (t₁ - t₂)) ht
  exact Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_smul]

theorem range_tensorToFunS (α : ℕ → Fin n → ℂ) (S : Finset Place) :
    LinearMap.range (tensorToFunS α S) = TensorS α S := by
  rw [TensorS, ← Submodule.map_top, ← PiTensorProduct.span_tprod_eq_top, Submodule.map_span,
    ← Set.range_comp]
  congr 1
  ext F
  simp [tensorToFunS_tprod]

def tensorToPiFin (α : ℕ → Fin n → ℂ) (hα : GlobalUnit α) (S : Finset Place) :
    LocalTensor α S →ₗ[ℂ] PiFin α where
  toFun t := ⟨liftSLin α S (tensorToFunS α S t),
    PiFinS_le_PiFin hα S ⟨tensorToFunS α S t,
      range_tensorToFunS α S ▸ LinearMap.mem_range_self _ t, rfl⟩⟩
  map_add' _ _ := by ext g; simp [map_add]
  map_smul' _ _ := by ext g; simp [map_smul]

theorem tensorToPiFin_tprod {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place)
    (f : (v : ↥S) → LocalSpace α v.1) :
    (tensorToPiFin α hα S (PiTensorProduct.tprod ℂ f)).val = liftSLin α S (pureTensor α S f) := by
  change liftSLin α S (tensorToFunS α S (PiTensorProduct.tprod ℂ f)) = _
  rw [tensorToFunS_tprod]

theorem tensorToPiFin_injective {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place) :
    Function.Injective (tensorToPiFin α hα S) := fun _ _ h =>
  tensorToFunS_injective α S (liftSLin_injective hα S (congrArg Subtype.val h))

def extVec (α : ℕ → Fin n → ℂ) {S T : Finset Place} (f : (v : ↥S) → LocalSpace α v.1)
    (v : ↥T) : LocalSpace α v.1 :=
  if hv : v.1 ∈ S then f ⟨v.1, hv⟩ else ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩

theorem extVec_update (α : ℕ → Fin n → ℂ) {S T : Finset Place} (hST : S ≤ T) [DecidableEq ↥S]
    (f : (v : ↥S) → LocalSpace α v.1) (v0 : ↥S) (z : LocalSpace α v0.1) :
    extVec α (T := T) (Function.update f v0 z) =
      Function.update (extVec α (T := T) f) ⟨v0.1, hST v0.2⟩ z := by
  rcases v0 with ⟨v0, hv0⟩
  funext ⟨v, hvT⟩
  by_cases h : v = v0
  · subst v
    change extVec α (T := T) (Function.update f ⟨v0, hv0⟩ z) ⟨v0, hST hv0⟩ =
      Function.update (extVec α (T := T) f) ⟨v0, hST hv0⟩ z ⟨v0, hST hv0⟩
    rw [Function.update_self]
    simp [extVec, hv0]
  · have hne : (⟨v, hvT⟩ : ↥T) ≠ ⟨v0, hST hv0⟩ := fun he => h (congrArg Subtype.val he)
    rw [Function.update_of_ne hne]
    by_cases hvS : v ∈ S
    · have hneS : (⟨v, hvS⟩ : ↥S) ≠ ⟨v0, hv0⟩ := fun he => h (congrArg Subtype.val he)
      simp [extVec, hvS, Function.update_of_ne hneS]
    · simp [extVec, hvS]

def tensorTransition (α : ℕ → Fin n → ℂ) (S T : Finset Place) (hST : S ≤ T) :
    LocalTensor α S →ₗ[ℂ] LocalTensor α T :=
  PiTensorProduct.lift {
    toFun := fun f => PiTensorProduct.tprod ℂ (extVec α (T := T) f)
    map_update_add' := fun f v0 x y => by
      rw [extVec_update α hST, extVec_update α hST, extVec_update α hST,
        MultilinearMap.map_update_add]
    map_update_smul' := fun f v0 c x => by
      rw [extVec_update α hST, extVec_update α hST, MultilinearMap.map_update_smul] }

theorem tensorTransition_tprod (α : ℕ → Fin n → ℂ) (S T : Finset Place) (hST : S ≤ T)
    (f : (v : ↥S) → LocalSpace α v.1) :
    tensorTransition α S T hST (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ (extVec α (T := T) f) :=
  PiTensorProduct.lift.tprod f

theorem tensorToPiFin_transition {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    (S T : Finset Place) (hST : S ≤ T) (t : LocalTensor α S) :
    tensorToPiFin α hα T (tensorTransition α S T hST t) = tensorToPiFin α hα S t := by
  have hcomp : (tensorToPiFin α hα T).comp (tensorTransition α S T hST) = tensorToPiFin α hα S := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    apply Subtype.ext
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, tensorTransition_tprod]
    rw [tensorToPiFin_tprod, tensorToPiFin_tprod, liftSLin_subset hα hST (pureTensor α S f)]
    congr 1
    funext x
    unfold pureTensor
    rw [← prod_filter_mul_prod_filter_not (univ : Finset ↥T) (fun v : ↥T => v.1 ∈ S)]
    congr 1
    · symm
      refine Finset.prod_nbij (fun v : ↥S => (⟨v.1, hST v.2⟩ : ↥T))
        (fun v _ => mem_filter.mpr ⟨mem_univ _, v.2⟩)
        (fun v₁ _ v₂ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun v hv => ⟨⟨v.1, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩)
        (fun v _ => by simp [extVec, v.2])
    · refine prod_congr (by ext v; simp) fun v hv => ?_
      have hv' : v.1 ∉ S := (mem_filter.mp hv).2
      simp [extVec, hv']
  exact LinearMap.congr_fun hcomp t

abbrev RestrictedTensor (α : ℕ → Fin n → ℂ) :=
  Module.DirectLimit (LocalTensor α) (tensorTransition α)

def restrictedTensorToPiFin {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) :
    RestrictedTensor α →ₗ[ℂ] PiFin α :=
  Module.DirectLimit.lift ℂ (Finset Place) (LocalTensor α) (tensorTransition α)
    (tensorToPiFin α hα) (tensorToPiFin_transition hα)

theorem restrictedTensorToPiFin_bijective {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) :
    Function.Bijective (restrictedTensorToPiFin hα) := by
  constructor
  · exact Module.DirectLimit.lift_injective _ _ (tensorToPiFin_injective hα)
  · intro φ
    obtain ⟨S, F, hF, hFφ⟩ := exists_PiFinS hα φ.2
    rw [← range_tensorToFunS] at hF
    obtain ⟨t, ht⟩ := hF
    refine ⟨Module.DirectLimit.of ℂ (Finset Place) (LocalTensor α) (tensorTransition α) S t, ?_⟩
    apply Subtype.ext
    rw [restrictedTensorToPiFin, Module.DirectLimit.lift_of]
    change liftSLin α S (tensorToFunS α S t) = φ.val
    rw [ht, hFφ]

def restrictedTensorEquiv {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) :
    RestrictedTensor α ≃ₗ[ℂ] PiFin α :=
  LinearEquiv.ofBijective (restrictedTensorToPiFin hα) (restrictedTensorToPiFin_bijective hα)

theorem restrictedTensorEquiv_of {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place)
    (t : LocalTensor α S) :
    restrictedTensorEquiv hα
      (Module.DirectLimit.of ℂ (Finset Place) (LocalTensor α) (tensorTransition α) S t) =
      tensorToPiFin α hα S t :=
  Module.DirectLimit.lift_of (tensorToPiFin α hα) (tensorToPiFin_transition hα) t

theorem tensorToPiFin_Rf_of_good {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place)
    {h : FinG n} (hh : ∀ v ∉ S, locP v h ∈ K (pr v) n) (t : LocalTensor α S) :
    (tensorToPiFin α hα S (PiTensorProduct.map (fun v : ↥S =>
      ({ toFun := fun f => ⟨R (locP v.1 h) f.val, cyclic_R _ _ f.2⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : LocalSpace α v.1 →ₗ[ℂ] LocalSpace α v.1)) t)).val =
      Rf h (tensorToPiFin α hα S t).val := by
  have hcomp :
      (PiFin α).subtype.comp ((tensorToPiFin α hα S).comp (PiTensorProduct.map (fun v : ↥S =>
        ({ toFun := fun f => ⟨R (locP v.1 h) f.val, cyclic_R _ _ f.2⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : LocalSpace α v.1 →ₗ[ℂ] LocalSpace α v.1)))) =
      (Rf h).comp ((PiFin α).subtype.comp (tensorToPiFin α hα S)) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      PiTensorProduct.map_tprod]
    rw [tensorToPiFin_tprod, tensorToPiFin_tprod, liftSLin_Rf_of_good hα S hh]
    rfl
  exact LinearMap.congr_fun hcomp t

end RestrictedTensorProduct

section GlobalInnerAndIrreducibility

variable {n : ℕ}

theorem continuous_TensorS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F : GS n S → ℂ} (hF : F ∈ TensorS α S) : Continuous F := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨f, rfl⟩
    exact continuous_finsetProd univ fun v _ =>
      (eval_cont (normChar_nz (p := pr v.1) (hα.atPlace v.1)) (f v).2).comp (continuous_apply v)
  · exact continuous_const
  · intro F₁ F₂ _ _ h₁ h₂
    exact h₁.add h₂
  · intro c F₁ _ h₁
    exact continuous_const.mul h₁

theorem orbit_local_TensorS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F : GS n S → ℂ} (hF : F ∈ TensorS α S) : IsLocallyConstant fun x : GS n S => RS_act x F := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨f, rfl⟩
    have hloc : ∀ v : ↥S, ∀ᶠ y : G (pr v.1) n in 𝓝 (x v), R y (f v).val = R (x v) (f v).val := by
      intro v
      have h := orbit_local (normChar_nz (p := pr v.1) (hα.atPlace v.1)) (f v).2
      rw [IsLocallyConstant.iff_eventually_eq] at h
      exact h (x v)
    have hpi : ∀ᶠ y : GS n S in 𝓝 x, ∀ v : ↥S, R (y v) (f v).val = R (x v) (f v).val :=
      Filter.eventually_all.mpr fun v => (continuous_apply v).continuousAt.eventually (hloc v)
    filter_upwards [hpi] with y hy
    funext z
    change (∏ v : ↥S, R (y v) (f v).val (z v)) = ∏ v : ↥S, R (x v) (f v).val (z v)
    refine prod_congr rfl fun v _ => congrFun (hy v) (z v)
  · filter_upwards with y
    simp [map_zero]
  · intro F₁ F₂ _ _ h₁ h₂
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    rw [map_add, map_add, hy₁, hy₂]
  · intro c F₁ _ h₁
    filter_upwards [h₁] with y hy
    rw [map_smul, map_smul, hy]

theorem TensorS_left_B {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F : GS n S → ℂ} (hF : F ∈ TensorS α S) (b : GS n S) (hb : ∀ v : ↥S, b v ∈ B (pr v.1) n)
    (x : GS n S) :
    F (fun v => b v * x v) = (∏ v : ↥S, value (normChar α (pr v.1)) (b v)) * F x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨f, rfl⟩
    unfold pureTensor
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun v _ =>
      transforms_cyclic (vector_left (normChar_nz (p := pr v.1) (hα.atPlace v.1))) (f v).2
        (b v) (hb v) (x v)
  · simp
  · intro F₁ F₂ _ _ ih₁ ih₂
    simp only [Pi.add_apply, ih₁, ih₂, mul_add]
  · intro c F₁ _ ih₁
    simp only [Pi.smul_apply, smul_eq_mul, ih₁]
    ring

def innerS (S : Finset Place) (F₁ F₂ : GS n S → ℂ) : ℂ :=
  avg (fun k : KS n S => F₁ (fun v => (k v).val) * starRingEnd ℂ (F₂ (fun v => (k v).val)))

theorem innerS_pureTensor {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (S : Finset Place)
    (f g : (v : ↥S) → LocalSpace α v.1) :
    innerS S (pureTensor α S f) (pureTensor α S g) = ∏ v : ↥S, innerP (f v).val (g v).val := by
  unfold innerS pureTensor
  have hfn : ∀ k : KS n S,
      (∏ v : ↥S, (f v).val (k v).val) * starRingEnd ℂ (∏ v : ↥S, (g v).val (k v).val) =
        ∏ v : ↥S, ((f v).val (k v).val * starRingEnd ℂ ((g v).val (k v).val)) := by
    intro k
    rw [map_prod, ← prod_mul_distrib]
  simp_rw [hfn]
  let F : ∀ v : Place, K (pr v) n → ℂ := fun v k =>
    if hv : v ∈ S then (f ⟨v, hv⟩).val k.val * starRingEnd ℂ ((g ⟨v, hv⟩).val k.val) else 1
  have hFc : ∀ v : Place, Continuous (F v) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [F, hv, ↓reduceDIte]
      have ha := normChar_nz (p := pr v) (hα.atPlace v)
      exact ((eval_cont ha (f ⟨v, hv⟩).2).comp continuous_subtype_val).mul
        (Complex.continuous_conj.comp ((eval_cont ha (g ⟨v, hv⟩).2).comp continuous_subtype_val))
    · simp only [F, hv, ↓reduceDIte]
      exact continuous_const
  have heq : (fun k : KS n S => ∏ v : ↥S, ((f v).val (k v).val * starRingEnd ℂ ((g v).val (k v).val))) =
      fun k : KS n S => ∏ v : ↥S, F v.1 (k v) := by
    funext k
    refine prod_congr rfl fun v _ => by simp [F, v.2]
  rw [heq, avg_pi_prod (H := fun v : Place => K (pr v) n) S F hFc]
  refine prod_congr rfl fun v _ => by simp [F, v.2, innerP]

theorem innerS_add_left {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F₁ F₂ F₃ : GS n S → ℂ} (h₁ : F₁ ∈ TensorS α S) (h₂ : F₂ ∈ TensorS α S) (h₃ : F₃ ∈ TensorS α S) :
    innerS S (F₁ + F₂) F₃ = innerS S F₁ F₃ + innerS S F₂ F₃ := by
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hc1 : Continuous fun k : KS n S => F₁ (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val)) :=
    ((continuous_TensorS hα h₁).comp hc_to).mul (Complex.continuous_conj.comp ((continuous_TensorS hα h₃).comp hc_to))
  have hc2 : Continuous fun k : KS n S => F₂ (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val)) :=
    ((continuous_TensorS hα h₂).comp hc_to).mul (Complex.continuous_conj.comp ((continuous_TensorS hα h₃).comp hc_to))
  unfold innerS
  have hsum := avg_sum ({true, false} : Finset Bool)
    (fun (b : Bool) (k : KS n S) =>
      if b then F₁ (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val))
      else F₂ (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val)))
    (fun b => by cases b; exact hc2; exact hc1)
  simp only [Finset.sum_pair (by decide : true ≠ false), ↓reduceIte, Bool.false_eq_true] at hsum
  have heq : (fun k : KS n S => (F₁ + F₂) (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val))) =
      fun k : KS n S => F₁ (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val)) +
        F₂ (fun v => (k v).val) * starRingEnd ℂ (F₃ (fun v => (k v).val)) := by
    funext k; simp [add_mul]
  rw [heq, hsum]

theorem innerS_smul_left (S : Finset Place) (c : ℂ) (F₁ F₂ : GS n S → ℂ) :
    innerS S (c • F₁) F₂ = c * innerS S F₁ F₂ := by
  unfold innerS
  have heq : (fun k : KS n S => (c • F₁) (fun v => (k v).val) * starRingEnd ℂ (F₂ (fun v => (k v).val))) =
      fun k : KS n S => c * (F₁ (fun v => (k v).val) * starRingEnd ℂ (F₂ (fun v => (k v).val))) := by
    funext k; simp [mul_assoc]
  rw [heq, avg_mul]

theorem innerS_conj_symm {S : Finset Place} (F₁ F₂ : GS n S → ℂ) :
    innerS S F₂ F₁ = starRingEnd ℂ (innerS S F₁ F₂) := by
  unfold innerS
  borelize (KS n S)
  rw [avg_eq_integral, avg_eq_integral]
  have h1 := integral_conj (μ := prob (KS n S))
    (f := fun k : KS n S => F₁ (fun v => (k v).val) * starRingEnd ℂ (F₂ (fun v => (k v).val)))
  rw [← h1]
  congr 1
  funext k
  simp [mul_comm]

theorem innerS_add_right {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F₁ F₂ F₃ : GS n S → ℂ} (h₁ : F₁ ∈ TensorS α S) (h₂ : F₂ ∈ TensorS α S) (h₃ : F₃ ∈ TensorS α S) :
    innerS S F₁ (F₂ + F₃) = innerS S F₁ F₂ + innerS S F₁ F₃ := by
  rw [innerS_conj_symm (F₂ + F₃) F₁, innerS_add_left hα h₂ h₃ h₁, map_add,
    ← innerS_conj_symm F₂ F₁, ← innerS_conj_symm F₃ F₁]

theorem innerS_smul_right {S : Finset Place} (c : ℂ) (F₁ F₂ : GS n S → ℂ) :
    innerS S F₁ (c • F₂) = starRingEnd ℂ c * innerS S F₁ F₂ := by
  rw [innerS_conj_symm (c • F₂) F₁, innerS_smul_left, map_mul, ← innerS_conj_symm F₂ F₁]

theorem innerS_RS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F₁ F₂ : GS n S → ℂ} (h₁ : F₁ ∈ TensorS α S) (h₂ : F₂ ∈ TensorS α S) (x : GS n S) :
    innerS S (RS_act x F₁) (RS_act x F₂) = innerS S F₁ F₂ := by
  have hRS_mem : ∀ F ∈ TensorS α S, RS_act x F ∈ TensorS α S := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span ⟨fun v => ⟨R (x v) (f v).val, cyclic_R _ _ (f v).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨f, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨g, rfl⟩
      change innerS S (pureTensor α S fun v => ⟨R (x v) (f v).val, cyclic_R _ _ (f v).2⟩)
        (pureTensor α S fun v => ⟨R (x v) (g v).val, cyclic_R _ _ (g v).2⟩) = _
      rw [innerS_pureTensor hα, innerS_pureTensor hα]
      refine prod_congr rfl fun v _ => innerP_R (hα.atPlace v.1) (f v).2 (g v).2 (x v)
    · simp [map_zero, innerS, avg_const]
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
      rw [map_add, innerS_add_right hα (hRS_mem _ (Submodule.subset_span ⟨f, rfl⟩))
          (hRS_mem _ hg₁) (hRS_mem _ hg₂),
        innerS_add_right hα (Submodule.subset_span ⟨f, rfl⟩) hg₁ hg₂, ih₁, ih₂]
    · intro c g₁ _ ih₁
      rw [map_smul, innerS_smul_right, innerS_smul_right, ih₁]
  · simp [map_zero, innerS, avg_const]
  · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂
    rw [map_add, innerS_add_left hα (hRS_mem _ hf₁) (hRS_mem _ hf₂) (hRS_mem _ h₂),
      innerS_add_left hα hf₁ hf₂ h₂, ih₁, ih₂]
  · intro c f₁ _ ih₁
    rw [map_smul, innerS_smul_left, innerS_smul_left, ih₁]

theorem evalSLin_on_KS_subset {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S T : Finset Place}
    (hST : S ⊆ T) {φ : FinFun n} (hφ : φ ∈ PiFinS α S) (k : KS n T) :
    evalSLin T φ (fun v => (k v).val) = evalSLin S φ (fun v => (k ⟨v.1, hST v.2⟩).val) := by
  rcases hφ with ⟨F, _, rfl⟩
  have hrhs : evalSLin S (liftSLin α S F) = F := evalSLin_liftSLin hα S F
  have hlhs : evalSLin T (liftSLin α S F) =
      fun x => F (fun v => x ⟨v.1, hST v.2⟩) *
        ∏ v ∈ T.attach.filter (fun v => v.1 ∉ S), vector (normChar α (pr v.1)) (x v) := by
    rw [liftSLin_subset hα hST F, evalSLin_liftSLin hα T]
  rw [hrhs, hlhs]
  dsimp only
  have hprod : (∏ v ∈ T.attach.filter (fun v => v.1 ∉ S),
      vector (normChar α (pr v.1)) (k v).val) = 1 :=
    Finset.prod_eq_one fun v _ =>
      vector_K (normChar_nz (p := pr v.1) (hα.atPlace v.1)) (k v).property
  rw [hprod, mul_one]

theorem innerS_subset {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S T : Finset Place} (hST : S ⊆ T)
    {φ₁ φ₂ : FinFun n} (h₁ : φ₁ ∈ PiFinS α S) (h₂ : φ₂ ∈ PiFinS α S) :
    innerS T (evalSLin T φ₁) (evalSLin T φ₂) = innerS S (evalSLin S φ₁) (evalSLin S φ₂) := by
  unfold innerS
  have heq : (fun k : KS n T => evalSLin T φ₁ (fun v => (k v).val) *
        starRingEnd ℂ (evalSLin T φ₂ (fun v => (k v).val))) =
      fun k : KS n T => evalSLin S φ₁ (fun v => (k ⟨v.1, hST v.2⟩).val) *
        starRingEnd ℂ (evalSLin S φ₂ (fun v => (k ⟨v.1, hST v.2⟩).val)) := by
    funext k
    rw [evalSLin_on_KS_subset hα hST h₁ k, evalSLin_on_KS_subset hα hST h₂ k]
  rw [heq]
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hcont : Continuous (fun k : KS n S => evalSLin S φ₁ (fun v => (k v).val) *
      starRingEnd ℂ (evalSLin S φ₂ (fun v => (k v).val))) :=
    ((continuous_TensorS hα (evalSLin_mem_TensorS hα h₁)).comp hc_to).mul
      (Complex.continuous_conj.comp ((continuous_TensorS hα (evalSLin_mem_TensorS hα h₂)).comp hc_to))
  exact avg_pi_subset (H := fun v : Place => K (pr v) n) hST _ hcont

theorem innerS_self_re_eq {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F : GS n S → ℂ} (hF : F ∈ TensorS α S) :
    (innerS S F F).re =
      (by
        let := borel (KS n S)
        let : BorelSpace (KS n S) := ⟨rfl⟩
        exact ∫ k : KS n S, ‖F (fun v => (k v).val)‖ ^ 2 ∂prob (KS n S)) ∧
    (innerS S F F).im = 0 := by
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hc : Continuous fun k : KS n S => F (fun v => (k v).val) :=
    (continuous_TensorS hα hF).comp hc_to
  borelize (KS n S)
  have hint : Integrable (fun k : KS n S => F (fun v => (k v).val) *
      starRingEnd ℂ (F (fun v => (k v).val))) (prob (KS n S)) :=
    (hc.mul (Complex.continuous_conj.comp hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · unfold innerS
    rw [avg_eq_integral]
    change RCLike.re (∫ k : KS n S, F (fun v => (k v).val) *
      starRingEnd ℂ (F (fun v => (k v).val)) ∂prob (KS n S)) = _
    rw [← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
  · unfold innerS
    rw [avg_eq_integral]
    change RCLike.im (∫ k : KS n S, F (fun v => (k v).val) *
      starRingEnd ℂ (F (fun v => (k v).val)) ∂prob (KS n S)) = 0
    rw [← integral_im hint]
    have h0 : (fun k : KS n S => RCLike.im (F (fun v => (k v).val) *
        starRingEnd ℂ (F (fun v => (k v).val)))) = fun _ => 0 := by
      funext k
      rw [Complex.mul_conj', ← Complex.ofReal_pow, RCLike.im_to_complex, Complex.ofReal_im]
    rw [h0, integral_zero]

theorem innerS_self_eq_zero {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {F : GS n S → ℂ} (hF : F ∈ TensorS α S) (h0 : innerS S F F = 0) : F = 0 := by
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hc : Continuous fun k : KS n S => F (fun v => (k v).val) :=
    (continuous_TensorS hα hF).comp hc_to
  have hK0 : ∀ k : KS n S, F (fun v => (k v).val) = 0 := by
    intro k
    by_contra hne
    borelize (KS n S)
    have hr : Continuous fun j : KS n S => ‖F (fun v => (j v).val)‖ ^ 2 := hc.norm.pow 2
    have hpos := hr.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := prob (KS n S))
      (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    have hre := (innerS_self_re_eq hα hF).1
    rw [h0, Complex.zero_re] at hre
    exact hpos.ne hre
  funext x
  have hiw : ∀ v : ↥S, ∃ b ∈ B (pr v.1) n, ∃ k ∈ K (pr v.1) n, x v = b * k := fun v => iw (x v)
  choose b hb k hk hbk using hiw
  have hx : x = fun v => b v * k v := funext hbk
  rw [hx, TensorS_left_B hα hF b hb k, hK0 (fun v => ⟨k v, hk v⟩), mul_zero]
  rfl

def innerF {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (φ₁ φ₂ : PiFin α) : ℂ :=
  let S := (exists_PiFinS hα φ₁.2).choose ∪ (exists_PiFinS hα φ₂.2).choose
  innerS S (evalSLin S φ₁.val) (evalSLin S φ₂.val)

theorem innerF_eq_innerS {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {φ₁ φ₂ : PiFin α} (h₁ : φ₁.val ∈ PiFinS α S) (h₂ : φ₂.val ∈ PiFinS α S) :
    innerF hα φ₁ φ₂ = innerS S (evalSLin S φ₁.val) (evalSLin S φ₂.val) := by
  let S0 := (exists_PiFinS hα φ₁.2).choose ∪ (exists_PiFinS hα φ₂.2).choose
  have h10 : φ₁.val ∈ PiFinS α S0 :=
    PiFinS_mono hα subset_union_left (exists_PiFinS hα φ₁.2).choose_spec
  have h20 : φ₂.val ∈ PiFinS α S0 :=
    PiFinS_mono hα subset_union_right (exists_PiFinS hα φ₂.2).choose_spec
  let T := S0 ∪ S
  calc innerF hα φ₁ φ₂
      = innerS S0 (evalSLin S0 φ₁.val) (evalSLin S0 φ₂.val) := rfl
    _ = innerS T (evalSLin T φ₁.val) (evalSLin T φ₂.val) :=
        (innerS_subset hα subset_union_left h10 h20).symm
    _ = innerS S (evalSLin S φ₁.val) (evalSLin S φ₂.val) :=
        innerS_subset hα subset_union_right h₁ h₂

theorem innerF_add_left {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (φ₁ φ₂ φ₃ : PiFin α) :
    innerF hα (φ₁ + φ₂) φ₃ = innerF hα φ₁ φ₃ + innerF hα φ₂ φ₃ := by
  obtain ⟨S₁, h₁⟩ := exists_PiFinS hα φ₁.2
  obtain ⟨S₂, h₂⟩ := exists_PiFinS hα φ₂.2
  obtain ⟨S₃, h₃⟩ := exists_PiFinS hα φ₃.2
  let S := S₁ ∪ S₂ ∪ S₃
  have h1S : φ₁.val ∈ PiFinS α S := PiFinS_mono hα (subset_union_left.trans subset_union_left) h₁
  have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα (subset_union_right.trans subset_union_left) h₂
  have h3S : φ₃.val ∈ PiFinS α S := PiFinS_mono hα subset_union_right h₃
  rw [innerF_eq_innerS hα (Submodule.add_mem _ h1S h2S) h3S,
    innerF_eq_innerS hα h1S h3S, innerF_eq_innerS hα h2S h3S]
  change innerS S (evalSLin S (φ₁.val + φ₂.val)) (evalSLin S φ₃.val) = _
  rw [map_add]
  exact innerS_add_left hα (evalSLin_mem_TensorS hα h1S) (evalSLin_mem_TensorS hα h2S)
    (evalSLin_mem_TensorS hα h3S)

theorem innerF_smul_left {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (c : ℂ) (φ₁ φ₂ : PiFin α) :
    innerF hα (c • φ₁) φ₂ = c * innerF hα φ₁ φ₂ := by
  obtain ⟨S₁, h₁⟩ := exists_PiFinS hα φ₁.2
  obtain ⟨S₂, h₂⟩ := exists_PiFinS hα φ₂.2
  let S := S₁ ∪ S₂
  have h1S : φ₁.val ∈ PiFinS α S := PiFinS_mono hα subset_union_left h₁
  have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα subset_union_right h₂
  rw [innerF_eq_innerS hα (Submodule.smul_mem _ c h1S) h2S, innerF_eq_innerS hα h1S h2S]
  change innerS S (evalSLin S (c • φ₁.val)) (evalSLin S φ₂.val) = _
  rw [map_smul]
  exact innerS_smul_left S c _ _

theorem innerF_conj_symm {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (φ₁ φ₂ : PiFin α) :
    innerF hα φ₂ φ₁ = starRingEnd ℂ (innerF hα φ₁ φ₂) := by
  obtain ⟨S₁, h₁⟩ := exists_PiFinS hα φ₁.2
  obtain ⟨S₂, h₂⟩ := exists_PiFinS hα φ₂.2
  let S := S₁ ∪ S₂
  have h1S : φ₁.val ∈ PiFinS α S := PiFinS_mono hα subset_union_left h₁
  have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα subset_union_right h₂
  rw [innerF_eq_innerS hα h2S h1S, innerF_eq_innerS hα h1S h2S]
  exact innerS_conj_symm _ _

theorem innerF_add_right {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (φ₁ φ₂ φ₃ : PiFin α) :
    innerF hα φ₁ (φ₂ + φ₃) = innerF hα φ₁ φ₂ + innerF hα φ₁ φ₃ := by
  rw [innerF_conj_symm hα (φ₂ + φ₃) φ₁, innerF_add_left hα φ₂ φ₃ φ₁, map_add,
    ← innerF_conj_symm hα φ₂ φ₁, ← innerF_conj_symm hα φ₃ φ₁]

theorem innerF_smul_right {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (c : ℂ) (φ₁ φ₂ : PiFin α) :
    innerF hα φ₁ (c • φ₂) = starRingEnd ℂ c * innerF hα φ₁ φ₂ := by
  rw [innerF_conj_symm hα (c • φ₂) φ₁, innerF_smul_left hα c φ₂ φ₁, map_mul,
    ← innerF_conj_symm hα φ₂ φ₁]

theorem innerF_self_re_nonneg {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (φ : PiFin α) :
    0 ≤ (innerF hα φ φ).re := by
  obtain ⟨S, hS⟩ := exists_PiFinS hα φ.2
  rw [innerF_eq_innerS hα hS hS, (innerS_self_re_eq hα (evalSLin_mem_TensorS hα hS)).1]
  exact integral_nonneg fun _ => sq_nonneg _

theorem innerF_self_im {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (φ : PiFin α) :
    (innerF hα φ φ).im = 0 := by
  obtain ⟨S, hS⟩ := exists_PiFinS hα φ.2
  rw [innerF_eq_innerS hα hS hS]
  exact (innerS_self_re_eq hα (evalSLin_mem_TensorS hα hS)).2

theorem innerF_self_eq_zero {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {φ : PiFin α}
    (h0 : innerF hα φ φ = 0) : φ = 0 := by
  obtain ⟨S, hS⟩ := exists_PiFinS hα φ.2
  rw [innerF_eq_innerS hα hS hS] at h0
  have hF0 := innerS_self_eq_zero hα (evalSLin_mem_TensorS hα hS) h0
  apply Subtype.ext
  rw [← liftSLin_evalSLin_of_mem hα hS, hF0, map_zero]
  rfl

theorem innerF_self_pos {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {φ : PiFin α} (hφ : φ ≠ 0) :
    0 < (innerF hα φ φ).re := by
  refine lt_of_le_of_ne (innerF_self_re_nonneg hα φ) ?_
  intro hre
  apply hφ
  apply innerF_self_eq_zero hα
  exact Complex.ext hre.symm (innerF_self_im hα φ)

theorem innerF_Rf {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (h : FinG n) (φ₁ φ₂ : PiFin α) :
    innerF hα ⟨Rf h φ₁.val, PiFin_Rf α h φ₁.2⟩ ⟨Rf h φ₂.val, PiFin_Rf α h φ₂.2⟩ =
      innerF hα φ₁ φ₂ := by
  obtain ⟨S₁, h₁⟩ := exists_PiFinS hα φ₁.2
  obtain ⟨S₂, h₂⟩ := exists_PiFinS hα φ₂.2
  obtain ⟨Sh, hh⟩ := exists_bad_places h
  let S := S₁ ∪ S₂ ∪ Sh
  have h1S : φ₁.val ∈ PiFinS α S := PiFinS_mono hα (subset_union_left.trans subset_union_left) h₁
  have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα (subset_union_right.trans subset_union_left) h₂
  have hhS : ∀ v ∉ S, locP v h ∈ K (pr v) n := fun v hv =>
    hh v fun hv' => hv (subset_union_right hv')
  have hRS_mem : ∀ F ∈ TensorS α S, RS_act (fun v => locP v.1 h) F ∈ TensorS α S := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span ⟨fun v => ⟨R (locP v.1 h) (f v).val, cyclic_R _ _ (f v).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hRf1 : Rf h φ₁.val ∈ PiFinS α S := by
    rcases h1S with ⟨F₁, hF₁, he₁⟩
    refine ⟨RS_act (fun v => locP v.1 h) F₁, hRS_mem F₁ hF₁, ?_⟩
    rw [← he₁, liftSLin_Rf_of_good hα S hhS]
  have hRf2 : Rf h φ₂.val ∈ PiFinS α S := by
    rcases h2S with ⟨F₂, hF₂, he₂⟩
    refine ⟨RS_act (fun v => locP v.1 h) F₂, hRS_mem F₂ hF₂, ?_⟩
    rw [← he₂, liftSLin_Rf_of_good hα S hhS]
  rw [innerF_eq_innerS hα hRf1 hRf2, innerF_eq_innerS hα h1S h2S]
  have hev1 : evalSLin S (Rf h φ₁.val) = RS_act (fun v => locP v.1 h) (evalSLin S φ₁.val) := by
    conv_lhs => rw [← liftSLin_evalSLin_of_mem hα h1S]
    rw [liftSLin_Rf_of_good hα S hhS, evalSLin_liftSLin hα S]
  have hev2 : evalSLin S (Rf h φ₂.val) = RS_act (fun v => locP v.1 h) (evalSLin S φ₂.val) := by
    conv_lhs => rw [← liftSLin_evalSLin_of_mem hα h2S]
    rw [liftSLin_Rf_of_good hα S hhS, evalSLin_liftSLin hα S]
  rw [hev1, hev2]
  exact innerS_RS hα (evalSLin_mem_TensorS hα h1S) (evalSLin_mem_TensorS hα h2S) _

theorem kf_avg_mem {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) {S : Finset Place}
    {U : Submodule ℂ (FinFun n)}
    (hU_R : ∀ h : FinG n, ∀ φ ∈ U, Rf h φ ∈ U)
    {φ : FinFun n} (hφ : φ ∈ U) (hφS : φ ∈ PiFinS α S) :
    (fun g : FinG n => avg (fun k : KS n S => φ (g * glueS S fun v => (k v).val))) ∈ U := by
  let O : Subgroup (KS n S) := {
    carrier := {k | Rf (glueS S fun v => (k v).val) φ = φ}
    one_mem' := by
      have h1 : glueS (n := n) S (fun v : ↥S => ((1 : KS n S) v).val) = 1 := by
        change glueS S 1 = 1
        exact map_one _
      change Rf (glueS S _) φ = φ
      rw [h1, Rf_one]
    mul_mem' := fun {a b} ha hb => by
      change Rf (glueS S fun v => ((a * b) v).val) φ = φ
      have hmul : glueS S (fun v => ((a * b) v).val) =
          glueS S (fun v => (a v).val) * glueS S (fun v => (b v).val) :=
        (glueS S).map_mul (fun v => (a v).val) (fun v => (b v).val)
      rw [hmul, Rf_mul, hb, ha]
    inv_mem' := fun {a} ha => by
      change Rf (glueS S fun v => ((a⁻¹) v).val) φ = φ
      have hinv : glueS S (fun v => ((a⁻¹) v).val) = (glueS S (fun v => (a v).val))⁻¹ :=
        (glueS S).map_inv (fun v => (a v).val)
      rw [hinv]
      calc Rf (glueS S fun v => (a v).val)⁻¹ φ
          = Rf (glueS S fun v => (a v).val)⁻¹ (Rf (glueS S fun v => (a v).val) φ) := by rw [ha]
        _ = Rf ((glueS S fun v => (a v).val)⁻¹ * glueS S fun v => (a v).val) φ := (Rf_mul _ _ _).symm
        _ = φ := by rw [inv_mul_cancel, Rf_one] }
  have hlocK : IsLocallyConstant fun k : KS n S => Rf (glueS S fun v => (k v).val) φ := by
    have hloc := orbit_local_TensorS hα (evalSLin_mem_TensorS hα hφS)
    have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
      continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
    have h1 := (hloc.comp_continuous hc_to).comp (liftSLin α S)
    have heq : (liftSLin α S ∘ (fun x : GS n S => RS_act x (evalSLin S φ)) ∘
          fun k : KS n S => fun v : ↥S => (k v).val) =
        fun k : KS n S => Rf (glueS S fun v => (k v).val) φ := by
      funext k
      simp only [Function.comp_apply, ← liftSLin_Rf_glueS, liftSLin_evalSLin_of_mem hα hφS]
    rwa [heq] at h1
  have hO_open : IsOpen (O : Set (KS n S)) := by
    rw [IsLocallyConstant.iff_eventually_eq] at hlocK
    rw [isOpen_iff_mem_nhds]
    intro k hk
    filter_upwards [hlocK k] with j hj
    exact hj.trans hk
  have hO_compact : CompactSpace O := by
    refine isCompact_iff_compactSpace.mp ?_
    have hclosed : IsClosed (O : Set (KS n S)) := by
      refine isOpen_compl_iff.mp ?_
      rw [isOpen_iff_mem_nhds]
      intro k hk
      rw [IsLocallyConstant.iff_eventually_eq] at hlocK
      filter_upwards [hlocK k] with j hj heq
      exact hk (hj.symm.trans heq)
    exact hclosed.isCompact
  obtain ⟨ι, hfin, r, hne, ht⟩ := open_subgroup_tiles O hO_open
  let _ := hfin
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have heq : (fun g : FinG n => avg (fun k : KS n S => φ (g * glueS S fun v => (k v).val))) =
      ((Fintype.card ι : ℂ)⁻¹) • ∑ i : ι, Rf (glueS S fun v => (r i v).val) φ := by
    funext g
    have hcont : Continuous fun k : KS n S => φ (g * glueS S fun v => (k v).val) := by
      have h1 : (fun k : KS n S => φ (g * glueS S fun v => (k v).val)) =
          fun k => evalSLin S φ (fun v => locP v.1 g * (k v).val) *
            spherical α (cutGL (S : Set Place)ᶜ g) := by
        funext k
        conv_lhs => rw [← liftSLin_evalSLin_of_mem hα hφS]
        exact congrFun (liftSLin_Rf_glueS α S (fun v => (k v).val) (evalSLin S φ)) g
      rw [h1]
      have hc_mul : Continuous (fun k : KS n S => fun v : ↥S => locP v.1 g * (k v).val) :=
        continuous_pi fun v => continuous_const.mul (continuous_subtype_val.comp (continuous_apply v))
      exact ((continuous_TensorS hα (evalSLin_mem_TensorS hα hφS)).comp hc_mul).mul continuous_const
    have hta := tile_avg ht continuous_subtype_val
      (fun k : KS n S => φ (g * glueS S fun v => (k v).val)) hcont
    have hconst : ∀ i : ι,
        avg (fun v : O => φ (g * glueS S fun w => ((r i * O.subtype v) w).val)) =
          φ (g * glueS S fun w => (r i w).val) := by
      intro i
      have h1 : (fun v : O => φ (g * glueS S fun w => ((r i * O.subtype v) w).val)) =
          fun _ => φ (g * glueS S fun w => (r i w).val) := by
        funext v
        have hv : Rf (glueS S fun w => (v.val w).val) φ = φ := v.property
        have hmul : glueS S (fun w => ((r i * O.subtype v) w).val) =
            glueS S (fun w => (r i w).val) * glueS S (fun w => (v.val w).val) :=
          (glueS S).map_mul (fun w => (r i w).val) (fun w => (v.val w).val)
        rw [hmul, ← mul_assoc]
        exact congrFun hv (g * glueS S fun w => (r i w).val)
      rw [h1, avg_const]
    simp_rw [hconst] at hta
    simp only [Pi.smul_apply, Finset.sum_apply, Rf_apply, smul_eq_mul]
    rw [← hta, inv_mul_cancel_left₀ hcard]
  rw [heq]
  exact U.smul_mem _ (U.sum_mem fun i _ => hU_R _ φ hφ)

theorem PiFin_unique_spherical {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    {φ : FinFun n} (hφ : φ ∈ PiFin α) (hK : ∀ k ∈ Kf n, Rf k φ = φ) :
    φ = φ 1 • spherical α := by
  funext g
  obtain ⟨b, hb, k, hk, rfl⟩ := finite_iw g
  rw [Pi.smul_apply, smul_eq_mul, PiFin_left_upper hα hφ hb k, spherical_iw hα.unitsAt hb hk,
    mul_comm]
  congr 1
  simpa only [Rf_apply, one_mul] using congrFun (hK k hk) 1

theorem PiFin_irreducible {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α)
    {U : Submodule ℂ (FinFun n)} (hU_le : U ≤ PiFin α)
    (hU_R : ∀ h : FinG n, ∀ φ ∈ U, Rf h φ ∈ U) :
    U = ⊥ ∨ U = PiFin α := by
  by_cases hv : spherical α ∈ U
  · right
    refine le_antisymm hU_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨h, rfl⟩
    exact hU_R h _ hv
  · left
    rw [eq_bot_iff]
    intro φ hφ
    have horth_sph : ∀ ψ (hψ : ψ ∈ U),
        innerF hα ⟨ψ, hU_le hψ⟩ ⟨spherical α, mem_PiFin_spherical α⟩ = 0 := by
      intro ψ hψ
      obtain ⟨S, hψS⟩ := exists_PiFinS hα (hU_le hψ)
      let Pψ : FinFun n := fun g => avg (fun k : KS n S => ψ (g * glueS S fun v => (k v).val))
      have hPψ_mem : Pψ ∈ U := kf_avg_mem hα hU_R hψ hψS
      have hPψ_K : ∀ k ∈ Kf n, Rf k Pψ = Pψ := by
        intro k hk
        funext g
        simp only [Rf_apply, Pψ]
        let kS : KS n S := fun v => ⟨locP v.1 k, local_compact v.1 hk⟩
        have hheq : (fun j : KS n S => ψ (g * k * glueS S fun v => (j v).val)) =
            fun j : KS n S => ψ (g * glueS S fun v => ((kS * j) v).val) := by
          funext j
          have hsplit := split_S S k
          have hck : cutGL (S : Set Place)ᶜ k ∈ Kf n := cutGL_mem_Kf _ hk
          have hinv_ck : Rf (cutGL (S : Set Place)ᶜ k) ψ = ψ := by
            rw [← liftSLin_evalSLin_of_mem hα hψS]
            have h1 := liftSLin_Rf_of_good hα S (h := cutGL (S : Set Place)ᶜ k)
              (fun v _ => local_compact v hck) (evalSLin S ψ)
            have hloc1 : (fun v : ↥S => locP v.1 (cutGL (S : Set Place)ᶜ k)) = 1 := by
              funext v
              simp only [locP, MonoidHom.comp_apply]
              have h2 : locG v.1 (cutGL (S : Set Place)ᶜ k) = 1 := by
                ext1
                change loc v.1 ((cutGL (S : Set Place)ᶜ k : FinG n) :
                  Matrix (Fin n) (Fin n) FiniteAdeles) = 1
                rw [loc_cutGL, ite_eq_right (by simp)]
              rw [h2, map_one]; rfl
            rw [hloc1] at h1
            simpa [RS_act] using h1
          have hmul : g * k * glueS S (fun v => (j v).val) =
              (g * glueS S (fun v => ((kS * j) v).val)) * cutGL (S : Set Place)ᶜ k := by
            have hksj : glueS S (fun v => ((kS * j) v).val) =
                glueS S (fun v => locP v.1 k) * glueS S (fun v => (j v).val) :=
              (glueS S).map_mul (fun v => (kS v).val) (fun v => (j v).val)
            rw [hksj]
            conv_lhs => rw [hsplit]
            rw [mul_assoc g, mul_assoc (glueS S _), ← glueS_comm_cutGL_compl S _ k]
            group
          rw [hmul]
          exact congrFun hinv_ck _
        rw [hheq]
        exact avg_left kS (fun j : KS n S => ψ (g * glueS S fun v => (j v).val))
      have hPψ_eq : Pψ = Pψ 1 • spherical α := PiFin_unique_spherical hα (hU_le hPψ_mem) hPψ_K
      have hPψ1 : Pψ 1 = 0 := by
        by_contra hne
        apply hv
        have h1 : spherical α = (Pψ 1)⁻¹ • Pψ := by
          rw [← one_smul ℂ (spherical α), ← inv_mul_cancel₀ hne, mul_smul, ← hPψ_eq]
        rw [h1]
        exact U.smul_mem _ hPψ_mem
      have hsphS : spherical α ∈ PiFinS α S :=
        ⟨pureTensor α S fun v => ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩,
          Submodule.subset_span ⟨_, rfl⟩, liftSLin_spherical hα S⟩
      rw [innerF_eq_innerS hα hψS hsphS]
      unfold innerS
      have h1 : (fun k : KS n S => evalSLin S ψ (fun v => (k v).val) *
            starRingEnd ℂ (evalSLin S (spherical α) (fun v => (k v).val))) =
          fun k : KS n S => ψ (1 * glueS S fun v => (k v).val) := by
        funext k
        change ψ (glueS S fun v => (k v).val) *
            starRingEnd ℂ (spherical α (glueS S fun v => (k v).val)) = _
        rw [spherical_Kf hα (glueS_mem_Kf S k), map_one, mul_one, one_mul]
      rw [h1]
      exact hPψ1
    have horth_all : ∀ χ : PiFin α, innerF hα ⟨φ, hU_le hφ⟩ χ = 0 := by
      intro ⟨χ, hχ⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hχ
      · rintro _ ⟨h, rfl⟩
        change innerF hα ⟨φ, hU_le hφ⟩ ⟨Rf h (spherical α), PiFin_Rf α h (mem_PiFin_spherical α)⟩ = 0
        have hinv := innerF_Rf hα h⁻¹ ⟨φ, hU_le hφ⟩
          ⟨Rf h (spherical α), PiFin_Rf α h (mem_PiFin_spherical α)⟩
        have h2 : (⟨Rf h⁻¹ (Rf h (spherical α)),
            PiFin_Rf α h⁻¹ (PiFin_Rf α h (mem_PiFin_spherical α))⟩ : PiFin α) =
            ⟨spherical α, mem_PiFin_spherical α⟩ := by
          ext g
          change spherical α (g * h⁻¹ * h) = spherical α g
          rw [mul_assoc, inv_mul_cancel, mul_one]
        rw [h2] at hinv
        rw [← hinv]
        exact horth_sph (Rf h⁻¹ φ) (hU_R h⁻¹ φ hφ)
      · change innerF hα ⟨φ, hU_le hφ⟩ 0 = 0
        have h0 := innerF_smul_right hα 0 ⟨φ, hU_le hφ⟩ ⟨spherical α, mem_PiFin_spherical α⟩
        simpa using h0
      · intro χ₁ χ₂ hχ₁ hχ₂ ih₁ ih₂
        change innerF hα ⟨φ, hU_le hφ⟩ (⟨χ₁, hχ₁⟩ + ⟨χ₂, hχ₂⟩) = 0
        rw [innerF_add_right, ih₁, ih₂, add_zero]
      · intro c χ₁ hχ₁ ih₁
        change innerF hα ⟨φ, hU_le hφ⟩ (c • ⟨χ₁, hχ₁⟩) = 0
        rw [innerF_smul_right, ih₁, mul_zero]
    exact congrArg Subtype.val (innerF_self_eq_zero hα (horth_all ⟨φ, hU_le hφ⟩))

end GlobalInnerAndIrreducibility

section GlobalSelfDualAndBilinear

variable {n : ℕ}

def localSelfDual {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (v : Place) :
    LocalSpace α v →ₗ[ℂ] LocalSpace (fun p i => (α p i)⁻¹) v :=
  selfDualMap (p := pr v) (hα (pr v) Fact.out).choose_spec

theorem localSelfDual_R {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (v : Place)
    (g : G (pr v) n) (f : LocalSpace α v) :
    (localSelfDual hα v ⟨R g f.val, cyclic_R _ g f.2⟩).val = R g (localSelfDual hα v f).val :=
  selfDualMap_R (p := pr v) (hα (pr v) Fact.out).choose_spec g f

theorem localSelfDual_spherical {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (v : Place) :
    (localSelfDual hα v ⟨vector (normChar α (pr v)), mem_cyclic _⟩).val =
      vector (normChar (fun p i => (α p i)⁻¹) (pr v)) :=
  selfDualMap_spherical (p := pr v) (hα (pr v) Fact.out).choose_spec

def selfDualTensorS {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (S : Finset Place) :
    LocalTensor α S →ₗ[ℂ] LocalTensor (fun p i => (α p i)⁻¹) S :=
  PiTensorProduct.map fun v : ↥S => localSelfDual hα v.1

theorem selfDualTensorS_tprod {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (S : Finset Place)
    (f : (v : ↥S) → LocalSpace α v.1) :
    selfDualTensorS hα S (PiTensorProduct.tprod ℂ f) =
      PiTensorProduct.tprod ℂ fun v : ↥S => localSelfDual hα v.1 (f v) :=
  PiTensorProduct.map_tprod _ f

theorem selfDualTensorS_transition {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α)
    (S T : Finset Place) (hST : S ≤ T) :
    (selfDualTensorS hα T).comp (tensorTransition α S T hST) =
      (tensorTransition (fun p i => (α p i)⁻¹) S T hST).comp (selfDualTensorS hα S) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, tensorTransition_tprod,
    selfDualTensorS_tprod, selfDualTensorS_tprod, tensorTransition_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun v => ?_)
  by_cases hv : v.1 ∈ S
  · simp only [extVec, hv, ↓reduceDIte]
  · simp only [extVec, hv, ↓reduceDIte]
    exact Subtype.ext (localSelfDual_spherical hα v.1)

def selfDualGlobal {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) :
    PiFin α →ₗ[ℂ] PiFin (fun p i => (α p i)⁻¹) :=
  (restrictedTensorEquiv hα.unit.inv).toLinearMap.comp
    ((Module.DirectLimit.map (selfDualTensorS hα) (selfDualTensorS_transition hα)).comp
      (restrictedTensorEquiv hα.unit).symm.toLinearMap)

theorem selfDualGlobal_tprod {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (S : Finset Place)
    (f : (v : ↥S) → LocalSpace α v.1) :
    (selfDualGlobal hα (tensorToPiFin α hα.unit S (PiTensorProduct.tprod ℂ f))).val =
      liftSLin (fun p i => (α p i)⁻¹) S (pureTensor (fun p i => (α p i)⁻¹) S fun v =>
        localSelfDual hα v.1 (f v)) := by
  have h1 : (restrictedTensorEquiv hα.unit).symm
      (tensorToPiFin α hα.unit S (PiTensorProduct.tprod ℂ f)) =
      Module.DirectLimit.of ℂ (Finset Place) (LocalTensor α) (tensorTransition α) S
        (PiTensorProduct.tprod ℂ f) := by
    apply (restrictedTensorEquiv hα.unit).injective
    rw [LinearEquiv.apply_symm_apply, restrictedTensorEquiv_of]
  simp only [selfDualGlobal, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
    Module.DirectLimit.map_apply_of]
  rw [restrictedTensorEquiv_of, selfDualTensorS, PiTensorProduct.map_tprod, tensorToPiFin_tprod]

theorem selfDualGlobal_spherical {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) :
    (selfDualGlobal hα ⟨spherical α, mem_PiFin_spherical α⟩).val =
      spherical (fun p i => (α p i)⁻¹) := by
  have hsph : (⟨spherical α, mem_PiFin_spherical α⟩ : PiFin α) =
      tensorToPiFin α hα.unit ∅ (PiTensorProduct.tprod ℂ fun v =>
        ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩) := by
    apply Subtype.ext
    rw [tensorToPiFin_tprod, liftSLin_spherical hα.unit ∅]
  rw [hsph, selfDualGlobal_tprod]
  have h1 : (fun v : ↥(∅ : Finset Place) =>
        localSelfDual hα v.1 ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩) =
      fun v : ↥(∅ : Finset Place) =>
        ⟨vector (normChar (fun p i => (α p i)⁻¹) (pr v.1)), mem_cyclic _⟩ := by
    funext v
    exact (Finset.notMem_empty v.1 v.2).elim
  rw [h1, liftSLin_spherical hα.unit.inv ∅]

theorem selfDualGlobal_Rf {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (h : FinG n) (φ : PiFin α) :
    (selfDualGlobal hα ⟨Rf h φ.val, PiFin_Rf α h φ.2⟩).val = Rf h (selfDualGlobal hα φ).val := by
  obtain ⟨S0, F, hF, hFφ⟩ := exists_PiFinS hα.unit φ.2
  obtain ⟨Sh, hh⟩ := exists_bad_places h
  let S := S0 ∪ Sh
  have hφS : φ.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_left ⟨F, hF, hFφ⟩
  have hhS : ∀ v ∉ S, locP v h ∈ K (pr v) n := fun v hv => hh v fun hv' => hv (subset_union_right hv')
  rcases hφS with ⟨FS, hFS, hFSφ⟩
  rw [← range_tensorToFunS] at hFS
  obtain ⟨t, ht⟩ := hFS
  have hφt : φ = tensorToPiFin α hα.unit S t := by
    apply Subtype.ext
    change φ.val = liftSLin α S (tensorToFunS α S t)
    rw [ht, hFSφ]
  rw [hφt]
  let locR : ∀ v : ↥S, LocalSpace α v.1 →ₗ[ℂ] LocalSpace α v.1 := fun v => {
    toFun := fun f => ⟨R (locP v.1 h) f.val, cyclic_R _ _ f.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hRf_eq : (⟨Rf h (tensorToPiFin α hα.unit S t).val,
      PiFin_Rf α h (tensorToPiFin α hα.unit S t).2⟩ : PiFin α) =
      tensorToPiFin α hα.unit S (PiTensorProduct.map locR t) :=
    Subtype.ext (tensorToPiFin_Rf_of_good hα.unit S hhS t).symm
  rw [hRf_eq]
  have hcomp :
      ((PiFin fun p i => (α p i)⁻¹).subtype.comp
        ((selfDualGlobal hα).comp
          ((tensorToPiFin α hα.unit S).comp (PiTensorProduct.map locR)))) =
      (Rf h).comp ((PiFin fun p i => (α p i)⁻¹).subtype.comp
        ((selfDualGlobal hα).comp (tensorToPiFin α hα.unit S))) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      PiTensorProduct.map_tprod]
    rw [selfDualGlobal_tprod, selfDualGlobal_tprod, liftSLin_Rf_of_good hα.unit.inv S hhS]
    congr 1
    funext x
    unfold pureTensor
    simp only [RS_act, LinearMap.coe_mk, AddHom.coe_mk]
    refine prod_congr rfl fun v _ => ?_
    exact congrFun (localSelfDual_R hα v.1 (locP v.1 h) (f v)) (x v)
  exact LinearMap.congr_fun hcomp t

theorem selfDualGlobal_mem_PiFinS {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) {S : Finset Place}
    {φ : PiFin α} (hφ : φ.val ∈ PiFinS α S) :
    (selfDualGlobal hα φ).val ∈ PiFinS (fun p i => (α p i)⁻¹) S := by
  rcases hφ with ⟨F, hF, hFφ⟩
  rw [← range_tensorToFunS] at hF
  obtain ⟨t, ht⟩ := hF
  have hφt : φ = tensorToPiFin α hα.unit S t := by
    apply Subtype.ext
    change φ.val = liftSLin α S (tensorToFunS α S t)
    rw [ht, hFφ]
  rw [hφt]
  have h1 : (restrictedTensorEquiv hα.unit).symm (tensorToPiFin α hα.unit S t) =
      Module.DirectLimit.of ℂ (Finset Place) (LocalTensor α) (tensorTransition α) S t := by
    apply (restrictedTensorEquiv hα.unit).injective
    rw [LinearEquiv.apply_symm_apply, restrictedTensorEquiv_of]
  simp only [selfDualGlobal, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
    Module.DirectLimit.map_apply_of]
  rw [restrictedTensorEquiv_of]
  exact ⟨tensorToFunS _ S (selfDualTensorS hα S t),
    range_tensorToFunS _ S ▸ LinearMap.mem_range_self _ _, rfl⟩

def bilinearS (S : Finset Place) (F₁ F₂ : GS n S → ℂ) : ℂ :=
  avg (fun k : KS n S => F₁ (fun v => (k v).val) * F₂ (fun v => (k v).val))

theorem bilinearS_subset {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) {S T : Finset Place}
    (hST : S ⊆ T) {φ₁ : FinFun n} {φ₂ : FinFun n}
    (h₁ : φ₁ ∈ PiFinS α S) (h₂ : φ₂ ∈ PiFinS (fun p i => (α p i)⁻¹) S) :
    bilinearS T (evalSLin T φ₁) (evalSLin T φ₂) = bilinearS S (evalSLin S φ₁) (evalSLin S φ₂) := by
  unfold bilinearS
  have heq : (fun k : KS n T => evalSLin T φ₁ (fun v => (k v).val) *
        evalSLin T φ₂ (fun v => (k v).val)) =
      fun k : KS n T => evalSLin S φ₁ (fun v => (k ⟨v.1, hST v.2⟩).val) *
        evalSLin S φ₂ (fun v => (k ⟨v.1, hST v.2⟩).val) := by
    funext k
    rw [evalSLin_on_KS_subset hα.unit hST h₁ k, evalSLin_on_KS_subset hα.unit.inv hST h₂ k]
  rw [heq]
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hcont : Continuous (fun k : KS n S => evalSLin S φ₁ (fun v => (k v).val) *
      evalSLin S φ₂ (fun v => (k v).val)) :=
    ((continuous_TensorS hα.unit (evalSLin_mem_TensorS hα.unit h₁)).comp hc_to).mul
      ((continuous_TensorS hα.unit.inv (evalSLin_mem_TensorS hα.unit.inv h₂)).comp hc_to)
  exact avg_pi_subset (H := fun v : Place => K (pr v) n) hST _ hcont

theorem bilinearS_add_left {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) {S : Finset Place}
    {F₁ F₂ : GS n S → ℂ} {G₂ : GS n S → ℂ}
    (h₁ : F₁ ∈ TensorS α S) (h₂ : F₂ ∈ TensorS α S) (hG : G₂ ∈ TensorS (fun p i => (α p i)⁻¹) S) :
    bilinearS S (F₁ + F₂) G₂ = bilinearS S F₁ G₂ + bilinearS S F₂ G₂ := by
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hc1 : Continuous fun k : KS n S => F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val) :=
    ((continuous_TensorS hα.unit h₁).comp hc_to).mul ((continuous_TensorS hα.unit.inv hG).comp hc_to)
  have hc2 : Continuous fun k : KS n S => F₂ (fun v => (k v).val) * G₂ (fun v => (k v).val) :=
    ((continuous_TensorS hα.unit h₂).comp hc_to).mul ((continuous_TensorS hα.unit.inv hG).comp hc_to)
  unfold bilinearS
  have hsum := avg_sum ({true, false} : Finset Bool)
    (fun (b : Bool) (k : KS n S) =>
      if b then F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val)
      else F₂ (fun v => (k v).val) * G₂ (fun v => (k v).val))
    (fun b => by cases b; exact hc2; exact hc1)
  simp only [Finset.sum_pair (by decide : true ≠ false), ↓reduceIte, Bool.false_eq_true] at hsum
  have heq : (fun k : KS n S => (F₁ + F₂) (fun v => (k v).val) * G₂ (fun v => (k v).val)) =
      fun k : KS n S => F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val) +
        F₂ (fun v => (k v).val) * G₂ (fun v => (k v).val) := by
    funext k; simp [add_mul]
  rw [heq, hsum]

theorem bilinearS_add_right {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) {S : Finset Place}
    {F₁ : GS n S → ℂ} {G₁ G₂ : GS n S → ℂ}
    (h₁ : F₁ ∈ TensorS α S) (hG₁ : G₁ ∈ TensorS (fun p i => (α p i)⁻¹) S)
    (hG₂ : G₂ ∈ TensorS (fun p i => (α p i)⁻¹) S) :
    bilinearS S F₁ (G₁ + G₂) = bilinearS S F₁ G₁ + bilinearS S F₁ G₂ := by
  have hc_to : Continuous (fun k : KS n S => fun v : ↥S => (k v).val) :=
    continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v)
  have hc1 : Continuous fun k : KS n S => F₁ (fun v => (k v).val) * G₁ (fun v => (k v).val) :=
    ((continuous_TensorS hα.unit h₁).comp hc_to).mul ((continuous_TensorS hα.unit.inv hG₁).comp hc_to)
  have hc2 : Continuous fun k : KS n S => F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val) :=
    ((continuous_TensorS hα.unit h₁).comp hc_to).mul ((continuous_TensorS hα.unit.inv hG₂).comp hc_to)
  unfold bilinearS
  have hsum := avg_sum ({true, false} : Finset Bool)
    (fun (b : Bool) (k : KS n S) =>
      if b then F₁ (fun v => (k v).val) * G₁ (fun v => (k v).val)
      else F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val))
    (fun b => by cases b; exact hc2; exact hc1)
  simp only [Finset.sum_pair (by decide : true ≠ false), ↓reduceIte, Bool.false_eq_true] at hsum
  have heq : (fun k : KS n S => F₁ (fun v => (k v).val) * (G₁ + G₂) (fun v => (k v).val)) =
      fun k : KS n S => F₁ (fun v => (k v).val) * G₁ (fun v => (k v).val) +
        F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val) := by
    funext k; simp [mul_add]
  rw [heq, hsum]

theorem bilinearS_smul_left (S : Finset Place) (c : ℂ) (F₁ G₂ : GS n S → ℂ) :
    bilinearS S (c • F₁) G₂ = c * bilinearS S F₁ G₂ := by
  unfold bilinearS
  have heq : (fun k : KS n S => (c • F₁) (fun v => (k v).val) * G₂ (fun v => (k v).val)) =
      fun k : KS n S => c * (F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val)) := by
    funext k; simp [mul_assoc]
  rw [heq, avg_mul]

theorem bilinearS_smul_right (S : Finset Place) (c : ℂ) (F₁ G₂ : GS n S → ℂ) :
    bilinearS S F₁ (c • G₂) = c * bilinearS S F₁ G₂ := by
  unfold bilinearS
  have heq : (fun k : KS n S => F₁ (fun v => (k v).val) * (c • G₂) (fun v => (k v).val)) =
      fun k : KS n S => c * (F₁ (fun v => (k v).val) * G₂ (fun v => (k v).val)) := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, avg_mul]

theorem bilinearS_pureTensor {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (S : Finset Place)
    (f : (v : ↥S) → LocalSpace α v.1)
    (g : (v : ↥S) → LocalSpace (fun p i => (α p i)⁻¹) v.1) :
    bilinearS S (pureTensor α S f) (pureTensor (fun p i => (α p i)⁻¹) S g) =
      ∏ v : ↥S, avg (fun k : K (pr v.1) n => (f v).val k.val * (g v).val k.val) := by
  unfold bilinearS pureTensor
  simp_rw [← prod_mul_distrib]
  let F : ∀ v : Place, K (pr v) n → ℂ := fun v k =>
    if hv : v ∈ S then (f ⟨v, hv⟩).val k.val * (g ⟨v, hv⟩).val k.val else 1
  have hFc : ∀ v : Place, Continuous (F v) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [F, hv, ↓reduceDIte]
      have ha := normChar_nz (p := pr v) (hα.unit.atPlace v)
      have ha' := normChar_nz (p := pr v) (hα.unit.inv.atPlace v)
      exact ((eval_cont ha (f ⟨v, hv⟩).2).comp continuous_subtype_val).mul
        ((eval_cont ha' (g ⟨v, hv⟩).2).comp continuous_subtype_val)
    · simp only [F, hv, ↓reduceDIte]
      exact continuous_const
  have heq : (fun k : KS n S => ∏ v : ↥S, ((f v).val (k v).val * (g v).val (k v).val)) =
      fun k : KS n S => ∏ v : ↥S, F v.1 (k v) := by
    funext k
    refine prod_congr rfl fun v _ => by simp [F, v.2]
  rw [heq, avg_pi_prod (H := fun v : Place => K (pr v) n) S F hFc]
  refine prod_congr rfl fun v _ => by simp [F, v.2]

theorem bilinearS_RS {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) {S : Finset Place}
    {F₁ : GS n S → ℂ} {G₂ : GS n S → ℂ}
    (h₁ : F₁ ∈ TensorS α S) (h₂ : G₂ ∈ TensorS (fun p i => (α p i)⁻¹) S) (x : GS n S) :
    bilinearS S (RS_act x F₁) (RS_act x G₂) = bilinearS S F₁ G₂ := by
  have hRS_mem1 : ∀ F ∈ TensorS α S, RS_act x F ∈ TensorS α S := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span ⟨fun v => ⟨R (x v) (f v).val, cyclic_R _ _ (f v).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hRS_mem2 : ∀ G ∈ TensorS (fun p i => (α p i)⁻¹) S,
      RS_act x G ∈ TensorS (fun p i => (α p i)⁻¹) S := by
    intro G hG
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
    · rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨fun v => ⟨R (x v) (g v).val, cyclic_R _ _ (g v).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h₁
  · rintro _ ⟨f, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h₂
    · rintro _ ⟨g, rfl⟩
      change bilinearS S (pureTensor α S fun v => ⟨R (x v) (f v).val, cyclic_R _ _ (f v).2⟩)
        (pureTensor (fun p i => (α p i)⁻¹) S fun v => ⟨R (x v) (g v).val, cyclic_R _ _ (g v).2⟩) = _
      rw [bilinearS_pureTensor hα, bilinearS_pureTensor hα]
      refine prod_congr rfl fun v _ => ?_
      have ha := normChar_nz (p := pr v.1) (hα.unit.atPlace v.1)
      have ha' := normChar_nz (p := pr v.1) (hα.unit.inv.atPlace v.1)
      apply iwasawa_avg (x v) (fun y => (f v).val y * (g v).val y)
        ((eval_cont ha (f v).2).mul (eval_cont ha' (g v).2))
      intro b hb y
      rw [transforms_cyclic (vector_left ha) (f v).2 b hb y,
        transforms_cyclic (vector_left ha') (g v).2 b hb y]
      have hvm : value (normChar α (pr v.1)) b *
          value (normChar (fun p i => (α p i)⁻¹) (pr v.1)) b = (modChar (pr v.1) n b : ℂ) :=
        value_mul_inv_eq_modChar (p := pr v.1) (hα.unit.atPlace v.1) b
      calc value (normChar α (pr v.1)) b * (f v).val y *
            (value (normChar (fun p i => (α p i)⁻¹) (pr v.1)) b * (g v).val y)
          = (value (normChar α (pr v.1)) b *
              value (normChar (fun p i => (α p i)⁻¹) (pr v.1)) b) *
            ((f v).val y * (g v).val y) := by ring
        _ = (modChar (pr v.1) n b : ℂ) * ((f v).val y * (g v).val y) := by rw [hvm]
    · simp [map_zero, bilinearS, avg_const]
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
      rw [map_add, bilinearS_add_right hα (hRS_mem1 _ (Submodule.subset_span ⟨f, rfl⟩))
          (hRS_mem2 _ hg₁) (hRS_mem2 _ hg₂),
        bilinearS_add_right hα (Submodule.subset_span ⟨f, rfl⟩) hg₁ hg₂, ih₁, ih₂]
    · intro c g₁ _ ih₁
      rw [map_smul, bilinearS_smul_right, bilinearS_smul_right, ih₁]
  · simp [map_zero, bilinearS, avg_const]
  · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂
    rw [map_add, bilinearS_add_left hα (hRS_mem1 _ hf₁) (hRS_mem1 _ hf₂) (hRS_mem2 _ h₂),
      bilinearS_add_left hα hf₁ hf₂ h₂, ih₁, ih₂]
  · intro c f₁ _ ih₁
    rw [map_smul, bilinearS_smul_left, bilinearS_smul_left, ih₁]

def bilinearFFun {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (φ₁ φ₂ : PiFin α) : ℂ :=
  let S := (exists_PiFinS hα.unit φ₁.2).choose ∪ (exists_PiFinS hα.unit φ₂.2).choose
  bilinearS S (evalSLin S φ₁.val) (evalSLin S (selfDualGlobal hα φ₂).val)

theorem bilinearFFun_eq_bilinearS {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) {S : Finset Place}
    {φ₁ φ₂ : PiFin α} (h₁ : φ₁.val ∈ PiFinS α S) (h₂ : φ₂.val ∈ PiFinS α S) :
    bilinearFFun hα φ₁ φ₂ =
      bilinearS S (evalSLin S φ₁.val) (evalSLin S (selfDualGlobal hα φ₂).val) := by
  let S0 := (exists_PiFinS hα.unit φ₁.2).choose ∪ (exists_PiFinS hα.unit φ₂.2).choose
  have h10 : φ₁.val ∈ PiFinS α S0 :=
    PiFinS_mono hα.unit subset_union_left (exists_PiFinS hα.unit φ₁.2).choose_spec
  have h20 : φ₂.val ∈ PiFinS α S0 :=
    PiFinS_mono hα.unit subset_union_right (exists_PiFinS hα.unit φ₂.2).choose_spec
  let T := S0 ∪ S
  calc bilinearFFun hα φ₁ φ₂
      = bilinearS S0 (evalSLin S0 φ₁.val) (evalSLin S0 (selfDualGlobal hα φ₂).val) := rfl
    _ = bilinearS T (evalSLin T φ₁.val) (evalSLin T (selfDualGlobal hα φ₂).val) :=
        (bilinearS_subset hα subset_union_left h10 (selfDualGlobal_mem_PiFinS hα h20)).symm
    _ = bilinearS S (evalSLin S φ₁.val) (evalSLin S (selfDualGlobal hα φ₂).val) :=
        bilinearS_subset hα subset_union_right h₁ (selfDualGlobal_mem_PiFinS hα h₂)

def bilinearF {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) :
    PiFin α →ₗ[ℂ] PiFin α →ₗ[ℂ] ℂ where
  toFun φ₁ := {
    toFun := fun φ₂ => bilinearFFun hα φ₁ φ₂
    map_add' := fun φ₂ φ₃ => by
      obtain ⟨S₁, h₁⟩ := exists_PiFinS hα.unit φ₁.2
      obtain ⟨S₂, h₂⟩ := exists_PiFinS hα.unit φ₂.2
      obtain ⟨S₃, h₃⟩ := exists_PiFinS hα.unit φ₃.2
      let S := S₁ ∪ S₂ ∪ S₃
      have h1S : φ₁.val ∈ PiFinS α S :=
        PiFinS_mono hα.unit (subset_union_left.trans subset_union_left) h₁
      have h2S : φ₂.val ∈ PiFinS α S :=
        PiFinS_mono hα.unit (subset_union_right.trans subset_union_left) h₂
      have h3S : φ₃.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_right h₃
      rw [bilinearFFun_eq_bilinearS hα h1S (Submodule.add_mem _ h2S h3S),
        bilinearFFun_eq_bilinearS hα h1S h2S, bilinearFFun_eq_bilinearS hα h1S h3S,
        map_add]
      change bilinearS S (evalSLin S φ₁.val)
          (evalSLin S ((selfDualGlobal hα φ₂).val + (selfDualGlobal hα φ₃).val)) = _
      rw [map_add]
      exact bilinearS_add_right hα (evalSLin_mem_TensorS hα.unit h1S)
        (evalSLin_mem_TensorS hα.unit.inv (selfDualGlobal_mem_PiFinS hα h2S))
        (evalSLin_mem_TensorS hα.unit.inv (selfDualGlobal_mem_PiFinS hα h3S))
    map_smul' := fun c φ₂ => by
      simp only [RingHom.id_apply, smul_eq_mul]
      obtain ⟨S₁, h₁⟩ := exists_PiFinS hα.unit φ₁.2
      obtain ⟨S₂, h₂⟩ := exists_PiFinS hα.unit φ₂.2
      let S := S₁ ∪ S₂
      have h1S : φ₁.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_left h₁
      have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_right h₂
      rw [bilinearFFun_eq_bilinearS hα h1S (Submodule.smul_mem _ c h2S),
        bilinearFFun_eq_bilinearS hα h1S h2S, map_smul]
      change bilinearS S (evalSLin S φ₁.val) (evalSLin S (c • (selfDualGlobal hα φ₂).val)) = _
      rw [map_smul, bilinearS_smul_right] }
  map_add' φ₁ φ₁' := by
    ext φ₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    obtain ⟨S₁, h₁⟩ := exists_PiFinS hα.unit φ₁.2
    obtain ⟨S₁', h₁'⟩ := exists_PiFinS hα.unit φ₁'.2
    obtain ⟨S₂, h₂⟩ := exists_PiFinS hα.unit φ₂.2
    let S := S₁ ∪ S₁' ∪ S₂
    have h1S : φ₁.val ∈ PiFinS α S :=
      PiFinS_mono hα.unit (subset_union_left.trans subset_union_left) h₁
    have h1'S : φ₁'.val ∈ PiFinS α S :=
      PiFinS_mono hα.unit (subset_union_right.trans subset_union_left) h₁'
    have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_right h₂
    rw [bilinearFFun_eq_bilinearS hα (Submodule.add_mem _ h1S h1'S) h2S,
      bilinearFFun_eq_bilinearS hα h1S h2S, bilinearFFun_eq_bilinearS hα h1'S h2S]
    change bilinearS S (evalSLin S (φ₁.val + φ₁'.val)) (evalSLin S (selfDualGlobal hα φ₂).val) = _
    rw [map_add]
    exact bilinearS_add_left hα (evalSLin_mem_TensorS hα.unit h1S)
      (evalSLin_mem_TensorS hα.unit h1'S)
      (evalSLin_mem_TensorS hα.unit.inv (selfDualGlobal_mem_PiFinS hα h2S))
  map_smul' c φ₁ := by
    ext φ₂
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    obtain ⟨S₁, h₁⟩ := exists_PiFinS hα.unit φ₁.2
    obtain ⟨S₂, h₂⟩ := exists_PiFinS hα.unit φ₂.2
    let S := S₁ ∪ S₂
    have h1S : φ₁.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_left h₁
    have h2S : φ₂.val ∈ PiFinS α S := PiFinS_mono hα.unit subset_union_right h₂
    rw [bilinearFFun_eq_bilinearS hα (Submodule.smul_mem _ c h1S) h2S,
      bilinearFFun_eq_bilinearS hα h1S h2S]
    change bilinearS S (evalSLin S (c • φ₁.val)) (evalSLin S (selfDualGlobal hα φ₂).val) = _
    rw [map_smul, bilinearS_smul_left]

theorem bilinearF_spherical {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) :
    bilinearF hα ⟨spherical α, mem_PiFin_spherical α⟩ ⟨spherical α, mem_PiFin_spherical α⟩ = 1 := by
  have h0 : spherical α ∈ PiFinS α ∅ :=
    ⟨pureTensor α ∅ fun v => ⟨vector (normChar α (pr v.1)), mem_cyclic _⟩,
      Submodule.subset_span ⟨_, rfl⟩, liftSLin_spherical hα.unit ∅⟩
  change bilinearFFun hα _ _ = 1
  rw [bilinearFFun_eq_bilinearS hα h0 h0, selfDualGlobal_spherical]
  unfold bilinearS
  have heq : (fun k : KS n ∅ => evalSLin ∅ (spherical α) (fun v => (k v).val) *
        evalSLin ∅ (spherical fun p i => (α p i)⁻¹) (fun v => (k v).val)) = fun _ => 1 := by
    funext k
    change spherical α (glueS ∅ _) * spherical (fun p i => (α p i)⁻¹) (glueS ∅ _) = 1
    have h1 : glueS (n := n) ∅ (fun v => (k v).val) = 1 := by
      have : (fun v : ↥(∅ : Finset Place) => (k v).val) = 1 :=
        funext fun v => (Finset.notMem_empty v.1 v.2).elim
      rw [this, map_one]
    rw [h1, spherical_one hα.unit.unitsAt, spherical_one hα.unit.inv.unitsAt, mul_one]
  rw [heq, avg_const]

theorem bilinearF_Rf {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α) (h : FinG n) (φ₁ φ₂ : PiFin α) :
    bilinearF hα ⟨Rf h φ₁.val, PiFin_Rf α h φ₁.2⟩ ⟨Rf h φ₂.val, PiFin_Rf α h φ₂.2⟩ =
      bilinearF hα φ₁ φ₂ := by
  obtain ⟨S₁, h₁⟩ := exists_PiFinS hα.unit φ₁.2
  obtain ⟨S₂, h₂⟩ := exists_PiFinS hα.unit φ₂.2
  obtain ⟨Sh, hh⟩ := exists_bad_places h
  let S := S₁ ∪ S₂ ∪ Sh
  have h1S : φ₁.val ∈ PiFinS α S :=
    PiFinS_mono hα.unit (subset_union_left.trans subset_union_left) h₁
  have h2S : φ₂.val ∈ PiFinS α S :=
    PiFinS_mono hα.unit (subset_union_right.trans subset_union_left) h₂
  have hhS : ∀ v ∉ S, locP v h ∈ K (pr v) n := fun v hv =>
    hh v fun hv' => hv (subset_union_right hv')
  have hRS_mem : ∀ F ∈ TensorS α S, RS_act (fun v => locP v.1 h) F ∈ TensorS α S := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, rfl⟩
      exact Submodule.subset_span ⟨fun v => ⟨R (locP v.1 h) (f v).val, cyclic_R _ _ (f v).2⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hRf1 : Rf h φ₁.val ∈ PiFinS α S := by
    rcases h1S with ⟨F₁, hF₁, he₁⟩
    refine ⟨RS_act (fun v => locP v.1 h) F₁, hRS_mem F₁ hF₁, ?_⟩
    rw [← he₁, liftSLin_Rf_of_good hα.unit S hhS]
  have hRf2 : Rf h φ₂.val ∈ PiFinS α S := by
    rcases h2S with ⟨F₂, hF₂, he₂⟩
    refine ⟨RS_act (fun v => locP v.1 h) F₂, hRS_mem F₂ hF₂, ?_⟩
    rw [← he₂, liftSLin_Rf_of_good hα.unit S hhS]
  change bilinearFFun hα _ _ = bilinearFFun hα _ _
  rw [bilinearFFun_eq_bilinearS hα hRf1 hRf2, bilinearFFun_eq_bilinearS hα h1S h2S,
    selfDualGlobal_Rf hα h φ₂]
  have hM2S := selfDualGlobal_mem_PiFinS hα h2S
  have hev1 : evalSLin S (Rf h φ₁.val) = RS_act (fun v => locP v.1 h) (evalSLin S φ₁.val) := by
    conv_lhs => rw [← liftSLin_evalSLin_of_mem hα.unit h1S]
    rw [liftSLin_Rf_of_good hα.unit S hhS, evalSLin_liftSLin hα.unit S]
  have hev2 : evalSLin S (Rf h (selfDualGlobal hα φ₂).val) =
      RS_act (fun v => locP v.1 h) (evalSLin S (selfDualGlobal hα φ₂).val) := by
    conv_lhs => rw [← liftSLin_evalSLin_of_mem hα.unit.inv hM2S]
    rw [liftSLin_Rf_of_good hα.unit.inv S hhS, evalSLin_liftSLin hα.unit.inv S]
  rw [hev1, hev2]
  exact bilinearS_RS hα (evalSLin_mem_TensorS hα.unit h1S)
    (evalSLin_mem_TensorS hα.unit.inv hM2S) _

theorem bilinearF_nondeg_left {α : ℕ → Fin n → ℂ} (hα : GlobalPaired α)
    {φ₁ : PiFin α} (h : ∀ φ₂, bilinearF hα φ₁ φ₂ = 0) : φ₁ = 0 := by
  let L : Submodule ℂ (FinFun n) := {
    carrier := {f | ∃ hf : f ∈ PiFin α, ∀ φ₂ : PiFin α, bilinearF hα ⟨f, hf⟩ φ₂ = 0}
    zero_mem' := ⟨(PiFin α).zero_mem, fun φ₂ => by change bilinearF hα 0 φ₂ = 0; simp⟩
    add_mem' := fun {a b} ⟨ha, hfa⟩ ⟨hb, hfb⟩ =>
      ⟨(PiFin α).add_mem ha hb, fun φ₂ => by
        change bilinearF hα (⟨a, ha⟩ + ⟨b, hb⟩) φ₂ = 0
        rw [map_add, LinearMap.add_apply, hfa φ₂, hfb φ₂, add_zero]⟩
    smul_mem' := fun c a ⟨ha, hfa⟩ =>
      ⟨(PiFin α).smul_mem c ha, fun φ₂ => by
        change bilinearF hα (c • ⟨a, ha⟩) φ₂ = 0
        rw [map_smul, LinearMap.smul_apply, hfa φ₂, smul_zero]⟩ }
  have hL_le : L ≤ PiFin α := fun _ hf => hf.1
  have hL_R : ∀ g : FinG n, ∀ f ∈ L, Rf g f ∈ L := by
    rintro g f ⟨hf, hff⟩
    refine ⟨PiFin_Rf α g hf, fun φ₂ => ?_⟩
    have hinv := bilinearF_Rf hα g⁻¹ ⟨Rf g f, PiFin_Rf α g hf⟩ φ₂
    have heq : (⟨Rf g⁻¹ (Rf g f), PiFin_Rf α g⁻¹ (PiFin_Rf α g hf)⟩ : PiFin α) = ⟨f, hf⟩ := by
      ext x
      change f (x * g⁻¹ * g) = f x
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [← hinv, heq]
    exact hff _
  rcases PiFin_irreducible hα.unit hL_le hL_R with hbot | htop
  · have hmem : φ₁.val ∈ L := ⟨φ₁.2, h⟩
    rw [hbot] at hmem
    exact Subtype.ext hmem
  · have h0 : spherical α ∈ L := htop.symm ▸ mem_PiFin_spherical α
    have h1 := h0.2 ⟨spherical α, mem_PiFin_spherical α⟩
    rw [bilinearF_spherical hα] at h1
    exact (one_ne_zero h1).elim

end GlobalSelfDualAndBilinear

section GlobalWhittaker

variable {n : ℕ}

def sliceAt (v : Place) (φ : FinFun n) : Fun (pr v) n := fun x => φ (iota v x)

theorem sliceAt_spherical_Rf {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place) (h : FinG n) :
    sliceAt v (Rf h (spherical α)) =
      spherical α (cutGL ({v} : Set Place)ᶜ h) • R (locP v h) (vector (normChar α (pr v))) := by
  funext x
  simp only [sliceAt, Rf_apply, Pi.smul_apply, smul_eq_mul, R_apply]
  rw [spherical_eq_prod_mul_compl hα {v} (iota v x * h), Finset.coe_singleton]
  have hprod_s : (∏ w : ↥({v} : Finset Place), vector (normChar α (pr w.1)) (locP w.1 (iota v x * h))) =
      vector (normChar α (pr v)) (locP v (iota v x * h)) := by
    rw [Finset.prod_coe_sort ({v} : Finset Place)
      (fun w => vector (normChar α (pr w)) (locP w (iota v x * h))), Finset.prod_singleton]
  rw [hprod_s, map_mul, locP_iota, map_mul]
  have hci : cutGL ({v} : Set Place)ᶜ (iota v x) = 1 := by
    ext1
    refine matrix_ext_loc fun w => ?_
    rw [loc_cutGL, Units.val_one, loc_one]
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw, show loc w ((iota v x : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 from
        localComponent_liftGL_ne hw _]
  rw [hci, one_mul, mul_comm]

theorem sliceAt_mem_local {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place)
    {φ : FinFun n} (hφ : φ ∈ PiFin α) : sliceAt v φ ∈ LocalSpace α v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨h, rfl⟩
    change sliceAt v (Rf h (spherical α)) ∈ LocalSpace α v
    rw [sliceAt_spherical_Rf hα v h]
    exact Submodule.smul_mem _ _ (cyclic_R _ _ (mem_cyclic _))
  · exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ ih₁ ih₂
    exact Submodule.add_mem _ ih₁ ih₂
  · intro c f₁ _ ih₁
    exact Submodule.smul_mem _ c ih₁

def sliceAtLin {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place) :
    PiFin α →ₗ[ℂ] LocalSpace α v where
  toFun φ := ⟨sliceAt v φ.val, sliceAt_mem_local hα v φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sliceAtLin_Rf_iota {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place)
    (g : G (pr v) n) (φ : PiFin α) :
    (sliceAtLin hα v ⟨Rf (iota v g) φ.val, PiFin_Rf α (iota v g) φ.2⟩).val =
      R g (sliceAtLin hα v φ).val := by
  funext x
  change φ.val (iota v x * iota v g) = φ.val (iota v (x * g))
  rw [map_mul]

theorem sliceAtLin_surjective {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place) :
    Function.Surjective (sliceAtLin hα v) := by
  intro ⟨f, hf⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, rfl⟩
    refine ⟨⟨Rf (iota v g) (spherical α), PiFin_Rf α (iota v g) (mem_PiFin_spherical α)⟩, ?_⟩
    apply Subtype.ext
    change sliceAt v (Rf (iota v g) (spherical α)) = R g (vector (normChar α (pr v)))
    rw [sliceAt_spherical_Rf hα v (iota v g), locP_iota]
    have hci : cutGL ({v} : Set Place)ᶜ (iota v g) = 1 := by
      ext1
      refine matrix_ext_loc fun w => ?_
      rw [loc_cutGL, Units.val_one, loc_one]
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw, show loc w ((iota v g : FinG n) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 from
          localComponent_liftGL_ne hw _]
    rw [hci, spherical_one hα.unitsAt, one_smul]
  · exact ⟨0, map_zero _⟩
  · rintro f₁ f₂ _ _ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
    exact ⟨φ₁ + φ₂, by rw [map_add, h₁, h₂]; rfl⟩
  · rintro c f₁ _ ⟨φ₁, h₁⟩
    exact ⟨c • φ₁, by rw [map_smul, h₁]; rfl⟩

theorem exists_global_upper_whittaker_place {α : ℕ → Fin n → ℂ} (hα : GlobalUnit α) (v : Place) :
    ∃ W : PiFin α →ₗ[ℂ] ℂ,
      W ≠ 0 ∧ ∀ (u : G (pr v) n), u ∈ JPSS.unipSub ℚ_[pr v] n →
        ∀ φ : PiFin α,
          W ⟨Rf (iota v u) φ.val, PiFin_Rf α (iota v u) φ.2⟩ =
            stdChar (pr v) (superSum u.val) * W φ := by
  obtain ⟨A0, hA0, hA⟩ := exists_upper_whittaker (p := pr v) (α := α (pr v)) (hα.atPlace v)
  let A : LocalSpace α v →ₗ[ℂ] ℂ := A0
  refine ⟨A.comp (sliceAtLin hα v), ?_, fun u hu φ => ?_⟩
  · intro h0
    apply hA0
    ext f
    obtain ⟨φ, hφ⟩ := sliceAtLin_surjective hα v f
    have h1 := LinearMap.congr_fun h0 φ
    change A (sliceAtLin hα v φ) = 0 at h1
    rw [hφ] at h1
    exact h1
  · simp only [LinearMap.comp_apply]
    have h1 : sliceAtLin hα v ⟨Rf (iota v u) φ.val, PiFin_Rf α (iota v u) φ.2⟩ =
        ⟨R u (sliceAtLin hα v φ).val, cyclic_R _ u (sliceAtLin hα v φ).2⟩ :=
      Subtype.ext (sliceAtLin_Rf_iota hα v u φ)
    rw [h1]
    exact hA u hu (sliceAtLin hα v φ)

end GlobalWhittaker

end Selberg.Induction.PadicModel
