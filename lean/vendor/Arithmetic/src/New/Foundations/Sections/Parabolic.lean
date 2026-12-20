module

public import New.Foundations.Sections.Saturated
public import Lib.ValuedLattice.RealFiltration.IntegerJumps

@[expose] public section

open Polynomial Filter Topology RankModule RealFiltration ValuedModule
open scoped NNReal

namespace ParabolicBundle

section Ring

variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z : M.Filtration)

noncomputable def expansionHom : MetricLatticeHom (M.Sub (Fin e)) (M.Sub (Fin e)) where
  toFun U := U.comap (jetMatrix s e)
  monotone' _ _ := Sub.comap_mono _
  val_map := by simp [dim_comap_of_right_inverse (isUnit_jetMatrix s e).exists_right_inv]
  map_top' := Sub.comap_top _

noncomputable def jetFiltration : RealFiltration (M.Sub (Fin e)) :=
  (Filtration.box fun j : Fin e => z.shift j).map (expansionHom s e)

theorem step_jetFiltration (a : ℝ) : (jetFiltration s e z).step a =
    (Sub.box fun j : Fin e => z.step (a - j)).comap (jetMatrix s e) :=
  rfl

theorem mean_jetFiltration : (jetFiltration s e z).mean = e * z.mean + ∑ j : Fin e, (j : ℝ) := by
  simp [jetFiltration, mean_map, Filtration.mean_pi, mean_shift, Finset.sum_add_distrib]

end Ring

variable {K : Type} [Field K] {M : RankModule K} {e e' : ℕ}

section Point

variable {s s' : OnePoint K} {z z' : M.Filtration} {a a' : ℝ} {m : ℕ}

theorem mem_step_jetFiltration {x : Fin e → M.Carrier} :
    x ∈ (jetFiltration s e z).step a ↔
      ∀ j : ℕ, moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  refine Sub.mem_comap.trans (Sub.mem_box.trans ⟨fun hx j => ?_, fun hx j => hx j⟩)
  obtain lt | le := lt_or_ge j e
  · exact hx ⟨j, lt⟩
  · simp [moduleJet, jetRow_eq_zero le]

theorem map_jetRow_step_jetFiltration_le (j : ℕ) :
    ((jetFiltration s e z).step a).map (jetRow s e j) ≤ z.step (a - j) :=
  Sub.map_le_iff_forall_onTuples_mem.2 fun _ hx => mem_step_jetFiltration.1 hx j

theorem mem_step_jetFiltration_of_step_eq_top (top : z.step (a - m) = ⊤) {x : Fin e → M.Carrier} :
    x ∈ (jetFiltration s e z).step a ↔
      ∀ j < m, moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  refine mem_step_jetFiltration.trans ⟨fun hx j _ => hx j, fun hx j => ?_⟩
  obtain lt | le := lt_or_ge j m
  · exact hx j lt
  · exact z.antitone_step (by gcongr) (top.ge (Sub.mem_top _))

theorem step_jetFiltration_eq_top_of_step_eq_top (top : z.step a = ⊤) :
    (jetFiltration s e z).step a = ⊤ :=
  top_unique fun _ _ => (mem_step_jetFiltration_of_step_eq_top (m := 0) (by simpa)).2 nofun

theorem _root_.ValuedModule.Reduction.map_jetFiltration {O k : Type} [CommRing O] [Algebra O K]
    [CommRing k] {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N) (b : OnePoint O) (e z) :
    (jetFiltration (b.map (algebraMap O K)) e z).map r.subspaceHom =
      jetFiltration (b.map σ) e (z.map r.subspaceHom) := by
  refine eq_of_le_of_mean_le (fun a => ?_) (by simp [mean_map, mean_jetFiltration])
  simp only [step_map, step_jetFiltration, ← jetMatrix_map]
  exact (r.app_comap_le _ _).trans_eq (congrArg _ (r.isLax.map_box _))

theorem map_formMatrix_step_jetFiltration_le {T : K[X,Y] →ₗ[K] K[X,Y]} {f : ℕ → ℕ}
    (hT : ∀ F, IsSection e F → IsSection e' (T F))
    (order : ∀ (j : ℕ) F, X ^ f j ∣ localExpansion s' (T (localParameter s ^ j * F)))
    (steps : ∀ j : ℕ, z.step (a - j) ≤ z'.step (a' - f j)) :
    ((jetFiltration s e z).step a).map (formMatrix T e e') ≤ (jetFiltration s' e' z').step a' := by
  refine Sub.map_le_iff_forall_onTuples_mem.2 fun x hx => mem_step_jetFiltration.2 fun i => ?_
  rw [moduleJet, ← Matrix.onTuples_mul, jetRow, formRows_mul_formMatrix _ hT,
    formRows_eq_sum s]
  simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  obtain le | lt := le_or_gt (f j) i
  · have lower : z.step (a - j) ≤ z'.step (a' - i) := (steps j).trans (z'.antitone_step (by gcongr))
    exact lower (Submodule.smul_mem _ _ (mem_step_jetFiltration.1 hx j))
  · simp [jetAt_frame, X_pow_dvd_iff.1 (order ..) i lt]

theorem comap_localParameter_step_jetFiltration :
    ((jetFiltration s (e + 1) z).step a).comap (mulLocalParameter s e) =
      (jetFiltration s e z).step (a - 1) := by
  ext x
  rw [Sub.mem_comap, mem_step_jetFiltration, ← Nat.and_forall_add_one]
  simp [-Sub.mem_toSubmodule, mem_step_jetFiltration, moduleJet_mul_localParameter,
    sub_add_eq_sub_sub_swap]

theorem isSaturatedAt_step_jetFiltration (ne : s ≠ s') :
    IsSaturatedAt (fun e => (jetFiltration s e z).step a) s' := by
  intro e
  ext x
  rw [Sub.mem_comap]
  set y := (mulLocalParameter s' e).onTuples x
  let c := (localExpansion s (localParameter s')).coeff
  let S (j : ℕ) := (z.step (a - j)).toSubmodule
  have value_ne : c 0 ≠ 0 := by simpa [c]
  have step (j) (below : ∀ i < j, moduleJet s x i ∈ S i) :
      moduleJet s y j ∈ S j ↔ moduleJet s x j ∈ S j := by
    have lower : ∑ i ∈ .range j, c (j - i) • moduleJet s x i ∈ S j := sum_mem fun i hi =>
      have lt := Finset.mem_range.1 hi
      Submodule.smul_mem _ _ (z.antitone_step (by gcongr) (below i lt))
    have leibniz : moduleJet s y j = ∑ i ∈ .range (j + 1), c (j - i) • moduleJet s x i := by
      simp [y, c, moduleJet, ← Matrix.onTuples_mul,
        jetRow_mul_mulMatrix_eq_sum (isHomogeneous_localParameter s')]
    rw [leibniz, Finset.sum_range_succ, Submodule.add_mem_iff_right _ lower, Nat.sub_self,
      Submodule.smul_mem_iff _ value_ne]
  simp only [mem_step_jetFiltration]
  exact ⟨fun hy j => j.strong_induction_on fun j ih => (step j ih).1 (hy j),
    fun hx j => (step j fun i _ => hx i).2 (hx j)⟩

theorem map_substitutionMatrix_step_jetFiltration_le (φ : RationalMap K)
    (ramified : m ≤ φ.multiplicity s' s) :
    ((jetFiltration s e z).step a).map (φ.substitutionMatrix e) ≤
      (jetFiltration s' _ ((m : ℝ≥0) • z)).step (m * a) := by
  have steps (j : ℕ) : z.step (a - j) ≤ ((m : ℝ≥0) • z).step (m * a - (m * j : ℕ)) := by
    simpa [mul_sub] using step_le_step_smul m z (a - j)
  refine map_formMatrix_step_jetFiltration_le φ.isSection_bind₁ (fun j F => ?_) steps
  simpa only [pow_mul, AlgHom.toLinearMap_apply, map_mul, map_pow] using!
    (pow_dvd_pow_of_dvd (φ.le_multiplicity_iff.1 ramified) j).mul_right _

end Point

variable {ι : Type} {ν : ι → OnePoint K} {z : ι → M.Filtration} {r : ι → ℝ}

variable (ν z r) in

noncomputable def parabolicSections (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (jetFiltration (ν v) e (z v)).step (r v)

theorem mem_parabolicSections [Finite ι] {x : Fin e → M.Carrier} :
    x ∈ parabolicSections ν z r e ↔
      ∀ v, ∀ j < e, moduleJet (ν v) x j ∈ ((z v).step (r v - j)).toSubmodule :=
  RankModule.mem_iInf.trans <| forall_congr' fun _ =>
    Sub.mem_comap.trans (Sub.mem_box.trans Fin.forall_iff)

theorem parabolicSections_mono {z' : ι → M.Filtration} {r' : ι → ℝ}
    (h : ∀ v (j : ℕ), (z v).step (r v - j) ≤ (z' v).step (r' v - j)) :
    parabolicSections ν z r e ≤ parabolicSections ν z' r' e :=
  iInf_mono fun v => Sub.comap_mono _ (Sub.box_mono fun j => h v j)

theorem isSaturatedAt_parabolicSections {s : OnePoint K} (hs : s ∉ Set.range ν) :
    IsSaturatedAt (parabolicSections ν z r) s :=
  .iInf fun v => isSaturatedAt_step_jetFiltration fun eq => hs ⟨v, eq⟩

theorem eventually_isSaturatedAt_parabolicSections [Finite ι] :
    ∀ᶠ s in cofinite, IsSaturatedAt (parabolicSections ν z r) s :=
  (Set.finite_range ν).eventually_cofinite_notMem.mono fun _ => isSaturatedAt_parabolicSections

theorem _root_.ValuedModule.Reduction.app_parabolicSections_le {O k : Type} [CommRing O]
    [Algebra O K] [Field k] {σ : O →+* k} {N : RankModule k} (f : M.Reduction σ N)
    {b : ι → OnePoint O} (hν : ∀ v, ν v = (b v).map (algebraMap O K)) {ν' : ι → OnePoint k}
    (hν' : ∀ v, ν' v = (b v).map σ) :
    f.app (parabolicSections ν z r e) ≤ parabolicSections ν' (z · |>.map f.subspaceHom) r e := by
  refine le_iInf fun v => (f.isLax.monotone (iInf_le _ v)).trans ?_
  simpa only [hν, hν'] using! (f.map_jetFiltration (b v) e (z v)).le (r v)

theorem map_substitutionMatrix_parabolicSections_le {φ : RationalMap K} {κ : Type}
    {ν' : κ → OnePoint K} {j : κ → ι} {m : κ → ℕ}
    (ramified : ∀ w, m w ≤ φ.multiplicity (ν' w) (ν (j w))) :
    (parabolicSections ν z r e).map (φ.substitutionMatrix e) ≤
      parabolicSections ν' (fun w => (m w : ℝ≥0) • z (j w)) (fun w => m w * r (j w)) _ :=
  le_iInf fun w => (Sub.map_mono _ (iInf_le _ (j w))).trans
    (map_substitutionMatrix_step_jetFiltration_le φ (ramified w))

variable [Fintype ι]

theorem parabolicSections_eq_comap {m : ι → ℕ} (top : ∀ v, (z v).step (r v - m v) = ⊤) :
    parabolicSections ν z r e =
      (Sub.box fun c : Σ v, Fin (m v) => (z c.1).step (r c.1 - c.2)).comap
        (jointJetMatrix ν m e) := by
  ext x
  rw [Sub.mem_comap, Sub.mem_box, Sigma.forall]
  exact RankModule.mem_iInf.trans <| forall_congr' fun v =>
    (mem_step_jetFiltration_of_step_eq_top (top v)).trans Nat.forall_lt_iff_fin

theorem isDefinableFrom_parabolicSections {𝒰 : Set (M.Sub Unit)}
    (hz : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒰 U}) :
    IsDefinableFrom 𝒰 (parabolicSections ν z r e) :=
  .iInf fun v => .comap (.box fun _ => hz v _) _

theorem dim_comap_jointJetMatrix (ν : ι ↪ OnePoint K) {m : ι → ℕ}
    (he : ∑ v, m v ≤ e) (B : M.Sub (Σ v, Fin (m v))) :
    dim (B.comap (jointJetMatrix ν m e)) = e - ∑ v, m v + dim B := by
  classical
  simp [dim_comap_of_right_inverse (exists_jointJetMatrix_mul_eq_one ν he)]

end ParabolicBundle
