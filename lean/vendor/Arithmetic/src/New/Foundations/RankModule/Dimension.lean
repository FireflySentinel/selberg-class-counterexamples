module

public import New.Foundations.RankModule.Continuity

@[expose] public section

open ValuedModule MetricLattice

variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace RankModule

variable {A B : M.Sub ι}

noncomputable abbrev dim (A : M.Sub ι) : ℝ := val A

theorem dim_bot : dim (⊥ : M.Sub ι) = 0 := M.valuation_bot ι

@[gcongr] theorem dim_mono (h : A ≤ B) : dim A ≤ dim B := val_mono h

@[simp] theorem dim_top : dim (⊤ : M.Sub ι) = Fintype.card ι := M.val_top ι

variable (M) in

theorem val_top_unit : val (⊤ : M.Sub Unit) = 1 := dim_top.trans (by simp)

theorem dim_pi {τ : J → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) (A : ∀ j, M.Sub (τ j)) :
    dim (Sub.pi e A) = ∑ j, dim (A j) := by
  apply le_antisymm
  · simpa [relVal, dim_bot] using relVal_pi_le e A fun _ => ⊥
  · simpa [relVal, dim_top, ← Fintype.card_congr e, sub_add] using
      relVal_pi_le e (fun _ => ⊤) A

theorem dim_box (U : ι → M.Sub Unit) : dim (Sub.box U) = ∑ i, dim (U i) := dim_pi _ U

theorem dim_pow (U : M.Sub Unit) : dim (U.pow ι) = Fintype.card ι * dim U := by
  simp [dim_box]

theorem dim_of_isEmpty [IsEmpty ι] (A : M.Sub ι) : dim A = 0 := by
  rw [Subsingleton.elim A ⊥, dim_bot]

theorem dim_map_add_dim_infKer (t : Matrix κ ι R) (A : M.Sub ι) :
    dim (A.map t) + dim (A.infKer t) = dim A := by
  simpa [dim_bot] using! val_mapSup_add_val_infComap A t ⊥

theorem dist_map_le (t : Matrix κ ι R) (A B : M.Sub ι) : dist (A.map t) (B.map t) ≤ dist A B := by
  have contracts : dist (A.map t) (B.map t) + dist (A.infKer t) (B.infKer t) ≤
      dist A B + dist (⊥ : M.Sub κ) ⊥ := Premodule.dist_mapSup_add_dist_infComap_le
  simpa using le_of_add_le_of_nonneg_left contracts dist_nonneg

theorem dim_map_infKer (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    dim ((A.infKer k).map p) = dim (A.map (k.fromRows p)) - dim (A.map k) := by
  linarith [A.infKer_fromRows k p ▸ dim_map_add_dim_infKer (k.fromRows p) A,
    dim_map_add_dim_infKer k A, dim_map_add_dim_infKer p (A.infKer k)]

theorem dim_comap_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R}
    (onto : ∃ s : Matrix ι κ R, t * s = 1) (B : M.Sub κ) :
    dim (B.comap t) = Fintype.card ι - Fintype.card κ + dim B := by
  have modular : Fintype.card κ + dim (B.comap t) = Fintype.card ι + dim B := by
    simpa [Sub.mapSup_eq, Sub.map_top_of_mul_eq_one onto.choose_spec] using!
      val_mapSup_add_val_infComap ⊤ t B
  linarith

theorem dim_inf_add_dim_inf_le {S U : M.Sub ι} {t : Matrix κ ι R} {V : M.Sub κ}
    (maps : t ∈ (S ⊓ U).hom V) (T : M.Sub κ) :
    dim (S ⊓ U) + dim (T ⊓ V) ≤ dim (S.infComap t T ⊓ U) + dim (S.mapSup t T ⊓ V) := by
  have kernel_le : (S ⊓ U).infComap t (T ⊓ V) ≤ S.infComap t T ⊓ U :=
    le_inf (Sub.infComap_mono inf_le_left inf_le_left)
      ((Sub.infComap_le_left ..).trans inf_le_right)
  have image_le : (S ⊓ U).mapSup t (T ⊓ V) ≤ S.mapSup t T ⊓ V :=
    le_inf (Sub.mapSup_mono inf_le_left inf_le_left) (Sub.mapSup_le_iff.2 ⟨maps, inf_le_right⟩)
  linarith [dim_mono kernel_le, dim_mono image_le, val_mapSup_add_val_infComap (S ⊓ U) t (T ⊓ V)]

theorem relVal_iInf_comap_le {τ : J → Type} [∀ j, Fintype (τ j)] {t : ∀ j, Matrix (τ j) ι R}
    {B C : ∀ j, M.Sub (τ j)} (maps : ∀ j, A.map (t j) ≤ C j) :
    relVal A (⨅ j, (B j).comap (t j)) ≤ ∑ j, relVal (C j) (B j) :=
  relVal_le_sum _ (fun _ => 0) t (fun x hx j _ _ => maps j (Sub.mem_map.2 ⟨x, hx, rfl⟩))
    (by simp [mem_iInf])

end RankModule

open RankModule CompleteMetricLattice

namespace ValuedModule.Reduction

variable {O k : Type} [CommRing O] [CommRing k] [Algebra O R] {σ : O →+* k} {N : RankModule k}
  (r : M.Reduction σ N)

theorem dim_app (A : M.Sub ι) : dim (r.app A) = dim A := by
  apply le_antisymm
  · linarith [r.val_sub A ⊤, val_le_val_top (r.app (⊤ : M.Sub ι)), M.val_top ι, N.val_top ι]
  · linarith [r.val_sub A ⊥, val_nonneg (r.app (⊥ : M.Sub ι)), M.valuation_bot ι]

@[simp] theorem app_bot : r.app (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_of_val_nonpos ((r.dim_app ⊥).trans dim_bot).le

@[simp] theorem app_top : r.app (⊤ : M.Sub ι) = ⊤ :=
  eq_of_le_of_val_le le_top (by simp [dim_app])

theorem app_comap_le (t : Matrix κ ι O) (B : M.Sub κ) :
    r.app (B.comap (t.mapAlgebraMap R)) ≤ (r.app B).comap (t.map σ) :=
  (r.isLax.le_infComap ⊤ t B).trans (Sub.infComap_mono le_top le_rfl)

theorem map_app_le (t : Matrix κ ι O) (A : M.Sub ι) :
    (r.app A).map (t.map σ) ≤ r.app (A.map (t.mapAlgebraMap R)) :=
  (Sub.mapSup_mono le_rfl bot_le).trans (r.isLax.mapSup_le A t ⊥)

theorem app_infKer_le (t : Matrix κ ι O) (A : M.Sub ι) :
    r.app (A.infKer (t.mapAlgebraMap R)) ≤ (r.app A).infKer (t.map σ) := by
  simpa only [app_bot] using! r.isLax.le_infComap A t ⊥

end ValuedModule.Reduction

namespace ValuedModule.Hom

variable (φ : M.Hom N)

theorem app_map (t : Matrix κ ι R) (A : M.Sub ι) : φ.app (A.map t) = (φ.app A).map t := by
  rw [Sub.map, φ.app_mapSup, φ.app_bot, Sub.map]

theorem app_infKer (A : M.Sub ι) (t : Matrix κ ι R) : φ.app (A.infKer t) = (φ.app A).infKer t := by
  rw [Sub.infKer, φ.app_infComap, φ.app_bot, Sub.infKer]

theorem app_eval {O : Type} {T : Type*} [CommRing O] (σ : O →+* R) (w : PPFormula O T ι)
    (U : T → M.Sub Unit) : φ.app (w.eval σ U) = w.eval σ fun a => φ.app (U a) := by
  simp only [PPFormula.eval, app_map, app_infKer, φ.isLax.map_box]

end ValuedModule.Hom

namespace ValuedModule.IsDefinableFrom

variable {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem app {A : M.Sub ι} (hA : IsDefinableFrom 𝒰 A) (φ : M.Hom N) (maps : Set.MapsTo φ.app 𝒰 𝒱) :
    IsDefinableFrom 𝒱 (φ.app A) := by
  induction hA with
  | of_mem mem => exact of_mem (maps mem)
  | bot => simpa using bot
  | top => simpa using top
  | mapSup _ t _ hA hB => simpa only [φ.app_mapSup] using hA.mapSup t hB
  | infComap _ t _ hA hB => simpa only [φ.app_infComap] using hA.infComap t hB

theorem exists_app_eq {B : N.Sub ι} (hB : IsDefinableFrom 𝒱 B) (φ : M.Hom N)
    (onto : Set.SurjOn φ.app 𝒰 𝒱) : ∃ A, IsDefinableFrom 𝒰 A ∧ φ.app A = B := by
  induction hB with
  | of_mem mem => exact (onto mem).imp fun _ => .imp_left of_mem
  | bot => exact ⟨⊥, bot, φ.app_bot⟩
  | top => exact ⟨⊤, top, φ.app_top⟩
  | mapSup _ t _ ih ih' =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro ih ih'
    exact ⟨_, hA.mapSup t hB, φ.app_mapSup ..⟩
  | infComap _ t _ ih ih' =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro ih ih'
    exact ⟨_, hA.infComap t hB, φ.app_infComap ..⟩

end ValuedModule.IsDefinableFrom
