module

public import New.ModP.SpectralMeasure.Orbit.Characters
public import New.ModP.SpectralMeasure.Orbit.Splitting

@[expose] public section

open Function Set Discrete CatZeroCone ParabolicBundle RealFiltration MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace Matrix

variable {R σ τ α : Type} [CommRing R] {w : σ → α} {v : τ → α}

def IsGraded (M : Matrix σ τ R) (w : σ → α) (v : τ → α) : Prop := ∀ i k, M i k ≠ 0 → w i = v k

theorem isGraded_selectionMatrix (f : σ → τ) (eq : ∀ i, w i = v (f i)) :
    (selectionMatrix R f).IsGraded w v := by
  simp +contextual [IsGraded, selectionMatrix, eq]

end Matrix

noncomputable section

namespace ModP

open CenteredFamily

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {ϱ : ℝ≥0}
  {s t : 𝔽̄_[p]ˣ}

local notation "fibre" x:max =>
  LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty 𝔽̄_[p]) x) (t : 𝔽̄_[p])

namespace SpectralMeasure

open DigitProfile Matrix IsSelfAbsorbing ValuedModule MetricLattice

variable {𝔥 : ℝ≥0} {S : SpectralMeasure W 𝔥} {n : ℕ} {σ τ : Type}
  {a : σ → Profile} {b : τ → Profile}

variable [Fintype σ] [Fintype τ] {M : Matrix τ σ (ZMod (p ^ n))}
  {E : SampleSpace → σ → ZMod (p ^ n)}

local notation "ζ" a:max => S.piFiltration n (onAllDigits ∘ a)
local notation "ζᶜ" ϱ:max a:max => ζ fun s => ϱ • 1 - a s

theorem piFiltration_coneAdd_sub (le : ∀ s μ, a s μ ≤ ϱ) : ζ a ∔ ζᶜ ϱ a = ϱ • 1 := by
  have weights : onAllDigits ∘ a + onAllDigits ∘ (ϱ • 1 - a ·) = ϱ • 1 := by
    ext
    simp [le]
  rw [← piFiltration_add, weights, piFiltration_smul, piFiltration_one_eq]

theorem piFiltration_onAllDigits_leAlong (le : ∀ j i, M j i ≠ 0 → a i ≤ b j) :
    (ζ a).LeAlong M.vecMulLinear (ζ b) := by
  classical
  exact piFiltration_leAlong _ fun i j ne _ => le j i (by simpa using ne)

variable {δ : Profile} {w w' : σ → ℕ} {v : τ → ℕ}

local notation "u" w:max => ζ (w · • δ)
local notation "uᶜ" ϱ:max w:max => ζᶜ ϱ (w · • δ)

section Splitting

variable (hE : Uniform E)

local notation "o" => oppositeInfo W.M.Filtration E

include hE in

theorem splits_apply (x : CenteredFamily W.M.Filtration _) : Splits (ϱ • info _ E) (ϱ • o) (x E) :=
  (hE.splits_oppositeInfo (x.dependsOnVar hE)).smul_pair ϱ ϱ

include hE in

theorem isOpposite_piFiltration (le : ∀ s μ, a s μ ≤ ϱ) :
    IsOpposite ((ζ a) E) ((ζᶜ ϱ a) E ∔ ϱ • o) :=
  (splits_apply hE _).isOpposite_coneAdd (hE.isOpposite_oppositeInfo.smul ϱ) (splits_apply hE _)
    (by simpa [hE] using congr($(piFiltration_coneAdd_sub le) E))

variable (S δ w) in

def splitting : Splitting (W.M.Sub Unit) :=
  have bounded := Profile.exists_uniform_bound_of_finite (w · • δ)
  { up := (u w) E
    down := (uᶜ bounded.choose w) E ∔ bounded.choose • o
    isOpposite := isOpposite_piFiltration hE bounded.choose_spec }

local notation "N" w:max => S.splitting δ w hE

variable (S n E) in

def signedFiltrations : Set W.M.Filtration :=
  {x ∔ ϱ • o | (x ∈ range (S.piFiltration n · E)) (ϱ : ℝ≥0)}

include hE in

theorem isFlat_signedFiltrations : IsFlat (S.signedFiltrations n E) := by
  have splits (A) : Splits o (info _ E) (S.piFiltration n A E) :=
    (hE.splits_oppositeInfo (dependsOnVar _ hE)).symm
  refine (S.isFlat_range_piFiltration E).adjoin ?_
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact (splits A).of_isOpposite hE.isOpposite_oppositeInfo.symm (splits B)

theorem piFiltration_mem (A) : S.piFiltration n A E ∈ S.signedFiltrations n E :=
  ⟨_, ⟨A, rfl⟩, 0, by simp⟩

theorem down_mem : (N w).down ∈ S.signedFiltrations n E := ⟨_, ⟨_, rfl⟩, _, rfl⟩

theorem splits_of_mem {z} (mem : z ∈ S.signedFiltrations n E) : (N w).Splits z :=
  (isFlat_signedFiltrations hE).additive mem (piFiltration_mem ..) (down_mem hE)

theorem splits_piFiltration (A) : (N w).Splits (S.piFiltration n A E) :=
  splits_of_mem hE (piFiltration_mem ..)

theorem splits_down : (N w).Splits (N w').down := splits_of_mem hE (down_mem hE)

theorem splitting_down (le : ∀ s μ, (w s • δ) μ ≤ ϱ) : (N w).down = (uᶜ ϱ w) E ∔ ϱ • o :=
  (splits_of_mem hE ⟨_, ⟨_, rfl⟩, ϱ, rfl⟩).eq_of_isOpposite (N w).isOpposite
    (isOpposite_piFiltration hE le)

theorem up_add : (N (w + w')).up = (N w).up ∔ (N w').up := by
  simp only [splitting, Pi.add_apply, add_smul, ← CenteredFamily.add_apply, ← piFiltration_add]
  rfl

theorem down_add : (N (w + w')).down = (N w).down ∔ (N w').down := by
  have additive (v) :
      ⟪(N v).down, (N (w + w')).down⟫ = ⟪(N v).down, (N w).down⟫ + ⟪(N v).down, (N w').down⟫ := by
    have upper : Splits (N w).up (N w').up (N v).down :=
      (isFlat_signedFiltrations hE).additive (down_mem hE) (piFiltration_mem ..)
        (piFiltration_mem ..)
    simp only [(splits_down hE).inner_eq_neg (Splitting.isOpposite _), up_add, upper, neg_add]
  apply eq_coneAdd_of_inner_eq_add <;> apply additive

theorem splitting_smul (k : ℕ) : N (k • w) = (k : ℝ≥0) • N w := by
  have up : (N (k • w)).up = (k : ℝ≥0) • (N w).up := by
    simp only [splitting, Pi.smul_apply, smul_assoc, ← nnreal_smul_apply, ← piFiltration_smul,
      Nat.cast_smul_eq_nsmul]
    rfl
  have down : (N (k • w)).down = (k : ℝ≥0) • (N w).down :=
    ((splits_down ..).smul k).eq_of_isOpposite (N (k • w)).isOpposite
      (up ▸ (N w).isOpposite.smul k)
  exact Splitting.ext up down

theorem apply_eq_orbitMap (le : ∀ s μ, (w s • δ) μ ≤ ϱ) {x y}
    (sum : y ∔ ϱ • 1 = fibre ![uᶜ ϱ w, x, u w]) : y E = (N w).orbitMap t (x E) := by
  let Z := ![uᶜ ϱ w, x, u w]
  let z := ![(uᶜ ϱ w) E, x E, (u w) E]
  have value : (fibre Z) E = fibre z :=
    (fibre_hnFiltration_apply _ _ _ hE).trans (congrArg (fibre ·) (funext fun | 0 | 1 | 2 => rfl))
  have cancel : ϱ • info _ E ∔ ϱ • o = 0 := hE.isOpposite_oppositeInfo.smul ϱ
  have splits : ∀ v, Splits (ϱ • info _ E) (ϱ • o) (z v) | 0 | 1 | 2 => splits_apply hE _
  calc _ = y E ∔ ϱ • info _ E ∔ ϱ • o :=
        (hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo (y.dependsOnVar hE) ϱ).symm
    _ = (fibre Z) E ∔ ϱ • o := by simp [Z, ← sum, hE, -nsmul_eq_mul]
    _ = fibre ![(uᶜ ϱ w) E ∔ ϱ • o, x E, (u w) E] := by
        rw [value, fibre_hnFiltration_triple_coneAdd splits (by simp [cancel])]
    _ = fibre ![(N w).down, x E, (N w).up] := by rw [splitting_down hE le, splitting]

end Splitting

variable (S t) in

theorem exists_coneAdd_eq_fibre_hnFiltration (le : ∀ s μ, a s μ ≤ ϱ) (x) :
    ∃ y, y ∔ ϱ • 1 = fibre ![ζᶜ ϱ a, x, ζ a] := by
  have outer : fibre ![ζᶜ ϱ a, 0, ζ a] = ϱ • 1 := by
    simp [hnFiltration_triple_zero, coneAdd_comm, piFiltration_coneAdd_sub le]
  have above : fibre ![ζᶜ ϱ a, 0, ζ a] ≤ fibre ![ζᶜ ϱ a, x, ζ a] :=
    .fibre_hnFiltration _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => .zero_left
  exact exists_coneAdd_smul_one_eq (outer ▸ above)

variable {x x' y y' : (S.characters n δ).Sub σ} {z z' : (S.characters n δ).Sub τ}

variable (t w x) in

theorem exists_family_apply_eq_orbitMap : ∃ y : (S.characters n δ).Sub σ,
    ∀ E (hE : Uniform E), y.family E = (S.splitting δ w hE).orbitMap t (x.family E) := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  choose N sum using S.exists_coneAdd_eq_fibre_hnFiltration t le
  have mono {y} (below : x.family ≤ y) : N x.family ≤ N y := by
    refine .of_add_smul_one (θ := ϱ) ?_
    rw [sum, sum]
    exact .fibre_hnFiltration _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => below
  let T := ζ fun _ : σ => δ
  have fixed : N T = T := ext fun E hE => (apply_eq_orbitMap hE le (sum T)).trans
    (Splitting.orbitMap_eq_of_splits (splits_piFiltration ..) t)
  have bounded : N x.family ≤ T := (mono family_le).trans_eq fixed
  have : (N x.family).IsSelfAbsorbing := .of_le (mono le_self) bounded
  obtain ⟨y, eq⟩ := exists_family_eq bounded
  exact ⟨y, fun E hE => eq ▸ apply_eq_orbitMap hE le (sum _)⟩

def orbitMap (w : σ → ℕ) (t : 𝔽̄_[p]ˣ) (x : (S.characters n δ).Sub σ) : (S.characters n δ).Sub σ :=
  (exists_family_apply_eq_orbitMap t w x).choose

local notation "N" => orbitMap

theorem family_orbitMap_apply (hE : Uniform E) :
    (N w t x).family E = (S.splitting δ w hE).orbitMap t (x.family E) :=
  (exists_family_apply_eq_orbitMap ..).choose_spec E hE

attribute [irreducible] orbitMap

theorem family_orbitMap_coneAdd (le : ∀ s μ, (w s • δ) μ ≤ ϱ) :
    (N w t x).family ∔ ϱ • 1 = fibre ![uᶜ ϱ w, x.family, u w] := by
  obtain ⟨y, sum⟩ := S.exists_coneAdd_eq_fibre_hnFiltration t le x.family
  have same : (N w t x).family = y :=
    ext fun _ hE => (family_orbitMap_apply hE).trans (apply_eq_orbitMap hE le sum).symm
  rwa [same]

theorem orbitMap_eq
    (h : ∀ E (hE : Uniform E), (S.splitting δ w hE).orbitMap t (x.family E) = y.family E) :
    N w t x = y :=
  family_injective (ext fun E hE => (family_orbitMap_apply hE).trans (h E hE))

theorem mem_hom_orbitMap (graded : M.IsGraded v w) (maps : M ∈ x.hom z) :
    M ∈ (N w t x).hom (N v t z) := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (Sum.elim w v · • δ)
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_coneAdd (w := w) (le <| .inl ·),
    family_orbitMap_coneAdd (w := v) (le <| .inr ·)]
  exact .fibre_hnFiltration _ _ fun
    | 0 | 2 => piFiltration_onAllDigits_leAlong fun j i ne => by simp only [graded j i ne, le_rfl]
    | 1 => mem_hom_iff_leAlong.1 maps

@[gcongr] theorem orbitMap_mono (le : x ≤ y) : N w t x ≤ N w t y := by
  classical
  rw [← Sub.one_mem_hom_iff_le] at le ⊢
  exact mem_hom_orbitMap (by simp +contextual [IsGraded, Matrix.one_apply]) le

theorem val_orbitMap : val (N w t x) = val x := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  have mass := calc val (N w t x) + (⟪u w, 1⟫ + ⟪uᶜ ϱ w, 1⟫)
    _ = ⟪(N w t x).family ∔ ϱ • 1, 1⟫ := by
        rw [← S.piFiltration_coneAdd_sub le, inner_coneAdd_one, inner_coneAdd_one, val_eq]
    _ = ⟪uᶜ ϱ w, 1⟫ + val x + ⟪u w, 1⟫ := by
        rw [family_orbitMap_coneAdd le, inner_fibre_hnFiltration_one, val_eq]
        exact Fin.sum_univ_three _
  linarith

theorem orbitMap_of_family_eq {A} (eq : x.family = S.piFiltration n A) : N w t x = x :=
  orbitMap_eq fun _ _ => Splitting.orbitMap_eq_of_splits (eq ▸ splits_piFiltration ..) t

theorem orbitMap_zero : N 0 t x = x :=
  orbitMap_eq (w := 0 • 0) fun _ _ => Splitting.orbitMap_eq_of_splits (t := t) <| by
    rw [splitting_smul]
    simp [Splitting.Splits, Splits]

structure IsTranslate (w : σ → ℕ) (t : 𝔽̄_[p]ˣ) (x y : (S.characters n δ).Sub σ) : Prop where
  forth : N w t x = y
  back : N w t⁻¹ y = x

namespace IsTranslate

theorem of_le (forth : N w t x ≤ y) (back : N w t⁻¹ y ≤ x) : IsTranslate w t x y :=
  ⟨eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back),
    eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)⟩

theorem of_ge (forth : y ≤ N w t x) (back : x ≤ N w t⁻¹ y) : IsTranslate w t x y :=
  ⟨(eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back)).symm,
    (eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)).symm⟩

theorem zero : IsTranslate 0 t x x := ⟨orbitMap_zero, orbitMap_zero⟩

theorem map (h : IsTranslate w t x y) (graded : M.IsGraded v w) :
    IsTranslate v t (x.map M) (y.map M) :=
  have le (t x) : (N w t x).map M ≤ N v t (x.map M) :=
    Sub.map_le_iff_mem_hom.2 (mem_hom_orbitMap graded (x.mem_hom_mapSup M ⊥))
  of_ge (h.forth ▸ le t x) (h.back ▸ le t⁻¹ y)

theorem comap (h : IsTranslate v t z z') (graded : M.IsGraded v w) :
    IsTranslate w t (z.comap M) (z'.comap M) :=
  have le (t z) : N w t (z.comap M) ≤ (N v t z).comap M :=
    Sub.le_infComap_iff.2 ⟨le_top, mem_hom_orbitMap graded (Sub.mem_hom_infComap ⊤ M z)⟩
  of_le (h.forth ▸ le t z) (h.back ▸ le t⁻¹ z')

theorem inf (h : IsTranslate w t x y) (h' : IsTranslate w t x' y') :
    IsTranslate w t (x ⊓ x') (y ⊓ y') :=
  have le (t x x') : N w t (x ⊓ x') ≤ N w t x ⊓ N w t x' :=
    Monotone.map_inf_le (fun _ _ => orbitMap_mono) x x'
  of_le (h.forth ▸ h'.forth ▸ le t x x') (h.back ▸ h'.back ▸ le t⁻¹ y y')

theorem finset_inf {ι : Type} {x y : ι → (S.characters n δ).Sub σ} {I : Finset ι}
    (h : ∀ i ∈ I, IsTranslate w t (x i) (y i)) : IsTranslate w t (I.inf x) (I.inf y) :=
  of_le (Finset.le_inf fun i mem => by grw [Finset.inf_le mem, (h i mem).forth])
    (Finset.le_inf fun i mem => by grw [Finset.inf_le mem, (h i mem).back])

end IsTranslate

abbrev HasOrbit (x : (S.characters n δ).Sub σ) (w : σ → ℕ) : Prop := IsTranslate w 1 x x

namespace HasOrbit

variable (h : HasOrbit x w)
include h

theorem splitting (hE : Uniform E) : (S.splitting δ w hE).HasOrbit (x.family E) := by
  rw [Splitting.HasOrbit, ← family_orbitMap_apply, h.forth]

theorem add (h' : HasOrbit x w') : HasOrbit x (w + w') :=
  have fixed : N (w + w') 1 x = x := orbitMap_eq fun _ hE => (h.splitting hE).coneAdd_of_commute
    (h'.splitting hE) (splits_piFiltration ..) (splits_down ..) (up_add hE) (down_add hE)
  ⟨fixed, by simpa⟩

theorem orbitMap_orbitMap (k : ℕ) : N (k • w) s (N w t x) = N w (t * s ^ k) x := by
  refine orbitMap_eq fun _ hE => ?_
  simp only [family_orbitMap_apply hE, splitting_smul]
  exact (h.splitting hE).orbitMap_orbitMap _ s t

theorem isTranslate (k : ℕ) : IsTranslate (k • w) t x (N w (t ^ k) x) where
  forth := calc
    _ = N (k • w) t (N w 1 x) := by rw [h.forth]
    _ = _ := by rw [h.orbitMap_orbitMap, one_mul]
  back := calc
    _ = N w 1 x := by rw [h.orbitMap_orbitMap, inv_pow, mul_inv_cancel]
    _ = x := h.forth

end HasOrbit

end SpectralMeasure

end ModP
