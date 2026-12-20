module

public import SelbergOrthogonality.Automorphic.Cusp.LeviE
public import SelbergOrthogonality.Automorphic.Cusp.SliceGen
public import SelbergOrthogonality.Automorphic.Cusp.LeviOmega
public import SelbergOrthogonality.Automorphic.HC.BlkPoly

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

section slice

variable {a b : ℕ}

def embU (a b : ℕ) : Fin a ↪ Fin (a + b) :=
  ⟨Fin.castLE (Nat.le_add_right a b), Fin.castLE_injective _⟩

def embD (a b : ℕ) : Fin b ↪ Fin (a + b) :=
  ⟨Fin.natAdd a, fun x y h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩

theorem blkM_sub_left (X X' : Matrix (Fin a) (Fin a) ℝ) :
    blkM (X - X') (0 : Matrix (Fin b) (Fin b) ℝ) = blkM X 0 - blkM X' 0 := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkM_sub_right (Y Y' : Matrix (Fin b) (Fin b) ℝ) :
    blkM (0 : Matrix (Fin a) (Fin a) ℝ) (Y - Y') = blkM 0 Y - blkM 0 Y' := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

theorem blkM_skw_left (p q : Fin a) :
    blkM (skw p q) (0 : Matrix (Fin b) (Fin b) ℝ) = skw (embU a b p) (embU a b q) := by
  rw [skw, skw, blkM_sub_left, blkM_single_left, blkM_single_left]
  rfl

theorem blkM_skw_right (p q : Fin b) :
    blkM (0 : Matrix (Fin a) (Fin a) ℝ) (skw p q) = skw (embD a b p) (embD a b q) := by
  rw [skw, skw, blkM_sub_right, blkM_single_right, blkM_single_right]
  rfl

theorem blkG_zero {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) (h : GL (Fin 0) R) :
    blkG g h = g := by
  ext i j
  rw [coe_blkG]
  exact blkM_cc (g : Matrix (Fin m) (Fin m) R) (h : Matrix (Fin 0) (Fin 0) R) i j

theorem slU_nil {m : ℕ} (φ : Fn (m + 0)) (Y : AdelicGL 0) : slU φ Y 1 = φ := by
  funext g
  show φ (blkAd g Y * 1) = φ g
  rw [mul_one]
  exact congrArg φ (Prod.ext (blkG_zero g.1 Y.1) (blkG_zero g.2 Y.2))

theorem rightFinite_slU (h : GL (Fin a) FiniteAdeles) (φ : Fn (a + b)) (Y : AdelicGL b) :
    rightFinite h (slU φ Y 1) = slU (rightFinite (blkG h 1) φ) Y 1 := by
  funext g
  show φ (blkAd (g.1, g.2 * h) Y * 1) = φ ((blkAd g Y * 1).1, (blkAd g Y * 1).2 * blkG h 1)
  simp only [mul_one]
  exact congrArg φ (Prod.ext rfl (by
    show blkG (g.2 * h) Y.2 = blkG g.2 Y.2 * blkG h 1
    rw [← blkG_mul, mul_one]))

theorem rightReal_slU (k : GL (Fin a) ℝ) (φ : Fn (a + b)) (Y : AdelicGL b) :
    rightReal k (slU φ Y 1) = slU (rightReal (blkG k 1) φ) Y 1 := by
  funext g
  show φ (blkAd (g.1 * k, g.2) Y * 1) = φ ((blkAd g Y * 1).1 * blkG k 1, (blkAd g Y * 1).2)
  simp only [mul_one]
  exact congrArg φ (Prod.ext (by
    show blkG (g.1 * k) Y.1 = blkG g.1 Y.1 * blkG k 1
    rw [← blkG_mul, mul_one]) rfl)

theorem rightFinite_slD (h : GL (Fin b) FiniteAdeles) (φ : Fn (a + b)) (g : AdelicGL a) :
    rightFinite h (slD φ g 1) = slD (rightFinite (blkG 1 h) φ) g 1 := by
  funext Y
  show φ (blkAd g (Y.1, Y.2 * h) * 1) = φ ((blkAd g Y * 1).1, (blkAd g Y * 1).2 * blkG 1 h)
  simp only [mul_one]
  exact congrArg φ (Prod.ext rfl (by
    show blkG g.2 (Y.2 * h) = blkG g.2 Y.2 * blkG 1 h
    rw [← blkG_mul, mul_one]))

theorem rightReal_slD (k : GL (Fin b) ℝ) (φ : Fn (a + b)) (g : AdelicGL a) :
    rightReal k (slD φ g 1) = slD (rightReal (blkG 1 k) φ) g 1 := by
  funext Y
  show φ (blkAd g (Y.1 * k, Y.2) * 1) = φ ((blkAd g Y * 1).1 * blkG 1 k, (blkAd g Y * 1).2)
  simp only [mul_one]
  exact congrArg φ (Prod.ext (by
    show blkG g.1 (Y.1 * k) = blkG g.1 Y.1 * blkG 1 k
    rw [← blkG_mul, mul_one]) rfl)

theorem DJ_slU (J : Finset (Fin a)) (φ : Fn (a + b)) (Y : AdelicGL b) :
    DJ J (slU φ Y 1) = slU (DJ (J.map (embU a b)) φ) Y 1 := by
  simp only [DJ, lieDeriv_slU_one, blkM_skw_left, slU_sum, Finset.sum_map]

theorem DJ_slD (J : Finset (Fin b)) (φ : Fn (a + b)) (g : AdelicGL a) :
    DJ J (slD φ g 1) = slD (DJ (J.map (embD a b)) φ) g 1 := by
  simp only [DJ, lieDeriv_slD_one, blkM_skw_right, slD_sum, Finset.sum_map]

def slUY (Y : AdelicGL b) : Fn (a + b) →ₗ[ℂ] Fn a where
  toFun φ := slU φ Y 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slDg (g : AdelicGL a) : Fn (a + b) →ₗ[ℂ] Fn b where
  toFun φ := slD φ g 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem poly_slU (Q : Polynomial ℂ) (k : ℕ) (φ : Fn (a + b)) (Y : AdelicGL b) :
    polyAct Q (casimir k) (slU φ Y 1) =
      slU (polyAct Q (HC.blkCas (Fin.castLE (Nat.le_add_right a b)) k) φ) Y 1 :=
  polyAct_comm (slUY Y) Q (fun i => iter_comm (T := HC.blkCas (Fin.castLE (Nat.le_add_right a b)) k)
    (T' := casimir k) (fun ψ => slU ψ Y 1) (fun _ => True) (fun _ _ => trivial)
    (fun ψ _ => casimir_slU ψ Y k) i φ trivial)

theorem poly_slD (Q : Polynomial ℂ) (k : ℕ) (φ : Fn (a + b)) (g : AdelicGL a) :
    polyAct Q (casimir k) (slD φ g 1) =
      slD (polyAct Q (HC.blkCas (Fin.natAdd a : Fin b → Fin (a + b)) k) φ) g 1 :=
  polyAct_comm (slDg g) Q (fun i => iter_comm (T := HC.blkCas (Fin.natAdd a : Fin b → Fin (a + b)) k)
    (T' := casimir k) (fun ψ => slD ψ g 1) (fun _ => True) (fun _ _ => trivial)
    (fun ψ _ => casimir_slD ψ g k) i φ trivial)

theorem polyDJ_slU (Q : Polynomial ℂ) (J : Finset (Fin a)) (φ : Fn (a + b)) (Y : AdelicGL b) :
    polyAct Q (DJ J) (slU φ Y 1) = slU (polyAct Q (DJ (J.map (embU a b))) φ) Y 1 :=
  polyAct_comm (slUY Y) Q (fun i => iter_comm (T := DJ (J.map (embU a b))) (T' := DJ J)
    (fun ψ => slU ψ Y 1) (fun _ => True) (fun _ _ => trivial) (fun ψ _ => DJ_slU J ψ Y) i φ trivial)

theorem polyDJ_slD (Q : Polynomial ℂ) (J : Finset (Fin b)) (φ : Fn (a + b)) (g : AdelicGL a) :
    polyAct Q (DJ J) (slD φ g 1) = slD (polyAct Q (DJ (J.map (embD a b))) φ) g 1 :=
  polyAct_comm (slDg g) Q (fun i => iter_comm (T := DJ (J.map (embD a b))) (T' := DJ J)
    (fun ψ => slD ψ g 1) (fun _ => True) (fun _ _ => trivial) (fun ψ _ => DJ_slD J ψ g) i φ trivial)

end slice

section cuts

theorem le_of_mem_cutsL : ∀ {m : ℕ} {l : List ℕ} {c : ℕ}, c ∈ cutsL (m :: l) → m ≤ c
  | _, [], _, h => by simp [cutsL] at h
  | m, m' :: l, c, h => by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp h
      exact Nat.le_add_right _ _

theorem lt_not_mem_cutsL {m d : ℕ} {l : List ℕ} (h : d < m) : d ∉ cutsL (m :: l) :=
  fun hd => absurd (le_of_mem_cutsL hd) (by omega)

theorem cutsU_cutsL (m : ℕ) (l : List ℕ) : cutsU m (cutsL (m :: l)) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ hc => not_lt.mpr (le_of_mem_cutsL hc)

theorem cutsD_cutsL {m m' : ℕ} {l : List ℕ} (hm' : 1 ≤ m') :
    cutsD m (cutsL (m :: m' :: l)) = cutsL (m' :: l) := by
  ext c
  simp only [cutsD, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hmx⟩, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hx
      simpa using hc'
  · intro hc
    have := le_of_mem_cutsL hc
    exact ⟨m + c, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc), by omega⟩, by omega⟩

theorem add_not_mem_cutsL {m m' d : ℕ} {l : List ℕ} (hd : 0 < d) (h : d ∉ cutsL (m' :: l)) :
    m + d ∉ cutsL (m :: m' :: l) := by
  intro hm
  rcases Finset.mem_insert.mp hm with e | hm
  · omega
  · obtain ⟨c, hc, e⟩ := Finset.mem_image.mp hm
    have : c = d := by omega
    exact h (this ▸ hc)

theorem mem_cutsL_cons (m m' : ℕ) (l : List ℕ) : m ∈ cutsL (m :: m' :: l) :=
  Finset.mem_insert_self _ _

end cuts

variable {n : ℕ}

theorem span_le_autoCusp {m : ℕ} {S : Set (Fn m)} (h1 : ∀ φ ∈ S, ∀ h, rightFinite h φ ∈ S)
    (h2 : ∀ φ ∈ S, ∀ k, IsOrthogonal k → rightReal k φ ∈ S) (h3 : ∀ φ ∈ S, ∀ X, lieDeriv X φ ∈ S)
    (hac : ∀ f ∈ S, IsAutomorphicForm f ∧ IsCuspForm f) : Submodule.span ℂ S ≤ autoCusp m := by
  have hac' : ∀ f ∈ Submodule.span ℂ S, IsAutomorphicForm f ∧ IsCuspForm f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hac x hx
    | zero => exact ⟨isAutomorphicForm_zero, isCuspForm_zero⟩
    | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, IsCuspForm.add hx.1 hy.1 hx.2 hy.2⟩
    | smul c x _ hx => exact ⟨hx.1.smul c, IsCuspForm.smul hx.1 hx.2 c⟩
  refine le_autoCusp ⟨fun φ hφ h => ?_, fun φ hφ k hk => ?_, fun φ hφ X => ?_⟩ hac'
  · have : (Submodule.span ℂ S).map (rightFiniteL h) ≤ Submodule.span ℂ S := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨ψ, hψ, rfl⟩
      exact Submodule.subset_span (h1 ψ hψ h)
    exact this ⟨φ, hφ, rfl⟩
  · induction hφ using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (h2 x hx k hk)
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  · induction hφ using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (h3 x hx X)
    | zero => rw [lieDeriv_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      rw [lieDeriv_add (hac' x hx).1.realSmooth.lieSmooth (hac' y hy).1.realSmooth.lieSmooth]
      exact Submodule.add_mem _ ihx ihy
    | smul c x _ ih =>
      rw [lieDeriv_smul]
      exact Submodule.smul_mem _ c ih

structure GoodS (C : Finset ℕ) (S : Set (Fn n)) : Prop where
  fin : ∀ φ ∈ S, ∀ h, rightFinite h φ ∈ S
  real : ∀ φ ∈ S, ∀ k, IsOrthogonal k → rightReal k φ ∈ S
  lie : ∀ φ ∈ S, ∀ X, lieDeriv X φ ∈ S
  par : ∀ φ ∈ S, IsParForm C φ
  ct0 : ∀ φ ∈ S, ∀ d, 0 < d → d < n → d ∉ C → ct d φ = 0

theorem autoCusp_lieSmooth (m : ℕ) : ∀ φ ∈ autoCusp m, LieSmooth φ :=
  fun _ hφ => (autoCusp_mem hφ).1.realSmooth.lieSmooth

def Hs (m : ℕ) (U : Subgroup (GL (Fin m) FiniteAdeles))
    (t : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) : Submodule ℂ (Fn m) :=
  invSub U ⊓
    kerSub (autoCusp m) ((vLin_casimir (autoCusp_lieSmooth m) (autoCusp_stable m).2.2 1).polyAct t.1) ⊓
    kerSub (autoCusp m) ((vLin_casimir (autoCusp_lieSmooth m) (autoCusp_stable m).2.2 2).polyAct t.2.1) ⊓
    kerSub (autoCusp m) ((vLin_kcas (autoCusp_lieSmooth m) (autoCusp_stable m).2.2).polyAct t.2.2)

def GT (U : (m : ℕ) → Subgroup (GL (Fin m) FiniteAdeles))
    (T : Finset (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ)) (m : ℕ) : Submodule ℂ (Fn m) :=
  if 1 ≤ m then T.sup (Hs m (U m)) else ⊥

theorem GT_mono {U : (m : ℕ) → Subgroup (GL (Fin m) FiniteAdeles)}
    {T T' : Finset (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ)} (h : T ⊆ T') (m : ℕ) :
    GT U T m ≤ GT U T' m := by
  unfold GT
  split_ifs
  · exact Finset.sup_mono h
  · exact le_rfl

theorem TS_mono {G G' : (m : ℕ) → Submodule ℂ (Fn m)} (h : ∀ m, G m ≤ G' m) :
    ∀ l : List ℕ, TS G l ≤ TS G' l
  | [] => le_rfl
  | m :: l => fun _ ht => ⟨fun y => h m (ht.1 y), fun g => TS_mono h l (ht.2 g)⟩

theorem ninv_head {m : ℕ} {l : List ℕ} {S : Set (Fn (sz (m :: l)))} (hS : GoodS (cutsL (m :: l)) S)
    {ψ : Fn (sz (m :: l))} (hψ : ψ ∈ S) : HC.NInv m ψ := by
  cases l with
  | nil =>
    intro y g
    rw [unip_eq_one_of_le (Nat.add_zero m).le, one_mul]
  | cons m' l'' => exact (hS.par ψ hψ).ninv (mem_cutsL_cons m m' l'')

theorem head_ac {m : ℕ} {l : List ℕ} {S : Set (Fn (sz (m :: l)))} (hS : GoodS (cutsL (m :: l)) S)
    {φ : Fn (sz (m :: l))} (hφ : φ ∈ S) (Y : AdelicGL (sz l)) :
    IsAutomorphicForm (slU φ Y 1) ∧ IsCuspForm (slU φ Y 1) := by
  cases l with
  | nil =>
    rw [slU_nil]
    have hp : IsParForm ∅ φ := hS.par φ hφ
    exact ⟨hp.isAutomorphicForm, fun d hd hdm => hS.ct0 φ hφ d hd hdm (Finset.notMem_empty d)⟩
  | cons m' l'' =>
    have hm := mem_cutsL_cons m m' l''
    have hp := slU_parForm (hS.par φ hφ) hm Y (x := 1) (by simp [IsOrthogonal])
    rw [cutsU_cutsL] at hp
    refine ⟨hp.isAutomorphicForm, fun d hd hdm => ?_⟩
    rw [ct_slU (hS.par φ hφ) hm hdm Y 1,
      hS.ct0 φ hφ d hd (by show d < m + sz (m' :: l''); omega) (lt_not_mem_cutsL hdm)]
    rfl

theorem ts_main : ∀ (l : List ℕ), (∀ m ∈ l, 1 ≤ m) → ∀ (P : ℕ → Polynomial ℂ),
    (∀ k, 1 ≤ k → k ≤ sz l → P k ≠ 0) → ∀ (Q : Finset (Fin (sz l)) → Polynomial ℂ),
    (∀ J, Q J ≠ 0) →
    ∃ T : Finset (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ),
      (∀ t ∈ T, t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0) ∧
      ∀ (U : (m : ℕ) → Subgroup (GL (Fin m) FiniteAdeles)),
        (∀ a b, ∀ k ∈ U a, blkG k (1 : GL (Fin b) FiniteAdeles) ∈ U (a + b)) →
        (∀ a b, ∀ k ∈ U b, blkG (1 : GL (Fin a) FiniteAdeles) k ∈ U (a + b)) →
        ∀ S : Set (Fn (sz l)), GoodS (cutsL l) S → ∀ ψ ∈ S, ψ ∈ invSub (U (sz l)) →
        (∀ k, 1 ≤ k → k ≤ sz l → polyAct (P k) (casimir k) ψ = 0) →
        (∀ J, polyAct (Q J) (DJ J) ψ = 0) → levL l ψ 1 ∈ TS (GT U T) l
  | [], _, _, _, _, _ => ⟨∅, by simp, fun _ _ _ _ _ _ _ _ _ _ => Submodule.mem_top⟩
  | m :: l', hl, P, hP, Q, hQ => by
    classical
    have ha : m ≤ m + sz l' := Nat.le_add_right m (sz l')
    obtain ⟨Q1, hQ1, H1⟩ := HC.blk_Q hP ha (Fin.castLE ha) (HC.blk1_mem ha)
    obtain ⟨Q2, hQ2, H2⟩ := HC.blk_Q hP ha (HC.botE ha) (HC.blk2_mem ha)
    obtain ⟨T', hT'0, hT'⟩ := ts_main l' (fun m' hm' => hl m' (List.mem_cons_of_mem _ hm')) Q2
      (fun k _ _ => hQ2 k) (fun J => Q (J.map (embD m (sz l')))) (fun J => hQ _)
    refine ⟨insert (Q1 1, Q1 2, Q (univ.map (embU m (sz l')))) T', ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hQ1 1, hQ1 2, hQ _⟩
      · exact hT'0 t ht
    intro U hU1 hU2 S hS ψ hψS hψU hψP hψQ
    have hm1 : 1 ≤ m := hl m (by simp)
    have hsm : RealSmooth ψ := (hS.par ψ hψS).realSmooth
    have hni : HC.NInv m ψ := ninv_head hS hψS
    have hblk : ∀ (g : AdelicGL m) (Y : AdelicGL (sz l')), HC.BlkDiag m (blkAd g Y * 1).1 :=
      fun g Y => by rw [mul_one]; exact blkDiag_blkAd g Y
    refine ⟨fun y => ?_, fun g => ?_⟩
    · show slU ψ (emb l' y) 1 ∈ GT U _ m
      simp only [GT, hm1, ↓reduceIte]
      refine Finset.le_sup (f := Hs m (U m)) (Finset.mem_insert_self _ _) ?_
      set Y := emb l' y
      have hA : slU ψ Y 1 ∈ autoCusp m := by
        refine span_le_autoCusp (S := {f | ∃ φ ∈ S, ∃ Y : AdelicGL (sz l'), f = slU φ Y 1})
          ?_ ?_ ?_ ?_ (Submodule.subset_span ⟨ψ, hψS, Y, rfl⟩)
        · rintro _ ⟨φ, hφ, Y', rfl⟩ h
          exact ⟨_, hS.fin φ hφ (blkG h 1), Y', rightFinite_slU h φ Y'⟩
        · rintro _ ⟨φ, hφ, Y', rfl⟩ k hk
          exact ⟨_, hS.real φ hφ _ (isOrthogonal_blkG_left hk), Y', rightReal_slU k φ Y'⟩
        · rintro _ ⟨φ, hφ, Y', rfl⟩ X
          exact ⟨_, hS.lie φ hφ _, Y', lieDeriv_slU_one φ Y' X⟩
        · rintro _ ⟨φ, hφ, Y', rfl⟩
          exact head_ac hS hφ Y'
      have hcas : ∀ k, 1 ≤ k → polyAct (Q1 k) (casimir k) (slU ψ Y 1) = 0 := fun k hk => by
        rw [poly_slU]
        funext g
        exact H1 ψ hsm hni hψP k hk _ (hblk g Y)
      refine ⟨⟨⟨fun u hu => ?_, hA, hcas 1 le_rfl⟩, hA, hcas 2 (by norm_num)⟩, hA, ?_⟩
      · rw [rightFinite_slU, hψU _ (hU1 m (sz l') u hu)]
      · show polyAct (Q (univ.map (embU m (sz l')))) (DJ univ) (slU ψ Y 1) = 0
        rw [polyDJ_slU, hψQ]
        rfl
    · cases l' with
      | nil => exact Submodule.mem_top
      | cons m' l'' =>
        have e : (fun y => levL (m :: m' :: l'') ψ 1 (g, y)) = levL (m' :: l'') (slD ψ g 1) 1 := by
          funext y
          show ψ (blkAd g (emb (m' :: l'') y) * 1) = ψ (blkAd g (emb (m' :: l'') y * 1) * 1)
          rw [mul_one (emb (m' :: l'') y)]
        rw [e]
        have hm := mem_cutsL_cons m m' l''
        have hm' : 1 ≤ m' := hl m' (by simp)
        have hS' : GoodS (cutsL (m' :: l''))
            {f | ∃ φ ∈ S, ∃ g : AdelicGL m, f = slD φ g 1} := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rintro _ ⟨φ, hφ, g', rfl⟩ h
            exact ⟨_, hS.fin φ hφ (blkG 1 h), g', rightFinite_slD h φ g'⟩
          · rintro _ ⟨φ, hφ, g', rfl⟩ k hk
            exact ⟨_, hS.real φ hφ _ (isOrthogonal_blkG_right hk), g', rightReal_slD k φ g'⟩
          · rintro _ ⟨φ, hφ, g', rfl⟩ X
            exact ⟨_, hS.lie φ hφ _, g', lieDeriv_slD_one φ g' X⟩
          · rintro _ ⟨φ, hφ, g', rfl⟩
            rw [← cutsD_cutsL (m := m) (l := l'') hm']
            exact slD_parForm (hS.par φ hφ) hm g' (x := 1) (by simp [IsOrthogonal])
          · rintro _ ⟨φ, hφ, g', rfl⟩ d hd hdn hdC
            rw [ct_slD (hS.par φ hφ) hm d g' 1, hS.ct0 φ hφ (m + d) (by omega)
              (by show m + d < m + sz (m' :: l''); omega) (add_not_mem_cutsL hd hdC)]
            rfl
        refine TS_mono (GT_mono (Finset.subset_insert _ _)) (m' :: l'')
          (hT' U hU1 hU2 _ hS' (slD ψ g 1) ⟨ψ, hψS, g, rfl⟩ ?_ ?_ ?_)
        · intro u hu
          rw [rightFinite_slD, hψU _ (hU2 m _ u hu)]
        · intro k hk _
          rw [poly_slD]
          funext Y
          have h2 := H2 ψ hsm hni hψP k hk _ (hblk g Y)
          rwa [show HC.blkCas (HC.botE ha) k = HC.blkCas (Fin.natAdd m : Fin (sz (m' :: l'')) → _) k
            from funext (blkCas_botE k)] at h2
        · intro J
          rw [polyDJ_slD, hψQ]
          rfl

end Selberg.Automorphic.Cusp
