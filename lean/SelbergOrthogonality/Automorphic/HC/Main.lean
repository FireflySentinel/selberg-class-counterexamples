module

public import SelbergOrthogonality.Automorphic.HC.Transfer
public import SelbergOrthogonality.Automorphic.HC.Fin

@[expose] public section

noncomputable section

open Finset

namespace Selberg.Automorphic.HC

open Selberg Selberg.Automorphic.Cusp


open scoped IsMulCommutative


variable {n : ℕ}

theorem gtr_mem {R : Type*} [Ring R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (D : Subalgebra ℚ R) {e : ι → ι → R} {S : Finset ι} (he : ∀ i ∈ S, ∀ j ∈ S, e i j ∈ D)
    (r : ℕ) : gtr e S r ∈ D := by
  have h : ∀ r, ∀ i ∈ S, ∀ j, pw e S r i j ∈ D := by
    intro r
    induction r with
    | zero =>
      intro i _ j
      rw [pw_zero]
      split_ifs
      · exact D.one_mem
      · exact D.zero_mem
    | succ r ih =>
      intro i hi j
      rw [pw_succ]
      exact D.sum_mem fun l hl => D.mul_mem (he i hi l hl) (ih l hl j)
  exact D.sum_mem fun i hi => h r i hi i

theorem unshift_mem {R : Type*} [Ring R] [Algebra ℚ R] (D : Subalgebra ℚ R) {m : ℕ}
    (e : Fin m → Fin m → R) (S : Finset (Fin m)) (c k : ℕ)
    (h : ∀ r, gtr (shiftE e (c : R)) S r ∈ D) : gtr e S k ∈ D := by
  have e2 := gtr_shift (shiftE e (c : R)) S (-(c : R)) (fun i j => (Nat.cast_commute c _).neg_left) k
  rw [shiftE_shiftE] at e2
  rw [e2]
  exact D.sum_mem fun r _ => D.mul_mem (D.mul_mem (D.natCast_mem _)
    (D.pow_mem (D.neg_mem (D.natCast_mem c)) _)) (h r)

theorem pw_reindex {R : Type*} [Ring R] {m : ℕ} (e : Fin n → Fin n → R) {σ : Fin m → Fin n}
    (hσ : Function.Injective σ) :
    ∀ r i j, pw (fun i j => e (σ i) (σ j)) univ r i j = pw e (univ.map ⟨σ, hσ⟩) r (σ i) (σ j)
  | 0, i, j => by simp [pw_zero, hσ.eq_iff]
  | r + 1, i, j => by
    rw [pw_succ, pw_succ, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pw_reindex e hσ r]

theorem gtr_reindex {R : Type*} [Ring R] {m : ℕ} (e : Fin n → Fin n → R) {σ : Fin m → Fin n}
    (hσ : Function.Injective σ) (r : ℕ) :
    gtr (fun i j => e (σ i) (σ j)) univ r = gtr e (univ.map ⟨σ, hσ⟩) r := by
  unfold gtr
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pw_reindex e hσ]

def botE {a : ℕ} (ha : a ≤ n) : Fin (n - a) → Fin n := fun i => ⟨i + a, by omega⟩

theorem botE_strictMono {a : ℕ} (ha : a ≤ n) : StrictMono (botE ha) := by
  intro i j h
  simp only [botE, Fin.lt_def] at h ⊢
  omega

theorem map_castLE {a : ℕ} (ha : a ≤ n) :
    univ.map ⟨Fin.castLE ha, Fin.castLE_injective ha⟩ = Lblk n a := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Lblk]
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    exact ⟨⟨i, h⟩, rfl⟩

theorem map_botE {a : ℕ} (ha : a ≤ n) :
    univ.map ⟨botE ha, (botE_strictMono ha).injective⟩ = (Lblk n a)ᶜ := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    Finset.mem_compl, mem_Lblk]
  constructor
  · rintro ⟨j, rfl⟩
    simp [botE]
  · intro h
    exact ⟨⟨i - a, by omega⟩, Fin.ext (by simp [botE]; omega)⟩

theorem card_Lblk {a : ℕ} (ha : a ≤ n) : (Lblk n a).card = a := by
  rw [← map_castLE ha, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem shiftE_reindex {R : Type*} [Ring R] {m : ℕ} (e : Fin n → Fin n → R) {σ : Fin m → Fin n}
    (hσ : Function.Injective σ) (c : R) :
    (fun i j => shiftE e c (σ i) (σ j)) = shiftE (fun i j => e (σ i) (σ j)) c := by
  funext i j
  simp [shiftE, hσ.eq_iff]

abbrev SubE (n a : ℕ) : Type :=
  @Subalgebra ℚ (Module.End ℂ (SS n a)) _ (Ring.toSemiring (R := Module.End ℂ (SS n a))) _

def presJ (a : ℕ) : SubE n a where
  carrier := {T | ∀ ψ ∈ Jvec a, T ψ ∈ Jvec a}
  mul_mem' {S T} hS hT ψ hψ := hS _ (hT ψ hψ)
  one_mem' ψ hψ := hψ
  add_mem' {S T} hS hT ψ hψ := (Jvec a).add_mem (hS ψ hψ) (hT ψ hψ)
  zero_mem' ψ _ := (Jvec a).zero_mem
  algebraMap_mem' r ψ hψ := by
    rw [Module.algebraMap_end_apply]
    exact (Jvec a).smul_of_tower_mem r hψ

def blkGen (n a : ℕ) : Set (Module.End ℂ (SS n a)) :=
  {x | ∃ i j : Fin n, ((i : ℕ) < a ↔ (j : ℕ) < a) ∧ x = Dop a i j}

theorem blkGen_le_presJ (a : ℕ) : (Algebra.adjoin ℚ (blkGen n a) : SubE n a) ≤ presJ a := by
  refine Algebra.adjoin_le ?_
  intro x hx
  obtain ⟨i, j, hij, rfl⟩ := hx
  intro ψ hψ g hg
  exact lieDeriv_m_zero hψ hij hg

def αS (n a : ℕ) (r : ℕ) : Module.End ℂ (SS n a) := gtr (Dop a) (Lblk n a) r

def βS (n a : ℕ) (r : ℕ) : Module.End ℂ (SS n a) :=
  gtr (shiftE (Dop a) ((Lblk n a).card : Module.End ℂ (SS n a))) (Lblk n a)ᶜ r

theorem αS_mem (a r : ℕ) : αS n a r ∈ (Algebra.adjoin ℚ (blkGen n a) : SubE n a) := by
  refine gtr_mem (Algebra.adjoin ℚ (blkGen n a)) (fun i hi j hj => Algebra.subset_adjoin ?_) r
  rw [mem_Lblk] at hi hj
  exact ⟨i, j, by simp [hi, hj], rfl⟩

theorem βS_mem (a r : ℕ) : βS n a r ∈ (Algebra.adjoin ℚ (blkGen n a) : SubE n a) := by
  refine gtr_mem (Algebra.adjoin ℚ (blkGen n a)) (fun i hi j hj => ?_) r
  rw [Finset.mem_compl, mem_Lblk] at hi hj
  refine Subalgebra.add_mem _ (Algebra.subset_adjoin (show Dop a i j ∈ blkGen n a from
    ⟨i, j, by simp [hi, hj], rfl⟩)) ?_
  split_ifs
  · exact Subalgebra.natCast_mem _ _
  · exact Subalgebra.zero_mem _

theorem commute_blk (a : ℕ) {T : Module.End ℂ (SS n a)}
    (hT : ∀ i j : Fin n, ((i : ℕ) < a ↔ (j : ℕ) < a) → Commute T (Dop a i j))
    {y : Module.End ℂ (SS n a)} (hy : y ∈ (Algebra.adjoin ℚ (blkGen n a) : SubE n a)) :
    Commute T y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    exact hT i j hij
  | algebraMap r => exact Algebra.commutes r T |>.symm
  | add x y _ _ hx hy => exact hx.add_right hy
  | mul x y _ _ hx hy => exact hx.mul_right hy

theorem αS_commute (a r : ℕ) (i j : Fin n) (hij : (i : ℕ) < a ↔ (j : ℕ) < a) :
    Commute (αS n a r) (Dop a i j) :=
  (commute_e_gtr (glRel_Dop a) (Lblk n a) (by simp [mem_Lblk, hij]) r).symm

theorem βS_commute (a r : ℕ) (i j : Fin n) (hij : (i : ℕ) < a ↔ (j : ℕ) < a) :
    Commute (βS n a r) (Dop a i j) := by
  have h := (commute_e_gtr (glRel_shiftE (glRel_Dop (n := n) a) (Lblk n a).card) (Lblk n a)ᶜ
    (p := i) (q := j) (by simp [mem_Lblk, hij]) r).symm
  have e : Dop a i j = shiftE (Dop a) ((Lblk n a).card : Module.End ℂ (SS n a)) i j -
      (if i = j then ((Lblk n a).card : Module.End ℂ (SS n a)) else 0) := by
    simp only [shiftE]
    exact (@add_sub_cancel_right (Module.End ℂ (SS n a)) _ _ _).symm
  have h2 : Commute (βS n a r) (if i = j then ((Lblk n a).card : Module.End ℂ (SS n a)) else 0) := by
    split_ifs
    · exact Nat.cast_commute _ _ |>.symm
    · exact Commute.zero_right _
  rw [e]
  exact @Commute.sub_right (Module.End ℂ (SS n a)) _ _ _ _ h h2

theorem gelfand_α {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : a < J) : newt a (αS n a) J = 0 := by
  have h := gelfand_S (n := n) a (Fin.strictMono_castLE ha) 0 hJ
  have e : (fun r => gtr (shiftE (fun i j => Dop (n := n) a (Fin.castLE ha i) (Fin.castLE ha j))
      ((0 : ℕ) : Module.End ℂ (SS n a))) univ r) = αS n a := by
    funext r
    have h0 : shiftE (fun i j => Dop (n := n) a (Fin.castLE ha i) (Fin.castLE ha j))
        ((0 : ℕ) : Module.End ℂ (SS n a)) = fun i j => Dop a (Fin.castLE ha i) (Fin.castLE ha j) := by
      funext i j; simp [shiftE]
    rw [h0, gtr_reindex (Dop a) (Fin.castLE_injective ha), map_castLE ha]
    rfl
  rw [← e]
  exact h

theorem gelfand_β {a : ℕ} (ha : a ≤ n) {J : ℕ} (hJ : n - a < J) : newt (n - a) (βS n a) J = 0 := by
  have h := gelfand_S (n := n) a (botE_strictMono ha) a hJ
  have e : (fun r => gtr (shiftE (fun i j => Dop (n := n) a (botE ha i) (botE ha j))
      ((a : ℕ) : Module.End ℂ (SS n a))) univ r) = βS n a := by
    funext r
    rw [← shiftE_reindex (Dop a) (botE_strictMono ha).injective,
      gtr_reindex _ (botE_strictMono ha).injective, map_botE ha, βS, card_Lblk ha]
  rw [← e]
  exact h

theorem αS_zero {a : ℕ} (ha : a ≤ n) : αS n a 0 = (a : Module.End ℂ (SS n a)) := by
  rw [αS, gtr_zero, card_Lblk ha]

theorem βS_zero {a : ℕ} (ha : a ≤ n) : βS n a 0 = ((n - a : ℕ) : Module.End ℂ (SS n a)) := by
  rw [βS, gtr_zero, Finset.card_compl, card_Lblk ha, Fintype.card_fin]

theorem blkCas_zero {m : ℕ} (σ : Fin m → Fin n) (φ : Fn n) : blkCas σ 0 φ = φ := by
  simp [blkCas]

def presW {a : ℕ} (WS : Submodule ℂ (SS n a)) : SubE n a where
  carrier := {T | ∀ ψ ∈ WS, T ψ ∈ WS}
  mul_mem' {S T} hS hT ψ hψ := hS _ (hT ψ hψ)
  one_mem' ψ hψ := hψ
  add_mem' {S T} hS hT ψ hψ := WS.add_mem (hS ψ hψ) (hT ψ hψ)
  zero_mem' ψ _ := WS.zero_mem
  algebraMap_mem' r ψ hψ := by
    rw [Module.algebraMap_end_apply]
    exact WS.smul_of_tower_mem r hψ

def goodA {a : ℕ} (WS : Submodule ℂ (SS n a)) : SubE n a where
  carrier := {T | (∀ ψ ∈ Jvec a, T ψ ∈ Jvec a) ∧ ∀ ψ ∈ WS, T ψ ∈ WS ⊔ Jvec a}
  mul_mem' {S T} hS hT := by
    refine ⟨fun ψ hψ => hS.1 _ (hT.1 ψ hψ), fun ψ hψ => ?_⟩
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp (hT.2 ψ hψ)
    show S (T ψ) ∈ _
    rw [← e, map_add]
    exact Submodule.add_mem _ (hS.2 y hy) (Submodule.mem_sup_right (hS.1 z hz))
  one_mem' := ⟨fun ψ hψ => hψ, fun ψ hψ => Submodule.mem_sup_left hψ⟩
  add_mem' {S T} hS hT := ⟨fun ψ hψ => (Jvec a).add_mem (hS.1 ψ hψ) (hT.1 ψ hψ),
    fun ψ hψ => Submodule.add_mem _ (hS.2 ψ hψ) (hT.2 ψ hψ)⟩
  zero_mem' := ⟨fun ψ _ => (Jvec a).zero_mem, fun ψ _ => Submodule.zero_mem _⟩
  algebraMap_mem' r := by
    refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
    · rw [Module.algebraMap_end_apply]
      exact (Jvec a).smul_of_tower_mem r hψ
    · rw [Module.algebraMap_end_apply]
      exact Submodule.smul_of_tower_mem _ r (Submodule.mem_sup_left hψ)

theorem JP_mul (a : ℕ) : ∀ x ∈ JP (n := n) a, ∀ y, x * y ∈ JP a := fun _ hx y ψ => hx (y ψ)

def C0 (n a : ℕ) : SubE n a :=
  Algebra.adjoin ℚ (Set.range (αS n a) ∪ Set.range (βS n a))

theorem C0_le (a : ℕ) : C0 n a ≤ (Algebra.adjoin ℚ (blkGen n a) : SubE n a) :=
  Algebra.adjoin_le (by
    rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact αS_mem a r
    · exact βS_mem a r)

theorem C0_le_presJ (a : ℕ) : C0 n a ≤ presJ a := (C0_le a).trans (blkGen_le_presJ a)

theorem C0_leftStab (a : ℕ) {T : Module.End ℂ (SS n a)} (hT : T ∈ C0 n a) :
    T ∈ leftStab (R := Module.End ℂ (SS n a)) (JP a) := by
  rw [mem_leftStab]
  intro x hx ψ
  exact C0_le_presJ a hT _ (hx ψ)

instance C0_ring (a : ℕ) : Ring (C0 n a) :=
  @Subalgebra.toRing ℚ (Module.End ℂ (SS n a)) _ _ _ (C0 n a)

instance C0_alg (a : ℕ) : Algebra ℚ (C0 n a) :=
  @Subalgebra.algebra ℚ (Module.End ℂ (SS n a)) _ _ _ (C0 n a)

instance C0_comm (a : ℕ) : IsMulCommutative (C0 n a) :=
  Algebra.isMulCommutative_adjoin ℚ (by
    rintro x hx y hy _
    have hy' : y ∈ (Algebra.adjoin ℚ (blkGen n a) : SubE n a) := C0_le a (Algebra.subset_adjoin hy)
    rcases hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact commute_blk a (αS_commute a r) hy'
    · exact commute_blk a (βS_commute a r) hy')

instance C0_commRing (a : ℕ) : CommRing (C0 n a) :=
  @IsMulCommutative.instCommRing _ (C0_ring a) (C0_comm a)

def αC (n a r : ℕ) : C0 n a := ⟨αS n a r, Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)⟩

def βC (n a r : ℕ) : C0 n a := ⟨βS n a r, Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)⟩

theorem C0_top (a : ℕ) (y : C0 n a) :
    y ∈ Algebra.adjoin ℚ (Set.range (αC n a) ∪ Set.range (βC n a)) := by
  have h : (C0 n a).val '' (Set.range (αC n a) ∪ Set.range (βC n a)) =
      Set.range (αS n a) ∪ Set.range (βS n a) := by
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hy : (y : Module.End ℂ (SS n a)) ∈
      (Algebra.adjoin ℚ (Set.range (αC n a) ∪ Set.range (βC n a))).map (C0 n a).val := by
    rw [← Algebra.adjoin_image, h]
    exact y.2
  obtain ⟨z, hz, e⟩ := Subalgebra.mem_map.mp hy
  rwa [Subtype.ext e] at hz

theorem val_mu (a r : ℕ) :
    (C0 n a).val (mu (αC n a) (βC n a) r) = parMu (Dop a) (Lblk n a) r := by
  simp only [mu, map_sub, map_add, map_sum, map_mul]
  rfl

theorem parMu_mem_C0 (a r : ℕ) : parMu (Dop a) (Lblk n a) r ∈ C0 n a := by
  rw [← val_mu]
  exact (mu (αC n a) (βC n a) r).2

theorem fin_C0 {a : ℕ} (ha : a ≤ n) :
    ∃ G : Finset (C0 n a), ∀ x : C0 n a,
      x ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (newt n (mu (αC n a) (βC n a)))))
        (G : Set (C0 n a)) := by
  have h0a : αC n a 0 = (a : C0 n a) := Subtype.ext (by
    show αS n a 0 = (C0 n a).val (a : C0 n a)
    rw [αS_zero ha, map_natCast])
  have h0b : βC n a 0 = ((n - a : ℕ) : C0 n a) := Subtype.ext (by
    show βS n a 0 = (C0 n a).val ((n - a : ℕ) : C0 n a)
    rw [βS_zero ha, map_natCast])
  have hva : ∀ J, a < J → newt a (αC n a) J = 0 := fun J hJ => Subtype.ext (by
    show (C0 n a).val (newt a (αC n a) J) = (C0 n a).val 0
    rw [map_newt (R := C0 n a) (R' := Module.End ℂ (SS n a)) (C0 n a).val, map_zero]
    exact gelfand_α ha hJ)
  have hvb : ∀ J, n - a < J → newt (n - a) (βC n a) J = 0 := fun J hJ => Subtype.ext (by
    show (C0 n a).val (newt (n - a) (βC n a) J) = (C0 n a).val 0
    rw [map_newt (R := C0 n a) (R' := Module.End ℂ (SS n a)) (C0 n a).val, map_zero]
    exact gelfand_β ha hJ)
  obtain ⟨G, hG⟩ := fin_gen h0a h0b hva hvb
  rw [Nat.add_sub_cancel' ha] at hG
  exact ⟨G, fun x => hG x (C0_top a x)⟩

theorem newt_cas_mem {a : ℕ} (D : SubE n a)
    (hc : ∀ r, 1 ≤ r → r ≤ n → gtr (Dop a) univ r ∈ D) (j : ℕ) :
    newt n (gtr (Dop (n := n) a) univ) j ∈ D := by
  by_cases hj : j ≤ n
  · set h' : ℕ → Module.End ℂ (SS n a) := fun r => if r ≤ n then gtr (Dop a) univ r else 0
    rw [newt_eq_of_le (h' := h') n j (fun r hr => by simp [h', show r ≤ n by omega])]
    refine newt_mem (R := Module.End ℂ (SS n a)) D (fun r => ?_) n j
    simp only [h']
    split_ifs with hr
    · rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [gtr_zero]
        exact Subalgebra.natCast_mem _ _
      · exact hc r hr0 hr
    · exact Subalgebra.zero_mem _
  · have h0 := gelfand_S (n := n) a (σ := id) strictMono_id 0 (J := j) (by omega)
    have e : gtr (shiftE (fun i j => Dop (n := n) a (id i) (id j))
        ((0 : ℕ) : Module.End ℂ (SS n a))) univ = gtr (Dop a) univ := by
      congr 1
      funext i j
      simp [shiftE]
    rw [e] at h0
    rw [h0]
    exact Subalgebra.zero_mem _

theorem newt_good {a : ℕ} {WS : Submodule ℂ (SS n a)}
    (hc : ∀ r, 1 ≤ r → r ≤ n → gtr (Dop a) univ r ∈ presW WS) (j : ℕ) :
    newt n (parMu (Dop (n := n) a) (Lblk n a)) j ∈ goodA WS := by
  have hh : ∀ r, gtr (Dop (n := n) a) univ r - parMu (Dop a) (Lblk n a) r ∈ JP a :=
    fun r => mem_JPg.mp (ParJ.gtr_congr (glRel_Dop a) (parJ_Dop a) r)
  have hh' : ∀ r, parMu (Dop (n := n) a) (Lblk n a) r ∈
      leftStab (R := Module.End ℂ (SS n a)) (JP a) :=
    fun r => C0_leftStab a (parMu_mem_C0 a r)
  have hdiff := newt_congr (R := Module.End ℂ (SS n a)) (JP_mul a) hh hh' n j
  refine ⟨C0_le_presJ a (newt_mem (R := Module.End ℂ (SS n a)) (C0 n a)
    (fun r => parMu_mem_C0 a r) n j), fun ψ hψ => ?_⟩
  have e : newt n (parMu (Dop (n := n) a) (Lblk n a)) j ψ =
      newt n (gtr (Dop (n := n) a) univ) j ψ -
        (newt n (gtr (Dop (n := n) a) univ) j - newt n (parMu (Dop (n := n) a) (Lblk n a)) j) ψ := by
    rw [LinearMap.sub_apply, sub_sub_cancel]
  rw [e]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (newt_cas_mem (presW WS) hc j ψ hψ))
    (Submodule.mem_sup_right (hdiff ψ))

theorem A1_good {a : ℕ} {WS : Submodule ℂ (SS n a)}
    (hc : ∀ r, 1 ≤ r → r ≤ n → gtr (Dop a) univ r ∈ presW WS) {t : C0 n a}
    (ht : t ∈ Algebra.adjoin ℚ (Set.range (newt n (mu (αC n a) (βC n a))))) :
    (C0 n a).val t ∈ goodA WS := by
  have hle : Algebra.adjoin ℚ (Set.range (newt n (mu (αC n a) (βC n a)))) ≤
      (goodA WS).comap (C0 n a).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    show (C0 n a).val (newt n (mu (αC n a) (βC n a)) j) ∈ goodA WS
    rw [map_newt (R := C0 n a) (R' := Module.End ℂ (SS n a)) (C0 n a).val]
    simp only [val_mu]
    exact newt_good hc j
  exact hle ht

theorem C0_closure {a : ℕ} {WS : Submodule ℂ (SS n a)}
    (hc : ∀ r, 1 ≤ r → r ≤ n → gtr (Dop a) univ r ∈ presW WS) (G : Finset (C0 n a))
    (hG : ∀ x : C0 n a, x ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (newt n (mu (αC n a) (βC n a)))))
      (G : Set (C0 n a))) (y : C0 n a) :
    ∀ ψ ∈ (⨆ g : G, WS.map ((C0 n a).val (g : C0 n a))),
      (C0 n a).val y ψ ∈ (⨆ g : G, WS.map ((C0 n a).val (g : C0 n a))) ⊔ Jvec a := by
  intro ψ hψ
  refine Submodule.iSup_induction _ (motive := fun ψ => (C0 n a).val y ψ ∈
    (⨆ g : G, WS.map ((C0 n a).val (g : C0 n a))) ⊔ Jvec a) hψ ?_ ?_ ?_
  · intro g x hx
    obtain ⟨ψ0, hψ0, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hG (y * g))
    have key : (C0 n a).val (y * g) =
        ∑ h ∈ G, (C0 n a).val h * (C0 n a).val (f h : C0 n a) := by
      rw [← hf, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm, map_mul]
    have e : (C0 n a).val y ((C0 n a).val (g : C0 n a) ψ0) =
        ∑ h ∈ G, (C0 n a).val h ((C0 n a).val (f h : C0 n a) ψ0) := by
      rw [← Module.End.mul_apply, ← map_mul, key, LinearMap.sum_apply]
      rfl
    rw [e]
    refine Submodule.sum_mem _ fun h hh => ?_
    obtain ⟨w, hw, z, hz, ew⟩ := Submodule.mem_sup.mp ((A1_good hc (f h).2).2 ψ0 hψ0)
    rw [← ew, map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact Submodule.mem_iSup_of_mem (⟨h, hh⟩ : G) (Submodule.mem_map_of_mem hw)
    · exact C0_le_presJ a h.2 z hz
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x x' hx hx'
    rw [map_add]
    exact Submodule.add_mem _ hx hx'

theorem βS_eq {a : ℕ} (ha : a ≤ n) (m : ℕ) :
    gtr (shiftE (fun i j => Dop (n := n) a (botE ha i) (botE ha j))
      ((a : ℕ) : Module.End ℂ (SS n a))) univ m = βS n a m := by
  rw [← shiftE_reindex (Dop a) (botE_strictMono ha).injective,
    gtr_reindex _ (botE_strictMono ha).injective, map_botE ha, βS, card_Lblk ha]

theorem blk1_mem {a : ℕ} (ha : a ≤ n) (k : ℕ) :
    gtr (fun i j => Dop (n := n) a (Fin.castLE ha i) (Fin.castLE ha j)) univ k ∈ C0 n a := by
  rw [gtr_reindex (Dop a) (Fin.castLE_injective ha), map_castLE ha]
  exact Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)

theorem blk2_mem {a : ℕ} (ha : a ≤ n) (k : ℕ) :
    gtr (fun i j => Dop (n := n) a (botE ha i) (botE ha j)) univ k ∈ C0 n a := by
  refine unshift_mem (R := Module.End ℂ (SS n a)) (C0 n a) _ univ a k fun r => ?_
  rw [βS_eq ha]
  exact Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)

theorem blk_step {a : ℕ} {m : ℕ} (σ : Fin m → Fin n) {VS : Submodule ℂ (SS n a)}
    (hcl : ∀ y : C0 n a, ∀ ψ ∈ VS, (C0 n a).val y ψ ∈ VS ⊔ Jvec a)
    (hσ : ∀ k, gtr (fun i j => Dop (n := n) a (σ i) (σ j)) univ k ∈ C0 n a) (k : ℕ) :
    ∀ φ ∈ VS.map (SS n a).subtype, ∃ ψ ∈ VS.map (SS n a).subtype,
      ∀ g : AdelicGL n, BlkDiag a g.1 → blkCas σ k φ g = ψ g := by
  intro φ hφ
  rcases k with _ | k
  · exact ⟨φ, hφ, fun g _ => by rw [blkCas_zero]⟩
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.mp hφ
  obtain ⟨v, hv, z, hz, e⟩ := Submodule.mem_sup.mp (hcl ⟨_, hσ (k + 1)⟩ ψ hψ)
  refine ⟨(SS n a).subtype v, Submodule.mem_map_of_mem hv, fun g hg => ?_⟩
  have e2 : blkCas σ (k + 1) ((SS n a).subtype ψ) = ((v + z : SS n a) : Fn n) := by
    rw [e]
    exact blkCas_eq a σ k ψ
  rw [e2, Submodule.coe_add, Pi.add_apply, hz g hg, add_zero]
  rfl

theorem hc_finite {a : ℕ} (ha : a ≤ n) (W : Submodule ℂ (Fn n)) [FiniteDimensional ℂ W]
    (hW : ∀ φ ∈ W, RealSmooth φ ∧ NInv a φ)
    (hcas : ∀ k, 1 ≤ k → k ≤ n → ∀ φ ∈ W, casimir k φ ∈ W) :
    ∃ V : Submodule ℂ (Fn n), FiniteDimensional ℂ V ∧ W ≤ V ∧
      (∀ φ ∈ V, RealSmooth φ ∧ NInv a φ) ∧
      (∀ k : ℕ, ∀ φ ∈ V, ∃ ψ ∈ V, ∀ g : AdelicGL n, BlkDiag a g.1 →
        blkCas (Fin.castLE ha) k φ g = ψ g) ∧
      (∀ k : ℕ, ∀ φ ∈ V, ∃ ψ ∈ V, ∀ g : AdelicGL n, BlkDiag a g.1 →
        blkCas (botE ha) k φ g = ψ g) := by
  classical
  set WS : Submodule ℂ (SS n a) := W.comap (SS n a).subtype
  have hc : ∀ r, 1 ≤ r → r ≤ n → gtr (Dop a) univ r ∈ presW WS := by
    intro r hr1 hrn ψ hψ
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Submodule.mem_comap] at hψ ⊢
    have h1 := blkCas_eq a id k ψ
    rw [← casimir_eq_blkCas] at h1
    show (((gtr (Dop a) univ (k + 1)) ψ : SS n a) : Fn n) ∈ W
    rw [show gtr (Dop (n := n) a) univ (k + 1) = gtr (fun i j => Dop a (id i) (id j)) univ (k + 1)
      from rfl, ← h1]
    exact hcas (k + 1) hr1 hrn _ hψ
  obtain ⟨G0, hG0⟩ := fin_C0 ha
  set G : Finset (C0 n a) := insert 1 G0
  have hG : ∀ x : C0 n a, x ∈ Submodule.span
      (Algebra.adjoin ℚ (Set.range (newt n (mu (αC n a) (βC n a))))) (G : Set (C0 n a)) :=
    fun x => Submodule.span_mono (by simp [G]) (hG0 x)
  set VS : Submodule ℂ (SS n a) := ⨆ g : G, WS.map ((C0 n a).val (g : C0 n a))
  have hWS : FiniteDimensional ℂ WS := by
    have : FiniteDimensional ℂ (WS.map (SS n a).subtype) :=
      Submodule.finiteDimensional_of_le (S₂ := W) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hx)
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective (SS n a).subtype Subtype.val_injective WS).symm
  have hcl := C0_closure hc G hG
  refine ⟨VS.map (SS n a).subtype, inferInstance, ?_, ?_, blk_step _ hcl (blk1_mem ha),
    blk_step _ hcl (blk2_mem ha)⟩
  · intro φ hφ
    refine ⟨⟨φ, hW φ hφ⟩, Submodule.mem_iSup_of_mem (⟨1, by simp [G]⟩ : G) ?_, rfl⟩
    refine ⟨⟨φ, hW φ hφ⟩, hφ, ?_⟩
    simp
  · rintro φ ⟨ψ, -, rfl⟩
    exact ψ.2

end Selberg.Automorphic.HC
