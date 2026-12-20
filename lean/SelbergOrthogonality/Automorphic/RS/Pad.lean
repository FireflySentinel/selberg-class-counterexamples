module

public import SelbergOrthogonality.Automorphic.RS.Cauchy

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace Selberg.Automorphic.RS

variable {m n : ℕ}

def padv {A : Type*} [Zero A] (β : Fin m → A) : Fin n → A :=
  fun i => if h : (i : ℕ) < m then β ⟨i, h⟩ else 0

def Trail (m : ℕ) (l : Fin n → ℕ) : Prop := ∀ i : Fin n, m ≤ (i : ℕ) → l i = 0

def cut (hmn : m ≤ n) (l : Fin n → ℕ) : Fin m → ℕ := fun i => l (Fin.castLE hmn i)

theorem padv_castLE {A : Type*} [Zero A] (hmn : m ≤ n) (β : Fin m → A) (i : Fin m) :
    padv (n := n) β (Fin.castLE hmn i) = β i := by
  simp [padv, i.isLt]

theorem padv_of_le {A : Type*} [Zero A] (β : Fin m → A) {i : Fin n} (hi : m ≤ (i : ℕ)) :
    padv (n := n) β i = 0 := by
  simp [padv, not_lt.mpr hi]

theorem exists_castLE (hmn : m ≤ n) {i : Fin n} (hi : (i : ℕ) < m) :
    ∃ j : Fin m, Fin.castLE hmn j = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩

theorem sum_powersetCard_castLE {A : Type*} [AddCommMonoid A] (hmn : m ≤ n) (k : ℕ)
    (F : Finset (Fin n) → A) (hF : ∀ t, (∃ i : Fin n, i ∈ t ∧ m ≤ (i : ℕ)) → F t = 0) :
    ∑ t ∈ powersetCard k (univ : Finset (Fin n)), F t =
      ∑ t ∈ powersetCard k (univ : Finset (Fin m)), F (t.map (Fin.castLEEmb hmn)) := by
  have hsub : powersetCard k ((univ : Finset (Fin m)).map (Fin.castLEEmb hmn)) ⊆
      powersetCard k univ := powersetCard_mono (subset_univ _)
  rw [← sum_subset hsub, powersetCard_map, sum_map]
  · rfl
  · intro t ht hnot
    apply hF
    rw [mem_powersetCard] at ht hnot
    have hns : ¬ t ⊆ (univ : Finset (Fin m)).map (Fin.castLEEmb hmn) := fun h => hnot ⟨h, ht.2⟩
    obtain ⟨i, hi, hi'⟩ := not_subset.mp hns
    refine ⟨i, hi, not_lt.mp fun hlt => hi' ?_⟩
    obtain ⟨j, rfl⟩ := exists_castLE hmn hlt
    exact mem_map_of_mem _ (mem_univ j)

theorem esymm_padv {A : Type*} [CommRing A] (hmn : m ≤ n) (β : Fin m → A) (k : ℕ) :
    (univ.val.map (padv (n := n) β)).esymm k = (univ.val.map β).esymm k := by
  rw [esymm_eq, esymm_eq, sum_powersetCard_castLE hmn]
  · refine sum_congr rfl fun t _ => ?_
    rw [prod_map]
    exact prod_congr rfl fun i _ => padv_castLE hmn β i
  · rintro t ⟨i, hi, hm⟩
    exact prod_eq_zero hi (padv_of_le β hm)

theorem trail_add_ind {l : Fin n → ℕ} {t : Finset (Fin n)} :
    Trail m (l + ind t) ↔ Trail m l ∧ ∀ i ∈ t, (i : ℕ) < m := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hit => not_le.mp fun hi => ?_⟩
    · have := h i hi
      simp only [Pi.add_apply] at this
      omega
    · have := h i hi
      simp [ind, hit] at this
  · rintro ⟨h1, h2⟩ i hi
    have hit : i ∉ t := fun hit => absurd (h2 i hit) (not_lt.mpr hi)
    simp [ind, hit, h1 i hi]

theorem cut_add_ind (hmn : m ≤ n) (l : Fin n → ℕ) (t : Finset (Fin m)) :
    cut hmn (l + ind (t.map (Fin.castLEEmb hmn))) = cut hmn l + ind t := by
  funext i
  simp only [cut, Pi.add_apply, ind, mem_map, Fin.coe_castLEEmb]
  congr 1
  by_cases hi : i ∈ t
  · rw [ite_eq_left ⟨i, hi, rfl⟩, ite_eq_left hi]
  · rw [ite_eq_right, ite_eq_right hi]
    rintro ⟨j, hj, e⟩
    exact hi (Fin.castLE_injective hmn e ▸ hj)

theorem antitone_cut (hmn : m ≤ n) {l : Fin n → ℕ} (hl : Antitone l) : Antitone (cut hmn l) :=
  fun _ _ hij => hl ((Fin.strictMono_castLE hmn).le_iff_le.mpr hij)

theorem antitone_of_trail (hmn : m ≤ n) {l : Fin n → ℕ} (ht : Trail m l)
    (hc : Antitone (cut hmn l)) : Antitone l := by
  intro i j hij
  by_cases hj : (j : ℕ) < m
  · have hi : (i : ℕ) < m := lt_of_le_of_lt hij hj
    obtain ⟨i', rfl⟩ := exists_castLE hmn hi
    obtain ⟨j', rfl⟩ := exists_castLE hmn hj
    exact hc ((Fin.strictMono_castLE hmn).le_iff_le.mp hij)
  · rw [ht j (not_lt.mp hj)]
    exact Nat.zero_le _

open Classical in
theorem schur_padv {A : Type*} [CommRing A] [Algebra ℚ A] (hmn : m ≤ n) (β : Fin m → A)
    {l : Fin n → ℕ} (hl : Antitone l) :
    aeval (padv (n := n) β) (schur l) =
      if Trail m l then aeval β (schur (cut hmn l)) else 0 := by
  set f : (Fin n → ℕ) → A := fun l => if Trail m l then aeval β (schur (cut hmn l)) else 0
    with hf
  have hP : IsPieri (fun k => (univ.val.map (padv (n := n) β)).esymm k) f := by
    refine ⟨fun l hl t ht => ?_, fun l hl k hk1 hkn => ?_⟩
    · rw [hf]
      dsimp only
      split_ifs with htr
      · rw [schur_of_not_antitone fun hc => ht (antitone_of_trail hmn htr hc), map_zero]
      · rfl
    · dsimp only
      rw [esymm_padv hmn]
      by_cases hT : Trail m l
      · rw [sum_powersetCard_castLE hmn k]
        · have e1 : ∀ t ∈ powersetCard k (univ : Finset (Fin m)),
              f (l + ind (t.map (Fin.castLEEmb hmn))) = aeval β (schur (cut hmn l + ind t)) := by
            intro t _
            rw [hf]
            dsimp only
            rw [ite_eq_left (trail_add_ind.mpr ⟨hT, fun i hi => ?_⟩), cut_add_ind]
            obtain ⟨j, -, rfl⟩ := mem_map.mp hi
            simp [j.isLt]
          rw [sum_congr rfl e1, hf]
          dsimp only
          rw [ite_eq_left hT]
          by_cases hkm : k ≤ m
          · exact (schur_aeval_isPieri β).2 (cut hmn l) (antitone_cut hmn hl) k hk1 hkm
          · have he : powersetCard k (univ : Finset (Fin m)) = ∅ :=
              powersetCard_eq_empty.mpr (by simpa using not_le.mp hkm)
            rw [he, sum_empty, esymm_eq, he, sum_empty, zero_mul]
        · rintro t ⟨i, hi, hm⟩
          rw [hf]
          dsimp only
          rw [ite_eq_right fun h => absurd ((trail_add_ind.mp h).2 i hi) (not_lt.mpr hm)]
      · have e0 : ∀ t ∈ powersetCard k (univ : Finset (Fin n)), f (l + ind t) = 0 := by
          intro t _
          rw [hf]
          dsimp only
          rw [ite_eq_right fun h => hT (trail_add_ind.mp h).1]
        rw [sum_congr rfl e0, sum_const_zero, hf]
        dsimp only
        rw [ite_eq_right hT, mul_zero]
  have h := eq_schur (padv (n := n) β) hP hl
  have h0 : f 0 = 1 := by
    rw [hf]
    dsimp only
    have hT0 : Trail m (0 : Fin n → ℕ) := fun _ _ => rfl
    rw [ite_eq_left hT0]
    have : cut hmn (0 : Fin n → ℕ) = 0 := rfl
    rw [this, schur_zero, map_one]
  rw [h0, one_mul] at h
  exact h.symm

section embed

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem extend_outside (e : ι ↪ κ) {M : Type*} [Zero M] (l : ι → M) {k : κ}
    (hk : k ∉ (univ : Finset ι).map e) : Function.extend e l (0 : κ → M) k = 0 := by
  let _ := ‹DecidableEq ι›
  let _ := ‹Fintype κ›
  let _ := ‹DecidableEq κ›
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨a, rfl⟩
    exact hk (mem_map_of_mem _ (mem_univ a))

theorem sum_extend (e : ι ↪ κ) {M : Type*} [AddCommMonoid M] (l : ι → M) :
    ∑ k, Function.extend e l (0 : κ → M) k = ∑ j, l j := by
  rw [← sum_subset (subset_univ ((univ : Finset ι).map e)) fun k _ hk => extend_outside e l hk,
    sum_map]
  exact sum_congr rfl fun j _ => e.injective.extend_apply l 0 j

theorem prod_pow_extend {R : Type*} [CommMonoid R] (e : ι ↪ κ) (w : κ → R) (l : ι → ℕ) :
    ∏ k, w k ^ Function.extend e l (0 : κ → ℕ) k = ∏ j, w (e j) ^ l j := by
  rw [← prod_subset (subset_univ ((univ : Finset ι).map e)) fun k _ hk => by
      rw [extend_outside e l hk, pow_zero], prod_map]
  exact prod_congr rfl fun j _ => by rw [e.injective.extend_apply l 0 j]

theorem hsum_embedding {R : Type*} [CommRing R] (e : ι ↪ κ) (w : κ → R)
    (hw : ∀ k, k ∉ (univ : Finset ι).map e → w k = 0) (D : ℕ) :
    hsum w D = hsum (w ∘ e) D := by
  unfold hsum
  symm
  refine sum_bij_ne_zero (fun l _ _ => Function.extend e l (0 : κ → ℕ)) (fun l hl _ => ?_)
    (fun l₁ _ _ l₂ _ _ h => ?_) (fun l hl hne => ?_) (fun l _ _ => ?_)
  · rw [mem_piAntidiag] at hl ⊢
    exact ⟨by rw [sum_extend]; exact hl.1, fun _ _ => mem_univ _⟩
  · funext j
    have := congrFun h (e j)
    rwa [e.injective.extend_apply, e.injective.extend_apply] at this
  · have hz : ∀ k, k ∉ (univ : Finset ι).map e → l k = 0 := by
      intro k hk
      by_contra hl0
      exact hne (prod_eq_zero (mem_univ k) (by rw [hw k hk, zero_pow hl0]))
    have hl' : Function.extend e (l ∘ e) (0 : κ → ℕ) = l := by
      funext k
      by_cases hk : k ∈ (univ : Finset ι).map e
      · obtain ⟨j, -, rfl⟩ := mem_map.mp hk
        exact e.injective.extend_apply _ (0 : κ → ℕ) j
      · rw [extend_outside e _ hk, hz k hk]
    refine ⟨l ∘ e, ?_, ?_, hl'⟩
    · rw [mem_piAntidiag] at hl ⊢
      refine ⟨?_, fun _ _ => mem_univ _⟩
      have hs : ∑ k, l k = ∑ j, (l ∘ e) j := by
        conv_lhs => rw [← hl']
        exact sum_extend e (l ∘ e)
      rw [← hl.1, hs]
    · rw [← hl', prod_pow_extend] at hne
      exact hne
  · rw [prod_pow_extend]
    rfl

end embed

theorem trail_padv (μ : Fin m → ℕ) : Trail m (padv (n := n) μ) := fun _ hi => padv_of_le μ hi

theorem cut_padv (hmn : m ≤ n) (μ : Fin m → ℕ) : cut hmn (padv (n := n) μ) = μ := by
  funext i
  exact padv_castLE hmn μ i

theorem padv_cut (hmn : m ≤ n) {l : Fin n → ℕ} (hl : Trail m l) : padv (cut hmn l) = l := by
  funext i
  by_cases hi : (i : ℕ) < m
  · obtain ⟨j, rfl⟩ := exists_castLE hmn hi
    exact padv_castLE hmn _ j
  · rw [padv_of_le _ (not_lt.mp hi), hl i (not_lt.mp hi)]

theorem antitone_padv (hmn : m ≤ n) {μ : Fin m → ℕ} (hμ : Antitone μ) :
    Antitone (padv (n := n) μ) :=
  antitone_of_trail hmn (trail_padv μ) (by rw [cut_padv]; exact hμ)

theorem sum_padv (hmn : m ≤ n) (μ : Fin m → ℕ) : ∑ i, padv (n := n) μ i = ∑ j, μ j := by
  rw [← sum_subset (subset_univ ((univ : Finset (Fin m)).map (Fin.castLEEmb hmn))), sum_map]
  · exact sum_congr rfl fun j _ => padv_castLE hmn μ j
  · intro i _ hi
    refine padv_of_le μ (not_lt.mp fun hlt => hi ?_)
    obtain ⟨j, rfl⟩ := exists_castLE hmn hlt
    exact mem_map_of_mem _ (mem_univ j)

theorem cauchy_pad {A : Type*} [CommRing A] [Algebra ℚ A] (hmn : m ≤ n) (α : Fin n → A)
    (β : Fin m → A) (D : ℕ) :
    ∑ μ ∈ (piAntidiag (univ : Finset (Fin m)) D).filter Antitone,
      aeval α (schur (padv (n := n) μ)) * aeval β (schur μ) =
      hsum (fun q : Fin n × Fin m => α q.1 * β q.2) D := by
  classical
  have h := cauchy_identity α (padv (n := n) β) D
  rw [hsum_embedding ((Function.Embedding.refl (Fin n)).prodMap (Fin.castLEEmb hmn)) _
    (fun q hq => ?_)] at h
  · have hw : ((fun q : Fin n × Fin n => α q.1 * padv (n := n) β q.2) ∘
        ((Function.Embedding.refl (Fin n)).prodMap (Fin.castLEEmb hmn))) =
        fun q : Fin n × Fin m => α q.1 * β q.2 := by
      funext q
      simp [padv_castLE]
    rw [hw] at h
    rw [← h]
    refine sum_bij_ne_zero (fun μ _ _ => padv (n := n) μ) (fun μ hμ _ => ?_)
      (fun μ₁ _ _ μ₂ _ _ e => ?_) (fun l hl hne => ?_) (fun μ hμ _ => ?_)
    · rw [mem_filter, mem_piAntidiag] at hμ ⊢
      exact ⟨⟨by rw [sum_padv hmn]; exact hμ.1.1, fun _ _ => mem_univ _⟩, antitone_padv hmn hμ.2⟩
    · rw [← cut_padv hmn μ₁, e, cut_padv]
    · obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
      rw [schur_padv hmn β hl2] at hne
      have hT : Trail m l := by
        by_contra hT
        exact hne (by rw [ite_eq_right hT, mul_zero])
      refine ⟨cut hmn l, ?_, ?_, padv_cut hmn hT⟩
      · rw [mem_piAntidiag] at hl1
        rw [mem_filter, mem_piAntidiag]
        refine ⟨⟨?_, fun _ _ => mem_univ _⟩, antitone_cut hmn hl2⟩
        rw [← sum_padv hmn, padv_cut hmn hT]
        exact hl1.1
      · rw [padv_cut hmn hT]
        rw [ite_eq_left hT] at hne
        exact hne
    · rw [mem_filter] at hμ
      rw [schur_padv hmn β (antitone_padv hmn hμ.2), ite_eq_left (trail_padv μ), cut_padv]
  · simp only [Function.Embedding.prodMap, Function.Embedding.refl, mem_map, mem_univ, true_and,
      Function.Embedding.coeFn_mk, Prod.exists, not_exists] at hq
    have hq2 : m ≤ (q.2 : ℕ) := by
      refine not_lt.mp fun hlt => ?_
      obtain ⟨j, hj⟩ := exists_castLE hmn hlt
      exact hq q.1 j (Prod.ext rfl (by simpa using hj))
    rw [padv_of_le β hq2, mul_zero]

end Selberg.Automorphic.RS
