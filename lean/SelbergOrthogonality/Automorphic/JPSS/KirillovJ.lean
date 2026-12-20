module

public import SelbergOrthogonality.Automorphic.JPSS.Factor
public import SelbergOrthogonality.Automorphic.RS.KirillovP

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Selberg.Automorphic.JPSS

open Selberg.Automorphic.RS Selberg.Automorphic Selberg.Automorphic.Local Selberg.Automorphic.Reduce

variable {m : ℕ}

theorem blkM_lt {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin m) (Fin m) R)
    {i j : Fin (m + k)} (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
    blkM R m k A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  rcases i with ⟨i, hi'⟩
  rcases j with ⟨j, hj'⟩
  exact blkM_cc (k := k) A ⟨i, hi⟩ ⟨j, hj⟩

theorem blkM_ge {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin m) (Fin m) R)
    {i j : Fin (m + k)} (h : ¬((i : ℕ) < m ∧ (j : ℕ) < m)) :
    blkM R m k A i j = (1 : Matrix (Fin (m + k)) (Fin (m + k)) R) i j := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro h
    exact absurd ⟨by simp, by simp⟩ h
  · intro _
    rw [blkM_cn, Matrix.one_apply_ne]
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  · intro _
    rw [blkM_nc, Matrix.one_apply_ne]
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  · intro _
    rw [blkM_nn, Matrix.one_apply, Matrix.one_apply]
    simp only [Fin.ext_iff, Fin.val_natAdd]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem embM_lt {p : ℕ} [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ_[p])
    {i j : Fin (n + 1)} (hi : (i : ℕ) < n) (hj : (j : ℕ) < n) :
    embM A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  rcases i with ⟨i, hi'⟩
  rcases j with ⟨j, hj'⟩
  exact blk_cc A 0 0 1 ⟨i, hi⟩ ⟨j, hj⟩

theorem embM_ge {p : ℕ} [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ_[p])
    {i j : Fin (n + 1)} (h : ¬((i : ℕ) < n ∧ (j : ℕ) < n)) :
    embM A i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) i j := by
  revert h
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      intro _
      simp [embM]
    | cast j =>
      intro _
      rw [Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne']
      simp [embM]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      intro _
      rw [Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
      simp [embM]
    | cast j =>
      intro h
      exact absurd ⟨by simp, by simp⟩ h

theorem blk_succ {p : ℕ} [Fact p.Prime] (r : ℕ) (h : GL (Fin m) ℚ_[p]) :
    blk ℚ_[p] m (r + 1) h = emb (blk ℚ_[p] m r h) := by
  refine Units.ext ?_
  rw [coe_blk, coe_emb, coe_blk]
  ext i j
  by_cases hij : (i : ℕ) < m ∧ (j : ℕ) < m
  · rw [blkM_lt _ hij.1 hij.2, embM_lt _ (by omega) (by omega),
      blkM_lt (k := r) (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) _ hij.1 hij.2]
  · rw [blkM_ge _ hij]
    by_cases hij' : (i : ℕ) < m + r ∧ (j : ℕ) < m + r
    · rw [embM_lt _ hij'.1 hij'.2,
        blkM_ge (k := r) (i := ⟨i, hij'.1⟩) (j := ⟨j, hij'.2⟩) _ hij]
      simp only [Matrix.one_apply, Fin.ext_iff]
    · rw [embM_ge _ hij']

theorem blk_eq_embIter {p : ℕ} [Fact p.Prime] (h : GL (Fin m) ℚ_[p]) :
    ∀ r, blk ℚ_[p] m r h = embIter r h
  | 0 => by
    refine Units.ext ?_
    rw [coe_blk]
    ext i j
    exact blkM_lt _ i.2 j.2
  | r + 1 => by
    rw [blk_succ, blk_eq_embIter h r]
    rfl

theorem whit_iota_padic {r : ℕ} (φ : AdelicGL (m + (r + 1)) → ℂ) (v : Place)
    (y : GL (Fin m) ℝ) (x : GL (Fin m) FiniteAdeles) (h : GL (Fin m) ℚ_[pr v]) :
    whit φ (iota m (r + 1) (y, x * liftGL v (ofP v h))) =
      locW φ v (iota m (r + 1) (y, x)) (emb (embIter r h)) := by
  show whit φ (blk ℝ m (r + 1) y, blk FiniteAdeles m (r + 1) (x * liftGL v (ofP v h))) =
    whit φ (blk ℝ m (r + 1) y, blk FiniteAdeles m (r + 1) x * liftGL v (ofP v (emb (embIter r h))))
  rw [map_mul, blk_liftGL, blk_ofP, blk_eq_embIter h (r + 1)]
  rfl

def PLoc (v : Place) (J r : ℕ) (Φ : AdelicGL (m + (r + 1)) → ℂ) (φ' : AdelicGL m → ℂ) : Prop :=
  ∀ (g : AdelicGL (m + (r + 1))) (g' : AdelicGL m), localComponent v g.2 = 1 →
    localComponent v g'.2 = 1 → ∀ h : GL (Fin m) ℚ_[pr v],
      whit Φ (g.1, g.2 * liftGL v (ofP v (emb (embIter r h)))) *
          conj (whit φ' (g'.1, g'.2 * liftGL v (ofP v h))) =
        (NK m J).indicator (fun _ => whit Φ g * conj (whit φ' g')) h

theorem PLoc.convF {v : Place} {J r : ℕ} {Φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hΦ : WhitOK Φ) (hP : PLoc v J r Φ φ') {t : Finset (GL (Fin (m + (r + 1))) FiniteAdeles)}
    (c : GL (Fin (m + (r + 1))) FiniteAdeles → ℂ) (ht : ∀ x ∈ t, localComponent v x = 1) :
    PLoc v J r (convF t c Φ) φ' := by
  intro g g' hg hg' h
  rw [whit_convF_comm hΦ c ht, whit_convF hΦ, Finset.sum_mul]
  have key : ∀ x ∈ t, whit Φ (g.1, g.2 * x * liftGL v (ofP v (emb (embIter r h)))) *
      conj (whit φ' (g'.1, g'.2 * liftGL v (ofP v h))) =
        (NK m J).indicator (fun _ => whit Φ (g.1, g.2 * x) * conj (whit φ' g')) h := fun x hx =>
    hP (g.1, g.2 * x) g' (by rw [localComponent_mul', hg, ht x hx, one_mul]) hg' h
  by_cases hN : h ∈ NK m J
  · rw [Set.indicator_of_mem hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have e := key x hx
    rw [Set.indicator_of_mem hN] at e
    rw [mul_assoc, e]
    ring
  · rw [Set.indicator_of_notMem hN]
    refine Finset.sum_eq_zero fun x hx => ?_
    have e := key x hx
    rw [Set.indicator_of_notMem hN] at e
    rw [mul_assoc, e, mul_zero]

theorem PLoc.iota {v : Place} {J r : ℕ} {Φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hP : PLoc v J r Φ φ') (y : GL (Fin m) ℝ) {x : GL (Fin m) FiniteAdeles}
    (hx : localComponent v x = 1) (h : GL (Fin m) ℚ_[pr v]) :
    whit Φ (iota m (r + 1) (y, x * liftGL v (ofP v h))) *
        conj (whit φ' (y, x * liftGL v (ofP v h))) =
      (NK m J).indicator
        (fun _ => whit Φ (iota m (r + 1) (y, x)) * conj (whit φ' (y, x))) h := by
  have hg : localComponent v (JPSS.iota m (r + 1) (y, x)).2 = 1 := by
    show localComponent v (blk FiniteAdeles m (r + 1) x) = 1
    rw [localComponent_blk, hx, map_one]
  rw [whit_iota_padic]
  exact hP (JPSS.iota m (r + 1) (y, x)) (y, x) hg hx h

theorem jpss_padic {r : ℕ} {φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hφ : WhitOK φ) (hφ' : WhitOK φ') (v : Place) {k₀ : GL (Fin (m + (r + 1))) ℚ_[pr v]}
    (hk₀ : ∃ g : AdelicGL (m + (r + 1)), localComponent v g.2 = 1 ∧ locW φ v g k₀ ≠ 0) :
    ∃ t : Finset (GL (Fin (m + (r + 1))) FiniteAdeles),
    ∃ c : GL (Fin (m + (r + 1))) FiniteAdeles → ℂ,
      (∀ z ∈ t, ∃ k : GL (Fin (m + (r + 1))) ℚ_[pr v], z = liftGL v (ofP v k)) ∧
      ∃ M : ℕ, M ≠ 0 ∧ ∃ J : ℕ, 1 ≤ J ∧
      (∀ g : AdelicGL (m + (r + 1)), localComponent v g.2 = 1 →
        whit (convF t c φ) g = M * whit φ (g.1, g.2 * liftGL v (ofP v k₀))) ∧
      PLoc v J r (convF t c φ) φ' := by
  obtain ⟨g₀, hg₀, hne⟩ := hk₀
  obtain ⟨W, hW, J, hJ, M, hM0, hM, key⟩ :=
    vec_lower (r := r) hφ hφ' v (k₀ := k₀) fun H => hne (congrFun H ⟨g₀, hg₀⟩)
  obtain ⟨t, c, ht, hWt⟩ := vec_convF hφ v hW
  refine ⟨t, c, ht, M, hM0, J, hJ, fun g hg => ?_, fun g g' hg hg' h => ?_⟩
  · have e1 : whit (convF t c φ) g = W 1 ⟨g, hg⟩ := by
      rw [hWt]
      exact whit_vec v g
    rw [e1, hM]
    show M • vecW φ v k₀ ⟨g, hg⟩ = _
    rw [nsmul_eq_mul]
    rfl
  · have e := key h ⟨g, hg⟩ ⟨g', hg'⟩
    simp only [hWt] at e
    rw [whit_vec v g, whit_vec v g']
    exact e

theorem jpss_S {r : ℕ} {φ : AdelicGL (m + (r + 1)) → ℂ} {φ' : AdelicGL m → ℂ}
    (hφ : WhitOK φ) (hφ' : WhitOK φ') (S : Finset Place) {g₀ : AdelicGL (m + (r + 1))}
    (hg₀ : ∀ v ∈ S, localComponent v g₀.2 = 1) (hne : whit φ g₀ ≠ 0) :
    ∃ Φ, Reach (S : Set Place) φ Φ ∧ ∃ M : ℕ, M ≠ 0 ∧
      (∀ g : AdelicGL (m + (r + 1)), (∀ v ∈ S, localComponent v g.2 = 1) →
        whit Φ g = M * whit φ g) ∧
      ∀ v ∈ S, ∃ J : ℕ, 1 ≤ J ∧ PLoc v J r Φ φ' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨φ, Reach.refl, 1, one_ne_zero, fun g _ => by rw [Nat.cast_one, one_mul],
      fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert v S hvS ih =>
    obtain ⟨Φ₁, hR₁, M₁, hM₁0, hM₁, hL₁⟩ :=
      ih fun w hw => hg₀ w (Finset.mem_insert_of_mem hw)
    have hΦ₁ := hR₁.whitOK hφ
    have hv₀ := hg₀ v (Finset.mem_insert_self v S)
    have hne₁ : locW Φ₁ v g₀ 1 ≠ 0 := by
      rw [← whit_vec v g₀, hM₁ g₀ fun w hw => hg₀ w (Finset.mem_insert_of_mem hw)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hM₁0) hne
    obtain ⟨t, c, ht, M₂, hM₂0, J, hJ, hval, hP⟩ :=
      jpss_padic (r := r) hΦ₁ hφ' v (k₀ := 1) ⟨g₀, hv₀, hne₁⟩
    refine ⟨convF t c Φ₁, Reach.step v (by simp) t c
      (hR₁.mono (by intro w hw; simp [hw])) ht, M₂ * M₁, mul_ne_zero hM₂0 hM₁0,
      fun g hg => ?_, fun w hw => ?_⟩
    · rw [hval g (hg v (Finset.mem_insert_self v S)), map_one, map_one, mul_one,
        hM₁ g fun w hw => hg w (Finset.mem_insert_of_mem hw)]
      push_cast
      ring
    · rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact ⟨J, hJ, hP⟩
      · obtain ⟨J', hJ', hP'⟩ := hL₁ w hwS
        exact ⟨J', hJ', hP'.convF hΦ₁ c (liftGL_ne_one (fun e : w = v => hvS (e ▸ hwS)) ht)⟩

end Selberg.Automorphic.JPSS
