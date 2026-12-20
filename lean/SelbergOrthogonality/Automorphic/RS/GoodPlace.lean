module

public import SelbergOrthogonality.Automorphic.RS.GoodLocal
public import SelbergOrthogonality.Automorphic.RS.TwistNorm
public import SelbergOrthogonality.Automorphic.RS.EisUnfold

@[expose] public section

noncomputable section

open Finset Matrix MvPolynomial IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp Selberg.Automorphic.Measure
  Selberg.Automorphic.JPSS
open Selberg.Automorphic.Eisenstein (FinSB finPart ratToAf IsIntVec)

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem liftGL_locG_mem_Kv {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) (v : Place) :
    liftGL v (locG v k) ∈ localMaximalCompact v := by
  rw [← ofP_toP v (locG v k)]
  exact liftGL_mem_Kv v (mem_Kf_iff_local.mp hk v)

theorem whit_good {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} {β : Fin n → ℂ}
    (hE : ExactAt φ (pr v) β) (y : GL (Fin n) ℝ) {h k : GL (Fin n) FiniteAdeles}
    (hh : localComponent v h = 1) (hk : k ∈ Kf n) :
    (∀ l : Fin n → ℕ, Antitone l → whit φ (y, h * adD {v} (fun _ => natZ l) * k) =
      ((√(pr v : ℝ) : ℝ) : ℂ) ^ (-cw l) * aeval β (schur l) * whit φ (y, h * k)) ∧
    ∀ t, ¬ Antitone t → whit φ (y, h * adD {v} (fun _ => t) * k) = 0 := by
  obtain ⟨k', hkk', hk'v, -⟩ := peel v k
  have hK : KInv v φ := (hE v (asIdeal_eq_span_pr v)).1
  have hκ := liftGL_locG_mem_Kv hk v
  have hg : localComponent v (h * k') = 1 := by
    rw [localComponent_mul', hh, hk'v, one_mul]
  have e : ∀ μ : Fin n → ℤ, whit φ (y, h * adD {v} (fun _ => μ) * k) =
      whit φ (y, h * k' * adD {v} fun _ => μ) := by
    intro μ
    have hc : adD {v} (fun _ => μ) * k' = k' * adD {v} (fun _ => μ) := by
      rw [adD_single]
      exact (liftGL_comm hk'v _).symm
    rw [hkk', ← mul_assoc]
    rw [show whit φ (y, h * adD {v} (fun _ => μ) * k' * liftGL v (locG v k)) =
      whit φ (y, h * adD {v} (fun _ => μ) * k') from
        whit_Kv v hK (y, h * adD {v} (fun _ => μ) * k') _ hκ]
    rw [mul_assoc h, hc, ← mul_assoc]
  have e0 : whit φ (y, h * k) = whit φ (y, h * k') := by
    rw [hkk', ← mul_assoc]
    exact whit_Kv v hK (y, h * k') _ hκ
  obtain ⟨h1, h2⟩ := whit_single hφ hE y hg
  have h10 : adD {v} (fun _ => (0 : Fin n → ℤ)) = 1 := by
    rw [adD_single, pD_zero, map_one, map_one]
  refine ⟨fun l hl => ?_, fun t ht => ?_⟩
  · rw [e, h1 l hl, e0, h10, mul_one]
  · rw [e, h2 t ht]

def GoodPhi (Φf : FinSB n) (v : Place) : Prop :=
  (∀ x y : Fin n → FiniteAdeles, (∀ w, w ≠ v → ∀ i, x i w = y i w) →
    (∀ i, x i v ∈ v.adicCompletionIntegers ℚ) → (∀ i, y i v ∈ v.adicCompletionIntegers ℚ) →
      Φf.Φ x = Φf.Φ y) ∧
  ∀ x : Fin n → FiniteAdeles, (∃ i, x i v ∉ v.adicCompletionIntegers ℚ) → Φf.Φ x = 0

theorem vecMul_apply_place (x : Fin n → FiniteAdeles) (M : Matrix (Fin n) (Fin n) FiniteAdeles)
    (i : Fin n) (w : Place) :
    (vecMul x M) i w = vecMul (fun j => x j w) (loc w M) i := by
  change evalAt w (vecMul x M i) = _
  simp only [vecMul, dotProduct, map_sum, map_mul, loc_apply, evalAt_apply]

theorem vecMul_mem_integers {v : Place} {x : Fin n → Loc v} {K : Matrix (Fin n) (Fin n) (Loc v)}
    (hx : ∀ j, x j ∈ v.adicCompletionIntegers ℚ) (hK : ∀ i j, K i j ∈ v.adicCompletionIntegers ℚ)
    (i : Fin n) : vecMul x K i ∈ v.adicCompletionIntegers ℚ :=
  Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hx j) (hK j i)

theorem loc_adD_single (v : Place) (μ : Fin n → ℤ) :
    loc v ((adD {v} (fun _ => μ) : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) =
      diagonal fun i => (eL v).symm ((pr v : ℚ_[pr v]) ^ μ i) := by
  rw [← localComponent_eq_loc, ← val_locG, ← ofP_toP v (locG v _),
    toP_locG_adD _ _ (mem_singleton_self v)]
  change (pD (p := pr v) μ : Matrix (Fin n) (Fin n) ℚ_[pr v]).map (eL v).symm = _
  rw [coe_pD, diagonal_map (map_zero _)]

theorem finPart_good {Φf : FinSB n} {v : Place} (hΦ : GoodPhi Φf v) (hn : 0 < n)
    {h k : GL (Fin n) FiniteAdeles} (hh : localComponent v h = 1) (hk : k ∈ Kf n)
    (μ : Fin n → ℤ) :
    (0 ≤ μ ⟨n - 1, by omega⟩ → finPart Φf (h * adD {v} (fun _ => μ) * k) (eLast n) =
      finPart Φf (h * k) (eLast n)) ∧
    (μ ⟨n - 1, by omega⟩ < 0 → finPart Φf (h * adD {v} (fun _ => μ) * k) (eLast n) = 0) := by
  set last : Fin n := ⟨n - 1, by omega⟩ with hlast
  set x := vecMul (ratToAf (eLast n))
    ((h * adD {v} (fun _ => μ) * k : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)
  set y := vecMul (ratToAf (eLast n))
    ((h * k : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)
  have hoff : ∀ w, w ≠ v → ∀ i, x i w = y i w := by
    intro w hw i
    simp only [x, y]
    rw [vecMul_apply_place, vecMul_apply_place, Units.val_mul, Units.val_mul, Units.val_mul,
      loc_mul, loc_mul, loc_mul, ← localComponent_eq_loc w (adD {v} _),
      localComponent_adD_of_notMem _ _ (by simpa using hw), mul_one]
  set e : Fin n → Loc v := fun j => (ratToAf (eLast n) j) v with he
  set K := loc v ((k : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) with hK
  set K' := loc v ((k⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)
  set a : Loc v := (eL v).symm ((pr v : ℚ_[pr v]) ^ μ last) with ha
  have hkm := mem_Kf_iff.mp hk
  have hKi : ∀ i j, K i j ∈ v.adicCompletionIntegers ℚ := fun i j => (hkm i j).1 v
  have hK'i : ∀ i j, K' i j ∈ v.adicCompletionIntegers ℚ := fun i j => (hkm i j).2 v
  have hKK : K * K' = 1 := by
    rw [hK, ← loc_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, loc_one]
  have hev : ∀ j, e j = if j = last then 1 else 0 := by
    intro j
    simp only [he, ratToAf, eLast, Selberg.Automorphic.Reduce.finiteAdeles_algebraMap_apply]
    by_cases hj : j = last
    · subst hj
      simp [hlast]
      omega
    · have : ¬ ((j : ℕ) + 1 = n) := fun h' => hj (Fin.ext (by simp [hlast]; omega))
      simp [this, hj]
  have he_int : ∀ j, e j ∈ v.adicCompletionIntegers ℚ := fun j => by
    rw [hev j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hyv : ∀ i, y i v = vecMul e K i := by
    intro i
    simp only [y]
    rw [vecMul_apply_place, Units.val_mul, loc_mul, ← localComponent_eq_loc v h, hh, one_mul]
  have hxv : ∀ i, x i v = a * vecMul e K i := by
    intro i
    simp only [x]
    rw [vecMul_apply_place, Units.val_mul, Units.val_mul, loc_mul, loc_mul,
      ← localComponent_eq_loc v h, hh, one_mul, loc_adD_single, ← vecMul_vecMul,
      show (fun j => (ratToAf (eLast n) j) v) ᵥ* (diagonal fun i => (eL v).symm ((pr v : ℚ_[pr v]) ^ μ i)) =
        fun j => e j * (eL v).symm ((pr v : ℚ_[pr v]) ^ μ j) from funext (vecMul_diagonal _ _)]
    have e1 : (fun j => e j * (eL v).symm ((pr v : ℚ_[pr v]) ^ μ j)) = a • e := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul, hev j]
      split_ifs with hj
      · simp only [hj, one_mul, mul_one, ha]
      · rw [zero_mul, mul_zero]
    rw [e1, smul_vecMul, Pi.smul_apply, smul_eq_mul]
  have hy_int : ∀ i, y i v ∈ v.adicCompletionIntegers ℚ := fun i => by
    rw [hyv i]
    exact vecMul_mem_integers he_int hKi i
  have hnorm : ‖eL v a‖ = (pr v : ℝ) ^ (-μ last) := by
    rw [ha, RingEquiv.apply_symm_apply, Padic.norm_p_zpow]
  refine ⟨fun hμ => hΦ.1 x y hoff (fun i => ?_) hy_int, fun hμ => hΦ.2 x ?_⟩
  · rw [hxv i]
    refine Subring.mul_mem _ ((mem_integers_iff v a).mpr ?_) (vecMul_mem_integers he_int hKi i)
    rw [hnorm]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : (pr v).Prime).one_le)
      (by omega)
  · by_contra hall
    push Not at hall
    have h1 : vecMul (fun i => x i v) K' last ∈ v.adicCompletionIntegers ℚ :=
      vecMul_mem_integers hall hK'i last
    have h2 : vecMul (fun i => x i v) K' = a • e := by
      have : (fun i => x i v) = a • vecMul e K := funext fun i => by
        rw [hxv i, Pi.smul_apply, smul_eq_mul]
      rw [this, smul_vecMul, vecMul_vecMul, hKK, vecMul_one]
    rw [h2, Pi.smul_apply, hev last, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
    have h1' := (mem_integers_iff v a).mp h1
    rw [hnorm] at h1'
    have hp : (1 : ℝ) < (pr v : ℝ) := by exact_mod_cast (Fact.out : (pr v).Prime).one_lt
    exact absurd h1' (not_le.mpr (one_lt_zpow₀ hp (by omega)))

end Selberg.Automorphic.RS
