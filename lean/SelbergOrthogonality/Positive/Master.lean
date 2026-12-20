module

public import SelbergOrthogonality.Positive.SBSA
public import SelbergOrthogonality.Positive.AFP

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Selberg.Positive

def DzL (L : ℝ) (i : ℕ) (x : ℝ) : (Fin JJ → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun z => Dz L i z x
  map_add' := fun z w => Dz_add L i z w x
  map_smul' := fun c z => by simp only [Dz_smul, smul_eq_mul, RingHom.id_apply]

theorem Dz_sum_ev1 (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) (x : ℝ) :
    ∑ r, w r * Dz L i (ev1 r) x = Dz L i w x := by
  have h := map_sum (DzL L i x) (fun r => w r • ev1 r) Finset.univ
  simp only [map_smul, sum_ev1, smul_eq_mul] at h
  exact h.symm

theorem Dloc_sum_ev1 (L : ℝ) (i : ℕ) (w : Fin JJ → ℝ) (y : ℝ) :
    ∑ r, w r * Dloc L i (ev1 r) y = Dloc L i w y := by
  unfold Dloc
  by_cases h : y ∈ Ico (Xs L i) (Xs L (i + 1))
  · simp only [indicator_of_mem h]
    exact Dz_sum_ev1 L i w y
  · simp only [indicator_of_notMem h, mul_zero, Finset.sum_const_zero]

def DzAt (L : ℝ) (z : ℕ → Fin JJ → ℝ) (y : ℝ) : ℝ :=
  if L ≤ y then Dz L (idx L y) (z (idx L y)) y else 0

theorem Dloc_eq_zero {L : ℝ} (hL : 1 ≤ L) {i : ℕ} (w : Fin JJ → ℝ) {y : ℝ} (hi : i ≠ idx L y) :
    Dloc L i w y = 0 := by
  unfold Dloc
  refine indicator_of_notMem (fun h => hi ?_) _
  exact (idx_eq hL h.1 h.2).symm

theorem tsum_dv {L : ℝ} (hL : 1 ≤ L) (z : ℕ → Fin JJ → ℝ) (y : ℝ) :
    Summable (fun p : ℕ × Fin JJ => z p.1 p.2 * Dloc L p.1 (ev1 p.2) y) ∧
      ∑' p : ℕ × Fin JJ, z p.1 p.2 * Dloc L p.1 (ev1 p.2) y = DzAt L z y := by
  set s : Finset (ℕ × Fin JJ) := {idx L y} ×ˢ Finset.univ
  have hs : ∀ p ∉ s, z p.1 p.2 * Dloc L p.1 (ev1 p.2) y = 0 := by
    intro p hp
    have hne : p.1 ≠ idx L y := fun h =>
      hp (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, Finset.mem_univ _⟩)
    rw [Dloc_eq_zero hL _ hne, mul_zero]
  refine ⟨summable_of_ne_finset_zero hs, ?_⟩
  rw [tsum_eq_sum hs, Finset.sum_product, Finset.sum_singleton, Dloc_sum_ev1, DzAt]
  by_cases hy : L ≤ y
  · rw [ite_eq_left hy, Dloc, indicator_of_mem (show y ∈ Ico _ _ from idx_spec hL hy)]
  · rw [ite_eq_right hy, Dloc, indicator_of_notMem]
    intro h
    exact hy (le_trans (L_le_Xs hL _) h.1)

theorem Ev_mk {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ} {ρB : ℝ → ℝ}
    {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ} (hQ : 1 < Q)
    (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (n : ℕ) {f : ℝ → ℝ} (hf : SpOK τ f) :
    Ev P hQ hg n (Sp.mk f hf) = evFun d Q cA ρA n f := by
  rw [Ev_apply, evFun, evFun, paperE_congr d Q cA ρA (Sp.mk_ae hf)]

theorem summable_hG {z : ℕ × Fin JJ → ℝ} {R m : ℕ → ℝ} {Λ : ℕ → ℕ × Fin JJ → ℝ} {ρ : ℕ → ℝ}
    (hR : ∀ n, |R n| ≤ m n) (hm : ∀ n, 0 ≤ m n)
    (hrow : ∀ p, Summable fun n => m n * |Λ n p|) (hrowle : ∀ p, ∑' n, m n * |Λ n p| ≤ ρ p.1 / 2)
    (hz : Summable fun p => |z p| * ρ p.1) :
    Summable (fun q : ℕ × (ℕ × Fin JJ) => z q.2 * (R q.1 * Λ q.1 q.2)) := by
  set B : ℕ × (ℕ × Fin JJ) → ℝ := fun q => |z q.2| * (m q.1 * |Λ q.1 q.2|)
  have hB0 : ∀ q, 0 ≤ B q := fun q => mul_nonneg (abs_nonneg _) (mul_nonneg (hm _) (abs_nonneg _))
  have hBs : Summable B := by
    rw [← (Equiv.prodComm (ℕ × Fin JJ) ℕ).summable_iff]
    refine ((summable_prod_of_nonneg (fun q => hB0 _)).mpr ⟨fun p => ?_, ?_⟩)
    · exact (hrow p).mul_left |z p|
    · refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun n => hB0 _) (fun p => ?_)
        (hz.mul_right (1 / 2))
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, B]
      rw [tsum_mul_left]
      calc |z p| * ∑' n, m n * |Λ n p| ≤ |z p| * (ρ p.1 / 2) :=
            mul_le_mul_of_nonneg_left (hrowle p) (abs_nonneg _)
        _ = |z p| * ρ p.1 * (1 / 2) := by ring
  refine Summable.of_norm_bounded hBs fun q => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hR _) (abs_nonneg _)) (abs_nonneg _)

theorem master_id {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (V : Sp τ →L[ℝ] ℝ) {W : ℕ → ℝ → PowerSeries ℂ} {u : ℕ → Fin JJ → ℝ} {m ρ : ℕ → ℝ}
    (hfix : Tmap V (kv (JH.of_PK P) (L_gt hQ).le U hU)
        (fun n i r => Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) +
          Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n)
        (Ru W (Q ^ (7/20 : ℝ))) u = u)
    (hR : ∀ n, |Ru W (Q ^ (7/20 : ℝ)) u n| ≤ m n) (hm : ∀ n, 0 ≤ m n)
    (hrow : ∀ i r, Summable fun n => m n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n|)
    (hrowle : ∀ i r, ∑' n, m n *
        |Ev P hQ hg n (kv (JH.of_PK P) (L_gt hQ).le U hU i r) + Dloc (Q ^ (7/20 : ℝ)) i (ev1 r) n| ≤
          ρ i / 2)
    {f g : ℝ → ℝ} (hf0 : N0OK f) (hf : SpOK τ f)
    (hRf : ∀ y, 0 < y → Rop d Q f y = -f y)
    (hEt : ∀ j y, 0 < y → paperEt d Q cA ρA j f y = g y)
    (hgB : ∀ x, Q ^ (7/20 : ℝ) < x →
      Tendsto (fun T => sInt cB ρB 0 T (fun m => g (m * x))) atTop (𝓝 (f x)))
    (hUf : (U (Sp.mk f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      paperU d Q cA ρA cB ρB f)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1))
    (hzρ : Summable (fun p : ℕ × Fin JJ => |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * ρ p.1)) :
    ∑' p : ℕ × Fin JJ, zm (Q ^ (7/20 : ℝ)) p.1 g p.2 * u p.1 p.2 =
      V (Sp.mk f hf) - ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n *
        (if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then g n else 0) := by
  set L := Q ^ (7/20 : ℝ) with hLdef
  have hL1 : 1 < L := L_gt hQ
  have hKs := hasSum_kv P hQ hg hf0 hf hRf hEt hgB U hU hUf hsum
  have hG := summable_hG (z := fun p : ℕ × Fin JJ => zm L p.1 g p.2) (R := Ru W L u)
    (Λ := fun n p => Ev P hQ hg n (kv (JH.of_PK P) hL1.le U hU p.1 p.2) + Dloc L p.1 (ev1 p.2) n)
    hR hm (fun p => hrow p.1 p.2) (fun p => hrowle p.1 p.2) hzρ
  have h := amaster V (kv (JH.of_PK P) hL1.le U hU) (Ev P hQ hg) (fun n i r => Dloc L i (ev1 r) n)
    (Ru W L u) u (fun i r => zm L i g r) (Sp.mk f hf)
    (fun i r => (congrFun (congrFun hfix i) r).symm) hKs hG
    (fun n => (tsum_dv hL1.le (fun i r => zm L i g r) n).1)
  rw [h]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  rw [(tsum_dv hL1.le (fun i r => zm L i g r) n).2, Ev_mk P hQ hg n hf, evFun]
  have hD : DzAt L (fun i r => zm L i g r) n = Dfun L g n := rfl
  rw [hD]
  by_cases hn : n = 1 ∨ L ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn]
    have hn0 : (0:ℝ) < n := by
      rcases hn with h1 | h1
      · rw [h1]; norm_num
      · linarith
    rw [paperE_eq_of hL1.le hEt hn0]
    ring
  · rw [ite_eq_right hn, ite_eq_right hn, zero_add]
    have hnL : ¬ L ≤ n := fun h => hn (Or.inr h)
    rw [Dfun, ite_eq_right hnL]

end Selberg.Positive
