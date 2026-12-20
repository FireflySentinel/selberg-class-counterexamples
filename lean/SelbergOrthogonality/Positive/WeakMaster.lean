module

public import SelbergOrthogonality.Positive.BuSum

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology

namespace Selberg.Positive

def Kz {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ} (hL : 1 ≤ L)
    (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2) (z : ℕ → Fin JJ → ℝ) : Sp τ :=
  ∑' p : ℕ × Fin JJ, z p.1 p.2 • kv P hL U hU p.1 p.2

theorem hasSum_Kz {cB : ℕ → ℝ} {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : JH cB ρB εB βB KB τ) {L : ℝ}
    (hL : 1 < L) (hg : ∀ i, Good L i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (z : ℕ → Fin JJ → ℝ) (hsum : Summable fun p : ℕ × Fin JJ => |z p.1 p.2| * Bkv βB KB εB τ L p.1) :
    HasSum (fun p : ℕ × Fin JJ => z p.1 p.2 • kv P hL.le U hU p.1 p.2) (Kz P hL.le U hU z) := by
  refine (Summable.of_norm_bounded (hsum.mul_left 2) fun p => ?_).hasSum
  rw [norm_smul, Real.norm_eq_abs]
  calc |z p.1 p.2| * ‖kv P hL.le U hU p.1 p.2‖ ≤ |z p.1 p.2| * (2 * Bkv βB KB εB τ L p.1) :=
        mul_le_mul_of_nonneg_left (kv_norm P hL U hU (hg p.1) p.2) (abs_nonneg _)
    _ = 2 * (|z p.1 p.2| * Bkv βB KB εB τ L p.1) := by ring

theorem master_gen {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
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
    (g : ℝ → ℝ)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1))
    (hzρ : Summable (fun p : ℕ × Fin JJ => |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * ρ p.1)) :
    ∑' p : ℕ × Fin JJ, zm (Q ^ (7/20 : ℝ)) p.1 g p.2 * u p.1 p.2 =
      V (Kz (JH.of_PK P) (L_gt hQ).le U hU (fun i r => zm (Q ^ (7/20 : ℝ)) i g r)) -
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n *
          (Ev P hQ hg n (Kz (JH.of_PK P) (L_gt hQ).le U hU (fun i r => zm (Q ^ (7/20 : ℝ)) i g r)) +
            DzAt (Q ^ (7/20 : ℝ)) (fun i r => zm (Q ^ (7/20 : ℝ)) i g r) n) := by
  set L := Q ^ (7/20 : ℝ) with hLdef
  have hL1 : 1 < L := L_gt hQ
  have hKs := hasSum_Kz (JH.of_PK P) hL1 hg U hU (fun i r => zm L i g r) hsum
  have hG := summable_hG (z := fun p : ℕ × Fin JJ => zm L p.1 g p.2) (R := Ru W L u)
    (Λ := fun n p => Ev P hQ hg n (kv (JH.of_PK P) hL1.le U hU p.1 p.2) + Dloc L p.1 (ev1 p.2) n)
    hR hm (fun p => hrow p.1 p.2) (fun p => hrowle p.1 p.2) hzρ
  have h := amaster V (kv (JH.of_PK P) hL1.le U hU) (Ev P hQ hg) (fun n i r => Dloc L i (ev1 r) n)
    (Ru W L u) u (fun i r => zm L i g r) _
    (fun i r => (congrFun (congrFun hfix i) r).symm) hKs hG
    (fun n => (tsum_dv hL1.le (fun i r => zm L i g r) n).1)
  rw [h]
  congr 1
  refine tsum_congr fun n => ?_
  rw [(tsum_dv hL1.le (fun i r => zm L i g r) n).2]

theorem weak_master {d : ℕ} {cA : ℕ → ℝ} {ρA : ℝ → ℝ} {εA βA KA : ℝ} {cB : ℕ → ℝ}
    {ρB : ℝ → ℝ} {εB βB KB τ : ℝ} (P : PK d cA ρA εA βA KA cB ρB εB βB KB τ) {Q : ℝ}
    (hQ : 1 < Q) (hg : ∀ i, Good (Q ^ (7/20 : ℝ)) i) (U : Sp τ →L[ℝ] Sp τ) (hU : ‖U‖ ≤ 1/2)
    (V : Sp τ →L[ℝ] ℝ) {W : ℕ → ℝ → PowerSeries ℂ} {rad : ℕ → ℝ} {CW : ℝ}
    (Hf : LocFam W rad CW) {u : ℕ → Fin JJ → ℝ} {m ρ : ℕ → ℝ}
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
    (hrad : ∀ p : ℕ, Q ^ (7/20 : ℝ) ≤ p → |cu (Q ^ (7/20 : ℝ)) u p| ≤ rad p)
    (g : ℝ → ℝ)
    (hsum : Summable (fun p : ℕ × Fin JJ =>
      |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * Bkv βB KB εB τ (Q ^ (7/20 : ℝ)) p.1))
    (hzρ : Summable (fun p : ℕ × Fin JJ => |zm (Q ^ (7/20 : ℝ)) p.1 g p.2| * ρ p.1))
    (hzu : Summable (fun p : ℕ × Fin JJ => zm (Q ^ (7/20 : ℝ)) p.1 g p.2 * u p.1 p.2))
    (hGs : Summable (fun n : ℕ => if n.Prime ∧ Q ^ (7/20 : ℝ) ≤ n then
      cu (Q ^ (7/20 : ℝ)) u n * g n else 0))
    (hRs : Summable (fun n : ℕ => Ru W (Q ^ (7/20 : ℝ)) u n *
      (if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then g n else 0))) :
    ∑' n : ℕ, (Bu W (Q ^ (7/20 : ℝ)) u n).re * g n =
      V (Kz (JH.of_PK P) (L_gt hQ).le U hU (fun i r => zm (Q ^ (7/20 : ℝ)) i g r)) +
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n * (if n = 1 ∨ Q ^ (7/20 : ℝ) ≤ n then g n else 0) -
        ∑' n, Ru W (Q ^ (7/20 : ℝ)) u n *
          (Ev P hQ hg n (Kz (JH.of_PK P) (L_gt hQ).le U hU (fun i r => zm (Q ^ (7/20 : ℝ)) i g r)) +
            DzAt (Q ^ (7/20 : ℝ)) (fun i r => zm (Q ^ (7/20 : ℝ)) i g r) n) := by
  have hL1 : 1 < Q ^ (7/20 : ℝ) := L_gt hQ
  have hmi := master_gen P hQ hg U hU V hfix hR hm hrow hrowle g hsum hzρ
  have ht := tsum_zu_eq hL1.le u g hzu hGs
  rw [tsum_congr (Bu_re_eq Hf (by linarith) hrad g), hRs.tsum_add hGs, ← ht, hmi]
  ring

end Selberg.Positive
