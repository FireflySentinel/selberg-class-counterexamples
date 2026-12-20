module

public import SelbergOrthogonality.RadialEuler.JointFixed.Inner.Prime

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped Classical

namespace Selberg.RadialEuler

open Selberg.Radial Selberg.Interpolation

def TB {d Q : ℝ} {k : ℕ} {ι : Type*} (σ : Scheme d Q k ι) (ξ A : ℝ) : Prop :=
  ∀ {g : ℝ → ℝ} {e : ℕ → ℝ} {G E : ℝ}, 0 ≤ G → 0 ≤ E → Measurable g →
    (∀ s, 0 < s → |g s| ≤ gam d Q G ξ s) → (∀ n : ℕ, |e n| ≤ E * (n : ℝ) ^ ξ) →
    (∀ n : ℕ, (n : ℝ) ≤ pstar Q → e n = 0) →
    ∃ N : ι → ℝ → ℝ, σ.Dom ξ N (gam d Q G ξ) g e ∧
      ∀ t : ℝ, (1 + |t|) ^ ξ * |σ.T g e t| ≤
        A * (Q ^ (-(1 / 10 : ℝ)) * G + Q ^ (1 - 1 / 10 : ℝ) * E)

section Op

variable {d Q ξ A : ℝ} {k : ℕ} {ι : Type*} {σ : Scheme d Q k ι}

theorem T_pw (hQ : 0 < Q) (h : ℝ → ℝ) (e : ℕ → ℝ) :
    σ.T h e = σ.T ((Ici (0 : ℝ)).piecewise h 0) e :=
  σ.T_congr hQ (fun _ hs => (Set.piecewise_eq_of_mem _ _ _ (mem_Ici.2 hs.le)).symm) e

theorem T_wb (hd : 0 < d) (hQ : 0 < Q) (hT : TB σ ξ A) (hξ : 0 ≤ ξ) {h : ℝ → ℝ} {M : ℝ}
    (hh : WBound ξ M h) :
    WBound ξ (A * Q ^ (-(1 / 10 : ℝ)) * M) (σ.T h 0) ∧ Continuous (σ.T h 0) ∧
      ∃ N, σ.Dom ξ N (gam d Q M ξ) ((Ici (0 : ℝ)).piecewise h 0) 0 := by
  have hM := hh.nonneg
  have heq : ∀ s, 0 ≤ s → (Ici (0 : ℝ)).piecewise h 0 s = h s := fun s hs =>
    Set.piecewise_eq_of_mem _ _ _ (mem_Ici.2 hs)
  obtain ⟨N, hN, hb⟩ := hT (g := (Ici (0 : ℝ)).piecewise h 0) (e := 0) (G := M) (E := 0) hM
    le_rfl (hh.1.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici)
    (fun s hs => by
      rw [heq s hs.le]
      exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ hs.le)).trans
        ((hh.2 s hs.le).trans (gam_ge hQ hM hξ hs.le)))
    (fun n => by simp) (fun n _ => rfl)
  have hc : Continuous (σ.T h 0) := by
    rw [T_pw hQ]
    exact Scheme.T_continuous hd hQ hN
  refine ⟨⟨hc.continuousOn, fun t ht => ?_⟩, hc, N, hN⟩
  have := hb t
  rw [← T_pw hQ, abs_of_nonneg ht, mul_zero, add_zero, ← mul_assoc] at this
  exact this

theorem T_addW (hd : 0 < d) (hQ : 0 < Q) (hT : TB σ ξ A) (hξ : 0 ≤ ξ) :
    ∀ (f g : ℝ → ℝ) (M N : ℝ), WBound ξ M f → WBound ξ N g →
      EqOn (σ.T (f + g) 0) (σ.T f 0 + σ.T g 0) (Ici 0) := by
  intro f g M N hf hg t _
  obtain ⟨-, -, Nf, hNf⟩ := T_wb hd hQ hT hξ hf
  obtain ⟨-, -, Ng, hNg⟩ := T_wb hd hQ hT hξ hg
  have h1 := σ.T_add hd hQ hNf hNg t
  rw [add_zero] at h1
  have e1 : (Ici (0 : ℝ)).piecewise f 0 + (Ici (0 : ℝ)).piecewise g 0 =
      (Ici (0 : ℝ)).piecewise (f + g) 0 := by
    funext s
    by_cases hs : s ∈ Ici (0 : ℝ)
    · simp only [Pi.add_apply, Set.piecewise_eq_of_mem _ _ _ hs]
    · simp only [Pi.add_apply, Set.piecewise_eq_of_notMem _ _ _ hs, Pi.zero_apply, add_zero]
  rw [e1, ← T_pw hQ, ← T_pw hQ, ← T_pw hQ] at h1
  exact h1

theorem T_smulW : ∀ (a : ℝ) (f : ℝ → ℝ) (M : ℝ), WBound ξ M f →
    EqOn (σ.T (a • f) 0) (a • σ.T f 0) (Ici 0) := by
  intro a f M _ t _
  show σ.T (a • f) 0 t = a * σ.T f 0 t
  rw [← σ.T_smul a f 0 t, smul_zero]

theorem T_zero (t : ℝ) : σ.T 0 0 t = 0 := by
  have := σ.T_smul 0 0 0 t
  simpa using this

theorem solve_W (hd : 0 < d) (hQ : 0 < Q) (hT : TB σ ξ A) (hξ : 0 ≤ ξ)
    (hc0 : 0 ≤ A * Q ^ (-(1 / 10 : ℝ))) (hc1 : A * Q ^ (-(1 / 10 : ℝ)) < 1) {φ : ℝ → ℝ} {Φ : ℝ}
    (hφ : WBound ξ Φ φ) :
    ∃ f₀, WBound ξ (Φ / (1 - A * Q ^ (-(1 / 10 : ℝ)))) f₀ ∧
      EqOn f₀ (fun t => φ t - σ.T f₀ 0 t) (Ici 0) :=
  weighted_solve hξ hc0 hc1 (fun h => σ.T h 0) (T_addW hd hQ hT hξ) T_smulW
    (fun _ _ hf => (T_wb hd hQ hT hξ hf).1) hφ

end Op

theorem G_facts (U : Setup) {ξ Q B : ℝ} (hQ : 0 < Q) (hgc : ContinuousOn U.gt (Ici 0))
    (hB : ∀ r, 0 ≤ r → |U.gt r| ≤ B) {x : ℕ ⊕ ℤ → ℝ} (hx : U.InputOK ξ Q x) (hξ : 0 ≤ ξ) :
    Measurable (U.G Q x) ∧ (∀ r, 0 ≤ r → U.G Q x r = sR U.b Q * (U.gt r + U.hp x r)) ∧
      ∀ r, 0 ≤ r → |U.G Q x r| ≤ sR U.b Q * (B + 1) := by
  have hS : 0 ≤ sR U.b Q := rpow_nonneg hQ.le _
  have hh := hx.2.2.2.2.2
  have heq : ∀ r, 0 ≤ r → U.G Q x r = sR U.b Q * (U.gt r + U.hp x r) := fun r hr => ite_eq_left hr
  have e : U.G Q x = (Ici (0 : ℝ)).piecewise (fun r => sR U.b Q * (U.gt r + U.hp x r)) 0 := by
    funext r
    by_cases hr : 0 ≤ r
    · rw [Set.piecewise_eq_of_mem _ _ _ (mem_Ici.2 hr)]
      exact heq r hr
    · rw [Set.piecewise_eq_of_notMem _ _ _ (fun h => hr (mem_Ici.1 h))]
      exact ite_eq_right hr
  refine ⟨?_, heq, fun r hr => ?_⟩
  · rw [e]
    exact (continuousOn_const.mul (hgc.add hh.1)).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Ici
  · rw [heq r hr, abs_mul, abs_of_nonneg hS]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hB r hr) ?_)) hS
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ hr)).trans (hh.2 r hr)

theorem sol_core (U : Setup) (hd : 3 < U.d) {ξ Q A B J₀ E : ℝ} {ι : Type*}
    (σ : Scheme U.d Q U.gp.D.k ι) (hξ : 0 < ξ) (hQ : 0 < Q) (hA : 0 ≤ A) (hT : TB σ ξ A)
    (hc : A * Q ^ (-(1 / 10 : ℝ)) ≤ 1 / 2) (hgc : ContinuousOn U.gt (Ici 0))
    (hB : ∀ r, 0 ≤ r → |U.gt r| ≤ B)
    (hJ : ∀ t, 0 ≤ t → (1 + t) ^ ξ * |jker U.d (rad U.d Q 1 * t)| ≤ J₀) (hE : 0 ≤ E)
    (hsize : 2 * (J₀ + A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * (B + 1)) +
      Q ^ (1 - 1 / 10 : ℝ) * E)) ≤ sR U.b Q)
    {x : ℕ ⊕ ℤ → ℝ} (hx : U.InputOK ξ Q x)
    (hCE : ∀ n : ℕ, |cMeas (xb x) n| ≤ E * (n : ℝ) ^ ξ)
    (hC0 : ∀ n : ℕ, (n : ℝ) ≤ pstar Q → cMeas (xb x) n = 0) :
    Continuous (U.f ξ σ x) ∧ (∀ t, 0 ≤ t → (1 + t) ^ ξ * |U.f ξ σ x t| ≤ sR U.b Q) ∧
      (∀ t, U.f ξ σ x t = phiJ σ (U.G Q x) (cMeas (xb x)) t - σ.T (U.f ξ σ x) 0 t) ∧
      ∃ N, σ.Dom ξ N (gam U.d Q (sR U.b Q * (B + 1)) ξ) (fun s => -U.G Q x s)
        (cMeas (xb x)) := by
  have hd0 : 0 < U.d := by linarith
  have hS : 0 ≤ sR U.b Q := rpow_nonneg hQ.le _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  have hSB : 0 ≤ sR U.b Q * (B + 1) := mul_nonneg hS (by linarith)
  obtain ⟨hGm, -, hGb⟩ := G_facts U hQ hgc hB hx hξ.le
  obtain ⟨N₀, hN₀, hT₀⟩ := hT (g := fun s => -U.G Q x s) (e := cMeas (xb x))
    (G := sR U.b Q * (B + 1)) (E := E) hSB hE hGm.neg
    (fun s hs => by
      show |-U.G Q x s| ≤ _
      rw [abs_neg]
      exact (hGb s hs.le).trans (gam_ge hQ hSB hξ.le hs.le)) hCE hC0
  have hφc : Continuous fun t => phiJ σ (U.G Q x) (cMeas (xb x)) t :=
    ((jker_continuous hd0).comp (continuous_const.mul continuous_id)).add
      (Scheme.T_continuous hd0 hQ hN₀)
  have hφ : WBound ξ (J₀ + A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * (B + 1)) +
      Q ^ (1 - 1 / 10 : ℝ) * E)) (fun t => phiJ σ (U.G Q x) (cMeas (xb x)) t) := by
    refine ⟨hφc.continuousOn, fun t ht => ?_⟩
    have h1 := hJ t ht
    have h2 := hT₀ t
    rw [abs_of_nonneg ht] at h2
    have hw : 0 ≤ (1 + t) ^ ξ := rpow_nonneg (by linarith) _
    show (1 + t) ^ ξ * |jker U.d (rad U.d Q 1 * t) +
      σ.T (fun s => -U.G Q x s) (cMeas (xb x)) t| ≤ _
    calc (1 + t) ^ ξ * |jker U.d (rad U.d Q 1 * t) + σ.T (fun s => -U.G Q x s) (cMeas (xb x)) t|
        ≤ (1 + t) ^ ξ * |jker U.d (rad U.d Q 1 * t)| +
          (1 + t) ^ ξ * |σ.T (fun s => -U.G Q x s) (cMeas (xb x)) t| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ ≤ _ := add_le_add h1 h2
  have hc0 : 0 ≤ A * Q ^ (-(1 / 10 : ℝ)) := mul_nonneg hA (rpow_nonneg hQ.le _)
  have hc1 : A * Q ^ (-(1 / 10 : ℝ)) < 1 := by linarith
  obtain ⟨f₀, hf₀, hf₀e⟩ := solve_W hd0 hQ hT hξ.le hc0 hc1 hφ
  have hex : ∃ f₀, SolvesJ σ ξ (U.G Q x) (cMeas (xb x)) f₀ := ⟨f₀, _, hf₀, hf₀e⟩
  have hfdef : U.f ξ σ x = fun t => phiJ σ (U.G Q x) (cMeas (xb x)) t - σ.T hex.choose 0 t := by
    unfold Setup.f solJ
    rw [dite_eq_left hex]
  obtain ⟨M', hM', hsol'⟩ := hex.choose_spec
  have hff : ∀ t, 0 ≤ t → U.f ξ σ x t = hex.choose t := fun t ht => by
    rw [hfdef]
    exact (hsol' ht).symm
  have hTf : σ.T (U.f ξ σ x) 0 = σ.T hex.choose 0 := σ.T_congr hQ (fun s hs => hff s hs.le) 0
  have hcont : Continuous (U.f ξ σ x) := by
    rw [hfdef]
    exact hφc.sub (T_wb hd0 hQ hT hξ.le hM').2.1
  have hz : WBound ξ 0 (0 : ℝ → ℝ) := ⟨continuousOn_const, fun t _ => by simp⟩
  have hz' : EqOn (0 : ℝ → ℝ) ((0 : ℝ → ℝ) - σ.T 0 0) (Ici 0) := fun t _ => by
    simp [T_zero]
  have hl := weighted_solve_lipschitz (φ := fun t => phiJ σ (U.G Q x) (cMeas (xb x)) t)
    (φ' := 0) (f := hex.choose) (f' := 0)
    (δ := J₀ + A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * (B + 1)) + Q ^ (1 - 1 / 10 : ℝ) * E)) hc1 (fun h => σ.T h 0) (T_addW hd0 hQ hT hξ.le)
    (fun _ _ hf => (T_wb hd0 hQ hT hξ.le hf).1) hM' hz hsol' hz'
    (fun t ht => by simpa using hφ.2 t ht)
  have hS2 : (J₀ + A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * (B + 1)) +
      Q ^ (1 - 1 / 10 : ℝ) * E)) / (1 - A * Q ^ (-(1 / 10 : ℝ))) ≤ sR U.b Q := by
    have hΦ := hφ.nonneg
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨hcont, fun t ht => ?_, fun t => ?_, N₀, hN₀⟩
  · rw [hff t ht]
    have := hl t ht
    simp only [Pi.zero_apply, sub_zero] at this
    exact this.trans hS2
  · rw [hTf]
    exact congrFun hfdef t

theorem inner_at (U : Setup) (hd : 3 < U.d) (hcW : 0 < U.cW) (hb0 : 0 < U.b)
    {ξ Q A B J₀ Cp ε : ℝ} {ι : Type*} (σ : Scheme U.d Q U.gp.D.k ι) (hξ : 0 < ξ) (hQ : 0 < Q)
    (hQ1 : 1 ≤ Q) (hP4 : 4 < pstar Q) (hA : 0 ≤ A) (hT : TB σ ξ A)
    (hc : A * Q ^ (-(1 / 10 : ℝ)) ≤ 1 / 2) (hgc : ContinuousOn U.gt (Ici 0))
    (hB : ∀ r, 0 ≤ r → |U.gt r| ≤ B)
    (hBw : ∀ r, 2 ≤ r →
      |U.gt r| ≤ B * wDecay U.cW U.ϑ (r ^ (2 * (U.d / 2))) / (1 + Real.log r))
    (hJ : ∀ t, 0 ≤ t → (1 + t) ^ ξ * |jker U.d (rad U.d Q 1 * t)| ≤ J₀)
    (hsize : 2 * (J₀ + A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * (B + 1)) +
      Q ^ (1 - 1 / 10 : ℝ) * (Q ^ (-(U.b / 8))) ^ 2)) ≤ sR U.b Q)
    (hDr : DrB σ ξ U.cW U.ϑ Cp ε)
    (hprime : Cp * (ω₀ U.d Q * (sR U.b Q + sR U.b Q + sR U.b Q * B) * Q ^ ε +
      (Q ^ (-(U.b / 8))) ^ 2) ≤ Q ^ (-(U.b / 8))) :
    InnerOK U ξ σ := by
  have hd0 : 0 < U.d := by linarith
  have hη0 : 0 ≤ Q ^ (-(U.b / 8)) := rpow_nonneg hQ.le _
  have hη1 : Q ^ (-(U.b / 8)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hS : 0 ≤ sR U.b Q := rpow_nonneg hQ.le _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  have hcx : ∀ x, U.InputOK ξ Q x →
      (∀ n, |cMeas (xb x) n| ≤ (Q ^ (-(U.b / 8))) ^ 2 * wMult U.cW U.ϑ n) ∧
      (∀ n : ℕ, |cMeas (xb x) n| ≤ (Q ^ (-(U.b / 8))) ^ 2 * (n : ℝ) ^ ξ) ∧
      ∀ n : ℕ, (n : ℝ) ≤ pstar Q → cMeas (xb x) n = 0 := by
    intro x hx
    have hb : ∀ p, |xb x p| ≤ Q ^ (-(U.b / 8)) * wDecay U.cW U.ϑ p := hx.2.1
    refine ⟨cMeas_bound hη0 hη1 hb, cMeas_pow hcW hη0 hη1 hξ.le hb, fun n hn =>
      cMeas_vanish hP4 (fun q _ hqP => hx.1 q fun hg => ?_) hn⟩
    exact absurd hg.2 (not_le.2 hqP)
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hCw, hCE, hC0⟩ := hcx x hx
    obtain ⟨hcont, hbnd, hrel, N₀, hN₀⟩ :=
      sol_core U hd σ hξ hQ hA hT hc hgc hB hJ (pow_nonneg hη0 2) hsize hx hCE hC0
    obtain ⟨hGm, hGeq, hGb⟩ := G_facts U hQ hgc hB hx hξ.le
    have hh := hx.2.2.2.2.2
    have hfS : ∀ s, 0 ≤ s → |U.f ξ σ x s| ≤ sR U.b Q := fun s hs =>
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ.le hs)).trans (hbnd s hs)
    refine ⟨fun t => ?_, ?_, ⟨hcont, hbnd⟩, fun p _ => ?_⟩
    · obtain ⟨N₁, hN₁, -⟩ := hT (g := (-1 : ℝ) • U.f ξ σ x) (e := (-1 : ℝ) • (0 : ℕ → ℝ))
        (G := sR U.b Q) (E := 0) hS le_rfl (hcont.measurable.const_smul (-1))
        (fun s hs => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_one, one_mul]
          exact (hfS s hs.le).trans (gam_ge hQ hS hξ.le hs.le))
        (fun n => by simp) (fun n _ => by simp)
      have h1 := σ.T_add hd0 hQ hN₀ hN₁ t
      have e1 : (fun s => -U.G Q x s) + (-1 : ℝ) • U.f ξ σ x = U.gL ξ σ x := by
        funext s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Setup.gL]
        ring
      have e2 : cMeas (xb x) + (-1 : ℝ) • (0 : ℕ → ℝ) = cMeas (xb x) := by simp
      rw [e1, e2] at h1
      have h2 := σ.T_smul (-1) (U.f ξ σ x) 0 t
      rw [hrel t, h1, h2]
      unfold phiJ
      ring
    · have hG2 : 0 ≤ sR U.b Q + sR U.b Q * (B + 1) := add_nonneg hS (mul_nonneg hS (by linarith))
      obtain ⟨N, hN, -⟩ := hT (g := U.gL ξ σ x) (e := cMeas (xb x))
        (G := sR U.b Q + sR U.b Q * (B + 1)) (E := (Q ^ (-(U.b / 8))) ^ 2) hG2
        (pow_nonneg hη0 2) ((hcont.measurable.add hGm).neg)
        (fun s hs => by
          show |-(U.f ξ σ x s + U.G Q x s)| ≤ _
          rw [abs_neg]
          exact (abs_add_le _ _).trans ((add_le_add (hfS s hs.le) (hGb s hs.le)).trans
            (gam_ge hQ hG2 hξ.le hs.le)))
        hCE hC0
      exact ⟨N, _, hN⟩
    · have hF₁c : ContinuousOn (fun s => U.f ξ σ x s + sR U.b Q * U.hp x s) (Ici 0) :=
        hcont.continuousOn.add (continuousOn_const.mul hh.1)
      have hF₁ : ∀ t, 0 ≤ t → (1 + t) ^ ξ * |U.f ξ σ x t + sR U.b Q * U.hp x t| ≤
          sR U.b Q + sR U.b Q := by
        intro t ht
        have hw : 0 ≤ (1 + t) ^ ξ := rpow_nonneg (by linarith) _
        calc (1 + t) ^ ξ * |U.f ξ σ x t + sR U.b Q * U.hp x t|
            ≤ (1 + t) ^ ξ * (|U.f ξ σ x t| + sR U.b Q * |U.hp x t|) := by
              refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hw
              rw [abs_mul, abs_of_nonneg hS]
          _ = (1 + t) ^ ξ * |U.f ξ σ x t| + sR U.b Q * ((1 + t) ^ ξ * |U.hp x t|) := by ring
          _ ≤ sR U.b Q + sR U.b Q * 1 :=
            add_le_add (hbnd t ht) (mul_le_mul_of_nonneg_left (hh.2 t ht) hS)
          _ = sR U.b Q + sR U.b Q := by ring
      have hF₂ : ∀ r, 0 ≤ r → |sR U.b Q * U.gt r| ≤ sR U.b Q * B := fun r hr => by
        rw [abs_mul, abs_of_nonneg hS]
        exact mul_le_mul_of_nonneg_left (hB r hr) hS
      have hF₂' : ∀ r, 2 ≤ r → |sR U.b Q * U.gt r| ≤
          sR U.b Q * B * wDecay U.cW U.ϑ (r ^ U.d) / (1 + Real.log r) := fun r hr => by
        have h := hBw r hr
        rw [show 2 * (U.d / 2) = U.d by ring] at h
        calc |sR U.b Q * U.gt r| = sR U.b Q * |U.gt r| := by rw [abs_mul, abs_of_nonneg hS]
          _ ≤ sR U.b Q * (B * wDecay U.cW U.ϑ (r ^ U.d) / (1 + Real.log r)) :=
            mul_le_mul_of_nonneg_left h hS
          _ = _ := by ring
      have hg : ∀ s, 0 ≤ s → U.f ξ σ x s + U.G Q x s =
          (U.f ξ σ x s + sR U.b Q * U.hp x s) + sR U.b Q * U.gt s := fun s hs => by
        rw [hGeq s hs]
        ring
      have hD := hDr p (fun s => U.f ξ σ x s + U.G Q x s)
        (fun s => U.f ξ σ x s + sR U.b Q * U.hp x s) (fun s => sR U.b Q * U.gt s)
        (fun n => -cMeas (xb x) n) (sR U.b Q + sR U.b Q) (sR U.b Q * B) ((Q ^ (-(U.b / 8))) ^ 2)
        hg hF₁c (continuousOn_const.mul hgc) hF₁ hF₂ hF₂'
        (fun n => by rw [abs_neg]; exact hCw n) (fun n hn => by rw [hC0 n hn, neg_zero])
      exact hD.trans (mul_le_mul_of_nonneg_right hprime (PrimeBound.wDecay_pos _ _ _).le)
  · refine ⟨2 * A * (Q ^ (-(1 / 10 : ℝ)) * sR U.b Q + Q ^ (1 - 1 / 10 : ℝ)),
      fun x x' hx hx' δ ε' hδ hε' t ht => ?_⟩
    obtain ⟨-, hCE, hC0⟩ := hcx x hx
    obtain ⟨-, hCE', hC0'⟩ := hcx x' hx'
    obtain ⟨hcont, hbnd, hrel, -, -⟩ :=
      sol_core U hd σ hξ hQ hA hT hc hgc hB hJ (pow_nonneg hη0 2) hsize hx hCE hC0
    obtain ⟨hcont', hbnd', hrel', N₀', hN₀'⟩ :=
      sol_core U hd σ hξ hQ hA hT hc hgc hB hJ (pow_nonneg hη0 2) hsize hx' hCE' hC0'
    obtain ⟨hGm, hGeq, -⟩ := G_facts U hQ hgc hB hx hξ.le
    obtain ⟨hGm', hGeq', -⟩ := G_facts U hQ hgc hB hx' hξ.le
    have hδ0 : 0 ≤ δ :=
      (mul_nonneg (rpow_nonneg (by norm_num) _) (abs_nonneg _)).trans (hδ 0 le_rfl)
    have hε0 : 0 ≤ ε' := by
      have := (abs_nonneg _).trans (hε' 1)
      simpa using this
    have hSδ : 0 ≤ sR U.b Q * δ := mul_nonneg hS hδ0
    obtain ⟨N₂, hN₂, hT₂⟩ := hT (g := fun s => -U.G Q x s + U.G Q x' s)
      (e := cMeas (xb x) - cMeas (xb x')) (G := sR U.b Q * δ) (E := ε') hSδ hε0
      (hGm.neg.add hGm')
      (fun s hs => by
        show |-U.G Q x s + U.G Q x' s| ≤ _
        rw [hGeq s hs.le, hGeq' s hs.le]
        have h2 : |U.hp x s - U.hp x' s| ≤ δ :=
          (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight hξ.le hs.le)).trans (hδ s hs.le)
        calc |-(sR U.b Q * (U.gt s + U.hp x s)) + sR U.b Q * (U.gt s + U.hp x' s)|
            = sR U.b Q * |U.hp x s - U.hp x' s| := by
              rw [show -(sR U.b Q * (U.gt s + U.hp x s)) + sR U.b Q * (U.gt s + U.hp x' s) =
                -(sR U.b Q * (U.hp x s - U.hp x' s)) by ring, abs_neg, abs_mul, abs_of_nonneg hS]
          _ ≤ sR U.b Q * δ := mul_le_mul_of_nonneg_left h2 hS
          _ ≤ _ := gam_ge hQ hSδ hξ.le hs.le)
      (fun n => hε' n)
      (fun n hn => by simp [hC0 n hn, hC0' n hn])
    have hdiff : ∀ t, phiJ σ (U.G Q x) (cMeas (xb x)) t - phiJ σ (U.G Q x') (cMeas (xb x')) t =
        σ.T (fun s => -U.G Q x s + U.G Q x' s) (cMeas (xb x) - cMeas (xb x')) t := by
      intro t
      have h1 := σ.T_add hd0 hQ hN₂ hN₀' t
      have e1 : (fun s => -U.G Q x s + U.G Q x' s) + (fun s => -U.G Q x' s) =
          fun s => -U.G Q x s := by
        funext s
        simp only [Pi.add_apply]
        ring
      rw [e1, sub_add_cancel] at h1
      unfold phiJ
      rw [h1]
      ring
    have hc1 : A * Q ^ (-(1 / 10 : ℝ)) < 1 := by linarith
    have hl := weighted_solve_lipschitz (φ := fun t => phiJ σ (U.G Q x) (cMeas (xb x)) t)
      (φ' := fun t => phiJ σ (U.G Q x') (cMeas (xb x')) t) (f := U.f ξ σ x) (f' := U.f ξ σ x')
      (δ := A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * δ) + Q ^ (1 - 1 / 10 : ℝ) * ε'))
      hc1 (fun h => σ.T h 0) (T_addW hd0 hQ hT hξ.le) (fun _ _ hf => (T_wb hd0 hQ hT hξ.le hf).1)
      (⟨hcont.continuousOn, hbnd⟩ : WBound ξ (sR U.b Q) (U.f ξ σ x))
      (⟨hcont'.continuousOn, hbnd'⟩ : WBound ξ (sR U.b Q) (U.f ξ σ x'))
      (fun t _ => hrel t) (fun t _ => hrel' t)
      (fun t ht => by
        show (1 + t) ^ ξ * |phiJ σ (U.G Q x) (cMeas (xb x)) t -
          phiJ σ (U.G Q x') (cMeas (xb x')) t| ≤ _
        have := hT₂ t
        rw [abs_of_nonneg ht] at this
        rw [hdiff t]
        exact this) t ht
    have ha₁ : 0 ≤ Q ^ (-(1 / 10 : ℝ)) := rpow_nonneg hQ.le _
    have ha₂ : 0 ≤ Q ^ (1 - 1 / 10 : ℝ) := rpow_nonneg hQ.le _
    have hX : 0 ≤ A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * δ) + Q ^ (1 - 1 / 10 : ℝ) * ε') :=
      mul_nonneg hA (add_nonneg (mul_nonneg ha₁ hSδ) (mul_nonneg ha₂ hε0))
    have hY : 0 ≤ 2 * (A * (Q ^ (-(1 / 10 : ℝ)) * sR U.b Q * ε' + Q ^ (1 - 1 / 10 : ℝ) * δ)) :=
      mul_nonneg two_pos.le (mul_nonneg hA (add_nonneg (mul_nonneg (mul_nonneg ha₁ hS) hε0)
        (mul_nonneg ha₂ hδ0)))
    calc (1 + t) ^ ξ * |U.f ξ σ x t - U.f ξ σ x' t|
        ≤ A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * δ) + Q ^ (1 - 1 / 10 : ℝ) * ε') /
          (1 - A * Q ^ (-(1 / 10 : ℝ))) := hl
      _ ≤ 2 * (A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * δ) + Q ^ (1 - 1 / 10 : ℝ) * ε')) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      _ ≤ 2 * (A * (Q ^ (-(1 / 10 : ℝ)) * (sR U.b Q * δ) + Q ^ (1 - 1 / 10 : ℝ) * ε')) +
          2 * (A * (Q ^ (-(1 / 10 : ℝ)) * sR U.b Q * ε' + Q ^ (1 - 1 / 10 : ℝ) * δ)) :=
        le_add_of_nonneg_right hY
      _ = _ := by ring

end Selberg.RadialEuler
