module

public import SelbergDefinitions.Artin.Assemble
public import SelbergOrthogonality.Artin.Order
public import SelbergOrthogonality.Artin.Strips
public import SelbergOrthogonality.Artin.Product
public import SelbergOrthogonality.Artin.LocalArtin
public import SelbergOrthogonality.Artin.ArtinPrime
public import SelbergOrthogonality.TwistContinuation
public import SelbergOrthogonality.TwistCompletion
public import SelbergOrthogonality.Recovery.Bridge
public import SelbergOrthogonality.Recovery.Basic
public import SelbergOrthogonality.Automorphic.TwistRoot
public import SelbergOrthogonality.Reflection.Main
public import SelbergOrthogonality.Reflection.KernelChars

@[expose] public section

noncomputable section

open Complex Filter
open scoped ComplexConjugate

namespace Selberg.Artin

open Reflection PowerRH

lemma scale_cpow (d q : ℕ) (s : ℂ) :
    ((twistConductorScale d q : ℝ) : ℂ) ^ s = (q : ℂ) ^ ((d : ℂ) * s / 2) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  unfold twistConductorScale
  rw [Complex.ofReal_cpow hq, ← Complex.cpow_mul]
  · push_cast
    ring_nf
  · rw [← Complex.ofReal_log hq, ← Complex.ofReal_mul, Complex.ofReal_im]
    linarith [Real.pi_pos]
  · rw [← Complex.ofReal_log hq, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact Real.pi_pos.le

lemma lseries_line_le {f : ℕ → ℂ} {σ : ℝ} (hf : LSeriesSummable f σ) (t : ℝ) :
    ‖LSeries f (line σ t)‖ ≤ ∑' n, ‖LSeries.term f σ n‖ := by
  have hre : (line σ t).re = σ := by simp [line]
  have e : ∀ n, ‖LSeries.term f (line σ t) n‖ = ‖LSeries.term f σ n‖ := fun n => by
    simp only [LSeries.norm_term_eq, hre, Complex.ofReal_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr e))
  exact (summable_norm_iff.mpr hf).congr fun n => (e n).symm

theorem completion_props {d L : ℕ} {χ : PrimChar} {a : Coeff} {Λ : ℂ → ℂ}
    (hc : TwistCompletion d L χ a Λ) (hg : QuadraticGrowth Λ)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (twist a χ) s) :
    IsEntire (twist a χ) ∧ HasDegree (twist a χ) d ∧ FiniteOrder Λ ∧ BoundedStrips Λ := by
  obtain ⟨hd, h1, hfe⟩ := hc
  have hw := Automorphic.twistRoot_norm d L χ
  have hser : ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => LSeries.term (twist a χ) s n *
      ((twistGammaConstant d L (twistE d χ) : ℂ) *
        (twistArchimedean d L (twistE d χ) χ.pos hw).factor s)) (Λ s) := by
    intro s hs'
    have e1 : (twistGammaConstant d L (twistE d χ) : ℂ) *
        (twistArchimedean d L (twistE d χ) χ.pos hw).factor s =
        (χ.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L χ s := by
      rw [← twistGamma_factor d L _ χ.pos hw s, scale_cpow, twistGammaFactor_eq]
    rw [e1, h1 s hs']
    have h := HasSum.mul_right ((χ.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L χ s)
      (hs s hs').LSeriesHasSum
    convert h using 1
    ring
  have hcont := twistFinitePart_continuation (twistGammaConstant_pos d L _) hd hg hser hfe
  refine ⟨⟨_, _, hcont⟩, ⟨_, 0, _, hcont, twistArchimedean_degree _ _ _ _ _⟩, hg.finiteOrder, boundedStrips_of hd hg.finiteOrder hw hfe fun σ hσ => ?_⟩
  obtain ⟨C, hC⟩ := twistGamma_line_bounded d L (twistE d χ) (by linarith : (0 : ℝ) < σ)
  have hsum := hs σ (by simp; linarith)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hq0 : 0 ≤ (χ.q : ℝ) ^ ((d : ℝ) * σ / 2) := by positivity
  refine ⟨(χ.q : ℝ) ^ ((d : ℝ) * σ / 2) * C * ∑' n, ‖LSeries.term (twist a χ) σ n‖, fun t => ?_⟩
  have hre : (line σ t).re = σ := by simp [line]
  have hr : ((d : ℂ) * line σ t / 2).re = (d : ℝ) * σ / 2 := by simp [line]
  rw [h1 _ (by rw [hre]; linarith), norm_mul, norm_mul, twistGammaFactor_eq,
    Complex.norm_natCast_cpow_of_pos χ.pos, hr]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC t) hq0) (lseries_line_le hsum t)
    (norm_nonneg _) (mul_nonneg hq0 hC0)

lemma Fc_summable {d : ℕ} (T : Types d) {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) (χ : PrimChar)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (twist (T.Fc τ) χ) s := by
  have := (Automorphic.hasProd_twist (D := d) (fun p _ => (T.card_sat τ p).le)
    (fun p _ a ha => (T.norm_sat (hτ p) a ha).le) χ hs).1
  unfold Types.Fc
  exact this

theorem assemble {d L : ℕ} (T : Types d) (P : Params) (hts : P.ts ≤ 1 / 2)
    (hCL : T.CLval ≤ P.CL) {τ : ℕ → ℝ} (hτ : ∀ p, |τ p| < 1) (χ : PrimChar)
    {M J G ΛA : ℂ → ℂ} {v ω : ℂ}
    (hMd : Differentiable ℂ M) (hMg : QuadraticGrowth M)
    (hM1 : ∀ s : ℂ, 1 < s.re → M s = J s * LSeries (twist T.Ac χ) s)
    (hMfe : ∀ s, M s = v * conj (M (1 - conj s)))
    (hGJ : ∀ s : ℂ, 1 < s.re →
      G s * J s = (χ.q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L χ s)
    (hΛd : Differentiable ℂ ΛA) (hΛg : QuadraticGrowth ΛA)
    (hΛ1 : ∀ s : ℂ, 1 < s.re → ∃ Fs, HasProd (fun p : Nat.Primes =>
      Lfac (T.local' P hts hCL) p (τ p) (χ.χ p * (p : ℂ) ^ (-s))) Fs ∧ ΛA s = G s * Fs)
    (hΛfe : ∀ s, ΛA s = ω * conj (ΛA (1 - conj s)))
    (hvω : ω * v = twistRoot d L χ) :
    TwistCompletion d L χ (T.Fc τ) (fun s => M s * ΛA s) ∧
      QuadraticGrowth (fun s => M s * ΛA s) := by
  refine ⟨⟨hMd.mul hΛd, fun s hs => ?_, fun s => ?_⟩, hMg.mul hΛg⟩
  · obtain ⟨Fs, hF, hΛ⟩ := hΛ1 s hs
    beta_reduce
    rw [T.lseries_split P hts hCL hτ χ hs hF, hM1 s hs, hΛ, ← hGJ s hs]
    ring
  · beta_reduce
    rw [hMfe s, hΛfe s, ← hvω]
    simp only [map_mul]
    ring

lemma fe_conj {Λ Λb : ℂ → ℂ} {ω : ℂ} (h1 : ∀ s, Λ s = ω * Λb (1 - s))
    (h2 : ∀ s, Λb s = conj (Λ (conj s))) (s : ℂ) : Λ s = ω * conj (Λ (1 - conj s)) := by
  rw [h1 s, h2 (1 - s), map_sub, map_one]

lemma qg_artin {L : ℕ} (hL : 1 ≤ L) {θ r C q : ℝ} (hθ : θ < 1 / 4) (hr : 0 ≤ r) (hq : 1 ≤ q)
    {Λ G : ℂ → ℂ} (hG : HG G) {ω : ℂ} (hω : ‖ω‖ = 1) (hfe : ∀ s, Λ s = ω * conj (Λ (1 - conj s)))
    (h1 : ∀ z : ℂ, |z.re| ≤ θ / 2 → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (C + r * Real.log (q * (L + |z.im|))) *
        (‖G (1 / 2 + z)‖ + ‖G (1 / 2 - conj z)‖))
    (h2 : ∀ z : ℂ, θ / 2 ≤ z.re → ‖Λ (1 / 2 + z)‖ ≤
      Real.exp (C + r * Real.log (q * (L + |z.im|))) * ‖G (1 / 2 + z)‖) :
    QuadraticGrowth Λ := by
  obtain ⟨M, hM0, hM⟩ := hG
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hexp : ∀ t : ℝ, Real.exp (C + r * Real.log (q * (L + |t|))) ≤
      Real.exp (C + r * Real.log (q * L * (2 + |t|))) := fun t => by
    have ht := abs_nonneg t
    have hlog : Real.log (q * (L + |t|)) ≤ Real.log (q * L * (2 + |t|)) := by
      apply Real.log_le_log (mul_pos (by linarith) (by linarith))
      have h0 : (0 : ℝ) ≤ q := by linarith
      have h5 : (L : ℝ) + |t| ≤ L * (2 + |t|) := by nlinarith [mul_le_mul_of_nonneg_right hL' ht]
      calc q * (L + |t|) ≤ q * (L * (2 + |t|)) := mul_le_mul_of_nonneg_left h5 h0
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left hlog hr
    exact Real.exp_le_exp.mpr (by linarith)
  refine qg_of_prop hθ hr (Q := q * L) (mul_pos (by linarith) (by linarith)) hM0 hM
    (fun s => by rw [hfe s, norm_mul, hω, one_mul, Complex.norm_conj])
    (fun z hz => (h1 z hz).trans (mul_le_mul_of_nonneg_right (hexp _) (by positivity)))
    (fun z hz => (h2 z hz).trans (mul_le_mul_of_nonneg_right (hexp _) (by positivity)))

lemma summable_log_rpow {a : ℝ} (ha : a < -1) :
    Summable (fun p : Nat.Primes => Real.log p * (p : ℝ) ^ a) := by
  set e := (-1 - a) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (a + e) / e) :=
    (Real.summable_nat_rpow.mpr (by rw [he]; linarith)).div_const e
  refine (hs.comp_injective Subtype.val_injective).of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · have : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
    positivity
  · have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    have h1 := Real.log_le_rpow_div hp.le he0
    show Real.log p * (p : ℝ) ^ a ≤ (p : ℝ) ^ (a + e) / e
    rw [Real.rpow_add hp]
    calc Real.log p * (p : ℝ) ^ a ≤ (p : ℝ) ^ e / e * (p : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)
      _ = _ := by ring

def famData {d : ℕ} (T : Types d) (P : Params) (hts : P.ts ≤ 1 / 2) (hCL : T.CLval ≤ P.CL)
    {CH : ℝ} (hCH : 0 ≤ CH) {ι : Type} [DecidableEq ι] {X : Chars ι}
    (K : Kernel X (3 / 4 - P.θ) CH) (Γ : GammaData P X) (u : Nat.Primes → ℝ)
    (hu : ∀ p, |u p| ≤ (1 / 4) / (p : ℝ)) : Data ι :=
  ⟨P, X, Γ, CH, hCH, K, T.local' P hts hCL, u, 1 / 4, by norm_num, hu⟩

def famτ {ι : Type} [DecidableEq ι] (A : Data ι) (F : A.Fix) (n : ℕ) : ℝ :=
  if h : n.Prime then A.tr F.Dp F.Dm ⟨n, h⟩ + A.u ⟨n, h⟩ else 0

theorem family_fix {d L : ℕ} (hL1 : 1 ≤ L) (T : Types d) (P : Params) (hts : P.ts ≤ 1 / 2)
    (hCL : T.CLval ≤ P.CL) {CH : ℝ} (hCH : 0 ≤ CH)
    {ι : Type} [DecidableEq ι] (X : Chars ι) (f : ι → PrimChar)
    (hval : ∀ i n, X.val i n = (f i).χ n)
    (K : Kernel X (3 / 4 - P.θ) CH) (Γ : GammaData P X)
    (G J M : ι → ℂ → ℂ) (v ω : ι → ℂ)
    (e1 : ∀ i s, Γ.G i s = G i s) (e2 : ∀ i, Γ.ω i = ω i)
    (e3 : ∀ i t, Γ.ℓ i t = Real.log (X.q i * (L + |t|)))
    (hG : ∀ i, HG (G i))
    (hGJ : ∀ i (s : ℂ), 1 < s.re →
      G i s * J i s = ((f i).q : ℂ) ^ ((d : ℂ) * s / 2) * twistGammaFactor d L (f i) s)
    (hMd : ∀ i, Differentiable ℂ (M i)) (hMg : ∀ i, QuadraticGrowth (M i))
    (hM1 : ∀ i (s : ℂ), 1 < s.re → M i s = J i s * LSeries (twist T.Ac (f i)) s)
    (hMfe : ∀ i s, M i s = v i * conj (M i (1 - conj s)))
    (hvω : ∀ i, ω i * v i = twistRoot d L (f i))
    (u : Nat.Primes → ℝ) (hu : ∀ p, |u p| ≤ (1 / 4) / (p : ℝ))
    (hS : (famData T P hts hCL hCH K Γ u hu).Small) (F : (famData T P hts hCL hCH K Γ u hu).Fix) :
    (∀ p, |famτ _ F p| < 1) ∧ Summable (fun p : Nat.Primes => |famτ _ F p| / (p : ℝ)) ∧
      ∀ i : ι, IsEntire (twist (T.Fc (famτ _ F)) (f i)) ∧ HasDegree (twist (T.Fc (famτ _ F)) (f i)) d ∧
        (∀ s, (F.toSol hS).Lam i s = 0 → s.re = 1 / 2 ∧ deriv ((F.toSol hS).Lam i) s ≠ 0) ∧
          TwistCompletion d L (f i) (T.Fc (famτ _ F)) (fun s => M i s * (F.toSol hS).Lam i s) ∧
          FiniteOrder (fun s => M i s * (F.toSol hS).Lam i s) ∧
          BoundedStrips (fun s => M i s * (F.toSol hS).Lam i s) ∧
          QuadraticGrowth (fun s => M i s * (F.toSol hS).Lam i s) := by
  classical
  have hω : ∀ χ, ‖ω χ‖ = 1 := fun χ => by rw [← e2]; exact Γ.ω_norm χ
  obtain ⟨htp, hΛ⟩ := (famData T P hts hCL hCH K Γ u hu).fix_props hS F
  generalize (F.toSol hS).Lam = Λ at hΛ ⊢
  set tp := (famData T P hts hCL hCH K Γ u hu).tr F.Dp F.Dm with htpdef
  dsimp only [famData] at htp hΛ
  set τ : ℕ → ℝ := famτ _ F with hτdef
  have hτp : ∀ p : Nat.Primes, τ p = tp p + u p := fun p => by
    exact dite_eq_left p.2
  have hτ : ∀ p, |τ p| < 1 := fun n => by
    by_cases hn : n.Prime
    · have h1 : τ n = tp ⟨n, hn⟩ + u ⟨n, hn⟩ := dite_eq_left hn
      rw [h1]
      have h2 : |tp ⟨n, hn⟩| ≤ 1 / 2 := (((htp ⟨n, hn⟩).1).trans (htp ⟨n, hn⟩).2).trans hts
      have h3 : |u ⟨n, hn⟩| ≤ 1 / 4 / (n : ℝ) := hu ⟨n, hn⟩
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      have h4 : (1 / 4 : ℝ) / n ≤ 1 / 8 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc |tp ⟨n, hn⟩ + u ⟨n, hn⟩| ≤ |tp ⟨n, hn⟩| + |u ⟨n, hn⟩| := abs_add_le _ _
        _ < 1 := by linarith
    · simp [hτdef, famτ, hn]
  have hτs : Summable (fun p : Nat.Primes => |τ p| / (p : ℝ)) := by
    set K0 := 2 / Real.pi * Γ.η with hK0
    have hK : 0 ≤ K0 := by
      have := Γ.η_nonneg
      positivity
    have hs1 := (summable_log_rpow (a := P.θ - 1 / 2 - 1)
      (by linarith [P.θ_lt])).mul_left K0
    have hs2 := ((summable_log_rpow (a := -2) (by norm_num)).mul_left (1 / 4 / Real.log 2))
    refine (hs1.add hs2).of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    show |τ p| / (p : ℝ) ≤ K0 * (Real.log p * (p : ℝ) ^ (P.θ - 1 / 2 - 1)) +
      1 / 4 / Real.log 2 * (Real.log p * (p : ℝ) ^ (-2 : ℝ))
    have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have h1 := (htp p).1
    have h3 := hu p
    have e1 : (p : ℝ) ^ (P.θ - 1 / 2 - 1) = (p : ℝ) ^ (P.θ - 1 / 2) / p := by
      rw [Real.rpow_sub_one hp.ne']
    have e2 : (p : ℝ) ^ (-2 : ℝ) = 1 / p / p := by
      rw [Real.rpow_neg hp.le, Real.rpow_two]
      field_simp
    rw [hτp, e1, e2]
    have h8 : |u p| / p ≤ 1 / 4 / p / p := div_le_div_of_nonneg_right h3 hp.le
    have h9 : 1 / 4 / (p : ℝ) / p ≤ 1 / 4 / Real.log 2 * (Real.log p * (1 / p / p)) := by
      have h6 : 1 ≤ Real.log p / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
      have hpp : 0 ≤ 1 / 4 / (p : ℝ) / p := by positivity
      calc 1 / 4 / (p : ℝ) / p = 1 / 4 / p / p * 1 := by ring
        _ ≤ 1 / 4 / p / p * (Real.log p / Real.log 2) := mul_le_mul_of_nonneg_left h6 hpp
        _ = _ := by ring
    have ht' : |tp p| / p ≤ K0 * (Real.log p * ((p : ℝ) ^ (P.θ - 1 / 2) / p)) := by
      calc |tp p| / p ≤ K0 * (Real.log p * (p : ℝ) ^ (P.θ - 1 / 2)) / p :=
            div_le_div_of_nonneg_right h1 hp.le
        _ = _ := by ring
    calc |tp p + u p| / p ≤ |tp p| / p + |u p| / p := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) hp.le
      _ ≤ _ := add_le_add ht' (h8.trans h9)
  refine ⟨hτ, hτs, fun χ => ?_⟩
  obtain ⟨hΛ1, hΛd, hfe1, hfe2, hz, -, hb1, hb2⟩ := hΛ χ
  have hfe : ∀ s, Λ χ s = ω χ * conj (Λ χ (1 - conj s)) := fun s => by
    rw [fe_conj hfe1 hfe2 s, e2]
  have hΛg : QuadraticGrowth (Λ χ) := by
    refine qg_artin (C := Cth P.θ) hL1 P.θ_lt P.r_pos.le (X.q_ge χ) (hG χ) (hω χ) hfe
      (fun z hz => ?_) (fun z hz => ?_)
    · have := hb1 z hz
      rwa [e3, e1, e1] at this
    · have := hb2 z hz
      rwa [e3, e1] at this
  have hE : ∀ s : ℂ, 1 < s.re → ∃ Fs, HasProd (fun p : Nat.Primes =>
      Lfac (T.local' P hts hCL) p (τ p) ((f χ).χ p * (p : ℂ) ^ (-s))) Fs ∧
        Λ χ s = G χ s * Fs := fun s hs => by
    obtain ⟨-, Fs, hF, hΛs⟩ := hΛ1 s (by linarith [P.θ_lt])
    refine ⟨Fs, ?_, by rw [hΛs, e1]⟩
    have e : (fun p : Nat.Primes => Lfac (T.local' P hts hCL) p (τ p)
        ((f χ).χ p * (p : ℂ) ^ (-s))) =
        fun p => Lfac (T.local' P hts hCL) p (tp p + u p) (X.val χ p * (p : ℂ) ^ (-s)) :=
      funext fun p => by rw [hτp p, hval]
    rw [e]
    exact hF
  obtain ⟨hc, hg⟩ := assemble (L := L) T P hts hCL hτ (f χ) (hMd χ) (hMg χ) (hM1 χ) (hMfe χ)
    (hGJ χ) hΛd hΛg hE hfe (hvω χ)
  obtain ⟨hI, hD, hF, hB⟩ := completion_props hc hg fun s hs => Fc_summable T hτ (f χ) hs
  exact ⟨hI, hD, hz, hc, hF, hB, hg⟩

def artP (CL r : ℝ) (hr : 0 < r) : Params where
  θ := 7 / 30
  r := r
  ts := 1 / 2
  CL := max 1 CL
  θ_pos := by norm_num
  θ_lt := by norm_num
  r_pos := hr
  ts_pos := by norm_num
  ts_le := by norm_num
  CL_ge := le_max_left _ _

end Selberg.Artin
