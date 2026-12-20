module

public import SelbergOrthogonality.Automorphic.Eisenstein.Residue
public import SelbergOrthogonality.Automorphic.Reduce.Strong
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology Set IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped SchwartzMap ContDiff
open Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Eisenstein

variable {n : ℕ}

lemma exists_schwartz_integral_one : ∃ Φ : 𝓢(Euc n, ℂ), ∫ v, Φ v = 1 := by
  let f : ContDiffBump (0 : Euc n) := ⟨1, 2, one_pos, one_lt_two⟩
  let F : Euc n → ℂ := fun x => ((f.normed volume x : ℝ) : ℂ)
  have h1 : HasCompactSupport F := f.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have h2 : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp f.contDiff_normed
  refine ⟨h1.toSchwartzMap h2, ?_⟩
  change ∫ v, F v = 1
  simp only [F]
  rw [integral_complex_ofReal, f.integral_normed, Complex.ofReal_one]

lemma det_GL_ne_zero (g : GL (Fin n) ℝ) : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
  det_ne_zero_of_mul _ _ (mul_inv_GL g)

lemma Setup.mass_eq (hn : 0 < n) {Φf : FinSB n} {g : AdelicGL n} (σ σ' : Setup Φf g) :
    σ.mass = σ'.mass := by
  obtain ⟨Φ, hΦ⟩ := exists_schwartz_integral_one (n := n)
  have h := (σ.eisResidue_eq Φ hn).symm.trans (σ'.eisResidue_eq Φ hn)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ((|(g.1 : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (abs_ne_zero.2 (det_GL_ne_zero g.1))
  rw [hΦ, one_mul, div_left_inj' hn', mul_right_inj' hc] at h
  exact h

lemma exists_int_add_mul (N : ℕ) (hN : N ≠ 0) {x : FiniteAdeles} (hx : x ∈ intAdeles) :
    ∃ b : ℤ, ∃ y ∈ intAdeles, x = b + (N : FiniteAdeles) * y := by
  obtain ⟨b, hb⟩ := exists_int_valued_sub_le N hN hx
  set y : FiniteAdeles := algebraMap ℚ FiniteAdeles (N : ℚ)⁻¹ * (x - b)
  have hy : y ∈ intAdeles := by
    intro v
    rw [mem_adicCompletionIntegers]
    have hb' := hb v
    simp only [y, finiteAdeles_mul_apply, finiteAdeles_sub_apply, finiteAdeles_algebraMap_apply,
      Valuation.map_mul, valued_algebraMap, map_inv₀]
    have hbv : ((b : FiniteAdeles)) v = algebraMap ℚ (v.adicCompletion ℚ) b := by
      rw [← finiteAdeles_algebraMap_apply]; simp
    rw [hbv]
    have hN0 : v.valuation ℚ (N : ℚ) ≠ 0 := by
      simp [hN]
    calc (v.valuation ℚ (N : ℚ))⁻¹ * Valued.v (x v - algebraMap ℚ (v.adicCompletion ℚ) b)
        ≤ (v.valuation ℚ (N : ℚ))⁻¹ * v.valuation ℚ (N : ℚ) := by
          gcongr
      _ = 1 := inv_mul_cancel₀ hN0
  refine ⟨b, y, hy, ?_⟩
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have e1 : (N : FiniteAdeles) * algebraMap ℚ FiniteAdeles (N : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ FiniteAdeles), ← map_mul, mul_inv_cancel₀ hN0, map_one]
  simp only [y]
  rw [← mul_assoc, e1, one_mul]
  ring

lemma intAdeles_natCast_dvd {K : ℕ} (hK : 0 < K) {z : ℤ}
    (h : ∃ y ∈ intAdeles, ((z : ℤ) : FiniteAdeles) = (K : FiniteAdeles) * y) : (K : ℤ) ∣ z := by
  obtain ⟨y, hy, hzy⟩ := h
  have hK0 : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hy' : y = algebraMap ℚ FiniteAdeles ((z : ℚ) / K) := by
    have e1 : algebraMap ℚ FiniteAdeles (K : ℚ)⁻¹ * (K : FiniteAdeles) = 1 := by
      rw [← map_natCast (algebraMap ℚ FiniteAdeles), ← map_mul, inv_mul_cancel₀ hK0, map_one]
    rw [div_eq_inv_mul, map_mul, map_intCast, hzy, ← mul_assoc, e1, one_mul]
  rw [hy'] at hy
  obtain ⟨w, hw⟩ := rat_mem_intAdeles hy
  refine ⟨w, ?_⟩
  have : (z : ℚ) = K * w := by
    rw [div_eq_iff hK0] at hw
    rw [hw]; ring
  exact_mod_cast this

lemma isIntVec_ratToAf_int (r : Fin n → ℤ) : IsIntVec (ratToAf fun i => (r i : ℚ)) := by
  intro i
  simp only [ratToAf, map_intCast]
  exact intCast_mem_intAdeles _

lemma isIntVec_Kf {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    ∀ i j, (k : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈ intAdeles :=
  fun i j => ((mem_Kf_iff.1 hk) i j).1

lemma isIntVec_Kf_inv {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    ∀ i j, ((k⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) i j ∈
      intAdeles :=
  fun i j => ((mem_Kf_iff.1 hk) i j).2

lemma exists_reduce {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) {K : ℕ} (hK : 0 < K)
    (r : Fin n → ℤ) : ∃ b : Fin n → ℤ, ∃ y : Fin n → FiniteAdeles, IsIntVec y ∧
      Matrix.vecMul (ratToAf fun i => (r i : ℚ)) (k : Matrix (Fin n) (Fin n) FiniteAdeles) =
        (ratToAf fun i => (b i : ℚ)) + (K : FiniteAdeles) • y := by
  have hint := isIntVec_vecMul (isIntVec_ratToAf_int r) (isIntVec_Kf hk)
  have h := fun i => exists_int_add_mul K hK.ne' (hint i)
  choose b y hy hby using h
  refine ⟨b, y, hy, funext fun i => ?_⟩
  rw [hby i]
  simp [ratToAf]

def reduceVec {K : ℕ} (hK : 0 < K) (b : Fin n → ℤ) : Fin n → Fin K :=
  fun i => ⟨(b i % K).toNat, by
    have h0 := Int.emod_nonneg (b i) (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (b i) (by exact_mod_cast hK : (0 : ℤ) < K)
    omega⟩

lemma reduceVec_spec {K : ℕ} (hK : 0 < K) (b : Fin n → ℤ) (i : Fin n) :
    (((reduceVec hK b i : ℕ) : ℤ)) = b i - K * (b i / K) := by
  have h0 := Int.emod_nonneg (b i) (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0)
  have h2 := Int.emod_add_mul_ediv (b i) K
  simp only [reduceVec]
  rw [Int.toNat_of_nonneg h0]
  linarith

lemma reduceVec_eq_iff {K : ℕ} (hK : 0 < K) {b b' : Fin n → ℤ} :
    reduceVec hK b = reduceVec hK b' ↔ ∀ i, (K : ℤ) ∣ b i - b' i := by
  constructor
  · intro h i
    have := congrArg (fun r => (((r i : ℕ) : ℤ))) h
    rw [reduceVec_spec, reduceVec_spec] at this
    exact ⟨b i / K - b' i / K, by linarith⟩
  · intro h
    funext i
    apply Fin.ext
    have e : b i % K = b' i % K := Int.ModEq.eq (Int.modEq_iff_dvd.2 (dvd_sub_comm.1 (h i)))
    simp only [reduceVec, e]

lemma finPart_one (Φf : FinSB n) (ξ : Fin n → ℚ) : finPart Φf 1 ξ = Φf.Φ (ratToAf ξ) := by
  simp only [finPart, Units.val_one, Matrix.vecMul_one]

lemma finPart_reduce (Φf : FinSB n) {k : GL (Fin n) FiniteAdeles} {P M' : ℕ} (hM : 0 < M')
    (hK : 0 < P * M')
    (hper : ∀ x y, IsIntVec y → Φf.Φ (x + (P : FiniteAdeles) • y) = Φf.Φ x)
    (r : Fin n → Fin (P * M')) (b : Fin n → ℤ) (y : Fin n → FiniteAdeles) (hy : IsIntVec y)
    (hby : Matrix.vecMul (ratToAf fun i => (((r i : ℕ) : ℤ) : ℚ))
      (k : Matrix (Fin n) (Fin n) FiniteAdeles) =
        (ratToAf fun i => (b i : ℚ)) + ((P * M' : ℕ) : FiniteAdeles) • y) :
    finPart Φf k (fun i => ((r i : ℕ) : ℚ) / M') =
      Φf.Φ (ratToAf fun i => ((reduceVec hK b i : ℕ) : ℚ) / M') := by
  set a := algebraMap ℚ FiniteAdeles
  set c := a (M' : ℚ)⁻¹
  set q : Fin n → ℤ := fun i => b i / (P * M' : ℕ)
  have hM0 : (M' : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcK : c * ((P * M' : ℕ) : FiniteAdeles) = (P : FiniteAdeles) := by
    simp only [c, ← map_natCast a, ← map_mul]
    congr 1
    push_cast
    field_simp
  have e1 : (ratToAf fun i => ((r i : ℕ) : ℚ) / M') =
      c • ratToAf fun i => (((r i : ℕ) : ℤ) : ℚ) := by
    funext i
    simp only [ratToAf, Pi.smul_apply, smul_eq_mul, c, div_eq_mul_inv, map_mul, mul_comm,
      Int.cast_natCast]
    rfl
  have e2 : c • ((ratToAf fun i => (b i : ℚ)) + ((P * M' : ℕ) : FiniteAdeles) • y) =
      (ratToAf fun i => ((reduceVec hK b i : ℕ) : ℚ) / M') +
        (P : FiniteAdeles) • ((ratToAf fun i => (q i : ℚ)) + y) := by
    funext i
    have hτ : ((reduceVec hK b i : ℕ) : ℚ) = (b i : ℚ) - ((P * M' : ℕ) : ℚ) * (q i : ℚ) := by
      have h := reduceVec_spec hK b i
      have h' : (((reduceVec hK b i : ℕ) : ℤ) : ℚ) = ((b i - ((P * M' : ℕ) : ℤ) * q i : ℤ) : ℚ) := by
        rw [h]
      push_cast at h'
      push_cast
      linarith
    simp only [ratToAf, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hτ, div_eq_mul_inv, map_mul, map_sub, map_mul, map_natCast]
    linear_combination (y i + a (q i : ℚ)) * hcK
  have hz : IsIntVec ((ratToAf fun i => (q i : ℚ)) + y) := fun i =>
    add_mem (isIntVec_ratToAf_int q i) (hy i)
  simp only [finPart]
  rw [e1, Matrix.smul_vecMul, hby, e2, hper _ _ hz]

lemma sum_finPart_Kf {E : Type*} [AddCommMonoid E] (ψ : ℂ → E) (Φf : FinSB n)
    {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) {P M' : ℕ}
    (hM : 0 < M') (hK : 0 < P * M')
    (hper : ∀ x y, IsIntVec y → Φf.Φ (x + (P : FiniteAdeles) • y) = Φf.Φ x) :
    ∑ r : Fin n → Fin (P * M'), ψ (finPart Φf k (fun i => ((r i : ℕ) : ℚ) / M')) =
      ∑ r : Fin n → Fin (P * M'), ψ (finPart Φf 1 (fun i => ((r i : ℕ) : ℚ) / M')) := by
  have hred := fun r : Fin n → Fin (P * M') =>
    exists_reduce hk hK (fun i => ((r i : ℕ) : ℤ))
  choose b y hy hby using hred
  set τ : (Fin n → Fin (P * M')) → (Fin n → Fin (P * M')) := fun r => reduceVec hK (b r)
  have hinj : Function.Injective τ := by
    intro r r' h
    have hdvd := (reduceVec_eq_iff hK).1 h
    choose w hw using hdvd
    set z : Fin n → FiniteAdeles := Matrix.vecMul ((ratToAf fun i => (w i : ℚ)) + y r - y r')
      ((k⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)
    have hzint : IsIntVec z := isIntVec_vecMul
      (fun i => sub_mem (add_mem (isIntVec_ratToAf_int w i) (hy r i)) (hy r' i)) (isIntVec_Kf_inv hk)
    have hdiff : Matrix.vecMul ((ratToAf fun i => (((r i : ℕ) : ℤ) : ℚ)) -
        ratToAf fun i => (((r' i : ℕ) : ℤ) : ℚ)) (k : Matrix (Fin n) (Fin n) FiniteAdeles) =
        ((P * M' : ℕ) : FiniteAdeles) • ((ratToAf fun i => (w i : ℚ)) + y r - y r') := by
      rw [Matrix.sub_vecMul, hby r, hby r']
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ratToAf]
      have hwi : (b r i : ℚ) - (b r' i : ℚ) = ((P * M' : ℕ) : ℚ) * (w i : ℚ) := by
        exact_mod_cast hw i
      have hwi' : algebraMap ℚ FiniteAdeles (b r i : ℚ) - algebraMap ℚ FiniteAdeles (b r' i : ℚ) =
          ((P * M' : ℕ) : FiniteAdeles) * algebraMap ℚ FiniteAdeles (w i : ℚ) := by
        rw [← map_sub, hwi, map_mul, map_natCast]
      linear_combination hwi'
    have hkk : (k : Matrix (Fin n) (Fin n) FiniteAdeles) *
        ((k⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmain : ((ratToAf fun i => (((r i : ℕ) : ℤ) : ℚ)) -
        ratToAf fun i => (((r' i : ℕ) : ℤ) : ℚ)) = ((P * M' : ℕ) : FiniteAdeles) • z := by
      have := congrArg (fun v => Matrix.vecMul v
        ((k⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) hdiff
      simp only [Matrix.vecMul_vecMul, hkk, Matrix.vecMul_one] at this
      rw [this, Matrix.smul_vecMul]
    funext i
    apply Fin.ext
    have hi := congrFun hmain i
    simp only [Pi.sub_apply, ratToAf, Pi.smul_apply, smul_eq_mul, map_intCast] at hi
    have hd : ((P * M' : ℕ) : ℤ) ∣ ((r i : ℕ) : ℤ) - ((r' i : ℕ) : ℤ) := by
      refine intAdeles_natCast_dvd hK ⟨z i, hzint i, ?_⟩
      rw [← hi]
      push_cast
      ring
    have h1 : ((r i : ℕ) : ℤ) < ((P * M' : ℕ) : ℤ) := by exact_mod_cast (r i).isLt
    have h2 : ((r' i : ℕ) : ℤ) < ((P * M' : ℕ) : ℤ) := by exact_mod_cast (r' i).isLt
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hbij := Finite.injective_iff_bijective.mp hinj
  calc ∑ r : Fin n → Fin (P * M'), ψ (finPart Φf k (fun i => ((r i : ℕ) : ℚ) / M'))
      = ∑ r : Fin n → Fin (P * M'), ψ (finPart Φf 1 (fun i => ((τ r i : ℕ) : ℚ) / M')) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [finPart_one]
        exact congrArg ψ (finPart_reduce Φf hM hK hper r (b r) (y r) (hy r) (hby r))
    _ = ∑ r : Fin n → Fin (P * M'), ψ (finPart Φf 1 (fun i => ((r i : ℕ) : ℚ) / M')) :=
        (Equiv.ofBijective τ hbij).sum_comp
          (fun r => ψ (finPart Φf 1 (fun i => ((r i : ℕ) : ℚ) / M')))

def Setup.ofKf (Φf : FinSB n) (g : AdelicGL n) (hg : g.2 ∈ Kf n) : Setup Φf g where
  D := 1
  D_pos := one_pos
  hD i j := by rw [Nat.cast_one, one_mul]; exact isIntVec_Kf hg i j
  hD' i j := by rw [Nat.cast_one, one_mul]; exact isIntVec_Kf_inv hg i j

lemma Setup.ofKf_mass_eq (Φf : FinSB n) {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    (Setup.ofKf Φf (1, k) hk).mass = (Setup.ofKf Φf (1, 1) (one_mem _)).mass := by
  have hper : ∀ x y, IsIntVec y →
      Φf.Φ (x + ((Setup.ofKf Φf (1, k) hk).c₀ : FiniteAdeles) • y) = Φf.Φ x := by
    intro x y hy
    simp only [Setup.c₀, Setup.ofKf, Nat.mul_one]
    exact Φf.periodic x y hy
  simp only [Setup.mass, Setup.coeff]
  congr 1
  exact sum_finPart_Kf (fun z => z) Φf hk (Setup.ofKf Φf (1, k) hk).D₁_pos
    (Setup.ofKf Φf (1, k) hk).K_pos hper

theorem finMass_Kf (hn : 0 < n) (Φf : FinSB n) {k : GL (Fin n) FiniteAdeles} (hk : k ∈ Kf n) :
    finMass Φf k = finMass Φf 1 := by
  have h1 : finMass Φf k = (Setup.ofKf Φf (1, k) hk).mass := Setup.mass_eq hn _ _
  have h2 : finMass Φf 1 = (Setup.ofKf Φf (1, 1) (one_mem _)).mass := Setup.mass_eq hn _ _
  rw [h1, h2, Setup.ofKf_mass_eq]

lemma rationalPoint_inv_mul_snd (γ : GL (Fin n) ℚ) (g : AdelicGL n) {k : GL (Fin n) FiniteAdeles}
    (hg : g.2 = ratGL n γ * k) : (rationalPoint γ⁻¹ * g).2 = k := by
  simp only [rationalPoint, Prod.snd_mul, hg, ratGL, ← mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, one_mul]

end Selberg.Automorphic.Eisenstein
