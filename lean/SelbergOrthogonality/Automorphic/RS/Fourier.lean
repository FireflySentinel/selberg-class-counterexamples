module

public import SelbergOrthogonality.Automorphic.RS.StageInv
public import SelbergOrthogonality.Automorphic.RS.Cosets
public import SelbergOrthogonality.Automorphic.RS.ExpCoef

@[expose] public section

noncomputable section

open Complex Matrix MeasureTheory Selberg.Automorphic.Cusp
open Selberg.Automorphic.Eisenstein (dotR)
open Selberg.Automorphic.Measure (smul_def)

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

def fcR (j : ℕ) (ξ : Fin n → ℚ) (F : GL (Fin n) ℝ → ℂ) (y : GL (Fin n) ℝ) : ℂ :=
  mean fun z => F (colGL j z * y) * eR (ratV ξ) z

def fc (φ : AdelicGL n → ℂ) (d : ℕ) (ξ : Fin n → ℚ) (g : AdelicGL n) : ℂ :=
  fcR (n - 1 - d) ξ (mstage (fun y => φ (y, g.2)) d) g.1

theorem fc_eq_sA (φ : AdelicGL n → ℂ) (d : ℕ) (ξ : Fin n → ℚ) (g : AdelicGL n) :
    fc φ d ξ g = mean fun z => sA φ d (colGL (n - 1 - d) z * g.1, g.2) * eR (ratV ξ) z := rfl

theorem kern_stage {M : ℕ} (hM : 0 < M) {f : GL (Fin n) ℝ → ℂ} (hf : PerR M f)
    (hc : Continuous f) {d : ℕ} (hd : d < n) (y : GL (Fin n) ℝ) :
    Continuous (fun z => mstage f d (colGL (n - 1 - d) z * y)) ∧
      PerN M (fun z => mstage f d (colGL (n - 1 - d) z * y)) := by
  have hI := inv_stage hM hf hc d (by omega)
  rw [mstage_eq hM hf hc d (by omega)]
  exact ⟨hI.cont.comp ((continuous_colGL _).mul continuous_const),
    zper_colF (hI.per (n - 1 - d) (by omega)) y⟩

theorem fcR_eq_fco {M j : ℕ} {F : GL (Fin n) ℝ → ℂ} {y : GL (Fin n) ℝ}
    (hc : Continuous fun z => F (colGL j z * y)) (hM : 0 < M)
    (hp : PerN M fun z => F (colGL j z * y)) (ξ : Fin n → ℚ) (l : Fin n → ℤ)
    (hl : ∀ i, (M : ℚ) * ξ i = l i) : fcR j ξ F y = fco (colF M j F y) (-l) := by
  have he : ∀ x : Fin n → ℝ, eR (ratV ξ) ((M : ℝ) • x) = ex l x := by
    intro x
    rw [← eR_smul_left, ← eR_int]
    congr 1
    funext i
    have := congrArg (Rat.cast : ℚ → ℝ) (hl i)
    push_cast at this
    simp only [Pi.smul_apply, smul_eq_mul, ratV]
    exact this
  have hfun : (fun x : Fin n → ℝ => F (colGL j ((M : ℝ) • x) * y) * eR (ratV ξ) ((M : ℝ) • x)) =
      fun x => colF M j F y x * ex l x := by
    funext x
    rw [he]
    rfl
  have hp' : PerN M fun z => F (colGL j z * y) * eR (ratV ξ) z := by
    show ZPeriodic fun x => F (colGL j ((M : ℝ) • x) * y) * eR (ratV ξ) ((M : ℝ) • x)
    rw [hfun]
    exact zper_mul hp (ex_periodic l)
  unfold fcR
  rw [mean_eq (H := fun z => F (colGL j z * y) * eR (ratV ξ) z) (hc.mul (continuous_eR _)) hM hp',
    fco, neg_neg]
  exact congrArg torusAvg hfun

theorem fcR_nonint {M j : ℕ} {F : GL (Fin n) ℝ → ℂ} {y : GL (Fin n) ℝ}
    (hc : Continuous fun z => F (colGL j z * y)) (hM : 0 < M)
    (hp : PerN M fun z => F (colGL j z * y)) {ξ : Fin n → ℚ} (i : Fin n)
    (hξ : ¬ ∃ z : ℤ, (M : ℚ) * ξ i = z) : fcR j ξ F y = 0 :=
  mean_char_eq_zero hc hM hp i hξ

theorem fc_single {φ : AdelicGL n → ℂ} {d : ℕ} (i : Fin n) (hi : (i : ℕ) + d + 2 = n)
    (g : AdelicGL n) : fc φ d (Pi.single i 1) g = sA φ (d + 1) g := by
  show mean _ = mean _
  congr 1
  funext z
  congr 1
  rw [chi, lin_eq (by omega) (by omega), eR]
  congr 3
  simp only [dotR, ratV]
  rw [Finset.sum_eq_single i]
  · have e : (⟨n - 1 - d - 1, by omega⟩ : Fin n) = i := Fin.ext (by
      dsimp only
      omega)
    rw [e]
    simp
  · intro b _ hb
    simp [hb]
  · simp

theorem dotR_ratV_vecMul (ξ : Fin n → ℚ) (A : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℝ) :
    dotR (ratV (ξ ᵥ* A)) w = dotR (ratV ξ) (A.map (Rat.cast : ℚ → ℝ) *ᵥ w) := by
  have e : ratV (ξ ᵥ* A) = ratV ξ ᵥ* A.map (Rat.cast : ℚ → ℝ) := by
    funext k
    simp [ratV, vecMul, dotProduct]
  rw [e]
  exact (dotProduct_mulVec _ _ _).symm

theorem fc_levi {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {d : ℕ} (hd : d < n) (γ : GL (Fin n) ℚ)
    (hγ : Levi (n - 1 - d) (γ : Matrix (Fin n) (Fin n) ℚ))
    (hγi : Levi (n - 1 - d) ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ))
    (ξ : Fin n → ℚ) (g : AdelicGL n) :
    fc φ d ξ (γ • g) = fc φ d (ξ ᵥ* (γ : Matrix (Fin n) (Fin n) ℚ)) g := by
  set j := n - 1 - d with hj
  set a : GL (Fin n) ℝ := (rationalPoint γ).1 with ha
  have h1 : (a : Matrix (Fin n) (Fin n) ℝ) = (γ : Matrix (Fin n) (Fin n) ℚ).map (algebraMap ℚ ℝ) :=
    rfl
  have h2 : ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ).map (algebraMap ℚ ℝ) := by
    rw [ha, rationalPoint, ← map_inv]
    rfl
  set Q : Matrix (Fin n) (Fin n) ℚ := ((γ⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) with hQ
  have hQa : Q.map (Rat.cast : ℚ → ℝ) = ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [h2, rat_map_eq]
  have hconj : ∀ z, colGL j z * a = a * colGL j (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) := by
    intro z
    rw [hQa]
    exact levi_conj le_rfl a (by rw [h1]; exact levi_map hγ) (by rw [h2]; exact levi_map hγi) z
  have hmv : ∀ z, (γ : Matrix (Fin n) (Fin n) ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ
      (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) = z := by
    intro z
    rw [hQa, rat_map_eq, ← h1, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mulVec]
  set K : (Fin n → ℝ) → ℂ := fun w => sA φ d (colGL j w * g.1, g.2) with hK
  have hpt : ∀ z, sA φ d (colGL j z * (γ • g).1, (γ • g).2) = K (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) := by
    intro z
    have e : ((colGL j z * (γ • g).1, (γ • g).2) : AdelicGL n) =
        γ • ((colGL j (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) * g.1, g.2) : AdelicGL n) := by
      rw [smul_def, smul_def, Prod.fst_mul, Prod.snd_mul, ← mul_assoc, ← ha, hconj, mul_assoc]
      rfl
    rw [e, sA_levi hφ γ hγ hγi (by omega)]
  rw [fc_eq_sA, fc_eq_sA]
  set H : (Fin n → ℝ) → ℂ := fun w => K w * eR (ratV (ξ ᵥ* (γ : Matrix (Fin n) (Fin n) ℚ))) w
    with hH
  have hfun : (fun z => sA φ d (colGL j z * (γ • g).1, (γ • g).2) * eR (ratV ξ) z) =
      fun z => H (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) := by
    funext z
    rw [hpt, hH]
    simp only
    congr 1
    rw [eR, eR, dotR_ratV_vecMul, hmv]
  rw [hfun]
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  obtain ⟨hKc, hKp⟩ := kern_stage hM hP (hφ.cont g.2) hd g.1
  obtain ⟨D, hD, hDz⟩ := exists_common_den (ξ ᵥ* (γ : Matrix (Fin n) (Fin n) ℚ))
  have hHc : Continuous H := hKc.mul (continuous_eR _)
  have hHp : PerN (M * D) H := perN_mul_eR hKp hDz
  exact mean_comp hHc (Nat.mul_pos hM hD) hHp Q
    ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero

theorem hasSum_fc {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (hsm : RealSmooth φ) {d : ℕ}
    (i : Fin n) (hi : (i : ℕ) + d + 2 = n) (g : AdelicGL n) (h0 : fc φ d 0 g = 0) :
    HasSum (fun ξ : Freq i => fc φ d ξ g) (sA φ d g) ∧
      Summable fun ξ : Freq i => ‖fc φ d ξ g‖ := by
  have hd : d + 1 < n := by omega
  obtain ⟨M, hM, hP⟩ := perR_of hφ g.2
  set f : GL (Fin n) ℝ → ℂ := fun y => φ (y, g.2) with hf
  have hc : Continuous f := hφ.cont g.2
  set F := stage M f d with hF
  have hmF : mstage f d = F := mstage_eq hM hP hc d (by omega)
  have hI := inv_stage hM hP hc d (by omega)
  have hper := hI.per (n - 1 - d) (by omega)
  have hs : SmGL F := smGL_stage (smGL_of_realSmooth hsm g.2) M d
  have H1 := hasSum_colF hs hper g.1
  obtain ⟨hKc, hKp⟩ := kern_stage hM hP hc (d := d) (by omega) g.1
  rw [hmF] at hKc hKp
  have hfc : ∀ ξ, fc φ d ξ g = fcR (n - 1 - d) ξ F g.1 := fun ξ => by
    show fcR (n - 1 - d) ξ (mstage f d) g.1 = _
    rw [hmF]
  have hsA : sA φ d g = F g.1 := by
    show mstage f d g.1 = _
    rw [hmF]
  set S : Set (Fin n → ℤ) := {m | m ≠ 0 ∧ ∀ r : Fin n, n - 1 - d ≤ (r : ℕ) → m r = 0} with hS
  have hsupp : Function.support (fun m => fco (colF M (n - 1 - d) F g.1) m) ⊆ S := by
    intro m hm
    refine ⟨?_, fun r hr => ?_⟩
    · rintro rfl
      apply hm
      have e := fcR_eq_fco hKc hM hKp 0 0 (fun _ => by simp)
      rw [neg_zero] at e
      show fco (colF M (n - 1 - d) F g.1) 0 = 0
      rw [← e, ← hfc, h0]
    · by_contra hmr
      exact hm (fco_colF_unsupp hper g.1 m r hr hmr)
  have H2 := (hasSum_subtype_iff_of_support_subset hsupp).mpr H1
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let e : S → Freq i := fun m => ⟨fun r => -(m.1 r : ℚ) / M, by
    refine ⟨fun c hc => ?_, ?_⟩
    · have : n - 1 - d ≤ (c : ℕ) := by
        have := Fin.lt_def.mp hc
        omega
      show -((m.1 c : ℤ) : ℚ) / M = 0
      rw [m.2.2 c this]
      simp
    · intro h
      apply m.2.1
      funext r
      have := congrFun h r
      simp only [Pi.zero_apply, neg_div, neg_eq_zero, div_eq_zero_iff, hM', or_false] at this
      exact_mod_cast this⟩
  have he_inj : Function.Injective e := by
    intro m1 m2 h
    apply Subtype.ext
    funext r
    have := congrFun (congrArg Subtype.val h) r
    simp only [e] at this
    have h3 : (m1.1 r : ℚ) = m2.1 r := by
      field_simp at this
      linarith
    exact_mod_cast h3
  have hcomp : ∀ m : S, fc φ d (e m) g = fco (colF M (n - 1 - d) F g.1) m := by
    intro m
    rw [hfc]
    have := fcR_eq_fco hKc hM hKp (e m).1 (-m.1) (fun r => by
      show (M : ℚ) * (-(m.1 r : ℚ) / M) = (((-m.1) r : ℤ) : ℚ)
      rw [Pi.neg_apply]
      push_cast
      field_simp)
    rw [this, neg_neg]
  have hout : ∀ ξ : Freq i, ξ ∉ Set.range e → fc φ d ξ g = 0 := by
    intro ξ hξ
    by_contra hne
    have hint : ∀ r, ∃ z : ℤ, (M : ℚ) * ξ.1 r = z := by
      intro r
      by_contra hr
      exact hne (by rw [hfc]; exact fcR_nonint hKc hM hKp r hr)
    choose l hl using hint
    have hmS : (-l) ∈ S := by
      refine ⟨?_, fun r hr => ?_⟩
      · intro h0'
        apply ξ.2.2
        funext r
        have := hl r
        have hlr : l r = 0 := by
          have := congrFun h0' r
          simpa using this
        rw [hlr] at this
        simp only [Int.cast_zero, mul_eq_zero, hM', false_or] at this
        exact this
      · have hξr : ξ.1 r = 0 := ξ.2.1 r (by
          rw [Fin.lt_def]
          omega)
        have := hl r
        rw [hξr, mul_zero] at this
        simp only [Pi.neg_apply, neg_eq_zero]
        exact_mod_cast this.symm
    apply hξ
    refine ⟨⟨-l, hmS⟩, Subtype.ext ?_⟩
    funext r
    simp only [e, Pi.neg_apply, Int.cast_neg, neg_neg]
    rw [← hl r]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [hsA, ← (he_inj.hasSum_iff hout)]
    convert H2 using 1
    funext m
    exact hcomp m
  · have hS := (summable_fco (G := colF M (n - 1 - d) F g.1) (hs.col (n - 1 - d) M g.1)
      (zper_colF hper g.1)).subtype S
    refine (he_inj.summable_iff (f := fun ξ : Freq i => ‖fc φ d ξ g‖) (fun ξ hξ => by
      simp only [hout ξ hξ, norm_zero])).mp ?_
    refine hS.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [hcomp m]

end Selberg.Automorphic.RS
