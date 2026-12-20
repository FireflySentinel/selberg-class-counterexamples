module

public import SelbergOrthogonality.Automorphic.RS.Glue
public import SelbergOrthogonality.Automorphic.RS.WhitLin
public import SelbergOrthogonality.Automorphic.Cusp.Exact

@[expose] public section

noncomputable section

open Finset Matrix IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce Selberg.Automorphic.Cusp

namespace Selberg.Automorphic.RS

open Selberg

variable {n : ℕ}

theorem asIdeal_eq_span_pr (v : Place) : v.asIdeal = Ideal.span {((pr v : ℕ) : ℤ)} := by
  have hp : Ideal.span {((pr v : ℕ) : ℤ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr (pr_mem_iff.mpr rfl)
  exact ((Int.ideal_span_isMaximal_of_prime (pr v)).eq_of_le v.isPrime.ne_top hp).symm

theorem ofP_toP (v : Place) (g : GL (Fin n) (Loc v)) : ofP v (toP v g) = g := by
  ext i j
  simp [toP, ofP]

theorem val_locG (v : Place) (h : GL (Fin n) FiniteAdeles) :
    ((locG v h : GL (Fin n) (Loc v)) : Matrix (Fin n) (Fin n) (Loc v)) = localComponent v h := by
  rw [localComponent_eq_loc]
  rfl

def locW (φ : AdelicGL n → ℂ) (v : Place) (g : AdelicGL n) (h : GL (Fin n) ℚ_[pr v]) : ℂ :=
  whit φ (g.1, g.2 * liftGL v (ofP v h))

theorem locW_unip {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} {g : AdelicGL n}
    (hg : localComponent v g.2 = 1) (u h : GL (Fin n) ℚ_[pr v])
    (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v])) :
    locW φ v g (u * h) = psiN (stdChar (pr v)) (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) *
      locW φ v g h := by
  simp only [locW, map_mul]
  rw [← mul_assoc, liftGL_comm hg, mul_assoc]
  exact whit_unip hφ v (g.1, g.2 * liftGL v (ofP v h)) u hu

theorem locW_K {φ : AdelicGL n → ℂ} {v : Place} (hK : KInv v φ) (g : AdelicGL n)
    (h κ : GL (Fin n) ℚ_[pr v]) (hκ : κ ∈ congr (p := pr v) n 0) :
    locW φ v g (h * κ) = locW φ v g h := by
  simp only [locW, map_mul]
  rw [← mul_assoc]
  exact whit_Kv v hK (g.1, g.2 * liftGL v (ofP v h)) _ (liftGL_mem_Kv v hκ)

open Classical in
def sph (p : ℕ) (β : Fin n → ℂ) (l : Fin n → ℕ) : ℂ :=
  if Antitone l then ((√(p : ℝ) : ℝ) : ℂ) ^ (-cw l) * MvPolynomial.aeval β (schur l) else 0

theorem locW_pN {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} {β : Fin n → ℂ}
    (hE : ExactAt φ (pr v) β) {g : AdelicGL n} (hg : localComponent v g.2 = 1)
    (l : Fin n → ℕ) : locW φ v g (pN l) = sph (pr v) β l * whit φ g := by
  obtain ⟨hK, hH⟩ := hE v (asIdeal_eq_span_pr v)
  by_cases hl : Antitone l
  · simp only [sph, hl, ↓reduceIte]
    refine glue_shintani v stdChar_std (whit φ) (fun g u hu => whit_unip hφ v g u hu)
      (fun g κ hκ => whit_Kv v hK g κ hκ) β (fun k hk1 hkn g => ?_) g hg hl
    have h := hH k hk1 hkn (adR v n k) (isCosetReps_adR v hkn)
    rw [heckeL_apply] at h
    exact whit_hecke hφ _ _ h g
  · simp only [sph, hl, ↓reduceIte, zero_mul]
    exact W_pN_eq_zero (stdChar (pr v)) stdChar_std (locW_unip hφ hg) (locW_K hK g) hl

theorem locW_iwasawa {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} {β : Fin n → ℂ}
    (hE : ExactAt φ (pr v) β) {g : AdelicGL n} (hg : localComponent v g.2 = 1)
    (u κ : GL (Fin n) ℚ_[pr v]) (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v]))
    (hκ : κ ∈ congr (p := pr v) n 0) (l : Fin n → ℕ) :
    locW φ v g (u * pN l * κ) =
      psiN (stdChar (pr v)) (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) * sph (pr v) β l * whit φ g := by
  rw [locW_K (hE v (asIdeal_eq_span_pr v)).1 g _ κ hκ, locW_unip hφ hg u _ hu,
    locW_pN hφ hE hg l, mul_assoc]

theorem peel (v : Place) (x : GL (Fin n) FiniteAdeles) :
    ∃ x' : GL (Fin n) FiniteAdeles, x = x' * liftGL v (locG v x) ∧ localComponent v x' = 1 ∧
      ∀ w, w ≠ v → localComponent w x' = localComponent w x := by
  refine ⟨x * liftGL v (locG v x)⁻¹, ?_, ?_, fun w hw => ?_⟩
  · rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  · rw [localComponent_mul', localComponent_eq_loc v (liftGL v _), loc_liftGL_self, ← val_locG,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [localComponent_mul', localComponent_liftGL_ne hw, mul_one]

theorem euler_whit {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (β : ℕ → Fin n → ℂ)
    (u κ : ∀ v : Place, GL (Fin n) ℚ_[pr v]) (l : Place → Fin n → ℕ) :
    ∀ (T : Finset Place), (∀ v ∈ T, ExactAt φ (pr v) (β (pr v))) →
      (∀ v ∈ T, Unip ((u v : GL (Fin n) ℚ_[pr v]) : Matrix (Fin n) (Fin n) ℚ_[pr v])) →
      (∀ v ∈ T, κ v ∈ congr (p := pr v) n 0) →
      ∀ (y : GL (Fin n) ℝ) (h x : GL (Fin n) FiniteAdeles),
        (∀ v ∈ T, localComponent v h = 1) →
        (∀ v ∈ T, toP v (locG v x) = u v * pN (l v) * κ v) →
        (∀ w ∉ T, localComponent w x = 1) →
        whit φ (y, h * x) =
          (∏ v ∈ T, psiN (stdChar (pr v)) ((u v : GL (Fin n) ℚ_[pr v]) :
            Matrix (Fin n) (Fin n) ℚ_[pr v]) * sph (pr v) (β (pr v)) (l v)) * whit φ (y, h) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _ y h x _ _ hx
    have hx1 : x = 1 := Units.ext (matrix_ext_loc fun w => by
      rw [← localComponent_eq_loc, hx w (Finset.notMem_empty w), Units.val_one, loc_one])
    rw [hx1, mul_one, Finset.prod_empty, one_mul]
  | insert v T hvT ih =>
    intro hE hu hκ y h x hh hxT hx
    obtain ⟨x', hxx', hv', hw'⟩ := peel v x
    set z : GL (Fin n) (Loc v) := locG v x with hz
    have hxx : h * x = (h * x') * liftGL v z := by rw [mul_assoc, ← hxx']
    have hzv : z = ofP v (u v * pN (l v) * κ v) := by
      rw [← hxT v (Finset.mem_insert_self v T), ofP_toP]
    have hg : localComponent v (h * x') = 1 := by
      rw [localComponent_mul', hh v (Finset.mem_insert_self v T), hv', one_mul]
    have hloc := locW_iwasawa hφ (hE v (Finset.mem_insert_self v T)) (g := (y, h * x')) hg
      (u v) (κ v) (hu v (Finset.mem_insert_self v T)) (hκ v (Finset.mem_insert_self v T)) (l v)
    have hrest := ih (fun w hw => hE w (Finset.mem_insert_of_mem hw))
      (fun w hw => hu w (Finset.mem_insert_of_mem hw))
      (fun w hw => hκ w (Finset.mem_insert_of_mem hw)) y h x'
      (fun w hw => hh w (Finset.mem_insert_of_mem hw))
      (fun w hw => by
        have hne : w ≠ v := fun e => hvT (e ▸ hw)
        rw [← hxT w (Finset.mem_insert_of_mem hw)]
        congr 1
        exact Units.ext (by rw [val_locG, val_locG, hw' w hne]))
      (fun w hw => by
        by_cases hwv : w = v
        · rw [hwv, hv']
        · rw [hw' w hwv]
          exact hx w (by simp [hwv, hw]))
    rw [hxx, Finset.prod_insert hvT, hzv]
    change locW φ v (y, h * x') _ = _
    rw [hloc, hrest]
    ring

theorem liftGL_commute {v w : Place} (h : v ≠ w) (a : GL (Fin n) (Loc v)) (b : GL (Fin n) (Loc w)) :
    Commute (liftGL v a) (liftGL w b) :=
  commute_of_places h (fun _ hw' => localComponent_liftGL_ne hw' a)
    (fun _ hw' => localComponent_liftGL_ne hw' b)

theorem adD_comm (T : Finset Place) (lam : Place → Fin n → ℤ) :
    (T : Set Place).Pairwise (Function.onFun Commute fun v => liftGL v (ofP v (pD (lam v)))) :=
  fun _ _ _ _ hvw => liftGL_commute hvw _ _

def adD (T : Finset Place) (lam : Place → Fin n → ℤ) : GL (Fin n) FiniteAdeles :=
  T.noncommProd (fun v => liftGL v (ofP v (pD (lam v)))) (adD_comm T lam)

theorem locG_liftGL_ne {v w : Place} (hw : w ≠ v) (a : GL (Fin n) (Loc v)) :
    locG w (liftGL v a) = 1 :=
  Units.ext (by rw [val_locG, localComponent_liftGL_ne hw, Units.val_one])

theorem adD_empty (lam : Place → Fin n → ℤ) : adD ∅ lam = 1 :=
  Finset.noncommProd_empty _ _

theorem adD_insert [DecidableEq Place] {s : Finset Place} {a : Place} (ha : a ∉ s)
    (lam : Place → Fin n → ℤ) : adD (insert a s) lam = liftGL a (ofP a (pD (lam a))) * adD s lam := by
  rw [adD, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
  rfl

theorem localComponent_one (w : Place) : localComponent w (1 : GL (Fin n) FiniteAdeles) = 1 := by
  rw [localComponent_eq_loc, Units.val_one, loc_one]

theorem localComponent_adD_of_notMem (T : Finset Place) (lam : Place → Fin n → ℤ) {w : Place}
    (hw : w ∉ T) : localComponent w (adD T lam) = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [adD_empty, localComponent_one]
  | insert a s ha ih =>
    have hwa : w ≠ a := fun e => hw (e ▸ Finset.mem_insert_self a s)
    rw [adD_insert ha, localComponent_mul', localComponent_liftGL_ne hwa,
      ih (fun h => hw (Finset.mem_insert_of_mem h)), one_mul]

theorem toP_locG_adD (T : Finset Place) (lam : Place → Fin n → ℤ) {v : Place} (hv : v ∈ T) :
    toP v (locG v (adD T lam)) = pD (lam v) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hv (Finset.notMem_empty v)
  | insert a s ha ih =>
    rw [adD_insert ha, map_mul]
    by_cases hva : v = a
    · subst hva
      have h1 : locG v (adD s lam) = 1 :=
        Units.ext (by rw [val_locG, localComponent_adD_of_notMem s lam ha, Units.val_one])
      rw [h1, mul_one, locG_liftGL, toP_ofP]
    · rw [locG_liftGL_ne hva, one_mul]
      exact ih ((Finset.mem_insert.mp hv).resolve_left hva)

theorem unip_one {v : Place} : Unip ((1 : GL (Fin n) ℚ_[pr v]) : Matrix (Fin n) (Fin n) ℚ_[pr v]) :=
  ⟨fun i => by simp, fun i j h => by simp [one_apply_ne (ne_of_lt h).symm]⟩

theorem psiN_one {v : Place} :
    psiN (stdChar (pr v)) ((1 : GL (Fin n) ℚ_[pr v]) : Matrix (Fin n) (Fin n) ℚ_[pr v]) = 1 := by
  have h : superSum ((1 : GL (Fin n) ℚ_[pr v]) : Matrix (Fin n) (Fin n) ℚ_[pr v]) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · have hne : i ≠ j := fun e => by rw [e] at hij; omega
      simp [one_apply_ne hne]
    · rfl
  rw [psiN, h, AddChar.map_zero_eq_one]

theorem whit_adD {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (β : ℕ → Fin n → ℂ) (T : Finset Place)
    (hE : ∀ v ∈ T, ExactAt φ (pr v) (β (pr v))) (lam : Place → Fin n → ℕ)
    (hlam : ∀ v ∈ T, Antitone (lam v)) (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles)
    (hh : ∀ v ∈ T, localComponent v h = 1) :
    whit φ (y, h * adD T (fun v i => (lam v i : ℤ))) =
      (∏ v ∈ T, ((√(pr v : ℝ) : ℝ) : ℂ) ^ (-cw (lam v)) *
        MvPolynomial.aeval (β (pr v)) (schur (lam v))) * whit φ (y, h) := by
  rw [euler_whit hφ β (fun _ => 1) (fun _ => 1) lam T hE (fun v _ => unip_one)
    (fun v _ => one_mem _) y h _ hh (fun v hv => by rw [toP_locG_adD _ _ hv, one_mul, mul_one]; rfl)
    (fun w hw => localComponent_adD_of_notMem T _ hw)]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  simp only [psiN_one, one_mul, sph, hlam v hv, ↓reduceIte]

theorem pD_central {p : ℕ} [Fact p.Prime] (c : ℤ) (κ : GL (Fin n) ℚ_[p]) :
    κ * pD (fun _ => c) = pD (fun _ => c) * κ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_pD, ← smul_one_eq_diagonal, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, one_mul]

theorem locW_pD_eq_zero {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) {v : Place} (hK : KInv v φ)
    {g : AdelicGL n} (hg : localComponent v g.2 = 1) {lam : Fin n → ℤ} (hlam : ¬ Antitone lam) :
    locW φ v g (pD lam) = 0 := by
  set c : ℤ := ∑ i, |lam i| with hc
  have hc0 : ∀ i, 0 ≤ lam i + c := fun i => by
    have h1 : |lam i| ≤ c := Finset.single_le_sum (f := fun i => |lam i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [neg_abs_le (lam i)]
  set μ : Fin n → ℕ := fun i => (lam i + c).toNat with hμ
  have hμc : ∀ i, (μ i : ℤ) = lam i + c := fun i => Int.toNat_of_nonneg (hc0 i)
  have hμa : ¬ Antitone μ := fun hA => hlam fun i j hij => by
    have := hA hij
    have h2 : (μ j : ℤ) ≤ μ i := by exact_mod_cast this
    rw [hμc, hμc] at h2
    linarith
  set W' : GL (Fin n) ℚ_[pr v] → ℂ := fun x => locW φ v g (x * pD (fun _ => -c)) with hW'
  have h0 := W_pN_eq_zero (stdChar (pr v)) stdChar_std (W := W')
    (fun u x hu => by simp only [hW', mul_assoc]; exact locW_unip hφ hg u _ hu)
    (fun x κ hκ => by
      simp only [hW']
      rw [mul_assoc, pD_central, ← mul_assoc]
      exact locW_K hK g _ κ hκ) hμa
  have he : pN (p := pr v) μ * pD (fun _ => -c) = pD lam := by
    rw [pN, ← pD_add]
    congr 1
    funext i
    rw [Pi.add_apply, hμc]
    ring
  simp only [hW', he] at h0
  exact h0

theorem whit_adD_eq_zero {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (T : Finset Place)
    (lam : Place → Fin n → ℤ) {v : Place} (hv : v ∈ T) (hK : KInv v φ) (hlam : ¬ Antitone (lam v))
    (y : GL (Fin n) ℝ) (h : GL (Fin n) FiniteAdeles) (hh : localComponent v h = 1) :
    whit φ (y, h * adD T lam) = 0 := by
  obtain ⟨x', hxx', hv', -⟩ := peel v (adD T lam)
  have hz : locG v (adD T lam) = ofP v (pD (lam v)) := by
    rw [← toP_locG_adD T lam hv, ofP_toP]
  have hg : localComponent v (h * x') = 1 := by rw [localComponent_mul', hh, hv', one_mul]
  rw [hxx', ← mul_assoc, hz]
  exact locW_pD_eq_zero hφ hK (g := (y, h * x')) hg hlam

end Selberg.Automorphic.RS
