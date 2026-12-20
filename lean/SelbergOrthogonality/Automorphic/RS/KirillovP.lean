module

public import SelbergOrthogonality.Automorphic.RS.EulerWhit
public import SelbergOrthogonality.Automorphic.RS.ConvFin
public import SelbergOrthogonality.Automorphic.Local.Exists

@[expose] public section

noncomputable section

open Matrix Filter Topology ComplexConjugate IsDedekindDomain Rat.HeightOneSpectrum Selberg.Automorphic.Local
  Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.RS

variable {n : ℕ}

theorem continuous_singleAt (v : Place) : Continuous (singleAt v) := by
  classical
  have hS : (Filter.cofinite : Filter Place) ≤ Filter.principal ({v}ᶜ : Set Place) := by
    rw [Filter.le_principal_iff]
    exact (Set.finite_singleton v).compl_mem_cofinite
  let g : Loc v → RestrictedProduct (fun w : Place => w.adicCompletion ℚ)
      (fun w => (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ)))
      (Filter.principal ({v}ᶜ : Set Place)) :=
    fun c => ⟨Function.update (fun w : Place => (0 : Loc w)) v c,
      Filter.eventually_principal.mpr fun w hw => by
        rw [Function.update_of_ne hw]
        exact zero_mem _⟩
  have hg : Continuous g := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr fun w => ?_
    by_cases hw : w = v
    · subst hw
      have e : ((fun x => x w) ∘ g) = id := by
        funext c
        show Function.update (fun w : Place => (0 : Loc w)) w c w = c
        exact Function.update_self _ _ _
      rw [e]
      exact continuous_id
    · have e : ((fun x => x w) ∘ g) = fun _ => (0 : Loc w) := by
        funext c
        show Function.update (fun w : Place => (0 : Loc w)) v c w = 0
        exact Function.update_of_ne hw _ _
      rw [e]
      exact continuous_const
  have e : singleAt v = RestrictedProduct.inclusion _ _ hS ∘ g := by
    funext c
    rfl
  rw [e]
  exact (RestrictedProduct.continuous_inclusion hS).comp hg

theorem liftMat_apply (v : Place) (M : Matrix (Fin n) (Fin n) (Loc v)) (i j : Fin n) :
    liftMat v M i j = singleAt v (M i j - (1 : Matrix (Fin n) (Fin n) (Loc v)) i j) +
      (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j := by
  refine FiniteAdeleRing.ext ℚ fun w => ?_
  show evalAt w (liftMat v M i j) = evalAt w (singleAt v (M i j -
    (1 : Matrix (Fin n) (Fin n) (Loc v)) i j) + (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j)
  rw [map_add]
  have h1 : evalAt w ((1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j) =
      (1 : Matrix (Fin n) (Fin n) (Loc w)) i j :=
    congrFun (congrFun (loc_one w) i) j
  rw [h1]
  change loc w (liftMat v M) i j = _
  by_cases hw : w = v
  · subst hw
    rw [loc_liftMat_self, evalAt_apply, singleAt_self]
    ring
  · rw [loc_liftMat_of_ne hw, evalAt_apply, singleAt_of_ne hw, zero_add]

theorem continuous_eL_symm (v : Place) : Continuous (eL v).symm :=
  (adicCompletion.padicEquiv v).symm.continuous

theorem continuous_liftMat_ofP (v : Place) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℚ_[pr v] => liftMat v (M.map (eL v).symm) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [liftMat_apply, Matrix.map_apply]
  exact ((continuous_singleAt v).comp (((continuous_eL_symm v).comp
    ((continuous_apply j).comp (continuous_apply i))).sub continuous_const)).add continuous_const

theorem continuous_liftGL_ofP (v : Place) :
    Continuous fun k : GL (Fin n) ℚ_[pr v] => liftGL v (ofP v k) := by
  rw [Units.continuous_iff]
  refine ⟨(continuous_liftMat_ofP v).comp Units.continuous_val, ?_⟩
  have e : (fun k : GL (Fin n) ℚ_[pr v] =>
      (((liftGL v (ofP v k))⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) =
      (fun M : Matrix (Fin n) (Fin n) ℚ_[pr v] => liftMat v (M.map (eL v).symm)) ∘
        (fun k : GL (Fin n) ℚ_[pr v] => ((k⁻¹ : GL (Fin n) ℚ_[pr v]) :
          Matrix (Fin n) (Fin n) ℚ_[pr v])) := by
    funext k
    rw [← map_inv, ← map_inv]
    rfl
  rw [e]
  exact (continuous_liftMat_ofP v).comp Units.continuous_coe_inv

theorem tendsto_bnd (p : ℕ) [Fact p.Prime] :
    Tendsto (fun m : ℕ => (p : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
  have hp : (1 : ℝ) < p := one_lt_p
  have e : (fun m : ℕ => (p : ℝ) ^ (-(m : ℤ))) = fun m : ℕ => ((p : ℝ)⁻¹) ^ m := by
    funext m
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  rw [e]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)

theorem tendsto_near {p : ℕ} [Fact p.Prime] {A : ℕ → Matrix (Fin n) (Fin n) ℚ_[p]}
    (hA : ∀ m, Near m (A m)) : Tendsto A atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => hA m i j) (tendsto_bnd p)

theorem exists_congr_le (v : Place) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) :
    ∃ m : ℕ, ∀ k ∈ congr (p := pr v) n m, liftGL v (ofP v k) ∈ U := by
  by_contra h
  push Not at h
  choose k hk hkU using h
  have ht : Tendsto k atTop (𝓝 1) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    simp only [Function.comp_def, Units.embedProduct_apply, Units.val_one, inv_one]
    exact (tendsto_near fun m => (hk m).1).prodMk_nhds
      (MulOpposite.continuous_op.tendsto _ |>.comp (tendsto_near fun m => (hk m).2))
  have hf := ((continuous_liftGL_ofP (n := n) v).tendsto 1).comp ht
  simp only [map_one] at hf
  obtain ⟨m, hm⟩ := (hf.eventually (hU.mem_nhds U.one_mem)).exists
  exact hkU m hm

theorem conj_stdChar (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    conj (stdChar p x) = stdChar p (-x) := by
  obtain ⟨r, hr⟩ := exists_frac x
  have hr' : IsFrac (-x) (-r.1, r.2) := by
    unfold IsFrac at hr ⊢
    have e : -x - (((-r.1 : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ r.2) =
        -(x - (r.1 : ℚ_[p]) / (p : ℚ_[p]) ^ r.2) := by
      push_cast
      ring
    rw [e, norm_neg]
    exact hr
  rw [stdChar_apply hr, stdChar_apply hr', fracExp, fracExp, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

def negChar {p : ℕ} [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ) : AddChar ℚ_[p] ℂ where
  toFun x := ψ (-x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [neg_add, AddChar.map_add_eq_mul]

theorem mul_negChar {p : ℕ} [Fact p.Prime] (ψ : AddChar ℚ_[p] ℂ) (x : ℚ_[p]) :
    ψ x * negChar ψ x = 1 := by
  show ψ x * ψ (-x) = 1
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

theorem psiN_negChar {p : ℕ} [Fact p.Prime] (u : Matrix (Fin n) (Fin n) ℚ_[p]) :
    psiN (negChar (stdChar p)) u = conj (psiN (stdChar p) u) := by
  show stdChar p (-superSum u) = _
  rw [psiN, conj_stdChar]

section Vec

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def LocInv (v : Place) (f : GL (Fin n) ℚ_[pr v] → E) : Prop :=
  ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
    ∀ h k : GL (Fin n) ℚ_[pr v], liftGL v (ofP v k) ∈ U → f (h * k) = f h

omit [Module ℂ E] in
theorem locInv_zero (v : Place) : LocInv (n := n) v (0 : GL (Fin n) ℚ_[pr v] → E) :=
  ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩

omit [Module ℂ E] in
theorem LocInv.add {v : Place} {f f' : GL (Fin n) ℚ_[pr v] → E} (hf : LocInv v f)
    (hf' : LocInv v f') : LocInv v (f + f') := by
  obtain ⟨U, hU, h⟩ := hf
  obtain ⟨U', hU', h'⟩ := hf'
  exact ⟨U ⊓ U', hU.inter hU', fun a k hk => by
    simp only [Pi.add_apply, h a k hk.1, h' a k hk.2]⟩

theorem LocInv.smul {v : Place} {f : GL (Fin n) ℚ_[pr v] → E} (hf : LocInv v f) (c : ℂ) :
    LocInv v (c • f) := by
  obtain ⟨U, hU, h⟩ := hf
  exact ⟨U, hU, fun a k hk => by simp only [Pi.smul_apply, h a k hk]⟩

omit [AddCommGroup E] [Module ℂ E] in
theorem LocInv.congr_le {v : Place} {f : GL (Fin n) ℚ_[pr v] → E} (hf : LocInv v f) :
    ∃ m : ℕ, ∀ h, ∀ k ∈ congr (p := pr v) n m, f (h * k) = f h := by
  obtain ⟨U, hU, hinv⟩ := hf
  obtain ⟨m, hm⟩ := exists_congr_le v hU
  exact ⟨m, fun h k hk => hinv h k (hm k hk)⟩

end Vec

abbrev Gp (n : ℕ) (v : Place) : Type := {g : AdelicGL n // localComponent v g.2 = 1}

def vecW (φ : AdelicGL n → ℂ) (v : Place) (h : GL (Fin n) ℚ_[pr v]) : Gp n v → ℂ :=
  fun g => locW φ v g.1 h

def vecC (φ : AdelicGL n → ℂ) (v : Place) (h : GL (Fin n) ℚ_[pr v]) : Gp n v → ℂ :=
  fun g => conj (locW φ v g.1 h)

theorem vecW_unip {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) (u h : GL (Fin n) ℚ_[pr v])
    (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v])) :
    vecW φ v (u * h) = psiN (stdChar (pr v)) (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) • vecW φ v h :=
  funext fun g => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact locW_unip hφ g.2 u h hu

theorem vecC_unip {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) (u h : GL (Fin n) ℚ_[pr v])
    (hu : Unip (u : Matrix (Fin n) (Fin n) ℚ_[pr v])) :
    vecC φ v (u * h) =
      psiN (negChar (stdChar (pr v))) (u : Matrix (Fin n) (Fin n) ℚ_[pr v]) • vecC φ v h :=
  funext fun g => by
    rw [Pi.smul_apply, smul_eq_mul]
    show conj (locW φ v g.1 (u * h)) = _ * conj (locW φ v g.1 h)
    rw [locW_unip hφ g.2 u h hu, map_mul, psiN_negChar]

theorem locInv_vec {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) (k₀ : GL (Fin n) ℚ_[pr v]) :
    LocInv v (fun h => vecW φ v (h * k₀)) ∧ LocInv v (fun h => vecC φ v (h * k₀)) := by
  obtain ⟨U, hU, hinv⟩ := hφ.loc
  set K₀ : GL (Fin n) FiniteAdeles := liftGL v (ofP v k₀)
  set U' := U.comap (MulAut.conj K₀⁻¹).toMonoidHom
  have hO : IsOpen (U' : Set (GL (Fin n) FiniteAdeles)) :=
    hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have key : ∀ (g : AdelicGL n) (h k : GL (Fin n) ℚ_[pr v]), liftGL v (ofP v k) ∈ U' →
      locW φ v g (h * k * k₀) = locW φ v g (h * k₀) := by
    intro g h k hk
    have hk' : K₀⁻¹ * liftGL v (ofP v k) * K₀ ∈ U := by
      have := hk
      simp only [U', Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv] at this
      exact this
    show whit φ (g.1, g.2 * liftGL v (ofP v (h * k * k₀))) =
      whit φ (g.1, g.2 * liftGL v (ofP v (h * k₀)))
    have e : g.2 * liftGL v (ofP v (h * k * k₀)) =
        g.2 * liftGL v (ofP v (h * k₀)) * (K₀⁻¹ * liftGL v (ofP v k) * K₀) := by
      simp only [map_mul, K₀]
      group
    rw [e]
    exact congrArg (fun F => whit F (g.1, g.2 * liftGL v (ofP v (h * k₀)))) (hinv _ hk')
  refine ⟨⟨U', hO, fun h k hk => funext fun g => key g.1 h k hk⟩,
    ⟨U', hO, fun h k hk => funext fun g => ?_⟩⟩
  show conj (locW φ v g.1 (h * k * k₀)) = conj (locW φ v g.1 (h * k₀))
  rw [key g.1 h k hk]

def vecSpan (φ : AdelicGL n → ℂ) (v : Place) : Submodule ℂ (GL (Fin n) ℚ_[pr v] → Gp n v → ℂ) :=
  Submodule.span ℂ (Set.range fun k : GL (Fin n) ℚ_[pr v] => fun h => vecW φ v (h * k))

theorem vecSpan_wspace {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) :
    WSpace (stdChar (pr v)) n (vecSpan φ v) where
  equiv f hf u h hu := by
    induction hf using Submodule.span_induction generalizing h with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      show vecW φ v (u * h * k) = _ • vecW φ v (h * k)
      rw [mul_assoc, vecW_unip hφ v u _ hu]
    | zero => rw [Pi.zero_apply, Pi.zero_apply, smul_zero]
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, smul_add]
    | smul c x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, smul_comm]
  smooth f hf := by
    have hL : LocInv v f := by
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact (locInv_vec hφ v k).1
      | zero => exact locInv_zero v
      | add x y _ _ hx hy => exact hx.add hy
      | smul c x _ hx => exact hx.smul c
    exact hL.congr_le
  translate f hf g₀ := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have e : (fun h => vecW φ v (h * g₀ * k)) = fun h => vecW φ v (h * (g₀ * k)) := by
        funext h
        rw [mul_assoc]
      rw [e]
      exact Submodule.subset_span (Set.mem_range_self (g₀ * k))
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx

def outerB (α β : Type*) : (α → ℂ) →ₗ[ℂ] (β → ℂ) →ₗ[ℂ] (α × β → ℂ) :=
  LinearMap.mk₂ ℂ (fun e e' z => e z.1 * e' z.2)
    (fun _ _ _ => funext fun _ => add_mul _ _ _)
    (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)

theorem vecC_inv {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place) :
    ∃ J₁ : ℕ, ∀ h, ∀ k ∈ congr (p := pr v) n J₁, vecC φ v (h * k) = vecC φ v h := by
  obtain ⟨J₁, hJ₁⟩ := (locInv_vec hφ v 1).2.congr_le
  exact ⟨J₁, fun h k hk => by simpa using hJ₁ h k hk⟩

theorem vec_shape {N : ℕ} {φ : AdelicGL (N + 1) → ℂ} (hφ : WhitOK φ) (v : Place)
    {k₀ : GL (Fin (N + 1)) ℚ_[pr v]} (hk₀ : vecW φ v k₀ ≠ 0) (J₁ : ℕ) :
    ∃ W ∈ vecSpan φ v, ∃ J : ℕ, 1 ≤ J ∧ J₁ ≤ J ∧
      (∀ h, ∀ k ∈ congr (p := pr v) N J, W (emb (h * k)) = W (emb h)) ∧
      (∀ h, W (emb h) ≠ 0 → h ∈ NK N J) ∧ ∃ M : ℕ, M ≠ 0 ∧ W 1 = M • vecW φ v k₀ := by
  have hW₀ : (fun h => vecW φ v (h * k₀)) ∈ vecSpan φ v :=
    Submodule.subset_span (Set.mem_range_self k₀)
  obtain ⟨J₀, hJ₀⟩ := (locInv_vec hφ v k₀).1.congr_le
  obtain ⟨W, hW, hfinv, hfsupp, -, M, hM0, hM⟩ := exists_whittaker_shape stdChar_std
    (vecSpan_wspace hφ v) (le_max_right (max J₀ J₁) 1) hW₀
    (fun h k hk => hJ₀ h k (congr_anti (le_trans (le_max_left _ _) (le_max_left _ _)) hk))
    (by simpa using hk₀)
  refine ⟨W, hW, max (max J₀ J₁) 1, le_max_right _ _,
    le_trans (le_max_right _ _) (le_max_left _ _), hfinv, hfsupp, M, hM0, ?_⟩
  simpa using hM

theorem vec_lower {m r : ℕ} {φ : AdelicGL (m + r + 1) → ℂ} {φ' : AdelicGL m → ℂ}
    (hφ : WhitOK φ) (hφ' : WhitOK φ') (v : Place) {k₀ : GL (Fin (m + r + 1)) ℚ_[pr v]}
    (hk₀ : vecW φ v k₀ ≠ 0) :
    ∃ W ∈ vecSpan φ v, ∃ J : ℕ, 1 ≤ J ∧ ∃ M : ℕ, M ≠ 0 ∧ W 1 = M • vecW φ v k₀ ∧
      ∀ (h : GL (Fin m) ℚ_[pr v]) (g : Gp (m + r + 1) v) (g' : Gp m v),
        W (emb (embIter r h)) g * vecC φ' v h g' =
          (NK m J).indicator (fun _ => W 1 g * vecC φ' v 1 g') h := by
  classical
  obtain ⟨J₁, hJ₁⟩ := vecC_inv hφ' v
  obtain ⟨W, hW, J, hJ, hJ₁J, hfinv, hfsupp, M, hM0, hM⟩ := vec_shape hφ v hk₀ J₁
  refine ⟨W, hW, J, hJ, M, hM0, hM, fun h g g' => ?_⟩
  have key := pair_embIter (n := m) (r := r) (mul_negChar (stdChar (pr v)))
    (outerB (Gp (m + r + 1) v) (Gp m v)) (f := fun h => W (emb h)) (f' := vecC φ' v)
    (fun u h hu => by
      rw [map_mul, (vecSpan_wspace hφ v).equiv W hW _ _ (by rw [coe_emb]; exact hu.blk 0),
        coe_emb, psiN_embM])
    hfinv hfsupp (fun u h hu => vecC_unip hφ' v u h hu)
    (fun h k hk => hJ₁ h k (congr_anti hJ₁J hk)) h
  have e := congrFun key (g, g')
  simp only [outerB, LinearMap.mk₂_apply, map_one] at e
  rw [e]
  by_cases hh : h ∈ NK m J
  · simp only [Set.indicator_of_mem hh]
  · simp only [Set.indicator_of_notMem hh, Pi.zero_apply]

theorem liftGL_ofP_injective (v : Place) :
    Function.Injective fun k : GL (Fin n) ℚ_[pr v] => liftGL v (ofP v k) := fun a b h => by
  have e := congrArg (fun x => toP v (locG v x)) h
  simp only [locG_liftGL, toP_ofP] at e
  exact e

theorem vec_convF {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (v : Place)
    {W : GL (Fin n) ℚ_[pr v] → Gp n v → ℂ} (hW : W ∈ vecSpan φ v) :
    ∃ t : Finset (GL (Fin n) FiniteAdeles), ∃ c : GL (Fin n) FiniteAdeles → ℂ,
      (∀ x ∈ t, ∃ k : GL (Fin n) ℚ_[pr v], x = liftGL v (ofP v k)) ∧
        ∀ h (g : Gp n v), W h g = locW (convF t c φ) v g.1 h := by
  classical
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hW
  have hinj := liftGL_ofP_injective (n := n) v
  refine ⟨a.support.image fun k => liftGL v (ofP v k),
    fun x => a (Function.invFun (fun k : GL (Fin n) ℚ_[pr v] => liftGL v (ofP v k)) x),
    fun x hx => ?_, fun h g => ?_⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨k, rfl⟩
  · rw [locW, whit_convF hφ, Finset.sum_image fun x _ y _ e => hinj e, Finsupp.sum,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.leftInverse_invFun hinj k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    show _ * whit φ (g.1.1, g.1.2 * liftGL v (ofP v (h * k))) = _
    rw [map_mul, map_mul, mul_assoc]

theorem whit_vec {Φ : AdelicGL n → ℂ} (v : Place) (g : AdelicGL n) :
    whit Φ g = locW Φ v g 1 := by
  rw [locW, map_one, map_one, mul_one]

theorem WhitOK.convF {φ : AdelicGL n → ℂ} (hφ : WhitOK φ) (t : Finset (GL (Fin n) FiniteAdeles))
    (c : GL (Fin n) FiniteAdeles → ℂ) : WhitOK (RS.convF t c φ) :=
  WhitOK.sum t fun x _ => (hφ.rightFinite x).smul (c x)

inductive Reach (S : Set Place) (φ : AdelicGL n → ℂ) : (AdelicGL n → ℂ) → Prop
  | refl : Reach S φ φ
  | step {ψ : AdelicGL n → ℂ} (v : Place) (hv : v ∈ S) (t : Finset (GL (Fin n) FiniteAdeles))
      (c : GL (Fin n) FiniteAdeles → ℂ) : Reach S φ ψ →
      (∀ x ∈ t, ∃ k : GL (Fin n) ℚ_[pr v], x = liftGL v (ofP v k)) → Reach S φ (convF t c ψ)

theorem Reach.whitOK {S : Set Place} {φ Φ : AdelicGL n → ℂ} (h : Reach S φ Φ) (hφ : WhitOK φ) :
    WhitOK Φ := by
  induction h with
  | refl => exact hφ
  | step v _ t c _ _ ih => exact ih.convF t c

theorem Reach.mono {S S' : Set Place} (hSS' : S ⊆ S') {φ Φ : AdelicGL n → ℂ} (h : Reach S φ Φ) :
    Reach S' φ Φ := by
  induction h with
  | refl => exact Reach.refl
  | step v hv t c _ ht ih => exact Reach.step v (hSS' hv) t c ih ht

theorem whit_convF_comm {Φ : AdelicGL n → ℂ} (hΦ : WhitOK Φ) {v : Place}
    {t : Finset (GL (Fin n) FiniteAdeles)} (c : GL (Fin n) FiniteAdeles → ℂ)
    (ht : ∀ x ∈ t, localComponent v x = 1) (g : AdelicGL n) (a : GL (Fin n) (Loc v)) :
    whit (convF t c Φ) (g.1, g.2 * liftGL v a) =
      ∑ x ∈ t, c x * whit Φ (g.1, g.2 * x * liftGL v a) := by
  rw [whit_convF hΦ]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mul_assoc, mul_assoc,
    Selberg.Automorphic.Cusp.commute_of_support (fun w hw => localComponent_liftGL_ne hw a)
      (ht x hx)]

theorem liftGL_ne_one {v w : Place} (hw : w ≠ v) {t : Finset (GL (Fin n) FiniteAdeles)}
    (ht : ∀ x ∈ t, ∃ k : GL (Fin n) ℚ_[pr v], x = liftGL v (ofP v k)) :
    ∀ x ∈ t, localComponent w x = 1 := fun x hx => by
  obtain ⟨k, rfl⟩ := ht x hx
  exact localComponent_liftGL_ne hw _

def RLoc (v : Place) (L J : ℕ) (Φ φ' : AdelicGL n → ℂ) : Prop :=
  ∀ g g' : AdelicGL n, localComponent v g.2 = 1 → localComponent v g'.2 = 1 →
    ∀ h : GL (Fin n) ℚ_[pr v], InLoc L (h : Matrix (Fin n) (Fin n) ℚ_[pr v]) →
      whit Φ (g.1, g.2 * liftGL v (ofP v h)) * conj (whit φ' (g'.1, g'.2 * liftGL v (ofP v h))) =
        (NK n J).indicator (fun _ => whit Φ g * conj (whit φ' g')) h

theorem RLoc.convF {v : Place} {L J : ℕ} {Φ φ' : AdelicGL n → ℂ} (hΦ : WhitOK Φ)
    (hR : RLoc v L J Φ φ') {t : Finset (GL (Fin n) FiniteAdeles)} (c : GL (Fin n) FiniteAdeles → ℂ)
    (ht : ∀ x ∈ t, localComponent v x = 1) : RLoc v L J (convF t c Φ) φ' := by
  intro g g' hg hg' h hh
  rw [whit_convF_comm hΦ c ht, whit_convF hΦ, Finset.sum_mul]
  have key : ∀ x ∈ t, whit Φ (g.1, g.2 * x * liftGL v (ofP v h)) *
      conj (whit φ' (g'.1, g'.2 * liftGL v (ofP v h))) =
        (NK n J).indicator (fun _ => whit Φ (g.1, g.2 * x) * conj (whit φ' g')) h := fun x hx =>
    hR (g.1, g.2 * x) g' (by rw [localComponent_mul', hg, ht x hx, one_mul]) hg' h hh
  by_cases hN : h ∈ NK n J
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

end Selberg.Automorphic.RS
