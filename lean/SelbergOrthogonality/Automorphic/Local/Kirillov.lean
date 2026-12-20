module

public import SelbergOrthogonality.Automorphic.Local.Restrict

@[expose] public section

noncomputable section

open Matrix Finset

namespace Selberg.Automorphic.Local

variable {p : ℕ} [Fact p.Prime] {ψ : AddChar ℚ_[p] ℂ} {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem near_inv_mul {N m : ℕ} {a b : GL (Fin N) ℚ_[p]}
    (ha : Integral ((a⁻¹ : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]))
    (hab : ∀ i j, ‖(a : Matrix (Fin N) (Fin N) ℚ_[p]) i j - (b : Matrix (Fin N) (Fin N) ℚ_[p]) i j‖ ≤
      (p : ℝ) ^ (-(m : ℤ))) :
    Near m ((a⁻¹ * b : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) := by
  intro i j
  have e : ((a⁻¹ * b : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) - 1 =
      ((a⁻¹ : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) *
        ((b : Matrix (Fin N) (Fin N) ℚ_[p]) - a) := by
    rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have := congrFun (congrFun e i) j
  rw [Matrix.sub_apply] at this
  rw [this, Matrix.mul_apply]
  refine norm_sum_le' _ _ (bnd_pos _).le fun l _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * (p : ℝ) ^ (-(m : ℤ)) :=
        mul_le_mul (ha i l) (by rw [Matrix.sub_apply, norm_sub_rev]; exact hab l j)
          (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

def redMat (m : ℕ) {N J : ℕ} (k : ↥(congr (p := p) N J)) : Matrix (Fin N) (Fin N) (ZMod (p ^ m)) :=
  fun i j => PadicInt.toZModPow m
    ⟨((k : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) i j, k.2.1.integral i j⟩

theorem norm_sub_of_redMat {m N J : ℕ} {a b : ↥(congr (p := p) N J)} (h : redMat m a = redMat m b)
    (i j : Fin N) :
    ‖((a : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) i j -
      ((b : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have hij := congrFun (congrFun h i) j
  simp only [redMat] at hij
  set x : ℤ_[p] := ⟨((a : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) i j, a.2.1.integral i j⟩
  set y : ℤ_[p] := ⟨((b : GL (Fin N) ℚ_[p]) : Matrix (Fin N) (Fin N) ℚ_[p]) i j, b.2.1.integral i j⟩
  have h0 : PadicInt.toZModPow m (x - y) = 0 := by rw [map_sub, hij, sub_self]
  have hmem : x - y ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [← PadicInt.ker_toZModPow]; exact h0
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) m).mpr hmem
  rwa [PadicInt.norm_def, PadicInt.coe_sub] at this

theorem finite_quot (N J m : ℕ) :
    Finite (↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J)) := by
  refine Finite.of_injective (fun c => redMat m (Quotient.out c)) ?_
  intro c d hcd
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  have hab := norm_sub_of_redMat hcd
  refine ⟨?_, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact near_inv_mul (Quotient.out c).2.2.integral hab
  · rw [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv]
    exact near_inv_mul (Quotient.out d).2.2.integral fun i j => by
      rw [norm_sub_rev]; exact hab i j

noncomputable instance (N J m : ℕ) :
    Fintype (↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J)) :=
  @Fintype.ofFinite _ (finite_quot N J m)

def avgF {N : ℕ} (J m : ℕ) (f : GL (Fin N) ℚ_[p] → E) : GL (Fin N) ℚ_[p] → E :=
  fun h => ∑ c : ↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J),
    f (h * ((Quotient.out c : ↥(congr N J)) : GL (Fin N) ℚ_[p]))

theorem avgF_mem {N : ℕ} {M : Submodule ℂ (GL (Fin N) ℚ_[p] → E)}
    (hM : ∀ f ∈ M, ∀ g : GL (Fin N) ℚ_[p], (fun h => f (h * g)) ∈ M) {f : GL (Fin N) ℚ_[p] → E}
    (hf : f ∈ M) (J m : ℕ) : avgF J m f ∈ M := by
  have : avgF J m f = ∑ c : ↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J),
      (fun h => f (h * ((Quotient.out c : ↥(congr N J)) : GL (Fin N) ℚ_[p]))) := by
    funext h; rw [Finset.sum_apply]; rfl
  rw [this]
  exact M.sum_mem fun c _ => hM f hf _

omit [Module ℂ E] in
theorem avgF_inv {N J m : ℕ} {f : GL (Fin N) ℚ_[p] → E}
    (hf : ∀ h, ∀ k ∈ congr N m, f (h * k) = f h) :
    ∀ h, ∀ k ∈ congr N J, avgF J m f (h * k) = avgF J m f h := by
  intro h k hk
  set k' : ↥(congr (p := p) N J) := ⟨k, hk⟩
  have hterm : ∀ c : ↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J),
      f (h * k * ((Quotient.out c : ↥(congr N J)) : GL (Fin N) ℚ_[p])) =
        f (h * ((Quotient.out (k' • c) : ↥(congr N J)) : GL (Fin N) ℚ_[p])) := by
    intro c
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul ((congr N m).subgroupOf (congr N J))
      (k' * Quotient.out c)
    have e : k' • c = (QuotientGroup.mk (k' * Quotient.out c) :
        ↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J)) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [e, hz, Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, ← mul_assoc]
    exact (hf _ _ (Subgroup.mem_subgroupOf.mp z.2)).symm
  unfold avgF
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  exact Equiv.sum_comp (MulAction.toPerm k')
    (fun c : ↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J) =>
      f (h * ((Quotient.out c : ↥(congr N J)) : GL (Fin N) ℚ_[p])))

theorem exists_out_mem (N J m : ℕ) :
    ∃ c : ↥(congr (p := p) N J) ⧸ (congr N m).subgroupOf (congr N J),
      ((Quotient.out c : ↥(congr N J)) : GL (Fin N) ℚ_[p]) ∈ congr N m := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul ((congr (p := p) N m).subgroupOf (congr N J)) 1
  refine ⟨QuotientGroup.mk 1, ?_⟩
  rw [hz, one_mul]
  exact Subgroup.mem_subgroupOf.mp z.2

theorem norm_lastRow_le {N J : ℕ} {k : GL (Fin N) ℚ_[p]} (hk : k ∈ congr N J) (i : Fin N) :
    ‖lastRow (k : Matrix (Fin N) (Fin N) ℚ_[p]) i‖ ≤ 1 :=
  norm_vecMul_le _ _ zero_le_one norm_eLast_le hk.1.integral i

theorem kirillov (hψ : StdChar ψ) : ∀ (n : ℕ) (M : Submodule ℂ (GL (Fin n) ℚ_[p] → E)),
    KSpace ψ n M → ∀ J : ℕ, 1 ≤ J → ∀ f₀ ∈ M, (∀ h, ∀ k ∈ congr n J, f₀ (h * k) = f₀ h) →
    f₀ 1 ≠ 0 →
    ∃ f ∈ M, (∀ h, ∀ k ∈ congr n J, f (h * k) = f h) ∧
      (∀ h, f h ≠ 0 → ∃ u k : GL (Fin n) ℚ_[p], Unip (u : Matrix (Fin n) (Fin n) ℚ_[p]) ∧
        k ∈ congr n J ∧ h = u * k) ∧ f 1 ≠ 0 ∧ ∃ N : ℕ, N ≠ 0 ∧ f 1 = N • f₀ 1
  | 0, M, _, J, _, f₀, hf₀, hinv, h1 =>
    ⟨f₀, hf₀, hinv, fun h _ => ⟨1, h, by rw [Units.val_one]; exact unip_one,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, (one_mul h).symm⟩, h1, 1, one_ne_zero,
      (one_smul ℕ _).symm⟩
  | n + 1, M, hM, J, hJ, f₀, hf₀, hinv, h1 => by
    classical
    set L : Set (GL (Fin (n + 1)) ℚ_[p]) :=
      {h | InLoc J (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])}
    have hloc : ∀ f ∈ M, (fun h => if h ∈ L then f h else 0) ∈ M := fun f hf => by
      convert locF_mem hψ hM hf J using 1
      funext x
      by_cases hx : InLoc J ((x : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
      · rw [locF_apply_of hx]; simp [L, hx]
      · rw [locF_apply_of_not hx]; simp [L, hx]
    have hM' : KSpace ψ n (resSpace M L) :=
      resSpace_kspace hψ hM.toWSpace (fun h hh => inLoc_of_lastRow_eq hh) hloc
    set f₁ := locF J f₀
    have hf₁ : f₁ ∈ M := locF_mem hψ hM hf₀ J
    have hf₁inv := locF_inv le_rfl hinv
    set g : GL (Fin n) ℚ_[p] → E := fun h' => f₁ (emb h')
    have hg : g ∈ resSpace M L := ⟨f₁, hf₁, fun h hh => inLoc_of_locF_ne hh, rfl⟩
    have hginv : ∀ h, ∀ k ∈ congr n J, g (h * k) = g h := fun h k hk => by
      simp only [g, map_mul]; exact hf₁inv _ _ (emb_mem_congr hk)
    have hg1 : g 1 ≠ 0 := by
      simp only [g, map_one, f₁]
      rw [locF_apply_of (by rw [Units.val_one]; exact inLoc_one _ _)]
      exact h1
    have hg1v : g 1 = f₀ 1 := by
      simp only [g, map_one, f₁]
      rw [locF_apply_of (by rw [Units.val_one]; exact inLoc_one _ _)]
    obtain ⟨gs, ⟨fs, hfs, hfsL, rfl⟩, hgsinv, hgssupp, hgs1, N', hN'0, hN'⟩ :=
      kirillov hψ n _ hM' J hJ g hg hginv hg1
    obtain ⟨m, hm⟩ := hM.smooth fs hfs
    set m' := max m J
    have hJm : J ≤ m' := le_max_right _ _
    have hm'1 : 1 ≤ m' := le_trans hJ hJm
    have hfsinv : ∀ h, ∀ k ∈ congr (n + 1) m', fs (h * k) = fs h := fun h k hk =>
      hm h k (congr_anti (le_max_left _ _) hk)
    set fss := locF m' fs
    have hfss : fss ∈ M := locF_mem hψ hM hfs m'
    have hfssinv := locF_inv le_rfl hfsinv
    have hfss_emb : ∀ h' : GL (Fin n) ℚ_[p], fss (emb h') = fs (emb h') := fun h' =>
      locF_apply_of (by rw [coe_emb]; exact inLoc_of_lastRow_eq (lastRow_embM _))
    have hunip : ∀ b : Fin n → ℚ_[p],
        Unip ((colU b : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) :=
      fun b => by rw [coe_colU]; exact unip_colM b
    have hsmall : ∀ h' : GL (Fin n) ℚ_[p], ∀ b : Fin n → ℚ_[p],
        (∀ i, ‖b i‖ ≤ (p : ℝ) ^ (-(J : ℤ))) →
        ψ (lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ b) •
          fs (emb h') = fs (emb h') := by
      intro h' b hb
      by_cases hz : fs (emb h') = 0
      · rw [hz, smul_zero]
      obtain ⟨u, k, hu, hk, rfl⟩ := hgssupp h' hz
      rw [Units.val_mul, lastRow_unip_mul hu]
      have hle : ‖lastRow ((k : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ b‖ ≤ 1 :=
        (norm_dot_le _ _ zero_le_one (bnd_pos _).le (norm_lastRow_le hk) hb).trans
          (by rw [one_mul]; exact bnd_le_one J)
      rw [(hψ _).mpr hle, one_smul]
    have key : ∀ h' : GL (Fin n) ℚ_[p], ∀ t ∈ congr (n + 1) J,
        fss (emb h' * t) =
          if InLoc m' ((t : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
          then fs (emb h') else 0 := by
      intro h' t ht
      by_cases htl : InLoc m' ((t : GL (Fin (n + 1)) ℚ_[p]) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
      · simp only [htl, ↓reduceIte]
        set r := lastRow ((t : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
        have hr1 : ‖r (Fin.last n)‖ = 1 := last_ne_zero_of_loc hm'1 htl
        have hrne : r (Fin.last n) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hr1; exact zero_ne_one hr1
        have hℓ : rowU r ∈ congr (n + 1) m' := rowU_mem_congr hm'1 htl
        have hQ := lastRow_mul_rowU_inv hrne
        have hQJ : t * (rowU r)⁻¹ ∈ congr (n + 1) J :=
          (congr (n + 1) J).mul_mem ht (congr_anti hJm ((congr (n + 1) m').inv_mem hℓ))
        have hQdec := eq_colU_emb hQ
        have hA := topGL_mem_congr hQ hQJ
        have hb := topCol_small hQJ
        calc fss (emb h' * t) = fss (emb h' * (t * (rowU r)⁻¹) * rowU r) := by
              rw [mul_assoc, inv_mul_cancel_right]
          _ = fss (emb h' * (t * (rowU r)⁻¹)) := hfssinv _ _ hℓ
          _ = fss (colU ((h' : Matrix (Fin n) (Fin n) ℚ_[p]) *ᵥ topCol (t * (rowU r)⁻¹)) *
                emb (h' * topGL (t * (rowU r)⁻¹))) := by
              conv_lhs => rw [hQdec]
              rw [← mul_assoc, emb_mul_colU, mul_assoc, ← map_mul]
          _ = ψ (lastRow ((h' : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p]) ⬝ᵥ
                topCol (t * (rowU r)⁻¹)) • fs (emb h') := by
              rw [hM.equiv fss hfss _ _ (hunip _), coe_colU, psiN_colM, lastEntry_mulVec,
                hfss_emb, show fs (emb (h' * topGL (t * (rowU r)⁻¹))) = fs (emb h') from
                  hgsinv h' _ hA]
          _ = fs (emb h') := hsmall h' _ hb
      · simp only [htl, ↓reduceIte]
        refine locF_apply_of_not fun hl => htl fun i => ?_
        have := hl i
        rwa [lastRow_emb_mul] at this
    set F := avgF J m' fss
    have hF : F ∈ M := avgF_mem hM.translate hfss J m'
    have hFinv : ∀ h, ∀ k ∈ congr (n + 1) J, F (h * k) = F h := avgF_inv hfssinv
    set T := (Finset.univ.filter fun c : ↥(congr (p := p) (n + 1) J) ⧸
      (congr (n + 1) m').subgroupOf (congr (n + 1) J) =>
        InLoc m' ((((Quotient.out c : ↥(congr (n + 1) J)) : GL (Fin (n + 1)) ℚ_[p])) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])).card
    have hFemb : ∀ h' : GL (Fin n) ℚ_[p], F (emb h') = T • fs (emb h') := by
      intro h'
      simp only [F, avgF]
      rw [Finset.sum_congr rfl fun c _ => key h' _ (Quotient.out c).2, Finset.sum_ite,
        Finset.sum_const, Finset.sum_const_zero, add_zero]
    have hT : T ≠ 0 := by
      obtain ⟨c, hc⟩ := exists_out_mem (p := p) (n + 1) J m'
      refine Finset.card_ne_zero.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact hc.1.inLoc
    refine ⟨F, hF, hFinv, ?_, ?_, T * N', mul_ne_zero hT hN'0, ?_⟩
    · intro h hFh
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hFh
      have hl1 := inLoc_of_locF_ne hc
      have hl2 : InLoc J ((h : GL (Fin (n + 1)) ℚ_[p]) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p]) :=
        (inLoc_mul_iff le_rfl (Quotient.out c).2).mp (hl1.anti hJm)
      set r := lastRow ((h : GL (Fin (n + 1)) ℚ_[p]) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ_[p])
      have hr1 : ‖r (Fin.last n)‖ = 1 := last_ne_zero_of_loc hJ hl2
      have hrne : r (Fin.last n) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hr1; exact zero_ne_one hr1
      have hℓ : rowU r ∈ congr (n + 1) J := rowU_mem_congr hJ hl2
      have hQ := lastRow_mul_rowU_inv hrne
      have hQdec := eq_colU_emb hQ
      set A := topGL (h * (rowU r)⁻¹)
      set b := topCol (h * (rowU r)⁻¹)
      have hFh' : F h = ψ (lastEntry b) • T • fs (emb A) := by
        calc F h = F (h * (rowU r)⁻¹ * rowU r) := by rw [inv_mul_cancel_right]
          _ = F (h * (rowU r)⁻¹) := hFinv _ _ hℓ
          _ = F (colU b * emb A) := by rw [← hQdec]
          _ = _ := by rw [hM.equiv F hF _ _ (hunip _), coe_colU, psiN_colM, hFemb]
      have hA0 : fs (emb A) ≠ 0 := by
        intro hz; apply hFh; rw [hFh', hz, smul_zero, smul_zero]
      obtain ⟨u, k, hu, hk, hAuk⟩ := hgssupp A hA0
      refine ⟨colU b * emb u, emb k * rowU r, ?_, (congr (n + 1) J).mul_mem (emb_mem_congr hk) hℓ,
        ?_⟩
      · rw [Units.val_mul, coe_colU, coe_emb, colM_mul_embM]; exact hu.blk b
      · calc h = h * (rowU r)⁻¹ * rowU r := by rw [inv_mul_cancel_right]
          _ = colU b * emb A * rowU r := by rw [← hQdec]
          _ = _ := by rw [hAuk, map_mul]; simp only [mul_assoc]
    · have h1' := hFemb 1
      have hgs1' : fs (emb 1) ≠ 0 := hgs1
      rw [map_one] at h1' hgs1'
      rw [h1', ← Nat.cast_smul_eq_nsmul ℂ]
      exact smul_ne_zero (by exact_mod_cast hT) hgs1'
    · have h1' := hFemb 1
      have hN'' : fs (emb 1) = N' • g 1 := hN'
      rw [map_one] at h1' hN''
      rw [h1', hN'', hg1v, mul_smul]

end Selberg.Automorphic.Local
