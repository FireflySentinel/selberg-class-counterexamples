module

public import SelbergOrthogonality.Automorphic.Measure.Orbit
public import SelbergOrthogonality.Automorphic.Measure.Lattice
public import SelbergOrthogonality.Automorphic.Measure.ColX
public import SelbergOrthogonality.Automorphic.RS.WhitGlobal

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Topology ENNReal Function Matrix

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce Selberg.Automorphic.RS

variable {n j : ℕ}

def qv (M : ℕ) (k : XI n j → ℤ) : XI n j → ℚ := fun p => ((M * k p : ℤ) : ℚ)

theorem ratR_xG (u : XI n j → ℚ) : ratR n (xG u) = xG fun p => (u p : ℝ) := by
  rw [ratR, xG_map]
  simp only [eq_ratCast]

theorem ratR_xG_qv (M : ℕ) (k : XI n j → ℤ) :
    ratR n (xG (qv M k)) = xG ((M : ℝ) • intVec k) := by
  rw [ratR_xG]
  congr 1
  funext p
  simp [qv, intVec]

theorem exists_int_inv {r : GL (Fin n) ℚ} (hr : UT j (r : Matrix (Fin n) (Fin n) ℚ)) :
    ∃ d : ℕ, 0 < d ∧ ∃ B : Matrix (XI n j) (XI n j) ℤ,
      Cmat (j := j) (ratR n r) * matR B = (d : ℝ) • 1 := by
  set Q := Cmat (j := j) r⁻¹
  set d : ℕ := ∏ p, ∏ q, (Q p q).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun q _ => (Q p q).den_pos
  have hdvd : ∀ p q, (Q p q).den ∣ d := fun p q =>
    (Finset.dvd_prod_of_mem (fun q => (Q p q).den) (Finset.mem_univ q)).trans
      (Finset.dvd_prod_of_mem (fun p => ∏ q, (Q p q).den) (Finset.mem_univ p))
  refine ⟨d, hd, Matrix.of fun p q => (Q p q).num * ((d / (Q p q).den : ℕ) : ℤ), ?_⟩
  have hB : matR (Matrix.of fun p q => (Q p q).num * ((d / (Q p q).den : ℕ) : ℤ)) =
      ((d : ℚ) • Q).map (algebraMap ℚ ℝ) := by
    ext p q
    simp only [matR, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eq_ratCast]
    obtain ⟨c, hc⟩ := hdvd p q
    have hden : ((Q p q).den : ℝ) ≠ 0 := by exact_mod_cast (Q p q).den_nz
    rw [hc, Nat.mul_div_cancel_left _ (Q p q).den_pos]
    push_cast
    rw [Rat.cast_def]
    field_simp
  rw [hB, ratR, Cmat_map, ← Matrix.map_mul, Matrix.mul_smul, Cmat_mul_inv hr]
  ext p q
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_ratCast]
  split_ifs <;> simp

theorem tsum_out_mul {G : Type*} [Group G] (S : Subgroup G) (f : G → ℝ≥0∞) :
    ∑' g, f g = ∑' q : G ⧸ S, ∑' s : S, f (q.out * s) := by
  rw [← (Equiv.ofBijective _ (bijective_out_mul S)).tsum_eq, ENNReal.tsum_prod']
  rfl

def xSub (Γ : Subgroup (GL (Fin n) ℚ)) (j : ℕ) : Subgroup Γ where
  carrier := {γ | ∃ u : XI n j → ℚ, ((γ : Γ) : GL (Fin n) ℚ) = xG u}
  mul_mem' := by
    rintro a b ⟨u, hu⟩ ⟨w, hw⟩
    exact ⟨u + w, by rw [Subgroup.coe_mul, hu, hw, xG_add]⟩
  one_mem' := ⟨0, by rw [xG_zero]; rfl⟩
  inv_mem' := by
    rintro a ⟨u, hu⟩
    exact ⟨-u, by rw [Subgroup.coe_inv, hu, xG_neg]⟩

theorem measurable_xG_smul (a : ℝ) : Measurable fun s : XI n j → ℝ => xG (a • s) :=
  (continuous_xG.comp (continuous_const_smul a)).measurable

theorem measurable_xG_neg_smul (a : ℝ) : Measurable fun s : XI n j → ℝ => xG (-(a • s)) :=
  (continuous_xG.comp (continuous_const_smul a).neg).measurable

theorem core_pu (Γ : Subgroup (GL (Fin n) ℚ)) (hΓ : ∀ δ ∈ Γ, UT j (δ : Matrix (Fin n) (Fin n) ℚ))
    {M : ℕ} (hΛ : ∀ k : XI n j → ℤ, xG (qv M k) ∈ Γ)
    {ψ : GL (Fin n) ℝ → ℝ≥0∞} (hψ : Measurable ψ) (h1 : ∀ y, ∑' δ : Γ, ψ (ratR n δ * y) = 1)
    (y : GL (Fin n) ℝ) :
    ∑' δ : Γ, ∫⁻ s in cubeI (XI n j), ψ (xG (-((M : ℝ) • s)) * (ratR n δ * y)) = 1 := by
  set S := xSub Γ j
  have hS : ∀ γ : S, ∃ u : XI n j → ℚ, (((γ : Γ) : GL (Fin n) ℚ)) = xG u := fun γ => γ.2
  have hcomm : ∀ (γ : S) (w : XI n j → ℝ), xG w * ratR n ((γ : Γ) : GL (Fin n) ℚ) =
      ratR n ((γ : Γ) : GL (Fin n) ℚ) * xG w := by
    intro γ w
    obtain ⟨u, hu⟩ := hS γ
    rw [hu, ratR_xG, xG_comm]
  have hmeasS : ∀ (z : GL (Fin n) ℝ) (w : GL (Fin n) ℝ),
      Measurable fun t : XI n j → ℝ => ψ (z * (xG (-((M : ℝ) • t)) * w)) := fun z w =>
    hψ.comp (((measurable_xG_neg_smul _).mul_const w).const_mul z)
  have hcQ : Countable (Γ ⧸ S) := QuotientGroup.mk_surjective.countable
  rw [tsum_out_mul S]
  have key : ∀ q : Γ ⧸ S, ∑' γ : S, ∫⁻ s in cubeI (XI n j),
      ψ (xG (-((M : ℝ) • s)) * (ratR n (((q.out * γ : Γ)) : GL (Fin n) ℚ) * y)) =
      ∫⁻ s in cubeI (XI n j), ∑' γ : S,
        ψ (ratR n (((q.out * γ : Γ)) : GL (Fin n) ℚ) * (xG (-((M : ℝ) • s)) * y)) := by
    intro q
    set r : GL (Fin n) ℚ := ((q.out : Γ) : GL (Fin n) ℚ)
    have hr : UT j (r : Matrix (Fin n) (Fin n) ℚ) := hΓ _ q.out.2
    have hrR : UT j ((ratR n r : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := UT_map _ hr
    set C := Cmat (j := j) (ratR n r)
    set Φ : (XI n j → ℝ) → ℝ≥0∞ := fun t => ∑' γ : S,
      ψ (ratR n r * ratR n ((γ : Γ) : GL (Fin n) ℚ) * (xG (-((M : ℝ) • t)) * y))
    have hΦm : Measurable Φ := Measurable.tsum fun γ => hmeasS _ y
    have hpt : ∀ (s : XI n j → ℝ) (γ : S),
        ψ (xG (-((M : ℝ) • s)) * (ratR n (((q.out * γ : Γ)) : GL (Fin n) ℚ) * y)) =
        ψ (ratR n r * ratR n ((γ : Γ) : GL (Fin n) ℚ) * (xG (-((M : ℝ) • (C *ᵥ s))) * y)) := by
      intro s γ
      congr 1
      rw [Subgroup.coe_mul, map_mul, ← mul_assoc, ← mul_assoc, xG_mul hrR, Matrix.mulVec_neg,
        Matrix.mulVec_smul, mul_assoc (ratR n r), hcomm, mul_assoc, mul_assoc, mul_assoc]
    have hshift : ∀ t w, (∃ γ₀ : S, ratR n ((γ₀ : Γ) : GL (Fin n) ℚ) = xG (-((M : ℝ) • w))) →
        Φ (t + w) = Φ t := by
      rintro t w ⟨γ₀, hγ₀⟩
      have e : ∀ γ : S, ψ (ratR n r * ratR n ((γ : Γ) : GL (Fin n) ℚ) *
          (xG (-((M : ℝ) • (t + w))) * y)) = ψ (ratR n r * ratR n (((γ * γ₀ : S) : Γ) : GL (Fin n) ℚ) *
          (xG (-((M : ℝ) • t)) * y)) := by
        intro γ
        congr 1
        rw [smul_add, neg_add, add_comm, xG_add, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, hγ₀]
        group
      simp only [Φ, e]
      exact (Equiv.mulRight γ₀).tsum_eq fun γ => ψ (ratR n r * ratR n ((γ : Γ) : GL (Fin n) ℚ) *
        (xG (-((M : ℝ) • t)) * y))
    have hP1 : ∀ t k, Φ (t + intVec k) = Φ t := by
      intro t k
      refine hshift t _ ⟨⟨⟨xG (qv M (-k)), hΛ (-k)⟩, ⟨qv M (-k), rfl⟩⟩, ?_⟩
      rw [ratR_xG_qv, intVec_neg, smul_neg]
    have hP2 : ∀ t k, Φ (t + C *ᵥ intVec k) = Φ t := by
      intro t k
      have hmem : r⁻¹ * xG (qv M (-k)) * r ∈ Γ :=
        Γ.mul_mem (Γ.mul_mem (Γ.inv_mem q.out.2) (hΛ _)) q.out.2
      refine hshift t _ ⟨⟨⟨r⁻¹ * xG (qv M (-k)) * r, hmem⟩, ⟨Cmat r *ᵥ qv M (-k), conj_xG hr _⟩⟩, ?_⟩
      show ratR n (r⁻¹ * xG (qv M (-k)) * r) = _
      rw [map_mul, map_mul, map_inv, ratR_xG_qv, conj_xG hrR, intVec_neg, smul_neg,
        Matrix.mulVec_neg, Matrix.mulVec_smul]
    obtain ⟨d, hd, B, hB⟩ := exists_int_inv (j := j) hr
    have hL := lintegral_cubeI_lattice hΦm (L := C) (B := B) (K := d)
      (by exact_mod_cast hd.ne') hB hP2
    have hK := lintegral_cubeI_smul_mul hΦm (a := 1) one_ne_zero hd
      (fun s k => by rw [one_smul, hP1])
    rw [one_mul] at hK
    simp only [one_smul] at hK
    refine (lintegral_tsum (μ := volume.restrict (cubeI (XI n j)))
      (f := fun (γ : S) s => ψ (xG (-((M : ℝ) • s)) * (ratR n (((q.out * γ : Γ)) : GL (Fin n) ℚ) * y)))
      fun γ => (hψ.comp ((measurable_xG_neg_smul _).mul_const _)).aemeasurable).symm.trans ?_
    refine (lintegral_congr fun s => tsum_congr fun γ => hpt s γ).trans ?_
    refine hL.trans (hK.symm.trans ?_)
    refine lintegral_congr fun s => tsum_congr fun γ => ?_
    rw [Subgroup.coe_mul, map_mul]
  simp only [key]
  rw [← lintegral_tsum (μ := volume.restrict (cubeI (XI n j)))
    (f := fun (q : Γ ⧸ S) s => ∑' γ : S,
      ψ (ratR n (((q.out * γ : Γ)) : GL (Fin n) ℚ) * (xG (-((M : ℝ) • s)) * y)))
    fun q => (Measurable.tsum fun γ => hmeasS _ y).aemeasurable]
  have h2 : ∀ s : XI n j → ℝ, ∑' q : Γ ⧸ S, ∑' γ : S,
      ψ (ratR n (((q.out * γ : Γ)) : GL (Fin n) ℚ) * (xG (-((M : ℝ) • s)) * y)) = 1 := by
    intro s
    rw [← tsum_out_mul S (fun δ : Γ => ψ (ratR n δ * (xG (-((M : ℝ) • s)) * y))), h1]
  simp only [h2, setLIntegral_const, one_mul, volume_cubeI]

theorem lintegral_avg_mul {f ψ : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f) (hψ : Measurable ψ)
    (a : ℝ) :
    ∫⁻ y, (∫⁻ s in cubeI (XI n j), f (xG (a • s) * y)) * ψ y ∂haarR n =
      ∫⁻ y, f y * (∫⁻ s in cubeI (XI n j), ψ (xG (-(a • s)) * y)) ∂haarR n := by
  have hm1 : Measurable fun p : GL (Fin n) ℝ × (XI n j → ℝ) => f (xG (a • p.2) * p.1) * ψ p.1 :=
    (hf.comp (((measurable_xG_smul a).comp measurable_snd).mul measurable_fst)).mul
      (hψ.comp measurable_fst)
  have hm2 : Measurable fun p : GL (Fin n) ℝ × (XI n j → ℝ) => f p.1 * ψ (xG (-(a • p.2)) * p.1) :=
    (hf.comp measurable_fst).mul
      (hψ.comp (((measurable_xG_neg_smul a).comp measurable_snd).mul measurable_fst))
  calc ∫⁻ y, (∫⁻ s in cubeI (XI n j), f (xG (a • s) * y)) * ψ y ∂haarR n
      = ∫⁻ y, (∫⁻ s in cubeI (XI n j), f (xG (a • s) * y) * ψ y) ∂haarR n :=
        lintegral_congr fun y => (lintegral_mul_const _
          (hf.comp ((measurable_xG_smul a).mul_const y))).symm
    _ = ∫⁻ s in cubeI (XI n j), (∫⁻ y, f (xG (a • s) * y) * ψ y ∂haarR n) :=
        lintegral_lintegral_swap (f := fun y s => f (xG (a • s) * y) * ψ y) hm1.aemeasurable
    _ = ∫⁻ s in cubeI (XI n j), (∫⁻ y, f y * ψ (xG (-(a • s)) * y) ∂haarR n) := by
        refine lintegral_congr fun s => ?_
        refine (lintegral_congr fun y => ?_).trans
          (lintegral_mul_left_eq_self (μ := haarR n) (fun y => f y * ψ (xG (-(a • s)) * y))
            (xG (a • s)))
        simp only [← mul_assoc, ← xG_add, neg_add_cancel, xG_zero, one_mul]
    _ = ∫⁻ y, (∫⁻ s in cubeI (XI n j), f y * ψ (xG (-(a • s)) * y)) ∂haarR n :=
        lintegral_lintegral_swap (f := fun s y => f y * ψ (xG (-(a • s)) * y))
          (hm2.comp measurable_swap).aemeasurable
    _ = ∫⁻ y, f y * (∫⁻ s in cubeI (XI n j), ψ (xG (-(a • s)) * y)) ∂haarR n :=
        lintegral_congr fun y => lintegral_const_mul _
          (hψ.comp ((measurable_xG_neg_smul a).mul_const y))

theorem lintegral_orbit (Γ : Subgroup (GL (Fin n) ℚ))
    (hΓ : ∀ δ ∈ Γ, UT j (δ : Matrix (Fin n) (Fin n) ℚ)) {M : ℕ}
    (hΛ : ∀ k : XI n j → ℤ, xG (qv M k) ∈ Γ) {f ψ : GL (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f)
    (hψ : Measurable ψ) (hfΓ : ∀ δ ∈ Γ, ∀ y, f (ratR n δ * y) = f y)
    (h1 : ∀ y, ∑' δ : Γ, ψ (ratR n δ * y) = 1) :
    ∫⁻ y, (∫⁻ s in cubeI (XI n j), f (xG ((M : ℝ) • s) * y)) * ψ y ∂haarR n =
      ∫⁻ y, f y * ψ y ∂haarR n := by
  rw [lintegral_avg_mul hf hψ]
  have hA : Measurable fun y => ∫⁻ s in cubeI (XI n j), ψ (xG (-((M : ℝ) • s)) * y) :=
    (hψ.comp (((measurable_xG_neg_smul _).comp measurable_snd).mul measurable_fst)).lintegral_prod_right'
  exact lintegral_mul_pu Γ hf hA hψ hfΓ (core_pu Γ hΓ hΛ hψ h1) h1

theorem conj_mem_U {U₀ : Subgroup (GL (Fin n) FiniteAdeles)} {h : GL (Fin n) FiniteAdeles} {M : ℕ}
    (hMU : ∀ (i : ℕ) (k : Fin n → ℤ), h⁻¹ * colGL i (intAf k M) * h ∈ U₀) (k : XI n j → ℤ) :
    h⁻¹ * ratGL n (xG (qv M k)) * h ∈ U₀ := by
  rw [ratGL, xG_map]
  refine xG_induction (P := fun g => h⁻¹ * g * h ∈ U₀) _ (by simp [U₀.one_mem]) ?_
  intro c g hg
  have e : extC (fun p => algebraMap ℚ FiniteAdeles (qv M k p)) c =
      intAf (fun r => if hr : (r : ℕ) < j then k (⟨r, hr⟩, c) else 0) M := by
    funext r
    simp only [extC, intAf, qv, map_intCast]
    split_ifs <;> simp
  rw [e, show h⁻¹ * (colGL ((c : Fin n) : ℕ) (intAf (fun r => if hr : (r : ℕ) < j then
    k (⟨r, hr⟩, c) else 0) M) * g) * h = (h⁻¹ * colGL ((c : Fin n) : ℕ) (intAf (fun r =>
    if hr : (r : ℕ) < j then k (⟨r, hr⟩, c) else 0) M) * h) * (h⁻¹ * g * h) by group]
  exact U₀.mul_mem (hMU _ _) hg

theorem xG_mem_of {H : Subgroup (GL (Fin n) ℚ)} (hX : ∀ i, j ≤ i → ∀ q : Fin n → ℚ, colGL i q ∈ H)
    (v : XI n j → ℚ) : xG v ∈ H :=
  xG_induction (P := (· ∈ H)) v H.one_mem fun c _ hg => H.mul_mem (hX _ c.2 _) hg

theorem xG_mem_stabO {H : Subgroup (GL (Fin n) ℚ)} (hX : ∀ i, j ≤ i → ∀ q : Fin n → ℚ, colGL i q ∈ H)
    {U₀ : Subgroup (GL (Fin n) FiniteAdeles)} {h : GL (Fin n) FiniteAdeles} {M : ℕ}
    (hMU : ∀ (i : ℕ) (k : Fin n → ℤ), h⁻¹ * colGL i (intAf k M) * h ∈ U₀) (k : XI n j → ℤ) :
    xG (qv M k) ∈ stabO H U₀ h :=
  mem_stabO.mpr ⟨xG_mem_of hX _, by simpa only [mul_assoc] using conj_mem_U (j := j) hMU k⟩

theorem F_stab {H : Subgroup (GL (Fin n) ℚ)} {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    {F : AdelicGL n → ℝ≥0∞} (hFH : ∀ γ ∈ H, ∀ x, F (γ • x) = F x)
    (hFU : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h)) {h : GL (Fin n) FiniteAdeles}
    {δ : GL (Fin n) ℚ} (hδ : δ ∈ stabO H U₀ h) (y : GL (Fin n) ℝ) :
    F (ratR n δ * y, h) = F (y, h) := by
  obtain ⟨hδH, hδU⟩ := mem_stabO.mp hδ
  have e := hFH δ hδH (y, h)
  rw [smul_mk, show ratGL n δ * h = h * (h⁻¹ * (ratGL n δ * h)) by group, hFU _ _ _ hδU] at e
  exact e

def avgX (j : ℕ) (M : GL (Fin n) FiniteAdeles → ℕ) (F : AdelicGL n → ℝ≥0∞) (x : AdelicGL n) :
    ℝ≥0∞ :=
  ∫⁻ s in cubeI (XI n j), F (xG ((M x.2 : ℝ) • s) * x.1, x.2)

theorem measurable_avgX {M : GL (Fin n) FiniteAdeles → ℕ} {F : AdelicGL n → ℝ≥0∞}
    (hF : Measurable F) (hMm : Measurable fun h => (M h : ℝ)) : Measurable (avgX j M F) := by
  have : Measurable fun p : AdelicGL n × (XI n j → ℝ) =>
      F (xG ((M p.1.2 : ℝ) • p.2) * p.1.1, p.1.2) :=
    hF.comp (((continuous_xG.measurable.comp (continuous_smul.measurable.comp
      ((hMm.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).mul
      (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  exact this.lintegral_prod_right'

theorem avgX_mul {U₀ : Subgroup (GL (Fin n) FiniteAdeles)} {M : GL (Fin n) FiniteAdeles → ℕ}
    (hMinv : ∀ h, ∀ u ∈ U₀, M (h * u) = M h) {F : AdelicGL n → ℝ≥0∞}
    (hFU : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h)) (y : GL (Fin n) ℝ)
    (h : GL (Fin n) FiniteAdeles) {u : GL (Fin n) FiniteAdeles} (hu : u ∈ U₀) :
    avgX j M F (y, h * u) = avgX j M F (y, h) := by
  simp only [avgX, hMinv h u hu]
  exact lintegral_congr fun s => hFU _ _ _ hu

theorem avgX_smul {H : Subgroup (GL (Fin n) ℚ)} (hH : H ≤ Hj j)
    (hX : ∀ i, j ≤ i → ∀ q : Fin n → ℚ, colGL i q ∈ H) {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    {M : GL (Fin n) FiniteAdeles → ℕ} (hM : ∀ h, 0 < M h)
    (hMU : ∀ h (i : ℕ) (k : Fin n → ℤ), h⁻¹ * colGL i (intAf k (M h)) * h ∈ U₀)
    {F : AdelicGL n → ℝ≥0∞} (hF : Measurable F) (hFH : ∀ γ ∈ H, ∀ x, F (γ • x) = F x)
    (hFU : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h)) {γ : GL (Fin n) ℚ} (hγ : γ ∈ H)
    (x : AdelicGL n) : avgX j M F (γ • x) = avgX j M F x := by
  obtain ⟨y, h⟩ := x
  have hr : UT j (γ : Matrix (Fin n) (Fin n) ℚ) := mem_Hj.mp (hH hγ)
  have hrR : UT j ((ratR n γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := UT_map _ hr
  set C := Cmat (j := j) (ratR n γ)
  set M' := M (ratGL n γ * h)
  set g : (XI n j → ℝ) → ℝ≥0∞ := fun u => F (xG u * y, h)
  have hg : Measurable g := hF.comp ((continuous_xG.measurable.mul_const y).prodMk measurable_const)
  have h1 : avgX j M F (γ • (y, h)) = ∫⁻ s in cubeI (XI n j), g (((M' : ℝ) • C) *ᵥ s) := by
    simp only [avgX, smul_mk]
    refine lintegral_congr fun s => ?_
    have e : xG ((M' : ℝ) • s) * (ratR n γ * y) = ratR n γ * (xG (((M' : ℝ) • C) *ᵥ s) * y) := by
      rw [← mul_assoc, xG_mul hrR, Matrix.smul_mulVec, Matrix.mulVec_smul, mul_assoc]
    rw [e]
    have := hFH γ hγ (xG (((M' : ℝ) • C) *ᵥ s) * y, h)
    rw [smul_mk] at this
    exact this
  have hper1 : ∀ s k, g (s + (M h : ℝ) • intVec k) = g s := by
    intro s k
    simp only [g]
    rw [add_comm, xG_add, ← ratR_xG_qv, mul_assoc]
    exact F_stab hFH hFU (xG_mem_stabO hX (hMU h) k) _
  have hper2 : ∀ s k, g (s + ((M' : ℝ) • C) *ᵥ intVec k) = g s := by
    intro s k
    simp only [g]
    have hδ : γ⁻¹ * xG (qv M' k) * γ ∈ stabO H U₀ h := by
      refine mem_stabO.mpr ⟨H.mul_mem (H.mul_mem (H.inv_mem hγ) (xG_mem_of hX _)) hγ, ?_⟩
      have := conj_mem_U (j := j) (hMU (ratGL n γ * h)) k
      rw [show h⁻¹ * (ratGL n (γ⁻¹ * xG (qv M' k) * γ) * h) =
        (ratGL n γ * h)⁻¹ * ratGL n (xG (qv M' k)) * (ratGL n γ * h) by
          simp only [map_mul, map_inv]; group]
      exact this
    have e : xG (((M' : ℝ) • C) *ᵥ intVec k) = ratR n (γ⁻¹ * xG (qv M' k) * γ) := by
      rw [map_mul, map_mul, map_inv, ratR_xG_qv, conj_xG hrR, Matrix.smul_mulVec, Matrix.mulVec_smul]
    rw [add_comm, xG_add, e, mul_assoc]
    exact F_stab hFH hFU hδ _
  obtain ⟨d, hd, B, hB⟩ := exists_int_inv (j := j) hr
  have hM' : 0 < M' := hM _
  have hLB : ((M' : ℝ) • C) * matR ((M h : ℤ) • B) = ((M' : ℝ) * (M h) * d) • 1 := by
    have : matR ((M h : ℤ) • B) = (M h : ℝ) • matR B := by
      ext p q
      simp only [matR, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
    rw [this, Matrix.smul_mul, Matrix.mul_smul, hB, smul_smul, smul_smul]
  have hL := lintegral_cubeI_lattice hg (by have := hM h; positivity) hLB hper2
  have hK2 := lintegral_cubeI_smul_mul hg (a := (M h : ℝ)) (by exact_mod_cast (hM h).ne')
    (m := M' * d) (Nat.mul_pos hM' hd) hper1
  rw [h1, hL]
  show _ = ∫⁻ s in cubeI (XI n j), g ((M h : ℝ) • s)
  rw [hK2]
  refine lintegral_congr fun s => ?_
  congr 2
  push_cast
  ring

theorem lintegral_fundH_avgX (H : Subgroup (GL (Fin n) ℚ)) (hH : H ≤ Hj j)
    (hX : ∀ i, j ≤ i → ∀ q : Fin n → ℚ, colGL i q ∈ H) {U₀ : Subgroup (GL (Fin n) FiniteAdeles)}
    (hU : IsOpen (U₀ : Set (GL (Fin n) FiniteAdeles))) (hUK : U₀ ≤ Kf n)
    {M : GL (Fin n) FiniteAdeles → ℕ} (hM : ∀ h, 0 < M h)
    (hMU : ∀ h (i : ℕ) (k : Fin n → ℤ), h⁻¹ * colGL i (intAf k (M h)) * h ∈ U₀)
    (hMinv : ∀ h, ∀ u ∈ U₀, M (h * u) = M h) (hMm : Measurable fun h => (M h : ℝ))
    {F : AdelicGL n → ℝ≥0∞} (hF : Measurable F) (hFH : ∀ γ ∈ H, ∀ x, F (γ • x) = F x)
    (hFU : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h)) :
    ∫⁻ x in fundH H, avgX j M F x ∂haarA n = ∫⁻ x in fundH H, F x ∂haarA n := by
  rw [lintegral_fundH_eq_tsum_orb H hU hUK (measurable_avgX hF hMm)
    (fun γ hγ x => avgX_smul hH hX hM hMU hF hFH hFU hγ x)
    (fun y h u hu => avgX_mul hMinv hFU y h hu), lintegral_fundH_eq_tsum_orb H hU hUK hF hFH hFU]
  congr 1
  refine tsum_congr fun ω => ?_
  exact lintegral_orbit (stabO H U₀ (orbRep ω)) (fun δ hδ => mem_Hj.mp (hH (mem_stabO.mp hδ).1))
    (fun k => xG_mem_stabO hX (hMU _) k) (hF.comp (measurable_id.prodMk measurable_const))
    (measurable_psiO H U₀ _) (fun δ hδ y => F_stab hFH hFU hδ y) (tsum_psiO H hUK _)

def padV (j : ℕ) (w : {r : Fin n // (r : ℕ) < j} → ℝ) : Fin n → ℝ :=
  fun r => if hr : (r : ℕ) < j then w ⟨r, hr⟩ else 0

theorem avgX_eq_col (hjn : j < n) {F : AdelicGL n → ℝ≥0∞} (hF : Measurable F)
    (hR : ∀ c, j < c → c < n → ∀ (a : Fin n → ℝ) x, F (colGL c a * x.1, x.2) = F x)
    (M : GL (Fin n) FiniteAdeles → ℕ) (x : AdelicGL n) :
    avgX j M F x = ∫⁻ t in cubeI (Fin n), F (colGL j ((M x.2 : ℝ) • t) * x.1, x.2) := by
  obtain ⟨y, h⟩ := x
  set cj : {c : Fin n // j ≤ (c : ℕ)} := ⟨⟨j, hjn⟩, le_rfl⟩
  have hinv : ∀ (v : XI n j → ℝ) z, F (xG v * z, h) = F (colGL j (extC v cj) * z, h) := by
    intro v z
    set rest := colPart v (Finset.univ.erase cj)
    have hv : xG v = xG rest * colGL j (extC v cj) := by
      rw [show colGL j (extC v cj) = xG (colPart v {cj}) from (xG_colPart_single v cj).symm,
        ← xG_add]
      congr 1
      funext p
      simp only [rest, colPart, Pi.add_apply, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_singleton]
      by_cases hp : p.2 = cj <;> simp [hp]
    rw [hv, mul_assoc]
    refine xG_induction (P := fun g => ∀ w, F (g * w, h) = F (w, h)) rest
      (fun w => by rw [one_mul]) ?_ _
    intro c g hg w
    rw [mul_assoc]
    by_cases hc : c = cj
    · have : extC rest c = 0 := by
        subst hc
        funext r
        simp [extC, rest, colPart]
      rw [this, colGL_zero, one_mul, hg]
    · have hc' : j < ((c : Fin n) : ℕ) :=
        lt_of_le_of_ne c.2 (fun e => hc (Subtype.ext (Fin.ext e.symm)))
      exact (hR _ hc' (c : Fin n).2 _ (g * w, h)).trans (hg w)
  set Ψ : ({r : Fin n // (r : ℕ) < j} → ℝ) → ℝ≥0∞ :=
    fun w => F (colGL j ((M h : ℝ) • padV j w) * y, h)
  have hpad : Continuous (padV (n := n) j) := continuous_pi fun r => by
    show Continuous fun w : {r : Fin n // (r : ℕ) < j} → ℝ => if hr : (r : ℕ) < j then w ⟨r, hr⟩ else 0
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hΨ : Measurable Ψ := hF.comp ((((continuous_colGL j).comp
    ((continuous_const_smul _).comp hpad)).measurable.mul_const y).prodMk measurable_const)
  have e1 : ∀ s : XI n j → ℝ, F (xG ((M h : ℝ) • s) * y, h) = Ψ fun r => s (r, cj) := by
    intro s
    rw [hinv]
    simp only [Ψ]
    congr 3
    congr 1
    funext r
    simp only [extC, padV, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have e2 : ∀ t : Fin n → ℝ, F (colGL j ((M h : ℝ) • t) * y, h) = Ψ fun r => t r.1 := by
    intro t
    simp only [Ψ]
    rw [← colGL_mask]
    congr 3
    congr 1
    funext r
    simp only [mask, padV, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [avgX, e1, e2]
  rw [lintegral_cubeI_comp (σ := fun r => (r, cj)) (fun a b e => (Prod.ext_iff.mp e).1) hΨ,
    lintegral_cubeI_comp (σ := Subtype.val) Subtype.val_injective hΨ]

theorem lintegral_fundH_colAvg {H : Subgroup (GL (Fin n) ℚ)} (hH : H ≤ Hj j)
    (hX : ∀ i, j ≤ i → ∀ q : Fin n → ℚ, colGL i q ∈ H) (hjn : j < n) {F A : AdelicGL n → ℝ≥0∞}
    (hF : Measurable F) (hFH : ∀ γ ∈ H, ∀ x, F (γ • x) = F x)
    (hR : ∀ c, j < c → c < n → ∀ (a : Fin n → ℝ) x, F (colGL c a * x.1, x.2) = F x)
    (hU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, F (x.1, x.2 * u) = F x)
    (havg : ∀ x, ∃ M : ℕ, 0 < M ∧
      (∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y, x.2) = F (y, x.2)) ∧
      ∫⁻ t : UnitAddTorus (Fin n), F (colGL j ((M : ℝ) • Cusp.liftT t) * x.1, x.2) = A x) :
    ∫⁻ x in fundH H, F x ∂haarA n = ∫⁻ x in fundH H, A x ∂haarA n := by
  obtain ⟨U, hUo, hFU'⟩ := hU
  set U₀ : Subgroup (GL (Fin n) FiniteAdeles) := U ⊓ Kf n
  have hU₀ : IsOpen (U₀ : Set (GL (Fin n) FiniteAdeles)) := hUo.inter isOpen_Kf
  have hUK : U₀ ≤ Kf n := inf_le_right
  have hFU : ∀ y h, ∀ u ∈ U₀, F (y, h * u) = F (y, h) := fun y h u hu => hFU' (y, h) u hu.1
  have hP := fun c : GL (Fin n) FiniteAdeles ⧸ U₀ => exists_colPeriod U₀ hU₀ c.out
  set M₀ : GL (Fin n) FiniteAdeles ⧸ U₀ → ℕ := fun c => (hP c).choose
  set M : GL (Fin n) FiniteAdeles → ℕ := fun h => M₀ (h : GL (Fin n) FiniteAdeles ⧸ U₀)
  have hM : ∀ h, 0 < M h := fun h => (hP _).choose_spec.1
  have hMU : ∀ h (i : ℕ) (k : Fin n → ℤ), h⁻¹ * colGL i (intAf k (M h)) * h ∈ U₀ := by
    intro h i k
    have h0 := (hP (h : GL (Fin n) FiniteAdeles ⧸ U₀)).choose_spec.2 i k
    have h1 := out_mem_iff (U₀ := U₀) h
    set o := (h : GL (Fin n) FiniteAdeles ⧸ U₀).out
    rw [show h⁻¹ * colGL i (intAf k (M h)) * h =
      (h⁻¹ * o) * (o⁻¹ * colGL i (intAf k (M h)) * o) * (h⁻¹ * o)⁻¹ by group]
    exact U₀.mul_mem (U₀.mul_mem h1 h0) (U₀.inv_mem h1)
  have hMinv : ∀ h, ∀ u ∈ U₀, M (h * u) = M h := by
    intro h u hu
    simp only [M]
    congr 1
    exact QuotientGroup.eq.mpr (by simpa [_root_.mul_inv_rev] using U₀.inv_mem hu)
  have hMm : Measurable fun h => (M h : ℝ) := by
    have := QuotientGroup.discreteTopology hU₀
    exact ((continuous_of_discreteTopology (f := fun c : GL (Fin n) FiniteAdeles ⧸ U₀ =>
      (M₀ c : ℝ))).comp QuotientGroup.continuous_mk).measurable
  rw [← lintegral_fundH_avgX H hH hX hU₀ hUK hM hMU hMinv hMm hF hFH hFU]
  refine setLIntegral_congr_fun (measurableSet_fundH H) fun x _ => ?_
  obtain ⟨Mx, hMx, hperx, hAx⟩ := havg x
  rw [avgX_eq_col hjn hF hR, ← hAx]
  set g' : (Fin n → ℝ) → ℝ≥0∞ := fun t => F (colGL j t * x.1, x.2)
  have hg' : Measurable g' :=
    hF.comp (((continuous_colGL j).measurable.mul_const _).prodMk measurable_const)
  have hp1 : ∀ s k, g' (s + (M x.2 : ℝ) • intVec k) = g' s := by
    intro s k
    simp only [g']
    rw [add_comm, ← colGL_mul, mul_assoc]
    have e : colGL j ((M x.2 : ℝ) • intVec k) =
        ratR n (colGL j (fun r => ((M x.2 * k r : ℤ) : ℚ))) := by
      rw [ratR, colGL_map]
      congr 1
      funext r
      simp [intVec]
    have hδ : colGL j (fun r => ((M x.2 * k r : ℤ) : ℚ)) ∈ stabO H U₀ x.2 := by
      refine mem_stabO.mpr ⟨hX j le_rfl _, ?_⟩
      have := hMU x.2 j k
      rw [ratGL, colGL_map, ← mul_assoc]
      convert this using 3
      congr 1
      funext r
      simp [intAf, map_intCast]
    rw [e]
    exact F_stab hFH hFU hδ _
  have hp2 : ∀ s k, g' (s + (Mx : ℝ) • intVec k) = g' s := by
    intro s k
    simp only [g']
    rw [add_comm, ← colGL_mul, mul_assoc]
    exact hperx k _
  rw [lintegral_torus_eq_cubeI (G := fun t => g' ((Mx : ℝ) • t))
    (hg'.comp (measurable_const_smul _)) (fun t k => by simp only [smul_add]; exact hp2 _ _)]
  exact lintegral_cubeI_smul_eq hg' (hM _) hMx hp1 hp2

theorem lintegral_fundH_haar1 (H : Subgroup (GL (Fin n) ℚ)) {F : AdelicGL n → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in fundH H, F x ∂haar1 n =
      ∫⁻ x in fundH H, (band n).indicator (fun x => F (toOne x)) x ∂haarA n := by
  have hS := measurableSet_fundH H
  calc ∫⁻ x in fundH H, F x ∂haar1 n
      = ∫⁻ x, (fundH H).indicator F x ∂haar1 n := (lintegral_indicator hS _).symm
    _ = ∫⁻ x in band n, (fundH H).indicator F (toOne x) ∂haarA n := by
        rw [haar1, lintegral_map (hF.indicator hS) measurable_toOne]
    _ = ∫⁻ x, (band n).indicator (fun x => (fundH H).indicator F (toOne x)) x ∂haarA n :=
        (lintegral_indicator measurableSet_band _).symm
    _ = ∫⁻ x, (fundH H).indicator ((band n).indicator fun x => F (toOne x)) x ∂haarA n := by
        refine lintegral_congr fun x => ?_
        have hmem : toOne x ∈ fundH H ↔ x ∈ fundH H := scal_mem_fundH_iff H (scalar_pos x) x.1 x.2
        by_cases hb : x ∈ band n <;> by_cases hx : x ∈ fundH H <;>
          simp [Set.indicator, hb, hx, hmem]
    _ = _ := lintegral_indicator hS _

theorem det_colGL_real (c : ℕ) (a : Fin n → ℝ) :
    ((colGL c a : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  rw [coe_colGL, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    have hn : ¬((i : ℕ) = c ∧ (i : ℕ) < c) := fun h => by omega
    simp [colM, colN, hn]
  · intro r s hrs
    have hrs' : s < r := hrs
    have : ¬((s : ℕ) = c ∧ (r : ℕ) < c) := fun h => by have := Fin.lt_def.mp hrs'; omega
    simp [colM, colN, this, Matrix.one_apply_ne (ne_of_gt hrs')]

theorem adNorm_toOne_mul {g : GL (Fin n) ℝ} (hg : |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1)
    (x : AdelicGL n) :
    adNorm ((g * x.1, x.2) : AdelicGL n) = adNorm x ∧
      toOne ((g * x.1, x.2) : AdelicGL n) = (g * (toOne x).1, x.2) := by
  have e : ((g * x.1, x.2) : AdelicGL n) = ((g, 1) : AdelicGL n) * x := Prod.ext rfl (one_mul _).symm
  have h1 : adNorm ((g, 1) : AdelicGL n) = 1 := by
    rw [adNorm_of_mem_Kf (show ((g, 1) : AdelicGL n).2 ∈ Kf n from (Kf n).one_mem)]
    exact hg
  refine ⟨by rw [e, adNorm_mul, h1, one_mul], ?_⟩
  rw [e, toOne_mul h1]
  exact Prod.ext rfl (one_mul _)

theorem lintegral_fundH_colAvg_haar1 {H : Subgroup (GL (Fin n) ℚ)} (hH : H ≤ Hj j)
    (hX : ∀ i, j ≤ i → ∀ q : Fin n → ℚ, colGL i q ∈ H) (hjn : j < n) {F A : AdelicGL n → ℝ≥0∞}
    (hF : Measurable F) (hA : Measurable A) (hFH : ∀ γ ∈ H, ∀ x, F (γ • x) = F x)
    (hR : ∀ c, j < c → c < n → ∀ (a : Fin n → ℝ) x, F (colGL c a * x.1, x.2) = F x)
    (hU : ∃ U : Subgroup (GL (Fin n) FiniteAdeles), IsOpen (U : Set (GL (Fin n) FiniteAdeles)) ∧
      ∀ x, ∀ u ∈ U, F (x.1, x.2 * u) = F x)
    (havg : ∀ x, ∃ M : ℕ, 0 < M ∧
      (∀ (k : Fin n → ℤ) y, F (colGL j ((M : ℝ) • intV k) * y, x.2) = F (y, x.2)) ∧
      ∫⁻ t : UnitAddTorus (Fin n), F (colGL j ((M : ℝ) • Cusp.liftT t) * x.1, x.2) = A x) :
    ∫⁻ x in fundH H, F x ∂haar1 n = ∫⁻ x in fundH H, A x ∂haar1 n := by
  rw [lintegral_fundH_haar1 H hF, lintegral_fundH_haar1 H hA]
  set F' : AdelicGL n → ℝ≥0∞ := (band n).indicator fun x => F (toOne x) with hF'
  set A' : AdelicGL n → ℝ≥0∞ := (band n).indicator fun x => A (toOne x) with hA'
  have hdet : ∀ c (a : Fin n → ℝ), |((colGL c a : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1 :=
    fun c a => by rw [det_colGL_real, abs_one]
  refine lintegral_fundH_colAvg hH hX hjn ((hF.comp measurable_toOne).indicator measurableSet_band)
    ?_ ?_ ?_ ?_
  · intro γ hγ x
    have h1 : adNorm (γ • x) = adNorm x := by
      rw [Selberg.Automorphic.Measure.smul_def, adNorm_mul, adNorm_rationalPoint, one_mul]
    have h2 : toOne (γ • x) = γ • toOne x := by
      rw [Selberg.Automorphic.Measure.smul_def, Selberg.Automorphic.Measure.smul_def,
        toOne_mul (adNorm_rationalPoint γ)]
    simp only [hF', Set.indicator, band, Set.mem_preimage, h1, h2, hFH γ hγ]
  · intro c hc hcn a x
    obtain ⟨h1, h2⟩ := adNorm_toOne_mul (hdet c a) x
    have := hR c hc hcn a (toOne x)
    simp only [hF', Set.indicator, band, Set.mem_preimage, h1, h2]
    split_ifs
    · exact this
    · rfl
  · obtain ⟨U, hUo, hFU⟩ := hU
    refine ⟨U ⊓ Kf n, hUo.inter isOpen_Kf, fun x u hu => ?_⟩
    have e : ((x.1, x.2 * u) : AdelicGL n) = x * ((1, u) : AdelicGL n) := Prod.ext (mul_one _).symm rfl
    have h1 : adNorm ((x.1, x.2 * u) : AdelicGL n) = adNorm x := by
      rw [e, adNorm_mul, adNorm_of_mem_Kf (show ((1, u) : AdelicGL n).2 ∈ Kf n from hu.2)]
      simp
    have h2 : toOne ((x.1, x.2 * u) : AdelicGL n) = ((toOne x).1, x.2 * u) := by
      simp only [toOne, h1]
    have := hFU (toOne x) u hu.1
    simp only [hF', Set.indicator, band, Set.mem_preimage, h1, h2]
    split_ifs
    · exact this
    · rfl
  · intro x
    obtain ⟨M, hM, hper, hAx⟩ := havg (toOne x)
    refine ⟨M, hM, fun k y => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := adNorm_toOne_mul (hdet j ((M : ℝ) • intV k)) (y, x.2)
      have := hper k (toOne (y, x.2)).1
      simp only [hF', Set.indicator, band, Set.mem_preimage, h1, h2]
      split_ifs
      · exact this
      · rfl
    · have hpt : ∀ t : UnitAddTorus (Fin n), F' (colGL j ((M : ℝ) • Cusp.liftT t) * x.1, x.2) =
          (band n).indicator (fun _ => F (colGL j ((M : ℝ) • Cusp.liftT t) * (toOne x).1,
            (toOne x).2)) x := by
        intro t
        obtain ⟨h1, h2⟩ := adNorm_toOne_mul (hdet j ((M : ℝ) • Cusp.liftT t)) x
        simp only [hF', Set.indicator, band, Set.mem_preimage, h1, h2]
        rfl
      simp only [hpt]
      by_cases hb : x ∈ band n
      · simp only [Set.indicator_of_mem hb]
        rw [hAx, hA', Set.indicator_of_mem hb]
      · simp only [Set.indicator_of_notMem hb, lintegral_zero, hA']

end Selberg.Automorphic.Measure
