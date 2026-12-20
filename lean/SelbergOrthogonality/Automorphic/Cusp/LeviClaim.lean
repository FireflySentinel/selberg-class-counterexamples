module

public import SelbergOrthogonality.Automorphic.Cusp.LeviOmega
public import SelbergOrthogonality.Automorphic.Cusp.BlockEigen
public import SelbergOrthogonality.Automorphic.Cusp.SatakeSplit

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain Selberg.Automorphic.Local Selberg.Automorphic.RS
  Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

theorem heckeL_reps {n : ℕ} {v : Place} {p k : ℕ} {R R' : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) (hR' : IsCosetReps v p k R') {φ : Fn n} (hφ : KInv v φ) :
    heckeL R φ = heckeL R' φ := by
  classical
  funext x
  simp only [heckeL_apply, Finset.sum_apply, rightFinite]
  let Φ : GL (Fin n) ℚ_[pr v] → ℂ := fun y => φ (x.1, x.2 * lG v y)
  have hΦ : ∀ g, ∀ κ ∈ congr (p := pr v) n 0, Φ (g * κ) = Φ g := fun g κ hκ => by
    have := congrFun (hφ (lG v κ) ((lG_mem_Kv_iff v κ).mpr hκ)) (x.1, x.2 * lG v g)
    simp only [rightFinite] at this
    simp only [Φ, map_mul, ← mul_assoc]
    exact this
  rw [sum_pG (comp_of_reps hR), sum_pG (comp_of_reps hR')]
  exact sum_reps_eq (isReps_loc hR) (isReps_loc hR') Φ hΦ

def placeOf (p : ℕ) : Place :=
  if h : p.Prime then (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (⟨p, h⟩ : Nat.Primes)
  else (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)

theorem pr_placeOf {p : ℕ} (hp : p.Prime) : pr (placeOf p) = p := by
  unfold placeOf
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact congrArg Subtype.val
    (Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)) (⟨p, hp⟩ : Nat.Primes))

theorem placeOf_pr (v : Place) : placeOf (pr v) = v := by
  have hp : (pr v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold placeOf
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  exact (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl)

def wt (p N : ℕ) : ℂ := (((p : ℝ) ^ ((N : ℝ) / 2) : ℝ) : ℂ)

theorem satakeCoef_eq (n p k : ℕ) (β : Fin n → ℂ) :
    satakeCoef n p k β = wt p (k * (n - k)) * (univ.val.map β).esymm k := rfl

theorem wt_ne_zero {p : ℕ} (hp : 0 < p) (N : ℕ) : wt p N ≠ 0 := by
  rw [wt, Complex.ofReal_ne_zero]
  exact (Real.rpow_pos_of_pos (by exact_mod_cast hp) _).ne'

theorem wt_eq_pow (p N : ℕ) : wt p N = wt p 1 ^ N := by
  rw [wt, wt, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  congr 3
  push_cast
  ring

theorem wt_sq (p : ℕ) : wt p 1 ^ 2 = (p : ℂ) := by
  rw [← wt_eq_pow, wt]
  norm_num

theorem wt_cpow (p N : ℕ) : wt p N = (p : ℂ) ^ ((N : ℂ) / 2) := by
  rw [wt, Complex.ofReal_cpow (Nat.cast_nonneg p)]
  push_cast
  rfl

theorem exists_fin_eq' {m : ℕ} (r : Multiset ℂ) (h : Multiset.card r = m) :
    ∃ β : Fin m → ℂ, univ.val.map β = r := by
  subst h
  exact exists_fin_eq r

theorem exists_beta (m : ℕ) {p : ℕ} (hp : 0 < p) (lam : ℕ → ℂ) :
    ∃ β : Fin m → ℂ, ∀ k, 1 ≤ k → k ≤ m → satakeCoef m p k β = lam k := by
  obtain ⟨r, hr, hre⟩ := exists_esymm m (fun k => if k = 0 then 1 else lam k / wt p (k * (m - k))) (by simp)
  obtain ⟨β, hβ⟩ := exists_fin_eq' r hr
  refine ⟨β, fun k hk1 hkm => ?_⟩
  rw [satakeCoef_eq, hβ, hre k hkm, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    mul_div_cancel₀ _ (wt_ne_zero hp _)]

theorem adjoin_eigen {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Set (Module.End ℂ M)}
    (μ : Module.End ℂ M → ℂ) {D : Module.End ℂ M} (hD : D ∈ Algebra.adjoin ℂ S) :
    ∃ χ : ℂ, ∀ w, (∀ X ∈ S, X w = μ X • w) → D w = χ • w := by
  induction hD using Algebra.adjoin_induction with
  | mem x hx => exact ⟨μ x, fun w hw => hw x hx⟩
  | algebraMap r =>
    refine ⟨r, fun w _ => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨χ₁, h₁⟩ := hx
    obtain ⟨χ₂, h₂⟩ := hy
    exact ⟨χ₁ + χ₂, fun w hw => by rw [LinearMap.add_apply, h₁ w hw, h₂ w hw, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨χ₁, h₁⟩ := hx
    obtain ⟨χ₂, h₂⟩ := hy
    exact ⟨χ₁ * χ₂, fun w hw => by
      rw [Module.End.mul_apply, h₂ w hw, map_smul, h₁ w hw, smul_smul, mul_comm]⟩

theorem exact_of_eigen {m P : ℕ} {f : Fn m} (hK : ∀ v : Place, P ≤ pr v → KInv v f)
    (lam : Place → ℕ → ℂ) (hlam : ∀ v : Place, P ≤ pr v → ∀ k, heckeL (adR v m k) f = lam v k • f)
    {β : ℕ → Fin m → ℂ}
    (hβ : ∀ p, p.Prime → ∀ k, 1 ≤ k → k ≤ m → satakeCoef m p k (β p) = lam (placeOf p) k) :
    ∀ p, P ≤ p → p.Prime → ExactAt f p (β p) := by
  intro p hPp hp v hv
  have hpv : pr v = p := pr_eq hv
  have hPv : P ≤ pr v := hpv ▸ hPp
  refine ⟨hK v hPv, fun k hk1 hkm R hR => ?_⟩
  have hR0 : IsCosetReps v p k (adR v m k) := hpv ▸ isCosetReps_adR v hkm
  rw [heckeL_reps hR hR0 (hK v hPv), hlam v hPv k, hβ p hp k hk1 hkm, ← hpv, placeOf_pr]

theorem wt_zero (p : ℕ) : wt p 0 = 1 := by
  simp [wt]

theorem scalar_of_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {w : M} (hw : w ≠ 0) {a b : ℂ}
    (h : a • w = b • w) : a = b := by
  by_contra hab
  apply hw
  have : (a - b) • w = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)

theorem map_sum_multiset {ι : Type*} (s : Finset ι) (F : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ s, F i).map g = ∑ i ∈ s, (F i).map g := by
  exact map_sum (Multiset.mapAddMonoidHom g) F s

theorem shift_mul {p : ℕ} (hp : 0 < p) (a : ℂ) (N : ℕ) :
    (p : ℂ) ^ (-a) * wt p 1 ^ N = (p : ℂ) ^ (-(a - (N : ℂ) / 2)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← wt_eq_pow, wt_cpow, ← Complex.cpow_add _ _ hp0]
  congr 1
  ring

theorem shift_inv {p : ℕ} (hp : 0 < p) (a : ℂ) (N : ℕ) :
    (p : ℂ) ^ (-a) * (wt p 1)⁻¹ ^ N = (p : ℂ) ^ (-(a + (N : ℂ) / 2)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [inv_pow, ← wt_eq_pow, wt_cpow, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hp0]
  congr 1
  ring

section Claim

variable {G : (m : ℕ) → Submodule ℂ (Fn m)} {P : ℕ}

theorem levi_claim (hGK : ∀ m (v : Place), P ≤ pr v → ∀ φ ∈ G m, KInv v φ)
    (hcusp : ∀ m, 1 ≤ m → ∀ f ∈ G m, f ≠ 0 → ∀ β : ℕ → Fin m → ℂ,
      (∀ᶠ p in atTop, p.Prime → ExactAt f p (β p)) →
      ∃ σ ∈ CuspSet m, ∃ s : ℂ, ∀ᶠ p in atTop, p.Prime →
        univ.val.map (β p) = (σ p).map (· * (p : ℂ) ^ (-s))) :
    ∀ (l : List ℕ), (∀ m ∈ l, 1 ≤ m) → ∀ t ∈ TS G l, t ≠ 0 →
      (∀ X ∈ gens P l, ∃ μ : ℂ, X t = μ • t) →
      ∃ (r : ℕ) (ν : Fin r → ℕ) (σ : Fin r → ℕ → Multiset ℂ) (s : Fin r → ℂ) (B : ℕ → Multiset ℂ),
        (∀ i, σ i ∈ CuspSet (ν i)) ∧ (∀ p, Multiset.card (B p) = sz l) ∧
        (∀ᶠ p in atTop, p.Prime → B p = ∑ i, (σ i p).map (· * (p : ℂ) ^ (-s i))) ∧
        ∀ v : Place, P ≤ pr v → ∀ k,
          Dop v l k t = (wt (pr v) (k * (sz l - k)) * (B (pr v)).esymm k) • t
  | [], _, t, _, _, _ => by
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => 0, fun i => i.elim0, fun _ => rfl,
      Filter.Eventually.of_forall fun p _ => by simp, fun v _ k => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Dop, wt_zero]
    · simp only [Dop, hk.ne', ↓reduceIte, LinearMap.zero_apply, esymm_zero_multiset, mul_zero,
        zero_smul]
  | m :: l, hl, t, ht, ht0, heig => by
    classical
    choose μ hμ using heig
    have hm : 1 ≤ m := hl m List.mem_cons_self
    have hl' : ∀ m' ∈ l, 1 ≤ m' := fun m' h => hl m' (List.mem_cons_of_mem m h)
    obtain ⟨⟨g0, y0⟩, hx0⟩ : ∃ x, t x ≠ 0 := Function.ne_iff.mp ht0
    set f : Fn m := fun g => t (g, y0) with hfdef
    have hfG : f ∈ G m := ht.1 y0
    have hf0 : f ≠ 0 := fun h => hx0 (congrFun h g0)
    let lam : Place → ℕ → ℂ := fun v k =>
      if h : P ≤ pr v then μ _ (Or.inl ⟨v, h, k, rfl⟩) else 0
    have hA1 : ∀ v, P ≤ pr v → ∀ k, A1 (l := l) (adR v m k) t = lam v k • t := by
      intro v hv k
      simp only [lam, hv, ↓reduceDIte]
      exact hμ _ (Or.inl ⟨v, hv, k, rfl⟩)
    have hlam : ∀ v, P ≤ pr v → ∀ k, heckeL (adR v m k) f = lam v k • f := by
      intro v hv k
      have := congrArg (fun F : LP (m :: l) → ℂ => fun g => F (g, y0)) (hA1 v hv k)
      rw [A1_slice] at this
      exact this
    let β1 : ℕ → Fin m → ℂ := fun p =>
      if hp : 0 < p then Classical.choose (exists_beta m hp (lam (placeOf p))) else 0
    have hβ1 : ∀ p, p.Prime → ∀ k, 1 ≤ k → k ≤ m → satakeCoef m p k (β1 p) = lam (placeOf p) k := by
      intro p hp k hk1 hkm
      simp only [β1, hp.pos, ↓reduceDIte]
      exact Classical.choose_spec (exists_beta m hp.pos (lam (placeOf p))) k hk1 hkm
    have hex := exact_of_eigen (fun v hv => hGK m v hv f hfG) lam hlam hβ1
    obtain ⟨σ1, hσ1, s1, hs1⟩ := hcusp m hm f hfG hf0 β1 (by
      filter_upwards [eventually_ge_atTop P] with p hp hpp using hex p hp hpp)
    set B1 : ℕ → Multiset ℂ := fun p => univ.val.map (β1 p) with hB1def
    have hB1c : ∀ p, Multiset.card (B1 p) = m := fun p => by simp [B1]
    have hlamB : ∀ v, P ≤ pr v → ∀ k, lam v k = wt (pr v) (k * (m - k)) * (B1 (pr v)).esymm k := by
      intro v hv k
      have hpv : (pr v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h := hlam v hv 0
        rw [heckeL_adR_zero] at h
        have h1 : lam v 0 = 1 := (scalar_of_eq hf0 (h.symm.trans (one_smul ℂ f).symm))
        rw [h1, zero_mul, wt_zero, esymm_zero', mul_one]
      rcases le_or_gt k m with hkm | hkm
      · rw [← satakeCoef_eq, hβ1 (pr v) hpv k hk0 hkm, placeOf_pr]
      · have h := hlam v hv k
        rw [heckeL_adR_gt v hkm] at h
        have h1 : lam v k = 0 := scalar_of_eq hf0 (h.symm.trans (zero_smul ℂ f).symm)
        rw [h1, esymm_eq_zero_of_lt (by rw [hB1c]; exact hkm), mul_zero]
    set t' : LP l → ℂ := fun y => t (g0, y) with ht'def
    have ht' : t' ∈ TS G l := ht.2 g0
    have ht'0 : t' ≠ 0 := fun h => hx0 (congrFun h y0)
    let μ' : Module.End ℂ (LP l → ℂ) → ℂ := fun X =>
      if h : X ∈ gens P l then μ (liftA (m := m) X) (Or.inr ⟨X, h, rfl⟩) else 0
    have hslice : ∀ g : AdelicGL m, ∀ X ∈ gens P l,
        X (fun y => t (g, y)) = μ' X • (fun y => t (g, y)) := by
      intro g X hX
      have := congrArg (fun F : LP (m :: l) → ℂ => fun y => F (g, y)) (hμ _ (Or.inr ⟨X, hX, rfl⟩))
      simp only [μ', hX, ↓reduceDIte]
      exact this
    obtain ⟨r', ν', σ', s', B', hσ', hB'c, hB'd, hB'D⟩ :=
      levi_claim hGK hcusp l hl' t' ht' ht'0 fun X hX => ⟨μ' X, hslice g0 X hX⟩
    have hχ : ∀ v, P ≤ pr v → ∀ j, liftA (m := m) (Dop v l j) t =
        (wt (pr v) (j * (sz l - j)) * (B' (pr v)).esymm j) • t := by
      intro v hv j
      obtain ⟨χ, hχ⟩ := adjoin_eigen μ' (Dop_mem P hv l j)
      have hc : χ = wt (pr v) (j * (sz l - j)) * (B' (pr v)).esymm j :=
        scalar_of_eq ht'0 ((hχ t' (hslice g0)).symm.trans (hB'D v hv j))
      funext x
      obtain ⟨g, y⟩ := x
      show Dop v l j (fun y' => t (g, y')) y = _
      rw [hχ _ (hslice g), hc]
      rfl
    set B : ℕ → Multiset ℂ := fun p =>
      (B1 p).map (· * wt p 1 ^ sz l) + (B' p).map (· * (wt p 1)⁻¹ ^ m) with hBdef
    refine ⟨r' + 1, Fin.cons m ν', Fin.cons σ1 σ', Fin.cons (s1 - (sz l : ℂ) / 2)
      (fun i => s' i + (m : ℂ) / 2), B, fun i => ?_, fun p => ?_, ?_, fun v hv k => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hσ1
      · simpa using hσ' i
    · simp [B, hB1c, hB'c]
    · filter_upwards [hs1, hB'd] with p h1 h2 hp
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, B]
      rw [show B1 p = univ.val.map (β1 p) from rfl, h1 hp, h2 hp, Multiset.map_map,
        map_sum_multiset]
      congr 1
      · refine Multiset.map_congr rfl fun x _ => ?_
        simp only [Function.comp_apply, mul_assoc, shift_mul hp.pos]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun x _ => ?_
        simp only [Function.comp_apply, mul_assoc, shift_inv hp.pos]
    · have hpv : 0 < pr v := (Rat.HeightOneSpectrum.primesEquiv v).2.pos
      set p := pr v
      have hs0 : wt p 1 ≠ 0 := wt_ne_zero hpv 1
      have key := satake_esymm_split hs0 (wt_sq p).symm (hB1c p) (hB'c p) k
      have hχ' : ∀ j, lift (m := m) (Dop v l j) t =
          (wt p (j * (sz l - j)) * (B' p).esymm j) • t := fun j => hχ v hv j
      simp only [Dop, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [Finset.sum_congr rfl fun x _ => by
        rw [hχ' x.2, map_smul, hA1 v hv x.1, smul_smul, hlamB v hv x.1,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul], ← Finset.sum_smul]
      congr 1
      rw [wt_eq_pow p (k * _), show sz (m :: l) = m + sz l from rfl, key]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [wt_eq_pow p (x.2 * _), wt_eq_pow p (x.1 * _)]
      push_cast
      ring

theorem levi_branch (hGfd : ∀ m, FiniteDimensional ℂ (G m))
    (hGH : ∀ m (v : Place) k, P ≤ pr v → ∀ φ ∈ G m, heckeL (adR v m k) φ ∈ G m)
    (hGK : ∀ m (v : Place), P ≤ pr v → ∀ φ ∈ G m, KInv v φ)
    (hcusp : ∀ m, 1 ≤ m → ∀ f ∈ G m, f ≠ 0 → ∀ β : ℕ → Fin m → ℂ,
      (∀ᶠ p in atTop, p.Prime → ExactAt f p (β p)) →
      ∃ σ ∈ CuspSet m, ∃ s : ℂ, ∀ᶠ p in atTop, p.Prime →
        univ.val.map (β p) = (σ p).map (· * (p : ℂ) ^ (-s)))
    {l : List ℕ} (hl : ∀ m ∈ l, 1 ≤ m)
    {A0 B0 : Submodule ℂ (Fn (sz l))} (hB0 : B0 ≤ A0) (Ξ : Set (AdelicGL (sz l)))
    (hΞ : ∀ x ∈ Ξ, ∀ v : Place, P ≤ pr v → localComponent v x.2 = 1)
    (hN : ∀ ψ ∈ A0, NInvL l ψ) (hT : ∀ ψ ∈ A0, ∀ x ∈ Ξ, levL l ψ x ∈ TS G l)
    (hH : ∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ A0, heckeL (adR v (sz l) k) ψ ∈ A0)
    (hHB : ∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ B0, heckeL (adR v (sz l) k) ψ ∈ B0)
    (β : ℕ → Fin (sz l) → ℂ)
    (hc : ∀ v : Place, P ≤ pr v → ∀ k, 1 ≤ k → k ≤ sz l → ∀ ψ ∈ A0,
      heckeL (adR v (sz l) k) ψ - satakeCoef (sz l) (pr v) k (β (pr v)) • ψ ∈ B0)
    (hinj : ∀ ψ ∈ A0, (∀ x ∈ Ξ, levL l ψ x = 0) → ψ = 0) {ψ0 : Fn (sz l)} (h0 : ψ0 ∈ A0)
    (h0B : ψ0 ∉ B0) :
    ∃ (r : ℕ) (ν : Fin r → ℕ) (σ : Fin r → ℕ → Multiset ℂ) (s : Fin r → ℂ),
      (∀ i, σ i ∈ CuspSet (ν i)) ∧
        ∀ᶠ p in atTop, p.Prime → univ.val.map (β p) = ∑ i, (σ i p).map (· * (p : ℂ) ^ (-s i)) := by
  have hc' : ∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ A0,
      heckeL (adR v (sz l) k) ψ - satakeCoef (sz l) (pr v) k (β (pr v)) • ψ ∈ B0 := by
    intro v hv k ψ hψ
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [heckeL_adR_zero, satakeCoef_eq, zero_mul, wt_zero, esymm_zero', mul_one, one_smul, sub_self]
      exact B0.zero_mem
    rcases le_or_gt k (sz l) with hk | hk
    · exact hc v hv k hk0 hk ψ hψ
    · rw [heckeL_adR_gt v hk, satakeCoef_eq, esymm_eq_zero_of_lt (by simpa using hk), mul_zero,
        zero_smul, sub_zero]
      exact B0.zero_mem
  obtain ⟨t, ht, ht0, hteig, htD⟩ := levi_eigen hGfd hGH hGK hB0 Ξ hΞ hN hT hH hHB
    (fun v k => satakeCoef (sz l) (pr v) k (β (pr v))) hc' hinj h0 h0B
  obtain ⟨r, ν, σ, s, B, hσ, hBc, hBd, hBD⟩ := levi_claim hGK hcusp l hl t ht ht0 hteig
  refine ⟨r, ν, σ, s, hσ, ?_⟩
  filter_upwards [hBd, eventually_ge_atTop P] with p h1 hPp hp
  rw [← h1 hp]
  have hpv : pr (placeOf p) = p := pr_placeOf hp
  have hv : P ≤ pr (placeOf p) := by rw [hpv]; exact hPp
  refine eq_of_esymm (by simp [hBc]) fun k _ => ?_
  have e := scalar_of_eq ht0 ((htD (placeOf p) hv k).symm.trans (hBD (placeOf p) hv k))
  rw [satakeCoef_eq, hpv] at e
  exact mul_left_cancel₀ (wt_ne_zero hp.pos _) e

end Claim

end Selberg.Automorphic.Cusp
