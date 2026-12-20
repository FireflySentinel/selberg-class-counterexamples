module

public import SelbergOrthogonality.Automorphic.Cusp.LeviTS
public import SelbergOrthogonality.Automorphic.Cusp.LeviClaim
public import SelbergOrthogonality.Automorphic.Cusp.LeviInj
public import SelbergOrthogonality.Automorphic.Cusp.BlockEigen
public import SelbergOrthogonality.Automorphic.Reduce.KN
public import SelbergOrthogonality.Automorphic.Reduce.HCFinAll

@[expose] public section

noncomputable section

open Finset Filter Selberg.Automorphic.Reduce Selberg.Automorphic.RS

namespace Selberg.Automorphic.Cusp

open Selberg

theorem exists_comp : ∀ (n : ℕ), 1 ≤ n → ∀ C : Finset ℕ, (∀ c ∈ C, 0 < c ∧ c < n) →
    ∃ l : List ℕ, (∀ m ∈ l, 1 ≤ m) ∧ sz l = n ∧ cutsL l = C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn C hC
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[n], by simpa using hn, rfl, rfl⟩
  · have hcC : C.min' hne ∈ C := C.min'_mem hne
    have hmin : ∀ x ∈ C, C.min' hne ≤ x := fun x hx => C.min'_le x hx
    have hc := hC _ hcC
    obtain ⟨l', hl', hsz', hcut'⟩ := ih (n - C.min' hne) (by omega) (by omega)
      ((C.erase (C.min' hne)).image (· - C.min' hne)) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have h1 := hC y (Finset.mem_of_mem_erase hy)
        have h2 := hmin y (Finset.mem_of_mem_erase hy)
        have h3 := Finset.ne_of_mem_erase hy
        omega)
    cases l' with
    | nil =>
      simp only [sz] at hsz'
      omega
    | cons m' l'' =>
      refine ⟨C.min' hne :: m' :: l'', fun m hm => ?_,
        by show C.min' hne + sz (m' :: l'') = n; omega, ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hc.1
        · exact hl' m hm
      · show insert (C.min' hne) ((cutsL (m' :: l'')).image (C.min' hne + ·)) = C
        rw [hcut']
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨y, ⟨z, ⟨hzc, hzC⟩, rfl⟩, rfl⟩)
          · exact hcC
          · have := hmin z hzC
            rwa [show C.min' hne + (z - C.min' hne) = z by omega]
        · intro hx
          by_cases hxc : x = C.min' hne
          · exact Or.inl hxc
          · exact Or.inr ⟨x - C.min' hne, ⟨x, ⟨hxc, hx⟩, rfl⟩, by have := hmin x hx; omega⟩

theorem pr_le_of_mem_asIdeal {N : ℕ} (hN : N ≠ 0) {v : Place} (h : ((N : ℤ)) ∈ v.asIdeal) :
    pr v ≤ N := by
  rw [asIdeal_pr, Ideal.mem_span_singleton] at h
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Int.natCast_dvd_natCast.mp h)

theorem split_of_le {m : ℕ} {v : Place} {U : Subgroup (GL (Fin m) FiniteAdeles)}
    (hKU : localMaximalCompact v ⊆ (U : Set (GL (Fin m) FiniteAdeles))) (hUK : U ≤ Kf m) :
    ∀ u ∈ U, ∃ κ ∈ localMaximalCompact v, ∃ u' ∈ U, localComponent v u' = 1 ∧ u = κ * u' := by
  intro u hu
  obtain ⟨κ, hκ, u', hu', h1, h2⟩ := split_Kf hKU u ⟨hu, hUK hu⟩
  exact ⟨κ, hκ, u', hu'.1, h1, h2⟩

theorem Hs_hecke {m : ℕ} {U : Subgroup (GL (Fin m) FiniteAdeles)}
    {t : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ} {v : Place} {k : ℕ} (hk : k ≤ m)
    (hKU : localMaximalCompact v ⊆ (U : Set (GL (Fin m) FiniteAdeles))) (hUK : U ≤ Kf m)
    {φ : Fn m} (hφ : φ ∈ Hs m U t) : heckeL (adR v m k) φ ∈ Hs m U t := by
  have hA : heckeL (adR v m k) φ ∈ autoCusp m := by
    rw [heckeL_apply]
    exact Submodule.sum_mem _ fun r _ => (autoCusp_stable m).1 φ hφ.2.1 r
  have hpoly : ∀ {T : Fn m → Fn m}, VLin (autoCusp m) T → (∀ h, FinComm h T) → T φ = 0 →
      T (heckeL (adR v m k) φ) = 0 := by
    intro T hT hC h0
    rw [heckeL_apply, hT.sum_apply _ (fun r _ => (autoCusp_stable m).1 φ hφ.2.1 r)]
    exact Finset.sum_eq_zero fun r _ => by rw [hC r φ, h0, rightFinite_zero]
  exact ⟨⟨⟨heckeL_level (isCosetReps_adR v hk) hKU (split_of_le hKU hUK) hφ.1.1.1, hA,
    hpoly ((vLin_casimir (autoCusp_lieSmooth m) (autoCusp_stable m).2.2 1).polyAct t.1)
      (fun h => finComm_polyAct (finComm_casimir h 1) t.1) hφ.1.1.2.2⟩, hA,
    hpoly ((vLin_casimir (autoCusp_lieSmooth m) (autoCusp_stable m).2.2 2).polyAct t.2.1)
      (fun h => finComm_polyAct (finComm_casimir h 2) t.2.1) hφ.1.2.2⟩, hA,
    hpoly ((vLin_kcas (autoCusp_lieSmooth m) (autoCusp_stable m).2.2).polyAct t.2.2)
      (fun h => finComm_polyAct (finComm_kcas h) t.2.2) hφ.2.2⟩

variable {U : (m : ℕ) → Subgroup (GL (Fin m) FiniteAdeles)}
  {T : Finset (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ)}

theorem GT_le_auto {m : ℕ} (hm : 1 ≤ m) : GT U T m ≤ autoCusp m := by
  simp only [GT, hm, ↓reduceIte]
  exact Finset.sup_le fun _ _ _ h => h.2.1

theorem GT_hecke {m : ℕ} {v : Place} (k : ℕ)
    (hKU : localMaximalCompact v ⊆ (U m : Set (GL (Fin m) FiniteAdeles))) (hUK : U m ≤ Kf m)
    {φ : Fn m} (hφ : φ ∈ GT U T m) : heckeL (adR v m k) φ ∈ GT U T m := by
  rcases le_or_gt k m with hk | hk
  · unfold GT at hφ ⊢
    split_ifs at hφ ⊢
    · have h : T.sup (Hs m (U m)) ≤ (T.sup (Hs m (U m))).comap (heckeL (adR v m k)) :=
        Finset.sup_le fun t ht _ hx => Finset.le_sup (f := Hs m (U m)) ht (Hs_hecke hk hKU hUK hx)
      exact h hφ
    · rw [Submodule.mem_bot] at hφ ⊢
      rw [hφ, map_zero]
  · rw [heckeL_adR_gt v hk]
    exact Submodule.zero_mem _

theorem GT_kinv {m : ℕ} {v : Place}
    (hKU : localMaximalCompact v ⊆ (U m : Set (GL (Fin m) FiniteAdeles))) {φ : Fn m}
    (hφ : φ ∈ GT U T m) : KInv v φ := by
  unfold GT at hφ
  split_ifs at hφ
  · intro κ hκ
    exact (Finset.sup_le (f := Hs m (U m)) (a := invSub (U m)) (fun _ _ _ h => h.1.1.1) hφ) κ
      (hKU hκ)
  · rw [Submodule.mem_bot] at hφ
    subst hφ
    intro κ _
    exact rightFinite_zero κ

theorem GT_fd (hU : ∀ m, IsOpen (U m : Set (GL (Fin m) FiniteAdeles)))
    (hT0 : ∀ t ∈ T, t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0) (m : ℕ) :
    FiniteDimensional ℂ (GT U T m) := by
  by_cases hm : 1 ≤ m
  · have e : GT U T m = T.sup (Hs m (U m)) := by simp only [GT, hm, ↓reduceIte]
    rw [e]
    refine Finset.sup_induction (p := fun V : Submodule ℂ (Fn m) => FiniteDimensional ℂ V)
      inferInstance (fun A hA B hB => ?_) (fun t ht => ?_)
    · have := hA
      have := hB
      infer_instance
    · obtain ⟨h1, h2, h3⟩ := hT0 t ht
      exact hcFinite_all hm (autoCusp m) (fun _ h => (autoCusp_mem h).1)
        (fun _ h => (autoCusp_mem h).2) (autoCusp_stable m).2.2 (U m) (hU m) t.1 t.2.1 t.2.2
        h1 h2 h3 (Hs m (U m) t) (fun _ h => h.2.1)
        (fun _ h => ⟨h.1.1.1, h.1.1.2.2, h.1.2.2, h.2.2⟩)
  · have e : GT U T m = ⊥ := by simp only [GT, hm, ↓reduceIte]
    rw [e]
    infer_instance

theorem nearly_cusp {S : ℕ → Multiset ℂ} (hS : NearlyAutomorphic S) :
    ∃ (k : ℕ) (ν : Fin k → ℕ) (σ : Fin k → ℕ → Multiset ℂ) (s : Fin k → ℂ),
      (∀ i, σ i ∈ CuspSet (ν i)) ∧
        ∀ᶠ p in atTop, p.Prime → S p = ∑ i, (σ i p).map (· * (p : ℂ) ^ (-s i)) := by
  classical
  obtain ⟨n, V, W, hVW, hβ⟩ := hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    filter_upwards [hβ] with p hp hpr
    obtain ⟨β, hβS, -⟩ := hp hpr
    rw [← hβS]
    simp
  obtain ⟨Z, Y, C, hP, hZ, hC, hsat⟩ := par_final (ctFacts n) hVW
  obtain ⟨l, hl, hsz, hcut⟩ := exists_comp n hn C hC
  subst hsz hcut
  have hβ' : ∀ p, ∃ β : Fin (sz l) → ℂ, (∃ β', univ.val.map β' = S p ∧ SatakeAt V W p β') →
      univ.val.map β = S p ∧ SatakeAt Z Y p β := by
    intro p
    by_cases h : ∃ β', univ.val.map β' = S p ∧ SatakeAt V W p β'
    · obtain ⟨β', h1, h2⟩ := h
      exact ⟨β', fun _ => ⟨h1, hsat p β' h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose β hβS using hβ'
  obtain ⟨P0, hP0⟩ := eventually_atTop.mp hβ
  obtain ⟨ψ0, hψ0Z, hψ0Y⟩ := IsConcreteLE.exists_of_lt hP.lt
  have hpar0 := (hZ ψ0 hψ0Z).1
  obtain ⟨U0, hU0, hψ0U⟩ := hpar0.locallyConstant
  have : FiniteDimensional ℂ (kspan ψ0) := hpar0.kFinite
  obtain ⟨W0, hW0fd, hψ0W0, hW0⟩ := hpar0.zFinite
  have := hW0fd
  obtain ⟨N, hN0, hNU⟩ := exists_KN_le U0 hU0
  obtain ⟨Pp, hPp0, hPpN⟩ : ∃ Pp, P0 ≤ Pp ∧ N + 1 ≤ Pp := ⟨max P0 (N + 1), le_max_left _ _, le_max_right _ _⟩
  have hZs : ∀ φ ∈ Z, RealSmooth φ := fun φ hφ => (hZ φ hφ).1.realSmooth
  have hEfd : FiniteDimensional ℂ (Espan Pp ψ0) := Espan_fd hU0 hψ0U
  have hEZ : Espan Pp ψ0 ≤ Z := Espan_le hP.stableZ hψ0Z
  have hEs : ∀ e ∈ Espan Pp ψ0, RealSmooth e := fun e he => hZs e (hEZ he)
  have hEinv : Espan Pp ψ0 ≤ invSub (KN (sz l) N) := Espan_inv hψ0U fun k hk u hu =>
    hNU (by simpa using conj_mem_KN (inv_mem hk) hu)
  have hcas : ∀ k, ∃ Q : Polynomial ℂ, 1 ≤ k → k ≤ sz l →
      Q ≠ 0 ∧ ∀ e ∈ Espan Pp ψ0, polyAct Q (casimir k) e = 0 := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ sz l
    · obtain ⟨Q, hQ, hQe⟩ := exists_cas_poly (P := Pp) hP.stableZ hψ0Z hZs hψ0W0 (hW0 k hk.1 hk.2)
      exact ⟨Q, fun _ _ => ⟨hQ, hQe⟩⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose Pc hPc using hcas
  obtain ⟨Qd, hQd, hQde⟩ := exists_DJ_poly hEs
  obtain ⟨T, hT0, hT⟩ := ts_main l hl Pc (fun k h1 h2 => (hPc k h1 h2).1) Qd hQd
  have hU1 : ∀ a b, ∀ k ∈ KN a N, blkG k (1 : GL (Fin b) FiniteAdeles) ∈ KN (a + b) N :=
    fun _ _ _ hk => blkG_mem_KN hk (one_mem _)
  have hU2 : ∀ a b, ∀ k ∈ KN b N, blkG (1 : GL (Fin a) FiniteAdeles) k ∈ KN (a + b) N :=
    fun _ _ _ hk => blkG_mem_KN (one_mem _) hk
  have hGood : GoodS (cutsL l) (Z : Set (Fn (sz l))) :=
    ⟨hP.stableZ.1, hP.stableZ.2.1, hP.stableZ.2.2, fun φ h => (hZ φ h).1, fun φ h => (hZ φ h).2⟩
  have hTS : ∀ e ∈ Espan Pp ψ0, levL l e 1 ∈ TS (GT (fun m => KN m N) T) l := fun e he =>
    hT (fun m => KN m N) hU1 hU2 Z hGood e (hEZ he) (hEinv he) (fun k h1 h2 => (hPc k h1 h2).2 e he)
      (fun J => hQde J e he)
  have hlev : ∀ (ψ : Fn (sz l)) (x : AdelicGL (sz l)), levL l ψ x = levL l (rho x ψ) 1 :=
    fun ψ x => by
      funext y
      show ψ (emb l y * x) = ψ (emb l y * 1 * x)
      rw [mul_one]
  have hNb : ∀ v : Place, Pp ≤ pr v → ((N : ℤ)) ∉ v.asIdeal := fun v hv h => by
    have := pr_le_of_mem_asIdeal hN0 h
    omega
  have hKU : ∀ m (v : Place), Pp ≤ pr v →
      localMaximalCompact (n := m) v ⊆ ((KN m N : Subgroup _) : Set (GL (Fin m) FiniteAdeles)) :=
    fun _ v hv => localMaximalCompact_le_KN (hNb v hv)
  have hGH : ∀ m (v : Place) k, Pp ≤ pr v → ∀ φ ∈ GT (fun m => KN m N) T m,
      heckeL (adR v m k) φ ∈ GT (fun m => KN m N) T m :=
    fun m v k hv _ hφ => GT_hecke k (hKU m v hv) (KN_le_Kf m N) hφ
  have hGK : ∀ m (v : Place), Pp ≤ pr v → ∀ φ ∈ GT (fun m => KN m N) T m, KInv v φ :=
    fun m v hv _ hφ => GT_kinv (hKU m v hv) hφ
  have hGfd : ∀ m, FiniteDimensional ℂ (GT (fun m => KN m N) T m) :=
    GT_fd (fun _ => isOpen_KN hN0) hT0
  have hcusp : ∀ m, 1 ≤ m → ∀ f ∈ GT (fun m => KN m N) T m, f ≠ 0 → ∀ β : ℕ → Fin m → ℂ,
      (∀ᶠ p in atTop, p.Prime → ExactAt f p (β p)) →
      ∃ σ ∈ CuspSet m, ∃ s : ℂ, ∀ᶠ p in atTop, p.Prime →
        univ.val.map (β p) = (σ p).map (· * (p : ℂ) ^ (-s)) :=
    fun m hm _ hf hf0 _ he => cusp_of_exact hm (autoCusp_stable m) (fun _ h => (autoCusp_mem h).1)
      (fun _ h => (autoCusp_mem h).2) (GT_le_auto hm hf) hf0 he
  let A0 : Submodule ℂ (Fn (sz l)) :=
    { carrier := {ψ | ψ ∈ Z ∧ ψ ∈ invSub (KN (sz l) N) ∧
        ∀ x ∈ XiSet (sz l) Pp, levL l ψ x ∈ TS (GT (fun m => KN m N) T) l}
      add_mem' := fun ha hb => ⟨Z.add_mem ha.1 hb.1, (invSub _).add_mem ha.2.1 hb.2.1,
        fun x hx => (TS _ l).add_mem (ha.2.2 x hx) (hb.2.2 x hx)⟩
      zero_mem' := ⟨Z.zero_mem, (invSub _).zero_mem, fun _ _ => (TS _ l).zero_mem⟩
      smul_mem' := fun c _ ha => ⟨Z.smul_mem c ha.1, (invSub _).smul_mem c ha.2.1,
        fun x hx => (TS _ l).smul_mem c (ha.2.2 x hx)⟩ }
  have hHA : ∀ v : Place, Pp ≤ pr v → ∀ k, ∀ ψ ∈ A0, heckeL (adR v (sz l) k) ψ ∈ A0 := by
    intro v hv k ψ hψ
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [heckeL_apply]
      exact Z.sum_mem fun r _ => hP.stableZ.1 ψ hψ.1 r
    · rcases le_or_gt k (sz l) with hk | hk
      · exact heckeL_level (isCosetReps_adR v hk) (hKU _ v hv) (split_of_le (hKU _ v hv) (KN_le_Kf _ N))
          hψ.2.1
      · rw [heckeL_adR_gt v hk]
        exact Submodule.zero_mem _
    · rw [levL_hecke v l ψ (nInvL_of l ψ (hZ ψ hψ.1).1.uInv) x (hx.2.2 v hv) k]
      exact (show ∀ t ∈ TS (GT (fun m => KN m N) T) l, Dop v l k t ∈ TS (GT (fun m => KN m N) T) l
        from Algebra.adjoin_le (S := presT (TS (GT (fun m => KN m N) T) l))
          (fun X hX => gens_pres hGH l X hX) (Dop_mem Pp hv l k)) _ (hψ.2.2 x hx)
  have hHB : ∀ v : Place, Pp ≤ pr v → ∀ k, ∀ ψ ∈ A0 ⊓ Y, heckeL (adR v (sz l) k) ψ ∈ A0 ⊓ Y :=
    fun v hv k ψ hψ => ⟨hHA v hv k ψ hψ.1, by
      rw [heckeL_apply]
      exact Y.sum_mem fun r _ => hP.stableY.1 ψ hψ.2 r⟩
  have hc : ∀ v : Place, Pp ≤ pr v → ∀ k, 1 ≤ k → k ≤ sz l → ∀ ψ ∈ A0,
      heckeL (adR v (sz l) k) ψ - satakeCoef (sz l) (pr v) k (β (pr v)) • ψ ∈ A0 ⊓ Y := by
    intro v hv k hk1 hk ψ hψ
    refine ⟨A0.sub_mem (hHA v hv k ψ hψ) (A0.smul_mem _ hψ), ?_⟩
    have hpr : (pr v).Prime := Fact.out
    have hsatv := (hβS (pr v) (hP0 (pr v) (le_trans hPp0 hv) hpr)).2
    rw [heckeL_apply]
    exact hsatv.2 v (asIdeal_pr v) ψ hψ.1
      (fun κ hκ => by rw [hψ.2.1 κ (hKU _ v hv hκ), sub_self]; exact Y.zero_mem) k hk1 hk
      (adR v (sz l) k) (isCosetReps_adR v hk)
  have hinj : ∀ ψ ∈ A0, (∀ x ∈ XiSet (sz l) Pp, levL l ψ x = 0) → ψ = 0 := fun ψ hψ h0 =>
    levL_inj (P := Pp) (fun k hk hk1 => hψ.2.1 k (mem_KN_of_trivial hk fun v hv =>
      hk1 v (by have := pr_le_of_mem_asIdeal hN0 hv; omega))) (hZ ψ hψ.1).1.unip h0
  have h0 : ψ0 ∈ A0 := ⟨hψ0Z, fun u hu => hψ0U u (hNU hu), fun x hx => by
    rw [hlev]
    exact hTS _ (Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  have h0B : ψ0 ∉ A0 ⊓ Y := fun h => hψ0Y h.2
  obtain ⟨r, ν, σ, s, hσ, hev⟩ := levi_branch hGfd hGH hGK hcusp hl (B0 := A0 ⊓ Y) inf_le_left
    (XiSet (sz l) Pp) (fun x hx v hv => hx.2.2 v hv) (fun ψ hψ => nInvL_of l ψ (hZ ψ hψ.1).1.uInv)
    (fun ψ hψ x hx => hψ.2.2 x hx) hHA hHB β hc hinj h0 h0B
  refine ⟨r, ν, σ, s, hσ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop P0] with p hp hp0 hpr
  rw [← hp hpr, (hβS p (hP0 p hp0 hpr)).1]

end Selberg.Automorphic.Cusp
