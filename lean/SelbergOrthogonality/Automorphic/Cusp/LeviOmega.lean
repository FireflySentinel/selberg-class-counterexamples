module

public import SelbergOrthogonality.Automorphic.Cusp.LeviMulti
public import SelbergOrthogonality.Automorphic.Cusp.JointEigen
public import SelbergOrthogonality.Automorphic.Cusp.HeckeComm

@[expose] public section

noncomputable section

open Finset Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

def TS (G : (m : ℕ) → Submodule ℂ (Fn m)) : (l : List ℕ) → Submodule ℂ (LP l → ℂ)
  | [] => ⊤
  | m :: l =>
    { carrier := {t | (∀ y : LP l, (fun g : AdelicGL m => t (g, y)) ∈ G m) ∧
          ∀ g : AdelicGL m, (fun y : LP l => t (g, y)) ∈ TS G l}
      add_mem' := fun ha hb =>
        ⟨fun y => (G m).add_mem (ha.1 y) (hb.1 y), fun g => (TS G l).add_mem (ha.2 g) (hb.2 g)⟩
      zero_mem' := ⟨fun _ => (G m).zero_mem, fun _ => (TS G l).zero_mem⟩
      smul_mem' := fun c _ ha =>
        ⟨fun y => (G m).smul_mem c (ha.1 y), fun g => (TS G l).smul_mem c (ha.2 g)⟩ }

theorem exists_sep {X : Type*} (G : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ G] :
    ∃ s : Finset X, ∀ f ∈ G, (∀ x ∈ s, f x = 0) → f = 0 := by
  classical
  let K : Finset X → Submodule ℂ (X → ℂ) := fun s => G ⊓ ⨅ x ∈ s, LinearMap.ker (LinearMap.proj x)
  have hK : ∀ s, K s ≤ G := fun s => inf_le_left
  have hfd : ∀ s, FiniteDimensional ℂ (K s) := fun s => Submodule.finiteDimensional_of_le (hK s)
  obtain ⟨s, hs⟩ := WellFounded.has_min (measure fun s : Finset X => Module.finrank ℂ (K s)).wf
    Set.univ ⟨∅, trivial⟩
  refine ⟨s, fun f hf h0 => ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hle : K (insert x s) ≤ K s := inf_le_inf_left _
    (le_iInf₂ fun y hy => iInf₂_le y (Finset.mem_insert_of_mem hy))
  have hfK : f ∈ K s := ⟨hf, (Submodule.mem_iInf _).mpr fun y => (Submodule.mem_iInf _).mpr fun hy =>
    LinearMap.mem_ker.mpr (h0 y hy)⟩
  have hfK' : f ∉ K (insert x s) := fun h => by
    have := (Submodule.mem_iInf _).mp ((Submodule.mem_inf.mp h).2) x
    rw [Submodule.mem_iInf] at this
    exact hx (this (Finset.mem_insert_self x s))
  have hlt : K (insert x s) < K s := lt_of_le_of_ne hle fun h => hfK' (h ▸ hfK)
  exact hs.2 (insert x s) trivial (Submodule.finrank_lt_finrank_of_lt hlt)

theorem finiteDimensional_TS {G : (m : ℕ) → Submodule ℂ (Fn m)}
    (hG : ∀ m, FiniteDimensional ℂ (G m)) : ∀ l, FiniteDimensional ℂ (TS G l)
  | [] => Module.Finite.of_injective (TS G []).subtype Subtype.val_injective
  | m :: l => by
    classical
    have := finiteDimensional_TS hG l
    obtain ⟨s, hs⟩ := exists_sep (G m)
    let Φ : TS G (m :: l) →ₗ[ℂ] (s → TS G l) :=
      { toFun := fun t z => ⟨fun y => t.1 (z.1, y), t.2.2 z.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective Φ fun t t' h => ?_
    have h0 : ∀ y : LP l, (fun g : AdelicGL m => (t - t' : TS G (m :: l)).1 (g, y)) = 0 := by
      intro y
      refine hs _ ((t - t').2.1 y) fun x hx => ?_
      have := congrArg (fun F => (F ⟨x, hx⟩).1 y) h
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      simp only [Submodule.coe_sub, Pi.sub_apply, this, sub_self]
    refine Subtype.ext (funext fun x => ?_)
    have := congrFun (h0 x.2) x.1
    simp only [Submodule.coe_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this

def liftA {m : ℕ} {l : List ℕ} : Module.End ℂ (LP l → ℂ) →ₐ[ℂ] Module.End ℂ (LP (m :: l) → ℂ) where
  toFun := lift
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' X Y := by
    ext f x
    rfl
  commutes' c := by
    ext f x
    rfl

def gens (P : ℕ) : (l : List ℕ) → Set (Module.End ℂ (LP l → ℂ))
  | [] => ∅
  | m :: l => {X | ∃ v : Place, P ≤ pr v ∧ ∃ k, X = A1 (l := l) (adR v m k)} ∪
      (liftA (m := m)) '' gens P l

theorem Dop_mem (P : ℕ) {v : Place} (hv : P ≤ pr v) :
    ∀ (l : List ℕ) (k : ℕ), Dop v l k ∈ Algebra.adjoin ℂ (gens P l)
  | [], k => by
    simp only [Dop]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  | m :: l, k => by
    simp only [Dop]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.nsmul_mem _ ?_ _
    rw [← Module.End.mul_eq_comp]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨v, hv, j.1, rfl⟩)) ?_
    have h : liftA (m := m) (Dop v l j.2) ∈ (Algebra.adjoin ℂ (gens P l)).map (liftA (m := m)) :=
      Subalgebra.mem_map.mpr ⟨_, Dop_mem P hv l j.2, rfl⟩
    rw [AlgHom.map_adjoin] at h
    exact Algebra.adjoin_mono Set.subset_union_right h

theorem A1_slice {m : ℕ} {l : List ℕ} (R : Finset (GL (Fin m) FiniteAdeles)) (t : LP (m :: l) → ℂ)
    (y : LP l) : (fun g : AdelicGL m => A1 (l := l) R t (g, y)) = heckeL R (fun g => t (g, y)) := by
  rw [heckeL_apply]
  funext g
  rw [Finset.sum_apply]
  rfl

theorem A1_rest {m : ℕ} {l : List ℕ} (R : Finset (GL (Fin m) FiniteAdeles)) (t : LP (m :: l) → ℂ)
    (g : AdelicGL m) : (fun y : LP l => A1 (l := l) R t (g, y)) =
      ∑ r ∈ R, fun y : LP l => t ((g.1, g.2 * r), y) := by
  funext y
  rw [Finset.sum_apply]
  rfl

def IsPB {l : List ℕ} (X : Module.End ℂ (LP l → ℂ)) : Prop :=
  ∃ L : List (LP l → LP l), ∀ u y, X u y = (L.map fun f => u (f y)).sum

theorem gens_pb (P : ℕ) : ∀ (l : List ℕ), ∀ X ∈ gens P l, IsPB X
  | [], _, h => absurd h (Set.notMem_empty _)
  | m :: l, X, h => by
    rcases h with ⟨v, -, k, rfl⟩ | ⟨Y, hY, rfl⟩
    · refine ⟨(adR v m k).toList.map fun r x => ((x.1.1, x.1.2 * r), x.2), fun u y => ?_⟩
      rw [List.map_map]
      exact (Finset.sum_map_toList _ _).symm
    · obtain ⟨L, hL⟩ := gens_pb P l Y hY
      refine ⟨L.map fun f x => (x.1, f x.2), fun u y => ?_⟩
      show Y (fun y' => u (y.1, y')) y.2 = _
      rw [hL, List.map_map]
      rfl

theorem pb_slice {G : (m : ℕ) → Submodule ℂ (Fn m)} {m : ℕ} {l : List ℕ} {X : Module.End ℂ (LP l → ℂ)}
    (hX : IsPB X) (s : AdelicGL m → LP l → ℂ) (hs : ∀ y, (fun g => s g y) ∈ G m) (y : LP l) :
    (fun g => X (s g) y) ∈ G m := by
  obtain ⟨L, hL⟩ := hX
  have e : (fun g => X (s g) y) = (L.map fun f => fun g => s g (f y)).sum := by
    funext g
    rw [hL]
    clear hL
    induction L with
    | nil => rfl
    | cons f L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Pi.add_apply, ih]
  rw [e]
  clear e hL
  induction L with
  | nil => exact (G m).zero_mem
  | cons f L ih =>
    rw [List.map_cons, List.sum_cons]
    exact (G m).add_mem (hs (f y)) ih

theorem asIdeal_pr (v : Place) : v.asIdeal = Ideal.span {((pr v : ℕ) : ℤ)} := by
  have h := (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have e : v.asIdeal = Ideal.span {(((Submodule.IsPrincipal.generator v.asIdeal).natAbs : ℕ) : ℤ)} := by
    rw [Int.span_natAbs]
    exact h
  rw [pr_eq e]
  exact e

section Gens

variable {G : (m : ℕ) → Submodule ℂ (Fn m)} {P : ℕ}

theorem gens_pres (hGH : ∀ m (v : Place) k, P ≤ pr v → ∀ φ ∈ G m, heckeL (adR v m k) φ ∈ G m) :
    ∀ (l : List ℕ), ∀ X ∈ gens P l, ∀ t ∈ TS G l, X t ∈ TS G l
  | [], _, h, _, _ => absurd h (Set.notMem_empty _)
  | m :: l, X, h, t, ht => by
    rcases h with ⟨v, hv, k, rfl⟩ | ⟨Y, hY, rfl⟩
    · refine ⟨fun y => ?_, fun g => ?_⟩
      · rw [A1_slice]
        exact hGH m v k hv _ (ht.1 y)
      · rw [A1_rest]
        exact Submodule.sum_mem _ fun r _ => ht.2 _
    · refine ⟨fun y => ?_, fun g => ?_⟩
      · exact pb_slice (gens_pb P l Y hY) (fun g y' => t (g, y')) (fun y' => ht.1 y') y
      · exact gens_pres hGH l Y hY _ (ht.2 g)

theorem heck_comm_G (hGK : ∀ m (v : Place), P ≤ pr v → ∀ φ ∈ G m, KInv v φ) {m : ℕ} {v v' : Place}
    (hv : P ≤ pr v) (k k' : ℕ) {φ : Fn m} (hφ : φ ∈ G m) :
    heckeL (adR v m k) (heckeL (adR v' m k') φ) = heckeL (adR v' m k') (heckeL (adR v m k) φ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [heckeL_adR_zero, heckeL_adR_zero]
  rcases Nat.eq_zero_or_pos k' with rfl | hk0'
  · rw [heckeL_adR_zero, heckeL_adR_zero]
  rcases lt_or_ge m k with hk | hk
  · rw [heckeL_adR_gt v hk, heckeL_adR_gt v hk, map_zero]
  rcases lt_or_ge m k' with hk' | hk'
  · rw [heckeL_adR_gt v' hk', heckeL_adR_gt v' hk', map_zero]
  by_cases hvv : v = v'
  · subst hvv
    exact localHeckeComm v (pr v) k k' _ _ (Fact.out) (asIdeal_pr v) hk0 hk hk0' hk'
      (isCosetReps_adR v hk) (isCosetReps_adR v hk') φ (hGK m v hv φ hφ)
  · exact heckeL_comm_of_commute (fun r hr s hs =>
      commute_of_places hvv (comp_of_reps (isCosetReps_adR v hk) r hr)
        (comp_of_reps (isCosetReps_adR v' hk') s hs)) φ

def CommOn {M : Type*} [AddCommGroup M] [Module ℂ M] (T : Submodule ℂ M) (X Y : Module.End ℂ M) : Prop :=
  ∀ t ∈ T, X (Y t) = Y (X t)

theorem A1_lift_comm {m : ℕ} {l : List ℕ} (R : Finset (GL (Fin m) FiniteAdeles))
    (Y : Module.End ℂ (LP l → ℂ)) (t : LP (m :: l) → ℂ) :
    A1 (l := l) R (liftA (m := m) Y t) = liftA (m := m) Y (A1 (l := l) R t) := by
  funext x
  obtain ⟨g, y⟩ := x
  show ∑ r ∈ R, Y (fun y' => t ((g.1, g.2 * r), y')) y = Y (fun y' => A1 (l := l) R t (g, y')) y
  rw [A1_rest, map_sum, Finset.sum_apply]

theorem gens_comm (hGK : ∀ m (v : Place), P ≤ pr v → ∀ φ ∈ G m, KInv v φ) :
    ∀ (l : List ℕ), ∀ X ∈ gens P l, ∀ Y ∈ gens P l, CommOn (TS G l) X Y
  | [], _, h, _, _ => absurd h (Set.notMem_empty _)
  | m :: l, X, hX, Y, hY => by
    intro t ht
    rcases hX with ⟨v, hv, k, rfl⟩ | ⟨X', hX', rfl⟩ <;>
      rcases hY with ⟨v', hv', k', rfl⟩ | ⟨Y', hY', rfl⟩
    · funext x
      obtain ⟨g, y⟩ := x
      have e1 := congrFun (A1_slice (adR v m k) (A1 (l := l) (adR v' m k') t) y) g
      have e2 := congrFun (A1_slice (adR v' m k') (A1 (l := l) (adR v m k) t) y) g
      show A1 (l := l) (adR v m k) (A1 (l := l) (adR v' m k') t) (g, y) =
        A1 (l := l) (adR v' m k') (A1 (l := l) (adR v m k) t) (g, y)
      rw [e1, e2, A1_slice, A1_slice, heck_comm_G hGK hv k k' (ht.1 y)]
    · exact A1_lift_comm _ _ _
    · exact (A1_lift_comm _ _ _).symm
    · funext x
      obtain ⟨g, y⟩ := x
      show X' (fun y' => Y' (fun y'' => t (g, y'')) y') y = Y' (fun y' => X' (fun y'' => t (g, y'')) y') y
      exact congrFun (gens_comm hGK l X' hX' Y' hY' _ (ht.2 g)) y

end Gens

section Restrict

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

def presT (T : Submodule ℂ M) : Subalgebra ℂ (Module.End ℂ M) where
  carrier := {X | ∀ t ∈ T, X t ∈ T}
  mul_mem' hX hY t ht := hX _ (hY t ht)
  one_mem' t ht := ht
  add_mem' hX hY t ht := T.add_mem (hX t ht) (hY t ht)
  zero_mem' t _ := T.zero_mem
  algebraMap_mem' c t ht := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact T.smul_mem c ht

def resT (T : Submodule ℂ M) : presT T →ₐ[ℂ] Module.End ℂ T where
  toFun X := X.1.restrict X.2
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' c := by
    ext t
    show (algebraMap ℂ (Module.End ℂ M) c) t.1 = ((algebraMap ℂ (Module.End ℂ T) c) t).1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

theorem resT_mem_adjoin (T : Submodule ℂ M) (S : Set (Module.End ℂ M)) (hS : S ⊆ presT T)
    {D : Module.End ℂ M} (hD : D ∈ Algebra.adjoin ℂ S) :
    resT T ⟨D, Algebra.adjoin_le hS hD⟩ ∈ Algebra.adjoin ℂ (resT T '' {Y : presT T | Y.1 ∈ S}) := by
  have h1 : (Algebra.adjoin ℂ {Y : presT T | Y.1 ∈ S}).map (presT T).val = Algebra.adjoin ℂ S := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      exact ⟨⟨X, hS hX⟩, hX, rfl⟩
  have hD' := hD
  rw [← h1] at hD'
  obtain ⟨Y, hY, hYD⟩ := Subalgebra.mem_map.mp hD'
  have e : Y = ⟨D, Algebra.adjoin_le hS hD⟩ := Subtype.ext hYD
  rw [← e, ← AlgHom.map_adjoin]
  exact Subalgebra.mem_map.mpr ⟨Y, hY, rfl⟩

end Restrict

def levSub {l : List ℕ} (T : Submodule ℂ (LP l → ℂ)) (Ξ : Set (AdelicGL (sz l)))
    (A : Submodule ℂ (Fn (sz l))) : Submodule ℂ (Ξ → T) where
  carrier := {u | ∃ ψ ∈ A, ∀ x : Ξ, (u x : LP l → ℂ) = levL l ψ x.1}
  add_mem' := by
    rintro u u' ⟨ψ, hψ, hu⟩ ⟨ψ', hψ', hu'⟩
    exact ⟨ψ + ψ', A.add_mem hψ hψ', fun x => by
      show (u x : LP l → ℂ) + (u' x : LP l → ℂ) = _
      rw [hu, hu']
      rfl⟩
  zero_mem' := ⟨0, A.zero_mem, fun x => rfl⟩
  smul_mem' := by
    rintro c u ⟨ψ, hψ, hu⟩
    exact ⟨c • ψ, A.smul_mem c hψ, fun x => by
      show c • (u x : LP l → ℂ) = _
      rw [hu]
      rfl⟩

theorem levi_eigen {G : (m : ℕ) → Submodule ℂ (Fn m)} {P : ℕ} {l : List ℕ}
    (hGfd : ∀ m, FiniteDimensional ℂ (G m))
    (hGH : ∀ m (v : Place) k, P ≤ pr v → ∀ φ ∈ G m, heckeL (adR v m k) φ ∈ G m)
    (hGK : ∀ m (v : Place), P ≤ pr v → ∀ φ ∈ G m, KInv v φ)
    {A0 B0 : Submodule ℂ (Fn (sz l))} (hB0 : B0 ≤ A0) (Ξ : Set (AdelicGL (sz l)))
    (hΞ : ∀ x ∈ Ξ, ∀ v : Place, P ≤ pr v → localComponent v x.2 = 1)
    (hN : ∀ ψ ∈ A0, NInvL l ψ) (hT : ∀ ψ ∈ A0, ∀ x ∈ Ξ, levL l ψ x ∈ TS G l)
    (hH : ∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ A0, heckeL (adR v (sz l) k) ψ ∈ A0)
    (hHB : ∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ B0, heckeL (adR v (sz l) k) ψ ∈ B0)
    (c : Place → ℕ → ℂ)
    (hc : ∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ A0, heckeL (adR v (sz l) k) ψ - c v k • ψ ∈ B0)
    (hinj : ∀ ψ ∈ A0, (∀ x ∈ Ξ, levL l ψ x = 0) → ψ = 0) {ψ0 : Fn (sz l)} (h0 : ψ0 ∈ A0)
    (h0B : ψ0 ∉ B0) :
    ∃ t ∈ TS G l, t ≠ 0 ∧ (∀ X ∈ gens P l, ∃ μ : ℂ, X t = μ • t) ∧
      ∀ v : Place, P ≤ pr v → ∀ k, Dop v l k t = c v k • t := by
  classical
  set T := TS G l with hTdef
  have : FiniteDimensional ℂ T := finiteDimensional_TS hGfd l
  have hgP : gens P l ⊆ presT T := fun X hX t ht => gens_pres hGH l X hX t ht
  have hDP : ∀ v : Place, P ≤ pr v → ∀ k, Dop v l k ∈ presT T := fun v hv k =>
    Algebra.adjoin_le hgP (Dop_mem P hv l k)
  let a : {X // X ∈ gens P l} → Module.End ℂ T := fun X => resT T ⟨X.1, hgP X.2⟩
  let d : {q : Place × ℕ // P ≤ pr q.1} → Module.End ℂ T := fun q =>
    resT T ⟨Dop q.1.1 l q.1.2, hDP q.1.1 q.2 q.1.2⟩
  have haa : ∀ i j, Commute (a i) (a j) := fun i j =>
    LinearMap.ext fun t => Subtype.ext (gens_comm hGK l i.1 i.2 j.1 j.2 t.1 t.2)
  have hdA : ∀ q, d q ∈ Algebra.adjoin ℂ (Set.range a) := by
    intro q
    have h := resT_mem_adjoin T (gens P l) hgP (Dop_mem P q.2 l q.1.2)
    have e : resT T '' {Y : presT T | Y.1 ∈ gens P l} = Set.range a := by
      ext Y
      constructor
      · rintro ⟨Y, hY, rfl⟩
        exact ⟨⟨Y.1, hY⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.1, hgP i.2⟩, i.2, rfl⟩
    rw [e] at h
    exact h
  have had : ∀ i q, Commute (a i) (d q) := fun i q =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hdA q) (by
      rintro _ ⟨j, rfl⟩
      exact haa i j)
  have hdd : ∀ q q', Commute (d q) (d q') := fun q q' =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hdA q') (by
      rintro _ ⟨j, rfl⟩
      exact (had j q).symm)
  set Λ := levSub T Ξ A0
  set ΛY := levSub T Ξ B0
  have hstab : ∀ (A : Submodule ℂ (Fn (sz l))), A ≤ A0 →
      (∀ v : Place, P ≤ pr v → ∀ k, ∀ ψ ∈ A, heckeL (adR v (sz l) k) ψ ∈ A) →
      ∀ q, d q ∈ stab (levSub T Ξ A) := by
    rintro A hA hHA ⟨⟨v, k⟩, hv⟩ u ⟨ψ, hψ, hu⟩
    refine ⟨heckeL (adR v (sz l) k) ψ, hHA v hv k ψ hψ, fun x => ?_⟩
    show Dop v l k (u x : LP l → ℂ) = _
    rw [hu, levL_hecke v l ψ (hN ψ (hA hψ)) x.1 (hΞ x.1 x.2 v hv) k]
  have hu : (fun x : Ξ => (⟨levL l ψ0 x.1, hT ψ0 h0 x.1 x.2⟩ : T)) ∈ Λ := ⟨ψ0, h0, fun _ => rfl⟩
  have huY : (fun x : Ξ => (⟨levL l ψ0 x.1, hT ψ0 h0 x.1 x.2⟩ : T)) ∉ ΛY := by
    rintro ⟨ψ, hψ, hu⟩
    apply h0B
    have e := hinj (ψ0 - ψ) (A0.sub_mem h0 (hB0 hψ)) fun x hx => by
      have := hu ⟨x, hx⟩
      funext y
      have := congrFun this y
      simp only at this
      show ψ0 (emb l y * x) - ψ (emb l y * x) = 0
      rw [sub_eq_zero]
      exact this
    rw [sub_eq_zero.mp e]
    exact hψ
  have hcΛ : ∀ q, ∀ u ∈ Λ, (fun x => d q (u x) - (fun q => c q.1.1 q.1.2) q • u x) ∈ ΛY := by
    rintro ⟨⟨v, k⟩, hv⟩ u ⟨ψ, hψ, hu⟩
    refine ⟨heckeL (adR v (sz l) k) ψ - c v k • ψ, hc v hv k ψ hψ, fun x => ?_⟩
    show Dop v l k (u x : LP l → ℂ) - c v k • (u x : LP l → ℂ) = _
    rw [hu, ← levL_hecke v l ψ (hN ψ hψ) x.1 (hΞ x.1 x.2 v hv) k]
    rfl
  obtain ⟨t, ht0, hta, htd⟩ := exists_eigen_levi a d haa had hdd (fun q => c q.1.1 q.1.2) Λ ΛY
    (hstab A0 le_rfl hH) (hstab B0 hB0 hHB) hcΛ hu huY
  refine ⟨t.1, t.2, fun h => ht0 (Subtype.ext h), fun X hX => ?_, fun v hv k => ?_⟩
  · obtain ⟨μ, hμ⟩ := hta ⟨X, hX⟩
    exact ⟨μ, congrArg Subtype.val hμ⟩
  · exact congrArg Subtype.val (htd ⟨⟨v, k⟩, hv⟩)

end Selberg.Automorphic.Cusp
