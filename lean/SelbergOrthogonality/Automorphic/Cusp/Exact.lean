module

public import SelbergOrthogonality.Automorphic.Cusp.CuspSet
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open Filter Finset IsDedekindDomain
open scoped Topology

namespace Selberg.Automorphic.Cusp

section Lin

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*}

theorem pow_mem_of_mapsTo {S : M →ₗ[ℂ] M} {U : Submodule ℂ M} (hU : ∀ x ∈ U, S x ∈ U) :
    ∀ k : ℕ, ∀ x ∈ U, (S ^ k) x ∈ U
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
    rw [pow_succ', Module.End.mul_apply]
    exact hU _ (pow_mem_of_mapsTo hU k x hx)

theorem comm_pow {S T : M →ₗ[ℂ] M} {F : Submodule ℂ M} (hSF : ∀ x ∈ F, S x ∈ F)
    (hc : ∀ x ∈ F, T (S x) = S (T x)) : ∀ k : ℕ, ∀ x ∈ F, T ((S ^ k) x) = (S ^ k) (T x)
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      hc _ (pow_mem_of_mapsTo hSF k x hx), comm_pow hSF hc k x hx]

theorem exists_common_ker_nilp (F : Submodule ℂ M) (S : ι → M →ₗ[ℂ] M)
    (hcomm : ∀ i j, ∀ x ∈ F, S i (S j x) = S j (S i x)) :
    ∀ (N : ℕ) (U : Submodule ℂ M), FiniteDimensional ℂ U → Module.finrank ℂ U ≤ N → U ≤ F →
      U ≠ ⊥ → (∀ i, ∀ x ∈ U, S i x ∈ U) → (∀ i, ∃ m : ℕ, ∀ x ∈ U, (S i ^ m) x = 0) →
      ∃ x ∈ U, x ≠ 0 ∧ ∀ i, S i x = 0
  | 0, U, _, hN, _, hU0, _, _ => by
    exact absurd (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hN)) hU0
  | N + 1, U, hfd, hN, hUF, hU0, hinv, hnil => by
    by_cases hall : ∀ i, ∀ x ∈ U, S i x = 0
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      exact ⟨x, hx, hx0, fun i => hall i x hx⟩
    push Not at hall
    obtain ⟨i₀, x₀, hx₀U, hx₀⟩ := hall
    set K : Submodule ℂ M := U ⊓ LinearMap.ker (S i₀) with hKdef
    have hKU : K < U := lt_of_le_of_ne inf_le_left fun h => hx₀ (by
      have : x₀ ∈ K := h ▸ hx₀U
      exact this.2)
    have hK0 : K ≠ ⊥ := by
      obtain ⟨y, hyU, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      obtain ⟨m, hm⟩ := hnil i₀
      have hex : ∃ k, (S i₀ ^ k) y = 0 := ⟨m, hm y hyU⟩
      classical
      set k₀ := Nat.find hex
      have hk₀ : (S i₀ ^ k₀) y = 0 := Nat.find_spec hex
      have hk₀0 : k₀ ≠ 0 := fun h => hy0 (by rw [h] at hk₀; simpa using hk₀)
      have hmin : (S i₀ ^ (k₀ - 1)) y ≠ 0 := Nat.find_min hex (by omega)
      refine Submodule.ne_bot_iff _ |>.mpr ⟨(S i₀ ^ (k₀ - 1)) y,
        ⟨pow_mem_of_mapsTo (hinv i₀) _ y hyU, ?_⟩, hmin⟩
      show (S i₀) ((S i₀ ^ (k₀ - 1)) y) = 0
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel
        (Nat.pos_of_ne_zero hk₀0)]
      exact hk₀
    have hKfd : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le inf_le_left
    have hKN : Module.finrank ℂ K ≤ N := by
      have := Submodule.finrank_lt_finrank_of_lt hKU
      omega
    obtain ⟨x, hxK, hx0, hx⟩ := exists_common_ker_nilp F S hcomm N K hKfd hKN
      (inf_le_left.trans hUF) hK0 (fun j x hx => ⟨hinv j x hx.1, by
        show (S i₀) ((S j) x) = 0
        rw [hcomm i₀ j x (hUF hx.1), (show (S i₀) x = 0 from hx.2), map_zero]⟩)
      fun j => by
        obtain ⟨m, hm⟩ := hnil j
        exact ⟨m, fun x hx => hm x hx.1⟩
    exact ⟨x, hxK.1, hx0, hx⟩

theorem exists_common_ker (F W : Submodule ℂ M) (S : ι → M →ₗ[ℂ] M)
    (hcomm : ∀ i j, ∀ x ∈ F, S i (S j x) = S j (S i x)) (hSF : ∀ i, ∀ x ∈ F, S i x ∈ F)
    (hSW : ∀ i, ∀ x ∈ F, S i x ∈ W) :
    ∀ (N : ℕ) (U : Submodule ℂ M), FiniteDimensional ℂ U → Module.finrank ℂ U ≤ N → U ≤ F →
      ¬ U ≤ W → (∀ i, ∀ x ∈ U, S i x ∈ U) → ∃ x ∈ U, x ≠ 0 ∧ ∀ i, S i x = 0
  | 0, U, _, hN, _, hUW, _ => by
    rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hN)] at hUW
    exact absurd bot_le hUW
  | N + 1, U, hfd, hN, hUF, hUW, hinv => by
    have hU0 : U ≠ ⊥ := fun h => hUW (h ▸ bot_le)
    by_cases hnil : ∀ i, ∃ m : ℕ, ∀ x ∈ U, (S i ^ m) x = 0
    · exact exists_common_ker_nilp F S hcomm _ U hfd le_rfl hUF hU0 hinv hnil
    push Not at hnil
    obtain ⟨i₀, hi₀⟩ := hnil
    set f : Module.End ℂ U := (S i₀).restrict (hinv i₀)
    have hfpow : ∀ k : ℕ, ∀ y : U, ((f ^ k) y : M) = (S i₀ ^ k) y := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
        rfl
    obtain ⟨N₀, hN₀, hcompl⟩ := ((eventually_ge_atTop 1).and
      (LinearMap.eventually_isCompl_ker_pow_range_pow f)).exists
    set G : Submodule ℂ M := U ⊓ LinearMap.ker (S i₀ ^ N₀) with hGdef
    have hGU : G < U := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      obtain ⟨x, hxU, hx⟩ := hi₀ N₀
      have : x ∈ G := h ▸ hxU
      exact hx this.2
    have hcover : ∀ x ∈ U, ∃ g ∈ G, x - g ∈ W := by
      intro x hx
      have hmem : (⟨x, hx⟩ : U) ∈ LinearMap.ker (f ^ N₀) ⊔ LinearMap.range (f ^ N₀) := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hb
      refine ⟨a, ⟨a.2, ?_⟩, ?_⟩
      · show (S i₀ ^ N₀) (a : M) = 0
        rw [← hfpow, LinearMap.mem_ker.mp ha]
        rfl
      · have e : x - a = ((f ^ N₀) c : M) := by
          have h := congrArg (fun z : U => (z : M)) hab
          simp only [Submodule.coe_add] at h
          rw [← h]
          abel
        rw [e, hfpow]
        obtain ⟨N₁, rfl⟩ : ∃ N₁, N₀ = N₁ + 1 := ⟨N₀ - 1, by omega⟩
        rw [pow_succ', Module.End.mul_apply]
        exact hSW i₀ _ (hUF (pow_mem_of_mapsTo (hinv i₀) N₁ _ c.2))
    have hGW : ¬ G ≤ W := by
      intro hG
      apply hUW
      intro x hx
      obtain ⟨g, hg, hxg⟩ := hcover x hx
      have := W.add_mem hxg (hG hg)
      rwa [sub_add_cancel] at this
    have hGfd : FiniteDimensional ℂ G := Submodule.finiteDimensional_of_le inf_le_left
    have hGN : Module.finrank ℂ G ≤ N := by
      have := Submodule.finrank_lt_finrank_of_lt hGU
      omega
    obtain ⟨x, hxG, hx0, hx⟩ := exists_common_ker F W S hcomm hSF hSW N G hGfd hGN
      (inf_le_left.trans hUF) hGW (fun j x hx => ⟨hinv j x hx.1, by
        show (S i₀ ^ N₀) ((S j) x) = 0
        rw [← comm_pow (hSF i₀) (fun y hy => hcomm j i₀ y hy) N₀ x (hUF hx.1),
          (show (S i₀ ^ N₀) x = 0 from hx.2), map_zero]⟩)
    exact ⟨x, hxG.1, hx0, hx⟩

theorem exists_common_eigen (F W : Submodule ℂ M) [FiniteDimensional ℂ F] (hFW : ¬ F ≤ W)
    (T : ι → M →ₗ[ℂ] M) (μ : ι → ℂ) (hTF : ∀ i, ∀ x ∈ F, T i x ∈ F)
    (hcomm : ∀ i j, ∀ x ∈ F, T i (T j x) = T j (T i x))
    (hmod : ∀ i, ∀ x ∈ F, T i x - μ i • x ∈ W) :
    ∃ x ∈ F, x ≠ 0 ∧ ∀ i, T i x = μ i • x := by
  set S : ι → M →ₗ[ℂ] M := fun i => T i - μ i • LinearMap.id
  have hS : ∀ i x, S i x = T i x - μ i • x := fun _ _ => rfl
  have hSF : ∀ i, ∀ x ∈ F, S i x ∈ F := fun i x hx => by
    rw [hS]
    exact F.sub_mem (hTF i x hx) (F.smul_mem _ hx)
  have hSc : ∀ i j, ∀ x ∈ F, S i (S j x) = S j (S i x) := fun i j x hx => by
    simp only [hS, map_sub, map_smul, hcomm i j x hx]
    module
  obtain ⟨x, hx, hx0, hker⟩ := exists_common_ker F W S hSc hSF (fun i x hx => hmod i x hx) _ F
    inferInstance le_rfl le_rfl hFW hSF
  exact ⟨x, hx, hx0, fun i => sub_eq_zero.mp (hker i)⟩

end Lin

open Selberg Reduce

variable {n : ℕ}

def heckeL (R : Finset (GL (Fin n) FiniteAdeles)) : Fn n →ₗ[ℂ] Fn n := ∑ r ∈ R, rightFiniteL r

theorem heckeL_apply (R : Finset (GL (Fin n) FiniteAdeles)) (φ : Fn n) :
    heckeL R φ = ∑ r ∈ R, rightFinite r φ := by
  rw [heckeL, LinearMap.sum_apply]
  rfl

def satakeCoef (n p k : ℕ) (β : Fin n → ℂ) : ℂ :=
  (((p : ℝ) ^ ((k * (n - k) : ℕ) / 2 : ℝ) : ℝ) : ℂ) * (univ.val.map β).esymm k

def KInv (v : Place) (φ : Fn n) : Prop := ∀ κ ∈ localMaximalCompact v, rightFinite κ φ = φ

def ExactAt (φ : Fn n) (p : ℕ) (β : Fin n → ℂ) : Prop :=
  ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} → KInv v φ ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ R, IsCosetReps v p k R → heckeL R φ = satakeCoef n p k β • φ

def LocalHeckeComm (n : ℕ) : Prop :=
  ∀ (v : Place) (p k k' : ℕ) (R R' : Finset (GL (Fin n) FiniteAdeles)), p.Prime →
    v.asIdeal = Ideal.span {(p : ℤ)} → 1 ≤ k → k ≤ n → 1 ≤ k' → k' ≤ n →
    IsCosetReps v p k R → IsCosetReps v p k' R' → ∀ φ : Fn n, KInv v φ →
    heckeL R (heckeL R' φ) = heckeL R' (heckeL R φ)

theorem localComponent_eq_one_of_mem {v : Place} {p k : ℕ} {r : GL (Fin n) FiniteAdeles}
    (hr : r ∈ heckeDoubleCoset v p k) {w : Place} (hw : w ≠ v) : localComponent w r = 1 := by
  obtain ⟨κ₁, hκ₁, κ₂, hκ₂, t, ht, rfl⟩ := hr
  rw [localComponent_mul, localComponent_mul, hκ₁.1 w hw, hκ₂.1 w hw, ht.1 w hw, one_mul, one_mul]

theorem commute_of_places {v v' : Place} (hvv : v ≠ v') {r s : GL (Fin n) FiniteAdeles}
    (hr : ∀ w, w ≠ v → localComponent w r = 1) (hs : ∀ w, w ≠ v' → localComponent w s = 1) :
    r * s = s * r := by
  refine Units.ext (matrix_ext_loc fun w => ?_)
  rw [Units.val_mul, Units.val_mul, loc_mul, loc_mul, ← localComponent_eq_loc,
    ← localComponent_eq_loc]
  by_cases hw : w = v
  · subst hw
    rw [hs w hvv, one_mul, mul_one]
  · rw [hr w hw, one_mul, mul_one]

theorem heckeL_comm_of_commute {R S : Finset (GL (Fin n) FiniteAdeles)}
    (h : ∀ r ∈ R, ∀ s ∈ S, r * s = s * r) (φ : Fn n) :
    heckeL R (heckeL S φ) = heckeL S (heckeL R φ) := by
  simp only [heckeL_apply, rightFinite_sum, rightFinite_rightFinite]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun r hr => by rw [h r hr s hs]

theorem nat_eq_of_span_eq {p q : ℕ} (h : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)}) : p = q := by
  have h1 : (q : ℤ) ∣ p := Ideal.span_singleton_le_span_singleton.mp h.le
  have h2 : (p : ℤ) ∣ q := Ideal.span_singleton_le_span_singleton.mp h.ge
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h2) (Int.natCast_dvd_natCast.mp h1)

theorem satakeAt_mod {V W : Submodule ℂ (Fn n)} {p : ℕ} {β : Fin n → ℂ} (h : SatakeAt V W p β)
    {v : Place} (hv : v.asIdeal = Ideal.span {(p : ℤ)}) {φ : Fn n} (hφ : φ ∈ V) (hK : KInv v φ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) : heckeL R φ - satakeCoef n p k β • φ ∈ W := by
  rw [heckeL_apply]
  exact h.2 v hv φ hφ (fun κ hκ => by rw [hK κ hκ, sub_self]; exact W.zero_mem) k hk1 hkn R hR

theorem exists_exact_of_space {V W : Submodule ℂ (Fn n)} {β : ℕ → Fin n → ℂ} {P : ℕ}
    (hβ : ∀ p, P ≤ p → p.Prime → SatakeAt V W p (β p))
    (F : Submodule ℂ (Fn n)) [FiniteDimensional ℂ F] (hFV : F ≤ V) (hFW : ¬ F ≤ W)
    (hK : ∀ p, P ≤ p → p.Prime → ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ φ ∈ F, KInv v φ)
    (hT : ∀ p, P ≤ p → p.Prime → ∀ v : Place, v.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ k, 1 ≤ k → k ≤ n → ∀ R, IsCosetReps v p k R → ∀ φ ∈ F, heckeL R φ ∈ F)
    (hloc : LocalHeckeComm n) :
    ∃ φ ∈ V, φ ≠ 0 ∧ ∀ p, P ≤ p → p.Prime → ExactAt φ p (β p) := by
  let ι := {x : ℕ × Place × ℕ × Finset (GL (Fin n) FiniteAdeles) //
    P ≤ x.1 ∧ x.1.Prime ∧ x.2.1.asIdeal = Ideal.span {(x.1 : ℤ)} ∧ 1 ≤ x.2.2.1 ∧
      x.2.2.1 ≤ n ∧ IsCosetReps x.2.1 x.1 x.2.2.1 x.2.2.2}
  have hcomm : ∀ i j : ι, ∀ x ∈ F, heckeL i.1.2.2.2 (heckeL j.1.2.2.2 x) =
      heckeL j.1.2.2.2 (heckeL i.1.2.2.2 x) := by
    rintro ⟨⟨p, v, k, R⟩, hP, hp, hv, hk1, hkn, hR⟩ ⟨⟨q, w, l, S⟩, hQ, hq, hw, hl1, hln, hS⟩ x hx
    by_cases hvw : v = w
    · subst hvw
      have hpq : p = q := nat_eq_of_span_eq (hv.symm.trans hw)
      subst hpq
      exact hloc v p k l R S hp hv hk1 hkn hl1 hln hR hS x (hK p hP hp v hv x hx)
    · exact heckeL_comm_of_commute (fun r hr s hs => commute_of_places hvw
        (fun u hu => localComponent_eq_one_of_mem (hR.1 r hr) hu)
        (fun u hu => localComponent_eq_one_of_mem (hS.1 s hs) hu)) x
  obtain ⟨φ, hφF, hφ0, hφ⟩ := exists_common_eigen F W hFW (fun i : ι => heckeL i.1.2.2.2)
    (fun i => satakeCoef n i.1.1 i.1.2.2.1 (β i.1.1))
    (fun ⟨⟨p, v, k, R⟩, hP, hp, hv, hk1, hkn, hR⟩ x hx => hT p hP hp v hv k hk1 hkn R hR x hx)
    hcomm
    (fun ⟨⟨p, v, k, R⟩, hP, hp, hv, hk1, hkn, hR⟩ x hx =>
      satakeAt_mod (hβ p hP hp) hv (hFV hx) (hK p hP hp v hv x hx) hk1 hkn hR)
  refine ⟨φ, hFV hφF, hφ0, fun p hP hp v hv => ⟨hK p hP hp v hv φ hφF, fun k hk1 hkn R hR => ?_⟩⟩
  exact hφ ⟨⟨p, v, k, R⟩, hP, hp, hv, hk1, hkn, hR⟩

theorem valued_natCast_inv (v : Place) {N : ℕ} (hN : ((N : ℤ)) ∉ v.asIdeal) :
    Valued.v ((N : Loc v)⁻¹) = 1 := by
  have e : (N : Loc v) = algebraMap ℚ (Loc v) ((N : ℤ) : ℚ) := by simp
  rw [map_inv₀, e, valued_algebraMap, show ((N : ℤ) : ℚ) = algebraMap ℤ ℚ (N : ℤ) by simp,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.mpr hN,
    inv_one]

theorem isCompact_intMat :
    IsCompact {A : Matrix (Fin n) (Fin n) FiniteAdeles | ∀ i j, A i j ∈ intAdeles} := by
  have : {A : Matrix (Fin n) (Fin n) FiniteAdeles | ∀ i j, A i j ∈ intAdeles} =
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => (intAdeles : Set FiniteAdeles) := by
    ext A
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_intAdeles

theorem one_matrix_apply_at (w : Place) (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j w = (1 : Matrix (Fin n) (Fin n) (Loc w)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one (evalAt w)
  · exact map_zero (evalAt w)

theorem localComponent_inv_eq_one {v : Place} {κ : GL (Fin n) FiniteAdeles}
    (hκ : κ ∈ localMaximalCompact v) {w : Place} (hw : w ≠ v) : localComponent w κ⁻¹ = 1 := by
  have h := localComponent_mul w κ⁻¹ κ
  rw [inv_mul_cancel, hκ.1 w hw, mul_one] at h
  rw [← h]
  simp only [localComponent, Units.val_one]
  exact Matrix.map_one (evalAt w) (map_zero _) (map_one _)

def scaled (N : ℕ) (v : Place) (X : Matrix (Fin n) (Fin n) FiniteAdeles) :
    Matrix (Fin n) (Fin n) FiniteAdeles :=
  Matrix.of fun i j => (X - 1) i j * singleAt v ((N : Loc v)⁻¹)

theorem scaled_mem {v : Place} {N : ℕ} (hN : ((N : ℤ)) ∉ v.asIdeal) {X : Matrix (Fin n) (Fin n) FiniteAdeles}
    (hX : ∀ i j, X i j v ∈ v.adicCompletionIntegers ℚ) :
    ∀ i j, scaled N v X i j ∈ intAdeles := by
  intro i j w
  rw [scaled, Matrix.of_apply]
  by_cases hw : w = v
  · subst hw
    rw [finiteAdeles_mul_apply, singleAt_self]
    refine mul_mem ?_ (by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      exact (valued_natCast_inv w hN).le)
    rw [Matrix.sub_apply, finiteAdeles_sub_apply, one_matrix_apply_at]
    refine sub_mem (hX i j) ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [finiteAdeles_mul_apply, singleAt_of_ne hw, mul_zero]
    exact zero_mem _

theorem scaled_eq {v : Place} {N : ℕ} (hN0 : N ≠ 0) {X : Matrix (Fin n) (Fin n) FiniteAdeles}
    (hX : ∀ w, w ≠ v → loc w X = 1) :
    (1 : Matrix (Fin n) (Fin n) FiniteAdeles) + (N : FiniteAdeles) • scaled N v X = X := by
  refine Matrix.ext fun i j => FiniteAdeleRing.ext ℚ fun w => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, scaled, Matrix.of_apply]
  show (1 : Matrix (Fin n) (Fin n) FiniteAdeles) i j w +
    ((N : FiniteAdeles) * ((X - 1) i j * singleAt v ((N : Loc v)⁻¹))) w = X i j w
  rw [finiteAdeles_mul_apply, finiteAdeles_mul_apply, one_matrix_apply_at]
  by_cases hw : w = v
  · subst hw
    rw [singleAt_self, Matrix.sub_apply, finiteAdeles_sub_apply, one_matrix_apply_at]
    have hN : (N : Loc w) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (Loc w))]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN0)
    have e : ((N : FiniteAdeles) w) = (N : Loc w) := map_natCast (evalAt w) N
    rw [e]
    field_simp
    ring
  · rw [singleAt_of_ne hw, mul_zero, mul_zero, add_zero]
    have := congrFun (congrFun (hX w hw) i) j
    rw [loc_apply] at this
    rw [this]

theorem exists_level (U : Subgroup (GL (Fin n) FiniteAdeles))
    (hU : IsOpen (U : Set (GL (Fin n) FiniteAdeles))) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v : Place, ((N : ℤ)) ∉ v.asIdeal →
      localMaximalCompact (n := n) v ⊆ (U : Set (GL (Fin n) FiniteAdeles)) := by
  obtain ⟨t, ht, htU⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hU
  set S := {A : Matrix (Fin n) (Fin n) FiniteAdeles | ∀ i j, A i j ∈ intAdeles}
  set Ψ : FiniteAdeles → Matrix (Fin n) (Fin n) FiniteAdeles × Matrix (Fin n) (Fin n) FiniteAdeles →
      Matrix (Fin n) (Fin n) FiniteAdeles × (Matrix (Fin n) (Fin n) FiniteAdeles)ᵐᵒᵖ :=
    fun x y => (1 + x • y.1, MulOpposite.op (1 + x • y.2)) with hΨdef
  have hΨ : Continuous fun z : FiniteAdeles × (Matrix (Fin n) (Fin n) FiniteAdeles ×
      Matrix (Fin n) (Fin n) FiniteAdeles) => Ψ z.1 z.2 :=
    (continuous_const.add (continuous_fst.smul (continuous_fst.comp continuous_snd))).prodMk
      (MulOpposite.continuous_op.comp
        (continuous_const.add (continuous_fst.smul (continuous_snd.comp continuous_snd))))
  have h1 : ∀ y, Ψ 0 y ∈ t := by
    intro y
    have : (1 : GL (Fin n) FiniteAdeles) ∈ Units.embedProduct _ ⁻¹' t := htU ▸ U.one_mem
    simpa [hΨdef] using this
  have hev : ∀ᶠ x in 𝓝 (0 : FiniteAdeles), ∀ y ∈ S ×ˢ S, Ψ x y ∈ t :=
    (isCompact_intMat.prod isCompact_intMat).eventually_forall_of_forall_eventually fun y _ =>
      hΨ.continuousAt (x := ((0 : FiniteAdeles), y)) |>.preimage_mem_nhds (ht.mem_nhds (h1 y))
  obtain ⟨N, hN0, hN⟩ := exists_natCast_mul_mem_of_isCompact (K := {1}) isCompact_singleton hev
  have hNt := hN 1 rfl
  rw [mul_one] at hNt
  refine ⟨N, hN0, fun v hv κ hκ => ?_⟩
  have hA := scaled_mem (X := (κ : Matrix (Fin n) (Fin n) FiniteAdeles)) hv hκ.2.1
  have hB := scaled_mem (X := ((κ⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles))
    hv hκ.2.2
  have key := hNt (scaled N v (κ : Matrix (Fin n) (Fin n) FiniteAdeles),
    scaled N v ((κ⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles)) ⟨hA, hB⟩
  rw [hΨdef] at key
  simp only at key
  rw [scaled_eq hN0 (fun w hw => hκ.1 w hw),
    scaled_eq hN0 (fun w hw => localComponent_inv_eq_one hκ hw)] at key
  rw [← htU]
  exact key

theorem inv_mem_localMaximalCompact {v : Place} {κ : GL (Fin n) FiniteAdeles}
    (hκ : κ ∈ localMaximalCompact v) : κ⁻¹ ∈ localMaximalCompact v :=
  ⟨fun w hw => localComponent_inv_eq_one hκ hw, hκ.2.2, by rw [inv_inv]; exact hκ.2.1⟩

theorem mul_mem_heckeDoubleCoset {v : Place} {p k : ℕ} {κ r : GL (Fin n) FiniteAdeles}
    (hκ : κ ∈ localMaximalCompact v) (hr : r ∈ heckeDoubleCoset v p k) :
    κ * r ∈ heckeDoubleCoset v p k := by
  obtain ⟨κ₁, h1, κ₂, h2, t, ht, rfl⟩ := hr
  exact ⟨κ * κ₁, mul_mem_localMaximalCompact hκ h1, κ₂, h2, t, ht, by simp only [mul_assoc]⟩

theorem cosetPerm_exists {v : Place} {p k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) {κ : GL (Fin n) FiniteAdeles} (hκ : κ ∈ localMaximalCompact v)
    {r : GL (Fin n) FiniteAdeles} (hr : r ∈ R) :
    ∃ r' ∈ R, r'⁻¹ * (κ * r) ∈ localMaximalCompact v := by
  obtain ⟨r', ⟨hr', h⟩, -⟩ := hR.2 (κ * r) (mul_mem_heckeDoubleCoset hκ (hR.1 r hr))
  exact ⟨r', hr', h⟩

theorem cosetPerm_unique {v : Place} {p k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) {x : GL (Fin n) FiniteAdeles} (hx : x ∈ heckeDoubleCoset v p k)
    {a b : GL (Fin n) FiniteAdeles} (ha : a ∈ R) (hax : a⁻¹ * x ∈ localMaximalCompact v)
    (hb : b ∈ R) (hbx : b⁻¹ * x ∈ localMaximalCompact v) : a = b :=
  (hR.2 x hx).unique ⟨ha, hax⟩ ⟨hb, hbx⟩

theorem sum_rightFinite_mul_left {v : Place} {p k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) {κ : GL (Fin n) FiniteAdeles} (hκ : κ ∈ localMaximalCompact v)
    {ψ : Fn n} (hψ : KInv v ψ) :
    ∑ r ∈ R, rightFinite (κ * r) ψ = ∑ r ∈ R, rightFinite r ψ := by
  classical
  choose σ hσ using fun r (hr : r ∈ R) => cosetPerm_exists hR hκ hr
  choose τ hτ using fun r (hr : r ∈ R) => cosetPerm_exists hR (inv_mem_localMaximalCompact hκ) hr
  refine Finset.sum_bij' (fun r hr => σ r hr) (fun r hr => τ r hr) (fun r hr => (hσ r hr).1)
    (fun r hr => (hτ r hr).1) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_)
  · refine (cosetPerm_unique hR (mul_mem_heckeDoubleCoset (inv_mem_localMaximalCompact hκ)
      (hR.1 _ (hσ r hr).1)) (hτ _ (hσ r hr).1).1 (hτ _ (hσ r hr).1).2 hr ?_)
    have := inv_mem_localMaximalCompact (hσ r hr).2
    simpa [mul_assoc] using this
  · refine (cosetPerm_unique hR (mul_mem_heckeDoubleCoset hκ (hR.1 _ (hτ r hr).1))
      (hσ _ (hτ r hr).1).1 (hσ _ (hτ r hr).1).2 hr ?_)
    have := inv_mem_localMaximalCompact (hτ r hr).2
    simpa [mul_assoc] using this
  · have e : κ * r = σ r hr * ((σ r hr)⁻¹ * (κ * r)) := by group
    rw [e, ← rightFinite_rightFinite, hψ _ (hσ r hr).2]

theorem commute_of_support {v : Place} {r s : GL (Fin n) FiniteAdeles}
    (hr : ∀ w, w ≠ v → localComponent w r = 1) (hs : localComponent v s = 1) :
    r * s = s * r := by
  refine Units.ext (matrix_ext_loc fun w => ?_)
  rw [Units.val_mul, Units.val_mul, loc_mul, loc_mul, ← localComponent_eq_loc,
    ← localComponent_eq_loc]
  by_cases hw : w = v
  · subst hw
    rw [hs, one_mul, mul_one]
  · rw [hr w hw, one_mul, mul_one]

theorem heckeL_level {v : Place} {p k : ℕ} {R : Finset (GL (Fin n) FiniteAdeles)}
    (hR : IsCosetReps v p k R) {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hKU : localMaximalCompact v ⊆ (U : Set (GL (Fin n) FiniteAdeles)))
    (hsplit : ∀ u ∈ U, ∃ κ ∈ localMaximalCompact v, ∃ u' ∈ U, localComponent v u' = 1 ∧ u = κ * u')
    {ψ : Fn n} (hψ : ∀ u ∈ U, rightFinite u ψ = ψ) :
    ∀ u ∈ U, rightFinite u (heckeL R ψ) = heckeL R ψ := by
  intro u hu
  obtain ⟨κ, hκ, u', hu', hv, rfl⟩ := hsplit u hu
  rw [heckeL_apply, rightFinite_sum]
  simp only [rightFinite_rightFinite]
  have e : ∀ r ∈ R, rightFinite (κ * u' * r) ψ = rightFinite (κ * r) ψ := fun r hr => by
    rw [mul_assoc, ← commute_of_support (fun w hw => localComponent_eq_one_of_mem (hR.1 r hr) hw) hv,
      ← mul_assoc, ← rightFinite_rightFinite, hψ u' hu']
  rw [Finset.sum_congr rfl e]
  exact sum_rightFinite_mul_left hR hκ fun κ' hκ' => hψ κ' (hKU hκ')

theorem localMaximalCompact_le_Kf (v : Place) :
    localMaximalCompact (n := n) v ⊆ (Kf n : Set (GL (Fin n) FiniteAdeles)) := by
  intro κ hκ w
  by_cases hw : w = v
  · subst hw
    exact ⟨fun i j => hκ.2.1 i j, fun i j => hκ.2.2 i j⟩
  · refine ⟨?_, ?_⟩
    · rw [← localComponent_eq_loc, hκ.1 w hw]
      exact isIntMat_one w
    · rw [← localComponent_eq_loc, localComponent_inv_eq_one hκ hw]
      exact isIntMat_one w

theorem split_Kf {v : Place} {U : Subgroup (GL (Fin n) FiniteAdeles)}
    (hKU : localMaximalCompact v ⊆ (U : Set (GL (Fin n) FiniteAdeles))) :
    ∀ u ∈ U ⊓ Kf n, ∃ κ ∈ localMaximalCompact v, ∃ u' ∈ U ⊓ Kf n,
      localComponent v u' = 1 ∧ u = κ * u' := by
  intro u hu
  set κ : GL (Fin n) FiniteAdeles := liftGL v (Matrix.GeneralLinearGroup.map (evalAt v) u)
  have hκv : localComponent v κ = localComponent v u := by
    rw [localComponent_eq_loc, loc_liftGL_self]
    rfl
  have hκ : κ ∈ localMaximalCompact v := by
    refine ⟨fun w hw => ?_, ?_, ?_⟩
    · rw [localComponent_eq_loc]
      exact loc_liftMat_of_ne hw _
    · rw [hκv]
      exact (hu.2 v).1
    · have e : localComponent v κ⁻¹ = localComponent v u⁻¹ := by
        rw [localComponent_eq_loc, ← map_inv, loc_liftGL_self]
        rfl
      rw [e]
      exact (hu.2 v).2
  have hκU : κ ∈ U ⊓ Kf n := ⟨hKU hκ, localMaximalCompact_le_Kf v hκ⟩
  refine ⟨κ, hκ, κ⁻¹ * u, (U ⊓ Kf n).mul_mem ((U ⊓ Kf n).inv_mem hκU) hu, ?_, by group⟩
  have h1 := localComponent_mul v κ⁻¹ κ
  rw [inv_mul_cancel, hκv] at h1
  rw [localComponent_mul, ← h1]
  simp only [localComponent, Units.val_one]
  exact Matrix.map_one (evalAt v) (map_zero _) (map_one _)

end Selberg.Automorphic.Cusp
