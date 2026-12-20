module

public import SelbergOrthogonality.Automorphic.Cusp.LeviGlobal

@[expose] public section

noncomputable section

open Finset Matrix Selberg.Automorphic.Local Selberg.Automorphic.RS Selberg.Automorphic.Reduce

namespace Selberg.Automorphic.Cusp

open Selberg

@[reducible] def sz : List ℕ → ℕ
  | [] => 0
  | m :: l => m + sz l

@[reducible] def LP : List ℕ → Type
  | [] => Unit
  | m :: l => AdelicGL m × LP l

def emb : (l : List ℕ) → LP l → AdelicGL (sz l)
  | [] => fun _ => 1
  | m :: l => fun x => blkAd (x : AdelicGL m × LP l).1 (emb l (x : AdelicGL m × LP l).2)

def levL (l : List ℕ) (ψ : Fn (sz l)) (g : AdelicGL (sz l)) : LP l → ℂ := fun x => ψ (emb l x * g)

def A1 {m : ℕ} {l : List ℕ} (R : Finset (GL (Fin m) FiniteAdeles)) :
    (LP (m :: l) → ℂ) →ₗ[ℂ] (LP (m :: l) → ℂ) where
  toFun f := fun x => ∑ r ∈ R, f (((x : AdelicGL m × LP l).1.1, (x : AdelicGL m × LP l).1.2 * r),
    (x : AdelicGL m × LP l).2)
  map_add' f g := by
    funext x
    exact Finset.sum_add_distrib
  map_smul' c f := by
    funext x
    exact (Finset.mul_sum R _ c).symm

def lift {m : ℕ} {l : List ℕ} (L : (LP l → ℂ) →ₗ[ℂ] (LP l → ℂ)) :
    (LP (m :: l) → ℂ) →ₗ[ℂ] (LP (m :: l) → ℂ) where
  toFun f := fun x => L (fun y => f ((x : AdelicGL m × LP l).1, y)) (x : AdelicGL m × LP l).2
  map_add' f g := by
    funext x
    have e : (fun y => (f + g) ((x : AdelicGL m × LP l).1, y)) =
        (fun y => f ((x : AdelicGL m × LP l).1, y)) + fun y => g ((x : AdelicGL m × LP l).1, y) := rfl
    show L (fun y => (f + g) ((x : AdelicGL m × LP l).1, y)) (x : AdelicGL m × LP l).2 = _
    rw [e, map_add]
    rfl
  map_smul' c f := by
    funext x
    have e : (fun y => (c • f) ((x : AdelicGL m × LP l).1, y)) =
        c • (fun y => f ((x : AdelicGL m × LP l).1, y)) := rfl
    show L (fun y => (c • f) ((x : AdelicGL m × LP l).1, y)) (x : AdelicGL m × LP l).2 = _
    rw [e, map_smul]
    rfl

def Dop (v : Place) : (l : List ℕ) → ℕ → (LP l → ℂ) →ₗ[ℂ] (LP l → ℂ)
  | [], k => if k = 0 then LinearMap.id else 0
  | m :: l, k => ∑ j ∈ antidiagonal k, ((pr v) ^ (j.1 * (sz l - j.2)) : ℕ) •
      (A1 (l := l) (adR v m j.1)).comp (lift (Dop v l j.2))

def NInvL : (l : List ℕ) → Fn (sz l) → Prop
  | [] => fun _ => True
  | m :: l => fun ψ =>
      (∀ (w : Idx (m + sz l) → FiniteAdeles) (g : AdelicGL (m + sz l)),
        ψ (g.1, unip m w * g.2) = ψ g) ∧
      ∀ (g₁ : AdelicGL m) (g : AdelicGL (m + sz l)), NInvL l (fun y => ψ (blkAd g₁ y * g))

theorem idx_isEmpty {p n k : ℕ} (hk : n < k) : IsEmpty (RS.Idx p n k) := by
  refine ⟨fun x => ?_⟩
  have h1 := (mem_powersetCard.mp x.1.2).2
  have h2 := card_le_univ (x.1.1 : Finset (Fin n))
  rw [Fintype.card_fin] at h2
  omega

theorem heckeL_adR_gt {n : ℕ} (v : Place) {k : ℕ} (hk : n < k) (ψ : Fn n) :
    heckeL (adR v n k) ψ = 0 := by
  have := idx_isEmpty (p := pr v) hk
  rw [heckeL_apply, sum_adR]
  exact Finset.sum_of_isEmpty _

theorem rep_zero {p n : ℕ} [Fact p.Prime] (x : RS.Idx p n 0) : rep x = 1 := by
  obtain ⟨⟨ε, hε⟩, f⟩ := x
  have he : ε = ∅ := by simpa using hε
  subst he
  ext1
  rw [rep, Units.val_mul, coe_uGL, pN, coe_pD, Units.val_one]
  ext i j
  simp [uM_apply, ind, Matrix.mul_apply, Matrix.one_apply]

theorem heckeL_adR_zero {n : ℕ} (v : Place) (ψ : Fn n) : heckeL (adR v n 0) ψ = ψ := by
  rw [heckeL_apply, sum_adR]
  let x : RS.Idx (pr v) n 0 := ⟨⟨∅, by simp⟩, fun q => absurd q.2.2.1 (Finset.notMem_empty _)⟩
  have hx : ∀ y : RS.Idx (pr v) n 0, y = x := by
    rintro ⟨⟨ε, hε⟩, f⟩
    have he : ε = ∅ := by simpa using hε
    subst he
    exact Sigma.ext rfl (heq_of_eq (funext fun q => absurd q.2.2.1 (Finset.notMem_empty _)))
  rw [Fintype.sum_eq_single x fun y hy => absurd (hx y) hy, rep_zero, map_one]
  funext g
  simp [rightFinite]

theorem levL_hecke (v : Place) : ∀ (l : List ℕ) (ψ : Fn (sz l)), NInvL l ψ →
    ∀ (g : AdelicGL (sz l)), localComponent v g.2 = 1 → ∀ k,
      levL l (heckeL (adR v (sz l) k) ψ) g = Dop v l k (levL l ψ g)
  | [], ψ, _, g, _, k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Dop, ↓reduceIte, LinearMap.id_apply]
      rw [heckeL_adR_zero (n := sz [])]
    · rw [heckeL_adR_gt (n := sz []) v (show sz [] < k from hk)]
      simp only [Dop, Nat.pos_iff_ne_zero.mp hk, ↓reduceIte, LinearMap.zero_apply]
      rfl
  | m :: l, ψ, hψ, g, hg, k => by
    funext x
    obtain ⟨g₁, y⟩ := (x : AdelicGL m × LP l)
    have e0 : levL (m :: l) (heckeL (adR v (sz (m :: l)) k) ψ) g (g₁, y) =
        lev (a := m) (b := sz l) (heckeL (adR v (m + sz l) k) ψ) g (g₁, emb l y) := rfl
    rw [e0, lev_hecke hψ.1 v hg k]
    simp only [Dop, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply]
    congr 1
    simp only [hk1, A1, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    simp only [lift, LinearMap.coe_mk, AddHom.coe_mk]
    have hχ := hψ.2 (g₁.1, g₁.2 * r₁) g
    have e1 : (fun y' => levL (m :: l) ψ g ((g₁.1, g₁.2 * r₁), y')) =
        levL l (fun z => ψ (blkAd (g₁.1, g₁.2 * r₁) z * g)) 1 := by
      funext y'
      simp only [levL, mul_one]
      rfl
    have h1 : localComponent v (1 : AdelicGL (sz l)).2 = 1 := by
      rw [Prod.snd_one, localComponent_eq_loc, Units.val_one]
      exact Matrix.map_one (evalAt v) (map_zero _) (map_one _)
    rw [e1, ← levL_hecke v l _ hχ 1 h1 j.2]
    simp only [hk2, levL, mul_one, heckeL_apply, Finset.sum_apply, rightFinite, lev]

end Selberg.Automorphic.Cusp
