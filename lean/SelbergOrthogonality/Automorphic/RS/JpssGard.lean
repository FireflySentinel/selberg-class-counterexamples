module

public import SelbergOrthogonality.Automorphic.RS.JpssAssemble
public import SelbergOrthogonality.Automorphic.RS.GL1Jpss

@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Automorphic.RS

open Selberg Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.JPSS
open Selberg.Automorphic.RSGlobal Selberg.Automorphic.Measure

variable {n : ℕ}

theorem lieWord_rightFinite (w : List (Matrix (Fin n) (Fin n) ℝ))
    (h : GL (Fin n) FiniteAdeles) (φ : AdelicGL n → ℂ) :
    lieWord w (rightFinite h φ) = rightFinite h (lieWord w φ) := by
  induction w with
  | nil => rfl
  | cons X w ih => simp only [lieWord, List.foldr_cons] at ih ⊢; rw [ih, lieDeriv_rightFinite]

theorem lieWord_smul (w : List (Matrix (Fin n) (Fin n) ℝ))
    (c : ℂ) (φ : AdelicGL n → ℂ) : lieWord w (c • φ) = c • lieWord w φ := by
  induction w with
  | nil => rfl
  | cons X w ih => simp only [lieWord, List.foldr_cons] at ih ⊢; rw [ih, lieDeriv_smul]

theorem lieWord_add (w : List (Matrix (Fin n) (Fin n) ℝ))
    {φ ψ : AdelicGL n → ℂ} (hφ : ∀ w, IsSmoothAuto (lieWord w φ))
    (hψ : ∀ w, IsSmoothAuto (lieWord w ψ)) :
    lieWord w (φ + ψ) = lieWord w φ + lieWord w ψ := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    change lieDeriv X (lieWord w (φ + ψ)) = lieDeriv X (lieWord w φ) + lieDeriv X (lieWord w ψ)
    rw [ih, lieDeriv_add (hφ w).realSmooth.lieSmooth (hψ w).realSmooth.lieSmooth]

theorem lieWord_zero (w : List (Matrix (Fin n) (Fin n) ℝ)) : lieWord w (0 : AdelicGL n → ℂ) = 0 := by
  induction w with
  | nil => rfl
  | cons X w ih => change lieDeriv X (lieWord w 0) = 0; rw [ih, lieDeriv_zero]

structure BoundedCuspWords (φ : AdelicGL n → ℂ) : Prop where
  smooth : ∀ w, IsSmoothAuto (lieWord w φ)
  bounded : ∀ w, ∃ B : ℝ, ∀ g, ‖lieWord w φ g‖ ≤ B
  cusp : IsCuspForm φ

theorem BoundedCuspWords.whitOK {φ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ) : WhitOK φ :=
  ⟨(hφ.smooth []).rational, (hφ.smooth []).locallyConstant, (hφ.smooth []).realSmooth.continuous⟩

theorem BoundedCuspWords.rightFinite {φ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ)
    (h : GL (Fin n) FiniteAdeles) : BoundedCuspWords (rightFinite h φ) := by
  refine ⟨fun w => ?_, fun w => ?_, fun a ha han => ?_⟩
  · rw [lieWord_rightFinite]; exact (hφ.smooth w).rightFinite h
  · obtain ⟨B, hB⟩ := hφ.bounded w
    refine ⟨B, fun g => ?_⟩
    rw [lieWord_rightFinite]
    exact hB (g.1, g.2 * h)
  · rw [ct_rightFinite (hφ.whitOK.nice a), hφ.cusp a ha han]
    rfl

theorem BoundedCuspWords.add {φ ψ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ) (hψ : BoundedCuspWords ψ) :
    BoundedCuspWords (φ + ψ) := by
  refine ⟨fun w => ?_, fun w => ?_, fun a ha han => ?_⟩
  · rw [lieWord_add w hφ.smooth hψ.smooth]
    exact (hφ.smooth w).add (hψ.smooth w)
  · obtain ⟨B, hB⟩ := hφ.bounded w
    obtain ⟨C, hC⟩ := hψ.bounded w
    refine ⟨B + C, fun g => ?_⟩
    rw [lieWord_add w hφ.smooth hψ.smooth, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hB g) (hC g))
  · rw [ct_add (hφ.whitOK.nice a) (hψ.whitOK.nice a), hφ.cusp a ha han, hψ.cusp a ha han, add_zero]

theorem BoundedCuspWords.smul {φ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ) (c : ℂ) :
    BoundedCuspWords (c • φ) := by
  refine ⟨fun w => ?_, fun w => ?_, fun a ha han => ?_⟩
  · rw [lieWord_smul]; exact (hφ.smooth w).smul c
  · obtain ⟨B, hB⟩ := hφ.bounded w
    refine ⟨‖c‖ * B, fun g => ?_⟩
    rw [lieWord_smul, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB g) (norm_nonneg c)
  · rw [ct_smul (hφ.whitOK.nice a), hφ.cusp a ha han, smul_zero]

theorem boundedCuspWords_zero : BoundedCuspWords (0 : AdelicGL n → ℂ) := by
  refine ⟨fun w => ?_, fun w => ?_, isCuspForm_zero⟩
  · rw [lieWord_zero]; exact isSmoothAuto_zero
  · exact ⟨0, fun g => by rw [lieWord_zero]; simp⟩

theorem BoundedCuspWords.fspan {φ Φ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ) (hΦ : Φ ∈ Fspan φ) :
    BoundedCuspWords Φ := by
  induction hΦ using Submodule.span_induction with
  | mem f hf => obtain ⟨k, rfl⟩ := hf; exact hφ.rightFinite k
  | zero => exact boundedCuspWords_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c

theorem bword_eq_lieWord (b : List (Cusp.Idx n)) (φ : AdelicGL n → ℂ) :
    bword b φ = lieWord (b.map fun e => Matrix.single e.1 e.2 (1 : ℝ)) φ := by
  induction b with
  | nil => rfl
  | cons e b ih => rw [bword_cons, ih]; rfl

theorem lieW_eq_lieWord (k : GL (Fin n) ℝ) (l : List (Fin n × Fin n)) (φ : AdelicGL n → ℂ) :
    lieW k l φ = lieWord (l.map fun p => Yc k (p.2 : ℕ) p.1) φ := by
  induction l with
  | nil => rfl
  | cons e l ih => change lieDeriv _ (lieW k l φ) = lieDeriv _ (lieWord _ φ); rw [ih]

theorem BoundedCuspWords.wordOK {φ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ) : WordOK φ := by
  refine ⟨hφ.smooth [], fun b => ?_, fun k L => ?_, fun t => ⟨0, fun r hr m hm b hb => ?_⟩⟩
  · rw [bword_eq_lieWord]; exact hφ.smooth _
  · rw [lieW_eq_lieWord]; exact hφ.smooth _
  · rw [bword_eq_lieWord]
    obtain ⟨C, hC⟩ := hφ.bounded (b.map fun e => Matrix.single e.1 e.2 (1 : ℝ))
    exact ⟨C, fun g => by simpa using hC (g, r)⟩

theorem BoundedCuspWords.rapid {φ : AdelicGL n → ℂ} (hφ : BoundedCuspWords φ) : CuspRapid φ := by
  intro h
  have hs : RealSmooth φ := (hφ.smooth []).realSmooth
  refine ⟨0, fun a ha han m => cusp_decay hs ha han
    (hφ.whitOK.per a) (hφ.cusp a ha han) h (fun b => ?_) m⟩
  rw [bword_eq_lieWord]
  obtain ⟨C, hC⟩ := hφ.bounded (b.map fun e => Matrix.single e.1 e.2 (1 : ℝ))
  exact ⟨C, fun g => by simpa using hC (g, h)⟩

theorem j_global {m r : ℕ} (hm : 1 ≤ m)
    {Φ : AdelicGL (m + (r + 1)) → ℂ} (h : BoundedCuspWords Φ)
    {V' W' : Submodule ℂ (AdelicGL m → ℂ)} (hVW' : IsAutomorphicRep V' W')
    {φ' : AdelicGL m → ℂ} (hφ' : φ' ∈ V') (hc' : IsCuspForm φ') :
    Differentiable ℂ (jpssInt m (r + 1) Φ φ') ∧
      ∃ σ0 : ℝ, ∀ s : ℂ, σ0 ≤ s.re →
        IntegrableOn (jF m (r + 1) (whit Φ) (whit φ') s) (fundH (unipSub ℚ m)) (haarA m) ∧
        jpssInt m (r + 1) Φ φ' s =
          ∫ h in fundH (unipSub ℚ m), jF m (r + 1) (whit Φ) (whit φ') s h ∂haarA m := by
  refine ⟨differentiable_jpssInt_of (by omega) (by omega) (h.smooth []) h.rapid (hVW'.1 φ' hφ'), ?_⟩
  obtain ⟨a0, hW⟩ := integrableOn_whit_rpow_of (by omega) (h.wordOK)
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    obtain ⟨C, N, hb⟩ := gl1_le_dfac (hVW'.1 φ' hφ')
    exact ⟨a0 + (r + 1 : ℕ) / 2 + 2 * N, fun s hs =>
      jpssInt_eq_jF_of (by omega) (h.smooth []) h.cusp (hVW'.1 φ' hφ') hb hW hs⟩
  · exact jpssInt_eq_jF_of_cusp_auto (by omega) hm2 hVW' (h.smooth []) h.cusp hφ' hc' hW

end Selberg.Automorphic.RS
