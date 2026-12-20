module

public import SelbergOrthogonality.Automorphic.Measure.Adelic
public import SelbergOrthogonality.Automorphic.Reduce.CuspDecay

@[expose] public section

noncomputable section

open MeasureTheory Measure Topology Matrix Set

namespace Selberg.Automorphic.Measure

open Selberg.Automorphic.Reduce

variable {n : ℕ}

abbrev LexIdx (n : ℕ) := Lex (Fin n × Fin n)

def ent (g : GL (Fin n) ℝ) (p : LexIdx n) : ℝ := (g : Matrix (Fin n) (Fin n) ℝ) (ofLex p).1 (ofLex p).2

def lexKey (g : GL (Fin n) ℝ) : Lex (LexIdx n → ℝ) := toLex (ent g)

def key (g : GL (Fin n) ℝ) : Lex (ℝ × Lex (LexIdx n → ℝ)) :=
  toLex (absSum (g : Matrix (Fin n) (Fin n) ℝ), lexKey g)

theorem lexKey_lt_iff (a b : GL (Fin n) ℝ) :
    lexKey a < lexKey b ↔ ∃ p : LexIdx n, (∀ q, q < p → ent a q = ent b q) ∧ ent a p < ent b p :=
  Iff.rfl

theorem lexKey_eq_iff (a b : GL (Fin n) ℝ) : lexKey a = lexKey b ↔ ∀ p, ent a p = ent b p := by
  unfold lexKey
  rw [toLex_inj, funext_iff]

theorem key_le_iff (a b : GL (Fin n) ℝ) :
    key a ≤ key b ↔ absSum (a : Matrix (Fin n) (Fin n) ℝ) < absSum (b : Matrix (Fin n) (Fin n) ℝ) ∨
      absSum (a : Matrix (Fin n) (Fin n) ℝ) = absSum (b : Matrix (Fin n) (Fin n) ℝ) ∧
        (lexKey a < lexKey b ∨ lexKey a = lexKey b) := by
  unfold key
  rw [Prod.Lex.toLex_le_toLex, le_iff_lt_or_eq]
  exact Iff.rfl

theorem key_injective : Function.Injective (key (n := n)) := by
  intro g h hgh
  have h2 : lexKey g = lexKey h := congrArg (fun k => (ofLex k).2) hgh
  rw [lexKey_eq_iff] at h2
  apply Units.ext
  ext i j
  exact h2 (toLex (i, j))

theorem intGLR_apply (γ : GL (Fin n) ℤ) (i j : Fin n) :
    ((intGLR n γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      (((γ : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℝ) := rfl

theorem intGLR_injective : Function.Injective (intGLR n) := by
  intro γ δ h
  apply Units.ext
  ext i j
  have := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) i j) h
  simp only [intGLR_apply] at this
  exact_mod_cast this

theorem abs_entry_le_absSum (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |M i j| ≤ absSum M := by
  unfold absSum
  calc |M i j| ≤ ∑ j', |M i j'| :=
        Finset.single_le_sum (f := fun j' => |M i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |M i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j', |M i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem finite_absSum_le (g : GL (Fin n) ℝ) (R : ℝ) :
    {γ : GL (Fin n) ℤ | absSum ((intGLR n γ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ R}.Finite := by
  set B : ℝ := R * absSum ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  set T : Set (Fin n → Fin n → ℤ) := Set.pi univ fun _ => Set.pi univ fun _ => Icc (-⌈B⌉) ⌈B⌉
  have hT : T.Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hT.preimage (f := fun γ : GL (Fin n) ℤ => ((γ : Matrix (Fin n) (Fin n) ℤ) : Fin n → Fin n → ℤ))
    Units.val_injective.injOn).subset fun γ hγ => ?_
  simp only [mem_ofPred_eq] at hγ
  intro i _ j _
  have hγ' : ((intGLR n γ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      ((intGLR n γ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Units.val_mul, mul_inv_cancel_right]
  have h1 : |(((γ : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℝ)| ≤ B := by
    rw [← intGLR_apply]
    refine (abs_entry_le_absSum _ i j).trans ?_
    rw [hγ']
    exact (absSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right hγ (absSum_nonneg _))
  have h2 : |(γ : Matrix (Fin n) (Fin n) ℤ) i j| ≤ ⌈B⌉ := by
    have : ((|(γ : Matrix (Fin n) (Fin n) ℤ) i j| : ℤ) : ℝ) ≤ B := by push_cast; exact h1
    exact Int.cast_le.mp (this.trans (Int.le_ceil B))
  exact abs_le.mp h2

def fund (n : ℕ) : Set (GL (Fin n) ℝ) :=
  {g | g ∈ siegel n ∧ ∀ γ : GL (Fin n) ℤ, intGLR n γ * g ∈ siegel n → key g ≤ key (intGLR n γ * g)}

theorem exists_mem_fund (g : GL (Fin n) ℝ) : ∃ γ : GL (Fin n) ℤ, intGLR n γ * g ∈ fund n := by
  obtain ⟨γ₀, h₀⟩ := exists_siegel_real g
  set R := absSum ((intGLR n γ₀ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  set S := {γ : GL (Fin n) ℤ | intGLR n γ * g ∈ siegel n ∧
    absSum ((intGLR n γ * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ R}
  have hS : S.Finite := (finite_absSum_le g R).subset fun γ hγ => hγ.2
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image S (fun γ => key (intGLR n γ * g)) hS ⟨γ₀, h₀, le_rfl⟩
  refine ⟨γ, hγ.1, fun δ hδ => ?_⟩
  rw [← mul_assoc, ← map_mul] at hδ ⊢
  by_cases hR : absSum ((intGLR n (δ * γ) * g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ≤ R
  · exact hmin _ ⟨hδ, hR⟩
  · rw [key_le_iff]
    exact Or.inl (lt_of_le_of_lt hγ.2 (not_le.mp hR))

theorem eq_one_of_mem_fund {g : GL (Fin n) ℝ} {γ : GL (Fin n) ℤ} (hg : g ∈ fund n)
    (hγ : intGLR n γ * g ∈ fund n) : γ = 1 := by
  have h1 := hg.2 γ hγ.1
  have h2 := hγ.2 γ⁻¹ (by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]; exact hg.1)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h2
  have e := key_injective (le_antisymm h1 h2)
  have h3 : intGLR n γ = 1 := mul_right_cancel (b := g) (by rw [one_mul]; exact e.symm)
  exact intGLR_injective (by rw [h3, map_one])

theorem measurableSet_isReduced : ∀ n : ℕ, MeasurableSet {S : Matrix (Fin n) (Fin n) ℝ | Reduce.IsReduced n S}
  | 0 => by simp [Reduce.IsReduced]
  | n + 1 => by
    have hent : ∀ i j : Fin (n + 1), Measurable fun S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => S i j :=
      fun _ _ => Matrix.measurable_apply
    have hschur : Measurable (schur : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
      Measurable.of_eval_matrix _ fun i j =>
        (hent _ _).sub (((hent _ _).mul (hent _ _)).div (hent _ _))
    have e : {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | Reduce.IsReduced (n + 1) S} =
        {S | ∀ i : Fin n, |S i.castSucc (Fin.last n) / S (Fin.last n) (Fin.last n)| ≤ 1 / 2} ∩
        {S | ∀ i : Fin n, (i : ℕ) + 1 = n → 3 / 4 * S (Fin.last n) (Fin.last n) ≤ schur S i i} ∩
        schur ⁻¹' {S | Reduce.IsReduced n S} := by
      ext S
      simp only [Reduce.IsReduced, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (hschur (measurableSet_isReduced n))
    · exact measurableSet_setOfPred.mpr (Measurable.forall fun i => measurableSet_setOfPred.mp
        (measurableSet_le (continuous_abs.measurable.comp ((hent _ _).div (hent _ _)))
          measurable_const))
    · exact measurableSet_setOfPred.mpr (Measurable.forall fun i => Measurable.imp measurable_const
        (measurableSet_setOfPred.mp (measurableSet_le ((hent _ _).const_mul _)
          (Matrix.measurable_apply.comp hschur))))

theorem measurableSet_siegel : MeasurableSet (siegel n) := by
  have hv : Continuous fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) := Units.continuous_val
  exact (hv.matrix_mul hv.matrix_transpose).measurable (measurableSet_isReduced n)

theorem measurableSet_key_le {α : Type*} [MeasurableSpace α] {f g : α → GL (Fin n) ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | key (f x) ≤ key (g x)} := by
  have hent : ∀ {h : α → GL (Fin n) ℝ}, Measurable h → ∀ p : LexIdx n,
      Measurable fun x => ent (h x) p := fun hh p =>
    (measurable_pi_apply (ofLex p).2).comp
      ((measurable_pi_apply (ofLex p).1).comp (measurableEmbedding_ev.measurable.comp hh))
  have habs : ∀ {h : α → GL (Fin n) ℝ}, Measurable h →
      Measurable fun x => absSum ((h x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := fun hh =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      continuous_abs.measurable.comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (measurableEmbedding_ev.measurable.comp hh)))
  simp_rw [key_le_iff, lexKey_lt_iff, lexKey_eq_iff]
  refine measurableSet_setOfPred.mpr (Measurable.or ?_ (Measurable.and ?_ (Measurable.or ?_ ?_)))
  · exact measurableSet_setOfPred.mp (measurableSet_lt (habs hf) (habs hg))
  · exact measurableSet_setOfPred.mp (measurableSet_eq_fun (habs hf) (habs hg))
  · exact Measurable.exists fun p => Measurable.and
      (Measurable.forall fun q => Measurable.imp measurable_const
        (measurableSet_setOfPred.mp (measurableSet_eq_fun (hent hf q) (hent hg q))))
      (measurableSet_setOfPred.mp (measurableSet_lt (hent hf p) (hent hg p)))
  · exact Measurable.forall fun p => measurableSet_setOfPred.mp (measurableSet_eq_fun (hent hf p) (hent hg p))

theorem measurableSet_fund : MeasurableSet (fund n) := by
  have e : fund n = siegel n ∩ ⋂ γ : GL (Fin n) ℤ,
      ((fun g => intGLR n γ * g) ⁻¹' siegel n)ᶜ ∪ {g | key g ≤ key (intGLR n γ * g)} := by
    ext g
    simp only [fund, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage,
      imp_iff_not_or]
  rw [e]
  exact measurableSet_siegel.inter (MeasurableSet.iInter fun γ =>
    ((measurable_const_mul _) measurableSet_siegel).compl.union
      (measurableSet_key_le measurable_id (measurable_const_mul _)))

def fundA (n : ℕ) : Set (AdelicGL n) := fund n ×ˢ (Kf n : Set (GL (Fin n) FiniteAdeles))

theorem measurableSet_fundA : MeasurableSet (fundA n) :=
  measurableSet_fund.prod isOpen_Kf.measurableSet

theorem eq_one_of_mem_fundA {y : AdelicGL n} {β : GL (Fin n) ℚ} (hy : y ∈ fundA n)
    (hβ : β • y ∈ fundA n) : β = 1 := by
  have hK : ratGL n β ∈ Kf n := by
    have h2 : ratGL n β * y.2 ∈ Kf n := hβ.2
    have := mul_mem h2 (inv_mem hy.2)
    rwa [mul_inv_cancel_right] at this
  obtain ⟨ε, rfl⟩ := exists_intGL_of_mem_Kf hK
  have h1 : intGLR n ε * y.1 ∈ fund n := by
    rw [← map_intGL_real]
    exact hβ.1
  rw [eq_one_of_mem_fund hy.1 h1, map_one]

theorem existsUnique_smul_mem_fundA (x : AdelicGL n) : ∃! γ : GL (Fin n) ℚ, γ • x ∈ fundA n := by
  obtain ⟨γ, s, hs, k, hk, rfl⟩ := adelic_reduction x
  obtain ⟨δ, hδ⟩ := exists_mem_fund s
  have hmem : (intGL n δ * γ⁻¹) • (rationalPoint γ * (s, k)) ∈ fundA n := by
    rw [mul_smul, smul_def γ⁻¹, ← mul_assoc, ← rationalHom_apply, ← rationalHom_apply, ← map_mul,
      inv_mul_cancel, map_one, one_mul, smul_def]
    refine ⟨?_, ?_⟩
    · show Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (intGL n δ) * s ∈ fund n
      rw [map_intGL_real]
      exact hδ
    · show ratGL n (intGL n δ) * k ∈ Kf n
      exact mul_mem (ratGL_intGL_mem_Kf δ) hk
  refine ⟨intGL n δ * γ⁻¹, hmem, fun β hβ => ?_⟩
  have := eq_one_of_mem_fundA hmem (β := β * (intGL n δ * γ⁻¹)⁻¹)
    (by rw [mul_smul, inv_smul_smul]; exact hβ)
  exact mul_inv_eq_one.mp this

theorem isFundamentalDomain_fundA (μ : Measure (AdelicGL n)) :
    IsFundamentalDomain (GL (Fin n) ℚ) (fundA n) μ :=
  IsFundamentalDomain.mk' measurableSet_fundA.nullMeasurableSet existsUnique_smul_mem_fundA

end Selberg.Automorphic.Measure
