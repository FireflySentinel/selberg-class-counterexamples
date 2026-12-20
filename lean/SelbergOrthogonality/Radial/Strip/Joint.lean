module

public import SelbergDefinitions.Radial.Strip.Joint
public import SelbergOrthogonality.Radial.Strip.Bound
public import SelbergOrthogonality.Radial.Strip.Regroup
public import SelbergDefinitions.RadialEuler.JointOutput
public import SelbergOrthogonality.RadialEuler.CostBlock
public import SelbergOrthogonality.RadialEuler.Gtilde
public import SelbergOrthogonality.RadialEuler.Packets
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Selberg.Radial

theorem sum_atomC {d Q : ℝ} {k : ℕ} {c : Cell} (hS : c.S ⊆ atoms c) (g : ℝ → ℝ) (e : ℕ → ℝ)
    (s : ℂ) :
    ∑ n ∈ atoms c, (atomC d Q k c g e n : ℂ) * (n : ℂ) ^ (-s) =
      ∑ n ∈ atoms c, (e n : ℂ) * (n : ℂ) ^ (-s) -
        ∑ p ∈ c.S, (Dcell d Q k c g e p : ℂ) * (p : ℂ) ^ (-s) := by
  have h : ∀ n : ℕ, (atomC d Q k c g e n : ℂ) * (n : ℂ) ^ (-s) = (e n : ℂ) * (n : ℂ) ^ (-s) -
      if n ∈ c.S then (Dcell d Q k c g e n : ℂ) * (n : ℂ) ^ (-s) else 0 := fun n => by
    unfold atomC
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun n _ => h n, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hS]

theorem blk_atomC {d Q : ℝ} {k : ℕ} {c : Cell} (hS : c.S ⊆ atoms c) (g : ℝ → ℝ) (e : ℕ → ℝ)
    (s : ℂ) :
    blk d Q k c g e s = ∑ n ∈ atoms c, (atomC d Q k c g e n : ℂ) * (n : ℂ) ^ (-s) +
      ∫ y in Ioc c.a c.b, (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s) := by
  rw [blk, sum_atomC hS]

theorem atoms_none (D : Interpolation.Levels) (i₀ : ℕ) :
    atoms (gcell D ((2 : ℝ) ^ i₀) none) = Finset.Icc 1 (2 ^ i₀) := by
  have h : (2 : ℝ) ^ i₀ = ((2 ^ i₀ : ℕ) : ℝ) := by push_cast; ring
  show Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊(2 : ℝ) ^ i₀⌋₊ = _
  rw [h, Nat.floor_natCast, Nat.floor_zero]
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

theorem eZero_eq (D : Interpolation.Levels) (i₀ : ℕ) {d Q : ℝ}
    (hS : (gcell D ((2 : ℝ) ^ i₀) none).S ⊆ atoms (gcell D ((2 : ℝ) ^ i₀) none))
    (g : ℝ → ℝ) (e : ℕ → ℝ) (s : ℂ) :
    RadialEuler.eZero i₀ (a0 D i₀ d Q g e) (v0 i₀ d Q g) s =
      blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) none) g e s := by
  rw [blk_atomC hS, RadialEuler.eZero, ← atoms_none D i₀,
    intervalIntegral.integral_of_le (by positivity)]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [a0, ite_eq_left hn]
  · show _ = ∫ y in Ioc (0 : ℝ) ((2 : ℝ) ^ i₀), _
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [v0, ite_eq_left hy]

theorem jP_eq {i₀ i : ℕ} (hi : i₀ ≤ i) : jP i₀ i = (2 : ℝ) ^ i := by
  rw [jP, ← pow_add, Nat.add_sub_cancel' hi]

theorem jcell_facts (D : Interpolation.Levels) {i₀ i l j : ℕ} (hi : i₀ ≤ i)
    (hj : j ∈ pieces D (jP i₀ i) l) :
    0 ≤ (jcell D i₀ i l j).a ∧ (jcell D i₀ i l j).a ≤ (jcell D i₀ i l j).b ∧
      Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b ⊆ Ioc ((2 : ℝ) ^ i) (2 * 2 ^ i) ∧
      atoms (jcell D i₀ i l j) ⊆ Finset.Ioc (2 ^ i) (2 * 2 ^ i) := by
  have hr := (Finset.mem_filter.mp hj).2
  obtain ⟨h1, h2, h3, -, h5, -⟩ := ord_facts (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)) hr
  have hP : (2 : ℝ) ^ i₀ * 2 ^ (i - i₀) = 2 ^ i := jP_eq hi
  rw [hP] at h1 h2 h3 h5
  have hlen : 0 ≤ D.len ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l := by
    rw [hP]; exact (rpow_nonneg (by positivity) _).trans h3
  have ha : (jcell D i₀ i l j).a = D.left ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l j := rfl
  have hb : (jcell D i₀ i l j).b = D.left ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l j +
      D.len ((2 : ℝ) ^ i₀ * 2 ^ (i - i₀)) l := rfl
  rw [hP] at ha hb hlen
  have ha0 : 0 ≤ (jcell D i₀ i l j).a := by rw [ha]; linarith
  have hab : (jcell D i₀ i l j).a ≤ (jcell D i₀ i l j).b := by rw [ha, hb]; linarith
  refine ⟨ha0, hab, fun y hy => ⟨?_, ?_⟩, fun n hn => ?_⟩
  · rw [ha] at hy; linarith [hy.1]
  · rw [hb] at hy; linarith [hy.2]
  · obtain ⟨hn1, hn2⟩ := (mem_atoms ha0 (ha0.trans hab)).mp hn
    have e2 : (2 : ℝ) ^ i = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
    rw [Finset.mem_Ioc]
    constructor
    · have : (2 : ℝ) ^ i < n := by rw [ha] at hn1; linarith
      rw [e2] at this
      exact_mod_cast this
    · have : (n : ℝ) ≤ 2 * 2 ^ i := by rw [hb] at hn2; linarith
      rw [e2] at this
      exact_mod_cast this

theorem blockE_eq (D : Interpolation.Levels) {i₀ i : ℕ} (hi : i₀ ≤ i) {d Q : ℝ} (l : ℕ)
    (g : ℝ → ℝ) (e : ℕ → ℝ) (s : ℂ)
    (hS : ∀ j ∈ pieces D (jP i₀ i) l, (jcell D i₀ i l j).S ⊆ atoms (jcell D i₀ i l j))
    (hint : ∀ j ∈ pieces D (jP i₀ i) l, IntegrableOn
      (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s))
      (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b)) :
    RadialEuler.blockE (2 ^ i)
        (fun n => ∑ j ∈ pieces D (jP i₀ i) l,
          if n ∈ atoms (jcell D i₀ i l j) then (atomC d Q D.k (jcell D i₀ i l j) g e n : ℂ)
          else 0)
        (fun y => ∑ j ∈ pieces D (jP i₀ i) l,
          if y ∈ Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b then (ndens d Q g y : ℂ)
          else 0) s =
      ∑ j ∈ pieces D (jP i₀ i) l, blk d Q D.k (jcell D i₀ i l j) g e s := by
  have hc2 : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
  rw [RadialEuler.blockE, intervalIntegral.integral_of_le
    (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hI : ∀ j ∈ pieces D (jP i₀ i) l, Integrable
      (fun y => (if y ∈ Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b then (ndens d Q g y : ℂ)
        else 0) * (y : ℂ) ^ (-s))
      (volume.restrict (Ioc ((2 ^ i : ℕ) : ℝ) (2 * ((2 ^ i : ℕ) : ℝ)))) := fun j hj => by
    have := ((hint j hj).integrable_indicator measurableSet_Ioc).integrableOn
      (s := Ioc ((2 ^ i : ℕ) : ℝ) (2 * ((2 ^ i : ℕ) : ℝ)))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [integral_finsetSum _ hI, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨-, -, hsub, hat⟩ := jcell_facts D hi hj
  rw [blk_atomC (hS j hj)]
  congr 1
  · have e1 : ∀ n : ℕ, (if n ∈ atoms (jcell D i₀ i l j) then
        (atomC d Q D.k (jcell D i₀ i l j) g e n : ℂ) else 0) * (n : ℂ) ^ (-s) =
        if n ∈ atoms (jcell D i₀ i l j) then
          (atomC d Q D.k (jcell D i₀ i l j) g e n : ℂ) * (n : ℂ) ^ (-s) else 0 := fun n => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun n _ => e1 n, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (by simpa [two_mul] using hat)]
  · have e1 : (fun y : ℝ => (if y ∈ Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b then
        (ndens d Q g y : ℂ) else 0) * (y : ℂ) ^ (-s)) =
        (Ioc (jcell D i₀ i l j).a (jcell D i₀ i l j).b).indicator
          (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s)) := funext fun y => by
      simp only [Set.indicator]
      split_ifs <;> simp
    rw [e1, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr]
    push_cast
    exact hsub

theorem eFull_eq (D : Interpolation.Levels) (i₀ : ℕ) {d Q : ℝ} (g : ℝ → ℝ) (e : ℕ → ℝ) (s : ℂ)
    (hS : ∀ o : Idx D ((2 : ℝ) ^ i₀),
      (gcell D ((2 : ℝ) ^ i₀) o.1).S ⊆ atoms (gcell D ((2 : ℝ) ^ i₀) o.1))
    (hint : ∀ o : Idx D ((2 : ℝ) ^ i₀), IntegrableOn
      (fun y => (ndens d Q g y : ℂ) * (y : ℂ) ^ (-s))
      (Ioc (gcell D ((2 : ℝ) ^ i₀) o.1).a (gcell D ((2 : ℝ) ^ i₀) o.1).b))
    {X : ℂ} (hX : HasSum (fun o : Idx D ((2 : ℝ) ^ i₀) =>
      blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) o.1) g e s) X) :
    RadialEuler.eFull i₀ (a0 D i₀ d Q g e) (v0 i₀ d Q g) (ba D i₀ d Q g e) (bv D i₀ d Q g) s =
      1 + X := by
  set f : Idx D ((2 : ℝ) ^ i₀) → ℂ := fun o => blk d Q D.k (gcell D ((2 : ℝ) ^ i₀) o.1) g e s
  set F : ℕ → ℂ := fun i => if i₀ ≤ i then ∑ l : Fin (D.M + 1),
    RadialEuler.blockE (2 ^ i) (ba D i₀ d Q g e i l) (bv D i₀ d Q g i l) s else 0
  have h1 := hasSum_scales hX
  have hF : ∀ m, F (m + i₀) = scaleSum f m := fun m => by
    have hi : i₀ ≤ m + i₀ := Nat.le_add_left _ _
    simp only [F, ite_eq_left hi]
    have e1 : ∀ l : Fin (D.M + 1),
        RadialEuler.blockE (2 ^ (m + i₀)) (ba D i₀ d Q g e (m + i₀) l)
          (bv D i₀ d Q g (m + i₀) l) s =
        ∑ j ∈ pieces D (jP i₀ (m + i₀)) l, blk d Q D.k (jcell D i₀ (m + i₀) l j) g e s :=
      fun l => blockE_eq D hi (l : ℕ) g e s
        (fun j hj => hS ⟨some (m + i₀ - i₀, l, j), (Finset.mem_filter.mp hj).2⟩)
        (fun j hj => hint ⟨some (m + i₀ - i₀, l, j), (Finset.mem_filter.mp hj).2⟩)
    rw [Finset.sum_congr rfl fun l _ => e1 l,
      Fin.sum_univ_eq_sum_range (fun l => ∑ j ∈ pieces D (jP i₀ (m + i₀)) l,
        blk d Q D.k (jcell D i₀ (m + i₀) l j) g e s)]
    unfold scaleSum
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pieces, jP, jcell, Nat.add_sub_cancel]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bfam
    split_ifs <;> rfl
  have h2 : HasSum F (X - f (inone D ((2 : ℝ) ^ i₀))) := by
    refine (hasSum_nat_add_iff' i₀).mp ?_
    have e0 : ∑ i ∈ Finset.range i₀, F i = 0 := Finset.sum_eq_zero fun i hi => by
      simp only [F, ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))]
    rw [e0, sub_zero]
    simpa only [hF] using h1
  rw [RadialEuler.eFull, h2.tsum_eq, eZero_eq D i₀ (hS (inone D _))]
  simp only [f, inone]
  ring

section Atoms

variable {D : Interpolation.Levels} {i₀ : ℕ} {d Q : ℝ} (hd : 1 ≤ d) (hQ : 0 < Q) (hk : 0 < D.k)
  (hPs : 2 ≤ (2 : ℝ) ^ i₀) (hinit : InitAdm D ((2 : ℝ) ^ i₀)) (hlev : LevelAdm D ((2 : ℝ) ^ i₀))

include hd hQ hk hPs hinit hlev

theorem a0_eq (g : ℝ → ℝ) (e : ℕ → ℝ) {n : ℕ} (hn : n ∈ Finset.Icc 1 (2 ^ i₀)) :
    a0 D i₀ d Q g e n = ((e n - (gscheme D _ hd hQ hk hPs hinit hlev).Dr g e n : ℝ) : ℂ) := by
  rw [← atoms_none D i₀] at hn
  rw [a0, ite_eq_left hn, (gscheme D _ hd hQ hk hPs hinit hlev).Dr_eq (i := inone D _) hn]
  rfl

theorem ba_sum_eq (g : ℝ → ℝ) (e : ℕ → ℝ) {i : ℕ} (hi : i₀ ≤ i) {n : ℕ}
    (hn : n ∈ Finset.Ioc (2 ^ i) (2 ^ (i + 1))) :
    ∑ l : Fin (D.M + 1), ba D i₀ d Q g e i l n =
      ((e n - (gscheme D _ hd hQ hk hPs hinit hlev).Dr g e n : ℝ) : ℂ) := by
  set σ := gscheme D _ hd hQ hk hPs hinit hlev
  set P : ℝ := (2 : ℝ) ^ i₀ * 2 ^ (i - i₀)
  have hP : P = 2 ^ i := jP_eq hi
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ one_le_two
  have hx : (n : ℝ) ∈ Ioc P (2 * P) := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    rw [hP]
    constructor
    · exact_mod_cast h1
    · rw [← pow_succ']; exact_mod_cast h2
  have hiff : ∀ l j, j ∈ pieces D (jP i₀ i) l →
      (n ∈ atoms (jcell D i₀ i l j) ↔ (n : ℝ) ∈ rpiece D P l j) := fun l j hj => by
    obtain ⟨ha0, hab, -, -⟩ := jcell_facts D hi hj
    rw [mem_atoms ha0 (ha0.trans hab)]
    rfl
  obtain ⟨⟨l₁, j₁⟩, ⟨hr, hmem⟩, hu⟩ := exists_unique_rretained (D := D) hP1 hx
  have hl₁ : l₁ < D.M + 1 := Nat.lt_succ_of_le hr.1
  have hj₁ : j₁ ∈ pieces D (jP i₀ i) l₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (retained_lt hr), hr⟩
  have hz : ∀ l j, j ∈ pieces D (jP i₀ i) l → n ∈ atoms (jcell D i₀ i l j) → l = l₁ ∧ j = j₁ :=
    fun l j hj hm => by
      have := hu (l, j) ⟨(Finset.mem_filter.mp hj).2, (hiff l j hj).mp hm⟩
      simp only [Prod.mk.injEq] at this
      exact this
  rw [Finset.sum_eq_single (⟨l₁, hl₁⟩ : Fin (D.M + 1))]
  · unfold ba
    rw [Finset.sum_eq_single_of_mem j₁ hj₁]
    · rw [ite_eq_left ((hiff l₁ j₁ hj₁).mpr hmem)]
      have h := σ.Dr_eq (g := g) (e := e) (i := ⟨some (i - i₀, l₁, j₁), hr⟩)
        ((hiff l₁ j₁ hj₁).mpr hmem)
      rw [h]
      rfl
    · intro j hj hne
      rw [ite_eq_right fun hm => hne (hz l₁ j hj hm).2]
  · intro l _ hne
    unfold ba
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [ite_eq_right fun hm => hne (Fin.ext (hz l j hj hm).1)]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Atoms

end Selberg.Radial
