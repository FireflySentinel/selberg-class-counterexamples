module

public import SelbergOrthogonality.Induction.ArchIndGK
public import SelbergOrthogonality.Induction.Uniqueness
public import SelbergDefinitions.Statement.Paper

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Induction

variable {n : ℕ}

open Filter

open ArchInduced ArchIndGK

theorem subFnImage_le_induced {A : List WeilBlock} {hdim : (A.map WeilBlock.dim).sum = n}
    {hwt : ∀ k t, WeilBlock.two k t ∈ A → 2 ≤ k}
    (U : Submodule ℂ (IndKFin n A hdim hwt)) :
    subFnImage U ≤ LinearMap.range (embedPS A hdim) := by
  rintro _ ⟨u, _, rfl⟩
  exact ⟨u.1.val, rfl⟩

theorem realizes_subFnImage {P : LParam} (hw : P.WellFormed n)
    (hz : ∀ b ∈ P.arch, b.exponent = 0) {α : ℕ → Fin n → ℂ}
    (hα : PadicModel.GlobalUnit α) (he : ∀ p : ℕ, p.Prime → univ.val.map (α p) = P.satake p)
    {U : Submodule ℂ (IndKFin n P.arch hw.2.1 hw.2.2)}
    (hU : (indGKModule n P.arch hw.2.1 hw.2.2).IsGKIrreducible U) :
    (mkAdmissibleRepPiFin (subFnImage U) (subFnImage_smooth U) (subFnImage_kFinite U)
      (subFnImage_admissible hz U) (subFnImage_modStable hU.1) (subFnImage_irred hU) hα).RealizesParameters P :=
  ⟨fun p hp => ⟨α p, he p hp, mkAdmissibleRepPiFin_satakeAt _ _ _ _ _ _ hα p⟩, hz,
    sum_blockDim hw.2.1, α, subFnImage U, he, subFnImage_modStable hU.1, subFnImage_irred hU,
    fun _ hf => by
      obtain ⟨F, rfl⟩ := subFnImage_le_induced U hf
      refine ⟨F.toFun, F.smooth, ?_, fun _ => rfl⟩
      intro p g s w
      exact congrArg (fun V : SmoothLevi P.arch => V.toFun s w) (F.equiv p g), rfl, rfl⟩

theorem standard_of_irred {P : LParam} (hP : P.RepProps n)
    (hz : ∀ b ∈ P.arch, b.exponent = 0)
    {U : Submodule ℂ (IndKFin n P.arch hP.1.2.1 hP.1.2.2)}
    (hU : (indGKModule n P.arch hP.1.2.1 hP.1.2.2).IsGKIrreducible U)
    (hJ : (indJInv n P.arch hP.1.2.1 hP.1.2.2).mapSubmodule U = U)
    (W : ArchWhittakerData (subFnImage U) (subFnImage_modStable hU.1)) :
    ∃ π : UnramifiedRepresentation n, π.param = P ∧ π.SelfDual ∧ π.TrivialCentralCharacter ∧
      π.EverywhereTempered ∧ π.LocallyGeneric ∧ π.RegularAlgebraic := by
  classical
  have h (p : ℕ) : ∃ a : Fin n → ℂ, p.Prime → univ.val.map a = P.satake p ∧
      ∃ m, PadicModel.IsPaired a m := by
    by_cases hp : p.Prime
    · obtain ⟨a, m, he, ha⟩ := PadicModel.exists_paired_ordering (hP.1.1 p hp)
        (hP.2.2.2.1.1 p hp) (hP.2.1.1 p hp)
      exact ⟨a, fun _ => ⟨he, m, ha⟩⟩
    exact ⟨fun _ => 1, fun h => (hp h).elim⟩
  choose α ha using h
  have he : ∀ p : ℕ, p.Prime → univ.val.map (α p) = P.satake p := fun p hp => (ha p hp).1
  have hα : PadicModel.GlobalPaired α := fun p hp => (ha p hp).2
  have hdet : ∀ p : ℕ, p.Prime → ∏ i : Fin n, α p i = 1 := by
    intro p hp
    have hd := hP.2.2.1.1 p hp
    rw [← he p hp] at hd
    exact hd
  obtain ⟨hsm, hk, hadm, hstab, hirr, ⟨D⟩, ⟨B⟩, hcas, hcent⟩ :=
    subFnImage_tensorGenuine_bundle hz hU hJ
  have hcard : Multiset.card (P.arch.flatMap WeilBlock.weights : Multiset ℂ) = n := by
    rw [Multiset.coe_card, length_flatMap_weights, hP.1.2.1]
  obtain ⟨hreg, hint⟩ := hP.2.2.2.2.2
  obtain ⟨hg, hun, _, _⟩ := mkAdmissibleRepPiFin_globalAssemble (subFnImage U)
    hsm hk hadm hstab hirr hα hdet (hcent hP.2.2.1.2.2) B D W hcard
    (Multiset.coe_nodup.mpr hreg) (fun w hw => hint w (Multiset.mem_coe.mp hw))
    (fun k hk _ => hcas k hk)
  let π := mkAdmissibleRepPiFin (subFnImage U) hsm hk hadm hstab hirr hα.unit
  exact ⟨⟨π, P, hP.1, realizes_subFnImage hP.1 hz hα.unit he hU, fun p _ => hun p⟩, rfl, hg⟩

theorem read_satake (π : UnramifiedRepresentation n) {p : ℕ} (hp : p.Prime)
    {a : Fin n → ℂ} (ha : SatakeAt π.V π.W p a) : univ.val.map a = π.param.satake p := by
  obtain ⟨b,hb,hb'⟩ := π.realizes.1 p hp
  exact (unique_satake hp ha hb').trans hb

theorem distinct (π : UnramifiedRepresentation n)
    (h : ∀ p : ℕ, p.Prime → (π.param.satake p).Nodup) : π.DistinctSatake := by
  intro p hp a ha
  have he := h p hp
  rw [← read_satake π hp ha] at he
  exact fun i j => Multiset.inj_on_of_nodup_map he i (by simp) j (by simp)

theorem satake_match (π : UnramifiedRepresentation n) {m : ℕ} {V W : Submodule ℂ (Fn m)}
    {p : ℕ} (hp : p.Prime) (h : π.MatchesAt V W p) :
    ∃ b : Fin m → ℂ, univ.val.map b = π.param.satake p ∧ SatakeAt V W p b := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨b,e.symm.trans (read_satake π hp ha),hb⟩

theorem not_near (π : UnramifiedRepresentation n) (h : ¬ NearlyAutomorphic π.param.satake) :
    ¬ π.NearlyEquivalentToAutomorphic := by
  rintro ⟨m,V,W,hVW,hm⟩
  exact h ⟨m,V,W,hVW,hm.mono fun _ hh hp => satake_match π hp (hh hp)⟩

end Selberg.Induction
