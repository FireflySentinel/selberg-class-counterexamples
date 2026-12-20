module

public import SelbergOrthogonality.Induction.Realize
public import SelbergOrthogonality.Induction.ArchGenericSummand
public import SelbergOrthogonality.Automorphic.LocalRep

@[expose] public section

noncomputable section

open Finset Matrix
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.Measure

namespace Selberg.Induction

theorem standard {d L : ℕ} {P : LParam} (hP : P.RepProps d)
    (he : P.arch = archTwists d L) :
    ∃ π : UnramifiedRepresentation d, π.param = P ∧ π.SelfDual ∧ π.TrivialCentralCharacter ∧
      π.EverywhereTempered ∧ π.LocallyGeneric ∧ π.RegularAlgebraic := by
  have hz : ∀ b ∈ P.arch, b.exponent = 0 := by
    rw [he]
    intro b hb
    rcases mem_archTwists.mp hb with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨U, hU, hJ, ⟨W⟩⟩ := ArchWhittakerProjection.exists_selfDual_whittaker_summand
    hP.1.2.1 hP.1.2.2 hz
  exact standard_of_irred hP hz hU hJ W

theorem twists (h : Selberg.TwistsData) : TwistsTheorem := by
  intro d hd
  obtain ⟨L₀,hL⟩ := h d hd
  refine ⟨L₀,fun L hl => ?_⟩
  obtain ⟨P,hP,hF⟩ := hL L hl
  choose π he hs hc ht hg hr using fun i => standard (hP i).1 (hP i).2.1
  refine ⟨π,fun i => ⟨hs i,hc i,ht i,hg i,hr i,(congrArg LParam.arch (he i)).trans (hP i).2.1,
    distinct _ ?_,not_near _ ?_⟩,?_⟩
  · rw [he i]
    exact (hP i).2.2.1
  · rw [he i]
    exact (hP i).2.2.2
  · have eq : (fun i => (π i).param) = P := funext he
    subst P
    exact hF

end Selberg.Induction
