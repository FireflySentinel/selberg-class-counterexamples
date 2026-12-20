module

public import New.Foundations.Place.Ray
public import New.Foundations.RankModule.Filtration

@[expose] public section

open Filter Topology ValuedModule RankModule MetricLattice

noncomputable section

namespace PlaceModule

variable {O : Type} [CommRing O] {P : PlaceModule O} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (P) in

def rayModule : ValuedModule O where
  Obj ι _ := {A : ℕ → P.Sub ι // IsRay A}
  hom A B := ⨅ n, (A.1 n).hom (B.1 n)
  mapSup A t B := ⟨_, isRay_limitRay (.inl (A.2.mapSup_le_depthShift t B.2))⟩
  infComap A t B := ⟨_, isRay_limitRay (.inr (A.2.depthShift_le_infComap t B.2))⟩
  val {ι} _ A := val (A.1 1) + Fintype.card ι
  nonempty _ _ := ⟨⟨_, isRay_ball⟩⟩
  one_mem := by simp [Sub.one_mem_hom_iff_le]
  mul_mem hs ht := by
    simp only [Submodule.mem_iInf] at *
    exact fun n => P.mul_mem (hs n) (ht n)
  mem_mapSup {_ _ _ _ _ _ A B Y s t} := by
    simpa only [Submodule.mem_iInf, ← forall_and, ← P.mem_mapSup, Y.2.limitRay_eq] using
      mem_hom_limitRay_iff (A.2.mapSup_le_depthShift t B.2) (Y.2 · |>.le)
  mem_infComap {_ _ _ _ _ _ A B X s t} := by
    simpa only [Submodule.mem_iInf, ← forall_and, ← P.mem_infComap, X.2.limitRay_eq] using
      mem_hom_limitRay_iff (X.2 · |>.ge) (A.2.depthShift_le_infComap t B.2)
  modular A t B := by
    have rates := (A.2.tendsto_val_mapSup_div t B.2).add (A.2.tendsto_val_infComap_div t B.2)
    have law (m : ℕ) : val (A.1 m) / m + val (B.1 m) / m =
        val ((A.1 m).mapSup t (B.1 m)) / m + val ((A.1 m).infComap t (B.1 m)) / m := by
      rw [← add_div, ← add_div, val_mapSup_add_val_infComap]
    linarith [tendsto_nhds_unique rates ((A.2.tendsto_val_div.add B.2.tendsto_val_div).congr law)]
  eq_of_val_le {_ _ _ A B} le ge := Subtype.ext <| funext fun n => by
    refine eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 ((Submodule.mem_iInf _).1 le n)) ?_
    grw [A.2.val_eq, B.2.val_eq, le_of_add_le_add_right ge]

variable {A A' : P.rayModule.Sub ι} {t : Matrix κ ι O} {B : P.rayModule.Sub κ}

theorem mem_hom_ray_iff : t ∈ A.hom B ↔ ∀ n, t ∈ (A.1 n).hom (B.1 n) :=
  Submodule.mem_iInf _

theorem ray_le_iff : A ≤ A' ↔ A.1 ≤ A'.1 := by
  classical simp only [← Sub.one_mem_hom_iff_le, mem_hom_ray_iff, Pi.le_def]

theorem isLax_ray (n : ℕ) : IsLax (.id O) fun {ι} _ (A : P.rayModule.Sub ι) => A.1 n :=
  ⟨fun _ _ _ maps => mem_hom_ray_iff.1 maps n⟩

variable (A t B)

theorem val_ray (n : ℕ) : val (A.1 n) = n * (val A - Fintype.card ι) :=
  (A.2.val_eq n).trans (congrArg _ (add_sub_cancel_right ..).symm)

instance : CompleteSpace (P.rayModule.Sub ι) := by
  refine completeSpace_of_monotone_or_antitone fun {u} monotone _ => ?_
  replace monotone : Monotone (u · |>.1) ∨ Antitone (u · |>.1) := by
    simpa only [Monotone, Antitone, ray_le_iff] using monotone
  obtain ⟨X, limit⟩ := exists_tendsto_of_mem_Icc monotone fun k => (u k).2.mem_Icc
  let A : P.rayModule.Sub ι :=
    ⟨X, isRay_of_tendsto limit fun q => limit.congr fun k => ((u k).2 q).symm⟩
  have comparable (k) : u k ≤ A ∨ A ≤ u k := by
    obtain mono | anti := monotone
    · exact .inl (ray_le_iff.2 (mono.ge_of_tendsto limit k))
    · exact .inr (ray_le_iff.2 (anti.le_of_tendsto limit k))
  have ranks : Tendsto (fun k => val (u k)) atTop (𝓝 (val A)) :=
    ((continuous_val.tendsto _).comp (tendsto_pi_nhds.1 limit 1)).add_const _
  exact ⟨A, (tendsto_iff_tendsto_val comparable).2 ranks⟩

variable (P) in

def genericFibre : RankModule O where
  toValuedModule := P.rayModule
  boundedOrder ι _ :=
    { bot := ⟨_, isRay_ball⟩
      top := ⟨_, isRay_const⟩
      bot_le A := ray_le_iff.2 (A.2.mem_Icc · |>.1)
      le_top A := ray_le_iff.2 (A.2.mem_Icc · |>.2) }
  valuation_bot ι _ := show val (P.ball (1 : ℕ) ι) + _ = 0 by simp [val_ball]
  val_top ι _ := show val (P.ball 0 ι) + _ = _ by simp [val_ball]

theorem tendsto_conditions_div (A : P.genericFibre.Sub ι) (t : Matrix κ ι O) :
    Tendsto (fun m : ℕ => (A.1 m).conditions t (P.ball m κ) / m) atTop (𝓝 (dim (A.map t))) := by
  simpa [Sub.conditions, val_ball, add_div, neg_div] using!
    (A.2.tendsto_val_mapSup_div t isRay_ball).sub
      (isRay_ball (P := P) (ι := κ)).tendsto_val_div

variable (P) in

def rayAction : P.symmetries →* P.genericFibre.Hom P.genericFibre where
  toFun g :=
    { app A := ⟨fun n => g.1.app (A.1 n), fun _ => funext fun n => by
        rw [depthShift, ← app_layer, A.2.layer_eq le_self_add]⟩
      app_infComap A t B := Subtype.ext <| .symm <| Tendsto.limUnder_eq <|
        tendsto_pi_nhds.2 fun n => by
          have limit := tendsto_limitRay (.inr (A.2.depthShift_le_infComap t B.2))
          simpa only [Function.comp_def, depthShift, app_layer, Hom.app_infComap] using!
            (g.1.continuous_app.tendsto _).comp (tendsto_pi_nhds.1 limit n)
      val_sub A B := congr($(val_app g (A.1 1)) + _ - ($(val_app g (B.1 1)) + _)) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)

end PlaceModule
