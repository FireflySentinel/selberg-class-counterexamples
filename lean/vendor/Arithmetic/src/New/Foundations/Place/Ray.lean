module

public import New.Foundations.Place.Basic

@[expose] public section

open Filter Topology Set ValuedModule MetricLattice

variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PlaceModule

variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}

noncomputable def depthShift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))

theorem depthShift_depthShift (q q') :
    depthShift q (depthShift q' X) = depthShift (q' + q) X := funext fun n => by
  simp only [depthShift, layer_layer _ le_self_add, Prod.fst_add, Prod.snd_add]
  ring_nf

theorem depthShift_mono (q) : Monotone (depthShift (P := P) (ι := ι) q) :=
  fun _ _ le _ => (isLax_layer ..).monotone (le _)

theorem continuous_depthShift (q) : Continuous (depthShift (P := P) (ι := ι) q) := by
  unfold depthShift
  fun_prop

def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, depthShift q A = A

theorem isRay_of_tendsto {α} {l : Filter α} [l.NeBot] {u : α → ℕ → P.Sub ι}
    (limit : Tendsto u l (𝓝 X)) (shifted : ∀ q, Tendsto (depthShift q <| u ·) l (𝓝 X)) : IsRay X :=
  fun q => tendsto_nhds_unique (((continuous_depthShift q).tendsto X).comp limit) (shifted q)

theorem isRay_ball : IsRay (P.ball · ι) := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))

theorem isRay_const : IsRay fun _ => P.ball 0 ι := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))

theorem exists_tendsto_of_mem_Icc {α : Type} [SemilatticeSup α] [Nonempty α] {u : α → ℕ → P.Sub ι}
    (mono : Monotone u ∨ Antitone u) (mem : ∀ i (n : ℕ), u i n ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∃ Y, Tendsto u atTop (𝓝 Y) := by
  suffices ∀ n, ∃ Y, Tendsto (u · n) atTop (𝓝 Y) by simpa [tendsto_pi_nhds, Classical.skolem]
  obtain mono | anti := mono
  · exact fun n => exists_tendsto_of_monotone (mono.apply₂ n) fun i => val_mono (mem i n).2
  · exact fun n => exists_tendsto_of_antitone (anti.apply₂ n) fun i => val_mono (mem i n).1

variable (X) in

noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (depthShift · X)

section Limit

variable (h : (∀ q, X ≤ depthShift q X) ∨ ∀ q, depthShift q X ≤ X)
include h

theorem tendsto_limitRay : Tendsto (depthShift · X) atTop (𝓝 (limitRay X)) := by
  have later {q q'} (le : q ≤ q') : depthShift q' X = depthShift q (depthShift (q' - q) X) := by
    rw [depthShift_depthShift, tsub_add_cancel_of_le le]
  refine tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc ?_ fun _ _ => layer_mem_Icc ..)
  obtain rises | falls := h
  · exact .inl fun q _ le => (depthShift_mono q (rises _)).trans_eq (later le).symm
  · exact .inr fun q _ le => (later le).trans_le (depthShift_mono q (falls _))

theorem isRay_limitRay : IsRay (limitRay X) :=
  isRay_of_tendsto (tendsto_limitRay h) fun q => by
    simpa only [depthShift_depthShift] using!
      (tendsto_limitRay h).comp (tendsto_atTop_mono (fun _ => le_self_add) tendsto_id)

theorem tendsto_val_div_val_limitRay
    (layers : ∀ k, val (layer k 1 (X (k + 1 + k))) = val (X (k + 1)) - val (X k)) :
    Tendsto (fun m : ℕ => val (X m) / m) atTop (𝓝 (val (limitRay X 1))) := by
  have shifts : Tendsto (fun k => layer k 1 (X (k + 1 + k))) atTop (𝓝 (limitRay X 1)) :=
    ((tendsto_pi_nhds.1 (tendsto_limitRay h) 1).comp tendsto_atTop_diagonal :)
  have increments :
      Tendsto (fun k => val (X (k + 1)) - val (X k)) atTop (𝓝 (val (limitRay X 1))) :=
    ((continuous_val.tendsto _).comp shifts).congr layers
  simpa [Finset.sum_range_sub (val <| X ·), inv_mul_eq_div, sub_div] using
    increments.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (val (X 0)))

end Limit

theorem mem_hom_limitRay_iff (rises : ∀ q, X ≤ depthShift q X) (falls : ∀ q, depthShift q X' ≤ X') :
    (∀ n, t ∈ (limitRay X n).hom (limitRay X' n)) ↔ ∀ n, t ∈ (X n).hom (X' n) := by
  have limit := tendsto_pi_nhds.1 (tendsto_limitRay (.inl rises))
  have limit' := tendsto_pi_nhds.1 (tendsto_limitRay (.inr falls))
  refine ⟨fun maps n => ?_, fun maps n => ?_⟩
  ·
    exact Sub.hom_mono (ge_of_tendsto' (limit n) (rises · n))
      (le_of_tendsto' (limit' n) (falls · n)) (maps n)
  ·
    have closed : IsClosed {Z : P.Sub ι × P.Sub κ | t ∈ Z.1.hom Z.2} := by
      simpa [Sub.mapSup_le_iff] using
        isClosed_le (continuous_mapSup (M := P.toValuedModule) t) continuous_snd
    exact closed.mem_of_tendsto ((limit n).prodMk_nhds (limit' n))
      (.of_forall fun q => (isLax_layer ..).mem_hom t (maps _))

namespace IsRay

variable (h : IsRay A)
include h

theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  exact congrFun (h (s, l)) n

theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := h 0 ▸ layer_mem_Icc ..

theorem sup_ball (le : n ≤ m) : A m ⊔ P.ball n ι = A n := by
  simpa [layer, (h.mem_Icc m).2] using h.layer_eq ((zero_add n).trans_le le)

theorem ball_inf_twist (s n : ℕ) : P.ball 0 ι ⊓ (P.twist (-s)).app (A (s + n)) = A n := by
  rw [← h.layer_eq (le_refl (s + n)), PlaceModule.layer_eq, h.sup_ball le_rfl]

theorem val_eq (n : ℕ) : val (A n) = n * val (A 1) := by
  have layers : ∀ j ∈ Finset.range n, val (layer j 1 (A n)) = val (A 1) :=
    fun j lt => congrArg val (h.layer_eq (Finset.mem_range.1 lt))
  simp [← sum_val_layer n (h.mem_Icc n), Finset.sum_congr rfl layers]

theorem tendsto_val_div : Tendsto (fun m : ℕ => val (A m) / m) atTop (𝓝 (val (A 1))) :=
  tendsto_nhds_of_eventually_eq
    ((eventually_ne_atTop 0).mono fun m ne => by simp [h.val_eq m, ne])

theorem limitRay_eq : limitRay A = A := (tendsto_const_nhds.congr (h · |>.symm)).limUnder_eq

variable (hB : IsRay B) (t)
include hB

local notation "image" => fun n => Sub.mapSup (A n) t (B n)
local notation "preimage" => fun n => Sub.infComap (A n) t (B n)

theorem mapSup_le_depthShift (q) : image ≤ depthShift q image := fun n =>
  calc image n = (depthShift q A n).mapSup t (depthShift q B n) := by rw [h, hB]
    _ ≤ depthShift q image n := (isLax_layer ..).mapSup_le ..

theorem depthShift_le_infComap (q) : depthShift q preimage ≤ preimage := fun n =>
  calc depthShift q preimage n
    _ ≤ (depthShift q A n).infComap t (depthShift q B n) := (isLax_layer ..).le_infComap ..
    _ = preimage n := by rw [h, hB]

theorem mapSup_sup_ball (le : n ≤ m) : image m ⊔ P.ball n κ = image n := by
  simp only [← hB.sup_ball le, ← h.sup_ball le, sup_ball_mapSup _ _ le_sup_right]
  exact eq_of_forall_ge_iff (by simp [Sub.mapSup_le_iff, and_assoc])

theorem tendsto_val_mapSup_div :
    Tendsto (fun m : ℕ => val (image m) / m) atTop (𝓝 (val (limitRay image 1))) :=
  tendsto_val_div_val_limitRay (.inl (h.mapSup_le_depthShift t hB)) fun k => by
    rw [val_layer, h.mapSup_sup_ball t hB le_self_add, h.mapSup_sup_ball t hB le_add_self]

theorem val_infComap_sup_ball {r} (sum : s + m = r) :
    val (preimage r ⊔ P.ball s ι) = val (preimage r) - val (preimage m) := by
  have divided : P.ball 0 ι ⊓ (P.twist (-s)).app (preimage (s + m)) = preimage m := by
    rw [Hom.app_infComap, ← ball_inf_infComap, h.ball_inf_twist, hB.ball_inf_twist]
  rw [← sum, ← divided, val_ball_inf_twist, sub_sub_cancel]

theorem tendsto_val_infComap_div :
    Tendsto (fun m : ℕ => val (preimage m) / m) atTop (𝓝 (val (limitRay preimage 1))) := by
  refine tendsto_val_div_val_limitRay (.inr (h.depthShift_le_infComap t hB)) fun k => ?_
  rw [val_layer, h.val_infComap_sup_ball t hB rfl, h.val_infComap_sup_ball t hB (add_comm ..),
    sub_sub_sub_cancel_left]

end IsRay

end PlaceModule
