module

public import New.Seed.VertexModels.Defs
public import Lib.Circuit.Defs

@[expose] public section

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D L X : Type}

noncomputable abbrev label [Nonempty L] (w : A → L) : Λ ⊕ A → L :=
  Sum.elim (fun _ => Classical.arbitrary L) w

noncomputable abbrev labelledLegs [Nonempty L] (x : Λ → D) : Λ → D × L :=
  (x ·, Classical.arbitrary L)

namespace VertexModel

variable (𝒮 : VertexModel (Λ ⊕ A) D)

variable (X L) in

@[ext] structure LabelledSite where
  site : 𝒮.Site
  siteLabel : X
  letters : ShortList (Dart (Λ ⊕ A) × D × L)
  lettersAt_eq : 𝒮.lettersAt site = letters.1.map (.map id Prod.fst)

open LabelledSite

variable {𝒮} in

theorem LabelledSite.eq_of_labels_eq {u u' : 𝒮.LabelledSite L X} (site : u.site = u'.site)
    (own : u.siteLabel = u'.siteLabel)
    (edges : u.letters.map (·.2.2) = u'.letters.map (·.2.2)) : u = u' := by
  have data : 𝒮.lettersAt u.site = 𝒮.lettersAt u'.site := congrArg _ site
  rw [u.lettersAt_eq, u'.lettersAt_eq] at data
  refine LabelledSite.ext site own (Subtype.ext ?_)
  simp_all [ShortList.map, List.ext_getElem_iff, Prod.ext_iff]

section
variable [Fintype L] [Fintype X]

noncomputable instance : Fintype (𝒮.LabelledSite L X) :=
  .ofInjective (fun u => (u.site, u.siteLabel, u.letters.map (·.2.2))) fun _ _ eq =>
    eq_of_labels_eq congr($eq.1) congr($eq.2.1) congr($eq.2.2)

variable (X L) in

noncomputable abbrev labelled : VertexModel (Λ ⊕ A) (D × L) where
  Site := 𝒮.LabelledSite L X
  lettersAt u := u.letters

variable {𝒮}

theorem darts_labelled (u : (𝒮.labelled L X).Site) : darts _ u = 𝒮.darts u.site := by
  simp [darts, u.lettersAt_eq]

variable [Fintype Λ]

theorem IsConfiguration.map_site {x m} (hm : (𝒮.labelled L X).IsConfiguration x m) :
    𝒮.IsConfiguration (Prod.fst ∘ x) (m.map site) :=
  excess_bind_map_eq (.map id Prod.fst) (fun _ => rfl) (fun u => congrArg _ u.lettersAt_eq)
    (Multiset.map_map ..) hm

theorem FormsMaps.labelled {γ : ℕ} (maps : 𝒮.FormsMaps γ) : (𝒮.labelled L X).FormsMaps γ where
  ne_nil u := darts_labelled u ▸ maps.ne_nil u.site
  isMap hm := by simpa [darts_labelled] using maps.isMap hm.map_site

end

variable [Nonempty L] {𝒮} {x : Λ → D} {K : Finset 𝒮.Site}

section
variable (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (y : K → X) (w : A → L)

noncomputable def labelling : K ↪ 𝒮.LabelledSite L X where
  toFun v :=
    { site := v
      siteLabel := y v
      letters := .map (fun (d, a) => (d, a, label w d.1)) ⟨_, deg v⟩
      lettersAt_eq := by simp [ShortList.map, Function.comp_def] }
  inj' _ _ eq := Subtype.ext congr($(eq).site)

theorem map_site_labelling : (univ.map (labelling deg y w)).1.map site = K.1 :=
  (Multiset.map_map ..).trans K.1.attach_map_val

variable {w} in

theorem labelling_congr {w' : A → L} (same : ∀ (v : K) a b, (.inr a, b) ∈ 𝒮.darts v → w a = w' a) :
    labelling deg y w = labelling deg y w' := by
  ext1 v
  refine LabelledSite.ext rfl rfl (Subtype.ext (List.map_congr_left ?_))
  rintro ⟨⟨i | a, b⟩, _⟩ mem
  · rfl
  · simp [same v a b (List.mem_map_of_mem mem)]

end

variable [Fintype Λ] [Fintype L] [Fintype X] (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)

theorem IsConfiguration.map_labelling (hK : 𝒮.IsConfiguration x K.1) (y : K → X) (w : A → L) :
    (𝒮.labelled L X).IsConfiguration (labelledLegs x) (univ.map (labelling deg y w)).1 := by
  rw [IsConfiguration, PairsUp, lettersOf, ← Multiset.attach_bind_coe] at hK
  exact excess_bind_map_eq (fun (d, a) => (d, a, label w d.1)) (fun _ => rfl) (fun _ => rfl)
    (Multiset.map_map ..) hK

variable [Nonempty Λ] {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps

theorem exists_map_labelling_eq {J : Finset _}
    (hJ : (𝒮.labelled L X).IsConfiguration (labelledLegs x) J.1) :
    ∃ K : Finset _, 𝒮.IsConfiguration x K.1 ∧ ∃ (y : K → X) (w : A → L),
      univ.map (labelling deg y w) = J := by
  have paired : 𝒮.IsConfiguration x (J.1.map site) := hJ.map_site
  let K : Finset 𝒮.Site := ⟨_, maps.nodup paired⟩
  choose g mem hg using fun v : K => Multiset.mem_map.1 v.2
  obtain ⟨η, inside, outside⟩ := hJ.exists_edge_data (maps.labelled.nodup_dartsOf hJ)
  let w (a) := (η (.inr a)).2
  have labels : ∀ e, label w e = (η e).2 := by simp [w, outside]
  have data (v) : ∀ c ∈ (g v).letters.1, c.2 = η c.1.1 := inside (g v) (mem v)
  have same (v) : g v = labelling deg (siteLabel ∘ g) w v :=
    eq_of_labels_eq (hg v) rfl <| by
      simp +contextual [labelling, ShortList.map, ← hg, lettersAt_eq, labels, ← data v]
  have subset : univ.map (labelling deg (siteLabel ∘ g) w) ⊆ J :=
    forall_mem_map.2 fun v _ => same v ▸ mem v
  exact ⟨K, paired, _, w, eq_of_subset_of_card_le subset (by simp [K])⟩

theorem FormsMaps.bijOn_labelling {Θ : _ → Prop} {y : ∀ K : Finset 𝒮.Site, K → X}
    {w : Finset 𝒮.Site → A → L}
    (passes : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → Θ (univ.map (labelling deg (y K) (w K))))
    (unique : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → ∀ y' w',
      Θ (univ.map (labelling deg y' w')) → labelling deg y' w' = labelling deg (y K) (w K)) :
    Set.BijOn (fun K => univ.map (labelling deg (y K) (w K))) {K | 𝒮.IsConfiguration x K.1}
      {J | (𝒮.labelled L X).IsConfiguration (labelledLegs x) J.1 ∧ Θ J} := by
  refine ⟨fun K hK => ?maps, fun K _ K' _ same => ?injective, fun J ⟨hJ, valid⟩ => ?onto⟩
  case maps => exact ⟨IsConfiguration.map_labelling deg hK .., passes K hK⟩
  case injective => simpa only [map_site_labelling, val_inj] using congr($(same).1.map site)
  case onto =>
    obtain ⟨K, hK, y', w', rfl⟩ := exists_map_labelling_eq deg maps hJ
    exact ⟨K, hK, by rw [unique K hK y' w' valid]⟩

end VertexModel

end PlaneNet
